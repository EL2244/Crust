import MoulinHelped.Adaptive.Proof.CheckHost
/-! # The move that passes first, and soundness at two corrupt sets -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk.Top
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}
open MoulinHelped.Adaptive.Packed

theorem through_eq {ι : Type} (x : ι → ℕ) {s s' : Finset ι} {f f' : ι → Vals} (e : s = s') (h : ∀ a ∈ s, f a = f' a) :
    through x s f = through x s' f' := by
  subst e; funext n; exact sum_congr rfl fun a ha => by rw [h a ha]
theorem sound_congr {B B' : Bad} {w w' : World G} {d : Transcript G} (hn : d.task.receivers = ∅)
    (hc : ∀ j ∈ d.task.parties, j ∈ @Setup.corrupt B G ↔ j ∈ @Setup.corrupt B' G)
    (hh : ∀ j ∈ d.task.parties, j ∉ @Setup.corrupt B G → @World.holds B G w d j = @World.holds B' G w' d j)
    (h : @World.Sound B' G Task.plan w' d) : @World.Sound B G Task.plan w d := by
  have sub (b) (j) (hj : j ∈ d.task.dealtTo b) : j ∈ d.task.parties := by
    cases b
    · exact dealers_subset _ (List.mem_toFinset.2 hj)
    · simpa [Task.dealtTo, hn] using hj
  have subK (b) (j) (hj : j ∈ dealtTo d.task b) : j ∈ d.task.parties := Halt.seat_old hj
  have pts (b) (j) (hj : j ∈ d.task.parties) (hC : j ∉ @Setup.corrupt B G) :
      @World.points B G Task.plan w d b j = @World.points B' G Task.plan w' d b j := by simp only [World.points, hh j hj hC]
  have ptsK (b) (j) (hj : j ∈ d.task.parties) (hC : j ∉ @Setup.corrupt B G) :
      @World.pointsK B G w d b j = @World.pointsK B' G w' d b j := by simp only [World.pointsK, hh j hj hC]
  refine ⟨fun h0 _ => ?_, fun h0 => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 h0 hn
    refine ⟨fun b => (h1 b).imp fun c e j hj hC => (pts b j (sub b j hj) hC).trans (e j hj fun q => hC ((hc j (sub b j hj)).2 q)), ?_⟩
    have e : @World.dealt B G Task.plan w d = @World.dealt B' G Task.plan w' d := by
      funext b
      have core : @Task.core B G d.task b = @Task.core B' G d.task b := by
        simp only [Task.core]
        exact congrArg (fun l : List (Party G) => (l.take _).toFinset) (List.filter_congr fun j hj => decide_eq_decide.2 (not_congr (hc j (sub b j hj))))
      refine congrFun (through_eq _ core fun j hj => ?_) 0
      have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
      exact pts b j (sub b j this.1) (by simpa using this.2)
    rw [e]; exact h2
  · obtain ⟨h1, h2⟩ := h.2 h0
    refine ⟨fun b => (h1 b).imp fun c e j hj hC => ?_, ?_⟩
    · rw [ptsK b j (subK b j hj) hC]; exact e j hj fun q => hC ((hc j (subK b j hj)).2 q)
    have th (b) : through G.point (@Packed.core B G d.task b) (@World.pointsK B G w d b) =
        through G.point (@Packed.core B' G d.task b) (@World.pointsK B' G w' d b) := by
      have core : @Packed.core B G d.task b = @Packed.core B' G d.task b := by
        simp only [Packed.core]
        exact congrArg (fun l : List (Party G) => (l.take _).toFinset) (List.filter_congr fun j hj => decide_eq_decide.2 (not_congr (hc j (subK b j hj))))
      refine through_eq _ core fun j hj => ?_
      have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
      exact ptsK b j (subK b j this.1) (by simpa using this.2)
    have e : @values B G d.task (@World.pointsK B G w d) = @values B' G d.task (@World.pointsK B' G w' d) := by
      funext b n; simp only [values, th]
    rw [e]; exact h2

/-- The move at which a session gets its first pass. -/
theorem commit_form : ∀ y ∈ (Host g x z).support, z.w.committed.length < y.2.w.committed.length → ∃ c r p a κ I o u,
    x = .move (.reply c r p) ∧ Takes z I c r p a (.done κ) ∧ z.w.committed.lookup I = none ∧ y.2.w.committed = z.w.committed ++ [(I, o)] ∧
    y.2.falls = z.falls ∧ (¬ Draws a → u = a.own.2) ∧ ((z.w.tables.lookup I).isSome → y.2.w.tables = z.w.tables) ∧
    y.2.w.runs = z.w.runs.set c { @heard (Bad.of z.fallen) G a r (z.names c p) u with result := some κ } := by
  let _ := Bad.of z.fallen
  intro y hy hl
  have same {x : Move G} {y : x.Reply × World G} (h : Moves Task.plan z.w x y) (nr : ∀ c r p, x ≠ .reply c r p) : y.2.committed = z.w.committed := by
    obtain ⟨μ, rfl⟩ := h
    cases x with
    | start j t =>
      rw [answer_start]
      show (if z.w.Starts j t (μ.takes t j) then ((.sent {}, z.w.begun Task.plan j t) : Response G × World G) else (.quiet, z.w)).2.committed = _
      split_ifs <;> rfl
    | abort c => rw [answer_stop]; rcases z.w.runs[c]? with _ | a <;> rfl
    | look => rfl
    | online x => rfl
    | reply c r p => exact (nr c r p rfl).elim
  have plain (x : Move G) (h : ∀ c r p, x ≠ .reply c r p) : Sure (fun y : x.Reply × Stand G => y.2.w.committed = z.w.committed)
      ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host (mode realHooks fun _ _ _ => pure 0) x (z.w, z.s)) :=
    (sure_host _ x _).map fun _ e => same e h
  have no {x : Act G} {y : x.Reply × Stand G} (hy : y ∈ (Host g x z).support)
      (h : Sure (fun y : x.Reply × Stand G => y.2.w.committed = z.w.committed) (Stand.answer x z)) : ¬ z.w.committed.length < y.2.w.committed.length := by
    rw [h.fixed g y hy]; exact lt_irrefl _
  match x, y, hy, hl with
  | .fall j, y, hy, hl =>
    refine (no hy (.pure ?_) hl).elim
    split_ifs <;> rfl
  | .move (.start j t), y, hy, hl =>
    refine (no hy (Sure.map (Sure.run (p := fun r : Response G × World G => r.2.committed = z.w.committed) ?_ z.s) fun _ h => h) hl).elim
    rw [begin_eq]
    refine (Sure.any _).bind fun b _ => .pure ?_
    split_ifs <;> rfl
  | .move (.online (.sign c ts msg)), y, hy, hl => exact (no hy ((Sure.any _).map fun _ _ => rfl) hl).elim
  | .move (.online (.fastSign ..)), y, hy, hl => exact (no hy ((Sure.any _).map fun _ _ => rfl) hl).elim
  | .move (.online (.fastNext ..)), y, hy, hl => exact (no hy ((Sure.any _).map fun _ _ => rfl) hl).elim
  | .move (.online (.peek c r)), y, hy, hl => exact (no hy (plain (.online (.peek c r)) nofun) hl).elim
  | .move (.abort c), y, hy, hl => exact (no hy (plain (.abort c) nofun) hl).elim
  | .move .look, y, hy, hl => exact (no hy (plain .look nofun) hl).elim
  | .move (.online (.ora o)), y, hy, hl => exact (no hy (plain (.online (.ora o)) nofun) hl).elim
  | .move (.online (.next c r p)), y, hy, hl => exact (no hy (plain (.online (.next c r p)) nofun) hl).elim
  | .move (.online .look), y, hy, hl => exact (no hy (plain (.online .look) nofun) hl).elim
  | .move (.reply c r p), y, hy, hl =>
    have key : Sure (fun y : Response G × Stand G => y.2.falls = z.falls ∧ Moves Task.plan z.w (.reply c r (z.names c p)) (y.1, y.2.w))
        (Stand.answer (.move (.reply c r p)) z) := (sure_host _ (.reply c r (z.names c p)) _).map fun _ e => ⟨rfl, e⟩
    obtain ⟨hf, μ, hμ⟩ := key.fixed g y hy
    have ew : y.2.w = (answer Task.plan μ (.reply c r (z.names c p)) z.w).2 := (congrArg Prod.snd hμ).symm
    rcases hh : z.w.hears c r (z.names c p) with _ | (s | q)
    · rw [ew, answer_reply_none _ μ _ hh] at hl; exact (lt_irrefl _ hl).elim
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [ew, answer_reply_word _ μ _ ha hh] at hl; exact (lt_irrefl _ hl).elim
    obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
    rw [answer_reply_id μ ha hh] at ew
    obtain ⟨I, hI⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I :=
      Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
    obtain ⟨d1, -, d3, d4⟩ := drawn_form μ (w := z.w) _ I hI
    obtain ⟨s1, s2, -, s4⟩ := settle_form μ (W := z.w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (c := c)
      (b := heard a r (z.names c p) (if Draws a then μ.dither (z.w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2)) q
    rw [← ew] at s1 s2 s4
    rcases s4 with ⟨e, -⟩ | ⟨κ, I', o, rfl, e1, e2, e3⟩
    · rw [e, d3] at hl; exact (lt_irrefl _ hl).elim
    obtain rfl : I = I' := Option.some.inj (hI.symm.trans e1)
    rw [d3] at e2 e3
    refine ⟨c, r, p, a, κ, I, o, _, rfl, ⟨ha, hI, hh⟩, e2, e3, hf, fun hd => if_neg hd, fun hT => ?_, by rw [s1, d1]; rfl⟩
    rcases d4 with ⟨e, -⟩ | ⟨e, -⟩
    · rw [s2, e]
    · rw [e] at hT; cases hT
end MoulinHelped.Adaptive.Chk.Top
