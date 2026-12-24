import Common.Tools.Prog
import MoulinHelped.Adaptive.Proof.WrapKitsHom
import MoulinHelped.Adaptive.Static.Proof.TopEngineStep
import MoulinHelped.Adaptive.Static.Proof.AlgZero
/-! # The kit of the simulator that draws late -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
universe u
variable {G : Setup} (g : Oracles) (C F : Finset (Party G))

abbrev Kept (G : Setup) := Notes G × List KeyState
def boxOn : Hom (Sims G) (On (Kept G)) where
  f p z := (onBox G g (p z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
  pure' a := funext fun _ => PMF.pure_map _ _
  bind' p k := by
    letI := Bad.of (G := G) ∅
    funext z
    rw [show (p >>= k) z.1 = p z.1 >>= fun x => k x.1 x.2 from rfl, onBox_bind]
    refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    rfl
  map' k p := by
    letI := Bad.of (G := G) ∅
    funext z
    rw [show (k <$> p) z.1 = p z.1 >>= fun x => pure (k x.1, x.2) from rfl, onBox_bind]
    refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    exact congrArg _ (funext fun x => PMF.pure_map _ _)
theorem boxOn_f {α : Type} (p : Sims G α) (z : Kept G) : (boxOn g).f p z = (onBox G g (p z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
/-- The move before a step of run number no with the transcript d. -/
def aheadBy (j : Party G) (d : Transcript G) (no : ℕ) (x : Step) : Sims G OutputShares := fun n => match d.task with
  | .batch _ key _ => match n.moved[no]? with
    | some y => do
      let M ← if x matches .accept _ then viaIdeal (call (Ora.a key.rho)) else pure 0
      let v ← Sim.step key ⟨j, d, (no, 0), [], none, none⟩ (d.past.getD 1 {}).request y.secret x M
      pure (v, { n with moved := n.moved.set no { y with total := y.total + v, secret := y.secret + v } })
    | none => pure (0, n)
  | _ => pure (0, n)
theorem ahead_eq (j : Party G) (a : OnlineRun G) (x : Step) (s : State G) :
    @Sim.ahead G (Bad.of C) a x s = bump C s a <$> aheadBy j a.transcript a.own.1 x := by
  funext n
  show _ = aheadBy j a.transcript a.own.1 x n >>= fun r => pure (bump C s a r.1, r.2)
  obtain ⟨i, ⟨t, past⟩, ⟨no, o⟩, log, wait, res⟩ := a
  cases t with
  | batch S key K =>
    simp only [Sim.ahead, aheadBy]
    rcases n.moved[no]? with _ | y
    · simp only [pure_bind, bump_nil]
    · simp only [LawfulMonad.bind_assoc, pure_bind]
      split <;> simp only [if_true, Bool.false_eq_true, if_false, LawfulMonad.bind_assoc, pure_bind] <;> rfl
  | _ => simp only [Sim.ahead, aheadBy, pure_bind, bump_nil]
/-- What the records add to the outputs. -/
def addedBy (n : Notes G) (t : Task G) (j : Party G) (no : ℕ) : OutputShares :=
  (n.moved[no]?.bind fun y => n.coins[y.k]?.map fun ω => @Moved.added G (Bad.of C) y ω t j).getD 0
/-- The message of a signer that counts as honest, less its pad with all others. -/
def sayBy [Bad] (a : OnlineRun G) (f : Outgoing G OutputShares) (s : State G) : Sims G Vals := let d := a.transcript
  Sim.drawLate d >>= fun u => (if s.Last a then Sim.close a f s >>= fun S => get >>= fun n : Notes G =>
      pure (S - ∑ i ∈ (d.task.signers \ G.corrupt).erase a.party, n.sent d i) else pure u) >>= fun y =>
    (modify fun n => { n with sent := update n.sent d (update (n.sent d) a.party y) }) >>= fun _ => pure y
theorem say_eq [Bad] (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    (Sim.drawLate a.transcript >>= fun u => Sim.say u a f x s) = (fun y => s.formed a f (y + x)) <$> sayBy a f s := by
  simp only [sayBy, Sim.say, _root_.map_bind, map_pure]
  refine congrArg _ (funext fun u => ?_)
  split_ifs <;> simp only [LawfulMonad.bind_assoc, pure_bind]
def simKit : Kit G (Kept G) where
  ahead d no x z := if h : Nonempty (Party G) then (boxOn g).f (aheadBy h.some d no x) z else pure (0, z)
  first w a κ z := ((boxOn g).f (@Sim.firstLate G (Bad.of C) w a κ) z).map (·.2)
  add t j no z := (if t matches .keygen _ ∧ ¬ leads C t j then fixed g drawWideMask else pure 0).map
    fun v => Pi.single .wideMask v + addedBy C z.1 t j no
  Inv z := ∀ ω ∈ z.1.coins, ω.wide = 0
  keeps := False
  round a f s _ := (boxOn g).f (@sayBy G (Bad.of C) a f s)

section
variable [Bad] {w w' : World G} {a a' : PrepRun G} (e : a'.transcript = a.transcript)
  (h : ∀ j ∉ G.corrupt, (w'.peerRun a.transcript j).map w'.own = (w.peerRun a.transcript j).map w.own)
theorem secretOf_congr {s : Finset (Party G)} {f : ℕ} {v v' : Party G → OutputShares} (h : ∀ j ∉ G.corrupt, v' j = v j) :
    secretOf s f v' = secretOf s f v := by
  unfold secretOf through
  refine sum_congr rfl fun j hj => ?_
  rw [h j (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)))).2]
include h
theorem elim_congr {β : Type} {j : Party G} (hj : j ∉ G.corrupt) (b : β) (f : PartyState G → β) :
    (w'.peerRun a.transcript j).elim b (fun x => f (w'.own x)) = (w.peerRun a.transcript j).elim b fun x => f (w.own x) := by
  have := congrArg (fun o : Option (PartyState G) => o.elim b f) (h j hj)
  simpa only [Option.elim_map, comp_def] using this
include e
theorem opening_congr (l : w'.committed.length = w.committed.length) (κ : PrepResult G) (k : ℕ) (ω : Coins G) :
    Sim.opening w' a' κ k ω = Sim.opening w a κ k ω := by
  have s : w'.secrets a' κ = w.secrets a κ := by
    funext x
    simp only [World.secrets, e]
    rw [secretOf_congr fun j hj => elim_congr h hj 0 (κ.out j), secretOf_congr fun j hj => elim_congr h hj 0 (κ.out j)]
  have d : w'.otherDithers a.transcript = w.otherDithers a.transcript := funext₂ fun i c => sum_congr rfl fun j hj =>
    elim_congr h (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 (mem_of_mem_erase hj))))).2 0 (·.dither c)
  unfold Sim.opening
  dsimp only
  rw [s, e, l, d]
  split
  · rename_i i hi
    have o := elim_congr h (mem_sdiff.1 (mem_of_min hi)).2 ⟨0, 0, 0⟩ id
    simp only [id] at o
    rw [show (w'.peerRun a.transcript i).elim ⟨0, 0, 0⟩ w'.own = (w.peerRun a.transcript i).elim ⟨0, 0, 0⟩ w.own from o]
  · rfl
end
theorem added_in (ok : @Setup.Ok (Bad.of C) G) {n : Notes G} (hn : ∀ ω ∈ n.coins, ω.wide = 0) {t : Task G} {j : Party G} (hj : j ∈ C)
    (hm : t.receivers = ∅ → j ∈ G.members t.committee) (no : ℕ) : addedBy C n t j no = 0 := by
  letI := Bad.of C
  unfold addedBy
  rcases n.moved[no]? with _ | y
  · rfl
  rcases hω : n.coins[y.k]? with _ | ω
  · simp only [Option.bind_some, hω, Option.map_none, Option.getD_none]
  simp only [Option.bind_some, hω, Option.map_some, Option.getD_some, Moved.added]
  split_ifs with h1 h2 h3
  · rfl
  all_goals
    have hz : vanishing t.committee j = 0 := Z_corrupt ok (mem_inter.2 ⟨hm (not_not.1 h1), by simp [hj]⟩)
    have hp : padOver j (y.crew \ G.corrupt) (fun i => (ω.π j i, ω.π i j)) .online = 0 := if_neg (by simp [hj])
  · simp only [hz, hp, zero_smul, Pi.single_zero, add_zero]
  · exact absurd (mem_sdiff.1 (mem_of_min h3)).2 (by simp [hj])
  · have : wideOf (ω.wide j) = 0 := by
      rw [hn ω (List.mem_of_getElem? hω)]
      funext k
      simp [wideOf, nth]
    simp only [hz, hp, this, zero_smul, Pi.single_zero, add_zero]
theorem shares_cut {s s' : State G} (e : s'.runs = s.runs.filter (·.party ∉ C)) (no : ℕ) {j : Party G} (hj : j ∉ C) :
    s'.sharesOf no j = s.sharesOf no j := by
  unfold State.sharesOf
  rw [e, List.find?_filter]
  congr 2; funext y
  by_cases h : y.party = j <;> simp [h, hj]
theorem marks_cut {s s' : State G} (e : s'.fast.marks = s.fast.marks.filter (·.1.1 ∉ C)) {j : Party G} (hj : j ∉ C) (d : Transcript G) :
    (j, d) ∈ s'.fast.marks.map (·.1) ↔ (j, d) ∈ s.fast.marks.map (·.1) := by
  simp only [e, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, u⟩ => ⟨y, hy.1, u⟩, fun ⟨y, hy, u⟩ => ⟨y, ⟨hy, by rw [u]; exact hj⟩, u⟩⟩
theorem say_cut (a f) {s s' : State G} (e : s'.runs = s.runs.filter (·.party ∉ C)) (e' : s'.fast.marks = s.fast.marks.filter (·.1.1 ∉ C)) :
    @sayBy G (Bad.of C) a f s' = @sayBy G (Bad.of C) a f s := by
  let _ := Bad.of C
  have l : s'.Last a ↔ s.Last a := forall₂_congr fun j hj => marks_cut C e' (by simpa using (mem_sdiff.1 (mem_of_mem_erase hj)).2) _
  have c : Sim.close a f s' = Sim.close a f s := by
    have (x : OutputShares) : ∑ i ∈ a.transcript.task.signers \ G.corrupt, (f.body (additiveShares a.transcript.task i
        (s'.sharesOf a.own.1 i + vanishing a.transcript.task.committee i • x))).sum = ∑ i ∈ a.transcript.task.signers \ G.corrupt,
        (f.body (additiveShares a.transcript.task i (s.sharesOf a.own.1 i + vanishing a.transcript.task.committee i • x))).sum :=
      sum_congr rfl fun i hi => by rw [shares_cut C e _ (by simpa using (mem_sdiff.1 hi).2)]
    unfold Sim.close
    simp only [this]
  simp only [sayBy, l, c]
theorem say_coins [Bad] (a f) (s : State G) (n : Notes G) : Sure (fun r : Vals × Notes G => r.2.coins = n.coins) (sayBy a f s n) := by
  have c (n : Notes G) : Sure (fun r : Vals × Notes G => r.2.coins = n.coins) (Sim.close a f s n) := by
    unfold Sim.close
    dsimp only
    split
    · split
      · split_ifs
        · exact (Sure.any _).bind fun _ _ => (Sure.any _).bind fun _ _ => .pure rfl
        · exact (Sure.any _).bind fun _ _ => (Sure.any _).bind fun _ _ => .pure rfl
      · exact .pure rfl
    · exact .pure rfl
  have d : Sure (fun r : Vals × Notes G => r.2.coins = n.coins) (Sim.drawLate a.transcript n) := (Sure.any _).map fun _ _ => rfl
  refine d.bind fun r hr => Sure.bind (p := fun y : Vals × Notes G => y.2.coins = n.coins) ?_ fun y hy => ?_
  · obtain ⟨u, n'⟩ := r
    by_cases h : s.Last a
    · simp only [if_pos h]
      exact (c n').bind fun y hy => Sure.bind (p := fun v : Notes G × Notes G => v.2 = y.2) (.pure rfl) fun v hv => .pure (hv ▸ hy.trans hr)
    · simp only [if_neg h]
      exact .pure hr
  · exact Sure.bind (p := fun v : PUnit × Notes G => v.2.coins = n.coins) (.pure hy) fun v hv => .pure hv
theorem ahead_other (j : Party G) (d : Transcript G) (no : ℕ) (n : Notes G) : aheadBy j d no .other n = pure (0, n) := by
  unfold aheadBy
  split
  · split
    · rename_i y hy
      obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hy
      simp only [Sim.step, Bool.false_eq_true, if_false, pure_bind, each_pure, sum_const_zero, add_zero]
      exact congrArg (fun l => (pure (0, { n with moved := l }) : OverIdeal (OutputShares × Notes G))) (List.set_getElem_self hc)
    · rfl
  · rfl
theorem simKit_fine (ok : @Setup.Ok (Bad.of C) G) : (simKit g C).Fine g C := by
  letI := Bad.of C
  refine ⟨fun w w' a a' κ l e h => ?_, fun t j no x hx hj hm => ?_, fun w a κ x hx y hy => ?_, fun d no s x hx y hy => ?_,
    fun d no x => ?_, fun a f s s' v e e' => congrArg (boxOn g).f (say_cut C a f e e'), fun _ _ _ _ _ => rfl, fun a f s v x hx y hy => ?_⟩
  · funext z
    simp only [simKit, boxOn_f, Sim.firstLate, opening_congr e (fun j hj => h j (by simpa using hj)) l]
  · have : ¬ leads C t j := fun h => (mem_sdiff.1 (mem_of_min h)).2 (by simp [hj])
    simp only [simKit, wideLaw, added_in C ok hx hj hm, this, not_false_eq_true, and_true, add_zero]
    cases t
    · rfl
    all_goals
      simp only [Bool.false_eq_true, if_false]
      refine (PMF.pure_map ..).trans ?_
      rw [Pi.single_zero]; rfl
  · simp only [simKit, boxOn_f, Sim.firstLate, onBox_bind, onBox_sample, onBox_pure, PMF.map_comp, PMF.support_map, PMF.support_bind,
      PMF.support_pure, Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨_, ⟨_, ⟨ω, hω, rfl⟩, u, -, rfl⟩, rfl⟩ := hy
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hx v hv
    · rw [List.mem_singleton.1 hv]
      obtain ⟨ω', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hω
      rfl
  · have key (j : Party G) : Sure (fun r : OutputShares × Notes G => r.2.coins = x.1.coins) (aheadBy j d no s x.1) := by
      unfold aheadBy
      split
      · split
        · split_ifs
          · exact (Sure.any _).bind fun _ _ => (Sure.any _).bind fun _ _ => .pure rfl
          · exact (Sure.any _).bind fun _ _ => (Sure.any _).bind fun _ _ => .pure rfl
        · exact .pure rfl
      · exact .pure rfl
    simp only [simKit] at hy
    split_ifs at hy with h
    · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact fun ω hω => hx ω ((key h.some).onBox g _ r hr ▸ hω)
    · rw [(PMF.mem_support_pure_iff ..).1 hy]
      exact hx
  · simp only [simKit]
    split_ifs
    · rw [boxOn_f, ahead_other, onBox_pure, PMF.pure_map]
    · rfl
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact fun ω hω => hx ω ((say_coins a f s x.1).onBox g _ r hr ▸ hω)
end MoulinHelped.Adaptive.Wrap
