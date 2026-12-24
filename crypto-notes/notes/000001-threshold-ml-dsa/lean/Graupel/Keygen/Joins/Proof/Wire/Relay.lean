import Graupel.Keygen.Joins.Proof.Wire.Speaks
import Graupel.Keygen.Links.Proof.Sim.Relay
import Graupel.Keygen.Links.Proof.Sim.Hear
import Graupel.Keygen.Links.Proof.Tidy
/-! # One order to a party, on the last store and at the simulator -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Whole.Order (Takes)
open Whole.Joins (Rest)
open Common.Hop (leaves_bind leaves_true)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {α : Type} (F : After Λ.Hist α) (v : Early)

/-- The record, the origin and the later game have moved from g to g' as the step y of party i moves them on real messages. -/
def Moved (a : Party → Seat Λ) (i : Party) (g : Rest F) (y : Option Message × Option Secrets × Seat Λ) (g' : Rest F) : Prop :=
  g'.1 = (if (a i).round = 28 ∧ y.2.2.round = 29 then update g.1 i (stake y.2.2) else g.1) ∧
  g'.2.2 = (y.2.1.elim g.2.2 fun p => F.store ⟨p, g.1, y.2.2.hist⟩ g.2.2) ∧ Origin (update a i y.2.2) g'.2.1
/-- Both sides have answered an order to party i alike, and the relation holds, or two fingerprints have met. -/
def Relayed (a b : Party → Seat Λ) (i : Party) (n : Bool) (g : Rest F)
    (r : (Option Message × Option Secrets × Seat Λ) × Answers × Mid Λ) (r' : (Option Message × Seat Λ × Tables Λ) × Played F × Answers) :
    Prop := r.2.2.lost ∨ r.1.1 = r'.1.1 ∧ r'.1.2.2 = r.2.2.t.bare ∧ Faces (update a i r.1.2.2) (update b i r'.1.2.1) ∧
  ∃ s log g', r'.2 = ((n, s, g'), r.2.1) ∧ World.Core T N C v ⟨r.2.1, update a i r.1.2.2, r.2.2, s, log⟩ ∧ Moved F a i g r.1 g'
def dressed (b : Seat Λ) (t : Tables Λ) (m : Option Whole.Message) : Moves F (Option Message × Seat Λ × Tables Λ) :=
  m.elim (pure (none, { b with round := 0 }, t)) fun m => (fun y => (some y.1, y.2)) <$> dress T N C F b (b.round + 1) m t
def finish (i : Party) (s : Party → Seat Λ) (b : Seat Λ) (p : Part) (t : Tables Λ) : Moves F (Option Message × Seat Λ × Tables Λ) :=
  .ask (.inl (.inr (.inr (i, t.told T N C s b p, b.hist)))) fun m => if b.round = 31 then
    (fun r => (some { tags := r.1 }, { b with round := 32 }, r.2)) <$> running C F (b.tagsTo N (.stored b.group)) t
  else dressed T N C F b t m
variable {T N C loads F v}
theorem relay_reply (i : Party) (s : Party → Seat Λ) (t : Tables Λ) (p : Part) (sealed tags) : relay T N C F i (.reply p sealed tags) s t =
    ((s i).view.take (s i).round ((p.cut N).reply 0 0 0 0 0)).elim (pure (none, s i, t)) fun next =>
      running C F ((s i).hear N tags (p.cut N)) t >>= fun r => if ¬ r.1 then pure (none, { s i with round := 0 }, r.2) else
        running C F (next.via fun z => .ask (.inl z) .ret) r.2 >>= fun y =>
          finish T N C F i s ((s i).after (p.cut N) sealed y.1) (p.cut N) y.2 := by
  simp only [relay]
  rcases (s i).view.take (s i).round ((p.cut N).reply 0 0 0 0 0) with _ | next <;> rfl
theorem speak_leaves (b : Seat Λ) (ι : ℕ) : Leaves (fun y => y.2.round = ι ∧ (ι = 29 → stake y.2 = stake b)) (b.speak T N ι) := by
  have all : Leaves (fun y => y.2.round = ι ∧ y.2.view = b.view ∧ (ι = 29 → y.2.points = b.points)) (b.speak T N ι) := by
    unfold Seat.speak; dsimp only; split <;> (try split_ifs) <;>
      repeat first
        | exact ⟨rfl, rfl, fun e => absurd e (by decide)⟩ | exact ⟨rfl, rfl, fun _ => rfl⟩
        | refine leaves_bind (leaves_true _) fun _ _ => ?_
  exact bind_pure (b.speak T N ι) ▸ leaves_bind all fun y h => ⟨h.1, fun e => by rw [stake, stake, h.2.1, h.2.2 e]⟩
variable {W : World Λ} {b : Party → Seat Λ} {i : Party} {n : Bool} {g : Rest F}
/-- Two parties that have stored hold one history. -/
theorem same_hist {j k : Party} (c : W.Core T N C v) (e : (W.a j).round = 32) (e' : (W.a k).round = 32) : (W.a j).hist = (W.a k).hist := by
  obtain ⟨⟨r, a₁, a₂, a₃, a₄⟩, -, -⟩ := c.stored j e
  obtain ⟨⟨r', b₁, b₂, b₃, b₄⟩, -, -⟩ := c.stored k e'
  have hj := (c.now j).mem e; have hk := (c.now k).mem e'
  have back : (W.a j).hist.back = (W.a k).hist.back := Option.some.inj ((a₃ j hj).1.symm.trans (b₃ j hj).1)
  have name : (W.a j).hist.1 = (W.a k).hist.1 := congrArg (·.1) back
  have vows := c.vows (a₃ j hj).1 (a₃ k hk).1
  obtain rfl : r = r' := funext fun x => by
    by_cases n : N ≤ x.val
    · rw [a₂ x n, b₂ x n]
    by_cases m : x ∈ C
    · exact c.prints _ x _ _ _ (a₄ x m (by omega)) (by rw [name, vows]; exact b₄ x m (by omega))
    · have := mem_honest.2 ⟨not_le.1 n, m⟩; rw [(a₃ x this).2, (b₃ x this).2]
  exact Prod.ext name (by rw [← List.cons_head?_tail a₁, ← List.cons_head?_tail b₁]; exact congrArg _ (congrArg (·.2) back))
theorem moved_stop {a : Party → Seat Λ} (org : Origin a g.2.1) (h : (a i).round ≠ 32) :
    Moved F a i g (none, none, { a i with round := 0 }) g := ⟨(if_neg fun q => nomatch q.2).symm, rfl, org.still h _⟩
theorem relayed_still (c : W.Core T N C v) (f : Faces W.a b) (org : Origin W.a g.2.1) :
    Relayed T N C F v W.a b i n g ((none, none, W.a i), W.o, W.m) ((none, b i, W.m.t.bare), (n, W.s, g), W.o) :=
  .inr ⟨rfl, rfl, f.update i (f i), _, W.log, _, rfl, by simpa only [update_eq_self] using c,
    (if_neg fun q => by have := q.1.symm.trans q.2; omega).symm, rfl, by simpa only [update_eq_self] using org⟩
/-- A message, after the run on ideal channels has sent its own. -/
theorem speak_tied {κ a w m} (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (org : Origin W.a g.2.1) (r : W.Ready T N C v i κ a w)
    (k : a.round + 1 = κ) (d : Mid.Drew i κ W.m m) (e : κ ≠ 23 → m = W.m) : Exact (Relayed T N C F v W.a b i n g)
      (lawWith (lower N C v) ((fun y => (some y.1, none, y.2)) <$> a.speak T N κ) (W.o, m)) ((unif Padded).bind fun u =>
        lawWith (game T N C loads F) (dressed T N C F a.face W.m.t.bare (some ((W.noted T N C i κ a).send T N C i κ w u).1))
          ((n, ((W.noted T N C i κ a).send T N C i κ w u).2, if (W.a i).round = 28 then
            (update g.1 i (some ((W.noted T N C i κ a).secrets T N C i w).share), g.2) else g), W.o)) := by
  have rr := r.round
  simp only [dressed, Option.elim, lawWith_map, show a.face.round + 1 = κ from k, ← PMF.map_bind]
  refine .map ((speaks κ rr.2.1 rr.2.2 Λ T N C loads α F v W i a w m n _ le c r d e).imp
    fun x hx y _ ⟨e₁, e₂, e₃, s, log, e₄, c'⟩ => .inr ?_)
  obtain ⟨x₁, x₂⟩ := lawWith_leaves (speak_leaves a κ) _ x hx
  dsimp only
  rw [e₂, e₃]
  refine ⟨congrArg some e₁, rfl, f.update i ⟨rfl, rfl, fun _ => rfl⟩, s, log, _, e₄, c', ?_⟩
  have o := org.still (i := i) (by omega) x.1.2
  by_cases q : (W.a i).round = 28
  · rw [if_pos q]
    refine ⟨Eq.trans ?_ (if_pos ⟨q, x₁.trans (by omega)⟩).symm, rfl, o⟩
    have p := r.points
    rw [if_neg (by omega), if_neg (by omega)] at p
    rw [x₂ (by omega), World.noted_eq (by omega) (by omega), r.view.1 (by omega), stake, p]
    rfl
  · rw [if_neg q]
    exact ⟨(if_neg fun z => q z.1).symm, rfl, o⟩
/-- The end of a step. -/
theorem finish_tied (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (org : Origin W.a g.2.1) (hi : i ∈ honest N C) {p : Part} {sealed w}
    (h : W.Heard N C i (p.cut N)) (t : Takes W.o (W.a i).view (W.a i).round ((p.cut N).reply 0 0 0 0 0) w) :
    Exact (Relayed T N C F v W.a b i n g)
      (lawWith (lower N C v) ((W.a i).finish T N loads { W.a i with points := if (W.a i).round = 28 then W.s.points T N C i else (W.a i).points }
        (p.cut N) sealed w) (W.o, W.m))
      (lawWith (game T N C loads F) (finish T N C F i b ((W.a i).face.after (p.cut N) sealed w) (p.cut N) W.m.t.bare) ((n, W.s, g), W.o)) := by
  obtain ⟨w', t', pass, more, last⟩ := readies Λ T N C loads v W i (p.cut N) sealed w b c hi h t
  have range := t.range
  have round : W.s.round i = (W.a i).round := by have := (c.now i).round; rwa [if_neg (by omega)] at this
  show Exact _ _ (PMF.bind (game T N C loads F _ _) _)
  erw [game_reply hi t']
  rw [round, Seat.finish]
  by_cases ok : W.s.Passes T N C loads i (W.s.view i) w' (W.a i).round
  swap
  · have k : (W.a i).round ≠ 31 := fun k => ok (pass.2 (by rw [k]; trivial))
    rw [if_pos ok, if_pos (mt pass.2 ok), PMF.pure_bind]; beta_reduce
    rw [if_neg (show ¬ ((W.a i).face.after (p.cut N) sealed w).round = 31 from k)]
    exact .pure (.inr ⟨rfl, rfl, f.update i ⟨rfl, rfl, fun e => (e rfl).elim⟩, _, W.log, g, rfl,
      c.stop (by omega) _ (fun j e => update_of_ne e ..) (by simp), moved_stop org (by omega)⟩)
  rw [if_neg (not_not.2 ok), if_neg (not_not.2 (pass.1 ok))]
  by_cases k : (W.a i).round = 31
  · obtain ⟨rfl, rfl, r, e⟩ := last k
    rw [if_pos k, if_pos k, PMF.pure_bind]; beta_reduce
    rw [if_pos (show ((W.a i).face.after (p.cut N) sealed _).round = 31 from k), lawWith_map, lawWith_map,
      if_neg (show ¬ (W.a i).round = 28 by omega), e]
    have zero : ∀ j : Party, N ≤ j.val → r j = 0 := fun j hj => by
      cases p <;> cases e
      exact if_neg (by omega)
    refine .map ((stores Λ T N C loads α F v W i r sealed b _ c hi k (e ▸ h) zero f).imp fun x _ y _ ⟨e₁, e₂, e₃, e₄, e₅, c'⟩ => .inr ?_)
    have same : g.2.1.getD ((W.a i).face.after (.openings r) sealed (W.a i).view).hist =
        ((W.a i).after (.openings r) sealed (W.a i).view).hist := by
      rcases q : g.2.1 with _ | z
      · rfl
      obtain ⟨j, j₁, j₂⟩ := org z q
      have ne : j ≠ i := fun z => by rw [z] at j₁; omega
      have := same_hist c' (j := j) (k := i) (by dsimp only; rwa [update_of_ne ne]) (by dsimp only; rw [update_self])
      dsimp only at this
      rw [update_of_ne ne, update_self] at this
      exact j₂.symm.trans this
    dsimp only
    rw [e₃, e₄]
    refine ⟨congrArg some e₁, e₂, f.update i ⟨rfl, rfl, fun _ => rfl⟩, _, W.log, _, rfl, c', (if_neg fun q => by omega).symm, ?_,
      fun z q => ⟨i, by rw [update_self], by rw [update_self]; exact same.symm.trans (Option.some.inj q)⟩⟩
    dsimp only [Option.elim]
    rw [e₅, same]
  · obtain ⟨e, r⟩ := more k
    rw [if_neg k, if_neg k, PMF.bind_map]
    simp only [comp_def, if_neg (show ¬ ((W.a i).face.after (p.cut N) sealed w).round = 31 from k)]
    erw [e]
    exact speak_tied le c f org r rfl (.refl ..) fun _ => rfl

/-! ## A reply and the command to begin -/
theorem reply_tied (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (org : Origin W.a g.2.1) (hi : i ∈ honest N C) (p sealed tags) :
    Exact (Relayed T N C F v W.a b i n g) (lawWith (lower N C v) ((W.a i).step T N loads (.reply p sealed tags)) (W.o, W.m))
      (lawWith (game T N C loads F) (relay T N C F i (.reply p sealed tags) b W.m.t.bare) ((n, W.s, g), W.o)) := by
  rw [step_reply, relay_reply]
  by_cases z : (W.a i).round = 0
  · have : ∀ (w : View) x, w.take 0 x = none := fun w x => by cases x <;> rfl
    rw [(f i).1, z, this, this]; exact .pure (relayed_still c f org)
  have e : b i = (W.a i).face := (f i).2.2 z
  rw [show (b i).view.take (b i).round = (W.a i).view.take (W.a i).round by rw [e]; rfl]
  rcases k : (W.a i).view.take (W.a i).round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · exact .pure (relayed_still c f org)
  have range := Order.take_range k
  obtain ⟨calls, heard⟩ := hears Λ T N C v W i tags (p.cut N) c hi (by simp [k])
  simp only [Option.elim, lawWith_seq]
  rw [show (b i).hear N tags (p.cut N) = (W.a i).hear N tags (p.cut N) by rw [e]; cases p.cut N <;> rfl,
    running_chan (v := v) calls W.o, PMF.bind_map]
  refine .same fun ⟨ok, o, m⟩ hr => ?_
  rcases heard _ hr with lost | ⟨rfl, c₁, h₁⟩
  · exact .of_support fun x hx _ _ => .inl (lost_stays _ lost x hx)
  dsimp only [comp_def] at c₁ h₁ ⊢
  by_cases pass : ok
  swap
  · rw [if_pos pass, if_pos pass]
    refine .pure (.inr ⟨rfl, rfl, f.update i ⟨rfl, (f i).2.1, fun e => (e rfl).elim⟩, W.s, W.log, g, rfl,
      c₁.stop (i := i) (by dsimp only; omega) W.s.round (fun _ _ => rfl) ?_, moved_stop org (by omega)⟩)
    have := (c.now i).round; rw [if_neg z] at this; omega
  have points : lawWith (lower N C v) (if (W.a i).round = 28 then (W.a i).gather T N else pure (W.a i).points) (W.o, m) =
      .pure (if (W.a i).round = 28 then W.s.points T N C i else (W.a i).points, W.o, m) := by
    split_ifs with r
    · rw [r] at k
      obtain ⟨J, eJ⟩ : ∃ J, p.cut N = .digits J := by
        generalize p.cut N = q at k
        cases q <;> first | exact ⟨_, rfl⟩ | cases k
      exact gathers Λ T N C v { W with m } i J le c₁ hi r (eJ ▸ h₁ pass)
    · rfl
  rw [if_neg (not_not.2 pass), if_neg (not_not.2 pass), lawWith_seq, points, PMF.pure_bind, lawWith_seq, lawWith_seq, lower_oracles,
    running_oracles, PMF.bind_map, PMF.bind_map, e]
  refine .same fun y hy => ?_
  have h := h₁ pass
  exact finish_tied (W := { W with m, o := y.2 }) le (c₁.oracle (Order.grows_law _ _ y hy)) f org hi
    ⟨h.1, h.2, h.3⟩ (Order.takes_of_reads k (Order.reads_of_mem (Order.take_plain k) hy))
theorem begin_tied (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (org : Origin W.a g.2.1) (hi : i ∈ honest N C) (name past names keys) :
    Exact (Relayed T N C F v W.a b i n g) (lawWith (lower N C v) ((W.a i).step T N loads (.begin name past names keys)) (W.o, W.m))
      (lawWith (game T N C loads F) (relay T N C F i (.begin name past names keys) b W.m.t.bare) ((n, W.s, g), W.o)) := by
  simp only [Seat.step, relay, (f i).1]
  by_cases r : (W.a i).round = 22
  swap
  · rw [if_pos r, if_pos r]; exact .pure (relayed_still c f org)
  rw [if_neg (not_not.2 r), if_neg (not_not.2 r)]
  have now := c.now i
  have round : W.s.round i = 22 := by have := now.round; rwa [r, if_neg (by omega)] at this
  have fresh : W.log i 23 = none := c.unlogged (by omega) (by omega)
  have view : W.s.view i = .start := by rw [Run.view, round, (now.unsent 22 (by
    rcases e : W.log i 22 with _ | h
    · rfl
    · have := (c.sent _ _ _ e).range; omega)).1]; rfl
  let W₁ : World Λ :=
    { W with m := { W.m with t := { W.m.t with names := update W.m.t.names i names, keys := update W.m.t.keys i keys } } }
  have c₁ : W₁.Core T N C v := c.link r names keys
  obtain ⟨d, m, masked, drew, hd⟩ : ∃ d m, lawWith (lower N C v) (if i.val < T then masks <$> prim (.masks i name) else pure (W.a i).draw)
      (W.o, W₁.m) = .pure (d, W.o, m) ∧ Mid.Drew i 23 W₁.m m ∧ (i.val < T → d = masks (v (.masks i)).1) := by
    split_ifs with u
    · have x : W₁.m.read (.inr (.masks name i)) = none := by
        by_contra q; have := c₁.due _ q; rw [World.Due, show W₁.log i 23 = none from fresh] at this; cases this
      have y : ¬ W₁.m.used (.masks i) := fun q => by
        have := c₁.spent _ q; rw [World.Spent, show W₁.log i 23 = none from fresh] at this; cases this
      refine ⟨_, _, ?_, Mid.drew_new (n := .masks i) (y := v (.masks i)) x ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, fun _ => rfl⟩
      rw [lawWith_map, lower_prim, Mid.answer, Mid.draw_new x y, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    · exact ⟨_, _, rfl, .refl .., fun q => absurd q u⟩
  let a : Seat Λ := { W.a i with hist := (name, past.map .inl), draw := d }
  have ready : W₁.Ready T N C v i 23 a .start :=
    ⟨hi, ⟨congrArg (· + 1) r, le_rfl, by omega⟩, now.me, now.held, ⟨by omega, (now.blank (.inr r)).symm ▸ .start past⟩,
      ⟨fun _ => (now.blank (.inr r)).symm, by omega⟩, hd, by simpa [r] using now.points (by omega) (by omega), ⟨rfl, rfl, fun _ => rfl⟩,
      by omega, by omega⟩
  have linked : lawWith (lower N C v) (prim (.link i names keys)) (W.o, W.m) = .pure ((), W.o, W₁.m) := by
    rw [lower_prim]; simp only [Mid.answer, Mid.tables, Tables.answer, lawWith_pure, PMF.pure_map]; rfl
  have left : lawWith (lower N C v) (prim (.link i names keys) >>= fun _ => (if i.val < T then masks <$> prim (.masks i name)
      else pure (W.a i).draw) >>= fun d => (fun y => (some y.1, none, y.2)) <$>
        Seat.speak T N { W.a i with hist := (name, past.map .inl), draw := d } 23) (W.o, W.m) =
      lawWith (lower N C v) ((fun y => (some y.1, (none : Option Secrets), y.2)) <$> a.speak T N 23) (W.o, m) := by
    rw [lawWith_seq, linked, PMF.pure_bind, lawWith_seq, masked, PMF.pure_bind]
  have := speak_tied (loads := loads) (n := n) (g := g) le c₁ f org ready (congrArg (· + 1) r) drew
    (fun e => (e rfl).elim)
  rw [← left, if_neg (show ¬ (W₁.a i).round = 28 from fun e => by have : (W.a i).round = 28 := e; omega)] at this
  convert this using 2
  · simp only [now.me]; rw [now.me]; split_ifs <;> rfl
  · show PMF.bind (game T N C loads F _ _) _ = _
    rw [game_reply hi (w := .start) (by rw [view, round]; exact .begin), round, if_neg (not_not.2 (by trivial)), if_neg (by omega), PMF.bind_map,
      (f i).2.2 (by omega), if_neg (show ¬ 22 = 28 by omega)]
    rfl
theorem order_tied (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (org : Origin W.a g.2.1) (hi : i ∈ honest N C) (o : Order Λ) :
    Exact (Relayed T N C F v W.a b i n g) (lawWith (lower N C v) ((W.a i).step T N loads o) (W.o, W.m))
      (lawWith (game T N C loads F) (relay T N C F i o b W.m.t.bare) ((n, W.s, g), W.o)) := by
  cases o
  exacts [begin_tied le c f org hi _ _ _ _, reply_tied le c f org hi _ _ _]
end Graupel.Keygen.Links.Joins
