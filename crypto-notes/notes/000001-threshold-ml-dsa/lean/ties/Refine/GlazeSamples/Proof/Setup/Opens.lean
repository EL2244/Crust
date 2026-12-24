import Refine.GlazeSamples.Statement.SetupHeld
import Refine.GlazeSamples.Proof.Setup.Loads
/-! # All keys are in hand when toss A opens -/
noncomputable section
namespace Refine.GlazeSamples.Setup.Hand
open Classical Rust
open Common (Bytes)
open GlazeLasting (Member need)
open GlazeLasting.Setup (Go Grows Plan partner proves)
open GlazeLasting.Setup.Loading (Only Only.bind Only.ite Only.map Only.run Only.when refused ret skip)
open Refine.MoulinUnaided.Wire (Calls Engine)

theorem drawn_is {α : Type} (x : Option α) : Only (GlazeLasting.Setup.drawn x) (x = some ·) := fun a e => by cases x <;> cases e; rfl
theorem mapM_size {α β : Type} {f : α → Option β} {l : List α} {v} (h : l.mapM f = some v) : v.length = l.length := by
  induction l generalizing v with
  | nil => cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; rw [List.length_cons, ih e, List.length_cons]
theorem mono {α : Type} {x : Go α} {P Q : α → Prop} (h : Only x P) (f : ∀ a, P a → Q a) : Only x Q := fun a e => f a (h a e)
theorem both {α : Type} {p : Prop} [Decidable p] {x y : Go α} {Q} (h : p → Only x Q) (h' : ¬ p → Only y Q) : Only (if p then x else y) Q := by
  split; exacts [h ‹_›, h' ‹_›]
attribute [local irreducible] Only
variable [moulin_core.Ext] {ε ω : Type} {O : Calls} {E : Engine ε ω} {plan : Plan ω} {G : GlazeLasting.Trees.Grown} {K : Keys.Fns}

/-- The state in round R at the place own among n partners, with the places in hand that H and P name. -/
def Has (R own n : ℕ) (H P : ℕ → Prop) (r : Run ε ω) : Prop := r.round = R ∧ r.π.place = own ∧ r.ask.N - 1 = n ∧
  ∀ k < n, (∃ x ∈ r.holding[k]?, H k → x.isSome) ∧ ∃ x ∈ r.proving[k]?, P k → x.isSome
omit [moulin_core.Ext] in
theorem Has.less {R own n H P H' P'} {r : Run ε ω} (h : Has R own n H P r) (a : ∀ k < n, H' k → H k) (b : ∀ k < n, P' k → P k) : Has R own n H' P' r :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => let ⟨⟨x, m, f⟩, y, m', g⟩ := h.2.2.2 k hk; ⟨⟨x, m, fun p => f (a k hk p)⟩, y, m', fun p => g (b k hk p)⟩⟩
theorem filled {α : Type} {l : List (Option α)} {k i v} {H : Prop} (h : ∃ x ∈ l[i]?, H → x.isSome) : ∃ x ∈ (l.set k (some v))[i]?, H ∨ i = k → x.isSome := by
  obtain ⟨x, m, f⟩ := h
  by_cases e : k = i
  · subst e; exact ⟨some v, by simp [(List.getElem?_eq_some_iff.1 m).1], fun _ => rfl⟩
  · exact ⟨x, by rw [List.getElem?_set_ne e]; exact m, fun p => f (p.resolve_right fun c => e c.symm)⟩
variable {R own n : ℕ} {H P : ℕ → Prop} {r : Run ε ω}
theorem toward (h : Has R own n H P r) (k round turn) :
    Only (r.toward G K k round turn) fun x => Has R own n H (fun i => P i ∨ i = k ∧ round = proves (Grows own (partner own k))) x.2 := by
  unfold Run.toward
  refine skip fun key => ?_
  dsimp only
  split
  swap; exact refused
  rw [h.2.1]
  refine skip fun out => both (fun c => skip fun _ => skip fun _ => skip fun ⟨_, _, _⟩ => skip fun _ => ret ?_) fun c => ret ?_
  · exact ⟨h.1, h.2.1, h.2.2.1, fun i hi => ⟨(h.2.2.2 i hi).1, let ⟨x, m, f⟩ := filled (k := k) (h.2.2.2 i hi).2; ⟨x, m, fun p => f (p.imp_right (·.1))⟩⟩⟩
  · exact Has.less (r := { r with ends := _ }) h (fun _ _ p => p) fun _ _ p => p.resolve_right fun q => c q.2
theorem answer (h : Has R own n H P r) (k inner) : Only (r.answer G K k inner) fun x => Has R own n (fun i => H i ∨ i = k ∧ R = proves (Grows (partner own k) own))
    (fun i => P i ∨ i = k ∧ R + 1 = proves (Grows own (partner own k))) x.2 := by
  have top (g : Prop) : proves g ≤ 18 := by unfold proves; split <;> omega
  have next {H'} {s : Run ε ω} (p : Has R own n H' P s) {t} : Only (if s.round < 18 then s.toward G K k (s.round + 1) t else pure ([], s))
      fun x => Has R own n H' (fun i => P i ∨ i = k ∧ R + 1 = proves (Grows own (partner own k))) x.2 := by
    rw [p.1]
    exact both (fun _ => toward p _ _ _) fun c => ret (p.less (fun _ _ q => q) fun _ _ q => q.resolve_right fun u => by have := top (Grows own (partner own k)); omega)
  unfold Run.answer
  dsimp only
  split
  · split
    swap; exact refused
    refine skip fun _ => skip fun v => Only.bind (P := Has R own n (fun i => H i ∨ i = k ∧ R = proves (Grows (partner own k) own)) P) (ret ?_) fun _ q => next q
    exact ⟨h.1, h.2.1, h.2.2.1, fun i hi => ⟨let ⟨x, m, f⟩ := filled (k := k) (h.2.2.2 i hi).1; ⟨x, m, fun p => f (p.imp_right (·.1))⟩, (h.2.2.2 i hi).2⟩⟩
  · next c => exact next (h.less (fun _ _ p => p.resolve_right fun q => c (by rw [h.1, h.2.1]; exact q.2)) fun _ _ p => p)
omit [moulin_core.Ext] in
theorem each {I : ℕ → Run ε ω → Prop} {step : Run ε ω → ℕ → Go (Bytes × Run ε ω)} {out} (hs : ∀ k s, I k s → Only (step s k) fun x => I (k + 1) x.2) (h : I 0 r) :
    Only (r.each out step) fun x => I (r.ask.N - 1) x.2 := by
  unfold Run.each
  induction r.ask.N - 1 with
  | zero => exact ret h
  | succ m ih =>
    rw [List.range_succ, List.foldlM_append]
    refine ih.bind fun x p => ?_
    rw [List.foldlM_cons]
    exact ((hs m x.2 p).map (Q := fun x => I (m + 1) x.2) fun _ q => q).bind fun _ q => ret q
/-- What is in hand in round R. -/
abbrev At (R' R own n : ℕ) (r : Run ε ω) := Has R' own n (fun k => proves (Grows (partner own k) own) < R) (fun k => proves (Grows own (partner own k)) ≤ R) r
theorem onLinks (h : At R R own n r) (b y s) : Only (r.onLinks O E G K b y s) fun x => At R (R + 1) own n x.2 := by
  have next {s : Run ε ω} (p : At R R own n s) {out} {opened : List Bytes} : Only (do
      let (out, r) ← s.each out fun r k => r.answer G K k opened[k]!
      pure (if r.round < 18 then (out, r) else { r with ends := [], samples := [] }.send O E 19 [r.rnds.getD 0 []])) fun x => At R (R + 1) own n x.2 := by
    refine (each (I := fun i => Has R own n (fun k => proves (Grows (partner own k) own) < R ∨ k < i ∧ R = proves (Grows (partner own k) own))
      fun k => proves (Grows own (partner own k)) ≤ R ∨ k < i ∧ R + 1 = proves (Grows own (partner own k))) (fun k t q => ?_) ?_).bind fun ⟨_, t⟩ q => ret ?_
    · refine mono (answer q k _) fun x u => u.less (fun i _ p => ?_) fun i _ p => ?_
      · by_cases e : i = k
        · subst e; exact p.elim (fun a => .inl (.inl a)) fun a => .inr ⟨rfl, a.2⟩
        · exact .inl (p.imp_right fun a => ⟨by omega, a.2⟩)
      · by_cases e : i = k
        · subst e; exact p.elim (fun a => .inl (.inl a)) fun a => .inr ⟨rfl, a.2⟩
        · exact .inl (p.imp_right fun a => ⟨by omega, a.2⟩)
    · exact p.less (fun _ _ a => a.resolve_right (by omega)) fun _ _ a => a.resolve_right (by omega)
    · rw [p.2.2.1] at q
      have : At R (R + 1) own n t := q.less (fun _ _ _ => by omega) fun _ _ _ => by omega
      split <;> exact this
  unfold Run.onLinks
  dsimp only
  split
  swap; exact refused
  exact Only.ite (Only.bind (P := fun x => At R R own n x.2) (skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun ⟨_, _⟩ => ret h) fun ⟨_, _⟩ q => next q) (next h)
theorem deal (hp : r.π.place < r.ask.N) (l y) : Only (r.deal G K l y) fun x => At r.round 11 r.π.place (r.ask.N - 1) x.2 := by
  have low (g : Prop) : 15 ≤ proves g := by unfold proves; split <;> omega
  refine skip fun _ => skip fun ⟨_, _⟩ => skip fun _ => (drawn_is _).bind fun ends e => ?_
  have len : ends.length = r.ask.N - 1 := by
    rw [mapM_size e, GlazeLasting.Setup.Ask.others, List.length_erase_of_mem (List.mem_range.2 hp), List.length_range]
  refine mono (each (I := fun _ => Has r.round r.π.place (r.ask.N - 1) (fun _ => False) fun _ => False) (fun k t q => ?_) ?_)
    fun x u => u.less (fun i _ p => ?_) fun i _ p => ?_
  · exact mono (toward q k 11 []) fun x u => u.less (fun _ _ p => p) fun _ _ p => p.elim
  · exact ⟨rfl, rfl, rfl, fun k hk => ⟨⟨none, by simp [len, hk], False.elim⟩, none, by simp [len, hk], False.elim⟩⟩
  · have := low (Grows (partner r.π.place i) r.π.place); omega
  · have := low (Grows r.π.place (partner r.π.place i)); omega
attribute [local irreducible] Run.onLinks Run.deal Run.engine Run.handOver Run.claim Run.claimed Run.tie Run.tied Run.store in
theorem taken {ready y} (hp : r.π.place < r.ask.N) (h : InHand r) : Only (r.take O E plan G K ready y) fun z => ∀ s ∈ z.2, s.round = r.round + 1 ∧ InHand s := by
  have out {x : Go (Bytes × Run ε ω)} (c : r.round < 10 ∨ 19 ≤ r.round) : Only ((fun x => (Step.send x.1, some { x.2 with round := r.round + 1 })) <$> x)
      fun z => ∀ s ∈ z.2, s.round = r.round + 1 ∧ InHand s := by
    rw [map_eq_pure_bind]; exact skip fun _ => ret (by rintro _ ⟨⟩; exact ⟨rfl, fun a => by dsimp only at a; omega⟩)
  have next {x : Go (Bytes × Run ε ω)} {R'} (p : Only x fun x => At R' (r.round + 1) r.π.place (r.ask.N - 1) x.2) :
      Only ((fun x => (Step.send x.1, some { x.2 with round := r.round + 1 })) <$> x) fun z => ∀ s ∈ z.2, s.round = r.round + 1 ∧ InHand s :=
    p.map fun x q => by rintro _ ⟨⟩; exact ⟨rfl, fun _ k hk => by dsimp only at hk ⊢; rw [q.2.1]; exact q.2.2.2 k (q.2.2.1 ▸ hk)⟩
  have now (c : 11 ≤ r.round ∧ r.round ≤ 19) : At r.round r.round r.π.place (r.ask.N - 1) r := ⟨rfl, rfl, rfl, h c⟩
  unfold Run.take
  dsimp only
  split
  swap; exact refused
  refine skip fun _ => both (fun c => next (onLinks (now ⟨c.1, by omega⟩) _ _ _)) fun c => skip fun ⟨l, ch⟩ => ?_
  dsimp only
  refine both (fun _ => out (by omega)) fun _ => both (fun _ => out (by omega)) fun _ => both (fun e => ?_) fun _ => both (fun e => ?_) fun _ =>
    both (fun _ => out (by omega)) fun _ => both (fun _ => out (by omega)) fun _ => both (fun _ => out (by omega)) fun _ => both (fun _ => out (by omega)) fun _ => ?_
  · refine next (R' := r.round) ?_
    rw [show r.round + 1 = 11 by omega]
    exact deal (r := { r with ch }) hp _ _
  · have a : At r.round r.round r.π.place (r.ask.N - 1) { r with ch, samples := l.common.getD 0 [] } := now (by omega)
    exact next (onLinks a _ _ _)
  rw [map_eq_pure_bind]; exact skip fun _ => ret fun _ e => nomatch e
omit [moulin_core.Ext] in
theorem opens : Opens := by
  intro _ ε ω O E plan G K μ ready
  refine ⟨fun a y count fresh z e => ?_, fun r y z sized n h => (taken (by rw [n.2.1, n.2.2.2.1]; exact sized.2.2.2.2) h).run z, fun r h e k hk => ?_⟩
  · unfold Run.start at e
    simp only [need] at e
    split_ifs at e <;> cases e
    exact fun a => absurd a.1 (by show ¬ 11 ≤ 0; omega)
  · have top (g : Prop) : proves g ≤ 18 := by unfold proves; split <;> omega
    obtain ⟨⟨x, m, f⟩, y, m', g⟩ := h (by omega) k hk
    obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 (f (by have := top (Grows (partner r.π.place k) r.π.place); omega))
    obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 (g (by have := top (Grows r.π.place (partner r.π.place k)); omega))
    exact ⟨⟨v, m⟩, p, m'⟩
end Refine.GlazeSamples.Setup.Hand
