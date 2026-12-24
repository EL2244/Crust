import Freshet.Proof.Views.HideRel
import Freshet.Proof.Views.HideSpan
/-! # Two locks: the coupling of the two runs, move by move

Between moves the run with lock calls and the named run keep the same step state, related tables (`RelC`), the
game's flag down, and the facts of `MInv`: the lock's reads are the honest rows, the keys of full digests and the
second lock's rows; the checks of honest notarize votes and the pads of honest finalize votes are names; salt points are
marked only for full digests; and the digests, multipliers and tables of honest votes are in the table. A move keeps
this, or the named run becomes bad (`moveC`); so the game's flag is up only where the named run is bad (`la_le_ln`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The honest rows of the first lock, the keys of full digests, and the honest rows of the second lock, in view `v`. -/
def Seen (s : State St) (T : PTab St) (v : ℕ) : Set (Module.Dual St.F (Free St)) :=
  {r | ∃ i M dig c α, i ∉ St.C ∧ s.v1 i v = some (M, dig, c) ∧ T (.g (.mult dig)) = some α ∧ r = fstFun α (St.x i)} ∪
  {r | ∃ dig α, St.D ≤ (notarizers s v dig).card ∧ T (.g (.mult dig)) = some α ∧ r = fstFun α 0} ∪
  {r | ∃ i M, i ∉ St.C ∧ s.v3 i v = some M ∧ r = sndFun (St.x i)}

/-- **The facts kept between moves.** -/
structure MInv (s : State St) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ) : Prop where
  locks : LocksInv σA.2.1 σA.2.2 s
  honest : ∀ i v, i ∈ St.C → s.v1 i v = none ∧ s.v3 i v = none
  reads : ∀ v, ∀ r ∈ τ.2.seen v, r ∈ Submodule.span St.F (Seen s σA.1 v)
  keys : ∀ v dig α, St.D ≤ (notarizers s v dig).card → σA.1 (.g (.mult dig)) = some α →
    fstFun α 0 ∈ Lin.spanOf (τ.2.seen v)
  marked : ∀ d φq, GIn.salt d φq ∈ τ.1.marked → ∃ v, St.D ≤ (notarizers s v d).card
  v1dig : ∀ i v M dig c, s.v1 i v = some (M, dig, c) → St.view M = v ∧ (σA.1 (.g (.mult dig))).isSome ∧
    ∃ tab ent, s.tabs i (v / St.L) = some (tab, ent) ∧ σA.1 (.g (.digest (List.ofFn tab ++ M))) = some dig
  tabs : ∀ i κ tab ent, s.tabs i κ = some (tab, ent) → ∃ ex ents, ents κ = ent ∧ σA.1 (.g (.table ex ents)) = some tab
  checks : ∀ i v M dig c, s.v1 i v = some (M, dig, c) → ∃ α, τ.1.TN (.check, dig, i) = some (c, v, α)
  pads : ∀ i v M, s.v3 i v = some M → ∃ dig a, digOf (absS σA.2.1 σA.2.2 s) σA.1 i v M = some dig ∧
    τ.1.TN (.pad, dig, i) = some (a, v, 0)
  fin : ∀ i v M, s.v3 i v = some M → ∃ dig, digOf (absS σA.2.1 σA.2.2 s) σA.1 i v M = some dig ∧
    St.D ≤ (notarizers s v dig).card ∧ ∀ j M', s.v3 j v = some M' → M' = M
  rows : ∀ i v M dig c α, s.v1 i v = some (M, dig, c) → σA.1 (.g (.mult dig)) = some α →
    fstFun α (St.x i) ∈ τ.2.seen v
  padNames : ∀ dig i a v α, τ.1.TN (.pad, dig, i) = some (a, v, α) → s.v3 i v ≠ none
  v1locks : ∀ i v x, s.v1 i v = some x → s.locks v ≠ none
  chkSep : ∀ dig j c v α, j ∉ St.C → τ.1.TN (.check, dig, j) = some (c, v, α) →
    (fstFun α 0 ∉ Lin.spanOf (τ.2.seen v) ∨ St.D ≤ (notarizers s v dig).card) →
    ∀ e, e ≠ elemN σA.2.1 σA.2.2 (.check, dig, j) v α → σA.1 (.g (.check dig j e)) ≠ some c
  chkFull : ∀ dig j v α, j ∉ St.C → St.D ≤ (notarizers s v dig).card → σA.1 (.g (.mult dig)) = some α →
    τ.1.TN (.check, dig, j) = none → σA.1 (.g (.check dig j (elemN σA.2.1 σA.2.2 (.check, dig, j) v α))) = none
  chkMarked : ∀ d j e, GIn.check d j e ∈ τ.1.marked → ∃ v, St.D ≤ (notarizers s v d).card

/-- **The relation between moves.** -/
def RelM (u : LA St) (w : LN St) : Prop := u.1 = w.1 ∧ ¬ u.2.2 ∧ RelC u.2.1 w.2 ∧ MInv u.1 u.2.1 w.2

theorem coupled_support {α β : Type} {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β}
    (c : Coupled Rel 1 0 p p') (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Rel a b → Rel' a b) : Coupled Rel' 1 0 p p' := by
  intro F F' h1 hF
  have c' := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ p'.support then F' b else ⊤)
    (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b hr => by
      split_ifs with ha hb
      · exact hF a b (h a ha b hb hr)
      · exact le_top
      · exact zero_le
      · exact zero_le
  have e1 : mean p (fun a => if a ∈ p.support then F a else 0) = mean p F :=
    mean_congr p fun a ha => by simp [ha]
  have e2 : mean p' (fun b => if b ∈ p'.support then F' b else ⊤) = mean p' F' :=
    mean_congr p' fun b hb => by simp [hb]
  rwa [e1, e2] at c'

/-- **A move from the coupling of its lock calls**: where the calls are well formed, and on related outcomes the game's
flag stays down and the facts are kept. -/
theorem moveC_gen (a : Rho × Mat) (x : Move St) (u : LA St) (w : LN St) (hM : RelM u w)
    (hwf : AllWF (hostA St) WFC (stepL St a x u.1) u.2.1)
    (hpost : ∀ r ∈ (lawWith (hostA St) (stepL St a x u.1) u.2.1).support,
      ∀ r' ∈ (lawWith (Lin.both (hostNB St)) ((stepL St a x u.1).via tB) w.2).support, r.1 = r'.1 → RelC r.2 r'.2 →
      ¬ BadT r'.2 →
      ¬ badStep x (absS u.2.1.2.1 u.2.1.2.2 u.1) u.2.1.1 (absS r.2.2.1 r.2.2.2 r.1.2) r.2.1 ∧ MInv r.1.2 r.2 r'.2) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelM r.2 r'.2) ∨ BadN r'.2) 1 0 (hLA St a x u) (hLN St a x w) := by
  obtain ⟨e, hfl, hR, -⟩ := hM
  have c := coupledL (stepL St a x u.1) u.2.1 w.2 hwf (Or.inl hR)
  rw [e] at c hpost
  simp only [hLA, hLN]
  rw [e]
  refine Coupled.map ?_
  refine coupled_support c fun r hr r' hr' h => ?_
  rcases h with ⟨e1, e2⟩ | hb
  · by_cases hb : BadT r'.2
    · exact Or.inr hb
    · obtain ⟨hs, hI⟩ := hpost r hr r' hr' e1 e2 hb
      refine Or.inl ⟨by rw [e1], by rw [e1], fun h => h.elim hfl hs, e2, by rw [← e1]; exact hI⟩
  · exact Or.inr hb

theorem digOf_mono {s s' : State St} {T T' : PTab St} (hs : s'.tabs = s.tabs) (hE : ExtT T T') {i : Fin St.N} {v : ℕ}
    {M : Bytes} {d : Dig} (h : digOf s T i v M = some d) : digOf s' T' i v M = some d := by
  unfold digOf at h ⊢
  rw [hs]
  split at h
  · exact hE _ _ h
  · cases h

theorem span_mono_set {S S' : Set (Module.Dual St.F (Free St))} (h : S ⊆ S') {r : Module.Dual St.F (Free St)}
    (hr : r ∈ Submodule.span St.F S) : r ∈ Submodule.span St.F S' := Submodule.span_mono h hr

/-- **The facts stay** when the votes, tables and polynomials of the step stay, the table grows, and the names, marks
and reads stay. -/
theorem minv_gen {s s' : State St} {T T' : PTab St} {ψs ψs' : ℕ → Option (Known St)} {φs φs' : ℕ → Option (Free St)}
    {τ τ' : NB St × Lin.LState St.F (Free St) ℕ} (hI : MInv s (T, ψs, φs) τ) (h1 : s'.v1 = s.v1) (h3 : s'.v3 = s.v3)
    (ht : s'.tabs = s.tabs) (hl : LocksInv ψs' φs' s') (hE : ExtT T T') (hTN : τ'.1.TN = τ.1.TN)
    (hmk : τ'.1.marked = τ.1.marked) (hgrow : ∀ v r, r ∈ τ.2.seen v → r ∈ τ'.2.seen v)
    (hspan : ∀ v, Lin.spanOf (τ'.2.seen v) = Lin.spanOf (τ.2.seen v)) (hD1 : 0 < St.D)
    (hchk : ∀ dig j e, T' (.g (.check dig j e)) = T (.g (.check dig j e)))
    (helem : ∀ v, ψs v ≠ none → ψs' v = ψs v ∧ φs' v = φs v) (hdealt : ∀ n a v α, τ.1.TN n = some (a, v, α) → ψs v ≠ none)
    (hll : ∀ v, s.locks v ≠ none → s'.locks v ≠ none) : MInv s' (T', ψs', φs') τ' := by
  have hn : ∀ v d, notarizers s' v d = notarizers s v d := fun v d => by simp [notarizers, h1]
  have hSeen : ∀ v, Seen s T v ⊆ Seen s' T' v := by
    intro v r hr
    rcases hr with (⟨i, M, dig, c, α, hi, hv, hm, rfl⟩ | ⟨dig, α, hD, hm, rfl⟩) | ⟨i, M, hi, hv, rfl⟩
    · exact Or.inl (Or.inl ⟨i, M, dig, c, α, hi, by rw [h1]; exact hv, hE _ _ hm, rfl⟩)
    · exact Or.inl (Or.inr ⟨dig, α, by rw [hn]; exact hD, hE _ _ hm, rfl⟩)
    · exact Or.inr ⟨i, M, hi, by rw [h3]; exact hv, rfl⟩
  refine ⟨fun v => ?_, fun i v hi => ?_, fun v r hr => ?_, fun v dig α hD hm => ?_, fun d φq hd => ?_,
    fun i v M dig c hv => ?_, fun i κ tab ent hte => ?_, fun i v M dig c hv => ?_, fun i v M hv => ?_,
    fun i v M hv => ?_, fun i v M dig c α hv hm => ?_, fun dig i b v α hp => ?_, fun i v x hx => ?_,
    fun dig j c v α hj0 hN hP e he => ?_, fun dig j v α hj hD hm hN => ?_, fun d j e hd => ?_⟩
  · exact hl v
  · rw [h1, h3]; exact hI.honest i v hi
  · have h1' : r ∈ Lin.spanOf (τ'.2.seen v) := Submodule.subset_span hr
    rw [hspan] at h1'
    have h2' : Lin.spanOf (τ.2.seen v) ≤ Submodule.span St.F (Seen s T v) :=
      Submodule.span_le.2 fun r hr => hI.reads v r hr
    exact Submodule.span_mono (hSeen v) (h2' h1')
  · rw [hn] at hD
    obtain ⟨i, hi⟩ : ∃ i, i ∈ notarizers s v dig := card_pos.1 (lt_of_lt_of_le hD1 hD)
    simp only [notarizers, mem_filter, mem_univ, true_and] at hi
    obtain ⟨-, M, c, hv⟩ := hi
    obtain ⟨-, hmul, -⟩ := hI.v1dig i v M dig c hv
    obtain ⟨α', hα'⟩ := Option.isSome_iff_exists.1 hmul
    have e : α' = α := by
      have := hE _ _ hα'; simp only at hm; rw [hm] at this; exact (Option.some.inj this).symm
    subst e
    rw [hspan]; exact hI.keys v dig α' hD hα'
  · rw [hmk] at hd; obtain ⟨v, hv⟩ := hI.marked d φq hd; exact ⟨v, by rw [hn]; exact hv⟩
  · rw [h1] at hv
    obtain ⟨hview, hmul, tab, ent, htab, hdig⟩ := hI.v1dig i v M dig c hv
    refine ⟨hview, ?_, tab, ent, by rw [ht]; exact htab, hE _ _ hdig⟩
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hmul
    show (T' (.g (.mult dig))).isSome = true
    rw [hE _ _ hα]; rfl
  · rw [ht] at hte
    obtain ⟨ex, ents, he, hT⟩ := hI.tabs i κ tab ent hte
    exact ⟨ex, ents, he, hE _ _ hT⟩
  · rw [h1] at hv; rw [hTN]; exact hI.checks i v M dig c hv
  · rw [h3] at hv
    obtain ⟨dig, b, hd, hp⟩ := hI.pads i v M hv
    exact ⟨dig, b, digOf_mono (s := absS ψs φs s) (by simp [absS, ht]) hE hd, by rw [hTN]; exact hp⟩
  · rw [h3] at hv
    obtain ⟨dig, hd, hD, hall⟩ := hI.fin i v M hv
    exact ⟨dig, digOf_mono (s := absS ψs φs s) (by simp [absS, ht]) hE hd, by rw [hn]; exact hD,
      fun j M' hj => hall j M' (by rw [← h3]; exact hj)⟩
  · rw [h1] at hv
    obtain ⟨-, hmul, -⟩ := hI.v1dig i v M dig c hv
    obtain ⟨α', hα'⟩ := Option.isSome_iff_exists.1 hmul
    have e : α' = α := by
      have := hE _ _ hα'; simp only at hm; rw [hm] at this; exact (Option.some.inj this).symm
    subst e
    exact hgrow _ _ (hI.rows i v M dig c α' hv hα')
  · rw [hTN] at hp; rw [h3]; exact hI.padNames dig i b v α hp
  · rw [h1] at hx; exact hll v (hI.v1locks i v x hx)
  · rw [hTN] at hN
    have hv : ψs v ≠ none := hdealt _ c v α hN
    have hel : elemN ψs' φs' (.check, dig, j) v α = elemN ψs φs (.check, dig, j) v α := by
      simp only [elemN, elemAt, (helem v hv).1, (helem v hv).2]
    rw [hel] at he; simp only; rw [hchk]
    refine hI.chkSep dig j c v α hj0 hN ?_ e he
    rw [hspan, hn] at hP; exact hP
  · rw [hn] at hD; rw [hTN] at hN
    obtain ⟨i, hi⟩ : ∃ i, i ∈ notarizers s v dig := card_pos.1 (lt_of_lt_of_le hD1 hD)
    simp only [notarizers, mem_filter, mem_univ, true_and] at hi
    obtain ⟨-, M, c', hv⟩ := hi
    have hl := hI.v1locks i v _ hv
    have hψ : ψs v ≠ none := by
      rcases hI.locks v with ⟨h0, -⟩ | ⟨ψ, φ, -, h2, -⟩
      · exact absurd h0 hl
      · simp only at h2; rw [h2]; simp
    have hel : elemN ψs' φs' (.check, dig, j) v α = elemN ψs φs (.check, dig, j) v α := by
      simp only [elemN, elemAt, (helem v hψ).1, (helem v hψ).2]
    obtain ⟨-, hmul, -⟩ := hI.v1dig i v M dig c' hv
    obtain ⟨α', hα'⟩ := Option.isSome_iff_exists.1 hmul
    have e' : α' = α := by
      have := hE _ _ hα'; simp only at hm; rw [hm] at this; exact (Option.some.inj this).symm
    subst e'
    simp only
    rw [hel, hchk]
    exact hI.chkFull dig j v α' hj hD hα' hN
  · rw [hmk] at hd; obtain ⟨v, hv⟩ := hI.chkMarked d j e hd; exact ⟨v, by rw [hn]; exact hv⟩

/-- `minv_gen` with the two facts of checks given for the new state. -/
theorem minv_gen' {s s' : State St} {T T' : PTab St} {ψs ψs' : ℕ → Option (Known St)} {φs φs' : ℕ → Option (Free St)}
    {τ τ' : NB St × Lin.LState St.F (Free St) ℕ} (hI : MInv s (T, ψs, φs) τ) (h1 : s'.v1 = s.v1) (h3 : s'.v3 = s.v3)
    (ht : s'.tabs = s.tabs) (hl : LocksInv ψs' φs' s') (hE : ExtT T T') (hTN : ∀ n x, τ.1.TN n = some x → τ'.1.TN n = some x)
    (hTNp : ∀ dig i x, τ'.1.TN (.pad, dig, i) = some x → τ.1.TN (.pad, dig, i) = some x)
    (hmk : τ'.1.marked = τ.1.marked) (hgrow : ∀ v r, r ∈ τ.2.seen v → r ∈ τ'.2.seen v)
    (hspan : ∀ v, Lin.spanOf (τ'.2.seen v) = Lin.spanOf (τ.2.seen v)) (hD1 : 0 < St.D)
    (hcs : ∀ dig j c v α, j ∉ St.C → τ'.1.TN (.check, dig, j) = some (c, v, α) →
      (fstFun α 0 ∉ Lin.spanOf (τ'.2.seen v) ∨ St.D ≤ (notarizers s' v dig).card) →
      ∀ e, e ≠ elemN ψs' φs' (.check, dig, j) v α → T' (.g (.check dig j e)) ≠ some c)
    (hcf : ∀ dig j v α, j ∉ St.C → St.D ≤ (notarizers s' v dig).card → T' (.g (.mult dig)) = some α →
      τ'.1.TN (.check, dig, j) = none → T' (.g (.check dig j (elemN ψs' φs' (.check, dig, j) v α))) = none)
    (hll : ∀ v, s.locks v ≠ none → s'.locks v ≠ none) : MInv s' (T', ψs', φs') τ' := by
  have hn : ∀ v d, notarizers s' v d = notarizers s v d := fun v d => by simp [notarizers, h1]
  have hSeen : ∀ v, Seen s T v ⊆ Seen s' T' v := by
    intro v r hr
    rcases hr with (⟨i, M, dig, c, α, hi, hv, hm, rfl⟩ | ⟨dig, α, hD, hm, rfl⟩) | ⟨i, M, hi, hv, rfl⟩
    · exact Or.inl (Or.inl ⟨i, M, dig, c, α, hi, by rw [h1]; exact hv, hE _ _ hm, rfl⟩)
    · exact Or.inl (Or.inr ⟨dig, α, by rw [hn]; exact hD, hE _ _ hm, rfl⟩)
    · exact Or.inr ⟨i, M, hi, by rw [h3]; exact hv, rfl⟩
  refine ⟨fun v => ?_, fun i v hi => ?_, fun v r hr => ?_, fun v dig α hD hm => ?_, fun d φq hd => ?_,
    fun i v M dig c hv => ?_, fun i κ tab ent hte => ?_, fun i v M dig c hv => ?_, fun i v M hv => ?_,
    fun i v M hv => ?_, fun i v M dig c α hv hm => ?_, fun dig i b v α hp => ?_, fun i v x hx => ?_,
    hcs, hcf, fun d j e hd => ?_⟩
  · exact hl v
  · rw [h1, h3]; exact hI.honest i v hi
  · have h1' : r ∈ Lin.spanOf (τ'.2.seen v) := Submodule.subset_span hr
    rw [hspan] at h1'
    have h2' : Lin.spanOf (τ.2.seen v) ≤ Submodule.span St.F (Seen s T v) :=
      Submodule.span_le.2 fun r hr => hI.reads v r hr
    exact Submodule.span_mono (hSeen v) (h2' h1')
  · rw [hn] at hD
    obtain ⟨i, hi⟩ : ∃ i, i ∈ notarizers s v dig := card_pos.1 (lt_of_lt_of_le hD1 hD)
    simp only [notarizers, mem_filter, mem_univ, true_and] at hi
    obtain ⟨-, M, c, hv⟩ := hi
    obtain ⟨-, hmul, -⟩ := hI.v1dig i v M dig c hv
    obtain ⟨α', hα'⟩ := Option.isSome_iff_exists.1 hmul
    have e : α' = α := by
      have := hE _ _ hα'; simp only at hm; rw [hm] at this; exact (Option.some.inj this).symm
    subst e
    rw [hspan]; exact hI.keys v dig α' hD hα'
  · rw [hmk] at hd; obtain ⟨v, hv⟩ := hI.marked d φq hd; exact ⟨v, by rw [hn]; exact hv⟩
  · rw [h1] at hv
    obtain ⟨hview, hmul, tab, ent, htab, hdig⟩ := hI.v1dig i v M dig c hv
    refine ⟨hview, ?_, tab, ent, by rw [ht]; exact htab, hE _ _ hdig⟩
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hmul
    show (T' (.g (.mult dig))).isSome = true
    rw [hE _ _ hα]; rfl
  · rw [ht] at hte
    obtain ⟨ex, ents, he, hT⟩ := hI.tabs i κ tab ent hte
    exact ⟨ex, ents, he, hE _ _ hT⟩
  · rw [h1] at hv; obtain ⟨α, hα⟩ := hI.checks i v M dig c hv; exact ⟨α, hTN _ _ hα⟩
  · rw [h3] at hv
    obtain ⟨dig, b, hd, hp⟩ := hI.pads i v M hv
    exact ⟨dig, b, digOf_mono (s := absS ψs φs s) (by simp [absS, ht]) hE hd, hTN _ _ hp⟩
  · rw [h3] at hv
    obtain ⟨dig, hd, hD, hall⟩ := hI.fin i v M hv
    exact ⟨dig, digOf_mono (s := absS ψs φs s) (by simp [absS, ht]) hE hd, by rw [hn]; exact hD,
      fun j M' hj => hall j M' (by rw [← h3]; exact hj)⟩
  · rw [h1] at hv
    obtain ⟨-, hmul, -⟩ := hI.v1dig i v M dig c hv
    obtain ⟨α', hα'⟩ := Option.isSome_iff_exists.1 hmul
    have e : α' = α := by
      have := hE _ _ hα'; simp only at hm; rw [hm] at this; exact (Option.some.inj this).symm
    subst e
    exact hgrow _ _ (hI.rows i v M dig c α' hv hα')
  · rw [h3]; exact hI.padNames dig i b v α (hTNp _ _ _ hp)
  · rw [h1] at hx; exact hll v (hI.v1locks i v x hx)
  · rw [hmk] at hd; obtain ⟨v, hv⟩ := hI.chkMarked d j e hd; exact ⟨v, by rw [hn]; exact hv⟩

theorem minv_mono {s s' : State St} {T T' : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τ τ' : NB St × Lin.LState St.F (Free St) ℕ} (hI : MInv s (T, ψs, φs) τ) (h1 : s'.v1 = s.v1) (h3 : s'.v3 = s.v3)
    (ht : s'.tabs = s.tabs) (hl : s'.locks = s.locks) (hE : ExtT T T') (hTN : τ'.1.TN = τ.1.TN)
    (hmk : τ'.1.marked = τ.1.marked) (hseen : τ'.2.seen = τ.2.seen) (hD1 : 0 < St.D)
    (hchk : ∀ dig j e, T' (.g (.check dig j e)) = T (.g (.check dig j e)))
    (hdealt : ∀ n a v α, τ.1.TN n = some (a, v, α) → ψs v ≠ none) : MInv s' (T', ψs, φs) τ' :=
  minv_gen hI h1 h3 ht (fun v => by have := hI.locks v; simp only at this ⊢; rw [hl]; exact this) hE hTN hmk
    (fun v r h => by rw [hseen]; exact h) (fun v => by rw [hseen]) hD1 hchk (fun _ _ => ⟨rfl, rfl⟩) hdealt
    (fun v h => by rw [hl]; exact h)

theorem digOf_congr {s s' : State St} {T T' : PTab St} (hE : ExtT T T') {i : Fin St.N} {v : ℕ} {M : Bytes} {d : Dig}
    (h : digOf s T i v M = some d) (ht : s.tabs i (v / St.L) ≠ none → s'.tabs i (v / St.L) = s.tabs i (v / St.L)) :
    digOf s' T' i v M = some d := by
  unfold digOf at h ⊢
  rcases hs : s.tabs i (v / St.L) with _ | ⟨tab, ent⟩
  · rw [hs] at h; cases h
  · rw [hs] at h; rw [ht (by rw [hs]; simp), hs]; exact hE _ _ h

/-- **The facts stay when a party's table of a key is shown**, from its table digest in the table. -/
theorem minv_tabs {s s' : State St} {T T' : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τ τ' : NB St × Lin.LState St.F (Free St) ℕ} (hI : MInv s (T, ψs, φs) τ) (h1 : s'.v1 = s.v1) (h3 : s'.v3 = s.v3)
    (hl : s'.locks = s.locks) (ht : ∀ j κ, s.tabs j κ ≠ none → s'.tabs j κ = s.tabs j κ)
    (hnew : ∀ j κ tab ent, s'.tabs j κ = some (tab, ent) → s.tabs j κ = none →
      ∃ ex ents, ents κ = ent ∧ T' (.g (.table ex ents)) = some tab)
    (hE : ExtT T T') (hTN : τ'.1.TN = τ.1.TN)
    (hmk : τ'.1.marked = τ.1.marked) (hseen : τ'.2.seen = τ.2.seen) (hD1 : 0 < St.D)
    (hchk : ∀ dig j e, T' (.g (.check dig j e)) = T (.g (.check dig j e)))
    (hdealt : ∀ n a v α, τ.1.TN n = some (a, v, α) → ψs v ≠ none) : MInv s' (T', ψs, φs) τ' := by
  -- the same facts with the old tables, then the tables
  have base := minv_mono (s' := { s' with tabs := s.tabs }) hI h1 h3 rfl hl hE hTN hmk hseen hD1 hchk hdealt
  refine ⟨base.locks, base.honest, base.reads, base.keys, base.marked, fun i v M dig c hv => ?_, fun i κ tab ent hte => ?_,
    base.checks, fun i v M hv => ?_, fun i v M hv => ?_, base.rows, base.padNames, base.v1locks, base.chkSep,
    base.chkFull, base.chkMarked⟩
  · obtain ⟨hview, hmul, tab, ent, htab, hdig⟩ := base.v1dig i v M dig c hv
    exact ⟨hview, hmul, tab, ent, by rw [ht _ _ (by simp only at htab; rw [htab]; simp)]; exact htab, hdig⟩
  · by_cases h0 : s.tabs i κ = none
    · exact hnew i κ tab ent hte h0
    · rw [ht i κ h0] at hte; exact base.tabs i κ tab ent hte
  · obtain ⟨dig, b, hd, hp⟩ := base.pads i v M hv
    exact ⟨dig, b, digOf_congr (fun _ _ h => h) hd fun h => by simp only [absS] at h ⊢; exact ht _ _ h, hp⟩
  · obtain ⟨dig, hd, hD, hall⟩ := base.fin i v M hv
    exact ⟨dig, digOf_congr (fun _ _ h => h) hd fun h => by simp only [absS] at h ⊢; exact ht _ _ h, hD, hall⟩

theorem badN_stays (a : Rho × Mat) (x : Move St) (w : LN St) (h : BadN w) : ∀ r ∈ (hLN St a x w).support, BadN r.2 := by
  intro r hr
  simp only [hLN, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  rcases h with h | ⟨v, hv⟩
  · exact Or.inl (coll_mono _ w.2 h y hy)
  · exact Or.inr ⟨v, lt_of_lt_of_le hv (hits_mono _ w.2 y hy v)⟩

theorem relM_start (hV : St.Valid) : RelM (laStart St) (lnStart St) := by
  refine ⟨rfl, id, ⟨rfl, rfl, fun v => ⟨fun _ => rfl, fun _ => rfl⟩, fun z b h => by simp [lnStart, NB.empty] at h,
    fun z b h => by simp [laStart] at h, fun n a v α h => by simp [lnStart, NB.empty] at h,
    fun n a v α h => by simp [lnStart, NB.empty] at h, fun _ => ?_⟩, ?_⟩
  · refine ⟨fun b b' d h => by simp [lnStart, NB.empty] at h, fun d d' α h => by simp [lnStart, NB.empty] at h,
      fun ex es ex' es' d h => by simp [lnStart, NB.empty] at h⟩
  · refine ⟨fun v => Or.inl ⟨rfl, rfl, rfl⟩, fun i v _ => ⟨rfl, rfl⟩, fun v r h => by simp [lnStart, Lin.LState.empty] at h,
      fun v dig α h => ?_, fun d φq h => by simp [lnStart, NB.empty] at h, fun i v M dig c h => by simp [laStart, State.empty] at h,
      fun i κ tab ent h => by simp [laStart, State.empty] at h, fun i v M dig c h => by simp [laStart, State.empty] at h,
      fun i v M h => by simp [laStart, State.empty] at h, fun i v M h => by simp [laStart, State.empty] at h,
      fun i v M dig c α h => by simp [laStart, State.empty] at h, fun dig i a v α h => by simp [lnStart, NB.empty] at h,
      fun i v x h => by simp [laStart, State.empty] at h, fun dig j c v α hj h => by simp [lnStart, NB.empty] at h,
      fun dig j v α hj hD hm => by simp [laStart] at hm, fun d j e h => by simp [lnStart, NB.empty] at h⟩
    have : notarizers (laStart St).1 v dig = ∅ := by ext j; simp [notarizers, laStart, State.empty]
    rw [this, Finset.card_empty] at h
    have := hV.1; simp only [Setting.D] at h; omega

end Freshet.Views
