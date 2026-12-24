import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Tauto
/-! Real and ideal runs of hashed words. A node has the word F(P v) + φ v: P is any function of earlier words
    (shifted words, images under a fixed map, short payloads), φ the one plaintext of a mask (0 for a plain node; key cycles allowed).
    Real: true values. Ideal: fresh words Y; F is set to Y n - φ Y at the point of a node once it is open. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LedgerRules.MaskedWords
open Classical Finset
variable {W X : Type} {N R : Nat}
abbrev Vl (W : Type) (N : Nat) := Fin N → W
/-- point P on the words in sup; plaintext φ on the words in src -/
structure Df (W X : Type) (N : Nat) where
  (sup src : Fin N → Prop)
  P : Vl W N → X
  φ : Vl W N → W
/-- call F; register an atom or a node; release a word; test number j on closed words (ideal answer 0) -/
inductive Act (W X : Type) (N R : Nat)
  | ask (x : X) | atom (n : Fin N) | node (n : Fin N) (d : Df W X N) | rel (n : Fin N) | test (j : Fin R) (r : Vl W N → W)
abbrev Hs (W X : Type) (N R : Nat) := List (Act W X N R × W)
abbrev Om (W X : Type) (N : Nat) := (X → W) × Vl W N
def Nd (h : Hs W X N R) (n : Fin N) (d : Df W X N) : Prop := ∃ w, (Act.node n d, w) ∈ h
def Rg (h : Hs W X N R) (n : Fin N) : Prop := (∃ w, (Act.atom n, w) ∈ h) ∨ ∃ d, Nd h n d
def Rl (h : Hs W X N R) (n : Fin N) : Prop := ∃ w, (Act.rel n, w) ∈ h
def On {α : Type} (S : Fin N → Prop) (f : Vl W N → α) : Prop := ∀ Y Z, (∀ s, S s → Y s = Z s) → f Y = f Z
/-- the node, its arguments and its plaintext are released -/
def Opn (h : Hs W X N R) (n : Fin N) (d : Df W X N) : Prop := Rl h n ∧ ∀ s, d.sup s ∨ d.src s → Rl h s
/-- Form only: names are new, and read registered words. -/
def Ok (h : Hs W X N R) : Act W X N R → Prop
  | .ask _ => True
  | .atom n => ¬Rg h n
  | .node n d => ¬Rg h n ∧ (∀ s, d.sup s ∨ d.src s → Rg h s) ∧ On d.sup d.P ∧ On d.src d.φ
  | .rel n => Rg h n
  | .test j r => (∀ r w, (Act.test j r, w) ∉ h) ∧ On (Rg h) r
variable [AddCommGroup W] (σ : Hs W X N R → Act W X N R)
def Plant (Y : Vl W N) (h : Hs W X N R) (x : X) (p : Fin N × Df W X N) : Prop := Nd h p.1 p.2 ∧ Opn h p.1 p.2 ∧ p.2.P Y = x
noncomputable def ansI (ω : Om W X N) (h : Hs W X N R) : Act W X N R → W
  | .ask x => if e : ∃ p, Plant ω.2 h x p then ω.2 e.choose.1 - e.choose.2.φ ω.2 else ω.1 x
  | .rel n => ω.2 n | _ => 0
noncomputable def runI (ω : Om W X N) : Nat → Hs W X N R
  | 0 => [] | t + 1 => (σ (runI ω t), ansI ω (runI ω t) (σ (runI ω t))) :: runI ω t
def runR (ω : Om W X N) : Nat → Hs W X N R × Vl W N
  | 0 => ([], ω.2)
  | t + 1 => let s := runR ω t; match σ s.1 with
    | .ask x => ((.ask x, ω.1 x) :: s.1, s.2) | .rel n => ((.rel n, s.2 n) :: s.1, s.2) | .atom n => ((.atom n, 0) :: s.1, s.2)
    | .test j r => ((.test j r, r s.2) :: s.1, s.2)
    | .node n d => ((.node n d, 0) :: s.1, Function.update s.2 n (ω.1 (d.P s.2) + d.φ s.2))
/-- the point that an action names -/
def Pf : Act W X N R → Option (Vl W N → X) | .ask x => some fun _ => x | .node _ d => some d.P | _ => none
/-- step i and node n (made at another step) are compared at time t by the event E, unless i is a call and n is open by then -/
def Pair (T : Nat) (i : Nat) (n : Fin N) (ω : Om W X N) (t : Nat) (E : Vl W N → Prop) : Prop :=
  ∃ i' d P, i' < T ∧ i' ≠ i ∧ σ (runI σ ω i') = .node n d ∧ Pf (σ (runI σ ω i)) = some P ∧ t = max i i' ∧ (E = fun Y => P Y = d.P Y) ∧
    ¬((∃ x, σ (runI σ ω i) = .ask x) ∧ i' < i ∧ Opn (runI σ ω i) n d)
def Tst (T : Nat) (j : Fin R) (ω : Om W X N) (t : Nat) (E : Vl W N → Prop) : Prop :=
  ∃ r, t < T ∧ σ (runI σ ω t) = .test j r ∧ E = fun Y => r Y ≠ 0
def Good (T : Nat) (ω : Om W X N) : Prop :=
  (∀ i < T, ∀ n t E, Pair σ T i n ω t E → ¬E ω.2) ∧ ∀ j t E, Tst σ T j ω t E → ¬E ω.2

variable {σ}
theorem mem_run {ω : Om W X N} {p} : ∀ {t}, p ∈ runI σ ω t ↔ ∃ i < t, p = (σ (runI σ ω i), ansI ω (runI σ ω i) (σ (runI σ ω i)))
  | 0 => by simp [runI]
  | t + 1 => by
    simp only [runI, List.mem_cons, mem_run (t := t)]
    exact ⟨fun h => h.elim (fun e => ⟨t, by omega, e⟩) fun ⟨i, l, e⟩ => ⟨i, by omega, e⟩,
      fun ⟨i, l, e⟩ => if q : i = t then .inl (q ▸ e) else .inr ⟨i, by omega, e⟩⟩
theorem mono {ω : Om W X N} {p s t} (l : s ≤ t) (m : p ∈ runI σ ω s) : p ∈ runI σ ω t :=
  let ⟨i, q, e⟩ := mem_run.1 m; mem_run.2 ⟨i, by omega, e⟩
theorem act_run {ω : Om W X N} {x t} : (∃ w, (x, w) ∈ runI σ ω t) ↔ ∃ i < t, σ (runI σ ω i) = x :=
  ⟨fun ⟨_, m⟩ => let ⟨i, q, e⟩ := mem_run.1 m; ⟨i, q, (Prod.mk.inj e).1.symm⟩, fun ⟨i, q, e⟩ => ⟨_, mem_run.2 ⟨i, q, by rw [e]⟩⟩⟩
variable (ok : ∀ (ω : Om W X N) t, Ok (runI σ ω t) (σ (runI σ ω t)))
include ok
theorem at_uniq {ω : Om W X N} {n d e i j} (p : σ (runI σ ω i) = .node n d) (q : σ (runI σ ω j) = .node n e) : i = j := by
  have k := ok ω i; have k' := ok ω j; rw [p] at k; rw [q] at k'
  rcases Nat.lt_trichotomy i j with l | l | l
  · exact absurd (.inr ⟨d, act_run.2 ⟨i, l, p⟩⟩) k'.1
  · exact l
  · exact absurd (.inr ⟨e, act_run.2 ⟨j, l, q⟩⟩) k.1
theorem nd_on {ω : Om W X N} {n d t} (p : Nd (runI σ ω t) n d) : On d.sup d.P ∧ On d.src d.φ := by
  obtain ⟨i, _, p⟩ := act_run.1 p; have k := ok ω i; rw [p] at k; exact k.2.2
theorem nd_uniq {ω : Om W X N} {n d t} (p : Nd (runI σ ω t) n d) :
    (∀ e, Nd (runI σ ω t) n e → e = d) ∧ ¬∃ w, (Act.atom n, w) ∈ runI σ ω t := by
  obtain ⟨i, _, p⟩ := act_run.1 p
  refine ⟨fun e q => ?_, fun q => ?_⟩ <;> obtain ⟨j, _, q⟩ := act_run.1 q
  · obtain rfl := at_uniq ok p q; rw [p] at q; injection q with _ q; exact q.symm
  · have k := ok ω i; have k' := ok ω j; rw [p] at k; rw [q] at k'
    rcases Nat.lt_trichotomy i j with l | rfl | l
    · exact k' (.inr ⟨d, act_run.2 ⟨i, l, p⟩⟩)
    · rw [p] at q; cases q
    · exact k.1 (.inl (act_run.2 ⟨j, l, q⟩))
omit ok in
theorem pt_inj {T} {ω : Om W X N} (g : Good σ T ω) {n d m e} (p : Nd (runI σ ω T) n d) (q : Nd (runI σ ω T) m e)
    (E : d.P ω.2 = e.P ω.2) : (n, d) = (m, e) := by
  obtain ⟨i, li, p⟩ := act_run.1 p; obtain ⟨j, lj, q⟩ := act_run.1 q
  by_cases c : j = i
  · subst c; rw [p] at q; injection q with a b; rw [a, b]
  · exact absurd E (g.1 i li m _ _ ⟨j, e, d.P, lj, c, q, by rw [p]; rfl, rfl, rfl, fun ⟨⟨x, z⟩, _⟩ => by rw [p] at z; cases z⟩)
omit ok in
/-- swap the cell of each node's point with the node's word less its plaintext -/
noncomputable def swap (h : Hs W X N R) (ω : Om W X N) : Om W X N :=
  (fun x => if e : ∃ p : Fin N × Df W X N, Nd h p.1 p.2 ∧ p.2.P ω.2 = x then ω.2 e.choose.1 - e.choose.2.φ ω.2 else ω.1 x,
   fun n => if e : ∃ d, Nd h n d then ω.1 (e.choose.P ω.2) else ω.2 n)
omit ok in
theorem swap_pt {T} {ω : Om W X N} (g : Good σ T ω) {n d} (p : Nd (runI σ ω T) n d) :
    (swap (runI σ ω T) ω).1 (d.P ω.2) = ω.2 n - d.φ ω.2 := by
  have e : ∃ p : Fin N × Df W X N, Nd (runI σ ω T) p.1 p.2 ∧ p.2.P ω.2 = d.P ω.2 := ⟨(n, d), p, rfl⟩
  simp only [swap, dif_pos e]; obtain ⟨q, E⟩ := e.choose_spec
  have z : e.choose = (n, d) := pt_inj g q p E
  rw [z]
theorem couple {T} {ω : Om W X N} (g : Good σ T ω) : ∀ t ≤ T, (runR σ (swap (runI σ ω T) ω) t).1 = runI σ ω t ∧
    ∀ n, ((∃ d, Nd (runI σ ω t) n d) → (runR σ (swap (runI σ ω T) ω) t).2 n = ω.2 n) ∧
      ((¬∃ d, Nd (runI σ ω t) n d) → (runR σ (swap (runI σ ω T) ω) t).2 n = (swap (runI σ ω T) ω).2 n)
  | 0, _ => ⟨rfl, fun n => by simp [runR, runI, Nd]⟩
  | t + 1, l => by
    obtain ⟨e1, e2⟩ := couple g t (by omega)
    have k := ok ω t
    have rg : ∀ n, Rg (runI σ ω t) n → (runR σ (swap (runI σ ω T) ω) t).2 n = ω.2 n := fun n r => by
      by_cases q : ∃ d, Nd (runI σ ω t) n d
      · exact (e2 n).1 q
      · obtain ⟨w, r⟩ := r.resolve_right q; rw [(e2 n).2 q]
        exact dif_neg fun ⟨d, p⟩ => (nd_uniq ok p).2 ⟨w, mono (by omega) r⟩
    simp only [runR, runI, e1]
    cases q : σ (runI σ ω t) with
    | atom n => exact ⟨rfl, fun m => by simpa [Nd] using e2 m⟩
    | rel n => rw [q] at k; exact ⟨by simp [ansI, rg n k], fun m => by simpa [Nd] using e2 m⟩
    | test j r =>
      rw [q] at k
      have z : r ω.2 = 0 := not_not.1 (g.2 j t _ ⟨r, by omega, q, rfl⟩)
      exact ⟨by simp [ansI, k.2 _ _ rg, z], fun m => by simpa [Nd] using e2 m⟩
    | node n d =>
      rw [q] at k
      have p : Nd (runI σ ω T) n d := act_run.2 ⟨t, by omega, q⟩
      have E := k.2.2.1 _ _ fun s u => rg s (k.2.1 s (.inl u))
      have E' := k.2.2.2 _ _ fun s u => rg s (k.2.1 s (.inr u))
      refine ⟨rfl, fun m => ?_⟩
      simp only [E, E', swap_pt g p, sub_add_cancel]
      by_cases c : m = n
      · subst c; exact ⟨fun _ => by simp, fun z => absurd ⟨d, _, List.mem_cons_self⟩ z⟩
      · simpa [Nd, c] using e2 m
    | ask x =>
      refine ⟨?_, fun m => by simpa [Nd] using e2 m⟩
      simp only [ansI]; congr 2; split
      · rename_i e; obtain ⟨⟨w, p⟩, _, E⟩ := e.choose_spec
        exact (congrArg _ E).symm.trans (swap_pt g ⟨w, mono (by omega) p⟩)
      · rename_i e; refine dif_neg fun ⟨⟨n, d⟩, p, E⟩ => ?_
        obtain ⟨i, li, p⟩ := act_run.1 p
        refine g.1 t (by omega) n _ _ ⟨i, d, fun _ => x, li, fun c => ?_, p, by rw [q]; rfl, rfl, rfl,
          fun ⟨_, c, o⟩ => e ⟨(n, d), act_run.2 ⟨i, c, p⟩, o, E⟩⟩ E.symm
        subst c; rw [p] at q; cases q
/-- The coupling is injective on good points. -/
theorem swap_inj {T} {ω ω' : Om W X N} (g : Good σ T ω) (g' : Good σ T ω')
    (E : swap (runI σ ω T) ω = swap (runI σ ω' T) ω') : ω = ω' := by
  have c := couple ok g T (Nat.le_refl _); have c' := couple ok g' T (Nat.le_refl _)
  rw [← E] at c'
  have eh : runI σ ω' T = runI σ ω T := c'.1.symm.trans c.1
  rw [eh] at c' E
  have ey : ω.2 = ω'.2 := funext fun n => by
    by_cases q : ∃ d, Nd (runI σ ω T) n d
    · exact ((c.2 n).1 q).symm.trans ((c'.2 n).1 q)
    · have := congrFun (congrArg Prod.snd E) n; simpa only [swap, dif_neg q] using this
  refine Prod.ext (funext fun x => ?_) ey
  by_cases q : ∃ p : Fin N × Df W X N, Nd (runI σ ω T) p.1 p.2 ∧ p.2.P ω.2 = x
  · obtain ⟨⟨n, d⟩, p, rfl⟩ := q
    have e : ∃ d, Nd (runI σ ω T) n d := ⟨d, p⟩
    have := congrFun (congrArg Prod.snd E) n
    simpa only [swap, dif_pos e, (nd_uniq ok p).1 _ e.choose_spec, ← ey] using this
  · have := congrFun (congrArg Prod.fst E) x; simpa only [swap, ← ey, dif_neg q] using this
theorem ask_blind (ω : Om W X N) (n : Fin N) (w : W) {t} (r : ¬Rl (runI σ ω t) n) (x : X) :
    ansI (ω.1, Function.update ω.2 n w) (runI σ ω t) (.ask x) = ansI ω (runI σ ω t) (.ask x) := by
  have up0 : ∀ s, Rl (runI σ ω t) s → Function.update ω.2 n w s = ω.2 s := fun s q => Function.update_of_ne (fun e : s = n => r (e ▸ q)) _ _
  have : Plant (Function.update ω.2 n w) (runI σ ω t) x = Plant ω.2 (runI σ ω t) x := by
    funext m; refine propext (and_congr_right fun p => and_congr_right fun o => ?_)
    rw [(nd_on ok p).1 _ _ fun s u => up0 s (o.2 s (.inl u))]
  simp only [ansI, this]; split
  · rename_i e; obtain ⟨p, o, _⟩ := e.choose_spec
    rw [up0 _ o.1, (nd_on ok p).2 _ _ fun s u => up0 s (o.2 s (.inr u))]
  · rfl
/-- The ideal run does not read an unreleased word, whatever masks lie over it. -/
theorem blind (ω : Om W X N) (n : Fin N) (w : W) : ∀ t, ¬Rl (runI σ ω t) n → runI σ (ω.1, Function.update ω.2 n w) t = runI σ ω t
  | 0, _ => rfl
  | t + 1, r => by
    have r0 : ¬Rl (runI σ ω t) n := fun ⟨v, m⟩ => r ⟨v, mono (by omega) m⟩
    simp only [runI, blind ω n w t r0]; congr 2
    cases q : σ (runI σ ω t) with
    | rel m => exact Function.update_of_ne (fun e : m = n => r (e ▸ act_run.2 ⟨t, by omega, q⟩)) _ _
    | ask x => exact ask_blind ok ω n w r0 x
    | _ => rfl
omit ok in
/-- the ideal function after t steps -/
noncomputable def orc (σ : Hs W X N R → Act W X N R) (ω : Om W X N) (t : Nat) (x : X) : W := ansI ω (runI σ ω t) (.ask x)
omit ok in
/-- On a good point the real and the ideal function differ only at points of nodes that are not open. -/
theorem differ {T} {ω : Om W X N} (g : Good σ T ω) (x : X) (s : ∀ n d, Nd (runI σ ω T) n d → d.P ω.2 = x → Opn (runI σ ω T) n d) :
    (swap (runI σ ω T) ω).1 x = orc σ ω T x := by
  simp only [orc, ansI]; split
  · rename_i e; obtain ⟨p, _, E⟩ := e.choose_spec; exact (congrArg _ E).symm.trans (swap_pt g p)
  · rename_i e; exact dif_neg fun ⟨⟨n, d⟩, p, E⟩ => e ⟨(n, d), p, s n d p E, E⟩

variable [Fintype W] [Fintype X]
omit ok in
def Agree (h : Hs W X N R) (Y : Vl W N) : Prop := ∀ s w, (Act.rel s, w) ∈ h → Y s = w
omit ok in
/-- s is a guard of E: unreleased, and at most k of its values make E true, whatever the other unreleased words are -/
def Grd (k : Nat) (h : Hs W X N R) (E : Vl W N → Prop) (s : Fin N) : Prop :=
  ¬Rl h s ∧ ∀ Y, Agree h Y → #{w | E (Function.update Y s w)} ≤ k
omit ok in
theorem agree (ω : Om W X N) (t) : Agree (runI σ ω t) ω.2 := fun s w m => by
  obtain ⟨i, _, e⟩ := mem_run.1 m; obtain ⟨a, b⟩ := Prod.mk.inj e; rw [b, ← a]; rfl
theorem blind_le (ω : Om W X N) (n : Fin N) (w : W) {t} (r : ¬Rl (runI σ ω t) n) :
    ∀ j ≤ t, runI σ (ω.1, Function.update ω.2 n w) j = runI σ ω j := fun j l => blind ok ω n w j fun ⟨v, m⟩ => r ⟨v, mono l m⟩
/-- a guarded event named at a stopping time has mass at most k / |W| -/
theorem stop (k : Nat) (K : Om W X N → Nat → (Vl W N → Prop) → Prop)
    (uq : ∀ {ω t E t' E'}, K ω t E → K ω t' E' → t = t' ∧ E = E')
    (cl : ∀ {ω ω' t E}, (∀ j ≤ t, runI σ ω' j = runI σ ω j) → K ω t E → K ω' t E) :
    #{ω | ∃ t E, K ω t E ∧ (∃ s, Grd k (runI σ ω t) E s) ∧ E ω.2} * Fintype.card W ≤ k * Fintype.card (Om W X N) := by
  let Q (ω : Om W X N) (s : Fin N) : Prop := ∃ t E, K ω t E ∧ Grd k (runI σ ω t) E s
  have inv : ∀ ω s w, Q ω s → Q (ω.1, Function.update ω.2 s w) = Q ω := by
    rintro ω s w ⟨t, E, a, g⟩
    have b := blind_le ok ω s w g.1
    funext s'; refine propext ⟨fun ⟨t', E', a', g'⟩ => ?_, fun ⟨t', E', a', g'⟩ => ?_⟩
    · obtain ⟨rfl, rfl⟩ := uq (cl b a) a'; exact ⟨t, E, a, b t le_rfl ▸ g'⟩
    · obtain ⟨rfl, rfl⟩ := uq a a'; exact ⟨t, E, cl b a, (b t le_rfl).symm ▸ g'⟩
  have hc0 : ∀ q : Fin N → Prop, ∃ o : Option (Fin N), (∃ s, q s) → ∃ s, o = some s ∧ q s := fun q => by
    by_cases h : ∃ s, q s
    · obtain ⟨s, hs⟩ := h; exact ⟨some s, fun _ => ⟨s, rfl, hs⟩⟩
    · exact ⟨none, fun z => absurd z h⟩
  choose c hc using hc0
  rw [← card_univ (α := W), ← card_product, ← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := fun p : Om W X N × W => (c (Q p.1)).elim p.1 fun s => (p.1.1, Function.update p.1.2 s p.2))
    (fun _ _ => mem_univ _) k fun b _ => ?_
  have key : ∀ (ω : Om W X N) (w : W) t E, K ω t E → (∃ s, Grd k (runI σ ω t) E s) →
      ((c (Q ω)).elim ω fun s => (ω.1, Function.update ω.2 s w)) = b →
      ∃ s, c (Q b) = some s ∧ Q b s ∧ K b t E ∧ (ω.1, Function.update ω.2 s w) = b := by
    rintro ω w t E a ⟨s0, g⟩ e
    obtain ⟨s, cs, qs⟩ := hc (Q ω) ⟨s0, t, E, a, g⟩
    simp only [cs, Option.elim_some] at e
    have i := inv ω s w qs; rw [e] at i
    obtain ⟨t', E', a', g'⟩ := id qs
    obtain ⟨rfl, rfl⟩ := uq a a'
    exact ⟨s, i ▸ cs, i ▸ qs, e ▸ cl (blind_le ok ω s w g'.1) a, e⟩
  by_contra hz
  obtain ⟨⟨ω0, w0⟩, m0⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le k) (not_le.1 hz))
  apply hz
  simp only [mem_filter, mem_product, mem_univ, true_and, and_true] at m0
  obtain ⟨⟨t0, E0, a0, g0, _⟩, e0⟩ := m0
  obtain ⟨s, cs, ⟨t, E, a, g⟩, _, _⟩ := key _ _ _ _ a0 g0 e0
  refine le_trans (card_le_card_of_injOn (fun p => p.1.2 s) ?_ ?_) (g.2 b.2 (agree b t))
  · rintro ⟨ω, w⟩ m
    simp only [coe_filter, mem_product, mem_filter, mem_univ, true_and, and_true, Set.mem_setOf_eq] at m ⊢
    obtain ⟨⟨t', E', a', g', h'⟩, e⟩ := m
    obtain ⟨s', cs', _, kb, e'⟩ := key _ _ _ _ a' g' e
    obtain rfl : s = s' := Option.some.inj (cs.symm.trans cs')
    obtain ⟨_, rfl⟩ := uq a kb
    rw [← e']; simpa using h'
  · rintro ⟨ω, w⟩ m ⟨ω', w'⟩ m' z
    simp only [coe_filter, mem_product, mem_filter, mem_univ, true_and, and_true, Set.mem_setOf_eq] at m m' z
    obtain ⟨⟨_, _, a1, g1, _⟩, e1⟩ := m; obtain ⟨⟨_, _, a2, g2, _⟩, e2⟩ := m'
    obtain ⟨s1, c1, _, _, e1⟩ := key _ _ _ _ a1 g1 e1; obtain ⟨s2, c2, _, _, e2⟩ := key _ _ _ _ a2 g2 e2
    obtain rfl : s = s1 := Option.some.inj (cs.symm.trans c1)
    obtain rfl : s = s2 := Option.some.inj (cs.symm.trans c2)
    obtain ⟨f, u⟩ := Prod.mk.inj (e1.trans e2.symm)
    refine Prod.ext (Prod.ext f (funext fun x => ?_)) (by simpa using congrFun u s)
    by_cases y : x = s
    · subst y; exact z
    · simpa [y] using congrFun u x
omit ok in
/-- an unguarded comparison comes true in the ideal run (empty under Guarded) -/
def Find (σ : Hs W X N R → Act W X N R) (k : Nat) (k' : Fin R → Nat) (T : Nat) (ω : Om W X N) : Prop :=
  (∃ i < T, ∃ n t E, Pair σ T i n ω t E ∧ (¬∃ s, Grd k (runI σ ω t) E s) ∧ E ω.2) ∨
    ∃ j t E, Tst σ T j ω t E ∧ (¬∃ s, Grd (k' j) (runI σ ω t) E s) ∧ E ω.2
theorem pair_uq {T i n} {ω : Om W X N} {t E t' E'} : Pair σ T i n ω t E → Pair σ T i n ω t' E' → t = t' ∧ E = E'
  | ⟨a, d, P, _, _, p, f, u, v, _⟩, ⟨a', d', P', _, _, p', f', u', v', _⟩ => by
    obtain rfl := at_uniq ok p p'; rw [p] at p'; injection p' with _ p'; rw [f] at f'; injection f' with f'
    subst p' f'; exact ⟨u.trans u'.symm, v.trans v'.symm⟩
omit ok in
theorem pair_cl {T i n} {ω ω' : Om W X N} {t E} (e : ∀ j ≤ t, runI σ ω' j = runI σ ω j) : Pair σ T i n ω t E → Pair σ T i n ω' t E
  | ⟨a, d, P, l, c, p, f, u, v, z⟩ => by
    have e1 := e a (by omega); have e2 := e i (by omega); exact ⟨a, d, P, l, c, e1 ▸ p, e2 ▸ f, u, v, e2 ▸ z⟩
theorem tst_uq {T j} {ω : Om W X N} {t E t' E'} : Tst σ T j ω t E → Tst σ T j ω t' E' → t = t' ∧ E = E'
  | ⟨r, _, p, v⟩, ⟨r', _, p', v'⟩ => by
    have k1 := ok ω t; have k2 := ok ω t'; rw [p] at k1; rw [p'] at k2
    rcases Nat.lt_trichotomy t t' with l | rfl | l
    · obtain ⟨w, m⟩ := act_run.2 ⟨t, l, p⟩; exact absurd m (k2.1 r w)
    · rw [p] at p'; injection p' with _ p'; subst p'; exact ⟨rfl, v.trans v'.symm⟩
    · obtain ⟨w, m⟩ := act_run.2 ⟨t', l, p'⟩; exact absurd m (k1.1 r' w)
omit ok in
theorem tst_cl {T j} {ω ω' : Om W X N} {t E} (e : ∀ j ≤ t, runI σ ω' j = runI σ ω j) : Tst σ T j ω t E → Tst σ T j ω' t E
  | ⟨r, l, p, v⟩ => ⟨r, l, (e t le_rfl) ▸ p, v⟩
theorem bad_le (k : Nat) (k' : Fin R → Nat) (T : Nat) : #{ω : Om W X N | ¬Good σ T ω ∧ ¬Find σ k k' T ω} * Fintype.card W ≤
    (k * T * N + ∑ j, k' j) * Fintype.card (Om W X N) := by
  let B : (Fin T × Fin N) ⊕ Fin R → Om W X N → Prop
    | .inl p, ω => ∃ t E, Pair σ T p.1 p.2 ω t E ∧ (∃ s, Grd k (runI σ ω t) E s) ∧ E ω.2
    | .inr j, ω => ∃ t E, Tst σ T j ω t E ∧ (∃ s, Grd (k' j) (runI σ ω t) E s) ∧ E ω.2
  have sub : ({ω | ¬Good σ T ω ∧ ¬Find σ k k' T ω} : Finset _) ⊆ univ.biUnion fun y => {ω | B y ω} := by
    intro ω m; simp only [mem_filter, mem_univ, true_and, mem_biUnion] at m ⊢
    by_contra z; refine m.1 ⟨fun i l n t E p e => ?_, fun j t E p e => ?_⟩
    · exact m.2 (.inl ⟨i, l, n, t, E, p, fun g => z ⟨.inl (⟨i, l⟩, n), t, E, p, g, e⟩, e⟩)
    · exact m.2 (.inr ⟨j, t, E, p, fun g => z ⟨.inr j, t, E, p, g, e⟩, e⟩)
  have each : ∀ y, #{ω | B y ω} * Fintype.card W ≤ y.elim (fun _ => k) k' * Fintype.card (Om W X N) := by
    rintro (⟨i, n⟩ | j)
    · exact le_trans (Nat.mul_le_mul_right _ (card_le_card fun ω m => mem_filter.2 (mem_filter.1 m))) (stop ok k (Pair σ T i n) (pair_uq ok) pair_cl)
    · exact le_trans (Nat.mul_le_mul_right _ (card_le_card fun ω m => mem_filter.2 (mem_filter.1 m))) (stop ok (k' j) (Tst σ T j) (tst_uq ok) tst_cl)
  calc _ ≤ (∑ y, #{ω | B y ω}) * Fintype.card W := Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ y : (Fin T × Fin N) ⊕ Fin R, y.elim (fun _ => k) k' * Fintype.card (Om W X N) := by
        rw [sum_mul]; exact sum_le_sum fun y _ => each y
    _ = _ := by rw [← sum_mul]; simp [Nat.mul_comm, Nat.mul_left_comm]
/-- real and ideal differ by at most the mass of the bad set, split into an event F and a rest of mass b / |W| -/
theorem close (T : Nat) (F : Om W X N → Prop) (b : Nat)
    (hb : #{ω : Om W X N | ¬Good σ T ω ∧ ¬F ω} * Fintype.card W ≤ b * Fintype.card (Om W X N)) (U : Hs W X N R → Prop) :
    #{ω | U (runI σ ω T)} * Fintype.card W ≤ (#{ω | U (runR σ ω T).1} + #{ω | F ω}) * Fintype.card W + b * Fintype.card (Om W X N) ∧
    #{ω | U (runR σ ω T).1} * Fintype.card W ≤ (#{ω | U (runI σ ω T)} + #{ω | F ω}) * Fintype.card W + b * Fintype.card (Om W X N) := by
  have one : ∀ U : Hs W X N R → Prop, #{ω | U (runI σ ω T)} * Fintype.card W ≤
      (#{ω | U (runR σ ω T).1} + #{ω | F ω}) * Fintype.card W + b * Fintype.card (Om W X N) := fun U => by
    have : #{ω | U (runI σ ω T) ∧ Good σ T ω} ≤ #{ω | U (runR σ ω T).1} :=
      card_le_card_of_injOn (fun ω => swap (runI σ ω T) ω)
        (fun ω m => by simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m ⊢; rw [(couple ok m.2 T (Nat.le_refl _)).1]; exact m.1)
        (fun ω m ω' m' E => by simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m m'; exact swap_inj ok m.2 m'.2 E)
    have s : #{ω | U (runI σ ω T)} ≤ #{ω | U (runI σ ω T) ∧ Good σ T ω} + (#{ω | F ω} + #{ω : Om W X N | ¬Good σ T ω ∧ ¬F ω}) :=
      (card_le_card fun ω m => by simp only [mem_filter, mem_univ, true_and, mem_union] at m ⊢; tauto).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    calc _ ≤ (#{ω | U (runR σ ω T).1} + #{ω | F ω} + #{ω : Om W X N | ¬Good σ T ω ∧ ¬F ω}) * Fintype.card W :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.add_mul _ _ (Fintype.card W)]; omega
  refine ⟨one U, ?_⟩
  have c1 := congrArg (· * Fintype.card W) (card_filter_add_card_filter_not (s := univ) fun ω : Om W X N => U (runI σ ω T))
  have c2 := congrArg (· * Fintype.card W) (card_filter_add_card_filter_not (s := univ) fun ω : Om W X N => U (runR σ ω T).1)
  have p' : #{ω | ¬U (runI σ ω T)} * Fintype.card W ≤ (#{ω | ¬U (runR σ ω T).1} + #{ω | F ω}) * Fintype.card W +
      b * Fintype.card (Om W X N) := by convert one fun x => ¬U x
  simp only [Nat.add_mul _ _ (Fintype.card W)] at c1 c2 p' ⊢
  omega
/-- By points: |Pr_R[U] - Pr_I[U]| ≤ (k T N + Σ k') / |W| + Pr_I[Find], for every event U on T steps. -/
theorem real_ideal (k : Nat) (k' : Fin R → Nat) (T : Nat) (U : Hs W X N R → Prop) :
    #{ω | U (runI σ ω T)} * Fintype.card W ≤ (#{ω | U (runR σ ω T).1} + #{ω | Find σ k k' T ω}) * Fintype.card W +
      (k * T * N + ∑ j, k' j) * Fintype.card (Om W X N) ∧
    #{ω | U (runR σ ω T).1} * Fintype.card W ≤ (#{ω | U (runI σ ω T)} + #{ω | Find σ k k' T ω}) * Fintype.card W +
      (k * T * N + ∑ j, k' j) * Fintype.card (Om W X N) := by
  exact close ok T (Find σ k k' T) _ (bad_le ok k k' T) U
omit ok in
/-- The discipline on histories. At a call every node is open (its plaintext too) or has a guard; a new node has a guard,
    and differs from each older node surely or up to a guard; a test has a guard. -/
def Guarded (k : Nat) (k' : Fin R → Nat) (h : Hs W X N R) : Act W X N R → Prop
  | .ask x => ∀ n d, Nd h n d → Opn h n d ∨ ∃ s, Grd k h (fun Y => x = d.P Y) s
  | .node _ d => (∀ x, ∃ s, Grd k h (fun Y => x = d.P Y) s) ∧
      ∀ m e, Nd h m e → (∀ Y, Agree h Y → d.P Y ≠ e.P Y) ∨ ∃ s, Grd k h (fun Y => d.P Y = e.P Y) s
  | .test j r => ∃ s, Grd (k' j) h (fun Y => r Y ≠ 0) s
  | _ => True
omit ok in
theorem no_find {k k'} (gd : ∀ (ω : Om W X N) t, Guarded k k' (runI σ ω t) (σ (runI σ ω t))) (T ω) : ¬Find σ k k' T ω := by
  rintro (⟨i, _, n, t, E, ⟨a, d, P, _, c, p, f, rfl, rfl, z⟩, g, e⟩ | ⟨j, t, E, ⟨r, _, p, rfl⟩, g, _⟩)
  · have u := gd ω i; have v := gd ω a; rw [p] at v
    rcases Nat.lt_or_gt_of_ne c with l | l
    · rw [max_eq_left l.le] at g; have nd : Nd (runI σ ω i) n d := act_run.2 ⟨a, l, p⟩
      cases q : σ (runI σ ω i) <;> rw [q] at f u <;> simp only [Pf, Option.some.injEq, reduceCtorEq] at f <;> subst f
      · exact (u n d nd).elim (fun o => z ⟨⟨_, q⟩, l, o⟩) g
      · exact (u.2 n d nd).elim (fun o => o _ (agree ω i) e) g
    · rw [max_eq_right l.le] at g
      cases q : σ (runI σ ω i) <;> rw [q] at f <;> simp only [Pf, Option.some.injEq, reduceCtorEq] at f <;> subst f
      · exact g (v.1 _)
      · refine (v.2 _ _ (act_run.2 ⟨i, l, q⟩)).elim (fun o => o _ (agree ω a) e.symm) fun o => g ?_
        simpa only [eq_comm] using o
  · have u := gd ω t; rw [p] at u; exact g u
omit ok in
/-- |Pr_R[U] - Pr_I[U]| ≤ b / |W| for every event U on T steps -/
def Close (σ : Hs W X N R → Act W X N R) (T b : Nat) : Prop := ∀ U : Hs W X N R → Prop,
  #{ω | U (runI σ ω T)} * Fintype.card W ≤ #{ω | U (runR σ ω T).1} * Fintype.card W + b * Fintype.card (Om W X N) ∧
  #{ω | U (runR σ ω T).1} * Fintype.card W ≤ #{ω | U (runI σ ω T)} * Fintype.card W + b * Fintype.card (Om W X N)
theorem real_ideal_close {k k'} (gd : ∀ (ω : Om W X N) t, Guarded k k' (runI σ ω t) (σ (runI σ ω t))) (T : Nat) : Close σ T (k * T * N + ∑ j, k' j) := fun U => by
  have z : #{ω | Find σ k k' T ω} = 0 := by simp [no_find gd]
  have p := real_ideal ok k k' T U
  rw [z, Nat.add_zero, Nat.add_zero] at p; exact p
/-- In the ideal run an unreleased word (atom, node, masked string; rel n answers it) is uniform given the past, the whole
    ideal function and all other words. -/
theorem fresh (t : Nat) (n : Fin N) (V : Hs W X N R → (X → W) → Vl W N → Prop) (w : W) :
    #{ω | (V (runI σ ω t) (orc σ ω t) (Function.update ω.2 n 0) ∧ ¬Rl (runI σ ω t) n) ∧ ω.2 n = w} * Fintype.card W =
      #{ω | V (runI σ ω t) (orc σ ω t) (Function.update ω.2 n 0) ∧ ¬Rl (runI σ ω t) n} := by
  have o : ∀ (ω : Om W X N) u, ¬Rl (runI σ ω t) n → orc σ (ω.1, Function.update ω.2 n u) t = orc σ ω t := fun ω u r =>
    funext fun x => by simp only [orc, blind ok ω n u t r]; exact ask_blind ok ω n u r x
  rw [← card_univ (α := W), ← card_product]
  refine card_nbij' (fun p => (p.1.1, Function.update p.1.2 n p.2)) (fun ω => ((ω.1, Function.update ω.2 n w), ω.2 n)) ?_ ?_ ?_ ?_
  · rintro ⟨ω, u⟩ m; simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m ⊢
    rw [blind ok ω n u t m.1.1.2, o ω u m.1.1.2, Function.update_idem]; exact m.1.1
  · intro ω m; simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_univ, Set.mem_univ, and_true] at m ⊢
    rw [blind ok ω n w t m.2, o ω w m.2, Function.update_idem]; exact ⟨m, by simp⟩
  · rintro ⟨ω, u⟩ m; simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m
    simp [← m.1.2]
  · intro ω _; simp
#print axioms differ
#print axioms real_ideal
#print axioms real_ideal_close
#print axioms fresh

/-! By rows: a point has a places; only guards in Gd are counted against calls. Nodes in Pn go by points,
    nodes in Kn (kept shut by an idle unreleased atom in sup) to the event FindK. -/
section Rows
variable {a : Nat} (pl : Fin a → X → W) (Gd Pn Kn : Finset (Fin N))
omit ok in
def Shut (k : Nat) (h : Hs W X N R) (x : X) (n : Fin N) (d : Df W X N) : Prop :=
  (∃ j, ∃ s ∈ Gd, ¬Rl h s ∧ ∀ Y, pl j (d.P Y) = Y s) ∨ (n ∈ Pn ∧ ∃ s, Grd k h (fun Y => x = d.P Y) s) ∨ n ∈ Kn
omit ok in
def GuardedRows (k : Nat) (k' : Fin R → Nat) (h : Hs W X N R) : Act W X N R → Prop
  | .ask x => ∀ n d, Nd h n d → Opn h n d ∨ Shut pl Gd Pn Kn k h x n d
  | .node n d => (∀ x, Shut pl Gd Pn Kn k h x n d) ∧
      ∀ m e, Nd h m e → (∀ Y, Agree h Y → d.P Y ≠ e.P Y) ∨ ∃ s, Grd k h (fun Y => d.P Y = e.P Y) s
  | .test j r => ∃ s, Grd (k' j) h (fun Y => r Y ≠ 0) s
  | _ => True
omit ok in
/-- in the ideal run F is called at the point of a node of Kn that is not open -/
def FindK (σ : Hs W X N R → Act W X N R) (T : Nat) (ω : Om W X N) : Prop :=
  ∃ i < T, (∃ x, σ (runI σ ω i) = .ask x) ∧ ∃ n ∈ Kn, ∃ t E, Pair σ T i n ω t E ∧ E ω.2
theorem bad_rows {k k'} (gd : ∀ (ω : Om W X N) t, GuardedRows pl Gd Pn Kn k k' (runI σ ω t) (σ (runI σ ω t))) (T : Nat) :
    #{ω : Om W X N | ¬Good σ T ω ∧ ¬FindK Kn σ T ω} * Fintype.card W ≤
      (T * a * #Gd + k * T * #Pn + k * N * N + ∑ j, k' j) * Fintype.card (Om W X N) := by
  let K : ((Fin T × Fin a × Gd) ⊕ (Fin T × Pn)) ⊕ (Fin N × Fin N) ⊕ Fin R → Om W X N → Nat → (Vl W N → Prop) → Prop
    | .inl (.inl p), ω, t, E => t = p.1 ∧ ∃ x, σ (runI σ ω p.1) = .ask x ∧ E = fun Y => pl p.2.1 x = Y p.2.2
    | .inl (.inr p), ω, t, E => Pair σ T p.1 p.2 ω t E
    | .inr (.inl p), ω, t, E => ∃ i e, σ (runI σ ω i) = .node p.1 e ∧ Pair σ T i p.2 ω t E
    | .inr (.inr j), ω, t, E => Tst σ T j ω t E
  let c : ((Fin T × Fin a × Gd) ⊕ (Fin T × Pn)) ⊕ (Fin N × Fin N) ⊕ Fin R → Nat :=
    Sum.elim (Sum.elim (fun _ => 1) fun _ => k) (Sum.elim (fun _ => k) k')
  let B y (ω : Om W X N) : Prop := ∃ t E, K y ω t E ∧ (∃ s, Grd (c y) (runI σ ω t) E s) ∧ E ω.2
  have sub : ({ω | ¬Good σ T ω ∧ ¬FindK Kn σ T ω} : Finset _) ⊆ univ.biUnion fun y => {ω | B y ω} := by
    intro ω m; simp only [mem_filter, mem_univ, true_and, mem_biUnion] at m ⊢
    by_contra z; refine m.1 ⟨fun i li n t E pr e => ?_, fun j t E ⟨r, l, p, v⟩ e => ?_⟩
    · obtain ⟨b, d, P, _, ne, p, f, rfl, rfl, o⟩ := id pr
      have u := gd ω i; have v := gd ω b; rw [p] at v
      cases q : σ (runI σ ω i) <;> rw [q] at f u <;> simp only [Pf, Option.some.injEq, reduceCtorEq] at f <;> subst f
      · rename_i x
        have sh : Shut pl Gd Pn Kn k (runI σ ω (max i b)) x n d := by
          rcases Nat.lt_or_gt_of_ne ne with l | l
          · rw [max_eq_left l.le]; exact (u n d (act_run.2 ⟨b, l, p⟩)).resolve_left fun y => o ⟨⟨_, q⟩, l, y⟩
          · rw [max_eq_right l.le]; exact v.1 x
        rcases sh with ⟨j, s, sg, r, g⟩ | ⟨np, g⟩ | nk
        · refine z ⟨.inl (.inl (⟨i, li⟩, j, ⟨s, sg⟩)), i, _, ⟨rfl, x, q, rfl⟩,
            ⟨s, fun ⟨w, y⟩ => r ⟨w, mono (le_max_left _ _) y⟩, fun Y _ => card_le_one.2 fun w1 m1 w2 m2 => ?_⟩, by rw [show x = _ from e]; exact g _⟩
          simp only [mem_filter, mem_univ, true_and, Function.update_self] at m1 m2; exact m1.symm.trans m2
        · exact z ⟨.inl (.inr (⟨i, li⟩, ⟨n, np⟩)), _, _, pr, g, e⟩
        · exact m.2 ⟨i, li, ⟨x, q⟩, n, nk, _, _, pr, e⟩
      · rename_i n' d'
        refine z ⟨.inr (.inl (n', n)), _, _, ⟨i, d', q, pr⟩, ?_, e⟩
        rcases Nat.lt_or_gt_of_ne ne with l | l
        · rw [max_eq_left l.le]; exact (u.2 n d (act_run.2 ⟨b, l, p⟩)).resolve_left fun y => y _ (agree ω i) e
        · rw [max_eq_right l.le]
          show ∃ s, Grd k _ _ s
          simpa only [eq_comm] using (v.2 _ _ (act_run.2 ⟨i, l, q⟩)).resolve_left fun y => y _ (agree ω b) e.symm
    · have u := gd ω t; rw [p] at u; subst v; exact z ⟨.inr (.inr j), t, _, ⟨r, l, p, rfl⟩, u, e⟩
  have each : ∀ y, #{ω | B y ω} * Fintype.card W ≤ c y * Fintype.card (Om W X N) := by
    intro y
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun ω m => mem_filter.2 (mem_filter.1 m))) (stop ok (c y) (K y) ?_ ?_)
    · rcases y with (p | p) | p | j
      · exact fun ⟨u, x, q, v⟩ ⟨u', x', q', v'⟩ => by
          rw [q] at q'; injection q' with q'; subst q'; exact ⟨u.trans u'.symm, v.trans v'.symm⟩
      · exact pair_uq ok
      · exact fun ⟨i, e, q, v⟩ ⟨i', e', q', v'⟩ => by obtain rfl := at_uniq ok q q'; exact pair_uq ok v v'
      · exact tst_uq ok
    · rcases y with (p | p) | p | j
      · exact fun e ⟨u, x, q, v⟩ => ⟨u, x, e p.1 u.ge ▸ q, v⟩
      · exact pair_cl
      · exact fun e ⟨i, d, q, v⟩ => ⟨i, d, e i (by obtain ⟨_, _, _, _, _, _, _, u, _⟩ := v; omega) ▸ q, pair_cl e v⟩
      · exact tst_cl
  calc _ ≤ (∑ y, #{ω | B y ω}) * Fintype.card W := Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ y, c y * Fintype.card (Om W X N) := by rw [sum_mul]; exact sum_le_sum fun y _ => each y
    _ = _ := by rw [← sum_mul]; simp [c, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
/-- By rows: |Pr_R[U] - Pr_I[U]| ≤ (T a |Gd| + k T |Pn| + k N² + Σ k') / |W| + Pr_I[FindK]. -/
theorem real_ideal_close_rows {k k'} (gd : ∀ (ω : Om W X N) t, GuardedRows pl Gd Pn Kn k k' (runI σ ω t) (σ (runI σ ω t))) (T : Nat) (U : Hs W X N R → Prop) :
    #{ω | U (runI σ ω T)} * Fintype.card W ≤ (#{ω | U (runR σ ω T).1} + #{ω | FindK Kn σ T ω}) * Fintype.card W +
      (T * a * #Gd + k * T * #Pn + k * N * N + ∑ j, k' j) * Fintype.card (Om W X N) ∧
    #{ω | U (runR σ ω T).1} * Fintype.card W ≤ (#{ω | U (runI σ ω T)} + #{ω | FindK Kn σ T ω}) * Fintype.card W +
      (T * a * #Gd + k * T * #Pn + k * N * N + ∑ j, k' j) * Fintype.card (Om W X N) := by
  exact close ok T (FindK Kn σ T) _ (bad_rows ok pl Gd Pn Kn gd T) U
#print axioms real_ideal_close_rows
end Rows
omit ok in
theorem len (ω : Om W X N) : ∀ t, (runI σ ω t).length = t | 0 => rfl | t + 1 => by simp [runI, len ω t]
end LedgerRules.MaskedWords

/-! A key cycle meets the discipline: 0 = z, 1 = t = F(0, gm z), 2 = F(1, t) + gm z, shown, for a map gm with small fibres; then any adversary
    calls F and may open z at any time. Control: two plaintexts on one point. -/
namespace LedgerRules.MaskedWords.CycleExamples
open Classical Finset
variable {W : Type} [AddCommGroup W] [Fintype W] (gm : W → W) (A : Hs W (Bool × W) 3 0 → Option (Bool × W))
def d1 : Df W (Bool × W) 3 := ⟨(· = 0), fun _ => False, fun Y => (false, gm (Y 0)), fun _ => 0⟩
def d2 : Df W (Bool × W) 3 := ⟨(· = 1), (· = 0), fun Y => (true, Y 1), fun Y => gm (Y 0)⟩
noncomputable def keyCyc (h : Hs W (Bool × W) 3 0) : Act W (Bool × W) 3 0 := match h.length with
  | 0 => .atom 0 | 1 => .node 1 (d1 gm) | 2 => .node 2 (d2 gm) | 3 => .rel 2
  | _ => if Rl h 0 ∧ ¬Rl h 1 then .rel 1 else (A h).elim (.rel 0) .ask
theorem step (ω) (t) : let h := runI (keyCyc gm A) ω t; let a := keyCyc gm A h
    (t = 0 ∧ a = .atom 0) ∨ (t = 1 ∧ a = .node 1 (d1 gm)) ∨ (t = 2 ∧ a = .node 2 (d2 gm)) ∨ (t = 3 ∧ a = .rel 2) ∨
    (4 ≤ t ∧ ((Rl h 0 ∧ a = .rel 1) ∨ ((Rl h 0 → Rl h 1) ∧ (a = .rel 0 ∨ ∃ x, a = .ask x)))) := by
  intro h a; have l : h.length = t := len ω t
  rcases t with _ | _ | _ | _ | t <;> simp only [a, keyCyc, l]
  · simp
  · simp
  · simp
  · simp
  refine .inr (.inr (.inr (.inr ⟨by omega, ?_⟩))); split
  · rename_i c; exact .inl ⟨c.1, rfl⟩
  · rename_i c; refine .inr ⟨fun z => not_not.1 fun y => c ⟨z, y⟩, ?_⟩
    cases A h
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
theorem nd {ω t n d} (p : Nd (runI (keyCyc gm A) ω t) n d) : (1 < t ∧ n = 1 ∧ d = d1 gm) ∨ (2 < t ∧ n = 2 ∧ d = d2 gm) := by
  obtain ⟨i, l, p⟩ := act_run.1 p; have s := step gm A ω i; simp only [p] at s
  rcases s with s | s | s | s | ⟨_, s | ⟨_, s | ⟨_, s⟩⟩⟩ <;> simp_all
theorem rl {ω t n} (p : Rl (runI (keyCyc gm A) ω t) n) : 3 < t ∧ (n = 1 → Rl (runI (keyCyc gm A) ω t) 0) := by
  obtain ⟨i, l, p⟩ := act_run.1 p; have s := step gm A ω i; simp only [p] at s
  rcases s with s | s | s | s | ⟨_, s | ⟨_, s | ⟨_, s⟩⟩⟩
  · simp at s
  · simp at s
  · simp at s
  · exact ⟨by omega, fun e => by simp [e] at s⟩
  · exact ⟨by omega, fun _ => let ⟨w, m⟩ := s.1; ⟨w, mono l.le m⟩⟩
  · exact ⟨by omega, fun e => by simp [e] at s⟩
  · simp at s
theorem rg (ω) {t} : (0 < t → Rg (runI (keyCyc gm A) ω t) 0) ∧ (1 < t → Rg (runI (keyCyc gm A) ω t) 1) ∧ (2 < t → Rg (runI (keyCyc gm A) ω t) 2) :=
  ⟨fun l => .inl (act_run.2 ⟨0, l, rfl⟩), fun l => .inr ⟨_, act_run.2 ⟨1, l, rfl⟩⟩, fun l => .inr ⟨_, act_run.2 ⟨2, l, rfl⟩⟩⟩
theorem cyc_ok (ω t) : Ok (runI (keyCyc gm A) ω t) (keyCyc gm A (runI (keyCyc gm A) ω t)) := by
  have g := rg gm A ω (t := t)
  rcases step gm A ω t with ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨l, ⟨_, s⟩ | ⟨_, s | ⟨_, s⟩⟩⟩ <;> rw [s]
  · simp [Ok, Rg, Nd, runI]
  · exact ⟨by simp [Rg, Nd, runI, keyCyc], fun s u => by simp only [d1, or_false] at u; exact u ▸ g.1 (by omega),
      fun Y Z e => by simp [d1, e 0 rfl], fun _ _ _ => rfl⟩
  · exact ⟨by simp [Rg, Nd, runI, keyCyc], fun s u => u.elim (fun u => u ▸ g.2.1 (by omega)) fun u => u ▸ g.1 (by omega),
      fun Y Z e => by simp [d2, e 1 rfl], fun Y Z e => by simp [d2, e 0 rfl]⟩
  · exact g.2.2 (by omega)
  · exact g.2.1 (by omega)
  · exact g.1 (by omega)
  · trivial
variable {k : Nat} (k1 : 1 ≤ k) (fib : ∀ y, #{w | gm w = y} ≤ k)
include k1 fib
theorem cyc_guarded (ω t) : Guarded k (fun _ => 0) (runI (keyCyc gm A) ω t) (keyCyc gm A (runI (keyCyc gm A) ω t)) := by
  have g1 : ∀ (h : Hs W (Bool × W) 3 0) x, ¬Rl h 0 → Grd k h (fun Y => x = (d1 gm).P Y) 0 := fun h x r => ⟨r, fun Y _ =>
    le_trans (card_le_card fun w m => by simp only [d1, mem_filter, mem_univ, true_and, Function.update_self] at m ⊢; rw [m]) (fib x.2)⟩
  have g2 : ∀ (h : Hs W (Bool × W) 3 0) x, ¬Rl h 1 → Grd k h (fun Y => x = (d2 gm).P Y) 1 := fun h x r => ⟨r, fun Y _ =>
    le_trans (card_le_one.2 fun a m b m' => by
      simp only [d2, mem_filter, mem_univ, true_and, Function.update_self] at m m'; simpa using m.symm.trans m') k1⟩
  rcases step gm A ω t with ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨l, ⟨_, s⟩ | ⟨c, s | ⟨x, s⟩⟩⟩ <;> rw [s] <;> try trivial
  · exact ⟨fun x => ⟨0, g1 _ x fun r => by have := (rl gm A r).1; omega⟩, fun m e p => by have := nd gm A p; omega⟩
  · refine ⟨fun x => ⟨1, g2 _ x fun r => by have := (rl gm A r).1; omega⟩, fun m e p => .inl fun Y _ => ?_⟩
    rcases nd gm A p with ⟨_, _, rfl⟩ | ⟨z, _⟩
    · simp [d1, d2]
    · omega
  · intro n d p
    by_cases r : Rl (runI (keyCyc gm A) ω t) 0 <;> rcases nd gm A p with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact .inl ⟨c r, fun s u => by simp only [d1, or_false] at u; exact u ▸ r⟩
    · exact .inl ⟨act_run.2 ⟨3, by omega, rfl⟩, fun s u => u.elim (fun u => u ▸ c r) fun u => u ▸ r⟩
    · exact .inr ⟨0, g1 _ x r⟩
    · exact .inr ⟨1, g2 _ x fun z => r ((rl gm A z).2 rfl)⟩
/-- the cycle costs 3 k T / |W| against any adversary with adaptive opening -/
theorem cycle (T : Nat) : Close (keyCyc gm A) T (k * T * 3) := real_ideal_close (cyc_ok gm A) (cyc_guarded gm A k1 fib) T
omit k1 fib
def e (c : W) : Df W W 3 := ⟨(· = 0), fun _ => False, fun Y => Y 0, fun _ => c⟩
def two (c : W) (h : Hs W W 3 0) : Act W W 3 0 := match h.length with
  | 0 => .atom 0 | 1 => .node 1 (e 0) | 2 => .node 2 (e c) | 3 => .rel 1 | _ => .rel 2
def U (c : W) (h : Hs W W 3 0) : Prop := ∃ y, (h.map (·.2)).take 2 = [y + c, y]
theorem two_ok (c : W) (ω t) : Ok (runI (two c) ω t) (two c (runI (two c) ω t)) := by
  have l := len (σ := two c) ω t
  rcases t with _ | _ | _ | _ | t <;> simp only [two, l]
  · simp [Ok, Rg, Nd, runI]
  · exact ⟨by simp [Rg, Nd, runI, two], fun s u => by simp only [e, or_false] at u; exact u ▸ .inl (act_run.2 ⟨0, by omega, rfl⟩),
      fun Y Z q => q 0 rfl, fun _ _ _ => rfl⟩
  · exact ⟨by simp [Rg, Nd, runI, two], fun s u => by simp only [e, or_false] at u; exact u ▸ .inl (act_run.2 ⟨0, by omega, rfl⟩),
      fun Y Z q => q 0 rfl, fun _ _ _ => rfl⟩
  · exact .inr ⟨_, act_run.2 ⟨1, by omega, rfl⟩⟩
  · exact .inr ⟨_, act_run.2 ⟨2, by omega, rfl⟩⟩
/-- the discipline fails: the event has chance 1 in the real run and at most 1 / |W| in the ideal one -/
theorem control (c : W) : (∀ ω, U c (runR (two c) ω 5).1) ∧ #{ω | U c (runI (two c) ω 5)} * Fintype.card W ≤ Fintype.card (Om W W 3) := by
  refine ⟨fun ω => ⟨ω.1 (ω.2 0), by simp [runR, two, e]⟩, ?_⟩
  have := stop (two_ok c) 1 (fun _ t E => t = 0 ∧ E = fun Y => Y 2 = Y 1 + c) (fun a b => ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩) fun _ a => a
  rw [Nat.one_mul] at this
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun ω m => ?_)) this
  simp only [mem_filter, mem_univ, true_and] at m ⊢
  refine ⟨0, _, ⟨rfl, rfl⟩, ⟨2, by simp [Rl, runI], fun Y _ => card_le_one.2 fun a p b q => ?_⟩, ?_⟩
  · simp at p q; rw [p, q]
  · obtain ⟨y, m⟩ := m; simp [runI, two, ansI] at m; rw [m.1, m.2]
#print axioms cycle
#print axioms control
end LedgerRules.MaskedWords.CycleExamples
