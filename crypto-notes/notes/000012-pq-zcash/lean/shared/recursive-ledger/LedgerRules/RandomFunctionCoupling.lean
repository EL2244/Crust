import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto
/-! Classical: terms evaluated by a random function (real) against fresh words that are planted when a
    node opens (ideal). Any adaptive client; counts over all (F, Y). The games and the coupling. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LedgerRules.Priv.GapFileSlot
open Classical
variable {W G : Type} {a N : Nat}
abbrev Pt (W G : Type) (a : Nat) := G × (Fin a → W)
abbrev Df (W G : Type) (a N : Nat) := G × (Fin a → W ⊕ Fin N)
/-- call the function; register an atom or a node on constants and earlier nodes; release a value -/
inductive Act (W G : Type) (a N : Nat) | ask (x : Pt W G a) | atom (n : Fin N) | node (n : Fin N) (d : Df W G a N) | rel (n : Fin N)
abbrev Hs (W G : Type) (a N : Nat) := List (Act W G a N × W)
abbrev Om (W G : Type) (a N : Nat) := (Pt W G a → W) × (Fin N → W)
def pt (v : Fin N → W) (d : Df W G a N) : Pt W G a := (d.1, fun j => (d.2 j).elim id v)
def Nd (h : Hs W G a N) (n : Fin N) (d : Df W G a N) : Prop := ∃ w, (Act.node n d, w) ∈ h
def Rg (h : Hs W G a N) (n : Fin N) : Prop := (∃ w, (Act.atom n, w) ∈ h) ∨ ∃ d, Nd h n d
def Rl (h : Hs W G a N) (n : Fin N) : Prop := ∃ w, (Act.rel n, w) ∈ h
def Opn (h : Hs W G a N) (d : Df W G a N) : Prop := ∀ j s, d.2 j = .inr s → Rl h s
/-- equal once released nodes are replaced by their values -/
def Eqv (h : Hs W G a N) : W ⊕ Fin N → W ⊕ Fin N → Prop
  | .inl c, .inl c' => c = c' | .inr s, .inr s' => s = s' | .inl c, .inr s | .inr s, .inl c => (Act.rel s, c) ∈ h
/-- The client's discipline: a node is new, hidden when made, and released once it opens. -/
def Ok (h : Hs W G a N) : Act W G a N → Prop
  | .ask _ => ∀ n d, Nd h n d → Opn h d → Rl h n
  | .atom n => ¬Rg h n
  | .node n d => ¬Rg h n ∧ (∀ j s, d.2 j = .inr s → Rg h s) ∧ ¬Opn h d ∧ ∀ m e, Nd h m e → ¬(e.1 = d.1 ∧ ∀ j, Eqv h (e.2 j) (d.2 j))
  | .rel n => Rg h n
variable [Inhabited W] (σ : Hs W G a N → Act W G a N)
def Plant (Y : Fin N → W) (h : Hs W G a N) (x : Pt W G a) (n : Fin N) : Prop := ∃ d, Nd h n d ∧ Rl h n ∧ Opn h d ∧ pt Y d = x
noncomputable def ansI (ω : Om W G a N) (h : Hs W G a N) : Act W G a N → W
  | .ask x => if e : ∃ n, Plant ω.2 h x n then ω.2 e.choose else ω.1 x
  | .rel n => ω.2 n | _ => default
noncomputable def runI (ω : Om W G a N) : Nat → Hs W G a N
  | 0 => [] | t + 1 => (σ (runI ω t), ansI ω (runI ω t) (σ (runI ω t))) :: runI ω t
noncomputable def runR (ω : Om W G a N) : Nat → Hs W G a N × (Fin N → W)
  | 0 => ([], ω.2)
  | t + 1 => let s := runR ω t; match σ s.1 with
    | .ask x => ((.ask x, ω.1 x) :: s.1, s.2) | .rel n => ((.rel n, s.2 n) :: s.1, s.2) | .atom n => ((.atom n, default) :: s.1, s.2)
    | .node n d => ((.node n d, default) :: s.1, Function.update s.2 n (ω.1 (pt s.2 d)))
/-- the word that an action writes at position j -/
def word : Act W G a N → Fin a → Option W
  | .ask x, j => some (x.2 j) | .node _ d, j => (d.2 j).getLeft? | _, _ => none
def Hit (ω : Om W G a N) (i : Nat) (j : Fin a) (n : Fin N) : Prop := ¬Rl (runI σ ω i) n ∧ word (σ (runI σ ω i)) j = some (ω.2 n)
def Good (T : Nat) (ω : Om W G a N) : Prop := Function.Injective ω.2 ∧ ∀ i < T, ∀ j n, ¬Hit σ ω i j n

variable {σ}
theorem mem_run {ω : Om W G a N} {p} : ∀ {t}, p ∈ runI σ ω t ↔ ∃ i < t, p = (σ (runI σ ω i), ansI ω (runI σ ω i) (σ (runI σ ω i)))
  | 0 => by simp [runI]
  | t + 1 => by
    simp only [runI, List.mem_cons, mem_run (t := t)]
    exact ⟨fun h => h.elim (fun e => ⟨t, by omega, e⟩) fun ⟨i, l, e⟩ => ⟨i, by omega, e⟩,
      fun ⟨i, l, e⟩ => if q : i = t then .inl (q ▸ e) else .inr ⟨i, by omega, e⟩⟩
theorem mono {ω : Om W G a N} {p s t} (l : s ≤ t) (m : p ∈ runI σ ω s) : p ∈ runI σ ω t :=
  let ⟨i, q, e⟩ := mem_run.1 m; mem_run.2 ⟨i, by omega, e⟩
theorem act_run {ω : Om W G a N} {x t} : (∃ w, (x, w) ∈ runI σ ω t) ↔ ∃ i < t, σ (runI σ ω i) = x :=
  ⟨fun ⟨_, m⟩ => let ⟨i, q, e⟩ := mem_run.1 m; ⟨i, q, (Prod.mk.inj e).1.symm⟩, fun ⟨i, q, e⟩ => ⟨_, mem_run.2 ⟨i, q, by rw [e]⟩⟩⟩
theorem rel_val {ω : Om W G a N} {n t} (r : Rl (runI σ ω t) n) : (Act.rel n, ω.2 n) ∈ runI σ ω t :=
  let ⟨i, q, e⟩ := act_run.1 r; mem_run.2 ⟨i, q, by rw [e]; rfl⟩
variable (ok : ∀ (ω : Om W G a N) t, Ok (runI σ ω t) (σ (runI σ ω t)))
include ok
theorem nd_uniq {ω : Om W G a N} {n d t} (p : Nd (runI σ ω t) n d) :
    (∀ e, Nd (runI σ ω t) n e → e = d) ∧ ¬∃ w, (Act.atom n, w) ∈ runI σ ω t := by
  obtain ⟨i, _, p⟩ := act_run.1 p
  have k := ok ω i; rw [p] at k
  refine ⟨fun e q => ?_, fun q => ?_⟩ <;> obtain ⟨j, _, q⟩ := act_run.1 q <;> have k' := ok ω j <;> rw [q] at k' <;>
    rcases Nat.lt_trichotomy i j with l | rfl | l
  · exact absurd (.inr ⟨d, act_run.2 ⟨i, l, p⟩⟩) k'.1
  · rw [p] at q; injection q with _ q; exact q.symm
  · exact absurd (.inr ⟨e, act_run.2 ⟨j, l, q⟩⟩) k.1
  · exact k' (.inr ⟨d, act_run.2 ⟨i, l, p⟩⟩)
  · rw [p] at q; cases q
  · exact k.1 (.inl (act_run.2 ⟨j, l, q⟩))
theorem pt_inj {T} {ω : Om W G a N} (g : Good σ T ω) {n d m e} (p : Nd (runI σ ω T) n d) (q : Nd (runI σ ω T) m e)
    (E : pt ω.2 d = pt ω.2 e) : n = m := by
  have key : ∀ {n d m e i j}, i < j → j < T → σ (runI σ ω i) = .node n d → σ (runI σ ω j) = .node m e → pt ω.2 d ≠ pt ω.2 e := by
    intro n d m e i j l lt p q E
    have k := ok ω j; rw [q] at k
    refine k.2.2.2 n d (act_run.2 ⟨i, l, p⟩) ⟨(congrArg Prod.fst E :), fun x => ?_⟩
    have E := congrFun (congrArg Prod.snd E) x
    have h1 := g.2 i (by omega) x; have h2 := g.2 j lt x
    simp only [pt, Hit, p, q, word] at E h1 h2
    cases u : d.2 x <;> cases v : e.2 x <;> simp only [u, v, Eqv, Sum.elim_inl, Sum.elim_inr, id, Sum.getLeft?] at E h1 h2 ⊢
    · exact E
    · rw [E]; exact mono (Nat.le_of_lt l) (rel_val (not_not.1 fun r => h1 _ ⟨r, by rw [E]⟩))
    · rw [← E]; exact rel_val (not_not.1 fun r => h2 _ ⟨r, by rw [E]⟩)
    · exact g.1 E
  obtain ⟨i, li, p⟩ := act_run.1 p; obtain ⟨j, lj, q⟩ := act_run.1 q
  rcases Nat.lt_trichotomy i j with l | rfl | l
  · exact absurd E (key l lj p q)
  · rw [p] at q; injection q
  · exact absurd E.symm (key l li q p)
omit ok in
/-- swap the cell of each node's point with the node's own word -/
noncomputable def swap (h : Hs W G a N) (ω : Om W G a N) : Om W G a N :=
  (fun x => if e : ∃ n d, Nd h n d ∧ pt ω.2 d = x then ω.2 e.choose else ω.1 x,
   fun n => if e : ∃ d, Nd h n d then ω.1 (pt ω.2 e.choose) else ω.2 n)
theorem swap_pt {T} {ω : Om W G a N} (g : Good σ T ω) {n d} (p : Nd (runI σ ω T) n d) : (swap (runI σ ω T) ω).1 (pt ω.2 d) = ω.2 n := by
  have e : ∃ n d', Nd (runI σ ω T) n d' ∧ pt ω.2 d' = pt ω.2 d := ⟨n, d, p, rfl⟩
  simp only [swap, dif_pos e]; obtain ⟨_, q, E⟩ := e.choose_spec; rw [pt_inj ok g q p E]
theorem couple {T} {ω : Om W G a N} (g : Good σ T ω) : ∀ t ≤ T, (runR σ (swap (runI σ ω T) ω) t).1 = runI σ ω t ∧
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
    | node n d =>
      rw [q] at k
      have p : Nd (runI σ ω T) n d := act_run.2 ⟨t, by omega, q⟩
      have E : pt (runR σ (swap (runI σ ω T) ω) t).2 d = pt ω.2 d := by
        refine Prod.ext rfl (funext fun j => ?_); cases u : d.2 j <;> simp [pt, u]; exact rg _ (k.2.1 j _ u)
      refine ⟨rfl, fun m => ?_⟩
      simp only [E, swap_pt ok g p]
      by_cases c : m = n
      · subst c; exact ⟨fun _ => by simp, fun z => absurd ⟨d, _, List.mem_cons_self⟩ z⟩
      · simpa [Nd, c] using e2 m
    | ask x =>
      rw [q] at k
      refine ⟨?_, fun m => by simpa [Nd] using e2 m⟩
      simp only [ansI]; congr 2; split
      · rename_i e; obtain ⟨d, ⟨w, p⟩, _, _, E⟩ := e.choose_spec
        exact (congrArg _ E).symm.trans (swap_pt ok g ⟨w, mono (by omega) p⟩)
      · rename_i e; refine dif_neg fun ⟨n, d, p, E⟩ => ?_
        have o : Opn (runI σ ω t) d := fun j s u => not_not.1 fun r => g.2 t (by omega) j s ⟨r, by simp [q, word, ← E, pt, u]⟩
        obtain ⟨i, _, p⟩ := act_run.1 p
        rcases Nat.lt_trichotomy i t with c | rfl | c
        · exact e ⟨n, d, act_run.2 ⟨i, c, p⟩, k n d (act_run.2 ⟨i, c, p⟩) o, o, E⟩
        · rw [p] at q; cases q
        · have k' := ok ω i; rw [p] at k'
          exact k'.2.2.1 fun j s u => let ⟨w, r⟩ := o j s u; ⟨w, mono (by omega) r⟩
/-- The coupling is injective on good points. -/
theorem swap_inj {T} {ω ω' : Om W G a N} (g : Good σ T ω) (g' : Good σ T ω')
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
  by_cases q : ∃ n d, Nd (runI σ ω T) n d ∧ pt ω.2 d = x
  · obtain ⟨n, d, p, rfl⟩ := q
    have e : ∃ d, Nd (runI σ ω T) n d := ⟨d, p⟩
    have := congrFun (congrArg Prod.snd E) n
    simpa only [swap, dif_pos e, (nd_uniq ok p).1 _ e.choose_spec, ← ey] using this
  · have := congrFun (congrArg Prod.fst E) x; simpa only [swap, ← ey, dif_neg q] using this

omit ok in
/-- The ideal run does not read an unreleased word. -/
theorem blind (ω : Om W G a N) (n : Fin N) (w : W) : ∀ t, ¬Rl (runI σ ω t) n → runI σ (ω.1, Function.update ω.2 n w) t = runI σ ω t
  | 0, _ => rfl
  | t + 1, r => by
    have r0 : ¬Rl (runI σ ω t) n := fun ⟨v, m⟩ => r ⟨v, mono (by omega) m⟩
    have up : ∀ s, Rl (runI σ ω (t + 1)) s → Function.update ω.2 n w s = ω.2 s := fun s q => Function.update_of_ne (fun e : s = n => r (e ▸ q)) _ _
    have up0 : ∀ s, Rl (runI σ ω t) s → Function.update ω.2 n w s = ω.2 s := fun s ⟨v, m⟩ => up s ⟨v, mono (by omega) m⟩
    simp only [runI, blind ω n w t r0]; congr 2
    cases q : σ (runI σ ω t) with
    | rel m => exact up m (act_run.2 ⟨t, by omega, q⟩)
    | ask x =>
      have : Plant (Function.update ω.2 n w) (runI σ ω t) x = Plant ω.2 (runI σ ω t) x := by
        funext m; refine propext (exists_congr fun d => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun o => ?_)
        rw [show pt (Function.update ω.2 n w) d = pt ω.2 d from Prod.ext rfl (funext fun j => by
          cases u : d.2 j <;> simp only [pt, u, Sum.elim_inl, Sum.elim_inr]; exact up0 _ (o j _ u))]
      simp only [ansI, this]; split
      · rename_i e; obtain ⟨d, _, p, _⟩ := e.choose_spec; exact up0 _ p
      · rfl
    | _ => rfl

variable [Fintype W] [Fintype G]
open Finset
omit ok in
theorem fiber (S : Om W G a N → Prop) (n : Fin N) (h : ∀ ω w, S ω → S (ω.1, Function.update ω.2 n w) → w = ω.2 n) :
    #{ω | S ω} * Fintype.card W ≤ Fintype.card (Om W G a N) := by
  rw [← card_univ (α := W), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p => (p.1.1, Function.update p.1.2 n p.2)) (fun _ _ => by simp) ?_
  rintro ⟨ω, w⟩ m ⟨ω', w'⟩ m' E
  simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Prod.mk.injEq] at m m' E ⊢
  have e : ω' = (ω.1, Function.update ω.2 n (ω'.2 n)) := Prod.ext E.1.symm (funext fun s => by
    by_cases c : s = n
    · subst c; simp
    · have := congrFun E.2 s; simp [c] at this ⊢; exact this.symm)
  have := h ω (ω'.2 n) m.1 (e ▸ m'.1)
  exact ⟨by rw [e, this]; simp, by simpa using congrFun E.2 n⟩
omit ok in
theorem bad_le (T : Nat) : #{ω : Om W G a N | ¬Good σ T ω} * Fintype.card W ≤ (T * a * N + N * N) * Fintype.card (Om W G a N) := by
  let B : (Fin T × Fin a × Fin N) ⊕ (Fin N × Fin N) → Om W G a N → Prop
    | .inl p, ω => Hit σ ω p.1 p.2.1 p.2.2 | .inr p, ω => p.1 ≠ p.2 ∧ ω.2 p.1 = ω.2 p.2
  have sub : ({ω | ¬Good σ T ω} : Finset _) ⊆ univ.biUnion fun k => {ω | B k ω} := by
    intro ω m; simp only [Good, mem_filter, mem_univ, true_and, mem_biUnion, not_and_or, Function.Injective, not_forall, not_not] at m ⊢
    rcases m with ⟨x, y, e, c⟩ | ⟨i, l, j, n, e⟩
    · exact ⟨.inr (x, y), c, e⟩
    · exact ⟨.inl (⟨i, l⟩, j, n), e⟩
  have each : ∀ k, #{ω | B k ω} * Fintype.card W ≤ Fintype.card (Om W G a N) := by
    rintro (⟨i, j, n⟩ | ⟨x, y⟩)
    · refine fiber _ n fun ω w p q => ?_
      simp only [B, Hit, blind ω n w _ p.1] at p q; simpa [p.2, eq_comm] using q.2
    · refine fiber _ x fun ω w p q => ?_
      simp only [B] at p q; have := q.2; simp [Function.update_of_ne p.1.symm] at this; rw [this, p.2]
  calc _ ≤ (∑ k, #{ω | B k ω}) * Fintype.card W := Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _k : (Fin T × Fin a × Fin N) ⊕ (Fin N × Fin N), Fintype.card (Om W G a N) := by rw [sum_mul]; exact sum_le_sum fun k _ => each k
    _ = _ := by simp [Nat.mul_assoc]
/-- Classical: for every event U on T steps, Pr_ideal[U] ≤ Pr_real[U] + (T a N + N²) / |W|. (Apply to U and to its complement.) -/
theorem real_ideal (T : Nat) (U : Hs W G a N → Prop) : #{ω | U (runI σ ω T)} * Fintype.card W ≤
    #{ω | U (runR σ ω T).1} * Fintype.card W + (T * a * N + N * N) * Fintype.card (Om W G a N) := by
  have : #{ω | U (runI σ ω T) ∧ Good σ T ω} ≤ #{ω | U (runR σ ω T).1} :=
    card_le_card_of_injOn (fun ω => swap (runI σ ω T) ω)
      (fun ω m => by simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m ⊢; rw [(couple ok m.2 T (Nat.le_refl _)).1]; exact m.1)
      (fun ω m ω' m' E => by simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m m'; exact swap_inj ok m.2 m'.2 E)
  have s : #{ω | U (runI σ ω T)} ≤ #{ω | U (runI σ ω T) ∧ Good σ T ω} + #{ω : Om W G a N | ¬Good σ T ω} :=
    (card_le_card fun ω m => by simp only [mem_filter, mem_univ, true_and, mem_union] at m ⊢; tauto).trans (card_union_le _ _)
  have b := bad_le (σ := σ) T
  calc _ ≤ (#{ω | U (runR σ ω T).1} + #{ω : Om W G a N | ¬Good σ T ω}) * Fintype.card W := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [Nat.add_mul]; omega
omit ok in
/-- Counting core: a renaming of nodes, read off the visible transcript, that carries ideal runs of one client to the other. -/
theorem order {V : Type} {τ : Hs W G a N → Act W G a N} (T : Nat) (v0 v1 : Hs W G a N → V) (π : V → Equiv.Perm (Fin N))
    (h : ∀ ω : Om W G a N, v1 (runI τ (ω.1, ω.2 ∘ π (v0 (runI σ ω T))) T) = v0 (runI σ ω T)) (U : V → Prop) :
    #{ω | U (v0 (runI σ ω T))} ≤ #{ω | U (v1 (runI τ ω T))} := by
  refine card_le_card_of_injOn (fun ω => (ω.1, ω.2 ∘ π (v0 (runI σ ω T)))) (fun ω m => ?_) fun ω _ ω' _ E => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m ⊢; rw [h]; exact m
  · have e : v0 (runI σ ω T) = v0 (runI σ ω' T) := by rw [← h ω, ← h ω']; exact congrArg (fun x => v1 (runI τ x T)) E
    simp only [← e, Prod.mk.injEq] at E
    exact Prod.ext E.1 (funext fun n => by simpa using congrFun E.2 ((π (v0 (runI σ ω T))).symm n))
/-- Left or right on the real function: advantage at most 2 (T a N + N²) / |W|. -/
theorem left_right {V : Type} {τ : Hs W G a N → Act W G a N} (ok' : ∀ (ω : Om W G a N) t, Ok (runI τ ω t) (τ (runI τ ω t)))
    (T : Nat) (v0 v1 : Hs W G a N → V) (π : V → Equiv.Perm (Fin N))
    (h : ∀ ω : Om W G a N, v1 (runI τ (ω.1, ω.2 ∘ π (v0 (runI σ ω T))) T) = v0 (runI σ ω T)) (U : V → Prop) :
    #{ω | U (v0 (runR σ ω T).1)} * Fintype.card W ≤
      #{ω | U (v1 (runR τ ω T).1)} * Fintype.card W + 2 * ((T * a * N + N * N) * Fintype.card (Om W G a N)) := by
  have p := real_ideal ok T fun x => ¬U (v0 x)
  have q := real_ideal ok' T fun x => U (v1 x)
  have r := Nat.mul_le_mul_right (Fintype.card W) (order T v0 v1 π h U)
  have c1 := congrArg (· * Fintype.card W) (card_filter_add_card_filter_not (s := univ) fun ω : Om W G a N => U (v0 (runI σ ω T)))
  have c2 := congrArg (· * Fintype.card W) (card_filter_add_card_filter_not (s := univ) fun ω : Om W G a N => U (v0 (runR σ ω T).1))
  simp only [Nat.add_mul] at c1 c2
  have p' : #{ω | ¬U (v0 (runI σ ω T))} * Fintype.card W ≤ #{ω | ¬U (v0 (runR σ ω T).1)} * Fintype.card W + (T * a * N + N * N) * Fintype.card (Om W G a N) := by convert p
  omega
#print axioms left_right
end LedgerRules.Priv.GapFileSlot
