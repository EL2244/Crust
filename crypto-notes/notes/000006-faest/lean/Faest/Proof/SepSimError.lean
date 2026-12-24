import Faest.Proof.SepSimErrorA
/-! The simulator of the oracle is close to the oracle. -/
namespace Faest.Sep.Sim
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {a : Nat} {S : Sig} {α β σ : Type} (h : Handler S Sig.empty σ)

def val (p : C.Adv S β) (st : σ) (φ : β × σ → C.Ciph → Rat) (E : C.Ciph) : Rat :=
  ((p.given E).simulate h st).expect (φ · E)

def real (s : BitVec (C.P.lam - a)) (R : C.RAdv (C.BrkSig a) S α) (st : σ) (φ : α × σ → C.Ciph → Rat) (E : C.Ciph) : Rat :=
  ((R.inWorld E ((C.withE E).brk a s fun _ => true)).simulate h st).expect (φ · E)

theorem has_cons {t : C.Known} {k x y k' x'} : Has (((k, x), y) :: t) k' x' ↔ Has t k' x' ∨ (k' = k ∧ x' = x) := by
  unfold Has
  rw [List.lookup_cons]
  by_cases e : (k', x') = (k, x)
  · rw [e, beq_self_eq_true]; simp [Prod.mk.inj e]
  · rw [beq_false_of_ne e]
    exact ⟨.inl, fun h => h.elim id fun h => absurd (Prod.ext h.1 h.2) e⟩

/-- A cipher call whose answer is entered in the table. -/
theorem link_step {T t} (hl : Link a T t) (c : CipherQ C.P.lam 128) :
    All (fun r => (C.weak a c.key = false → Link a r.2 t) ∧
      (Has t c.key (mk c r.1).x → Link a r.2 t) ∧
      (¬Has t c.key (mk c r.1).x → Link a r.2 (((c.key, (mk c r.1).x), (mk c r.1).y) :: t))) (lazyE c T) := by
  refine (all_lazyE hl.wf c).mono fun r ⟨h1, h2, h3⟩ => ?_
  have sub : ∀ e ∈ T, e ∈ r.2 := fun e he => by
    rcases h3 with e' | ⟨-, -, e'⟩ <;> rw [e']
    · exact he
    · exact .tail _ he
  have new : ∀ e ∈ r.2, e ∈ T ∨ e = mk c r.1 := fun e he => by
    rcases h3 with e' | ⟨-, -, e'⟩ <;> rw [e'] at he
    · exact .inl he
    · exact (List.mem_cons.1 he).symm
  have v (E) (hE : Agrees E r.2) := hl.val E fun e he => hE e (sub e he)
  refine ⟨fun w => ⟨h1, v, fun e he we => ?_⟩, fun k => ⟨h1, v, fun e he we => ?_⟩,
    fun k => ⟨h1, fun E hE k' x' y' hy => ?_, fun e he we => ?_⟩⟩
  · rcases new e he with m | rfl
    · exact hl.all e m we
    · rw [mk_k, w] at we; cases we
  · rcases new e he with m | rfl
    · exact hl.all e m we
    · rw [mk_k]; exact k
  · rw [List.lookup_cons] at hy
    by_cases e : (k', x') = (c.key, (mk c r.1).x)
    · rw [e, beq_self_eq_true] at hy
      obtain ⟨e', he, g1, g2, g3⟩ := find_some h2
      have := hE e' he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      cases hy
      unfold Ideal.mk
      cases f : c.fwd <;> simp only [f, ite_true, Bool.false_eq_true, ite_false] at g2 g3 ⊢ <;> rw [← g1, ← g2, ← g3] <;> exact this
    · rw [beq_false_of_ne e] at hy; exact v E hE _ _ _ hy
  · rcases new e he with m | rfl
    · exact has_cons.2 (.inl (hl.all e m we))
    · exact has_cons.2 (.inr ⟨mk_k _ _, rfl⟩)

theorem val_call (c : CipherQ C.P.lam 128) (k : Block → C.Adv S β) (st φ E) :
    val h (.query (.inr c) k) st φ E = val h (k (E.answer c)) st φ E := rfl

theorem step_le {T : Tab C.P.lam 128} (hT : WF T) (c) {f g : Block → C.Ciph → Rat} {x : Rat} {P} (hP : All P (lazyE c T))
    (e : ∀ r, P r → cexp r.2 (f r.1) ≤ cexp r.2 (g r.1) + x) :
    cexp T (fun E => f (E.answer c) E) ≤ cexp T (fun E => g (E.answer c) E) + x := by
  rw [cexp_step hT c f, cexp_step hT c g, ← expect_const (lazyE c T) x, ← expect_add]
  exact expect_mono_on hP e

theorem learn_le (k : C.Key) (xs : List Block) {T t} (hl : Link a T t) (g : C.Known → C.Adv S β) (st φ)
    {A : C.Ciph → Rat} {x : Rat}
    (e : ∀ T' t', Link a T' t' → (∀ k' x', Has t' k' x' ↔ Has t k' x' ∨ (k' = k ∧ x' ∈ xs)) →
      cexp T' A ≤ cexp T' (val h (g t') st φ) + x) :
    cexp T A ≤ cexp T (val h ((C.learn k xs t).bind g) st φ) + x := by
  induction xs generalizing T t with
  | nil => exact e T t hl fun _ _ => by simp
  | cons y xs ih =>
    unfold learn
    split
    · rename_i hy
      refine ih hl fun T' t' h1 h2 => e T' t' h1 fun k' x' => (h2 k' x').trans ?_
      rw [List.mem_cons]
      exact ⟨fun h => h.imp id fun h => ⟨h.1, .inr h.2⟩, fun h => h.elim .inl fun ⟨h1, h2⟩ =>
        h2.elim (fun h2 => .inl (h1 ▸ h2 ▸ hy)) fun h2 => .inr ⟨h1, h2⟩⟩
    · rename_i hy
      refine step_le hl.wf ⟨true, k, y⟩ (f := fun _ => A)
        (g := fun z => val h ((C.learn k xs (((k, y), z) :: t)).bind g) st φ) (link_step hl _) fun r hr => ?_
      refine ih (hr.2.2 hy) fun T' t' h1 h2 => e T' t' h1 fun k' x' => (h2 k' x').trans ?_
      rw [List.mem_cons]
      refine (or_congr_left has_cons).trans ?_
      show (_ ∨ _ ∧ x' = y) ∨ _ ↔ _
      rw [or_assoc, and_or_left]

theorem closed_step (hg : Good C) {t t' : C.Known} (hc : Closed t) {k x}
    (e : ∀ k' x', Has t' k' x' ↔ (Has t k' x' ∨ (k' = k ∧ x' = x)) ∨
      (k' = k ∧ x' ∈ if 2 ^ 127 < t.countP (·.1.1 == k) + 2 ^ C.g then allBits _ else C.cell x)) : Closed t' := by
  have other {k'} (hk : k' ≠ k) (x') : Has t' k' x' ↔ Has t k' x' := by rw [e]; simp [hk]
  split at e
  · have all (x') : Has t' k x' := (e _ _).2 (.inr ⟨rfl, mem_allBits _⟩)
    refine ⟨fun k' y y' h1 h2 => ?_, fun k' => ?_⟩ <;> by_cases hk : k' = k
    · exact hk ▸ all _
    · exact (other hk _).2 (hc.cells _ _ _ ((other hk _).1 h1) h2)
    · exact .inl (hk ▸ all)
    · simpa only [other hk] using hc.few k'
  · rename_i hn
    have own (x') : Has t' k x' ↔ Has t k x' ∨ x' ∈ C.cell x := by
      rw [e]
      exact ⟨fun h => h.elim (fun h => h.imp id fun (h : k = k ∧ x' = x) => h.2 ▸ (mem_cell hg).2 rfl) fun h => .inr h.2,
        fun h => h.elim (fun h => .inl (.inl h)) fun h => .inr ⟨rfl, h⟩⟩
    refine ⟨fun k' y y' h1 h2 => ?_, fun k' => ?_⟩ <;> by_cases hk : k' = k
    · subst hk
      exact (own _).2 (((own _).1 h1).imp (hc.cells _ _ _ · h2) fun h => (mem_cell hg).2 (h2.trans ((mem_cell hg).1 h)))
    · exact (other hk _).2 (hc.cells _ _ _ ((other hk _).1 h1) h2)
    · subst hk
      refine .inr ⟨(t.filter (·.1.1 == k')).map (·.1.2) ++ C.cell x, ?_, fun y hy => List.mem_append.2 (((own _).1 hy).imp_left fun h => ?_)⟩
      · simp only [List.length_append, List.length_map, ← List.countP_eq_length_filter, Ctx.cell, List.length_range]
        omega
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨l1, l2, rfl, -⟩ := List.lookup_eq_some_iff.1 hz
        exact List.mem_map.2 ⟨((k', y), z), List.mem_filter.2 ⟨by simp, by simp⟩, rfl⟩
    · simpa only [other hk] using hc.few k'

theorem eps_succ (n : Nat) : C.epsBrk a (n + 1) = C.epsBrk a n + C.epsBrk a 1 := by
  simp only [epsBrk, Rat.natCast_add, Rat.div_def]; grind

theorem eps_nonneg (n : Nat) : 0 ≤ C.epsBrk a n := by
  have := div_le_div_right' (c := 2 ^ (C.P.lam + a)) (Rat.pow_nonneg (by decide))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (show (0 : Rat) ≤ 2 ^ 8 by decide +kernel))
  rwa [Rat.div_def 0, Rat.zero_mul] at this

theorem main (hg : Good C) (hW : Window C) (ha : a < C.P.lam) (s : BitVec (C.P.lam - a)) {φ : α × σ → C.Ciph → Rat}
    (hφ : ∀ r E, 0 ≤ φ r E ∧ φ r E ≤ 1) (R : C.RAdv (C.BrkSig a) S α) {n} (hR : R.Uses n) {T t} (hl : Link a T t) (hc : Closed t) (st) :
    cexp T (real h s R st φ) ≤
      cexp T (val h (R.simulate (C.simBrk a s) t) st fun r => φ (r.1.1, r.2)) + C.epsBrk a n := by
  unfold Uses at hR
  induction R generalizing n T t st with
  | pure x =>
    have := eps_nonneg (C := C) (a := a) n
    show cexp T (φ (x, st)) ≤ cexp T (φ (x, st)) + _
    grind
  | unif m k ih =>
    show cexp T (fun E => (Prog.unif m fun i => ((k i).inWorld E _).simulate h st).expect _) ≤
      cexp T (fun E => (Prog.unif m fun i => (((k i).simulate _ t).given E).simulate h st).expect _) + _
    simp only [expect_unif]
    rw [cexp_avg, cexp_avg, ← avg_const (α := Fin (m + 1)) (C.epsBrk a n), ← avg_add]
    exact avg_mono fun i => ih i (hR i) hl hc st
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hR
    rcases q with (q | q) | c
    · show cexp T (fun E => ((h q st).bind fun r => ((k r.1).inWorld E _).simulate h r.2).expect _) ≤
        cexp T (fun E => ((h q st).bind fun r => (((k r.1).simulate _ t).given E).simulate h r.2).expect _) + _
      simp only [expect_bind]
      rw [cexp_expect, cexp_expect, ← expect_const (h q st) (C.epsBrk a n), ← expect_add]
      exact expect_mono _ fun r => ih r.1 (h2 r.1) hl hc r.2
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h1 rfl; omega⟩
      have i := ih (ans a s t q) (n := n) (h2 _) hl hc st
      have m := miss_le hg hW ha hl hc s q
      have c : cexp T (real h s (.query (.inl (.inr q)) k) st φ) ≤ cexp T fun E => real h s (k (ans a s t q)) st φ E +
          ind ((C.withE E).brk a s (fun _ => true) q ≠ ans a s t q) := cexp_mono fun E _ _ => by
        show real h s (k ((C.withE E).brk a s (fun _ => true) q)) st φ E ≤ _
        by_cases e : (C.withE E).brk a s (fun _ => true) q = ans a s t q
        · rw [e, ind_false fun h => h rfl, Rat.add_zero]; exact Rat.le_refl
        · have u : real h s (k ((C.withE E).brk a s (fun _ => true) q)) st φ E ≤ 1 := expect_le _ fun _ => (hφ _ _).2
          have v : 0 ≤ real h s (k (ans a s t q)) st φ E := expect_nonneg _ fun _ => (hφ _ _).1
          rw [ind_true e]; grind
      rw [cexp_add] at c
      show _ ≤ cexp T (val h ((k (ans a s t q)).simulate (C.simBrk a s) t) st fun r => φ (r.1.1, r.2)) + _
      rw [eps_succ]
      exact Rat.le_trans c (Rat.le_trans (Rat.add_le_add_right.2 i) (by rw [Rat.add_assoc]; exact Rat.add_le_add_left.2 (Rat.add_le_add_left.2 m)))
    · have h3 (r) : AtMost _ (k r) n := (h2 r).mono (Nat.sub_le _ _)
      by_cases w : C.weak a c.key = true
      · refine Rat.le_trans (step_le hl.wf c (f := fun z => real h s (k z) st φ) (g := fun z => val h ((C.learn c.key
          (if 2 ^ 127 < t.countP (·.1.1 == c.key) + 2 ^ C.g then allBits _ else C.cell (mk c z).x)
          (if (t.lookup (c.key, (mk c z).x)).isSome then t else ((c.key, (mk c z).x), (mk c z).y) :: t)).bind
            fun t => (k z).simulate (C.simBrk a s) t) st fun r => φ (r.1.1, r.2)) (link_step hl c) fun r hr => ?_)
          (Prp.le_of_eq' (congrArg (· + _) (congrArg _ (funext fun E => ?_))))
        · by_cases hk : Has t c.key (mk c r.1).x
          · rw [ite_eq_left (show (t.lookup _).isSome = true from hk)]
            refine learn_le h _ _ (hr.2.1 hk) _ st _ fun T' t' l e => ih _ (h3 _) l (closed_step hg hc (k := c.key) (x := (mk c r.1).x) fun k' x' => ?_) st
            rw [e]
            exact or_congr_left ⟨.inl, fun h => h.elim id fun h => h.1 ▸ h.2 ▸ hk⟩
          · rw [ite_eq_right (show ¬(t.lookup _).isSome = true from hk)]
            refine learn_le h _ _ (hr.2.2 hk) _ st _ fun T' t' l e => ih _ (h3 _) l (closed_step hg hc (k := c.key) (x := (mk c r.1).x) fun k' x' => ?_) st
            rw [e, has_cons]
        · simp only [simulate_query, simBrk, query_bind, val_call, w, ite_true, Ideal.mk]
          rw [bind_assoc']
          by_cases f : c.fwd = true
          · simp only [ite_eq_left f]; rfl
          · simp only [ite_eq_right f]; rfl
      · refine Rat.le_trans (step_le hl.wf c (f := fun z => real h s (k z) st φ)
          (g := fun z => val h ((k z).simulate (C.simBrk a s) t) st fun r => φ (r.1.1, r.2)) (link_step hl c) fun r hr =>
            ih _ (h3 _) (hr.1 (Bool.eq_false_iff.2 w)) hc st)
          (Prp.le_of_eq' (congrArg (· + _) (congrArg _ (funext fun E => ?_))))
        simp only [simulate_query, simBrk, query_bind, val_call, w, Bool.false_eq_true, ite_false, pure_bind']

theorem one_side (hg : Good C) (hW : Window C) (ha : a < C.P.lam) {R : C.RAdv (C.BrkSig a) S α} {n} (hR : R.Uses n) (st)
    {φ : α × σ → C.Ciph → Rat} (hφ : ∀ r E, 0 ≤ φ r E ∧ φ r E ≤ 1) :
    (C.brkLaw a).mean (fun E x => ((R.inWorld E x).simulate h st).expect (φ · E)) ≤
      icm (fun E => (((C.unbrk a R).given E).simulate h st).expect (φ · E)) + C.epsBrk a n := by
  have e1 : (C.brkLaw a).mean (fun E x => ((R.inWorld E x).simulate h st).expect (φ · E)) =
      avg fun s => cexp [] (real h s R st φ) := by
    rw [← cexp_avg, cexp_nil]
    simp only [Law.mean, brkLaw, expect_bind, expect_bits, expect_pure]; rfl
  have e2 : icm (fun E => (((C.unbrk a R).given E).simulate h st).expect (φ · E)) =
      avg fun s => cexp [] (val h (R.simulate (C.simBrk a s) []) st fun r => φ (r.1.1, r.2)) := by
    rw [← cexp_avg, cexp_nil]
    simp only [unbrk, given_bind, Forge.given_bits, Forge.given_pure, simulate_bind, simulate_bits, simulate_pure,
      expect_bind, expect_bits, expect_pure]; rfl
  rw [e1, e2, ← avg_const (α := BitVec (C.P.lam - a)) (C.epsBrk a n), ← avg_add]
  exact avg_mono fun s => main h hg hW ha s hφ R hR ⟨WF.nil, fun _ _ _ _ _ h => by simp at h, fun _ h => nomatch h⟩
    ⟨fun _ _ _ h => by simp [Has] at h, fun _ => .inr ⟨[], Nat.zero_le _, fun _ h => by simp [Has] at h⟩⟩ st

end Faest.Sep.Sim

namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal

theorem unbrk_close {C : Ctx} {a : Nat} {S : Sig} {α σ : Type} {R : C.RAdv (C.BrkSig a) S α} {T : Nat} (hg : Good C)
    (hW : Window C) (ha : a < C.P.lam) (hR : R.Uses T) (h : (q : S.Q) → σ → Prog Sig.empty (S.R q × σ)) (st : σ)
    (f : α × σ → C.Ciph → Bool) :
    let pr (E) (p : Prog S α) := ((p.simulate h st).bind fun r => .pure (f r E)).prob
    let real := (C.brkLaw a).mean fun E x => pr E (R.inWorld E x)
    let sim := icm fun E => pr E ((C.unbrk a R).given E)
    real - sim ≤ C.epsBrk a T ∧ sim - real ≤ C.epsBrk a T := by
  have h1 := Sim.one_side h hg hW ha hR st (φ := fun r E => ind (f r E = true)) fun _ _ => ⟨ind_nonneg _, ind_le_one _⟩
  have h2 := Sim.one_side h hg hW ha hR st (φ := fun r E => 1 - ind (f r E = true)) fun r E => by
    have := ind_nonneg (f r E = true); have := ind_le_one (f r E = true); grind
  simp only [Law.mean, icm, Prp.expect_not] at h1 h2
  simp only [Law.mean, icm, prob_eq, expect_bind, expect_pure]
  generalize Prog.expect (idealCipher _ _) _ = X at h1 h2 ⊢
  generalize Prog.expect (idealCipher _ _) _ = Y at h1 h2 ⊢
  grind

end Faest.Sep
