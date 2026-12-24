import Faest.Proof.IdealBase
/-! Single-key PRP security of the ideal cipher. -/
namespace Faest.Ideal.Prp
open Prog hiding pure bind
variable {κ : Nat} {α : Type} {k0 : BitVec κ}

/-- The pairs under the hidden key, and the other entries. -/
def own (k0 : BitVec κ) (T : Tab κ 128) : List (Block × Block) := (T.filter (·.k = k0)).map fun e => (e.x, e.y)
def rest (k0 : BitVec κ) (T : Tab κ 128) : Tab κ 128 := T.filter (·.k ≠ k0)

theorem find_own (x : Block) (T : Tab κ 128) : find ⟨true, k0, x⟩ T = (own k0 T).lookup x := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    simp only [find, own, ite_true, List.find?_cons, List.filter_cons] at ih ⊢
    by_cases h : e.k = k0
    · by_cases h' : e.x = x
      · simp [h, h']
      · simp only [h, h', and_false, decide_false, decide_true, ite_true, List.map_cons, List.lookup_cons,
          beq_false_of_ne (Ne.symm h')]
        exact ih
    · simp only [h, false_and, decide_false, Bool.false_eq_true, ite_false]; exact ih

theorem lazy_own (x : Block) (T : Tab κ 128) (f : Block × List (Block × Block) → Rat) :
    (lazyPerm x (own k0 T)).expect f = (lazyE ⟨true, k0, x⟩ T).expect fun r => f (r.1, own k0 r.2) := by
  unfold lazyE
  rw [find_own]
  cases h : (own k0 T).lookup x with
  | some y => rw [lazyPerm_hit h]; rfl
  | none =>
    have : used ⟨true, k0, x⟩ T = (own k0 T).map (·.2) := by simp [used, own, Function.comp_def]
    rw [lazyPerm_fresh h, this]
    simp only [expect_bind, expect_pure]
    congr 1; funext y; simp [own, mk]

theorem le_of_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem mk_key {n : Nat} (c : CipherQ κ n) (a) : (mk c a).k = c.key := by unfold mk; split <;> rfl

theorem lazy_rest {c : CipherQ κ 128} (h : c.key ≠ k0) (T : Tab κ 128) (f : Block × Tab κ 128 → Rat) :
    (lazyE c (rest k0 T)).expect f = (lazyE c T).expect fun r => f (r.1, rest k0 r.2) := by
  have e1 : find c (rest k0 T) = find c T := by
    simp only [find, rest, List.find?_filter]
    congr 2; funext e
    by_cases he : e.k = c.key <;> simp [he, h]
  have e2 : used c (rest k0 T) = used c T := by
    simp only [used, rest, List.filter_filter]
    congr 2; funext e
    by_cases he : e.k = c.key <;> simp [he, h]
  unfold lazyE
  rw [e1, e2]
  cases find c T with
  | some y => rfl
  | none =>
    simp only [expect_bind, expect_pure]
    congr 1; funext y; simp [rest, mk_key, h]

theorem good_le (B : Prog (PrpSig.cipher κ 128) α) {T : Tab κ 128} (hT : WF T) {f : α → Rat} (hf : ∀ a, 0 ≤ f a) :
    (B.simulate (withLazy (S := PrpSig) lazyPerm) (own k0 T, rest k0 T)).expect
      (fun r => ind (∀ e ∈ r.2.2, e.k ≠ k0) * f r.1) ≤
      cexp T fun E => ((B.given E).lift (S := PrpSig) fun x => .pure (E.enc k0 x)).expect f := by
  induction B generalizing T with
  | pure a =>
    show _ ≤ cexp T fun _ => f a
    rw [cexp_const hT, simulate_pure, expect_pure]
    have := Rat.mul_le_mul_of_nonneg_right (ind_le_one (∀ e ∈ rest k0 T, e.k ≠ k0)) (hf a)
    rwa [Rat.one_mul] at this
  | unif m k ih =>
    show _ ≤ cexp T fun E => (Prog.unif m fun i => ((k i).given E).lift _).expect f
    simp only [simulate_unif, expect_unif]
    rw [cexp_avg]
    exact avg_mono fun i => ih i hT
  | query q k ih =>
    cases q with
    | inl x =>
      refine Rat.le_trans ?_ (le_of_eq' (cexp_step hT ⟨true, k0, x⟩ fun y E =>
        (((k y).given E).lift (S := PrpSig) fun x => .pure (E.enc k0 x)).expect f).symm)
      simp only [simulate_query, withLazy, expect_bind, expect_pure]
      rw [lazy_own]
      refine expect_mono_on (all_lazyE hT _) fun r hr => ?_
      have : rest k0 T = rest k0 r.2 := by
        rcases hr.2.2 with e | e
        · rw [e]
        · rw [e.2.2]; simp [rest, mk_key]
      rw [this]
      exact ih _ hr.1
    | inr c =>
      refine Rat.le_trans ?_ (le_of_eq' (cexp_step hT c fun y E =>
        (((k y).given E).lift (S := PrpSig) fun x => .pure (E.enc k0 x)).expect f).symm)
      simp only [simulate_query, withLazy, expect_bind, expect_pure]
      by_cases h : c.key = k0
      · refine Rat.le_trans (expect_le_on (all_lazyE (List.Pairwise.filter _ hT) c) fun r hr => ?_)
          (expect_nonneg _ fun r => cexp_nonneg fun E => expect_nonneg _ hf)
        obtain ⟨e, he, hk, -⟩ := find_some hr.2.1
        refine expect_le_on (all_withLazy _ _ _ hr.1) fun o ho => ?_
        rw [ind_false fun h' => h' e (ho.2.subset he) (hk.trans h), Rat.zero_mul]
        exact Rat.le_refl
      · rw [lazy_rest h]
        refine expect_mono_on (all_lazyE hT _) fun r hr => ?_
        have : own k0 T = own k0 r.2 := by
          rcases hr.2.2 with e | e
          · rw [e]
          · rw [e.2.2]; simp [own, mk_key, h]
        rw [this]
        exact ih _ hr.1

theorem le_real {B : Prog (PrpSig.cipher κ 128) α} {p} (hB : B.Calls p) {f : α → Rat} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    icm (fun E => ((B.given E).simulate (S := PrpSig) lazyPerm []).expect fun r => f r.1) ≤
      icm (fun E => avg fun k0 => ((B.given E).lift (S := PrpSig) fun x => .pure (E.enc k0 x)).expect f) + p / 2 ^ κ := by
  rw [← cexp_nil, ← cexp_nil, cexp_avg, lazy_eq (S := PrpSig) lazyPerm B [] WF.nil fun r _ => f r.1]
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (avg_mono fun k0 => good_le B WF.nil fun a => (hf a).1))
  show _ ≤ (avg fun k0 => (B.simulate (withLazy (S := PrpSig) lazyPerm) ([], [])).expect _) + _
  rw [← expect_avg_comm, ← expect_const (B.simulate (withLazy (S := PrpSig) lazyPerm) ([], [])) (p / 2 ^ κ), ← expect_add]
  refine expect_mono_on ((all_withLazy _ B [] WF.nil).and (withLazy_length _ hB [] [])) fun r hr => ?_
  rw [cexp_const hr.1.1]
  have h1 := avg_ind_le_length (p := fun k0 => ¬∀ e ∈ r.2.2, e.k ≠ k0) (r.2.2.map (·.k)) fun k hk =>
    Classical.byContradiction fun h => hk fun e he e' => h (List.mem_map.2 ⟨e, he, e'⟩)
  rw [card_bitVec, Rat.natCast_pow, List.length_map] at h1
  have h2 : (r.2.2.length : Rat) / 2 ^ κ ≤ p / 2 ^ κ :=
    div_le_div_right' (Rat.pow_nonneg (by decide)) (Rat.natCast_le_natCast.2 (by simpa using hr.2))
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.le_trans h1 h2))
  rw [← avg_add]
  refine le_avg fun k => ?_
  have := hf r.1
  by_cases h : ∀ e ∈ r.2.2, e.k ≠ k
  · rw [ind_true h, ind_false (fun h' => h' h)]; grind
  · rw [ind_false h, ind_true h]; grind

theorem expect_not (p : Prog Sig.empty α) (f : α → Rat) : p.expect (fun a => 1 - f a) = 1 - p.expect f := by
  have := expect_add p (fun a => 1 - f a) f
  rw [show (fun a => 1 - f a + f a) = fun _ => 1 by funext a; grind, expect_const] at this
  grind

theorem avg_not {β : Type} [Enum β] [Nonempty β] (f : β → Rat) : avg (fun a => 1 - f a) = 1 - avg f := by
  have := avg_add (fun a => 1 - f a) f
  rw [show (fun a => 1 - f a + f a) = fun _ => 1 by funext a; grind, avg_const] at this
  grind

end Faest.Ideal.Prp

namespace Faest
open Ideal Prp Prog

theorem idealPRP : IdealPRP := fun s T b B p hB => by
  generalize faest s T b = C at B hB
  have r (x) := @ind_nonneg x
  have r' (x) := @ind_le_one x
  have h1 := le_real hB (f := fun o => ind (o = true)) fun _ => ⟨r _, r' _⟩
  have h2 := le_real hB (f := fun o => 1 - ind (o = true)) fun o => by have := r (o = true); have := r' (o = true); grind
  simp only [expect_not, avg_not, icm] at h1 h2
  simp only [Ctx.prpReal, prpIdeal, prob_eq, expect_bind, expect_bits, expect_pure, icm]
  show _ ≤ (p : Rat) / 2 ^ C.P.lam ∧ _ ≤ (p : Rat) / 2 ^ C.P.lam
  generalize Prog.expect (idealCipher _ _) _ = X at h1 h2 ⊢
  generalize Prog.expect (idealCipher _ _) _ = Y at h1 h2 ⊢
  generalize (p : Rat) / 2 ^ C.P.lam = z at *
  grind

end Faest
