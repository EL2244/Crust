import Common.Hops.Proof.ToolsHold
import MoulinUnaided.Proof.Whole.Kem.Plan
import MoulinUnaided.Proof.Whole.Kem.WitSpec
open Common.Hop MoulinUnaided.Whole.Pairwise.KemCode
noncomputable section
namespace Moulin.Proof.Called.Wit
open Classical Shared.Games Common
open MoulinUnaided.Whole.Pairwise.KemCode (Code Table)
open Common.Hop (eval)
open MoulinUnaided.Whole.Pairwise.KemCode (Hash Ans law run)
theorem fit_append {n : ℕ} (m : Shared.Gauss.B n) (l : Bytes) : fit n (List.ofFn m ++ l) = m := funext fun i => by
  simp [fit, List.getD, List.getElem?_append_left]
theorem fit_shut (m x) : fit 32 (shut m x) = m := fit_append ..
theorem shut_len (m x) : (shut m x).length = 1568 := by simp only [shut, List.length_append, List.length_ofFn, List.length_replicate]
theorem shut_ne (m x) : shut m x ≠ [] := fun h => absurd (shut_len m x) (by rw [h]; decide)
theorem shut_inj {m m' x x'} (h : shut m x = shut m' x') : m = m' ∧ x 0 = x' 0 := by
  obtain ⟨a, b⟩ := List.append_inj h (by simp only [List.length_ofFn])
  exact ⟨List.ofFn_injective a, (List.replicate_right_injective (by decide)) b⟩
theorem plain : toy.Plain := by
  refine ⟨fun _ _ _ => trivial, fun y _ => ?_, fun _ c => ?_⟩ <;> simp only [toy] <;> split_ifs
  exacts [trivial, fun _ _ => trivial, trivial, fun _ _ _ => trivial]
theorem costs : toy.Costs 3 := by
  have a : 1 ≤ 3 := by decide
  have b : 1 ≤ 2 := by decide
  refine ⟨fun _ => ⟨a, fun _ => ⟨b, fun _ => trivial⟩⟩, fun y _ => ?_, fun _ c => ?_⟩ <;> simp only [toy] <;> split_ifs
  exacts [trivial, ⟨a, fun _ => ⟨b, fun _ => trivial⟩⟩, trivial, ⟨a, fun _ => ⟨b, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩]
variable (t : Table)
theorem gen_at (w) : ∃ r, ((toy.at t).gen w).1 = t.2 (r, 0, 0) 0 :: List.replicate 1535 (t.1 (.inl (fit 33 (List.ofFn r))) 0) ++ List.ofFn r ∧
    ((toy.at t).gen w).2 = ((toy.at t).gen w).1 ∧ r = bytes fun i => w (i.castLE (by decide)) := ⟨_, rfl, rfl, rfl⟩
theorem gen_len (w) : ((toy.at t).gen w).1.length = 1568 := by
  obtain ⟨r, e, -⟩ := gen_at t w
  simp only [e, List.length_append, List.length_cons, List.length_replicate, List.length_ofFn]
theorem gen_ne (w) : ((toy.at t).gen w).1 ≠ [] := fun h => absurd (gen_len t w) (by rw [h]; decide)
theorem enc_at {y} (h : y ≠ []) (m) :
    (toy.at t).enc y m = (shut (bytes m) (t.2 (rho y, 0, 0)), half (t.1 (.inl (fit 33 (List.ofFn (bytes m)))))) :=
  congrArg (eval t.at) (if_neg h)
theorem dec_at (y) {c} (h : c ≠ []) : (toy.at t).dec y c = if c = shut (fit 32 c) (t.2 (rho y, 0, 0)) then
    half (t.1 (.inl (fit 33 (List.ofFn (fit 32 c))))) else half (t.1 (.inr (fit 1600 (List.ofFn (rho y) ++ c)))) :=
  congrArg (eval t.at) (if_neg h)
theorem opens {y} (h : y ≠ []) (m) : (toy.at t).dec y ((toy.at t).enc y m).1 = ((toy.at t).enc y m).2 := by
  rw [enc_at t h, dec_at t y (shut_ne _ _), fit_shut, if_pos rfl]
omit t

theorem lazy_le {p p' : Prog Hash Ans Bool} {d : ENNReal} (hd : d ≠ ⊤) (h : ∀ g, fixed g p true ≤ fixed g p' true + d) :
    (lazy MoulinUnaided.Whole.Pairwise.KemCode.law p (fun _ => none) true).toReal ≤ (lazy MoulinUnaided.Whole.Pairwise.KemCode.law p' (fun _ => none) true).toReal + d.toReal := by
  have (z : Hash) : Countable (Ans z) := by cases z <;> infer_instance
  have := (tools.fixes Unit Empty Unit _ Unit Nothing _ MoulinUnaided.Whole.Pairwise.KemCode.law (pure ((), ())) (fun x => x.elim)
    (fun _ _ => pure false) fun _ => pure ()).2.2 p p p' 0 d (by simp) hd fun g => by rw [zero_mul, zero_add]; exact h g
  rwa [ENNReal.toReal_zero, zero_mul, zero_add] at this
def part (g : (z : Hash) → Ans z) : Table := (fun x => g (.inl (x.elim List.ofFn List.ofFn)), fun p => g (.inr p))
theorem fixed_run {β : Type} (g : (z : Hash) → Ans z) {p : Code β} (hp : NoDraw p) :
    fixed g (run call p) = .pure (eval (part g).at p) := by
  rw [run, fixed_eval g (noDraw_via hp fun s => by rcases s with _ | _ <;> exact fun _ => trivial), eval_via]
  congr 2; funext s; rcases s with _ | _ <;> rfl
theorem meets {W A : Type} [Fintype W] [Nonempty W] [Fintype A] (e : W ≃ A × Bits) (φ : W → Bool) (F : A → Bits)
    (h : ∀ w, φ w → (e w).2 = F (e w).1) : ((unif W).bind fun w => PMF.pure (φ w)) true ≤ (2 ^ 256)⁻¹ := by
  rw [show (unif W).bind (fun w => PMF.pure (φ w)) = (unif W).map φ from rfl, PMF.map_apply, tsum_fintype]
  have c : Fintype.card W = Fintype.card A * 2 ^ 256 := by rw [Fintype.card_congr e, Fintype.card_prod]; simp [ZMod.card]
  have a : (Fintype.card A : ENNReal) ≠ 0 := fun z => Fintype.card_ne_zero (α := W) (by rw [c, Nat.cast_eq_zero.1 z, zero_mul])
  calc _ ≤ ∑ w, if (e w).2 = F (e w).1 then (Fintype.card W : ENNReal)⁻¹ else 0 := Finset.sum_le_sum fun w _ => by
        split_ifs with a b
        exacts [(PMF.uniformOfFintype_apply _).le, (b (h w a.symm)).elim, zero_le, le_rfl]
    _ = ∑ x : A × Bits, if x.2 = F x.1 then (Fintype.card W : ENNReal)⁻¹ else 0 :=
        e.sum_comp fun x => if x.2 = F x.1 then (Fintype.card W : ENNReal)⁻¹ else 0
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [ENNReal.mul_inv (.inl a) (.inl (ENNReal.natCast_ne_top _)), ← mul_assoc, ENNReal.mul_inv_cancel a (ENNReal.natCast_ne_top _), one_mul]
theorem bound : ((2 : ENNReal) ^ 256)⁻¹.toReal = 1 / 2 ^ 256 := by simp
theorem never : (lazy MoulinUnaided.Whole.Pairwise.KemCode.law (pure false) (fun _ => none) true).toReal = 0 := by simp [lazy_pure]
theorem opening (g : (z : Hash) → Ans z) (w m) {β : Type} (F : Bytes × Bytes → Bytes × Bits → Code β) (hF : ∀ y c, NoDraw (F y c)) :
    let K := toy.at (part g)
    fixed g (run call (toy.gen w >>= fun y => toy.enc y.1 m >>= F y)) = .pure (eval (part g).at (F (K.gen w) (K.enc (K.gen w).1 m))) :=
  (fixed_run g (noDraw_bind (plain.1 _) fun _ => noDraw_bind (plain.2.1 _ _) (hF _))).trans
    (congrArg PMF.pure ((eval_bind ..).trans (eval_bind ..)))
theorem fail : toy.fail = 0 := by
  refine le_antisymm ((lazy_le (p' := pure false) (d := 0) (by simp) fun g => ?_).trans (by rw [never]; simp)) ENNReal.toReal_nonneg
  refine le_of_eq_of_le (congrArg (PMF.bind _ · true) (funext fun w => (opening g w.1 w.2
    (fun k c => toy.dec k.2 c.1 >>= fun y => pure (decide (y ≠ c.2))) fun _ _ =>
    noDraw_bind (plain.2.2 _ _) fun _ => trivial).trans (congrArg PMF.pure (a₂ := false) ((eval_bind ..).trans
      (decide_eq_false (not_not.2 (opens (part g) (gen_ne _ _) _))))))) ?_
  rw [PMF.bind_const]
  exact le_self_add
theorem clash : toy.clash ≤ 1 / 2 ^ 256 := by
  refine (lazy_le (p' := pure false) (d := (2 ^ 256)⁻¹) (by simp) fun g => ?_).trans (by rw [never, bound, zero_add])
  refine le_of_eq_of_le (congrArg (PMF.bind _ · true) (funext fun w => (opening g w.1 w.2.1
    (fun k c => toy.enc k.1 w.2.2 >>= fun c' => pure (decide (c.1 = c'.1))) fun _ _ =>
    noDraw_bind (plain.2.1 _ _) fun _ => trivial).trans (congrArg PMF.pure (eval_bind ..))))
    ((meets (Equiv.prodAssoc ..).symm _ (·.2) fun w h => ?_).trans le_add_self)
  have : ((toy.at (part g)).enc _ w.2.1).1 = ((toy.at (part g)).enc ((toy.at (part g)).gen w.1).1 w.2.2).1 := of_decide_eq_true h
  rw [enc_at _ (gen_ne _ _), enc_at _ (gen_ne _ _)] at this
  exact (bytes.injective (shut_inj this).1).symm
theorem blank : toy.Blank := ⟨fun _ => by simp only [toy, if_true], fun _ => by simp only [toy, if_true]; trivial⟩
end Moulin.Proof.Called.Wit
