import Graupel.Trace.Proof.BlockSame
import Graupel.Trace.Proof.Constants
import Graupel.Trace.Proof.Counted
import Graupel.Trace.Proof.Digest
import Graupel.Trace.Witness.Spec
open Graupel.Proof.Rows
/-! # Witnesses and controls for the list of calls and the tests on constants -/
noncomputable section
namespace Graupel.Trace
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
open Graupel.Proof.Noise.Slots hiding Line

/-! ## Slots -/
theorem dvd_iff {n : ℕ} (hn : n ≤ 4) {y : RingSk} : Proof.Rows.tp ^ n ∣ y ↔ ∀ s, (769 : PairRing) ^ n ∣ wideHom s y := by
  rw [← apart n hn, pi_dvd_iff]; simp only [slots_apply]; rfl
theorem not_dvd {n k : ℕ} (hn : n ≤ 4) (h : ¬ (769 : PairRing) ^ n ∣ k) : ¬ Proof.Rows.tp ^ n ∣ (k : RingSk) := fun d =>
  h (by simpa using (dvd_iff hn).1 d (0, 0, 0))
theorem not_one : ¬ Proof.Rows.tp ^ 1 ∣ ((1 : ℕ) : RingSk) := not_dvd (by norm_num) (by rw [pow_one, ← low_zero]; decide +kernel)
theorem not_cube : ¬ Proof.Rows.tp ^ 4 ∣ ((769 ^ 3 : ℕ) : RingSk) := not_dvd le_rfl (by rw [four_zero, zero_dvd_iff]; decide +kernel)

/-! ## The list -/
deriving instance DecidableEq for Proof.Noise.Name
theorem tells {c c' : Line} (k : ∀ C α, C.Fits → c.steps (·.element ⟨C, α⟩) ≠ c'.steps (·.element ⟨C, α⟩)) : Tells c c' := fun a b h h' => by
  obtain ⟨C, fits⟩ := exists_fits
  have α : Streams := Classical.arbitrary _
  have e := (h C α).symm.trans (h' C α)
  simp only [unfolded, List.flatMap_append, List.flatMap_cons, List.append_cancel_left_eq, List.append_cancel_right_eq] at e
  exact k C α fits e
theorem told : OtherKey ∧ OtherLevel ∧ OtherScalar ∧ Swapped := by
  refine ⟨⟨by decide, fun _ _ _ _ _ => tells fun _ _ _ e => ?_⟩, fun _ _ _ _ _ _ _ ne => tells fun _ _ _ e => ?_,
    fun _ _ _ _ _ _ => tells fun C _ fits e => ?_, fun _ _ _ _ _ _ _ _ _ ne => tells fun _ _ _ e => ?_⟩
  · exact absurd (Step.image.inj (List.cons.inj e).1).2 (by decide)
  · exact ne (Step.down.inj (List.cons.inj (List.cons.inj e).2).1).2.2.1
  · have e : C.scalar 4 1 = C.scalar 4 (1 + 769 ^ 3) := congrArg Prod.snd (List.cons.inj (Step.sum.inj (List.cons.inj e).1).1).1
    have d := dvd_sub (fits.scalar 4 1) (fits.scalar 4 (1 + 769 ^ 3))
    rw [e, sub_sub_sub_cancel_left, show (1 + 769 ^ 3 : ZMod P4).val = 769 ^ 3 + (1 : ZMod P4).val by decide +kernel,
      Nat.cast_add, add_sub_cancel_right] at d
    exact not_cube d
  · exact ne (congrArg Prod.fst (List.cons.inj (Step.sum.inj (List.cons.inj e).1).1).1)
theorem missing : Missing := fun l h i hi k => by
  obtain ⟨E⟩ : Nonempty Env := inferInstance
  have e := congrArg List.length ((h E.C E.α).symm.trans (k E.C E.α))
  have s : l = l.take i ++ l[i] :: l.drop (i + 1) := by rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ] at e
  conv_lhs at e => rw [s]
  simp only [unfolded, List.flatMap_append, List.flatMap_cons, List.length_append, steps_length _] at e
  omega
/-- The first step of a call stands at its first wire. -/
theorem first_step (E) : ∀ (l : List Line) n, Numbered n l → ∀ c ∈ l, n ≤ c.first ∧
    (l.flatMap (·.steps E))[c.first - n]? = (c.steps E)[0]?
  | [], _, _ => fun _ h => nomatch h
  | c :: l, n, h => by
    have k := first_step E l _ h.2
    have len := steps_length E c
    rw [List.flatMap_cons]
    refine List.forall_mem_cons.2 ⟨⟨h.1.ge, ?_⟩, fun d hd => ?_⟩
    · rw [h.1, Nat.sub_self, List.getElem?_append_left (by omega)]
    · obtain ⟨le, eq⟩ := k d hd
      rw [Line.out, h.1] at le eq
      refine ⟨by omega, ?_⟩
      rw [List.getElem?_append_right (by omega), ← eq, len]
      congr 1
      omega
theorem capped : Capped := fun l h num fit c hc x n k => by
  obtain ⟨E⟩ : Nonempty Env := inferInstance
  obtain ⟨ws, run, -, has⟩ := fit E.C E.α ⟨0, 0, 0, 0, 0, 0⟩
  obtain ⟨a, b, -⟩ := has c hc
  have at' := (first_step (·.element E) l 0 num c hc).2
  rw [← unfolded, ← h E.C E.α, Nat.sub_zero, Line.steps, k] at at'
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.1 at'
  have r := (run ⟨_, lt⟩).2
  simp only [Fin.getElem_fin, eq] at r
  rw [k, show (Call.apply x n).main = 0 from rfl, add_zero] at a b
  obtain ⟨-, -, -, -, -, -, -, _, _, cuts, -⟩ := r
  exact ⟨a ▸ cuts.1, b ▸ cuts.2.1⟩
theorem step_ne {h h' c c' : ℕ} (ne : (h : ZMod (2 ^ 127 - 1)) * 3 ^ 75 + c ≠ h' * 3 ^ 75 + c') :
    (((h * 3 ^ 75 + c) % (2 ^ 127 - 1) : ℕ) : ZMod (2 ^ 127 - 1)) ≠ ((h' * 3 ^ 75 + c') % (2 ^ 127 - 1) : ℕ) := by
  simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using ne
theorem keeps {h h' : ℕ} (c : ℕ) (ne : (h : ZMod (2 ^ 127 - 1)) ≠ h') :
    (((h * 3 ^ 75 + c) % (2 ^ 127 - 1) : ℕ) : ZMod (2 ^ 127 - 1)) ≠ ((h' * 3 ^ 75 + c) % (2 ^ 127 - 1) : ℕ) := step_ne fun e => by
  have u : IsUnit ((3 : ℕ) : ZMod (2 ^ 127 - 1)) := (ZMod.isUnit_iff_coprime ..).2 (by decide +kernel)
  exact ne ((u.pow 75).mul_left_inj.1 (add_right_cancel e))
theorem fold_ne {β : Type} {f : ℕ → β → ℕ}
    (hf : ∀ (h h' : ℕ) x, (h : ZMod (2 ^ 127 - 1)) ≠ h' → ((f h x : ℕ) : ZMod (2 ^ 127 - 1)) ≠ (f h' x : ℕ)) : ∀ (l : List β) (h h' : ℕ),
    (h : ZMod (2 ^ 127 - 1)) ≠ h' → ((l.foldl f h : ℕ) : ZMod (2 ^ 127 - 1)) ≠ (l.foldl f h' : ℕ)
  | [], _, _, ne => ne
  | x :: l, _, _, ne => fold_ne hf l _ _ (hf _ _ x ne)
theorem moved : Moved := fun before after a b x y ne hx hy e => by
  have inner := fold_ne (f := fun h x => (h * 3 ^ 75 + x + 2) % (2 ^ 127 - 1)) fun _ _ x k => by
    simpa only [add_assoc] using keeps (x + 2) k
  simp -implicitDefEqProofs only [digest, List.foldl_append, List.foldl_cons] at e
  refine fold_ne (fun _ _ l k => inner l _ _ (keeps 1 k)) after _ _ (inner b _ _ ?_) (congrArg _ e)
  rw [add_assoc, add_assoc]
  refine step_ne fun k => ne ?_
  have := (ZMod.natCast_eq_natCast_iff' ..).1 (add_left_cancel k)
  omega
theorem uncounted : Uncounted := by
  refine ⟨fun C α => (Same.reads.1 C α).trans ?_, fun h => ?_⟩
  · rw [unfolded, unfolded, List.flatMap_map]; rfl
  · obtain ⟨c, hc, pos⟩ := List.any_eq_true.1 Copy.lines_counts.2.2
    exact (Nat.blt_eq.mp pos).ne (h _ (List.mem_map_of_mem hc))
theorem renamed : Renamed := ⟨funext fun _ => by simp only [Constant.element, diagonal, show giant 15 = giant 23 by decide], by decide⟩
set_option maxRecDepth 100000 in
theorem slipped : Slipped := by
  have k : Copy.folded ((lines.map Line.slipped).map Line.code) 0 < 2 ^ 127 - 1 ∧
      Copy.folded ((lines.map Line.slipped).map Line.code) 0 ≠ 110975007313494324639488218276853265939 := by decide +kernel
  exact fun e => k.2 ((Copy.folded_eq _ _ k.1).1.trans (e.trans Copy.lines_sums.1))
theorem wraps (before after a b x) :
    digest (before ++ (a ++ (x + (2 ^ 127 - 1)) :: b) :: after) = digest (before ++ (a ++ x :: b) :: after) := by
  simp -implicitDefEqProofs only [digest, List.foldl_append, List.foldl_cons, ← add_assoc, add_right_comm _ (2 ^ 127 - 1) 2, Nat.add_mod_right]
set_option maxRecDepth 100000 in
theorem shared : Shared := by
  obtain ⟨⟨n, c, l, s, e⟩, hc, k⟩ := List.any_eq_true.1
    (by decide +kernel : lines.any (fun c => match c.call with | .rescale .. => true | _ => false) = true)
  have lt := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 Copy.lines_counts.2.1 _ hc)).2
  cases c with
  | rescale x d =>
    obtain ⟨a, b, split⟩ := List.append_of_mem hc
    have le : d ≤ l := (Nat.blt_eq.mp lt).le
    refine ⟨a ++ ⟨n, .rescale x d, l + (2 ^ 127 - 1), s, e⟩ :: b, ?_, ?_, told.2.1 n x d l _ s e (by omega) a b (split ▸ Same.reads.1)⟩
    · rw [← Copy.lines_counts.1, split]; simp
    · rw [split, List.map_append, List.map_append, List.map_cons, List.map_cons]
      refine Eq.trans ?_ (wraps _ _ [_] _ (l - d))
      rw [← Nat.sub_add_comm le]; rfl
  | _ => exact absurd k Bool.false_ne_true

/-! ## The constants -/
theorem met : Met := exists_fits.elim fun C fits =>
  ⟨fun α c => c.element ⟨C, α⟩, fun x _ => passed C x.1 fits x.2, fun _ _ _ _ h => h C⟩
theorem untested : Untested := fun α C fits e => not_one (by simpa [show C.scalar 1 0 = 1 from e] using fits.scalar 1 0)
theorem unlike : Unlike := fun α => by
  refine ⟨⟨0, funext fun s => ?_⟩, ⟨1, funext fun s => ?_⟩, fun C h => ?_⟩
  · simp [slots_apply, Pattern.value]; rfl
  · simp [slots_apply, Pattern.value, map_ofNat]; rfl
  · have : (Pattern.spots []).value = (Pattern.marks [] 0).value := funext fun s => by simp [Pattern.value]
    simp only [Constant.element, this] at h
    exact absurd (h.1.symm.trans h.2) (by norm_num)
theorem sample : Sample := fun α => by
  have a : Proof.Rows.tp ^ 1 ∣ five ![-18, -19, -18, -19] - (284991778028 : ℕ) := (numbers.2.2.1 1 (by norm_num) _ _).2 (by
    simp only [pow_one, ← low_zero, zeta_eq]; decide +kernel)
  refine ⟨a, fun b => not_one ?_⟩
  have b : Proof.Rows.tp ^ 1 ∣ five ![-18, -19, -18, -19] - (284991778028 + 1 : ℕ) := b
  simpa only [sub_sub_sub_cancel_left, Nat.cast_add, add_sub_cancel_left] using dvd_sub a b
theorem witnesses : Witnesses :=
  ⟨⟨told.1, told.2.1, told.2.2.1, told.2.2.2, missing⟩, ⟨capped, uncounted, renamed⟩, ⟨moved, slipped, shared⟩,
    met, untested, unlike, sample⟩
end Graupel.Trace
