import Faest.QProof.IcmMuDefs
import Faest.Proof.IdealLink
/-! The random choices of a call in resampled mode. -/
namespace Faest.QI.MuA
open Prog hiding pure bind
open Ideal Ctx
variable {κ : Nat}

abbrev Keyed (κ : Nat) := List (BitVec κ × List Block)
abbrev slots (ks : Keyed κ) : List (BitVec κ × Block) := ks.flatMap fun a => a.2.map fun x => (a.1, x)
abbrev drawK (κ : Nat) (iv : Block) (sets : List (List (Nat × Nat))) : Prog Sig.empty (Keyed κ) :=
  mapList (fun s => (bits κ).bind fun k => .pure (k, ins iv s)) sets

theorem drawT_length (used) (sl : List (BitVec κ × Block)) : All (·.length = sl.length) (drawT used sl) := by
  induction sl generalizing used with
  | nil => exact rfl
  | cons a sl ih =>
    exact all_bind.2 (all_of_forall (fun t => (ih _).bind fun l e => by simpa using e) _)

theorem frac_le {N u b x : Rat} (h0 : 0 < N) (hb : b < N) (hu : u ≤ b) (hx : x ≤ 1 / N) : N / (N - u) * x ≤ 1 / (N - b) := by
  have h2 := inv_anti (a := N - b) (b := N - u) (by grind) (by grind)
  have h3 : 0 < (N - u)⁻¹ := Rat.inv_pos.2 (by grind)
  have h4 := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt (Rat.mul_pos h0 h3))
  have h5 : N * (N - u)⁻¹ * (1 / N) = (N - u)⁻¹ := by grind
  simp only [Rat.div_def] at *
  grind

theorem drawT_point {b : Nat} (hb : b < 2 ^ 128) (used) (sl : List (BitVec κ × Block)) (h : used.length + sl.length ≤ b)
    (i : Nat) (T : Triple κ 128) :
    (drawT used sl).expect (fun l => ind (l[i]? = some T)) ≤ ind (sl[i]? = some (T.1, T.2.1)) * (1 / (2 ^ 128 - b)) := by
  have hb' : (b : Rat) < 2 ^ 128 := by exact_mod_cast hb
  have p0 : (0 : Rat) < 1 / (2 ^ 128 - b) := one_div_pos (by grind)
  induction sl generalizing used i with
  | nil => simp [drawT, ind]
  | cons a sl ih =>
    simp only [drawT, expect_bind, expect_pure, List.length_cons] at h ⊢
    cases i with
    | succ i =>
      simp only [List.getElem?_cons_succ]
      exact expect_le _ fun t => ih (a.2 :: used) (by simp only [List.length_cons]; omega) i
    | zero =>
      simp only [List.getElem?_cons_zero, expect_const, Option.some.injEq]
      by_cases e : a = (T.1, T.2.1)
      · rw [ind_true e, Rat.one_mul]
        have hu : used.length < 2 ^ 128 := by omega
        refine Rat.le_trans (expect_permStep_le hu fun _ => ind_nonneg _) ?_
        have h1 : avg (fun t : Block => ind ((a.1, a.2, t) = T)) ≤ 1 / card Block :=
          avg_ind_le_of_unique fun x y hx hy => by simpa using hx.trans hy.symm
        have hu' : (used.length : Rat) ≤ b := by exact_mod_cast (by omega : used.length ≤ b)
        rw [card_bitVec] at h1
        exact frac_le (Rat.pow_pos (by decide)) hb' hu' (by exact_mod_cast h1)
      · rw [ind_false e, Rat.zero_mul]
        exact expect_le _ fun t => Std.le_of_eq (ind_false fun k => e (by rw [← k]))

theorem drawK_length (iv sets) : All (fun ks => (slots ks).length = sets.flatten.length) (drawK κ iv sets) := by
  induction sets with
  | nil => exact rfl
  | cons s sets ih =>
    simp only [mapList, bind_assoc', pure_bind']
    exact all_bind.2 (all_of_forall (fun k => ih.bind fun l e => by simpa [ins] using e) _)

theorem drawK_point (iv sets) (i : Nat) (k : BitVec κ) (x : Block) :
    (drawK κ iv sets).expect (fun ks => ind ((slots ks)[i]? = some (k, x))) ≤
      ind ((ins iv sets.flatten)[i]? = some x) * (1 / 2 ^ κ) := by
  induction sets generalizing i with
  | nil => simp [mapList, ind, ins]
  | cons s sets ih =>
    simp only [mapList, expect_bind, expect_pure, expect_bits, List.flatMap_cons, List.flatten_cons]
    rw [show ins iv (s ++ sets.flatten) = ins iv s ++ ins iv sets.flatten from List.map_append]
    by_cases c : i < (ins iv s).length
    · simp only [List.getElem?_append_left c, List.getElem?_append_left (show i < ((ins iv s).map _).length by simpa using c),
        expect_const, List.getElem?_map]
      by_cases e : (ins iv s)[i]? = some x
      · rw [ind_true e, Rat.one_mul, e]
        have := avg_ind_le_of_unique (p := fun k' : BitVec κ => Option.map (fun x => (k', x)) (some x) = some (k, x))
          fun a b ha hb => by simpa using ha.trans hb.symm
        simpa using this
      · rw [ind_false e, Rat.zero_mul]
        refine avg_le fun k' => Std.le_of_eq (ind_false fun h => e ?_)
        cases g : (ins iv s)[i]? <;> simp_all
    · have c' : (ins iv s).length ≤ i := by omega
      simp only [List.getElem?_append_right c',
        List.getElem?_append_right (show ((ins iv s).map _).length ≤ i by simpa using c'), List.length_map]
      exact avg_le fun _ => ih _

variable (C : Ctx) (H : Fn C.P.M)

def draw (mu : C.Mu) (sets : List (List (Nat × Nat))) : Prog Sig.empty (Block × Keyed C.P.lam × List (Triple C.P.lam 128)) :=
  (bits 128).bind fun ivpre => (drawK C.P.lam (ivOf C H ivpre mu) sets).bind fun ks =>
    (drawT [] (slots ks)).bind fun l => .pure (ivpre, ks, l)

def answer (ω : Block × Keyed C.P.lam × List (Triple C.P.lam 128)) (E : C.Ciph) : Block × List (List Block) :=
  (ω.1, ω.2.1.map fun a => a.2.map (E.enc a.1))

theorem expect_hRes (mu sets E f) : (hRes C H (.new mu sets) E).expect f = (draw C H mu sets).expect fun ω =>
    f (answer C ω (ω.2.2.foldl Cipher.swapIn E), ω.2.2.foldl Cipher.swapIn E) := by
  simp only [hRes, draw, expect_bind, expect_pure, answer]

theorem ev_sets (E : C.Ciph) (iv sets f) : Prog.ev H (mapList (fun s => (C.withE E).encSet iv s) sets) f =
    (drawK C.P.lam iv sets).expect fun ks => f (ks.map fun a => a.2.map (E.enc a.1)) := by
  induction sets generalizing f with
  | nil => rfl
  | cons s sets ih =>
    simp only [mapList, encSet, ev_bind, ev_bits, ev_pure, expect_bind, expect_pure, expect_bits, List.map_cons, ins,
      List.map_map] at ih ⊢
    simp only [ih]; rfl

theorem expect_real (mu sets E f) : (flat (S := C.MuSig) H (C.muReal E) (.new mu sets) ()).expect f = (draw C H mu sets).expect fun ω =>
    f (answer C ω E, ()) := by
  simp only [flat, draw, expect_bind, expect_pure, answer, expect_const, expect_fixH, muReal, muOracle, bind_eq, pure_eq,
    ev_bind, ev_bits, expect_bits, ev_pure, ite_true, ev_sets]
  rfl

theorem draw_length (mu sets) : All (fun ω => ω.2.2.length = sets.flatten.length ∧ (slots ω.2.1).length = sets.flatten.length)
    (draw C H mu sets) :=
  all_bind.2 (all_of_forall (fun _ => (drawK_length _ _).bind fun _ e => (drawT_length _ _).bind fun _ e' =>
    all_pure.2 ⟨e'.trans e, e⟩) _)

variable {C H}
theorem draw_point {K b : Nat} (hs : Spread C K H) (hb : b < 2 ^ 128) (mu) {sets : List (List (Nat × Nat))}
    (h : sets.flatten.length ≤ b) (i : Nat) (T) :
    (draw C H mu sets).expect (fun ω => ind (ω.2.2[i]? = some T)) ≤ K / 2 ^ 128 * (1 / 2 ^ C.P.lam) * (1 / (2 ^ 128 - b)) := by
  have hb' : (b : Rat) < 2 ^ 128 := by exact_mod_cast hb
  have p0 : (0 : Rat) ≤ 1 / (2 ^ 128 - b) := Rat.le_of_lt (one_div_pos (by grind))
  have p1 : (0 : Rat) ≤ 1 / 2 ^ C.P.lam := Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))
  simp only [draw, expect_bind, expect_pure, expect_bits]
  refine Rat.le_trans (avg_mono (g := fun p => ind ((ins (ivOf C H p mu) sets.flatten)[i]? = some T.2.1) *
    (1 / 2 ^ C.P.lam) * (1 / (2 ^ 128 - b))) fun p => ?_) ?_
  · refine Rat.le_trans (expect_mono_on (drawK_length _ _) fun ks e => drawT_point hb [] _ (by simpa [e] using h) i T) ?_
    simp only [Rat.mul_comm _ (1 / (2 ^ 128 - (b : Rat))), expect_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left (drawK_point ..) p0
  · rw [avg_mul_right, avg_mul_right]
    refine Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right ?_ p1) p0
    by_cases e : ∃ p, (ins (ivOf C H p mu) sets.flatten)[i]? = some T.2.1
    · obtain ⟨p, e⟩ := e
      refine Rat.le_trans (avg_mono fun p' => ind_mono fun e' => ?_) (hs mu (ivOf C H p mu))
      simp only [ins, List.getElem?_map] at e e'
      cases g : sets.flatten[i]? with
      | none => simp [g] at e
      | some tj =>
        simp only [g, Option.map_some, Option.some.injEq] at e e'
        exact Link.ivAdd_left_inj (e'.trans e.symm)
    · refine Rat.le_trans (avg_le fun p => Std.le_of_eq (ind_false fun k => e ⟨p, k⟩)) ?_
      exact Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (hs mu 0)

end Faest.QI.MuA
