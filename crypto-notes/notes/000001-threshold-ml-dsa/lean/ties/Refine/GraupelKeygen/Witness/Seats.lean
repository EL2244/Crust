import Refine.GraupelKeygen.Witness.Zeros
/-! # Replies of zeros at each of three places, and calls whose ML-KEM returns -/
noncomputable section
namespace Refine.GraupelKeygen.Witness
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)
open Refine.GraupelFhe (Limbs)

def sizeAt (j : ℕ) (fs : List Field) : ℕ := len (fs.flatMap (·.common (first 3))) + len (fs.flatMap (·.own (first 3) j))
variable {j : ℕ}
theorem land_at (h3 : j < 3) {fs : List Field} {a b : Bytes} (ha : Fits (fs.flatMap (·.common (first 3))) a)
    (hb : Fits (fs.flatMap (·.own (first 3) j)) b) : land fs (first 3) j (a ++ b) =
      some ⟨fs, first 3, cut (fs.map fun f => len (f.common (first 3))) (a ++ b), cut (fs.map fun f => len (f.own (first 3) j)) b, none⟩ := by
  have r (f : Field) : f.ReadBy (first 3) j := .inl (old h3)
  simp only [land, r, if_true, if_neg (old h3), List.append_nil, ← ha.1, List.take_left', List.drop_left',
    List.length_append, Nat.le_add_right, ha, hb, and_self]
theorem receive_at (h3 : j < 3) {ch : Chan} (hp : ch.parties = first 3) (hj : ch.place = j) (r : Round) (src : ∀ f ∈ r.fields, f.src = .signers)
    (own : ∀ i f, r.fields[i]? = some f → f.Lists → r.data.getD i [] = noughts (len f.entry)) :
    ∃ l, ch.receive mute r (noughts (sizeAt j r.fields)) = .ok (l, ch.absorb mute l) ∧ Hushed r.fields l := by
  have e := land_at h3 (fits_zero (r.fields.flatMap (·.common (first 3)))) (fits_zero (r.fields.flatMap (·.own (first 3) j)))
  rw [List.replicate_append_replicate] at e
  change land _ _ _ (noughts (sizeAt j r.fields)) = some ⟨_, _, cut _ (noughts (sizeAt j r.fields)), _, _⟩ at e
  have hz : Hushed r.fields ⟨r.fields, first 3, cut (r.fields.map fun f => len (f.common (first 3))) (noughts (sizeAt j r.fields)),
      cut (r.fields.map fun f => len (f.own (first 3) j)) (noughts (len (r.fields.flatMap (·.own (first 3) j)))), none⟩ := by
    have c (i) := cut_zero (ns := r.fields.map fun f => len (f.common (first 3))) (n := sizeAt j r.fields)
      (by rw [← len_flatMap]; exact Nat.le_add_right _ _) i
    refine ⟨rfl, by rw [Landed.values, c]; exact readMod_zero _, fun i f k hf hl hs k3 => ?_⟩
    have en (k) (hk : k < 3) : f.entryOf (first 3) k = f.entry := if_neg (old hk)
    have co : len (f.common (first 3)) = len f.entry + (len f.entry + len f.entry) := by
      unfold Field.common Field.Lists at *
      split at hl <;> simp_all [three]
    simp only [Landed.entry, hf, c, getD_map _ hf, hs, three, co, List.map_cons, List.map_nil, en 0, en 1, en 2, Nat.ofNat_pos,
      Nat.one_lt_ofNat, Nat.lt_add_one]
    rw [cut_zero (by simp)]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals rfl
  refine ⟨_, ?_, hz⟩
  unfold Chan.receive
  rw [hp, hj, e]
  dsimp only
  rw [check_pos fun i f hf hl _ _ => (hz.entry i f j hf hl (src f (List.mem_of_getElem? hf)) h3).trans (own i f hf hl).symm,
    check_pos fun i f title hf ht hd => ?_]
  · rfl
  · rw [cut_zero (by rw [← len_flatMap]), getD_map _ hf, Field.own, if_pos hd, ht]
    simp only [Chan.tag, mute, first_zero, flatMap_zero, len_cons, len_nil, len_bytes, add_zero]
theorem sizeAt_small (h3 : j < 3) : ∀ r ∈ [25, 27, 28, 29, 30, 31], sizeAt j (ofAll r) < 2 ^ 20 ∧ ∀ f ∈ ofAll r, f.src = .signers := by
  have o := @old
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals simp [sizeAt, ofAll, Field.common, Field.own, Field.values, echo, plain, three, Field.entryOf, o, Parties.others, len_formsQ,
    Form.len, Form.summed, Form.mod, Form.bytes, bitsOf_P]

/-- The same answers, with capsules and secrets of zeros. -/
def loud : Outside := { hush with enc := fun _ _ => some (noughts 1568, noughts 32), dec := fun _ _ => some (noughts 32) }
@[reducible] def opens : graupel_keygen.Ext := { calm 0 0 with
  graupel_keygen_ext_decapsulate := fun _ _ => ok (some ⟨empty _⟩)
  graupel_keygen_ext_encapsulate := fun _ _ => do let v ← vec (noughts 1568); ok (some (v, ⟨empty _⟩)) }
theorem lawful_loud (w : Wide) : @Lawful opens loud := by
  obtain ⟨-, ⟨k1, k2, -, -, -⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, p, f1, f2, f3, f4, f5, f6⟩ := lawful 0 0 w
  letI := opens
  exact ⟨w, ⟨k1, k2, fun _ _ => spec_bind (vec_spec _ (small_fits (by simp))) fun v hv => (spec_ok _).2 (by
      simp only [loud, Option.map_some, hv, bytes_empty]; rfl), fun _ _ => (spec_ok _).2 (by simp only [loud, Option.map_some, bytes_empty]; rfl),
    fun _ h => h, fun _ _ _ h => by obtain rfl := Option.some.inj h; exact List.length_replicate⟩,
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, p, ⟨f1, f2, f3, f4, f5, f6⟩⟩
theorem bits_loud (v : Public) : v.bits loud = 0 := bits_hush v
theorem drawn_loud (v : Public) (c p) : v.drawn loud c p = 0 := rfl
theorem total_loud (v : Public) (c k) : (v.weigh loud c k).2 = 0 := by
  cases k <;> simp only [Public.weigh, Public.beta, drawn_loud, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, zero_sub, neg_eq_zero]
  rfl
theorem k4_loud (v : Public) {J} (h : Blank 0 J) (T : ℕ) : v.K4 loud T J :=
  ⟨fun y hy => by rw [h.mem y hy, ZMod.valMinAbs_zero]; positivity, fun c _ => by rw [joinedAt_blank h, total_loud, Int.cast_zero]⟩
theorem k5_loud (v : Public) {J} (h : Blank 0 J) (T N : ℕ) {y} (hy : ∀ i l k, y i l k = 0) : v.K5 loud T N J y := fun l k _ =>
  ⟨0, by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _, by simp [joinedAt_blank h, drawn_loud], fun i _ => by simp [hy]⟩
theorem listed_loud (v : Public) (l k) : v.listed loud 0 l k = 0 := by simp [Public.listed, drawn_loud]
end Refine.GraupelKeygen.Witness
