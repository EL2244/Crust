import Forms.MlKem
import Refine.Seed.Statement.Keys
import Seed.Proof.MlKem
/-! The transform and the product of FIPS 203 in closed form. -/
namespace Refine.Seed
export _root_.Seed.MlKem (bitRev7)

theorem nttOne_form (f : Fin 256 → F) : nttOne f = fun m =>
    ∑ j : Fin 128, f ⟨2 * j.val + m.val % 2, by omega⟩ * 17 ^ ((2 * bitRev7 (m.val / 2) + 1) * j.val) := by
  delta nttOne; refine (Seal.wrap_eq _).trans ?_; exact funext (_root_.Seed.MlKem.NTT_form f)
theorem baseMul_form (a b : Fin 256 → F) : baseMul a b = fun m =>
    let i := m.val / 2
    let γ : F := 17 ^ (2 * bitRev7 i + 1)
    let a0 := a ⟨2 * i, by omega⟩; let a1 := a ⟨2 * i + 1, by omega⟩
    let b0 := b ⟨2 * i, by omega⟩; let b1 := b ⟨2 * i + 1, by omega⟩
    if m.val % 2 = 0 then a0 * b0 + a1 * b1 * γ else a0 * b1 + a1 * b0 := by
  delta baseMul; refine (Seal.wrap_eq _).trans ?_; exact funext (_root_.Seed.MlKem.MultiplyNTTs_form a b)

open Standards in
theorem pack12_bits : ∀ (n : ℕ) (v : List ℕ) (B : Bytes), v.length = 2 * n →
    bitsOfBytesLsb B = v.flatMap (fun a => (List.range 12).map a.testBit) → B.map (·.toNat) = pack12 v := by
  intro n v B hv h
  have e : ∀ (n : ℕ) (v : List ℕ), v.length = 2 * n → (∀ x ∈ pack12 v, x < 256) ∧
      bitsOfBytesLsb ((pack12 v).map (BitVec.ofNat 8)) = v.flatMap fun a => (List.range 12).map a.testBit := by
    intro n
    induction n with
    | zero => rintro (_ | _) h <;> simp_all [pack12, bitsOfBytesLsb]
    | succ n ih =>
      rintro (_ | ⟨a, _ | ⟨b, v⟩⟩) h <;> simp only [List.length_cons, List.length_nil] at h <;> try omega
      obtain ⟨h1, h2⟩ := ih v (by omega)
      refine ⟨by simp only [pack12, List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, h1⟩, ?_⟩
      rw [List.flatMap_cons, List.flatMap_cons, ← h2]
      simp only [pack12, bitsOfBytesLsb, List.map_cons, List.flatMap_cons, ← List.append_assoc]
      congr 1
      simp only [bitsLsb, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero, List.range_succ, List.range_zero, List.map_append,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, Fin.getElem_fin,
        ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      simp
      omega
  obtain ⟨h1, h2⟩ := e n v hv
  rw [Agree.MlKem.bitsOfBytesLsb_inj (h.trans h2.symm), List.map_map]
  exact (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h1 x hx)).trans (List.map_id _)

theorem flatMap_rows {m n N : ℕ} (h : N = m * n) (G : Fin N → ℕ) (b : ℕ → List Bool) (g : Fin m → Fin n → ℕ)
    (e : ∀ (i : Fin m) (j : Fin n) h, G ⟨i * n + j, h⟩ = g i j) :
    ((List.finRange m).flatMap fun i => (List.finRange n).flatMap fun j => b (g i j)) = (List.ofFn G).flatMap b := by
  subst h
  rw [List.ofFn_mul, List.flatten_eq_flatMap, List.flatMap_assoc, List.ofFn_eq_map, List.flatMap_map]
  exact List.flatMap_congr fun i _ => by simp only [id_eq, List.ofFn_eq_map, List.flatMap_map, e]

open Standards in
theorem bits_vec {k} (v : Fin k → Fin 256 → Fin 3329) :
    bitsOfBytesLsb (Fips203.ByteEncode.vec 12 (m := 3329) (.ofFn fun i => .ofFn (v i))).toList =
      (List.finRange k).flatMap fun i => (List.finRange 256).flatMap fun j => (List.range 12).map (v i j).val.testBit := by
  rw [Agree.MlKem.toList_ByteEncode_vec, bitsOfBytesLsb, List.flatMap_assoc, Vector.toList_ofFn, List.ofFn_eq_map,
    List.flatMap_map]
  refine List.flatMap_congr fun i _ => (Agree.MlKem.bits_ByteEncode 12 _).trans ?_
  rw [Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]

theorem vec_pack (v : Fin 4 → Fin 256 → Fin 3329) :
    (Standards.Fips203.ByteEncode.vec 12 (m := 3329) (.ofFn fun i => .ofFn (v i))).toList.map (·.toNat) =
      pack12 (List.ofFn fun c : Fin 1024 => (v ⟨c.val / 256, by omega⟩ ⟨c.val % 256, Nat.mod_lt _ (by norm_num)⟩).val) := by
  refine pack12_bits 512 _ _ (List.length_ofFn.trans (by norm_num)) ((bits_vec v).trans ?_)
  refine flatMap_rows (N := 1024) (by norm_num) _ (fun a => (List.range 12).map a.testBit) (fun i j => (v i j).val)
    fun i j _ => ?_
  exact congrArg₂ (fun i k => (v i k).val) (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

theorem encoded_form (t : _root_.Seed.Keys.Vec) : encoded t = pack12 (List.ofFn fun c : Fin 1024 =>
    (nttOne (t ⟨c.val / 256, by omega⟩) ⟨c.val % 256, Nat.mod_lt _ (by norm_num)⟩).val) := by
  have e (x : F) : x.val = Fin.val (n := 3329) x := rfl
  simp only [e]
  delta encoded; refine (Seal.wrap_eq _).trans ?_
  exact vec_pack fun i => nttOne (t i)

attribute [eqns encoded_form] encoded
attribute [eqns nttOne_form] nttOne
attribute [eqns baseMul_form] baseMul

end Refine.Seed
