import KeyMoves.Statement.Engine
import KeyMoves.Proof.SizesDesign

/-! # Check rings whose vectors hold the four forms of a key

Each form has a check ring of its own, and each element holds one value. -/
noncomputable section
namespace KeyMoves.Witness.Engine
open Common Finset Function Classical
open MoulinTables (prime)
open KeyMoves.OnEngine (Forms)

/-- A check ring for `a` values modulo `p^n`, with an additive map onto them. -/
theorem exists_plain {p n w l : ℕ} (a : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hl : l ≠ 0) (hd : w ∣ l) (hr : 25 < p ^ w) {m : ℕ} (hm : m = p ^ n) :
    ∃ c : Check, c.Ok 25 ∧ c.k = p ^ l ∧ c.m = a ∧ ∃ χ : c.V →+ Fin a → ZMod m, Surjective χ := by
  subst hm
  obtain ⟨d, hd⟩ := hd
  have : NeZero w := ⟨fun z => hl (by rw [hd, z, zero_mul])⟩
  have : NeZero d := ⟨fun z => hl (by rw [hd, z, mul_zero])⟩
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨A, _, _, b, hA⟩ := (isGalois_zmod hp hn).step hp w
  rw [one_mul] at hA
  have := Finite.of_equiv _ b.equivFun.symm.toEquiv
  obtain ⟨pt, zero, units⟩ := hA.points hp hr
  obtain ⟨c, ⟨has, ok⟩, e, -⟩ := exists_check ⟨p, n, w, l, [(n, a)]⟩ hp hA d hd.symm (by simp) pt zero units
  refine ⟨c, ok, has.k_eq, by simpa using has.m_eq, ?_⟩
  obtain ⟨x, hx, up⟩ := has.forms
  have one : c.forms = 1 := by simpa using congrArg List.length hx
  let φ : Fin c.forms := ⟨0, by omega⟩
  have : (x φ, c.count φ) = (n, a) := by
    have : (x φ, c.count φ) ∈ List.ofFn fun φ => (x φ, c.count φ) := List.mem_ofFn.2 ⟨φ, rfl⟩
    rw [hx] at this; exact List.mem_singleton.1 this
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj this
  obtain ⟨u, onto, ker⟩ := up φ
  have inj : Injective u := (injective_iff_map_eq_zero _).2 fun y z => by
    obtain ⟨t, rfl⟩ := (ker y).1.1 z
    rw [e₁, has.points.nil, zero_mul]
  let ψ : c.E φ →+ ZMod (p ^ n) := ((b.coord 0).toAddMonoidHom.comp e.symm.toAddMonoidHom).comp (LinearEquiv.ofBijective u ⟨inj, onto⟩).symm.toAddMonoidHom
  have hψ : Surjective ψ := fun y => ⟨LinearEquiv.ofBijective u ⟨inj, onto⟩ (e (y • b 0)), by simp [ψ, -LinearEquiv.ofBijective_apply]⟩
  refine ⟨⟨⟨fun v i => ψ (v φ (i.cast e₂.symm)), by funext i; simp⟩, fun _ _ => by funext i; simp⟩, fun y => ?_⟩
  exact ⟨update 0 φ fun i => surjInv hψ (y (i.cast e₂)), by funext i; simp [surjInv_eq]⟩

/-- **Rings with forms exist,** at the errors of proofs/key-moves-by-rows.md and proofs/seed-engine.md, for each further part `X` of a string. -/
theorem exists_forms : ∃ c : Fin 4 → Check, (∀ i, (c i).Ok 25) ∧ rate c Check.m ≤ 1 / 2 ^ 242 ∧ rate c (fun _ => 2) ≤ 1 / 2 ^ 251 ∧ rate c (fun _ => 1) ≤ 1 / 2 ^ 252 ∧
    ∀ (X : Type) [AddCommGroup X] [Fintype X], Nonempty (Forms (sorts c X Unit ℕ)) := by
  obtain ⟨c₀, o₀, k₀, m₀, χ₀, s₀⟩ := exists_plain (n := 17) (w := 8) (l := 256) (5 * 256) Nat.prime_two (by simp) (by simp) (by norm_num) (by norm_num) rfl
  obtain ⟨c₁, o₁, k₁, m₁, χ₁, s₁⟩ := exists_plain (n := 16) (w := 8) (l := 256) (6 * 256) Nat.prime_two (by simp) (by simp) (by norm_num) (by norm_num) rfl
  obtain ⟨c₂, o₂, k₂, m₂, χ₂, s₂⟩ := exists_plain (p := q) (n := 1) (w := 1) (l := 11) (5 * 256) (by norm_num [q]) (by simp) (by simp) (by simp) (by norm_num [q])
    (pow_one q).symm
  obtain ⟨c₃, o₃, k₃, m₃, χ₃, s₃⟩ := exists_plain (p := prime) (n := 1) (w := 1) (l := 6) 256 MoulinTables.Wire.Witness.prime_prime (by simp) (by simp) (by simp)
    (by norm_num [prime, q]) (pow_one prime).symm
  let c : Fin 4 → Check := ![c₀, c₁, c₂, c₃]
  have sum (a : Check → ℕ) : rate c a = a c₀ / 2 ^ 256 + a c₁ / 2 ^ 256 + a c₂ / q ^ 11 + a c₃ / prime ^ 6 := by
    simp [rate, Fin.sum_univ_four, c, k₀, k₁, k₂, k₃]; norm_num
  refine ⟨c, fun i => by fin_cases i <;> assumption, ?_, ?_, ?_, fun X _ _ => ?_⟩
  iterate 3 rw [sum]; norm_num [m₀, m₁, m₂, m₃, prime, q]
  let at' (i : Fin 4) : (sorts c X Unit ℕ).V →+ (c i).V := Pi.evalAddMonoidHom (fun i => (c i).V) i
  exact ⟨{ of s := fun | 0 => surjInv s₀ fun i => s.1 i | 1 => surjInv s₁ fun i => s.2 i | 2 => surjInv s₂ (modq s.1)
                       | 3 => surjInv s₃ fun i => MoulinTables.gram s i
           wide := χ₀.comp (at' 0), narrow := χ₁.comp (at' 1), residue := χ₂.comp (at' 2), gram := χ₃.comp (at' 3)
           true _ := ⟨surjInv_eq s₀ _, surjInv_eq s₁ _, surjInv_eq s₂ _, surjInv_eq s₃ _⟩ }⟩

end KeyMoves.Witness.Engine
