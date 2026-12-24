import NistP.Small.Extra.Claim
import NistP.Small.Check.ExtraApart
/-! # What the parts of the trees of check_claim and verify_even give -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree SigHom Sig)
set_option exponentiation.threshold 600

section maps
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (K : Consts) (H : SigHom S T φ g)
include H
omit rt
include K in
theorem equalTo_map (n x y v j a b c) : (equalTo S n x y v j a b c).map g = equalTo T (onNeeds g n) (g x) (g y) (v.map g) j (a.map g) (b.map g) (c.map g) := by
  have e := run_map K H 26 ((10, x) :: (11, y) :: (List.range 4).map fun i => (20 + i, kept S v (j + i))) H.inp
  simp only [program, pairs, List.map_cons, List.map_map, Function.comp_def] at e
  simp only [equalTo, kept_map H, e, vals_map, needs_map, nth_map H, RTree.map, isZero, f_map H, List.map_append, List.map_cons, List.map_nil]

theorem apartTo_map (l u2 u1) {go go'} (hg : ∀ n v j, (go n v j).map g = go' (onNeeds g n) (v.map g) j) : (apartTo S K l u2 u1 go).map g = apartTo T K (pairs g l) (g u2) (g u1) go' := by
  have a (u) := run_map K H 6 ((11, u) :: l) H.inp
  have d := run_map K H 11 [(12, u1)] H.inp
  have s (v ds m) := run_map K H 46 ((List.range 4).map fun j => (20 + j, kept S v (1 + j))) (picking_map K H ds m)
  simp only [program, pairs, List.map_cons, List.map_nil, List.map_map, Function.comp_def] at a d s
  have b : f T "add" [g u2, g u2] = g (f S "add" [u2, u2]) := by simp [f_map H]
  simp only [apartTo, pairs, b, ← reduce_map H, a, d, vals_map, ← List.map_tail, kept_map H, s, needs_map, nth_map H, RTree.map, status_map H, hg, isZero, List.map_append,
    List.map_cons, List.map_nil, pickNeeds_map K H, H.num]
  simp only [f_map H, List.map_cons, List.map_nil]

theorem shortened_map (a b x) {go go'} (hg : ∀ n p q i, (go n p q i).map g = go' (onNeeds g n) (g p) (g q) i) : (shortened S K a b x go).map g = shortened T K (g a) (g b) (x.map g) go' := by
  simp [shortened, RTree.map, hg, below, odd, Expect.sub, signsOf, isZero, opposite, turning, f_map H, reduce_map H, wmul_map H, H.num, H.call, apply_ite g]
end maps

variable {C : Curve} {K : Consts} {ι : ℕ → List ℕ} {R : C.S}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

omit rt in
/-- From place j on, v has (X, N) over E, E² and E³. -/
def Placed (v : List (List ℕ)) (j : ℕ) (E : C.F) (w : C.F × C.F) : Prop := ∀ i < 4, v.getD (j + i) [0] = [[w.1.val, w.2.val, (E ^ 2).val, (E ^ 3).val].getD i 0]

theorem equalTo_real {n x y v j a b c r} (N : ∀ x ∈ n, (D).pre x.1 x.2) {A Q : C.Point} (q : At C x y Q) {E w} (p : Placed v j E w) (o : Arrived A E w)
    (same : A = Q → RTree.Holds (D) a r) (other : A ≠ Q → RTree.Holds (D) b r) (unknown : E = 0 → RTree.Holds (D) c r) : (equalTo (S) n [x] [y] v j a b c).Holds (D) r := by
  simp only [equalTo, with_real]
  generalize hl : ((10, [x]) :: _ : List (ℕ × List ℕ)) = L
  obtain ⟨e, ne⟩ := vals_of (equal_real (R := R) (ι := laid L (S).inp) (r := w) (z := (E ^ 2, E ^ 3)) (hl ▸ rfl) (hl ▸ rfl) q.1 q.2.1
    (hl ▸ ⟨p 0 (by decide), p 1 (by decide)⟩) (hl ▸ ⟨p 2 (by decide), p 3 (by decide)⟩)) ⟨_, _, rfl⟩
  simp only [e, nth_real, zero_real, List.getD_cons_succ, List.getD_cons_zero, ZMod.val_eq_zero, pow_eq_zero_iff two_ne_zero, two_mul (y : C.F)]
  exact fork_if (List.forall_mem_append.2 ⟨N, ne⟩) unknown fun z => fork_if (by simp) (fun t => same ((Half.equal_iff z (o z) q.2.2).1 t)) fun t => other fun s => t ((Half.equal_iff z (o z) q.2.2).2 s)

variable (k : K.Of C R)
include k

theorem apartTo_real (G : HasPublic C K ι 300 C.G) {P : C.Point} (hP : P ≠ 0) {tables} (hc : ∀ l rest, (∀ a ∈ l, a.1 < 24) → HasComb K 2 (laid (l ++ tables) rest) P)
    {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) (h0 : k₂ ≠ 0) {go r} (none : (2 * k₂ : C.S) • P + (2 * k₁ : C.S) • C.G = 0 → r = [[1]])
    (hg : ∀ n v j E w, (∀ x ∈ n, (D).pre x.1 x.2) → E ≠ 0 → Placed v j E w → Over E ((2 * k₂ : C.S) • P + (2 * k₁ : C.S) • C.G) w → RTree.Holds (D) (go n v j) r) :
    (apartTo (S) K tables [k₂] [k₁] go).Holds (D) r := by
  have key {u} (u1 : u < C.n) (u0 : u ≠ 0) := onceKey_real (ι := laid ((11, [u]) :: tables) (S).inp) k hP (hc [(11, [u])] _ (by simp)) rfl u1 u0
  have one (E : C.F) (w : C.F × C.F) : Placed [[0], [w.1.val], [w.2.val], [(E ^ 2).val], [(E ^ 3).val]] 1 E w := fun i hi => by interval_cases i <;> rfl
  obtain ⟨E, v, E0, o, t⟩ := key h₂ h0
  obtain ⟨va, na⟩ := vals_of t ⟨_, _, rfl⟩
  simp only [apartTo, with_real, va, zero_real, kept_real]
  refine fork_if na (fun z => hg _ _ _ E v (by simp) E0 (one E v) (by simpa [z] using o)) fun z => ?_
  obtain ⟨vd, nd⟩ := vals_of (onceDigits_real (ι := laid [(12, [k₁])] (S).inp) k rfl h₁) ⟨_, _, rfl⟩
  obtain ⟨t, ht, de⟩ := G
  obtain ⟨np, pk, ps⟩ := picking_real (R := R) k (u := k₁) (u' := k₁) false ht ht.1 de nofun (n := (K.shape 0).count * (K.shape 0).columns) (ds := digitsOf C (K.shape 0) k₁ ++ [0]) (by simp) (by simp)
  rw [vd, List.tail_cons]
  obtain ⟨u, Z, w, t', s1, s2⟩ := onceAll_real (ι := laid ((List.range 4).map fun j => (20 + j, [[0], [v.1.val], [v.2.val], [(E ^ 2).val], [(E ^ 3).val]].getD (1 + j) [0]))
    (picking (S) K ((digitsOf C (K.shape 0) k₁ ++ [0]).map ([·])) ((K.shape 0).count * (K.shape 0).columns))) k ht (fun j hj => by
      simp only [laid]
      rw [List.lookup_eq_none_iff.2 (by simp; omega), List.lookup_eq_none_iff.2 (by simp; omega)]
      exact pk j hj) (by exact ps) h₁ z E0 o ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  obtain ⟨vs, ns⟩ := vals_of t' ⟨_, _, rfl⟩
  simp only [vs, nth_real, zero_real, List.getD_cons_succ, List.getD_cons_zero, ZMod.val_eq_zero, pow_eq_zero_iff two_ne_zero]
  refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨nd, np⟩, ns⟩, 0, rfl, ?_⟩
  rw [if_neg (by simp)]
  refine fork_if (by simp) (fun z => fork_if (by simp) (fun e => ?_) fun e => ?_) fun z => hg _ _ _ Z w (by simp) z (fun i hi => by interval_cases i <;> rfl) (s1 z)
  · have sm := k.small
    have q0 : (k₂ + k₂) % C.n ≠ 0 := fun c => by
      have : (2 : C.S) * k₂ = 0 := by rw [two_mul, ← Nat.cast_add, ← ZMod.natCast_mod, c, Nat.cast_zero]
      exact mul_ne_zero two_S ((Curve.natCast_S_ne_zero_iff h₂).2 (Nat.pos_of_ne_zero h0)) this
    simp only [add_real, Nat.mod_eq_of_lt (show k₂ + k₂ < 2 ^ 576 by omega), reduce_real, k.n, num_real]
    obtain ⟨E', v', E0', o', t⟩ := key (Nat.mod_lt _ C.n_prime.pos) q0
    obtain ⟨va, na⟩ := vals_of t ⟨_, _, rfl⟩
    rw [va]
    refine hg _ _ _ E' v' (List.forall_mem_cons.2 ⟨by rw [pre_reduce]; omega, na⟩) E0' (one E' v') ?_
    rw [← (s2 z).1 e]
    convert o' using 1
    rw [ZMod.natCast_mod, Nat.cast_add, mul_add, add_smul]
  · rw [none ((s2 z).2 e)]; exact status_holds 1

theorem opposite_real (hn : C.n < 2 ^ 576) {x} (hx : x < C.n) : opposite (S) K [x] = [Half.minus C.n 0 x] := by
  show [(K.n + (2 ^ 576 - x)) % 2 ^ 576 % K.n] = _
  rw [k.n, show (C.n + (2 ^ 576 - x)) % 2 ^ 576 = C.n - x by omega, Half.minus, Half.sub]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega
  · obtain rfl : x = 0 := by omega
    simp
theorem turning_real (hn : C.n < 2 ^ 576) {x} (hx : x < C.n) : (D).pre (turning (S) K [x]).1 (turning (S) K [x]).2 := by
  show (K.n + (2 ^ 576 - x)) % 2 ^ 576 < 2 * K.n
  rw [k.n]; omega

omit rt k in
theorem minus_mul (hn : C.n < 2 ^ 576) {x} (hx : x < C.n) (s : ℕ) : Half.minus C.n 0 x * s % C.n = Half.minus C.n 0 (x * s % C.n) := by
  obtain ⟨a, b⟩ := Half.minus_zero hn (Nat.mod_lt (x * s) C.n_prime.pos)
  rw [← Nat.mod_eq_of_lt a, ← ZMod.natCast_eq_natCast_iff', b, Nat.cast_mul, (Half.minus_zero hn hx).2]; simp

theorem shortened_real (room : Half.Room C K.across) {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) {x go r} (unknown : RTree.Holds (D) x r)
    (hg : ∀ u v n, v < 2 ^ 576 → (∀ x ∈ n, (D).pre x.1 x.2) → Half.Short C.n (3 * K.across) u v ((k₂ + k₂) % C.n) →
      RTree.Holds (D) (go n [Half.ofG C.n k₁ u v] [Half.both K.across u v] (Half.grown u v)) r) : (shortened (S) K [k₁] [k₂] x go).Holds (D) r := by
  have sm := k.small
  have pos := C.n_prime.pos
  have hn : C.n < 2 ^ 576 := by omega
  have kl := Nat.mod_lt (k₂ + k₂) pos
  obtain ⟨u, eu⟩ : ∃ u, (S).call "short" 0 [[(k₂ + k₂) % C.n]] = [u] := ⟨_, rfl⟩
  obtain ⟨v, ev, hv⟩ : ∃ v, (S).call "short" 1 [[(k₂ + k₂) % C.n]] = [v] ∧ v < 2 ^ 576 := ⟨_, rfl, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have sb (a b) : Expect.sub (S) [a] [b] = [Half.sub a b] := rfl
  have bl (a m) : below (S) [a] m = [if a < m then 1 else 0] := rfl
  have od (a) : odd (S) [a] = [if a % 2 = 1 then 1 else 0] := congrArg ([·]) (by show a % 2 = _; split <;> omega)
  have sg (h a) : signsOf (S) h [a] = [Half.signs h a] := rfl
  have up (a h) : f (S) "up" [[a], [h]] = [a * 2 ^ h % 2 ^ 576] := rfl
  have hf : f (S) "shift" [[(C.n + 1) % 2 ^ 576], [1]] = [(C.n + 1) / 2] := by rw [Nat.mod_eq_of_lt (by omega)]; rfl
  have ng : f (S) "shift" [[v], [575]] = [if ¬ v < 2 ^ 575 then 1 else 0] := congrArg ([·]) (by show v / 2 ^ 575 = _; split <;> omega)
  have lg : f (S) "shift" [[(k₂ + k₂) % C.n], [574]] = [if 2 ^ 574 ≤ (k₂ + k₂) % C.n then 1 else 0] := congrArg ([·]) (by show _ / 2 ^ 574 = _; split <;> omega)
  have rest {N s a b} (hN : ∀ x ∈ N, (D).pre x.1 x.2) (lu : u < 2 ^ (3 * K.across)) (es : s = Half.size v) (ha : a < C.n) (hb : b < C.n)
      (ea : a * s % C.n = Half.turned C.n v ((k₂ + k₂) % C.n * s % C.n)) (eb : b * s % C.n = Half.turned C.n v (k₁ * s % C.n)) :
      let big := [((s : C.S) * K.rr / R).val]
      let on (i : ℕ) := let y := if i = 2 then [(b * s % C.n + (C.n + 1) / 2) % 2 ^ 576] else [b * s % C.n]
        go [("mul", [[C.n], [b], big]), ("reduce", [[C.n], y])] (reduce (S) K y)
          [(Half.signs (3 * K.across) (Half.sub u (2 ^ (K.across + 1))) + Half.signs (3 * K.across) (Half.sub 0 v) * 2 ^ (3 * K.across) % 2 ^ 576) % 2 ^ 576] i
      RTree.Holds (D) (.fork N [if s < 2 ^ (3 * K.across) then 1 else 0] (.fork [("mul", [[C.n], [s], [K.rr]]), ("mul", [[C.n], [a], big])] [if Half.sub (a * s % C.n) u = 0 then 1 else 0]
        (.fork [] [if u % 2 = 1 then 1 else 0] (.fork [] [if v % 2 = 1 then 1 else 0] (on 2) (on 1)) (.fork [] [if v % 2 = 1 then 1 else 0] (on 0) x)) x) x) r := by
    intro big on
    have c2 := room.2.1
    refine fork_if hN (fun ls => fork_if (by simp only [List.forall_mem_cons, big, pre_mul, k.rr.1, ha, ZMod.val_lt]; exact ⟨by simp; omega, by simp, nofun⟩) (fun z => ?_) fun _ => unknown) fun _ => unknown
    have lb := Nat.mod_lt (b * s) pos
    have la := Nat.mod_lt (a * s) pos
    have one (i) (o : u % 2 = 1 ∨ v % 2 = 1) (e : Half.grown u v = i) : RTree.Holds (D) (on i) r := by
      have sh : Half.Short C.n (3 * K.across) u v ((k₂ + k₂) % C.n) := ⟨lu, es ▸ ls, o, by rw [← es, ← ea]; unfold Half.sub at z; omega⟩
      have bt := Half.both_lt room hv sh
      have := hg u v [("mul", [[C.n], [b], big]), ("reduce", [[C.n], [b * s % C.n + if i = 2 then (C.n + 1) / 2 else 0]])] hv
        (by simp only [List.forall_mem_cons, big, pre_mul, pre_reduce, hb, ZMod.val_lt]; exact ⟨by simp, by split <;> omega, nofun⟩) sh
      rw [Half.ofG, ← es, ← eb, e, Half.both] at this
      unfold Half.both at bt
      simp only [on]
      rw [mul_comm (Half.signs ..), Nat.mod_eq_of_lt (a := 2 ^ _ * _) (by omega), Nat.mod_eq_of_lt bt, Nat.mod_eq_of_lt (b := 2 ^ 576) (by omega)]
      split <;> rename_i q <;> simpa [q, reduce_real, k.n] using this
    exact fork_if (by simp) (fun p => fork_if (by simp) (fun q => one 2 (.inl p) (by simp [Half.grown, p, q])) fun q => one 1 (.inl p) (by simp [Half.grown, p, q]))
      fun p => fork_if (by simp) (fun q => one 0 (.inr q) (by simp [Half.grown, p])) fun _ => unknown
  simp only [shortened, num_real, add_real, Nat.mod_eq_of_lt (show k₂ + k₂ < 2 ^ 576 by omega), reduce_real (a := k₂ + k₂), k.n, eu, ev, sb, bl, od, sg, up, hf, ng, lg, opposite_real k hn kl, opposite_real k hn h₁,
    wmul_real, Half.twice_mul k.ne k.rr.2, zero_real, show across K = K.across from rfl, apply_ite (fun x => x)]
  refine fork_if (by simp [pre_reduce]; omega) (fun c => absurd c (by have := room.2.2.2; omega)) fun _ => fork_if (by simp) (fun lu => fork_if (by simp) (fun c => ?_) fun c => ?_) fun _ => unknown
  · exact rest (List.forall_mem_cons.2 ⟨turning_real k hn kl, List.forall_mem_singleton.2 (turning_real k hn h₁)⟩) lu (by rw [Half.size, if_neg c]) (Half.minus_zero hn kl).1 (Half.minus_zero hn h₁).1
      (by rw [Half.turned, if_neg c, minus_mul hn kl]) (by rw [Half.turned, if_neg c, minus_mul hn h₁])
  · rw [not_not] at c
    exact rest (by simp) lu (by rw [Half.size, if_pos c]) kl h₁ (by rw [Half.turned, if_pos c]) (by rw [Half.turned, if_pos c])

end NistP.Small
