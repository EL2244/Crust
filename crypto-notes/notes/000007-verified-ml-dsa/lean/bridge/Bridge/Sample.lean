import Bridge.Keccak
import Bridge.Pack
/-! The samplers of section 7.3, where the bounded stream suffices. -/
namespace Bridge
open MlDsa PQ.Spec

theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (by simp), mapM_some fun b hb => h b (by simp [hb])]; rfl

theorem get_range {α : Type} [Inhabited α] (g : Nat → α) {n i : Nat} (h : i < n) : ((List.range n).map g)[i]! = g i := by simp [h]

theorem byte_mod (x : Nat) : BitVec.ofNat 8 (x % 256) = .ofNat 8 x := BitVec.eq_of_toNat_eq (by simp)

theorem byt_two (ρ : List Byte) (x : Nat) : byt (nat ρ ++ [x % 256, x / 256]) = ρ ++ Dsa.integerToBytes x 2 := by
  simp only [byt_append, byt_nat]; simp only [byt, Dsa.integerToBytes, List.map_cons, List.map_nil, byte_mod]

theorem coeffs_eq : ∀ z : List Byte, (Fips.coeffs (nat z)).map Int.ofNat = triples z
  | b0 :: b1 :: b2 :: z => by
    have : b2.toNat % 128 = if b2.toNat > 127 then b2.toNat - 128 else b2.toNat := by have := b2.isLt; split <;> omega
    simp only [triples, ← coeffs_eq z, Dsa.coeffFromThreeBytes, ← this, nat, List.map_cons, OnLists.coeffs_cons b0.isLt b1.isLt, Dsa.q]
    split <;> rfl
  | [] | [_] | [_, _] => rfl

theorem ofList_eq (a : List Nat) (l : a.length = 256) : Dsa.Poly.ofList (a.map Int.ofNat) = Dsa.poly fun j => (a[j]! : Nat) :=
  poly_ext fun j hj => by rw [ofList_at _ hj, at_poly _ hj]; simp [show j < a.length by omega]

attribute [local irreducible] MlDsa.hash take List.mapM

theorem expandA_eq {ρ : List Byte} {A} (g : Gives keccakOracle (Fips.expandA (nat ρ)) A) (full : ¬ ∃ a ∈ A, a.length < 256) :
    Dsa.expandA P ρ = some (matrix A) := by
  let v (n : Nat) := (Fips.coeffs (nat (take (shake128 (byt (nat ρ ++ [n % P.l, n / P.l]))) 1008))).take 256
  have e : A = (List.range (P.k * P.l)).map v := (gives_mapM (fun n y => by
    simp only [Fips.rejNTTPoly_eq, gives_bind, hash128, gives_pure, exists_eq_left]; rfl) _ _).1 (Fips.expandA_eq _ ▸ g)
  refine mapM_some fun r hr => mapM_some fun s hs => ?_
  have hr := List.mem_range.1 hr
  have hs := List.mem_range.1 hs
  have hn : P.l * r + s < P.k * P.l := by
    have := Nat.mul_le_mul_left P.l (Nat.succ_le_of_lt hr); rw [Nat.mul_succ, Nat.mul_comm _ P.k] at this; omega
  have f : fill [] (triples (take (shake128 (ρ ++ Dsa.integerToBytes s 1 ++ Dsa.integerToBytes r 1)) (3 * 336))) =
      (v (P.l * r + s)).map Int.ofNat := by
    simp only [v, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div (Nat.zero_lt_of_lt hs), Nat.div_eq_of_lt hs, byt_append, byt_nat]
    simp only [fill, ← coeffs_eq, List.map_take, byt, Dsa.integerToBytes, byte_mod, List.append_assoc]; rfl
  have l : (v (P.l * r + s)).length = 256 :=
    Nat.le_antisymm (List.length_take_le ..) (Nat.le_of_not_lt fun c => full ⟨_, e ▸ List.mem_map_of_mem (List.mem_range.2 hn), c⟩)
  rw [rejNTTPoly_eq _ 336 (by rw [f, List.length_map, l]), f, e, get_range _ hn]
  exact congrArg _ (ofList_eq _ l)

theorem half_eq (z : List Byte) : Fips.halves (nat z) = halves P.η z := by
  simp only [Fips.halves_eq, halves, nat, List.flatMap_map, List.filterMap_flatMap]
  congr; funext b
  simp only [Dsa.coeffFromHalfByte, List.filterMap_cons, List.filterMap_nil, P, Dsa.mldsa44, Dsa.mldsa65, Dsa.mldsa87]
  generalize b.toNat % 16 = x, b.toNat / 16 = y
  by_cases x < 9 <;> by_cases x < 15 <;> by_cases y < 9 <;> by_cases y < 15 <;> simp [*]

theorem expandS_eq {ρ : List Byte} {s} (g : Gives keccakOracle (Fips.expandS (nat ρ)) s) (full : ¬ ∃ a ∈ s, a.length < 256) :
    s.length = P.l + P.k ∧ Dsa.expandS P ρ =
      some ((List.range P.l).map fun i => Dsa.poly (s[i]![·]!), (List.range P.k).map fun i => Dsa.poly (s[P.l + i]![·]!)) := by
  let v (n : Nat) := (Fips.halves (nat (Dsa.H (byt (nat ρ ++ [n, 0])) 512))).take 256
  have e : s = (List.range (P.l + P.k)).map v := (gives_mapM (fun n y => by
    simp only [gives_bind, hash256, gives_pure, exists_eq_left]; rfl) _ _).1 (Fips.expandS_eq _ ▸ g)
  have one (n : Nat) (hn : n < P.l + P.k) : Dsa.rejBoundedPoly P (ρ ++ Dsa.integerToBytes n 2) = some (Dsa.poly (s[n]![·]!)) := by
    have : P.l + P.k ≤ 256 := by decide
    have f : fill [] (halves P.η (take (shake256 (ρ ++ Dsa.integerToBytes n 2)) 512)) = v n := by
      rw [← byt_two, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), ← half_eq]; rfl
    have l : (v n).length = 256 :=
      Nat.le_antisymm (List.length_take_le ..) (Nat.le_of_not_lt fun c => full ⟨_, e ▸ List.mem_map_of_mem (List.mem_range.2 hn), c⟩)
    rw [rejBoundedPoly_eq _ _ 512 (by rw [f, l]), f, e, get_range _ hn]
    exact congrArg _ (poly_ext fun j hj => by rw [ofList_at _ hj, at_poly _ hj, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl)
  refine ⟨by simp [e], ?_⟩
  rw [Dsa.expandS, mapM_some fun r hr => one r (by have := List.mem_range.1 hr; omega),
    mapM_some fun r hr => one (r + P.l) (by have := List.mem_range.1 hr; omega)]
  simp only [Nat.add_comm P.l]; rfl

theorem expandMask_eq {ρ : List Byte} {κ y} (g : Gives keccakOracle (Fips.expandMask (nat ρ) κ) y) :
    ∃ u : Nat → Dsa.Poly, Dsa.expandMask P ρ κ = (List.range P.l).map u ∧ y = (List.range P.l).map fun i => Fips.poly (u i).at := by
  refine ⟨_, by rw [Dsa.expandMask], (gives_mapM (fun r y => ?_) _ _).1 g⟩
  simp only [gives_bind, hash256, gives_pure, exists_eq_left, byt_two, Fips.mask_eq]
  refine iff_of_eq (congrArg _ (congrArg Array.ofFn (funext fun j => congrArg (· % 8380417) ?_)))
  exact bitUnpack_eq (by decide) (by decide) _ j.isLt

theorem sib_loop (x : Dsa.Xof) {h : List Nat} {sign : Nat → Bool} (hs : ∀ t < P.τ, (-1 : Int) ^ h.getD t 0 = if sign t then -1 else 1) :
    ∀ (n pos k i : Nat) (c : Nat → Int), i + k = 256 → ¬ (Sig.sibLoop sign (nat (bytesAt x.byte pos n)) i c).2 < 256 →
    ((List.range' i k).foldlM (ballBody x h P.τ) (Dsa.poly c, pos)).map (·.1) =
      some (Dsa.poly (Sig.sibLoop sign (nat (bytesAt x.byte pos n)) i c).1) := by
  intro n
  induction n with
  | zero =>
    intro pos k i c hk e
    cases (show k = 0 from by change ¬ i < 256 at e; omega)
    rfl
  | succ n ih =>
    intro pos k i c hk e
    rw [show nat (bytesAt x.byte pos (n + 1)) = x.nat pos :: nat (bytesAt x.byte (pos + 1) n) from rfl, Sig.sibLoop] at e ⊢
    cases k with
    | zero => rw [if_pos (by omega)]; rfl
    | succ k =>
      rw [if_neg (by omega)] at e ⊢
      by_cases hb : i < x.nat pos
      · rw [if_pos hb] at e ⊢
        rw [← ih _ _ _ _ hk e, List.range'_succ, List.foldlM_cons, List.foldlM_cons, ballBody, ballBody, Dsa.nextAtMost, if_pos hb]
      · rw [if_neg hb] at e ⊢
        rw [← ih _ k _ _ (by omega) e, List.range'_succ, List.foldlM_cons, ballBody, Dsa.nextAtMost, if_neg hb]
        refine congrArg (fun w => ((List.range' (i + 1) k).foldlM (ballBody x h P.τ) (w, pos + 1)).map (·.1)) (poly_ext fun j hj => ?_)
        have : 0 < P.τ := by decide
        rw [hs _ (by omega), at_put _ (show x.nat pos < 256 by omega), at_put _ (by omega), at_poly _ (show x.nat pos < 256 by omega),
          at_poly _ hj, at_poly _ hj]; rfl

theorem sign_eq (z : List Byte) (t : Nat) :
    (-1 : Int) ^ (Dsa.bytesToBits z).getD t 0 = if ((nat z).getD (t / 8) 0).testBit (t % 8) then -1 else 1 := by
  have := digit_join (c := 8) (l := nat z) (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt) (t / 8)
  rw [bytesToBits_getD, little_eq, ← this, digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.mod_add_div,
    decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (join 8 (nat z) / 2 ^ t) with e | e <;> simp [nat] at e <;> simp [nat, e]

theorem ball_eq (x : Dsa.Xof) (n : Nat) {c} (e : c = Sig.sibLoop (fun t => ((nat (take x.byte (8 + n))).getD (t / 8) 0).testBit (t % 8))
    ((nat (take x.byte (8 + n))).drop 8) (256 - P.τ) fun _ => 0) (full : ¬ c.2 < 256) :
    ((List.range' (256 - P.τ) P.τ).foldlM (ballBody x (Dsa.bytesToBits (take x.byte 8)) P.τ) (0, 8)).map (·.1) = some (Dsa.poly c.1) := by
  rw [← bytesAt_zero, bytesAt_add, drop_nat, List.drop_left' (by simp [bytesAt]), bytesAt_zero] at e
  subst e
  rw [show (0 : Dsa.Poly) = Dsa.poly fun _ => 0 from poly_ext fun j hj => by rw [at_zero, at_poly _ hj]]
  refine sib_loop x (fun t ht => ?_) n 8 _ _ _ (by decide) full
  have : P.τ ≤ 64 := by decide
  rw [sign_eq, nat_append]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [take]; omega)]

theorem sampleInBall_eq {ct : List Byte} {c} (g : Gives keccakOracle (Fips.sampleInBall (nat ct)) c) (full : ¬ c.2 < 256) :
    Dsa.sampleInBall P ct = some (Dsa.poly c.1) := by
  simp only [Fips.sampleInBall_eq, gives_bind, hash256, gives_pure, exists_eq_left, byt_nat] at g
  rw [sampleInBall_body]
  first | exact ball_eq (.H ct) 248 g full | exact ball_eq (.H ct) 376 g full

end Bridge
