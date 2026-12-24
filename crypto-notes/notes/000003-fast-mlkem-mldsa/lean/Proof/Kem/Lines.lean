import Proof.Kem.Claims
import Proof.Math.KemPack
import Mathlib.Tactic.Ring
/-! # The definitions in a claim compute the polynomial -/
namespace PQ.Kem
open Lanes Spec.Kem Math.Kem
open Math.Dsa hiding at_poly poly_ext
open Spec.Keccak (little)

/-- The residue of an integer. -/
def z (x : Int) : Zq := Fin.ofNat q (x % 3329).toNat

theorem val_z (x : Int) : ((z x).val : Int) = x % 3329 := by simp only [z, Fin.val_ofNat, q]; omega
theorem z_eq {x : Int} {f : Zq} : z x = f ↔ (3329 : Int) ∣ x - f.val := by
  have := val_z x; have := f.isLt; rw [Fin.ext_iff]; simp only [q] at *; omega
theorem z_val (f : Zq) : z f.val = f := z_eq.2 (by simp)
theorem z_nat (n : Nat) : z n = Fin.ofNat q n := Fin.ext (by have := val_z n; simp only [Fin.val_ofNat, q] at *; omega)
theorem z_add (a b : Int) : z (a + b) = z a + z b := z_eq.2 (by
  have := val_z a; have := val_z b; simp only [Fin.val_add, q] at *; omega)
theorem z_sub (a b : Int) : z (a - b) = z a - z b := z_eq.2 (by
  have := val_z a; have := val_z b; simp only [Fin.sub_def, q] at *; omega)
theorem z_mul (a b : Int) : z (a * b) = z a * z b := Fin.ext (by
  have : (((z a * z b).val : Nat) : Int) = a * b % 3329 := by
    rw [Fin.val_mul, Int.natCast_mod, Int.natCast_mul, val_z, val_z, Int.mul_emod a b]; rfl
  have := val_z (a * b); omega)
theorem z_power (e : Nat) : z (power e) = ζpow e := by rw [power, z_nat]; exact Fin.ext (by simp [ζpow])

/-- The variables from `base` on stand for the coefficients of `f`. -/
def St (ν : Nat → Int) (base : Nat) (f : Poly) : Prop := f.length = 256 ∧ ∀ i < 256, z (ν (base + i)) = f[i]!

variable {T : Target} {ν : Nat → Int}
abbrev Df (T : Target) := Def 3329 (small T)

theorem at_lin {n base g} (h : Df T ν base (block n g)) {i : Nat} (hi : i < n) {l e c} (e' : g i = lin l e c) :
    ν (base + i) = sumTerms ν l := by rw [h.at hi, e']; simp [lin, Line.eval, Lin.eval]

theorem fwd_st {src dst len f} (hl : len ∈ lens) (h : Df T ν dst (fwdLines src len)) (s : St ν src f) : St ν dst (forward f len) := by
  refine ⟨length_forward .., fun i hi => ?_⟩
  have a : ∀ len ∈ lens, ∀ i < 256, i % (2 * len) < len → i + len < 256 := by decide +kernel
  rw [forward, at_poly _ hi]
  by_cases c : i % (2 * len) < len
  · rw [at_lin h hi (ite_eq_left c), ite_eq_left c, ← s.2 i hi, ← s.2 _ (a len hl i hi c), zeta, ← z_power, ← z_mul, ← z_add]
    simp [sumTerms]
  · rw [at_lin h hi (ite_eq_right c), ite_eq_right c, ← s.2 i hi, ← s.2 (i - len) (by omega), zeta, ← z_power, ← z_mul, ← z_sub]
    simp [sumTerms, Int.sub_eq_add_neg]

theorem bwd_st {src dst len f} (hl : len ∈ lens) (h : Df T ν dst (bwdLines src len)) (s : St ν src f) : St ν dst (backward f len) := by
  refine ⟨length_backward .., fun i hi => ?_⟩
  have a : ∀ len ∈ lens, ∀ i < 256, i % (2 * len) < len → i + len < 256 := by decide +kernel
  rw [backward, at_poly _ hi]
  by_cases c : i % (2 * len) < len
  · rw [at_lin h hi (ite_eq_left c), ite_eq_left c, ← s.2 i hi, ← s.2 _ (a len hl i hi c), ← z_add]
    simp [sumTerms]
  · rw [at_lin h hi (ite_eq_right c), ite_eq_right c, ← s.2 i hi, ← s.2 (i - len) (by omega), zeta, ← z_power, ← z_sub, ← z_mul]
    congr 1; simp only [sumTerms]; ring

theorem length_layers {mk} (hm : ∀ s l, (mk s l).length = 256) : ∀ l src dst, (layers mk l src dst).length = 256 * l.length
  | [], _, _ => rfl
  | _ :: r, _, _ => by rw [layers, List.length_append, hm, length_layers hm r, List.length_cons]; omega

theorem layers_st {mk step} (hm : ∀ s l, (mk s l).length = 256)
    (h : ∀ {src dst len f}, len ∈ lens → Df T ν dst (mk src len) → St ν src f → St ν dst (step f len)) :
    ∀ (l : List Nat) (a : Nat) {src dst f}, (∀ x ∈ a :: l, x ∈ lens) → Df T ν dst (layers mk (a :: l) src dst) → St ν src f →
      St ν (dst + 256 * l.length) ((a :: l).foldl step f)
  | [], a, _, _, _, m, d, s => h (m a (by simp)) (Def.left d) s
  | b :: r, a, _, dst, _, m, d, s => by
    have := layers_st hm h r b (fun x hx => m x (List.mem_cons_of_mem _ hx)) (Def.right d (hm ..)) (h (m a (by simp)) (Def.left d) s)
    rwa [show dst + 256 + 256 * r.length = dst + 256 * (b :: r).length by simp; omega] at this

theorem zip_at (op : Zq → Zq → Zq) {a b : Poly} (ha : a.length = 256) (hb : b.length = 256) :
    (List.zipWith op a b).length = 256 ∧ ∀ i < 256, (List.zipWith op a b)[i]! = op a[i]! b[i]! :=
  ⟨by simp [ha, hb], fun i hi => by simp [ha, hb, hi]⟩

theorem pairs {α : Type} (a b : Nat → α) (n : Nat) : ((List.range n).flatMap fun i => [a i, b i]) =
    (List.range (2 * n)).map fun i => if i % 2 = 0 then a (i / 2) else b (i / 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_succ, List.range_succ]
    simp [show (2 * n + 1) / 2 = n by omega]

theorem multiply_eq (f g : Poly) : multiplyNTTs f g = Math.Kem.poly fun i =>
    if i % 2 = 0 then f[2 * (i / 2)]! * g[2 * (i / 2)]! + f[2 * (i / 2) + 1]! * g[2 * (i / 2) + 1]! * γ (i / 2)
    else f[2 * (i / 2)]! * g[2 * (i / 2) + 1]! + f[2 * (i / 2) + 1]! * g[2 * (i / 2)]! := pairs _ _ 128

theorem sum_run (c : Int) (v n : Nat) (x o : Nat) (h : ∀ t < n, ν (v + t) = digit 1 x (o + t)) :
    sumTerms ν (run c v n) = c * ones x o n := by
  induction n with
  | zero => simp [run, ones, sumTerms]
  | succ n ih =>
    have := ih fun t ht => h t (by omega)
    simp only [run, ones, List.range_succ, List.map_append, sumTerms_append, List.sum_append] at *
    rw [this]; simp [sumTerms, h n (by omega), Int.mul_add]

theorem sum_field (v d x o : Nat) (h : ∀ t < d, ν (v + t) = digit 1 x (o + t)) : sumTerms ν (field v d) = (x / 2 ^ o % 2 ^ d : Nat) := by
  rw [field, sumTerms_join 1 v (fun t => digit 1 x (o + t)) d h]
  have : (List.range d).map (fun t => digit 1 x (o + t)) = digits 1 (x / 2 ^ o) d :=
    List.map_congr_left fun j _ => by simp [digit, Nat.div_div_eq_div_mul, Nat.pow_add]
  rw [this, join_digits, Nat.one_mul]

theorem small_unpack (d : Nat) (h : d < 12) (y : Int) :
    Small.eval ((small T).getD d []) [y] = (2 ^ d + 6658 * y) / (2 ^ (d + 1) : Nat) := by
  have : (small T).getD d [] = unpacker d := by simp [small, List.getElem?_append_left, h]
  rw [this]; simp [unpacker, Small.eval, runSteps, Step.eval, Lin.eval, sumTerms]

def bitsIn (ins : List In) (j n : Nat) : Bool := ins[j]? == some (.bits n)
def formIn (ins : List In) (j : Nat) : Bool := match ins[j]? with | some (.form _) => true | _ => false

def PE.ok (ins : List In) : PE → Bool
  | .held j => formIn ins j
  | .cbd η j => bitsIn ins j (64 * η)
  | .expand d j => bitsIn ins j (32 * d) && [1, 4, 5, 10, 11].contains d
  | .decode12 j => bitsIn ins j 384
  | .ntt e | .inv e => e.ok ins
  | .add a b | .sub a b => a.ok ins && b.ok ins
  | .dot k a b => (List.range k).all fun t => formIn ins (a + t) && formIn ins (b + t)

structure Env (ν : Nat → Int) (v : Nat → Nat) (ins : List In) (g : Nat → Poly) (i : List Bytes) : Prop where
  form : ∀ j, formIn ins j = true → St ν (v j) (g j)
  bits : ∀ j n, bitsIn ins j n = true → ∀ t < 8 * n, ν (v j + t) = digit 1 (little i[j]!) t

theorem expanded_at (d : Nat) (b : Bytes) {i : Nat} (hi : i < 256) : (expanded d b)[i]! = decompress d (digit d (little b) i) := by
  simp [expanded, byteDecode_eq, digits, hi]

theorem decode_exact {v ins g i j n} (E : Env ν v ins g i) (ok : bitsIn ins j 384 = true)
    (h : Df T ν n ((PE.decode12 j).lines T v n).1) {t : Nat} (ht : t < 256) : ν (n + t) = digit 12 (little i[j]!) t := by
  rw [at_lin h ht rfl, sum_field _ _ (little i[j]!) (12 * t) fun u hu => by rw [Nat.add_assoc, E.bits j _ ok _ (by omega)]]; rfl

theorem dot_st {v ins g i k a b n} (E : Env ν v ins g i) (ok : (PE.dot k a b).ok ins = true)
    (h : Df T ν n ((PE.dot k a b).lines T v n).1) : St ν (n + 512 * k) ((PE.dot k a b).eval g i) := by
  simp only [PE.ok, List.all_eq_true, List.mem_range, Bool.and_eq_true] at ok
  have P : ∀ m < 128, ∀ t < k, ∀ c < 4, ν (n + productAt k m t c) =
      ν (v (a + t) + (2 * m + c % 2)) * ν (v (b + t) + (2 * m + (c + 1) / 2 % 2)) := fun m hm t ht c hc => by
    have e1 : productAt k m t c / (4 * k) = m := by
      rw [productAt, Nat.add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have e2 : productAt k m t c % (4 * k) = 4 * t + c := by
      rw [productAt, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have e3 : productAt k m t c % 4 = c := by rw [productAt, Nat.mul_assoc]; omega
    have lt : productAt k m t c < 512 * k := by
      have := Nat.mul_le_mul_left (4 * k) (show m ≤ 127 by omega); rw [productAt]; omega
    rw [(Def.left h).at lt]
    simp only [e1, e2, e3, Line.eval, show (4 * t + c) / 4 = t by omega]
  have key : ∀ u ≤ k, (dot u (fun t => g (a + t)) fun t => g (b + t)).length = 256 ∧
      ∀ x < 256, z (sumTerms ν (rowTerms n k x u)) = (dot u (fun t => g (a + t)) fun t => g (b + t))[x]! := fun u hu => by
    induction u with
    | zero => exact ⟨List.length_replicate, fun x hx => by
        show z 0 = (List.replicate 256 (0 : Zq))[x]!
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, hx, ite_true]; rfl⟩
    | succ u ih =>
      obtain ⟨l, ih⟩ := ih (by omega)
      obtain ⟨sa, sb⟩ := (fun o => (⟨E.form _ o.1, E.form _ o.2⟩ : _ ∧ _)) (ok u (by omega))
      have e : dot (u + 1) (fun t => g (a + t)) (fun t => g (b + t)) =
          add (dot u (fun t => g (a + t)) fun t => g (b + t)) (multiplyNTTs (g (a + u)) (g (b + u))) := by
        simp only [dot, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨l', w⟩ := zip_at (· + ·) l (show (multiplyNTTs (g (a + u)) (g (b + u))).length = 256 by rw [multiply_eq]; simp)
      rw [e]
      refine ⟨l', fun x hx => ?_⟩
      rw [add, w x hx, rowTerms, sumTerms_append, z_add, ih x hx, multiply_eq, at_poly _ hx,
        ← sa.2 _ (by omega), ← sa.2 (2 * (x / 2) + 1) (by omega), ← sb.2 _ (by omega), ← sb.2 (2 * (x / 2) + 1) (by omega), γ, ← z_power]
      congr 1
      split <;> simp only [sumTerms, P (x / 2) (by omega) u (by omega) _ (by decide : 0 < 4), P (x / 2) (by omega) u (by omega) _ (by decide : 1 < 4),
        P (x / 2) (by omega) u (by omega) _ (by decide : 2 < 4), P (x / 2) (by omega) u (by omega) _ (by decide : 3 < 4), ← z_mul, ← z_add, root] <;>
        (congr 1; simp only [Nat.reduceMod, Nat.reduceAdd, Nat.reduceDiv, Nat.add_zero]; ring)
  exact ⟨(key k (Nat.le_refl _)).1, fun x hx => by
    rw [at_lin (Def.right h (length_block ..)) hx rfl]; exact (key k (Nat.le_refl _)).2 x hx⟩

theorem top_bit (x d : Nat) (h : 0 < d) : x % 2 ^ d = x % 2 ^ (d - 1) + 2 ^ (d - 1) * (x / 2 ^ (d - 1) % 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mod_mul]; rfl

theorem unpack_plain : ∀ d ∈ [4, 5, 10, 11], ∀ y < 2 ^ d, z ((2 ^ d + 6658 * (y : Nat)) / (2 ^ (d + 1) : Nat)) = decompress d y := by
  decide +kernel

theorem unpack_signed : ∀ d ∈ [4, 5, 10, 11], ∀ b < 2, ∀ y < 2 ^ (d - 1),
    z ((2 ^ d + 6658 * ((y : Nat) + (-((2 ^ (d - 1) : Nat) : Int) * (b : Nat) + 0))) / (2 ^ (d + 1) : Nat)) =
      decompress d (y + 2 ^ (d - 1) * b) := by
  decide +kernel

theorem expand_st {v ins g i d j n} (E : Env ν v ins g i) (ok : (PE.expand d j).ok ins = true)
    (h : Df T ν n ((PE.expand d j).lines T v n).1) : St ν ((PE.expand d j).lines T v n).2 (expanded d i[j]!) := by
  simp only [PE.ok, Bool.and_eq_true, List.contains_iff_mem] at ok
  have B := E.bits j _ ok.1
  refine ⟨by simp [expanded], fun x hx => ?_⟩
  rw [expanded_at _ _ hx]
  by_cases c : d = 1
  · subst c
    simp only [PE.lines, ite_true] at h ⊢
    rw [at_lin h hx rfl]
    simp only [sumTerms, B x (by omega)]
    have := digit_lt 1 (little i[j]!) x
    generalize digit 1 _ x = y at *
    obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    all_goals decide
  · simp only [PE.lines, c, ite_false] at h ⊢
    have dl : 4 ≤ d ∧ d < 12 := by simp at ok; omega
    have m := Nat.mul_le_mul_left d (show x + 1 ≤ 256 from hx)
    rw [Nat.mul_succ] at m
    have F := fun e (he : e ≤ d) => sum_field (ν := ν) (v j + d * x) e (little i[j]!) (d * x) fun u hu => by
      rw [Nat.add_assoc, B _ (by omega)]
    rw [(Def.right h (length_block ..)).at hx]
    simp only [Line.eval, List.map_cons, List.map_nil, small_unpack d dl.2]
    have hd : d ∈ [4, 5, 10, 11] := (List.mem_cons.1 ok.2).resolve_left c
    rw [at_lin (Def.left h) hx rfl, digit]
    split
    · rw [F d (Nat.le_refl _)]
      exact unpack_plain d hd _ (Nat.mod_lt _ (Nat.two_pow_pos d))
    · rw [sumTerms_append, F (d - 1) (by omega), top_bit _ d (by omega)]
      simp only [sumTerms]
      rw [Nat.add_assoc, B _ (by omega), digit, Nat.one_mul, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_one]
      exact unpack_signed d hd _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem lines_st {v ins g i} (E : Env ν v ins g i) : ∀ (e : PE) (n : Nat), e.ok ins = true → Df T ν n (e.lines T v n).1 →
    St ν (e.lines T v n).2 (e.eval g i)
  | .held j, _, ok, _ => E.form j ok
  | .cbd η j, n, ok, h => by
    rw [PE.eval, cbd_eq]
    refine ⟨length_poly _, fun x hx => ?_⟩
    have m := Nat.mul_le_mul_right η (show 2 * x + 2 ≤ 512 by omega)
    rw [Nat.add_mul] at m
    rw [at_poly _ hx, PE.lines, at_lin h hx rfl, sumTerms_append,
      sum_run _ _ _ (little i[j]!) (2 * x * η) fun t ht => by rw [Nat.add_assoc, E.bits j _ ok _ (by omega)],
      sum_run _ _ _ (little i[j]!) (2 * x * η + η) fun t ht => by rw [Nat.add_assoc, E.bits j _ ok _ (by omega)],
      ← z_nat, ← z_nat, ← z_sub]
    congr 1; ring
  | .expand .., _, ok, h => expand_st E ok h
  | .decode12 j, n, ok, h => ⟨by simp [PE.eval, byteDecode12], fun x hx => by
      rw [PE.lines, decode_exact E ok h hx, z_nat]; simp [PE.eval, byteDecode12, byteDecode_eq, digits, hx]⟩
  | .ntt e, n, ok, h => by
    have s := lines_st E e n ok (Def.left h)
    rw [PE.eval, ntt_layers _ s.1]
    exact layers_st (fun _ _ => length_block ..) fwd_st _ _ (fun _ hx => hx) (Def.right h rfl) s
  | .inv e, n, ok, h => by
    have s := lines_st E e n ok (Def.left h)
    have r := Def.right h rfl
    have t := layers_st (fun _ _ => length_block ..) bwd_st [4, 8, 16, 32, 64, 128] 2 (by decide) (Def.left r) s
    rw [PE.eval, nttInv_layers _ s.1]
    refine ⟨by rw [List.length_map]; exact t.1, fun x hx => ?_⟩
    have := at_lin (Def.right r (length_layers (fun _ _ => length_block ..) ..)) hx rfl
    have e2 := t.2 x hx
    have l := t.1
    change z (ν (n + (e.lines T v n).1.length + 1792 + x)) = _
    change ν (n + (e.lines T v n).1.length + 1792 + x) = _ at this
    change z (ν (n + (e.lines T v n).1.length + 1536 + x)) = (lens.reverse.foldl backward _)[x]! at e2
    change (lens.reverse.foldl backward _).length = 256 at l
    rw [this]; simp only [sumTerms, Int.add_zero, z_mul, e2]
    generalize lens.reverse.foldl backward _ = w at *
    simp [l, hx]; rfl
  | .add a b, n, ok, h => by
    simp only [PE.ok, Bool.and_eq_true] at ok
    have sa := lines_st E a n ok.1 (Def.left h)
    have sb := lines_st E b _ ok.2 (Def.left (Def.right h rfl))
    obtain ⟨l, w⟩ := zip_at (· + ·) sa.1 sb.1
    refine ⟨l, fun x hx => ?_⟩
    rw [PE.eval, Spec.Kem.add, w x hx, ← sa.2 x hx, ← sb.2 x hx, ← z_add]
    exact congrArg z ((at_lin (Def.right (Def.right h rfl) rfl) hx rfl).trans (by simp [sumTerms]))
  | .sub a b, n, ok, h => by
    simp only [PE.ok, Bool.and_eq_true] at ok
    have sa := lines_st E a n ok.1 (Def.left h)
    have sb := lines_st E b _ ok.2 (Def.left (Def.right h rfl))
    obtain ⟨l, w⟩ := zip_at (· - ·) sa.1 sb.1
    refine ⟨l, fun x hx => ?_⟩
    rw [PE.eval, Spec.Kem.sub, w x hx, ← sa.2 x hx, ← sb.2 x hx, ← z_sub]
    exact congrArg z ((at_lin (Def.right (Def.right h rfl) rfl) hx rfl).trans (by simp [sumTerms, Int.sub_eq_add_neg]))
  | .dot .., _, ok, h => dot_st E ok h

end PQ.Kem
