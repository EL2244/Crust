import Faest.Proof.CSMain
/-! The witness of a key is unique, the constraints are counted, and they are homogeneous. -/
namespace Faest
open Lean.Grind

namespace OWF
variable {p : OWF}

theorem key_unique (hp : p.Std) (he : p.em = false) (w : List B8) (hw : w.length = p.lke / 8)
    (h : ∀ c ∈ p.keyCstrB w, c = 0) :
    let kbar := p.expand (w.take (p.lam / 8))
    w = kbar.take (4 * p.Nk) ++ (tab (p.Ske / 4) fun j => word kbar (p.Nk + p.step * j)).flatten := by
  intro kbar
  have hn := p.nums hp he
  have hs : p.keyFwdB w = kbar := p.key_sound hp he w hw h
  obtain ⟨-, f2, f3⟩ := p.keyFwdB_spec hp he w hw
  rw [hs] at f2 f3
  have e : (tab (p.Ske / 4) fun j => word kbar (p.Nk + p.step * j)) =
      tab (p.Ske / 4) fun j => ((w.drop (4 * p.Nk)).drop (4 * j)).take 4 := by
    refine tab_congr fun t ht => ?_
    have : (p.Nk + p.step * t < 4 * (p.R + 1) ∧ p.cnt (p.Nk + p.step * t) = p.Nk + t) ∧
        ((p.Nk + p.step * t) % p.Nk = 0 ∨ (p.Nk > 6 ∧ (p.Nk + p.step * t) % p.Nk = 4)) := by
      unfold cnt
      rcases hn with g | g | g <;> obtain ⟨_, a1, a2, a3, a4, _⟩ := g <;> rw [a4] at ht <;> rw [a1, a2, a3] <;> omega
    rw [f3 _ (by omega) this.1.1, stepF, ite_eq_left this.2, this.1.2, word, List.drop_drop, Nat.mul_add]
  rw [f2, e, flatten_tab_blocks, List.take_of_length_le (l := w.drop _) (by rw [List.length_drop]; omega),
    List.take_append_drop]

theorem owf_unique (h : p.Std) {w x y : List B8} (hl : p.Len w x y)
    (hk : ∀ c ∈ p.keyB w, c = 0) (he : ∀ c ∈ p.encB w x y, c = 0) :
    w = p.extend x (w.take (p.lam / 8)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, -⟩ := nums6 h
  have H := (encB_zero_iff h hl).1 he
  obtain ⟨hw, hx, hy⟩ := hl
  unfold encArgs at H; unfold keyB at hk; unfold extend
  cases hem : p.em with
  | true =>
    obtain ⟨b1, b2, b3⟩ := n12 hem
    simp only [hem, ite_true, List.mem_singleton, forall_eq] at H ⊢
    rw [b1] at n6
    rw [← H.1, wt, n9, b3, List.take_of_length_le (l := w.drop _) (by rw [List.length_drop]; omega),
      List.take_append_drop]
  | false =>
    simp only [hem, Bool.false_eq_true, ite_false] at H hk ⊢
    have hs := key_sound p h hem (w.take (p.lke / 8)) (by simp; omega) hk
    have hu := key_unique h hem (w.take (p.lke / 8)) (by simp; omega) hk
    rw [List.take_take, Nat.min_eq_left n8] at hs hu
    rw [hs] at H
    rw [← hu]
    rcases n11 with e | e <;> rw [e] at H n6 ⊢ <;>
      simp only [tab, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp,
        List.flatten_cons, List.flatten_nil, List.append_nil, wt, n9, n10] at H ⊢
    · rw [← H.1, List.take_of_length_le (l := w.drop _) (by rw [List.length_drop]; omega), List.take_append_drop]
    · rw [← H.1.1, ← H.2.1, List.take_of_length_le (l := w.drop (_ + _)) (by rw [List.length_drop]; omega),
        ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem count (h : p.Std) {w x y : List B8} (hl : p.Len w x y) :
    (p.keyB w).length = 2 * p.Ske ∧ (p.encB w x y).length = p.beta * (4 * p.Nst * (p.R / 2)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, n12, -⟩ := nums6 h
  constructor
  · unfold keyB; cases he : p.em with
    | true => simp [Ske, he]
    | false => simp [keyCstrB_length p h he]
  · have h2 : (p.encArgs w x y).length = p.beta := by
      unfold encArgs; cases he : p.em with
      | true => simp [(n12 he).1]
      | false => simp
    have := encArgs_len h hl
    unfold encB; rw [← h2]
    generalize p.encArgs w x y = l at this
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, ih (fun b hb => this b (by simp [hb])),
        encCstrB_length (this a (by simp)), List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
end OWF

section
variable {n : Nat}

theorem Expr.verifier_deg (Δ : GF n) (Z : Nat → GF n) (e : Expr (GF n)) :
    (e.eval (verifierAlg Δ) fun i => (Z i, 1)).2 = e.deg := by
  induction e with
  | var | const => rfl
  | add a b iha ihb => show max _ _ = _; rw [iha, ihb]; rfl
  | mul a b iha ihb => show _ + _ = _; rw [iha, ihb]; rfl
  | smul _ _ ih | addc _ _ ih => exact ih

theorem Expr.homogeneous (a Δ : GF n) (Z : Nat → GF n) (e : Expr (GF n)) :
    (e.eval (verifierAlg (a * Δ)) fun i => (a * Z i, 1)).1 =
      a ^ e.deg * (e.eval (verifierAlg Δ) fun i => (Z i, 1)).1 := by
  induction e with
  | var i => show a * Z i = a ^ 1 * Z i; grind
  | const c => show c * (a * Δ) = a ^ 1 * (c * Δ); grind
  | add x y ihx ihy =>
    have dx := x.verifier_deg; have dy := y.verifier_deg
    simp only [eval, deg]
    show (a * Δ) ^ (max _ _ - _) * _ + (a * Δ) ^ (max _ _ - _) * _ = _ * (Δ ^ (max _ _ - _) * _ + Δ ^ (max _ _ - _) * _)
    simp only [dx, dy, ihx, ihy, CommSemiring.mul_pow]
    have ex := Semiring.pow_add a (max x.deg y.deg - x.deg) x.deg
    have ey := Semiring.pow_add a (max x.deg y.deg - y.deg) y.deg
    rw [Nat.sub_add_cancel (by omega)] at ex ey
    generalize a ^ max x.deg y.deg = m at *
    grind
  | mul x y ihx ihy =>
    simp only [eval, deg]
    show _ * _ = _ * (_ * _)
    rw [ihx, ihy, Semiring.pow_add]; grind
  | smul c x ih => simp only [eval, deg]; show c * _ = _ * (c * _); rw [ih]; grind
  | addc x c ih =>
    simp only [eval, deg]
    show _ + (a * Δ) ^ _ * c = _ * (_ + Δ ^ _ * c)
    rw [ih, verifier_deg, verifier_deg, CommSemiring.mul_pow]; grind

theorem Expr.verifier_one (Z : Nat → GF n) (e : Expr (GF n)) :
    (e.eval (verifierAlg 1) fun i => (Z i, 1)).1 = e.plain Z := by
  induction e with
  | var i => rfl
  | const c => exact GF.mul_one c
  | add x y ihx ihy =>
    show (1 : GF n) ^ _ * _ + (1 : GF n) ^ _ * _ = _ + _
    rw [ihx, ihy, Semiring.one_pow, Semiring.one_pow, GF.one_mul, GF.one_mul]
  | mul x y ihx ihy => show _ * _ = _ * _; rw [ihx, ihy]
  | smul c x ih => show c * _ = c * _; rw [ih]
  | addc x c ih => show _ + (1 : GF n) ^ _ * c = _ + c; rw [ih, Semiring.one_pow, GF.one_mul]

theorem env_verifier {m : Nat} (Δ : GF n) (w : Vector (GF n) m) :
    envOf (verifierAlg Δ) 0 (w.map (·, 1)) = fun i => (w.toList.getD i 0, 1) := by
  funext i
  unfold envOf
  rw [Vector.toList_map, show (verifierAlg Δ).const 0 = (0, 1) from Prod.ext (GF.zero_mul Δ) rfl]
  exact (map_getD (fun a : GF n => (a, 1)) w.toList i 0).symm
end

variable (s : ParamSet)

/-- The verifier's values. -/
def csAt (pk : PK s.params) (Z : Vector (GF s.params.lam) s.params.ell) (Δ : GF s.params.lam) : List (GF s.params.lam) :=
  ((mkZK (verifierAlg Δ)).allConstraints s.owf (Z.map (·, 1)) (bytesOf pk.x) (bytesOf pk.y)).map (·.1)

theorem csAt_eq (pk Z Δ) : csAt s pk Z Δ =
    let v (e : Expr (GF s.params.lam)) := (e.eval (verifierAlg Δ) fun i => (Z.toList.getD i 0, 1)).1
    (csL2 s pk).map (fun e => v e * Δ ^ 5) ++ (csL7 s pk).map v := by
  rw [csAt, cs_shape, env_verifier, List.map_append, List.map_map, List.map_map]; rfl

theorem csAt_one (pk w) : csAt s pk w 1 = csTop s pk w := by
  simp only [csAt_eq, Expr.verifier_one, Semiring.one_pow, GF.mul_one, csTop, List.map_append]

theorem csAt_scale (pk Z Δ a) : csAt s pk (Z.map (a * ·)) (a * Δ) = (csAt s pk Z Δ).map (a ^ 7 * ·) := by
  have e (i) : (Z.map (a * ·)).toList.getD i 0 = a * Z.toList.getD i 0 := by rw [Vector.toList_map, getD_map_mul]
  simp only [csAt_eq, e, Expr.homogeneous, List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun x hx => ?_
  · rw [(cs_deg s pk).1 x hx, Function.comp]; grind
  · rw [(cs_deg s pk).2 x hx, Function.comp]

theorem cs_count (pk : PK s.params) : (csL2 s pk).length + (csL7 s pk).length =
    s.owf.ell + 1 + 2 * s.owf.Ske + s.owf.beta * (4 * s.owf.Nst * (s.owf.R / 2)) := by
  have e := congrArg List.length (cs_top_bits s pk 0)
  have := OWF.count s.owf_std (cs_len s pk 0)
  have := s.ell_eq
  simp only [csTop, List.length_append, List.length_replicate, List.length_cons, List.length_map] at e
  omega

theorem cs_unique (pk : PK s.params) (b) (H : ∀ t ∈ csTop s pk (btf s b), t = 0) :
    b = csExt s pk.x (b.setWidth s.params.lam) := by
  obtain ⟨-, hk, hE⟩ := (cs_top_zero_iff s pk b).1 H
  apply bytesOf_inj (by cases s <;> decide)
  rw [(cs_ext_bytes s _ _).1, bytesOf_setWidth (cs_mod s).1 s.paramsOK.ell_ge]
  exact OWF.owf_unique s.owf_std (cs_len s pk b) hk hE

end Faest
