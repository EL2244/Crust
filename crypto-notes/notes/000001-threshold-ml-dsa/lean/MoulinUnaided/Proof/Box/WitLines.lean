import MoulinUnaided.Proof.Box.NetTruth
import MoulinUnaided.Proof.Box.WitBase
import MoulinUnaided.Proof.Box.WitGate
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games
variable {G : Setup} {ι : Type} [Fintype ι] {P : Finset (Party G)} {h j : Party G} {u : Run G}

def Holds (l : Line) (y α : Moulin.F) : Prop := l.sent True = y ∧ ∀ z, l.sigma z = α * (y - z)
def Blank (l : Line) : Prop := l.sent False = 0 ∧ ∀ z, l.sigma z = 0
variable {x : Row ι Fp}
theorem Nil.line (e : Nil x) (co : ι → Moulin.F) (c0 : Moulin.F) : x.line co c0 = ⟨(x.line co c0).base, 0, 0, 0⟩ := by
  have z (k : ι) : elem (fun l => x.prod l k) = 0 := by rw [e.2.2]; exact map_zero elem
  simp only [Row.line, e.1, e.2.1, z, Pi.zero_apply, zero_smul, mul_zero, sum_const_zero, map_zero]
theorem Nil.blank (e : Nil x) (co : ι → Moulin.F) (c0 : Moulin.F) : Blank (x.line co c0) := by
  rw [e.line]; exact ⟨by simp [Line.sent], fun _ => by simp [Line.sigma]⟩
theorem Nil.holds (e : Nil x) (v : ι → Fp) (α : Moulin.F) {co : ι → Moulin.F} {c0 y : Moulin.F} (hy : c0 + ∑ k, v k • co k = y) :
    Holds ((x.plus v α).line co c0) y α := by
  rw [Row.line_plus, hy]
  refine ⟨?_, fun z => by rw [Line.put_sigma, (e.blank co c0).2, zero_add]⟩
  rw [Line.put_sent, e.line, ← hy]
  simp only [Line.sent, if_true, zero_add, Row.line_base, Pi.sub_apply, sub_smul, sum_sub_distrib]
  ring
def Carry (ls : Lines) (y α : Ln → Moulin.F) : Prop := ∀ x, (∃ l, ls x = some l ∧ Holds l (y x) (α x)) ∨ (ls x = none ∧ y x = 0 ∧ α x = 0)
def Blanks (ls : Lines) : Prop := ∀ x, ∀ l ∈ ls x, Blank l
variable {ls : Party G → Lines} {y α : Ln → Moulin.F}
theorem lines_sum (hP : u.parties = P) (hh : h ∈ P \ G.C) (least : Least P h) (hc : Carry (ls h) y α)
    (hb : ∀ j ∈ P \ G.C, j ≠ h → Blanks (ls j)) (q : Party G → Option (Fin 21 → Fq)) :
    ∑ j, rowsOf (gather P (fun j => .lines ((ls j).sent j u) (q j)) j) = y ∧
      ∀ δ, ∑ j ∈ P \ G.C, (ls j).sigma (y + δ) = -∑ x, α x * δ x := by
  subst hP
  have other {j} (hj : j ∈ u.parties \ G.C) (ne : j ≠ h) : Least u.parties j = False :=
    eq_false fun l => ne (le_antisymm (l h (mem_sdiff.1 hh).1) (least j (mem_sdiff.1 hj).1))
  refine ⟨(sum_gather rowsOf rfl _).trans ((sum_eq_single_of_mem h hh fun j hj ne => funext fun x => ?_).trans
    (funext fun x => ?_)), fun δ => (sum_eq_single_of_mem h hh fun j hj ne => sum_eq_zero fun x _ => ?_).trans ?_⟩
  · show (Option.map _ _).getD 0 = 0
    cases e : ls j x with
    | none => rfl
    | some l => rw [other hj ne]; exact (hb j hj ne x l e).1
  · show (Option.map _ _).getD 0 = _
    rcases hc x with ⟨l, e, a⟩ | ⟨e, a, -⟩ <;> rw [e]
    · rw [eq_true least]; exact a.1
    · exact a.symm
  · cases e : ls j x with
    | none => rfl
    | some l => exact (hb j hj ne x l e).2 _
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases hc x with ⟨l, e, a⟩ | ⟨e, -, a⟩ <;> rw [e]
    · rw [Option.elim_some, a.2, Pi.add_apply]; ring
    · rw [a, zero_mul, neg_zero]; rfl

def valW (ω : Fin 4 → Fin 3 → Fp) : Ln → Moulin.F := Sum.elim (fun i => elem (ω i)) 0
def valT (w : Fin 21 → Fp) (b : Moulin.F) (Tz : Vec 6 Fp) : Ln → Moulin.F := Sum.elim 0 (Sum.elim (fun i => elem fun a => w (third i a))
  (Sum.elim (fun _ => b) fun x => elem fun a => ntt (poly Tz (finProdFinEquiv (x.2, a))) x.1))
def keyT (α : Fin 7 → Moulin.F) (β : Moulin.F) (β' : Fin 256 × Fin 2 → Moulin.F) : Ln → Moulin.F := Sum.elim 0 (Sum.elim α (Sum.elim (fun _ => β) β'))
def spread (mb : Fin 7 → Fin 3 → Fp) : Fin 21 → Fp := fun l => mb (Fin.divNat (m := 7) (n := 3) l) (Fin.modNat (m := 7) l)
attribute [local irreducible] ntt weighed opened meet teeCo
theorem tieOf_valT (w b Tz) : tieOf (valT w b Tz) = w :=
  ((tieOf_eq ⟨0, 0, w, 0, 0⟩ 0 (valT w b Tz)).2 fun _ => by simp [Told.value, valT]).trans (sub_zero w)
theorem teeOf_valT (w b Tz) : teeOf (valT w b Tz) = Tz := (teeOf_eq ⟨0, 0, 0, 0, Tz⟩ 0 _ inverts).2 fun _ => sub_self _
variable {z : Conversion Fp} {te : Image Fp} {base : Vec 5 Fp} {mb : Fin 7 → Fin 3 → Fp} {ω : Fin 4 → Fin 3 → Fp} {a : Fin 7 → Moulin.F}
  {a' : Fin 4 → Moulin.F} {g : Weights} {d1 : Vec 5 Fp} {db : Fin 21 → Fp}
theorem carry_omega (e : MoveNil z) : Carry (omegaLines (z.plus base mb ω a a').ω) (valW ω) (Sum.elim a' 0)
  | .inl i => .inl ⟨_, rfl, (e.2 i).holds _ _ ((zero_add _).trans (sum_thirds _))⟩
  | .inr _ => .inr ⟨rfl, rfl, rfl⟩
theorem blanks_omega (e : MoveNil z) : Blanks (omegaLines z.ω)
  | .inl i, _, rfl => (e.2 i).blank _ _
theorem holds_tie (e : MoveNil z) (u : Fin 21 → Fp) (i : Fin 7) :
    Holds (TieRow.opens ((z.plus base mb ω a a').tie i) i g d1 (spread mb - u))
      (elem fun b => (weighed g (base + d1) + u) (third i b)) (a i) := by
  refine (e.1 i).1.holds _ _ ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_thirds, sum_elem, ← map_add, weighed_add]
  refine congrArg elem (funext fun b => ?_)
  have : spread mb (third i b) = mb i b := by rw [spread, third, div_pair, mod_pair]
  simp only [Pi.add_apply, Pi.sub_apply, this, weighed]; ring
theorem carry_tee (e : MoveNil z) (e' : TeeNil te) {r : Proof.Row} {k : Pair} (hb : Proof.bits r k = (true, true)) (A qm β β' u) :
    Carry (teeLines (z.plus (modP k).1 mb ω a a').tie (te.plus r k qm β β') A g (spread mb - u))
      (valT (weighed g (modP k).1 + u) (1 + Y) (opened A k qm)) (keyT a β β')
  | .inl _ => .inr ⟨rfl, rfl, rfl⟩
  | .inr (.inl i) => .inl ⟨_, rfl, by
      have := holds_tie (base := (modP k).1) (d1 := 0) (mb := mb) (ω := ω) (a := a) (a' := a') (g := g) e u i
      rwa [add_zero] at this⟩
  | .inr (.inr (.inl _)) => .inl ⟨_, rfl, e'.1.holds _ _ (by simp [hb, bitVals, valT])⟩
  | .inr (.inr (.inr x)) => .inl ⟨_, rfl, (e'.2 x).holds _ _ (by
      rw [zero_add, tee_sum]
      refine congrArg elem (funext fun a => ?_)
      rw [meets A k qm, meet_inr]
      exact congrArg (· + _) (sum_congr rfl fun e _ => by rw [vals_teeCo, meet_inl]))⟩
theorem blanks_tee (e : MoveNil z) (e' : TeeNil te) (A : Mat) : Blanks (teeLines z.tie te A g db) := by
  rintro (_ | i | _ | x) _ m
  exacts [(nomatch m), Option.some.inj m ▸ (e.1 i).1.blank _ _, Option.some.inj m ▸ e'.1.blank _ _,
    Option.some.inj m ▸ (e'.2 x).blank _ _]
theorem sent_plus (e : MoveNil z) : (z.plus base mb ω a a').sent True 0 = (base, spread mb) := by
  refine Prod.ext (funext fun i => ?_) (funext fun l => ?_)
  · simp [Conversion.sent, Conversion.plus, Row.plus, Row.put, (e.1 0).1.1]
  · simp [Conversion.sent, Conversion.plus, Row.plus, Row.put, (e.1 _).1.1, (e.1 _).2, spread]
theorem sent_nil (e : MoveNil z) : z.sent False 0 = 0 :=
  Prod.ext (funext fun i => by simp [Conversion.sent, (e.1 0).1.1]) (funext fun l => by simp [Conversion.sent, (e.1 _).1.1])
def lift (w : Mv ℤ) : Mv Fp := (fun i => w.1 i, fun l => w.2 l)
theorem sent_sub (x : Conversion Fp) (p : Prop) (w : Mv ℤ) : x.sent p w = x.sent p 0 - lift w :=
  Prod.ext (funext fun i => by simp [Conversion.sent, lift]) (funext fun l => by simp [Conversion.sent, lift])
theorem lift_sum (w : Party G → Mv ℤ) : lift (∑ j ∈ P, w j) = ∑ j ∈ P, lift (w j) :=
  Prod.ext (funext fun i => by simp [lift, Prod.fst_sum]) (funext fun l => by simp [lift, Prod.snd_sum])
theorem weighed_cast (F : Type) [CommRing F] (g : Weights) (s : Vec 5 ℤ) (l) :
    weighed g (fun i => (s i : F)) l = (weigh g s l : ℤ) := by
  simp only [weighed, weigh, Int.cast_sum, Int.cast_mul]
theorem centred_small {x : ℤ} (h : |x| ≤ 2 ^ 40) : (x : Fp).valMinAbs = x := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  rw [abs_le] at h
  rw [Set.mem_Ioc, show ((Moulin.P : ℕ) : ℤ) = 16476570255361 from rfl]
  omega
def Small (W : Mv ℤ) : Prop := (∀ i, |W.1 i| ≤ 15) ∧ ∀ l, |W.2 l| ≤ 15
theorem tie_value {k : Pair} (hk : InRange k) {W : Mv ℤ} (hW : Small W) (g : Weights) (l) :
    ((((weighed g (modP k).1 + (lift W).2) l).valMinAbs - weigh g (k.1 - W.1) l : ℤ) : Fq) = listed g W.modq l := by
  have b : |weigh g k.1 l| ≤ ∑ _i : Fin (5 * 256), 128 * 15 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    have := (g l i).2
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 (by omega)) ((size_le_iff_abs.1 hk.1 i).trans (by norm_num)) (abs_nonneg _) (by norm_num))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  have e : (weighed g (modP k).1 + (lift W).2) l = (weigh g k.1 l + W.2 l : ℤ) := by
    rw [Int.cast_add, ← weighed_cast]; rfl
  have e' : weigh g (k.1 - W.1) l = weigh g k.1 l - weigh g W.1 l := by
    simp only [weigh, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [e, centred_small ((abs_add_le _ _).trans ((add_le_add b (hW.2 l)).trans (by norm_num))), e',
    show weigh g k.1 l + W.2 l - (weigh g k.1 l - weigh g W.1 l) = weigh g W.1 l + W.2 l by ring, Int.cast_add, ← weighed_cast]
  rfl
theorem shifted_key {k : Pair} (hk : InRange k) {W : Mv ℤ} (hW : Small W) {b d : Vec 5 Fp} (e : b + d = (modP k).1) :
    shifted (b - (lift W).1) d = k.1 - W.1 := funext fun i => by
  have : (b - (lift W).1) i + d i = ((k.1 - W.1) i : ℤ) := by
    rw [Pi.sub_apply, sub_add_eq_add_sub, show b i + d i = _ from congrFun e i, Pi.sub_apply, Int.cast_sub]; rfl
  rw [shifted, this]
  exact centred_small ((abs_sub _ _).trans ((add_le_add (size_le_iff_abs.1 hk.1 i) (hW.1 i)).trans (by norm_num)))
theorem dealt_curve (hG : G.Ok) (ρ : ℕ) (y : WideInputs G) (L : Mv Fq →ₗ[Fq] Fq) : ∃ F : Polynomial Fq, F.degree < G.t ρ ∧
    F.eval 0 = L (∑ j ∈ P, y.wide j).modq ∧ ∀ i, F.eval (node Fq (some i)) = L (dealt ρ P y i) := by
  have ht := (hG.2 ρ).2.1
  have m : (∑ j ∈ P, y.wide j).modq = ∑ j ∈ P, (y.wide j).modq :=
    Prod.ext (funext fun i => by simp [Mv.modq, modq, Prod.fst_sum]) (funext fun l => by simp [Mv.modq, Prod.snd_sum])
  refine ⟨.C (L (∑ j ∈ P, y.wide j).modq) + ∑ e : Fin 127 with e.val + 1 < G.t ρ,
    .C (L (∑ j ∈ P, y.high j e)) * .X ^ (e.val + 1), ?_, by simp [Polynomial.eval_finsetSum], fun i => ?_⟩
  · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt (Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega)))
      ((Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e he => ?_)))
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (mem_filter.1 he).2)
  · simp only [dealt, WideInputs.«at», m, sum_add_distrib, map_add, map_sum, map_smul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, sum_mul]
    rw [sum_comm]
    simp only [mul_comm]
def listing (g : Weights) (l : Fin 21) : Mv Fq →ₗ[Fq] Fq where
  toFun x := listed g x l
  map_add' x y := by simp only [listed, Prod.fst_add, Prod.snd_add, weighed_add, Pi.add_apply]; ring
  map_smul' c x := by simp [listed, weighed, mul_add, mul_sum, mul_left_comm]

end MoulinUnaided.Box.Wit
