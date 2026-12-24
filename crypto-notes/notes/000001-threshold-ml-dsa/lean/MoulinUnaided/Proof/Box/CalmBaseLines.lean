import MoulinUnaided.Proof.Box.CalmBaseRows
import MoulinUnaided.Proof.Box.KeyFactCurve
import MoulinUnaided.Proof.Box.WitLines
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games MoulinUnaided.Box.Wit
variable {G : Setup} {ι : Type} {P : Finset (Party G)} {h j : Party G} {u : Run G}

def Carries (P : Finset (Party G)) (ls : Party G → Lines) (y : Ln → Moulin.F) : Prop := ∀ x,
  (∃ l : Party G → Line, (∀ j, ls j x = some (l j)) ∧ ∑ j ∈ P, (l j).sent (Least P j) = y x ∧ ∑ j ∈ P, (l j).sigma (y x) = 0) ∨
    ((∀ j, ls j x = none) ∧ y x = 0)
theorem Shared.opens [Fintype ι] {x : Party G → Row ι Fp} {t v α} (S : Shared P x t v α) (ne : P.Nonempty) {co : ι → Moulin.F}
    {c0 y : Moulin.F} (hy : c0 + ∑ k, v k • co k = y) :
    ∑ j ∈ P, ((x j).line co c0).sent (Least P j) = y ∧ ∑ j ∈ P, ((x j).line co c0).sigma y = 0 :=
  ⟨(S.sent ne co c0).trans hy, by rw [S.sigma, hy, sub_self, mul_zero]⟩
theorem Carries.sums_apart {ls : Party G → Lines} {y} (c : Carries P ls y) (hC : Disjoint P G.C) (hu : u.parties = P)
    (q : Party G → Option (Fin 21 → Fq)) : ∑ j, rowsOf (gather P (fun j => .lines ((ls j).sent j u) (q j)) j) = y ∧
      ∑ j ∈ P \ G.C, (ls j).sigma y = 0 := by
  subst hu
  rw [sum_gather rowsOf rfl, honest_of hC]
  refine ⟨funext fun x => (Finset.sum_apply ..).trans ?_, sum_comm.trans (sum_eq_zero fun x _ => ?_)⟩
  · show ∑ j ∈ u.parties, ((ls j x).map _).getD 0 = _
    rcases c x with ⟨l, e, a, -⟩ | ⟨e, a⟩
    · simpa only [e, Option.map_some, Option.getD_some] using a
    · simp only [e, a, Option.map_none, Option.getD_none, sum_const_zero]
  · rcases c x with ⟨l, e, -, a⟩ | ⟨e, -⟩
    · simpa only [e, Option.elim_some] using a
    · simp only [e, Option.elim_none, sum_const_zero]

structure MoveShared (P : Finset (Party G)) (z : Party G → Conversion Fp) (base : Vec 5 Fp) (mb : Fin 7 → Fin 3 → Fp)
    (ω : Fin 4 → Fin 3 → Fp) : Prop where
  tie : ∀ i, ∃ t α, Shared P (fun j => (z j).tie i) t (Sum.elim base (mb i)) α ∧ ∀ a, t (.inr a) = 0
  omega : ∀ i, ∃ t α, Shared P (fun j => (z j).ω i) t (ω i) α
def TeeShared (P : Finset (Party G)) (y : Party G → Image Fp) (r : Proof.Row) (k : Pair) (qm : Proof.Quotient) : Prop :=
  (∃ t α, Shared P (fun j => (y j).bits) t (bitVals (Proof.bits r k)) α) ∧
    ∀ i, ∃ t α, Shared P (fun j => (y j).tz i) t (meet (modP k).1 (rest k qm) i) α
variable {z : Party G → Conversion Fp} {te : Party G → Image Fp} {base : Vec 5 Fp} {mb : Fin 7 → Fin 3 → Fp} {ω : Fin 4 → Fin 3 → Fp}
  {g : Weights} {d1 : Vec 5 Fp} {r : Proof.Row} {k : Pair} {qm : Proof.Quotient}
def bitSum (b : Bool × Bool) : Moulin.F := 0 + ∑ i, bitVals b i • ![1, Y] i
theorem bitSum_eq (b : Bool × Bool) : bitSum b = 1 + Y ↔ b = (true, true) := by
  have e (x y : Fp) : elem ![x, y, 0] = x • 1 + y • Y := by simp [elem_eq, Fin.sum_univ_three]
  have one : (1 : Moulin.F) + Y = elem ![1, 1, 0] := by rw [e, one_smul, one_smul]
  have two : bitSum b = elem ![bitVals b 0, bitVals b 1, 0] := by rw [e, bitSum, zero_add, Fin.sum_univ_two]; rfl
  rw [one, two, elem_inj]
  obtain ⟨_ | _, _ | _⟩ := b <;> simp [bitVals]
attribute [local irreducible] ntt weighed opened meet teeCo
theorem MoveShared.omegas (M : MoveShared P z base mb ω) (ne : P.Nonempty) :
    Carries P (fun j => omegaLines (z j).ω) (valW ω)
  | .inl i => let ⟨_, _, S⟩ := M.omega i; .inl ⟨_, fun _ => rfl, S.opens ne ((zero_add _).trans (sum_thirds _))⟩
  | .inr _ => .inr ⟨fun _ => rfl, rfl⟩
theorem MoveShared.opens (M : MoveShared P z base mb ω) (ne : P.Nonempty) (w : Fin 21 → Fp) (i : Fin 7) :
    let l (j : Party G) := TieRow.opens ((z j).tie i) i g d1 (spread mb - w)
    let y := elem fun b => (weighed g (base + d1) + w) (third i b)
    ∑ j ∈ P, (l j).sent (Least P j) = y ∧ ∑ j ∈ P, (l j).sigma y = 0 := by
  obtain ⟨_, _, S, -⟩ := M.tie i
  refine S.opens ne ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_thirds, sum_elem, ← map_add, weighed_add]
  refine congrArg elem (funext fun b => ?_)
  have : spread mb (third i b) = mb i b := by rw [spread, third, div_pair, mod_pair]
  simp only [Pi.add_apply, Pi.sub_apply, this, weighed]; ring
theorem MoveShared.tees (M : MoveShared P z (modP k).1 mb ω) (T : TeeShared P te r k qm) (ne : P.Nonempty) (A : Mat)
    (w : Fin 21 → Fp) : Carries P (fun j => teeLines (z j).tie (te j) A g (spread mb - w))
      (valT (weighed g (modP k).1 + w) (bitSum (Proof.bits r k)) (opened A k qm))
  | .inl _ => .inr ⟨fun _ => rfl, rfl⟩
  | .inr (.inl i) => .inl ⟨_, fun _ => rfl, by
      have := M.opens (g := g) (d1 := 0) ne w i
      rwa [add_zero] at this⟩
  | .inr (.inr (.inl _)) => let ⟨_, _, S⟩ := T.1; .inl ⟨_, fun _ => rfl, S.opens ne rfl⟩
  | .inr (.inr (.inr x)) => let ⟨_, _, S⟩ := T.2 x; .inl ⟨_, fun _ => rfl, S.opens ne (by
      rw [zero_add, tee_sum]
      refine congrArg elem (funext fun a => ?_)
      rw [meets A k qm, meet_inr]
      exact congrArg (· + _) (sum_congr rfl fun e _ => by rw [vals_teeCo, meet_inl]))⟩
theorem MoveShared.sent (M : MoveShared P z base mb ω) (ne : P.Nonempty) (w : Party G → Mv ℤ) :
    ∑ j ∈ P, (z j).sent (Least P j) (w j) = (base, spread mb) - lift (∑ j ∈ P, w j) := by
  rw [sum_congr rfl fun j _ => sent_sub (z j) _ (w j), sum_sub_distrib, lift_sum]
  refine congrArg (· - _) (Prod.ext (funext fun i => ?_) (funext fun l => ?_))
  · obtain ⟨t, _, S, -⟩ := M.tie 0
    rw [Prod.fst_sum, Finset.sum_apply, sum_congr rfl fun j hj => show ((z j).sent (Least P j) 0).1 i =
      ((z j).tie 0).mask (.inl i) + if Least P j then t (.inl i) else 0 by
        rw [← S.tie j hj]; exact (congrArg (_ - ·) Int.cast_zero).trans (sub_zero _),
      sum_add_distrib, sum_least ne, ← Finset.sum_apply, S.mask]
    exact sub_add_cancel _ _
  · obtain ⟨t, _, S, un⟩ := M.tie (Fin.divNat (m := 7) (n := 3) l)
    rw [Prod.snd_sum, Finset.sum_apply, sum_congr rfl fun j _ => show ((z j).sent (Least P j) 0).2 l =
      ((z j).tie (Fin.divNat (m := 7) (n := 3) l)).mask (.inr (Fin.modNat (m := 7) l)) from
        (congrArg (_ - ·) Int.cast_zero).trans (sub_zero _), ← Finset.sum_apply, S.mask, Pi.sub_apply, un]
    exact sub_zero _

def NoWrap (s1 : Vec 5 ℤ) (g : Weights) (W : Mv ℤ) : Prop :=
  (∀ i, 2 * |s1 i - W.1 i| < Moulin.P) ∧ ∀ l, 2 * |weigh g s1 l + W.2 l| < Moulin.P
theorem centred {x : ℤ} (h : 2 * |x| < Moulin.P) : (x : Fp).valMinAbs = x := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  rw [Set.mem_Ioc]
  rcases abs_cases x with e | e <;> omega
variable {W : Mv ℤ} {ρ : ℕ}
theorem NoWrap.shifted (n : NoWrap k.1 g W) {b d : Vec 5 Fp} (e : b + d = (modP k).1) :
    Box.shifted (b - (lift W).1) d = k.1 - W.1 := funext fun i => by
  have : (b - (lift W).1) i + d i = ((k.1 - W.1) i : ℤ) := by
    rw [Pi.sub_apply, sub_add_eq_add_sub, show b i + d i = _ from congrFun e i, Pi.sub_apply, Int.cast_sub]; rfl
  rw [Box.shifted, this]
  exact centred (n.1 i)
theorem NoWrap.tie (n : NoWrap k.1 g W) (l) :
    ((((weighed g (modP k).1 + (lift W).2) l).valMinAbs - weigh g (k.1 - W.1) l : ℤ) : Fq) = listed g W.modq l := by
  have e : (weighed g (modP k).1 + (lift W).2) l = (weigh g k.1 l + W.2 l : ℤ) := by
    rw [Int.cast_add, ← Wit.weighed_cast]; rfl
  have e' : weigh g (k.1 - W.1) l = weigh g k.1 l - weigh g W.1 l := by
    simp only [weigh, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [e, centred (n.2 l), e', show weigh g k.1 l + W.2 l - (weigh g k.1 l - weigh g W.1 l) = weigh g W.1 l + W.2 l by ring,
    Int.cast_add, ← Wit.weighed_cast]
  rfl
def Curved (ρ : ℕ) (W : Mv ℤ) (y : Party G → Mv Fq) : Prop :=
  ∀ (ι : Type) (L : Mv Fq →ₗ[Fq] ι → Fq), OnCurve ρ (L W.modq) fun j => L (y j)
variable {s : State G} {n : ℕ} {y : Party G → Mv Fq}
theorem NoWrap.moved_apart (w : NoWrap k.1 g W) (hC : Disjoint (G.on u.home) G.C) (c : Curved u.home W y) {yq : Listed G}
    {b Tz} (hq : ∀ i ∈ G.on u.home, yq i = listed g (y i)) (own : (s.held n j).2 = y j) :
    s.Moved n j u g (k.1 - W.1) (valT (weighed g (modP k).1 + (lift W).2) b Tz) yq :=
  ⟨fun hj => own ▸ hq j hj, fun l => by
    obtain ⟨F, a, b, c⟩ := c _ (.pi (listing g)) l
    exact ⟨F, a, by rw [tieOf_valT, w.tie]; exact b, fun i hi => by
      rw [hq i hi]; exact c i (by rwa [honest_of hC])⟩⟩
theorem Curved.sq (c : Curved ρ W y) (hG : G.Ok) (k : Pair) : OnCurve ρ (modq k.1) fun j => (y j).1 + modq (k.1 - W.1) :=
  ((c _ (.fst Fq _ _)).add (onCurve_const hG (modq (k.1 - W.1)))).congr (funext fun i => by simp [modq, Mv.modq])
    fun _ _ => rfl
end MoulinUnaided.Box.Calm
