import Nesting.System
/-! The equations of a slot give Check of the child and the predicate, or the leaf's witness. -/
open Finset Classical
open Polynomial hiding funext
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
namespace TapeTheorems.Nesting
open NodeRounds CompiledLine CompiledLine.Car
variable {B K' K J I1 I2 A2 E σ Q : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [Algebra B K'] [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype J]
  [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A2] [Fintype E] [Fintype σ] [Fintype Q] {k1 k2 : ℕ}
  {S : NodeRounds.Sys F2 B K J (I1 × I2) (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q}
namespace Fmt
variable (F : Fmt K' S) {Lk : Type} [Fintype Lk] [Nonempty Lk]
theorem get_mk (i) (d : F.D (i + 1) → B) : F.get ⟨i, d⟩ i = d := dif_pos rfl
theorem blocks_inj {X : Type} {n : ℕ} (pl : X ↪ Fin (n + 1) × F.Rt) (cs) : Function.Injective (F.blocks pl cs) := fun a b e =>
  funext fun x => by
    have := congrFun (congrFun (List.ofFn_injective e) (pl x).1) (pl x).2
    simpa only [Prod.mk.eta, pl.injective.extend_apply] using this
theorem pair_inj (t) : Function.Injective (F.pair t) := fun a b e => by
  have := fun z => congrFun (List.head_eq_of_cons_eq e) (F.two z)
  simp only [F.two.injective.extend_apply] at this
  exact Prod.ext (funext fun j => this (false, j)) (funext fun j => this (true, j))
/-- The symbols of message i of a body. -/
noncomputable def dat (b : (F.car Lk).Body) : ∀ i, F.D i → B
  | 0 => fun z => z.1.elim b.y b.rt z.2
  | i + 1 => F.get (b.m (i + 1)) i
def Form (b : (F.car Lk).Body) : Prop := ∀ i : Fin 5, (b.m (i + 1)).1 = i
theorem enc_succ {b : (F.car Lk).Body} (f : F.Form b) (i) (h : i < 5) :
    F.enc (b.τ (i + 1)) = F.enc (b.τ i) ++ F.blocks (F.pl (i + 1)) (F.cm _) (F.dat b (i + 1)) := by
  have : ∀ m : F.Msg, m.1 = i → F.blocks (F.pl (m.1 + 1)) (F.cm _) m.2 = F.blocks (F.pl (i + 1)) (F.cm _) (F.get m i) := by
    rintro ⟨j, d⟩ rfl; rw [get_mk]
  exact congrArg _ (this _ (f ⟨i, h⟩))
theorem dat_body (ρ bl) : ∀ i, F.dat (F.body Lk ρ bl) i = F.rdm bl i
  | 0 => funext fun ⟨a, _⟩ => by cases a <;> rfl
  | i + 1 => F.get_mk i _
theorem pos_inj (ok : S.OK) (ρ) : Function.Injective (F.pos ρ) := fun q q' e => by
  by_contra n
  have e : (ρ.2.2.2.2.2 q).1 = (ρ.2.2.2.2.2 q').1 := F.ix.injective e
  exact disjoint_left.mp (ok.disj q q' n) (ρ.2.2.2.2.2 q).2 (e ▸ (ρ.2.2.2.2.2 q').2)
theorem qf_pos (ok : S.OK) (ρ q) : F.qf ρ (F.pos ρ q) = some q := Function.partialInv_left (F.pos_inj ok ρ) q

variable {F} {bl : F.Ca → F.Rt → B} {st : F.Ca → St B K F.Rt F.Cp} (sel : F.Ca → F2) (ru : Runs F.p F.sh bl st)
include ru
omit sel in
theorem out_msg {b : (F.car Lk).Body} (f : F.Form b)
    (l : ∀ (i : Fin 6) x r, bl (.inl ⟨i, x⟩) r = Function.extend (F.pl i) (F.dat b i) (F.cm i) (x, r)) (i) (h : i < 6) :
    F.p (st (.inl ⟨⟨i, h⟩, Fin.last _⟩)) = absorb F.p 0 (F.enc (b.τ i)) := by
  have k := fun (i : Fin 6) s h0 => (absorb_chain F.p _ (fun x => st (.inl ⟨i, x⟩)) (fun x => bl (.inl ⟨i, x⟩)) s h0
    fun j => ru _).trans (congrArg (absorb F.p s ∘ List.ofFn) (funext fun x => funext (l i x)))
  induction i with
  | zero => exact k ⟨0, h⟩ 0 (ru _)
  | succ i ih =>
    rw [F.enc_succ f i (by omega), absorb, List.foldl_append]
    exact k ⟨i + 1, h⟩ _ ((ru _).trans (congrArg _ (ih (by omega))))
omit sel in
theorem out_col (q) {d} (l : ∀ x r, bl (.inr (.inl (q, x))) r = Function.extend F.pc d F.cc (x, r)) :
    (fun j => sym F.p bl st (F.ou (F.lev q 0) j)) = F.h (F.blocks F.pc F.cc d) := funext fun j =>
  congrArg (fun s => s.1 (F.oi j)) ((absorb_chain F.p _ (fun x => st (.inr (.inl (q, x)))) (fun x => bl (.inr (.inl (q, x)))) 0
    (ru _) fun j => ru _).trans (congrArg (absorb F.p 0 ∘ List.ofFn) (funext fun x => funext (l x))))
theorem out_one {X : Type} (ι : X → F.Ca) (x) (t) (n : F.prev (ι x) = none)
    (l : bl (ι x) = Function.extend F.two (bl (ι x) ∘ F.two) (F.tg t)) :
    (fun j => sym F.p bl st (F.ou (ι x) j)) = F.hp t (F.strs ι (bl, sel) x) := funext fun j => by
  have e : st (ι x) = (bl (ι x), 0) + 0 := (ru _).trans (by rw [show F.sh.prev = F.prev from rfl, n]; rfl)
  have : bl (ι x) ∘ F.two = fun z => cond z.1 (F.strs ι (bl, sel) x).1.2 (F.strs ι (bl, sel) x).1.1 z.2 :=
    funext fun ⟨a, _⟩ => by cases a <;> rfl
  show (F.p (st (ι x))).1 _ = (F.p ((Function.extend _ _ _, 0) + 0)).1 _
  rw [← this, ← l, e]; rfl
theorem val_se {X : Type} (ι : X → F.Ca) (x) (n : F.prev (ι x) = none) :
    val F.p F.two bl st sel (F.se (ι x)) = F.pick (F.strs ι (bl, sel) x) := funext fun j => by
  have e : (st (ι x)).1 = bl (ι x) := by rw [ru, show F.sh.prev = F.prev from rfl, n]; simp
  haveI : CharP B 2 := charP_of_injective_algebraMap (algebraMap F2 B).injective 2
  simp only [val, se, Sum.elim_inl, Option.elim_some, e, pick, strs, sym, hf]
  rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) (sel (ι x)) with z | z <;> simp [z, ← add_assoc, CharTwo.add_self_eq_zero]
omit ru in
theorem val_sy (v) : val F.p F.two bl st sel (F.sy v) = fun j => sym F.p bl st (v j) := funext fun _ => add_zero _
omit ru in
theorem val_cy (v) : val F.p F.two bl st sel (F.cy v) = F.circ fun j => sym F.p bl st (v j) := funext fun j => by
  by_cases e : j = F.jl <;> simp [val, cy, circ, e]
theorem anchors_iff (y) (l : ∀ x, bl (F.anchors.ι x) = Function.extend F.two (bl (F.anchors.ι x) ∘ F.two) (F.anchors.tg x)) :
    (∀ e, val F.p F.two bl st sel (F.anchors.cond e).1 = (F.anchors.cond e).2.elim y (val F.p F.two bl st sel)) ↔
    F.Anchors (fun j => F.rdm bl 0 (none, j)) y (F.strs F.lo (bl, sel)) := by
  have a := fun x => out_one sel ru F.lo (.inl x) 1 rfl (l (.inl x))
  have b := out_one sel ru F.lo (.inr false) 2 rfl (l (.inr false))
  have s := fun x => val_se sel ru F.lo x rfl
  simp only [Sum.forall, Fin.forall_fin_succ, anchors, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Option.elim_some, Option.elim_none, val_sy, val_cy, s, a, b, IsEmpty.forall_iff, and_true]
  rfl
theorem spend_iff (x y) (l : ∀ a, bl ((F.spend x).ι a) = Function.extend F.two (bl ((F.spend x).ι a) ∘ F.two) ((F.spend x).tg a)) :
    (∀ e, val F.p F.two bl st sel ((F.spend x).cond e).1 = ((F.spend x).cond e).2.elim y (val F.p F.two bl st sel)) ↔
    F.Spend x y (F.strs F.le (bl, sel)) := by
  have a := fun x => out_one sel ru F.le (.inl x) 5 rfl (l (.inl x))
  have b0 := out_one sel ru F.le (.inr 0) 3 rfl (l (.inr 0))
  have b1 := out_one sel ru F.le (.inr 1) 4 rfl (l (.inr 1))
  have b2 := out_one sel ru F.le (.inr 2) 2 rfl (l (.inr 2))
  have s := fun x => val_se sel ru F.le x rfl
  have c : val F.p F.two bl st sel (fun j => .inr (x j), none) = x := funext fun _ => add_zero _
  simp only [Sum.forall, Fin.forall_fin_succ, spend, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Option.elim_some, Option.elim_none, val_sy, val_cy, s, a, b0, b1, b2, c, IsEmpty.forall_iff, and_true]
  rfl
end Fmt

namespace Kit
variable {F : Fmt K' S} (N : Kit S F) {Lk : Type} [Fintype Lk] [Nonempty Lk] (n : Num K)
theorem rd_wt {R G V : Type} [Field R] [Algebra B R] [Fintype G] [Fintype V] (κ : Module.Basis G B R) (v : G → V) (s : V → B) :
    rd s (wt κ v) = el κ fun u => s (v u) := by
  simp only [wt, map_sum, el]
  exact sum_congr rfl fun u _ => by simp [rd, Pi.single_apply]
theorem rd_y (id c) (s : F.V → B) (x) : rd s ((N.enc id).y c x) = N.yv id c (fun j => s (F.pm 0 (none, j))) x := by
  simp only [enc, yv, Fits.rhs, Function.apply_extend (rd s)]
  congr 1
  · funext e
    rcases e with e | e | e | e | e | e
    iterate 5 exact map_zero _
    simp only [Function.comp, Sum.elim_inr]
    cases u id c e
    exacts [map_zero _, rd_wt _ _ _]
  · funext e; exact map_zero _
/-- The six checks on symbols are those on the messages that the symbols spell. -/
theorem acc_iff (r : (F.car Lk).Rec) (b : (F.car Lk).Body) (s : F.V → B) (e : ∀ i h d, s (F.pm i d h) = F.dat b i d) (f c) :
    (N.enc r.id).Acc (N.coins r) s ((N.six Lk r.id).orc r.hd f) c ↔ (N.six Lk r.id).Acc r b f c (N.nv r c) (r.st 5).ρ := by
  simp only [Enc.Acc, rd_y]
  have e0 : (fun j => s (F.pm 0 (none, j))) = b.y := funext fun j => e 0 _ _
  have e1 : ∀ n t, s (F.pm 1 (n, t)) = F.get (b.m 1) 0 (n, t) := fun _ _ => e 1 _ _
  have e2 : ∀ c n t, s (F.pm 2 (c, n, t)) = F.get (b.m 2) 1 (c, n, t) := fun _ _ _ => e 2 _ _
  have e3 : ∀ c n t, s (F.pm 3 (c, n, t)) = F.get (b.m 3) 2 (c, n, t) := fun _ _ _ => e 3 _ _
  have e4 : ∀ c n t, s (F.pm 4 (c, n, t)) = F.get (b.m 4) 3 (c, n, t) := fun _ _ _ => e 4 _ _
  have e5 : ∀ n : Fin (S.k - 1 + S.w + 1), s (F.pm 5 n) = F.get (b.m 5) 4 n := fun _ => e 5 _ _
  simp only [enc, rd_wt, e0, e1, e2, e3, e4, e5]
  rfl
theorem V_iff (r : (F.car Lk).Rec) (b : (F.car Lk).Body) (f nv ρ) :
    (N.sys Lk n).V (r.pre (b.τ 5) f 5) nv ρ ↔ N.Ver { r with nv := nv } b f ρ :=
  and_congr (forall_congr' fun i => by fin_cases i <;> rfl) Iff.rfl
theorem accepts_iff (r : (F.car Lk).Rec) (b : (F.car Lk).Body) (f) :
    (N.sys Lk n).Accepts r b f ↔ N.Ver r b f (r.st 5).ρ := N.V_iff n r b f _ _
theorem acc_local {id} {r : (F.car Lk).Rec} {b f f' c nv ρ} (e : ∀ q, f (F.pos ρ q) = f' (F.pos ρ q))
    (a : (N.six Lk id).Acc r b f c nv ρ) : (N.six Lk id).Acc r b f' c nv ρ := by
  refine ⟨a.dg, a.d1, a.d', a.d2, a.dJ, a.dg', a.c1, a.c2, a.c3, a.c4, a.c5, fun q => ?_⟩
  have e : ∀ i, (N.six Lk id).orc r.hd f i ((N.six Lk id).c6 r.hd ρ q) = (N.six Lk id).orc r.hd f' i ((N.six Lk id).c6 r.hd ρ q) :=
    fun i => congrFun (e q) i
  simpa only [Sys.Fit, e] using a.c6 q
/-- The test of a node's slot, in its parts. -/
theorem test_node (r : (F.car Lk).Rec) (y bl st sel) (f) (hf : ∀ q i, f (F.pos (r.st 5).ρ q) i = sym F.p bl st ((N.enc r.id).col q i)) (c) :
    Test F.p (hw F.κ F.two) F.sh (moreC ((N.enc r.id).coef (N.coins r) (F.cst r) (F.tie (r.st 5).ρ))
      (Sum.elim (F.anchors.a F.κ F.two) 0)) bl st sel (Sum.elim 0 fun e => (u false c e).elim 0 (pk F.κ y)) ↔
    ((∀ c, (N.enc r.id).Acc (N.coins r) (sym F.p bl st) ((N.six Lk r.id).orc r.hd f) c) ∧
      (∀ t, sym F.p bl st (F.cst r t).1 = (F.cst r t).2) ∧ ∀ t, sym F.p bl st (F.tie (r.st 5).ρ t).1 = sym F.p bl st (F.tie (r.st 5).ρ t).2) ∧
    (∀ e, val F.p F.two bl st sel (F.anchors.cond e).1 = (F.anchors.cond e).2.elim y (val F.p F.two bl st sel)) ∧
    ∀ x, bl (F.anchors.ι x) = Function.extend F.two (bl (F.anchors.ι x) ∘ F.two) (F.anchors.tg x) := by
  rw [Fmt.sh, test_more, Enc.check (N.coins r) (N.enc r.id) _ _ N.ok F.c0.pos _ _ _ _ _ _ _ ((N.six Lk r.id).orc r.hd f) hf, ← Small.iff F.p F.κ]
  exact and_congr Iff.rfl (Sum.forall.trans (and_iff_left fun e => by simp [aff, u]))
theorem test_leaf (x y bl st sel) :
    Test F.p (hw F.κ F.two) F.sh (moreC noC (if F.c0 = F.c0 then Sum.elim 0 ((F.spend x).a F.κ F.two) else 0)) bl st sel
      (Sum.elim 0 fun e => (u true F.c0 e).elim 0 (pk F.κ y)) ↔
    (∀ e, val F.p F.two bl st sel ((F.spend x).cond e).1 = ((F.spend x).cond e).2.elim y (val F.p F.two bl st sel)) ∧
    ∀ a, bl ((F.spend x).ι a) = Function.extend F.two (bl ((F.spend x).ι a) ∘ F.two) ((F.spend x).tg a) := by
  rw [Fmt.sh, test_more, ← Small.iff F.p F.κ, Sum.forall, and_iff_right (test_none _ _ _ _ _ _)]
  refine (and_iff_right fun e => by simp [aff, u]).trans (forall_congr' fun e => ?_)
  have : (F.spend 0).u F.two e = (F.spend x).u F.two e := by
    rcases e with ⟨_ | e, _⟩ | _
    exacts [rfl, by fin_cases e <;> rfl, rfl]
  simp [u, this]
/-- Every bit solution of a node's slot has a valid word. -/
theorem slot_sound (hd c R y W) (ad : R.map (·.id) = (N.sys Lk n).types false hd c)
    (eq : S.Eqs W c ((N.six Lk false).Γ hd c R) (N.yv false c y)) :
    (N.sys Lk n).Valid false hd c R y fun z => S.word W c z.1 z.2 := by
  obtain ⟨r, rfl, -⟩ := List.map_eq_singleton_iff.mp ad
  obtain ⟨st, ru, t⟩ := ((N.L c).closure F.sh _ (N.co c) N.ok N.tr (N.U c) _).1 W eq
  set z := (N.L c).parse F.sh (S.word W c)
  set ρ := (r.st 5).ρ
  have q := F.qf_pos N.ok ρ
  obtain ⟨⟨ac, cs, ti⟩, a, l⟩ := (N.test_node r y z.1 st z.2 (F.body Lk ρ z.1).col (fun x i => by
    simp only [Fmt.body, ρ, q]; rfl) c).mp t
  have e : ∀ i h d, sym F.p z.1 st (F.pm i d h) = F.dat (F.body Lk ρ z.1) i d := fun i h d => by
    rw [F.dat_body, Fmt.rdm, dif_pos h]; rfl
  refine ⟨fun j r' hj => ?_, (Fmt.anchors_iff z.2 ru y l).mp a⟩
  obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = r' := by rcases j with _ | j <;> simp_all
  refine ⟨fun i hi => funext fun j => ?_, fun a ha => ?_, (N.accepts_iff n _ _ _).mpr ⟨fun _ => rfl, fun c =>
    (N.acc_iff r _ _ e _ c).mp (ac c)⟩⟩
  · refine (cs (.inr (.inr (.inr (⟨i, Nat.lt_succ_of_le hi⟩, j))))).symm.trans (congrArg (fun s => s.1 (F.oi j))
      (Fmt.out_msg ru (b := F.body Lk ρ z.1) (fun _ => rfl) (fun i x r => ?_) i _))
    refine (congrFun ((placed (F.pl i) (F.cm i) fun w => z.1 (.inl ⟨i, w.1⟩) w.2).mp fun w => cs (.inl ⟨i, w⟩)) (x, r)).trans ?_
    congr 1; funext d; exact e i i.2 d
  · obtain ⟨x, -, rfl⟩ := mem_image.mp ha
    show ((F.body Lk ρ z.1).path (F.pos ρ x)).length = F.dp ∧ climb F.h (F.pair 0) (F.h (F.blocks F.pc F.cc
      ((F.body Lk ρ z.1).col (F.pos ρ x)))) _ ((F.body Lk ρ z.1).path (F.pos ρ x)) = (F.body Lk ρ z.1).rt _
    simp only [Fmt.body, q, Option.elim_some, List.length_ofFn, true_and]
    refine (congrArg (climb F.h (F.pair 0) · _ _) (Fmt.out_col ru x fun w r => congrFun ((placed F.pc F.cc
      fun w => z.1 (.inr (.inl (x, w.1))) w.2).mp fun w => cs (.inr (.inl (x, w)))) (w, r)).symm).trans (Eq.trans (climb_eq F.h (F.pair 0) _ (fun l j => sym F.p z.1 st (F.ou (F.lev x l) j)) _ _ fun l => ?_) (funext fun j => ?_))
    · refine (Fmt.out_one z.2 ru (F.step x) l 0 rfl ((placed F.two _ _).mp fun w => cs (.inr (.inr (.inl ((x, l), w)))))).trans
        (congrArg (F.h ∘ F.pair 0) ?_)
      have := fun j => ti (x, l.castSucc, j)
      simp only [Fmt.tie, Fin.lastCases_castSucc] at this
      simp only [this, kids, Fmt.strs]
      split_ifs with w <;> simp only [w, ρ, ne_eq, not_true, not_false_eq_true, decide_true, decide_false] <;> rfl
    · have := ti (x, Fin.last _, j)
      simp only [Fmt.tie, Fin.lastCases_last] at this
      exact this
/-- Every bit solution of the leaf's slot gives a witness. -/
theorem leaf_sound (x y W) (eq : S.Eqs W F.c0 (N.ΓL x F.c0) (N.yv true F.c0 y)) :
    F.Spend x y (F.strs F.le (N.parse F.c0 fun z => S.word W F.c0 z.1 z.2)) := by
  obtain ⟨st, ru, t⟩ := ((N.L F.c0).closure F.sh _ (N.co _) N.ok N.tr (N.U _) _).1 W eq
  obtain ⟨a, l⟩ := (test_leaf x y _ st _).mp t
  exact (Fmt.spend_iff _ ru x y l).mp a

end Kit
end TapeTheorems.Nesting
