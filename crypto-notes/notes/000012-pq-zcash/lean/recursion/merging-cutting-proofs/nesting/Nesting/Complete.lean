import Nesting.Sound
import MainLines.Explained
/-! Honest leaves and merges pass Check, to any depth; two transcripts with one digest give a collision of h. -/
open Finset Classical
open Polynomial hiding funext
set_option linter.unusedSectionVars false
namespace TapeTheorems.Nesting
open NodeRounds CompiledLine CompiledLine.Car
variable {B K' K J I1 I2 A2 E σ Q : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [Algebra B K'] [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype J]
  [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A2] [Fintype E] [Fintype σ] [Fintype Q] {k1 k2 : ℕ}
  {S : NodeRounds.Sys F2 B K J (I1 × I2) (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q}
set_option synthInstance.maxSize 1024
namespace Fmt
variable (F : Fmt K' S) {Lk : Type} [Fintype Lk] [Nonempty Lk]
/-- Different transcripts of well-formed bodies are different strings, so equal digests are a collision of h, truncated. -/
theorem enc_inj {b b' : (F.car Lk).Body} (f : F.Form b) (f' : F.Form b') : ∀ i ≤ 5, F.enc (b.τ i) = F.enc (b'.τ i) → b.τ i = b'.τ i
  | 0, _, e => by
    have := fun z => congrFun (F.blocks_inj _ _ e) z
    exact congrArg₂ Tau.first (funext fun j => this (none, j)) (funext fun n => funext fun j => this (some n, j))
  | i + 1, h, e => by
    rw [F.enc_succ f i h, F.enc_succ f' i h] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e (by simp [blocks])
    have : ∀ m m' : F.Msg, m.1 = i → m'.1 = i → F.get m i = F.get m' i → m = m' := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl ⟨⟩ g; rw [get_mk, get_mk] at g; rw [g]
    exact congrArg₂ Tau.next (enc_inj f f' i (by omega) e1) (this _ _ (f ⟨i, h⟩) (f' ⟨i, h⟩) (F.blocks_inj _ _ e2))
theorem runs (bl) : ∃ st, Runs F.p F.sh bl st := (runs_unique F.sh (Sum.elim (fun z => ∑ j ∈ range z.1, (F.nb j + 1) + z.2)
    (Sum.elim (·.2) 0)) (by
      rintro (⟨i, x⟩ | ⟨q, x⟩ | _ | _) x' e
      · induction x using Fin.cases with
        | zero => induction i using Fin.cases with
          | zero => cases e
          | succ i => cases e; simp [sum_range_succ]
        | succ x => cases e; simp
      · induction x using Fin.cases with
        | zero => cases e
        | succ x => cases e; simp
      all_goals cases e) bl).exists
/-- The block of a string of two halves. -/
noncomputable def blk (g : F.Rt → B) (x : F.Hash × F.Hash) : F.Rt → B := Function.extend F.two (fun z => cond z.1 x.2 x.1 z.2) g
theorem blk_two (g x b j) : F.blk g x (F.two (b, j)) = cond b x.2 x.1 j := F.two.injective.extend_apply _ _ _
theorem blk_out (g x) (z : {r // r ∉ Set.range F.two}) : F.blk g x z = g z := Function.extend_apply' _ _ _ z.2
theorem blk_pad (g x) : F.blk g x = Function.extend F.two (F.blk g x ∘ F.two) g := by rw [blk, extend_comp]
theorem circ_circ (v) : F.circ (F.circ v) = F.circ v := Function.update_idem _ _ _
/-- A merger can keep the child's anchor. -/
theorem keep {y} (h : y = F.circ y) : ∃ s, F.Anchors y y s := by
  let u : ℕ → F.Hash := Nat.rec y fun _ x => F.circ (F.h (F.pair 1 (x, 0)))
  let s : F.Pr := ((0, u (F.da + 1)), 0)
  refine ⟨Sum.elim (fun j => ((u j, 0), 0)) fun a => cond a ((y, F.circ (F.hp 2 s)), 0) s, fun j => if_pos rfl, rfl, rfl,
    (if_pos rfl).symm, rfl, h, if_pos rfl⟩
/-- It can also move the child's anchor y' to any anchor whose tree has a path p from y'. -/
theorem lift {y'} (h : y' = F.circ y') (p : Fin (F.da + 1) → F.Pr) (h0 : F.pick (p 0) = y')
    (hp : ∀ j : Fin F.da, F.pick (p j.succ) = F.circ (F.hp 1 (p j.castSucc))) (st) :
    ∃ s, F.Anchors y' (F.circ (F.h (F.pair 2 (st, F.circ (F.hp 1 (p (Fin.last _))))))) s :=
  let z : F.Pr := ((st, F.circ (F.hp 1 (p (Fin.last _)))), 0)
  ⟨Sum.elim p fun a => cond a ((y', F.circ (F.hp 2 z)), 1) z, hp, rfl, rfl, h0.symm, rfl, h, if_neg one_ne_zero⟩
theorem spend_exists : ∃ x y w, F.Spend x y w ∧ y = F.circ y := by
  let u : ℕ → F.Hash := Nat.rec (F.hp 4 0) fun _ x => F.h (F.pair 5 (x, 0))
  exact ⟨_, _, Sum.elim (fun j => ((u j, 0), 0)) ![0, 0, ((u (F.dl + 1), 0), 0)],
    ⟨fun j => if_pos rfl, rfl, rfl, rfl, if_pos rfl, rfl, rfl⟩, (F.circ_circ _).symm⟩
end Fmt

/-- The shape of a tree of merges, with its height and its number of slots. -/
inductive Plan (n : ℕ) where
  | leaf
  | node (k : Fin n → Plan n)
def Plan.ht {n : ℕ} : Plan n → ℕ
  | .leaf => 0
  | .node k => (univ.sup fun c => (k c).ht) + 1
def Plan.sz {n : ℕ} : Plan n → ℕ
  | .leaf => 0
  | .node k => ∑ c, (1 + (k c).sz)
namespace Kit
variable {F : Fmt K' S} (N : Kit S F) {Lk : Type} [Fintype Lk] [Nonempty Lk] (n : Num K)
theorem digest_collision {r r' b b'} (ck : (N.sys Lk n).Check r b) (ck' : (N.sys Lk n).Check r' b') {id i} (hi : i ≤ 5)
    (c : Coll ((N.sys Lk n).D id i) (b.τ i, b'.τ i)) : Coll (F.cut ∘ F.h) (F.enc (b.τ i), F.enc (b'.τ i)) :=
  ⟨fun e => c.1 (F.enc_inj ((N.accepts_iff n _ _ _).mp ck.2.2).1 ((N.accepts_iff n _ _ _).mp ck'.2.2).1 i hi e), c.2⟩
/-- Some values of the slot's own rows solve its equations. -/
def Solv (c : Fin S.cb) (Γ : S.Gam) (y : E → K) : Prop := ∃ W0 : _ → Fin S.k → F2, ∀ W, (∀ x, W ((N.L c).pr x) = W0 x) → S.Eqs W c Γ y
theorem solv {c cf y bl st sel} (ru : Runs F.p F.sh bl st) (t : Test F.p (hw F.κ F.two) F.sh cf bl st sel y) :
    N.Solv c ((N.L c).Γ F.sh cf) ((N.L c).rhs y) :=
  (((N.L c).closure F.sh cf (N.co c) N.ok N.tr (N.U c) y).2 bl st sel ru t).imp fun _ h W e => (h W e).1
/-- A passing body and local data extend to a solution of the slot. -/
theorem slot_complete {r b} (ck : (N.sys Lk n).Check r b) {y s} (an : F.Anchors b.y y s) (c) :
    N.Solv c (N.ΓN c r) (N.yv false c y) := by
  set ρ := (r.st 5).ρ
  let sb := fun q l => (b.path (F.pos ρ q)).getD l 0
  let up := fun q => rise F.h (F.pair 0) (F.h (F.blocks F.pc F.cc (b.col (F.pos ρ q)))) (F.pos ρ q) (sb q)
  let bl : F.Ca → F.Rt → B := Sum.elim (fun z t => Function.extend (F.pl z.1) (F.dat b z.1) (F.cm z.1) (z.2, t))
    (Sum.elim (fun z t => Function.extend F.pc (b.col (F.pos ρ z.1)) F.cc (z.2, t))
      (Sum.elim (fun z => F.blk (F.tg 0) (kids (F.pos ρ z.1 / 2 ^ (z.2 : ℕ)) (up z.1 z.2) (sb z.1 z.2)))
        fun a => F.blk (F.anchors.tg a) (s a).1))
  let sel : F.Ca → F2 := Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun a => (s a).2))
  obtain ⟨st, ru⟩ := F.runs bl
  obtain ⟨fm, ac⟩ := (N.accepts_iff n _ _ _).mp ck.2.2
  have e : ∀ i h d, sym F.p bl st (F.pm i d h) = F.dat b i d := fun i h d => (F.pl i).injective.extend_apply _ _ d
  have o : ∀ q (l : Fin (F.dp + 1)), (fun j => sym F.p bl st (F.ou (F.lev q l) j)) = up q l := fun q l => by
    induction l using Fin.cases with
    | zero => exact Fmt.out_col ru q fun _ _ => rfl
    | succ l => exact (Fmt.out_one sel ru (F.step q) l 0 rfl (F.blk_pad _ _)).trans (congrArg (F.h ∘ F.pair 0)
        (Prod.ext (funext (F.blk_two _ _ false)) (funext (F.blk_two _ _ true))))
  have l : ∀ x, bl (F.anchors.ι x) = Function.extend F.two (bl (F.anchors.ι x) ∘ F.two) (F.anchors.tg x) := fun x => F.blk_pad _ _
  refine N.solv ru ((N.test_node r y bl st sel b.col (fun q i => (F.pc.injective.extend_apply _ _ i).symm) c).mpr
    ⟨⟨fun c => (N.acc_iff r b _ e _ c).mpr (ac c), ?_, fun ⟨q, a, j⟩ => ?_⟩, (Fmt.anchors_iff sel ru y l).mpr ?_, l⟩)
  · rintro (⟨i, z⟩ | ⟨q, z⟩ | ⟨x, z⟩ | ⟨i, j⟩)
    iterate 2 exact Function.extend_apply' _ _ _ z.2
    · exact F.blk_out _ _ z
    exact (congrArg (fun s => s.1 (F.oi j)) (Fmt.out_msg ru fm (fun _ _ _ => rfl) i i.2)).trans
      (congrFun (ck.1 i (Nat.le_of_lt_succ i.2)) j).symm
  · refine (congrFun (o q a) j).trans ?_
    induction a using Fin.lastCases with
    | last =>
      obtain ⟨p1, p2⟩ := ck.2.1 (F.pos ρ q) (mem_image_of_mem _ (mem_univ q))
      have := climb_eq F.h (F.pair 0) F.dp (fun l => up q l) (fun l => sb q l) (F.pos ρ q) fun _ => rfl
      rw [show (List.ofFn fun l : Fin F.dp => sb q l) = b.path (F.pos ρ q) from List.ext_getElem (by simpa using p1.symm)
        fun i _ h => by simp [sb, List.getElem?_eq_getElem h]] at this
      simp only [Fmt.tie, Fin.lastCases_last]
      exact (congrFun (this.symm.trans p2) j).trans (e 0 _ (some _, j)).symm
    | cast a =>
      simp only [Fmt.tie, Fin.lastCases_castSucc]
      refine Eq.trans ?_ (F.blk_two _ _ _ j).symm
      by_cases w : F.pos ρ q / 2 ^ (a : ℕ) % 2 = 0 <;> simp [kids, w, ρ]
  · have a : F.strs F.lo (bl, sel) = s := funext fun a =>
      Prod.ext (Prod.ext (funext (F.blk_two _ _ false)) (funext (F.blk_two _ _ true))) rfl
    rw [a, show (fun j => F.rdm bl 0 (none, j)) = b.y from funext fun j => e 0 (by omega) (none, j)]; exact an
theorem leaf_solv {x y w} (h : F.Spend x y w) (c) : N.Solv c (N.ΓL x c) (N.yv true c y) := by
  by_cases e : c = F.c0
  · subst e
    have i : Function.Injective F.le := fun a b e => F.lf.injective (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))
    let bl := Function.extend F.le (fun a => F.blk ((F.spend x).tg a) (w a).1) 0
    let sel := Function.extend F.le (fun a => (w a).2) 0
    obtain ⟨st, ru⟩ := F.runs bl
    have b : ∀ a, bl (F.le a) = _ := i.extend_apply _ _
    have l : ∀ a, bl ((F.spend x).ι a) = Function.extend F.two (bl ((F.spend x).ι a) ∘ F.two) ((F.spend x).tg a) :=
      fun a => (b a).trans ((F.blk_pad _ _).trans (by rw [← b]; rfl))
    refine N.solv ru ((test_leaf x y bl st sel).mpr ⟨(Fmt.spend_iff sel ru x y l).mpr ?_, l⟩)
    rwa [show F.strs F.le (bl, sel) = w from funext fun a => Prod.ext (Prod.ext (funext fun j => (congrFun (b a) _).trans
      (F.blk_two _ _ false j)) (funext fun j => (congrFun (b a) _).trans (F.blk_two _ _ true j))) (i.extend_apply (fun a => (w a).2) 0 a)]
  · obtain ⟨st, ru⟩ := F.runs 0
    refine N.solv (sel := 0) ru ((test_more _ _ _ _ _ _ _ _ _).mpr ⟨test_none _ _ _ _ _ _, fun a => ?_⟩)
    simp [aff, u, e]
theorem joint {Γ : Fin S.cb → S.Gam} {y : Fin S.cb → E → K} (h : ∀ c, N.Solv c (Γ c) (y c)) : ∃ W, ∀ c, S.Eqs W c (Γ c) (y c) := by
  choose W0 h using h
  have i : Function.Injective fun z : Fin S.cb × _ => (N.L z.1).pr z.2 := fun ⟨c, x⟩ ⟨c', x'⟩ e => by
    obtain rfl := N.apart _ _ _ _ e
    exact Prod.ext rfl ((N.L c).pr.injective e)
  exact ⟨_, fun c => h c _ fun x => i.extend_apply (fun z => W0 z.1 z.2) 0 (c, x)⟩
theorem vp_coeff {R : Type} [Field R] {m : ℕ} {P : R[X]} (h : P.degree < m) : Sys.vp (fun j : Fin m => P.coeff j) = P := by
  rw [Sys.vp, Fin.sum_univ_eq_sum_range (fun j => C (P.coeff j) * X ^ j)]
  by_cases z : P = 0
  · simp [z]
  · simpa only [C_mul_X_pow_eq_monomial] using (P.as_sum_range' m ((natDegree_lt_iff_degree_lt z).mpr h)).symm
theorem vp_el {R G : Type} [Field R] [Algebra B R] [Fintype G] (κ : Module.Basis G B R) {m : ℕ} {P : R[X]} (h : P.degree < m) :
    Sys.vp (fun j : Fin m => el κ fun t => κ.repr (P.coeff j) t) = P :=
  (congrArg Sys.vp (funext fun _ => el_repr κ _)).trans (vp_coeff h)
theorem lt_of {R : Type} [Field R] {m : ℕ} {P : R[X]} (h : P.natDegree ≤ m) : P.degree < (m + 1 : ℕ) :=
  degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le h))
/-- A holds the answers of G that pass the grinding: in every round some nonce passes, and names are answered. -/
def Passes (A : (F.car Lk).Qry → Lk × F.Chal → Prop) : Prop :=
  (∀ id i prev d ω, ∃ k a, A (.step id i prev d (ω, k)) a) ∧ ∀ l, ∃ a, A (.name l) a
def Asked (A : (F.car Lk).Qry → Lk × F.Chal → Prop) (r : (F.car Lk).Rec) : Prop := ∀ i ≤ 5, A (r.q i) ((r.st i).lk, (r.st i).ρ)
/-- The prover as a strategy: message i reads the first i challenges only. -/
theorem plan (id y) {Γ : Fin S.cb → S.Gam} {W} (eq : ∀ c, S.Eqs W c (Γ c) (N.yv id c y)) :
    ∃ (b0 : (F.car Lk).Body) (m : ℕ → List F.Chal → F.Msg) (ω : List F.Chal → Fin S.cb → K), b0.y = y ∧
    ∀ (ρ : ℕ → F.Chal) (r : (F.car Lk).Rec), r.id = id → (∀ i ≤ 5, (r.st i).ρ = ρ i) → (r.st 2).cl.1 = ω [ρ 0, ρ 1] →
      (∀ c, N.nv r c = nat (F := F) (Γ c) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) →
      (∀ i ≤ 5, (r.st i).d = F.cut (F.h (F.enc (Body.τ { b0 with m := fun i => m i ((List.range i).map ρ) } i)))) →
      (N.sys Lk n).Check r { b0 with m := fun i => m i ((List.range i).map ρ) } := by
  let col : ℕ → I1 × I2 → B := Function.extend F.ix (fun x i => (S.pack W i).eval x.1) 0
  let tr := tree F.h (F.pair 0) fun a => F.h (F.blocks F.pc F.cc (col a))
  choose P1 P' ω h using fun (ρ0 ρ1 : F.Chal) c => Sys.complete N.ok W (Sys.psi ρ0.1) (fun i => natDegree_sum_le_of_forall_le _ _
    fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)) c _ _ (eq c) ρ1.2.1
  choose P2 h using fun ρ0 ρ1 (ρ2 : F.Chal) c => h ρ0 ρ1 c ρ2.2.2.1
  choose Jp h using fun ρ0 ρ1 ρ2 (ρ3 : F.Chal) c => h ρ0 ρ1 ρ2 c ρ3.2.2.2.1
  let g := fun ρ0 : F.Chal => ∑ i, Sys.psi ρ0.1 i * (S.pack W i).map (algebraMap B K')
  let g' := fun ρ2 ρ3 ρ4 : F.Chal => ∑ i, S.ψh ρ2.2.2.1.1 ρ3.2.2.2.1 ρ4.2.2.2.2.1.2.1 ρ4.2.2.2.2.1.1 i * S.pack W i
  let m : (ℕ → F.Chal) → ℕ → F.Msg := fun ρ i => [⟨0, 0⟩, ⟨0, fun z => F.κ'.repr ((g (ρ 0)).coeff z.1) z.2⟩,
    ⟨1, fun z => F.κ.repr (z.2.1.elim (fun j => (P1 (ρ 0) (ρ 1) z.1).coeff j.1) fun j => (P' (ρ 0) (ρ 1) z.1).coeff j.1) z.2.2⟩,
    ⟨2, fun z => F.κ.repr ((P2 (ρ 0) (ρ 1) (ρ 2) z.1).coeff z.2.1) z.2.2⟩,
    ⟨3, fun z => F.κ.repr (z.2.1.elim (fun j => (Jp (ρ 0) (ρ 1) (ρ 2) (ρ 3) z.1).coeff j.1)
      (S.rr W z.1 (ρ 2).2.2.1.1 (ρ 3).2.2.2.1)) z.2.2⟩, ⟨4, fun z => (g' (ρ 2) (ρ 3) (ρ 4)).coeff (Fin.val z)⟩].getD i ⟨0, 0⟩
  refine ⟨⟨y, fun a => tr F.dp a, fun _ => ⟨0, 0⟩, col, 0, fun a => List.ofFn fun l : Fin F.dp => tr l (sib (a / 2 ^ (l : ℕ)))⟩,
    fun i l => m (l.getD · default) i, fun l => ω (l.getD 0 default) (l.getD 1 default), rfl, fun ρ r e eρ eω v d =>
      ⟨d, fun p hp => ⟨List.length_ofFn, ?_⟩, (N.accepts_iff n _ _ _).mpr ⟨fun i => by fin_cases i <;> rfl, fun c => ?_⟩⟩⟩
  · obtain ⟨q, -, rfl⟩ := mem_image.mp hp
    refine (climb_tree _ _ _ _ _).trans (congrArg (tr F.dp) (Nat.mod_eq_of_lt ?_).symm)
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (F.ix_lt _)
  · have h := h (ρ 0) (ρ 1) (ρ 2) (ρ 3) c (ρ 4).2.2.2.2.1 (ρ 5).2.2.2.2.2
    have o : (N.six Lk r.id).orc r.hd col = fun i x => (S.pack W i).eval x.1 :=
      funext fun i => funext fun x => congrFun (F.ix.injective.extend_apply (fun x i => (S.pack W i).eval x.1) 0 x) i
    have a1 : (N.six Lk r.id).m2 (m ρ 1) = g (ρ 0) := (congrArg (fun d : F.D 1 → B => Sys.vp fun n => el F.κ' fun t => d (n, t))
      (F.get_mk 0 _)).trans (by exact vp_el (P := g (ρ 0)) F.κ' h.dg)
    have a2 : (N.six Lk r.id).mP (m ρ 2) c = P1 (ρ 0) (ρ 1) c := (congrArg (fun d : F.D 2 → B => Sys.vp fun n => el F.κ fun t =>
      d (c, .inl n, t)) (F.get_mk 1 _)).trans (by exact vp_el (P := P1 (ρ 0) (ρ 1) c) F.κ (lt_of h.d1))
    have a3 : (N.six Lk r.id).mP' (m ρ 2) c = P' (ρ 0) (ρ 1) c := (congrArg (fun d : F.D 2 → B => Sys.vp fun n => el F.κ fun t =>
      d (c, .inr n, t)) (F.get_mk 1 _)).trans (by exact vp_el (P := P' (ρ 0) (ρ 1) c) F.κ (lt_of h.d'))
    have a4 : (N.six Lk r.id).m4 (m ρ 3) c = P2 (ρ 0) (ρ 1) (ρ 2) c := (congrArg (fun d : F.D 3 → B => Sys.vp fun n => el F.κ fun t =>
      d (c, n, t)) (F.get_mk 2 _)).trans (by exact vp_el (P := P2 (ρ 0) (ρ 1) (ρ 2) c) F.κ (lt_of h.d2))
    have a5 : (N.six Lk r.id).mJ (m ρ 4) c = Jp (ρ 0) (ρ 1) (ρ 2) (ρ 3) c := (congrArg (fun d : F.D 4 → B => Sys.vp fun n =>
      el F.κ fun t => d (c, .inl n, t)) (F.get_mk 3 _)).trans (by exact vp_el (P := Jp (ρ 0) (ρ 1) (ρ 2) (ρ 3) c) F.κ (lt_of h.dJ))
    have a6 : (N.six Lk r.id).mv r.hd (m ρ 4) = fun c => S.rr W c (ρ 2).2.2.1.1 (ρ 3).2.2.2.1 :=
      (congrArg (fun (d : F.D 4 → B) c n => el F.κ fun t => d (c, .inr n, t)) (F.get_mk 3 _)).trans
        (funext fun c => funext fun j => by exact el_repr F.κ (S.rr W c (ρ 2).2.2.1.1 (ρ 3).2.2.2.1 j))
    have a7 : (N.six Lk r.id).m6 (m ρ 5) = g' (ρ 2) (ρ 3) (ρ 4) := (congrArg (fun d : F.D 5 → B => Sys.vp fun n : Fin _ => d n)
      (F.get_mk 4 _)).trans (by exact vp_coeff (P := g' (ρ 2) (ρ 3) (ρ 4)) (lt_of h.dg'))
    let μ := fun i => m (((List.range i).map ρ).getD · default) i
    have t : ∀ i j, j < i → ((List.range i).map ρ).getD j default = ρ j := fun i j h => by simp [List.getD, h]
    have hm : ∀ i ≤ 5, μ i = m ρ i := fun i hi => by
      interval_cases i <;> simp (disch := omega) only [μ, m, List.getD_cons_succ, List.getD_cons_zero, t]
    show S.Accept c (N.yv r.id c y) (N.nv r c) ((N.six Lk r.id).orc r.hd col) (Sys.psi (r.st 0).ρ.1) ((N.six Lk r.id).m2 (μ 1))
      (r.st 1).ρ.2.1 ((N.six Lk r.id).mP (μ 2) c) ((N.six Lk r.id).mP' (μ 2) c) ((r.st 2).cl.1 c) (r.st 2).ρ.2.2.1
      ((N.six Lk r.id).m4 (μ 3) c) (r.st 3).ρ.2.2.2.1 ((N.six Lk r.id).mv r.hd (μ 4)) ((N.six Lk r.id).mJ (μ 4) c)
      (r.st 4).ρ.2.2.2.2.1 ((N.six Lk r.id).m6 (μ 5)) (r.st 5).ρ.2.2.2.2.2
    rw [hm 1 (by omega), hm 2 (by omega), hm 3 (by omega), hm 4 (by omega), hm 5 (by omega), o, v, a1, a2, a3, a4, a5, a6, a7, e, eω, eρ 0 (by omega), eρ 1 (by omega), eρ 2 (by omega), eρ 3 (by omega),
      eρ 4 (by omega), eρ 5 (by omega)]; exact h
/-- A prover that passes at all challenges. Port, root, columns and paths are fixed first, message i reads the first i challenges
only, and a node has the correct native values for the contents R. -/
def Strategy (id : Bool) (hd : F.Hd Lk) (y : F.Hash) (R : Fin S.cb → List (F.car Lk).Rec) : Prop :=
  ∃ (b0 : (F.car Lk).Body) (m : ℕ → List F.Chal → F.Msg) (ω : List F.Chal → Fin S.cb → K), b0.y = y ∧
    ∀ r : (F.car Lk).Rec, r.id = id → r.hd = hd → (r.st 2).cl.1 = ω [(r.st 0).ρ, (r.st 1).ρ] →
      (id = false → ∀ c, r.nv c = (N.sys Lk n).Nat id hd c (R c) (r.past 6)) →
      let b := { b0 with m := fun i => m i ((List.range i).map fun j => (r.st j).ρ) }
      (∀ i ≤ 5, (r.st i).d = (N.sys Lk n).D id i (b.τ i)) → (N.sys Lk n).Check r b
theorem strategy (id hd y) (R : Fin S.cb → List (F.car Lk).Rec)
    (h : ∀ c, N.Solv c ((N.six Lk id).Γ hd c (R c)) (N.yv id c y)) : N.Strategy n id hd y R := by
  obtain ⟨W, eq⟩ := N.joint h
  obtain ⟨b0, m, ω, e, h⟩ := N.plan (Lk := Lk) n id y eq
  refine ⟨b0, m, ω, e, fun r a b c d => h (fun j => (r.st j).ρ) r a (fun _ _ => rfl) c fun c => ?_⟩
  subst a b
  unfold nv
  cases e : r.id
  exacts [d e c |>.trans (by rw [e]; rfl), rfl]
/-- Leaf: a witness gives such a prover. -/
theorem leaf_complete (hd : F.Hd Lk) {y w} (h : F.Spend hd.x y w) : N.Strategy n true hd y fun _ => [] :=
  N.strategy n true hd y _ (N.leaf_solv h)
/-- Merge: so do children of either type that pass Check and the predicate. -/
theorem merge_complete (hd : F.Hd Lk) (y) {rs : Fin S.cb → (F.car Lk).Rec} {bs : Fin S.cb → (F.car Lk).Body}
    (ck : ∀ c, (N.sys Lk n).Check (rs c) (bs c)) (an : ∀ c, ∃ s, F.Anchors (bs c).y y s) :
    N.Strategy n false hd y fun c => [rs c] := N.strategy n false hd y _ fun c => N.slot_complete n (ck c) (an c).choose_spec c
/-- Run against the oracle, the prover gives a record and a body that pass Check. -/
theorem prove {A} (pa : Passes (F := F) (Lk := Lk) A) {id hd y R} (h : N.Strategy n id hd y R) : ∃ r b, r.id = id ∧ r.hd = hd ∧
    b.y = y ∧ Asked A r ∧ (∀ c, r.nv c = (N.sys Lk n).Nat id hd c (R c) (r.past 6)) ∧ (N.sys Lk n).Check r b := by
  obtain ⟨b0, m, ω, rfl, h⟩ := h
  choose k a ha using pa.1 id
  let D := fun τ => F.cut (F.h (F.enc τ))
  let stp := fun i p τ ω => (⟨D τ, (ω, k i p (D τ) ω), (a i p (D τ) ω).1, (a i p (D τ) ω).2⟩ : (F.car Lk).Step)
  let τ0 : (F.car Lk).T := .first b0.y b0.rt
  let e0 := stp 0 (.inl hd) τ0 0
  let τ1 := τ0.next (m 1 [e0.ρ])
  let e1 := stp 1 (.inr e0.lk) τ1 0
  let τ2 := τ1.next (m 2 [e0.ρ, e1.ρ])
  let e2 := stp 2 (.inr e1.lk) τ2 (ω [e0.ρ, e1.ρ])
  let τ3 := τ2.next (m 3 [e0.ρ, e1.ρ, e2.ρ])
  let e3 := stp 3 (.inr e2.lk) τ3 0
  let τ4 := τ3.next (m 4 [e0.ρ, e1.ρ, e2.ρ, e3.ρ])
  let e4 := stp 4 (.inr e3.lk) τ4 0
  let e5 := stp 5 (.inr e4.lk) (τ4.next (m 5 [e0.ρ, e1.ρ, e2.ρ, e3.ρ, e4.ρ])) 0
  let r : (F.car Lk).Rec := ⟨id, hd, fun i => [e0, e1, e2, e3, e4, e5].getD i e0,
    fun c => nat (F := F) ((N.six Lk id).Γ hd c (R c)) e1.ρ e2.ρ e3.ρ e4.ρ⟩
  exact ⟨r, { b0 with m := fun i => m i ((List.range i).map fun i => (r.st i).ρ) }, rfl, rfl, rfl, fun i hi => by interval_cases i <;> exact ha _ _ _ _, fun _ => rfl,
    h r rfl rfl rfl (fun _ _ => rfl) fun i hi => by interval_cases i <;> rfl⟩
variable {A : (F.car Lk).Qry → Lk × F.Chal → Prop}
variable (A) in
/-- A record over a tree of live slots, with allowed headers, admitted contents, names, correct native values and the rules. -/
def Built : Plan S.cb → (F.car Lk).Rec → Prop
  | .leaf, r => r.id = true ∧ Asked A r
  | .node k, r => r.id = false ∧ Asked A r ∧ (N.sys Lk n).allowed false r.hd ∧ ∀ c, ∃ r', Built (k c) r' ∧
      [r'.id] = (N.sys Lk n).types false r.hd c ∧ (∃ ρ, A (.name [(N.sys Lk n).key r']) (r.hd.nm c, ρ)) ∧
      r.nv c = (N.sys Lk n).Nat false r.hd c [r'] (r.past 6) ∧ (N.sys Lk n).rule false r.hd c [r']
/-- Every tree of merges within the caps can be built. -/
theorem tower (pa : Passes A) (t : Plan S.cb) (h1 : t.ht ≤ n.hb) (h2 : t.sz ≤ n.Nb) :
    ∃ r b, N.Built n A t r ∧ (N.sys Lk n).Check r b := by
  obtain ⟨x, y, w, h, e⟩ := F.spend_exists
  suffices ∃ r b, N.Built n A t r ∧ (N.sys Lk n).Check r b ∧ b.y = y ∧ r.hd.ht = t.ht ∧
    t.sz = cond r.id 0 (∑ c, (1 + r.hd.sz c)) from this.imp fun _ => .imp fun _ z => ⟨z.1, z.2.1⟩
  induction t with
  | leaf =>
    obtain ⟨r, b, a1, a2, a3, a4, -, a5⟩ := N.prove n pa (N.leaf_complete n ⟨x, fun _ => Classical.arbitrary _, 0, 0, 0⟩ h)
    exact ⟨r, b, ⟨a1, a4⟩, a5, a3, by rw [a2]; rfl, by rw [a1]; rfl⟩
  | node k ih =>
    have lt : ∀ c, (k c).ht < (Plan.node k).ht := fun c => Nat.lt_succ_of_le (le_sup (f := fun c => (k c).ht) (mem_univ c))
    choose rs bs t ck ey ht sz using fun c => ih c ((lt c).le.trans h1) (le_trans (Nat.le_add_left _ 1)
      ((single_le_sum (f := fun c => 1 + (k c).sz) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans h2))
    choose a ha using fun c => pa.2 [(N.sys Lk n).key (rs c)]
    obtain ⟨r, b, a1, a2, a3, a4, a5, a6⟩ := N.prove n pa (N.merge_complete n
      ⟨0, fun c => (a c).1, fun c => (rs c).id, fun c => (k c).sz, (Plan.node k).ht⟩ y ck fun c => ey c ▸ F.keep (ey c ▸ e))
    refine ⟨r, b, ⟨a1, a4, fun _ => ?_, fun c => ⟨rs c, t c, ?_⟩⟩, a6, a3, by rw [a2], by rw [a1, a2]; rfl⟩
    · rw [a2]
      exact ⟨h1, by simpa [Plan.sz, sum_add_distrib] using h2, fun c z => (sz c).trans (by rw [show (rs c).id = true from z]; rfl)⟩
    · rw [a5, a2]
      exact ⟨rfl, ⟨(a c).2, ha c⟩, rfl, rs c, rfl, fun z => ⟨ht c ▸ lt c, ((sz c).trans (by rw [z]; rfl)).ge⟩⟩
/-- What the first and third finders find is a collision of the truncated hash, on the encoded transcripts. -/
theorem finders (M : Main (N.sys Lk n)) {ω tp a} :
    (M.DevWin ω tp a → ∃ x, ∃ ω' ∈ tp x, ∃ b a' b', M.opn ω a = some b ∧ M.opn ω' a' = some b' ∧
      Coll (F.cut ∘ F.h) (F.enc (b.τ (M.rnd x.1)), F.enc (b'.τ (M.rnd x.1)))) ∧
    (M.PortWin ω → ∃ r b r' b', M.Held ω r b ∧ M.Held ω r' b' ∧ Coll (F.cut ∘ F.h) (F.enc (b.τ 0), F.enc (b'.τ 0))) := by
  refine ⟨fun h => ?_, fun ⟨r, b, r', b', h, h', c⟩ => ⟨r, b, r', b', h, h', fun e => c.1 ?_, c.2⟩⟩
  · obtain ⟨x, _, ω', m, b, a', b', _, p, o, p', o', c, -⟩ := MainStatementsModel.dev_paid M h
    exact ⟨x, ω', List.mem_of_mem_take m, b, a', b', o, o', N.digest_collision n (Main.opn_spec p.2.1 o).1
      (Main.opn_spec p'.2.1 o').1 p.2.2.2.1 c⟩
  · have := fun z => congrFun (F.blocks_inj _ _ e) z
    exact congrArg₂ Tau.first (funext fun j => this (none, j)) (funext fun n => funext fun j => this (some n, j))
end Kit
end TapeTheorems.Nesting
