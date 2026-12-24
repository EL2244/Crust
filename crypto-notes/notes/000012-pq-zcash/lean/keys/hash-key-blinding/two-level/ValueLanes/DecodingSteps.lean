import TowerBytes.EveryRealPoint
/-! The two decoding steps above the lanes, with the premises that they read: no leaf, any text of the batch. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.SliceQuantum
section
open GSeal GSeal.ImagePinning AllImagesLog ReferenceVerifier SlotProgramsModel
/-- Law without down -/
structure LawNoDown (t : TL) (d : GD (t.n + 1)) (s : GS) : Prop where
  run : ∀ ρ x, ∃ o, (cx0 1024 d.tv ρ x).Run s.p (d.ref ()) (x, o)
  safe : ∀ n L, d.adm n L → s.p.Safe (1 / 2 ^ 132) (fun T o => o.1 = fl (d.stm n L) → FitLanes t d s n L (s.lv T o) (s.md n L T o)) []
structure Fam2 where
  ι : Type
  m : ι → ByteArray
  inj : Function.Injective m
  sz : ∀ i, (m i).size < 2 ^ 64
  t : ι → TLanes
  s : ∀ i, Fin (t i).m → GS
  ok : ∀ i j, LawNoDown (t i).toTL ((t i).gd j) (s i j)
  one : ∀ i j k, ((t i).gd j).fd = ((t i).gd k).fd
namespace Fam2
variable (F : Fam2)
@[reducible] def M : FM where
  ι := F.ι
  N i := (F.t i).Nq
  img i := let n := ((F.m i).size + 95) / 96; lz n (F.m i) (lg n) 0
  ih i := lg (((F.m i).size + 95) / 96)
  fi i := fi (F.m i)
  fi0 _ _ := ⟨rfl, rfl⟩
  cv i x y _ := F.one i x.i y.i
  inj i j r e := by
    have z : (F.m i).size = (F.m j).size := by have := congrArg (·.m0.a.toNat) e; have := F.sz i; have := F.sz j; simp only [fi, nd, BitVec.toNat_ofNat] at *; omega
    refine ⟨by rw [z], by rw [z]; exact (lz_len _ _ _).1, fun e => F.inj (ByteArray.ext (Array.ext z fun k u v => ?_))⟩
    have w : k / 96 < ((F.m i).size + 95) / 96 := by have : k < (F.m i).size := u; omega
    rw [← z] at e
    have := lz_inj _ _ e k (by omega) (by have := le_lg (((F.m i).size + 95) / 96); omega) w
    generalize F.m i = b, F.m j = c at *; cases b; cases c; simpa [ByteArray.get!, u, v] using this
/-- the pass condition under the digest d -/
def PassAt (B : Rows.In × Rows.Out → Prop) (x : F.M.X) (d : Rows.D) : Prop := let t := F.t x.1; (t.gd x.2.i).adm x.2.n x.2.L ∧
  ∃ ρ, ∀ {γ : Type} (p : IOP _ _ _ γ) a, (cx0 1024 (t.gd x.2.i).tv ρ (t.Nq.stm x.2)).Run p ((t.gd x.2.i).ref ()) a → GSeal.Top B (t.Nq.at (F.M.cv x.1) d) x.2 p a
def p (x : F.M.X) : IOP (List TowerField.K) GSeal.Cell (List TowerField.K) (Σ x : F.M.X, List TowerField.K × (F.s x.1 x.2.i).O) := (F.s x.1 x.2.i).p.bind fun o => .ret ⟨x, o⟩
/-- the objects behind x are decoded from the log -/
def Got (D : TShort.LgShort) (x : F.M.X) : Prop := ∃ tr o, F.M.fmt.Acc (· ∈ D) x (F.M.ver F.p x) [] tr ⟨x, o⟩ ∧ let T := (F.t x.1).Nq.ins x.2 (F.M.fmt.tabs (· ∈ D) x tr); let s := F.s x.1 x.2.i
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) s x.2.n x.2.L (s.lv T o) (s.md x.2.n x.2.L T o)
def Know (D : TShort.LgShort) : Prop := ∀ i (R : (F.t i).St → Prop) (c : Rows.D → P), (∀ d, (c d).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.PassAt (prim (· ∈ D)) ⟨i, x⟩ d) → (fdP (F.m i) c).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.Got D ⟨i, x⟩
theorem stepG {β : Type} {Q : ℕ} (A : OP _ _ β) (hQ : ∀ ω, (A.calls (ideal.ans ω)).length ≤ Q) : ideal.Pr (fun ω => ¬ F.Know (ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 := by
  refine (Ideal.Pr_mono _ fun _ => mt fun k i R c u r => ?_).trans (FM.knowM (M := F.M) (p := F.p) (Φ := fun x T a => ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 →
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) (F.s x.1 x.2.i) x.2.n x.2.L ((F.s x.1 x.2.i).lv T o) ((F.s x.1 x.2.i).md x.2.n x.2.L T o)) (fun x => (IOP.safe_bind _ _ _).mpr ?_) (by positivity) A hQ)
  · obtain ⟨y, t, r⟩ := imgP_ok _ _ _ r
    cases r with | ask m r =>
    obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := (F.ok i x.i).run ρ ((F.t i).Nq.stm x)
    obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
    obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f a _ rfl rfl⟩
  · by_cases c : ((F.t x.1).gd x.2.i).adm x.2.n x.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) ((F.ok x.1 x.2.i).safe _ _ c)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
def Dec (D : TShort.LgShort) (x : F.M.X) (f : ℕ → ℕ → TowerField.K) (W : ℕ → Md) : Prop := ∃ tr o, F.M.fmt.Acc (· ∈ D) x (F.M.ver F.p x) [] tr ⟨x, o⟩ ∧
  let T := (F.t x.1).Nq.ins x.2 (F.M.fmt.tabs (· ∈ D) x tr); f = (F.s x.1 x.2.i).lv T o ∧ W = (F.s x.1 x.2.i).md x.2.n x.2.L T o
end Fam2
end
section
open Finset HashProofs.CompressedOracleModel Rows TowerField
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] {q u T : ℕ}
theorem Fam2.stepGQ (F : Fam2) {Ψ : HashProofs.CompressedOracleModel.St In GSeal.Cell Hs} (r : HashProofs.CompressedOracleModel.Reach q u Ψ) (hT : q + u ≤ T) : mass (fun D => ¬ F.Know (db ∅ D)) Ψ ≤ 8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256) := by
  refine (mass_mono (fun D => mt fun k i R c u r => ?_) Ψ).trans (GSeal.AllImagesLog.FM.knowQ (M := F.M) (p := F.p) (Φ := fun x T a => ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 →
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) (F.s x.1 x.2.i) x.2.n x.2.L ((F.s x.1 x.2.i).lv T o) ((F.s x.1 x.2.i).md x.2.n x.2.L T o)) (fun x => (IOP.safe_bind _ _ _).mpr ?_) (by positivity) r hT)
  · obtain ⟨y, t, r⟩ := GSeal.ImagePinning.imgP_ok _ _ _ r
    cases r with | ask m r =>
    obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := (F.ok i x.i).run ρ ((F.t i).Nq.stm x)
    obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
    obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f a _ rfl rfl⟩
  · by_cases c : ((F.t x.1).gd x.2.i).adm x.2.n x.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) ((F.ok x.1 x.2.i).safe _ _ c)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
theorem Fam2.qg (F : Fam2) {E} (i : ∀ D, E D → ¬ F.Know D) : QG Hs T E (8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256)) := fun _ _ Ψ r hT => (mass_mono (fun _ => i _) Ψ).trans (F.stepGQ r hT)
end
namespace TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
theorem lift2 {t : TL} (fd : Rows.D) (id skip : ℕ) {u : TopL} {x h sf π σ s c d} {N : NF π 1024} {A : Adv σ} (top : u.Ok) (n0 : 4 ≤ u.f.X) (n1 : 11 ≤ u.f.tab) (n2 : (t.vk x).ni = 2) (n3 : t.la x 1 ≠ t.la x 0) (n4 : t.ns x = 2 * 2 ^ u.lb)
    (n5 : c.ns = t.ns x) (p : 2 ∣ 2 ^ u.lb) (e1 : u.P = t.T u.f.tab) (R : Regd N u.P.view c) (e2 : c.fds = [d]) (ck : checkL u.P A s c d h u.la sf = true) {fp : Bool} (hf : fp = true) (os : u.OkS) :
    LawNoDown t (liftD fd id skip u (t.la x) t.tv x fp) (t.liftS u x h sf fp) := by
  have cl := fun B => clientL (N := N) (tv := t.tv) (B := B) ck R e2
  subst hf
  refine ⟨TopL.runS os (e1 ▸ tabs n1), fun n L a => IOP.Safe.mono (eps n0) (fun T w _ y s z m => ?_) (TopL.safeS os)⟩
  · obtain ⟨J0, l, v, e⟩ := its_mem m; obtain ⟨a1, -, a3, -, a5⟩ := of_decide_eq_true a
    obtain ⟨J, l, mn⟩ := Finset.exists_min_image ((Finset.range n).filter fun J => J % 2 = J0 % 2 ∧ L[J]? = some z.2) (bnd n L.toArray) ⟨J0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (l.trans_eq (one_mul n)), rfl, e⟩⟩
    simp only [Finset.mem_filter, Finset.mem_range] at l mn
    change z.1 = t.la x (J0 % 2) at v; obtain ⟨l, j0, e⟩ := l; rw [← j0] at v mn
    have b : c.ns / 2 = 2 ^ u.lb := by omega
    have l15 := Nat.pow_le_pow_right two_pos top.2.2.1.num.2.2.2.2.2.2.2.1
    obtain ⟨jj, j, ii, i, ij, r3⟩ := y.2 J (l.trans_le a1); obtain ⟨r1, r2⟩ := y.1 jj j
    have ps : ∀ I < 2 ^ (u.f.gg + u.lb) + 2 ^ u.la + 2 ^ (u.f.gg + u.lb), prS dK0 w.1 I = pq (slL (2 ^ (u.f.gg + u.lb)) (2 ^ u.la) n L.toArray I) := fun I q => by rw [s, ← item_wds (f := slL _ _ n L.toArray) q, pq_item]; simp only [prS, dK0, toQ_fl']; rfl
    have lJ : J < 2 ^ (u.f.gg + u.lb) := l.trans_le a1
    rw [ps J (lJ.trans_le (Nat.le_add_left ..)), show slL _ _ n L.toArray J = z.2 by simp [slL, l, lJ, e]] at r3
    obtain ⟨U, u1, u2, this⟩ := (cl RealB _ _ r2 r1).2.2 _ _ (b ▸ i) _ (fun q => a5 (pq_inj (b := ⟨0, 0, 0, 0⟩) q ▸ List.mem_of_getElem? ((List.getElem?_take_of_lt l).trans e))) r3
    have bl : bnd n L.toArray J < 2 ^ 16 := Nat.mod_lt _ (by omega)
    rw [ps _ (Nat.add_lt_add_left lJ _), slL, if_neg (by rw [add_assoc]; exact Nat.not_lt.2 (Nat.le_add_right ..)), if_neg (by omega), Nat.add_sub_cancel_left, KL.lan] at ij
    simp only [pq, if_pos l] at ij
    replace ij : ii % 2 = J % 2 ∧ (J % 2 = 0 → U = bnd n L.toArray J) := by
      split at ij
      · have := q2_of (by omega) (by split <;> omega) ((u2 ‹_›).symm.trans ij); split at this <;> omega
      · have := q2_of (x := 1) (by omega) (by split <;> omega) ij; split at this <;> omega
    refine ⟨(t.la x (J % 2), item (u.P.rdS sf (wd (u.cl T w jj) 0)) ii), ⟨v.symm, ?_⟩, .inr ⟨_, j, ⟨r2, fun c d e => (ite_self _).mpr (r1 c d e), rfl⟩, ii, show 2 * ii < t.ns x by omega, by rw [← ij.1, ← n2]; rfl⟩⟩
    rw [Lnk, ij.1, ← pq_item] at this
    rcases Nat.mod_two_eq_zero_or_one J with q | q <;> rw [q] at v this
    · obtain ⟨d, d1, d2⟩ := (if_neg zero_ne_one).mp this
      rw [ps _ (by omega)] at d2
      refine (if_pos v).mpr ⟨_, fun I i1 i2 i3 => ?_, d2⟩
      have := mn I ⟨i1, i2.trans q.symm, i3⟩; have := ij.2 q
      have ln : n + naL n L.toArray ≤ L.length := by unfold naL at a3 ⊢; rw [List.size_toArray] at a3 ⊢; omega
      rw [slL, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, tabU]
      split
      · exact List.mem_of_getElem? (i := d) (by rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt ‹_›]; simp [show n + d < L.length by omega])
      · exact List.mem_of_getElem? (i := 0) (by rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt a3]; simp [show n < L.length by omega])
    · exact (if_neg (v ▸ n3)).mpr (pq_inj this).symm
/-- a reference text for the batch k, a tree that follows it, and its extractor: all rows of the slot program, true Keccak-f -/
structure Rf (k : Vk) where
  β : Type
  ref : List ReferenceVerifier.Ins
  p : IOP (List TowerField.K) (NF.Cell0 1024) (List TowerField.K) (List TowerField.K × β)
  ex : List (Tab (List TowerField.K)) → List TowerField.K × β → ℕ → ℕ → TowerField.K
  run : ∀ tv ρ y, ∃ r, (cx0 1024 tv ρ y).Run p ref (y, r)
  safe : p.Safe (1 / 2 ^ (128 + k.f.X)) (fun T o => ∀ J < 2 ^ (k.f.gg + 3), k.P.Sat (ex T o J) (Vk.pubK (dK0 o.1) (k.ni * J)) (k.wval (ex T o J) (Vk.pubK (dK0 o.1) (k.ni * J))) ∧
    ∀ t < 64 * k.f.neu, (KeccakPrograms.gate (ex T o J) t).2 = KeccakPerm.f (KeccakPrograms.gate (ex T o J) t).1) []
/-- the plain reference text of the batch -/
noncomputable def Rf.plain {k : Vk} {q l p s} (h : k.GoodU q l p s) : Rf k := ⟨_, k.ref, _, _, fun tv ρ y => Vk.runU (C := cx0 1024 tv ρ y) h, clU_ok h⟩
variable {t : TL} {x : Fin (t.n + 1)} (r : Rf (t.vk x))
def Rf.Dec (D : t.toBt.Lg) (f : ℕ → ℕ → TowerField.K) : Prop := ∃ tr o, t.NN.fmt.Acc (· ∈ D) x (t.NN.ver (fun _ => r.p) x) [] tr o ∧ f = r.ex (t.NN.fmt.tabs (· ∈ D) x tr) o
def Rf.Know (D : t.toBt.Lg) : Prop := ∀ S, t.Pass (prim t.π (· ∈ D)) x S → ∃ f, r.Dec D f ∧ t.Rows (t.vk x) (t.la x) S (t.lz (t.vk x) (t.la x) (t.em x) f)
theorem hJ1 (h : t.n < 2 ^ 16) : t.π.J + 1 ≤ 2 ^ 40 := by show t.n * 2 ^ 22 + (2 ^ 22 - 1) + 1 ≤ _; omega
variable {r} {vid th ptr V} (g : agree t.VT vid th ptr V (t.ns x) 1024 0 (t.body x) r.ref = true) (sp : shp (t.ns x) r.ref = true)
include g sp
theorem pass1 {B S} (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') (a : t.Pass B x S) : ∃ o, Ex B t.NN x r.p (t.NN.fd x) [] 0 [] [] o ∧ words dK0 (t.vk x).f o.1 = S := by
  obtain ⟨b, tv, pub, Z, fd, f, u, s, i, e⟩ := a
  obtain ⟨w, -⟩ | ⟨n, -⟩ := s; swap; exact absurd rfl n
  cases w; cases t.NN.fd_inj (a₂ := x) i
  simp only [Bt.shp, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at sp
  obtain ⟨v, m⟩ : ∃ v, .stm 1 v (t.vk x).f.ns ∈ r.ref := by obtain ⟨i, m, k⟩ := sp.2; cases i <;> simp at k; exact ⟨_, k.1 ▸ k.2 ▸ m⟩
  obtain ⟨ρ, y, -, k⟩ := agree_sound (par := []) (cell_ex fn) Z g e
  obtain ⟨q, c⟩ := r.run tv ρ y
  refine ⟨(y, q), run_ex (cx0_std 1024 _ _ _) c (fun _ _ _ _ m => of_decide_eq_true (sp.1 _ m)) _ _ _ _ _ k, ?_⟩
  have s := hi_stm _ _ _ _ _ _ k m; have n := hi_len _ _ _ _ _ _ k m
  dsimp only at s n; rw [← s]; rw [← s, List.length_take] at n
  exact List.ext_getElem (by simp [words, R]; omega) fun i _ t => by
    have : i < (toQ y).length := by simp at t; omega
    simp [words, R, dK0, this]
open Finset in
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum in
theorem stepH1 (h : t.n < 2 ^ 16) (tb : ∀ x l r, t.tbl x l = .inr r → l = 1) (un : t.Un (t.vk x) (t.la x) (t.em x)) (ns : (t.vk x).f.ns = (t.vk x).ni * 2 ^ ((t.vk x).f.gg + 4)) {D0 : t.toBt.Lg} (o : ∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) (c : ¬ (sig t.π).Col (· ∈ D0))
    {β : Type} {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((ideal t.π (hJ1 h)).ans ω)).length ≤ Q) :
    (ideal t.π (hJ1 h)).PrC D0 (fun ω => ¬ r.Know ((ideal t.π (hJ1 h)).log ω A D0)) ≤ ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  refine (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c ?_).trans (NF.rfC0 (N := t.NN) (p := fun _ => r.p) (Φ := fun _ T o => t.Rows (t.vk x) (t.la x) (words dK0 (t.vk x).f o.1) (t.lz (t.vk x) (t.la x) (t.em x) (r.ex T o)))
    (nf_tagged _ _ _ _ _ _ tb) (by norm_num) ((Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin, Finset.card_range]; omega))) _
    (fun r => r.elim c fun ⟨e, m, b⟩ => b.elim (fun ⟨_, _, _, ⟨_, x, _⟩, _⟩ => (o e m).1 (isG (by rw [x.abs]; rfl))) (o e m).2) q0 A hQ)
  have w := Ideal.log_gr (ideal t.π (hJ1 h)) ω A D0 ((Ideal.mem_con _).1 m)
  intro S a
  obtain ⟨o, e, rfl⟩ := pass1 g sp (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by rw [← v, ← v', ← w e m, ← w e' m', u, u'])) a
  obtain ⟨tr, a, f⟩ := NF.knowF (fun _ => IOP.Safe.mono (eps un.1) (fun T a _ => un.rows ns) r.safe) (law _ _ w) n x o e
  exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
#print axioms stepH1
#print axioms lift2
#print axioms Fam2.stepG
#print axioms Fam2.qg
end TL
end TowerProofs.SliceQuantum
