import Extraction.TrueOracle
import CompressedOracle.Models
import LowDegreePcd.CurveInstance
import LowDegreePcd.BrokenSchemes
/-! Schemes that meet the hypotheses of Theorem 13, and runs against them. -/
open Finset Classical Matrix Module MvPolynomial LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
section once
variable {W Ty Sym Y Dig : Type} [PartialOrder Ty] (M : Fmt1 W Ty Sym Y Dig)
lemma path_snoc {a} : ∀ {p t}, TyPath M t (p ++ [a]) → TyPath M t p ∧ (∃ w, M.ty w = p.getLastD t ∧ M.slot w a ≠ none) ∧ a < t
  | [], _, ⟨⟨w, e, s⟩, _⟩ => ⟨trivial, ⟨w, e, s⟩, let ⟨d, h⟩ := Option.ne_none_iff_exists'.1 s; e ▸ M.slot_lt w a d h⟩
  | b :: p, _, ⟨⟨w, e, s⟩, h⟩ =>
    let ⟨x, y, z⟩ := path_snoc h
    ⟨⟨⟨w, e, s⟩, x⟩, by rwa [List.getLastD_cons], let ⟨d, h⟩ := Option.ne_none_iff_exists'.1 s; z.trans (e ▸ M.slot_lt w b d h)⟩
/-- if every type is named by one type only, it occurs at most once under any point -/
lemma once_of_parent (par : ∀ w w' a, M.slot w a ≠ none → M.slot w' a ≠ none → M.ty w = M.ty w') (t : Ty) (p : List Ty) :
    ∀ (p' : List Ty) a, TyPath M t (p ++ [a]) → TyPath M t (p' ++ [a]) → p = p' := by
  induction p using List.reverseRecOn with
  | nil =>
    intro p' a h h'
    induction p' using List.reverseRecOn with
    | nil => rfl
    | append_singleton q b =>
      obtain ⟨-, ⟨w, e, s⟩, -⟩ := path_snoc M h
      obtain ⟨x, ⟨w', e', s'⟩, -⟩ := path_snoc M h'
      have := (path_snoc M x).2.2
      rw [List.getLastD_concat] at e'
      rw [← e', ← par w w' a s s', e] at this
      exact absurd this (lt_irrefl _)
  | append_singleton q b ih =>
    intro p' a h h'
    obtain ⟨x, ⟨w, e, s⟩, -⟩ := path_snoc M h
    obtain ⟨x', ⟨w', e', s'⟩, -⟩ := path_snoc M h'
    rw [List.getLastD_concat] at e
    induction p' using List.reverseRecOn with
    | nil =>
      have := (path_snoc M x).2.2
      rw [← e, par w w' a s s', e'] at this
      exact absurd this (lt_irrefl _)
    | append_singleton q' b' =>
      rw [List.getLastD_concat] at e'
      obtain rfl : b = b' := e.symm.trans ((par w w' a s s').trans e')
      rw [ih q' b x x']
end once
lemma chain_parent {n : ℕ} {Dig Sym Y : Type} (τ : Y → Dig) (w w' : Call (Chains.Ty n) Dig Sym 0 3) (a)
    (s : ((Chains.shape n).fmt 0 Sym τ).slot w a ≠ none) (s' : ((Chains.shape n).fmt 0 Sym τ).slot w' a ≠ none) :
    ((Chains.shape n).fmt 0 Sym τ).ty w = ((Chains.shape n).fmt 0 Sym τ).ty w' := by
  refine Prod.ext ?_ (Subsingleton.elim (α := Fin 1) _ _)
  have k : ∀ w : Call (Chains.Ty n) Dig Sym 0 3, ((Chains.shape n).fmt 0 Sym τ).slot w a ≠ none → Chains.pos w.1 a.1 ≠ none := fun w s e =>
    s (by simp [Shape.fmt, Chains.shape, e])
  have := k w s; have := k w' s'
  show w.1 = w'.1
  generalize w.1 = t at *; generalize w'.1 = t' at *; generalize a.1 = b at *
  rcases t with ⟨c, d⟩ | c <;> rcases t' with ⟨c', d'⟩ | c' <;> rcases b with ⟨x, y⟩ | x <;>
    simp only [Chains.pos, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not, not_true_eq_false] at * <;>
    first | omega | (congr 1; ext <;> simp_all <;> omega)
/-- the labels c of a picture -/
abbrev Lab {F Cu Y C Pt : Type} [AddCommGroup F] [AddCommGroup Y] [Fintype C] (_ : Pic F Cu Y C Pt) : Type := C
/-- the oracle π is the one that the locator Lc describes -/
structure Link {F Φ Y W Pt Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype C]
    (Lc : Locator F Φ W Pt) (π : Pic (Φ →ₗ[F] Y) Cu Y C Pt) (bits : W ↪ Cu) : Prop where
  r_eq : ∀ f w, π.r f (bits w) = f (Lc.e w)
  van_iff : ∀ J g, g ∈ π.van J ↔ ∀ z ∈ J, g (Lc.ev z) = 0
  far : ∀ J w, bits w ∈ π.R' J → w ∈ Lc.R' J
section link
variable (K σ A : Type) [Field K] [Fintype K] [Fintype σ] [Fintype A] {W : Type} [Fintype W] (bits : W ↪ (σ → Bool))
lemma link_ind {d : ℕ} (hd : 4 ≤ d) (n0 B B') : Link (locIndiv bits bits.injective (by omega : 3 ≤ d) B B') (picInd K σ A hd n0) bits :=
  ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, locR_bits _ bits⟩
lemma link_tot {D δ δ' n0 dl : ℕ} (hD : Fintype.card σ + 2 * δ + δ' ≤ D) (hn : 2 * n0 < 2 ^ δ) (h : Fintype.card σ + dl + δ' ≤ D) :
    Link (locTotal bits bits.injective h) (picTot K σ A hD hn) bits :=
  ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, locR_bits _ bits⟩
end link

section curve
open CurveInstance Chains
variable {K : Type} [Field K] [Fintype K] (A : Par K)
/-- m = 1312, a = 8, D = 2048, δ = 127, δ' = 23 -/
abbrev proto (K : Type) [Field K] [Fintype K] :=
  picTot K (Fin 1312) (Fin 8) (D := 2048) (δ := 127) (δ' := 23) (n0 := 2 ^ 125) (by simp) (by norm_num)
/-- The one-curve protocol with a child, at the prototype's oracle. -/
def curveSys : Sys K (Dual K (V K)) (Y K) (Ty nT × Fin 1) (Sym K) (Fin 1) Unit (Sym K) (Wit K) (Pt K × Y K) (Co K) (Pt K) (W K) (Dig K)
    Unit (Fin 1312 → Bool) (Lab (proto K)) where
  Z := pcd A (Circ1 A)
  H := reads A _
  π := proto K
  bits := ⟨A.bits, A.hb⟩
  r_eq _ _ := rfl
  van_iff _ _ := Iff.rfl
  far := locR_bits _ A.bits
  App _ := False
  app_hd _ := Iff.rfl
  i0 := 0
  blk0 a _ := Prod.ext rfl (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)
  blks a x r e := ⟨0, by
    rw [← e, show (pcd A (Circ1 A)).hd x = x from (shape nT).hd_of_zero (Subsingleton.elim (α := Fin 1) _ _)]
    exact Prod.ext rfl (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)⟩
  once t p := once_of_parent _ (chain_parent τ) t p
  ixs := id
  Circ _ := Circ1 A
  valid f _ x c v := ⟨v.1, fun k hk => (closed A f x c v k hk).2.1⟩
  wired x c hc k hk := by
    rcases hc with ⟨-, a, rfl, -⟩ | ⟨-, ⟨a, rfl⟩, h⟩
    · cases hk
    have acc := h k hk
    obtain rfl := List.mem_singleton.1 hk
    refine ⟨rfl, fun q hq => (accept_mono A (fun _ _ => .inl) acc).mono fun w y e => ?_⟩
    unfold CurveInstance.tab rowTab at e
    split_ifs at e with c'
    obtain ⟨y', e1, e2⟩ := hq _ (List.mem_map.2 ⟨c'.choose, by simp, rfl⟩) w id c'.choose_spec
    rw [e1, ← e]; congr 1
    funext j
    have := e2 j trivial
    simp only [LowDegreeOracle.val, Pi.zero_apply, map_zero] at this
    exact this
  pins _ x c _ g hg a i y y' _ _ h h' := by
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hg
    congr 2
    funext j
    exact add_left_cancel ((h j trivial).trans (h' j trivial).symm)
/-- a simulated proof: the three round cells, with any other slots, data and challenges -/
def curveAsk (slots : Fin 3 → Fin 3 → Dig K) (data : Fin 3 → Sym K) (coin : Fin 3 → Fin 1 → Y K) : (curveSys A).Ask 3 where
  len := 3
  cell k d := (rt k, 0, Function.update (slots k) 0 d, data k)
  prev := ![none, some 0, some 1]
  coin := coin
  round k d := ⟨by fin_cases k; exacts [.inl rfl, .inr rfl, .inr rfl], id⟩
  inj k d k' d' _ _ e := by
    obtain rfl : k = k' := by
      have := congrArg Prod.fst e
      fin_cases k <;> fin_cases k' <;> first | rfl | cases this
    exact ⟨rfl, by simpa using congrFun (congrArg (·.2.2.1) e) 0⟩
  first k d e := by fin_cases k <;> first | rfl | cases e
  chain k j e := by fin_cases k <;> cases e <;> exact ⟨by decide, fun _ _ => ⟨rfl, rfl⟩⟩
end curve

section toys
variable {F Φ Y Pt Dig Co Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y] [Fintype C]
  [Fintype Dig] (π : Pic (Φ →ₗ[F] Y) Cu Y C Pt) (τ : Y → Dig) (kap : Y → Co)
section aim
open Broken Chains
variable (Lc : Locator F Φ (Broken.W Dig Y) Pt) (bits) (L : Link Lc π bits) (μ : ℝ) (hμ : ∀ r, P (fun y => kap y = r) ≤ μ)
/-- probes that the message of their own round fixes -/
def aimSys : Sys F Φ Y (Ty 1 × Fin 1) (Dig × Y) (Fin 1) Unit (Dig × Y) Unit (Broken.W Dig Y × Y) Co Pt (Broken.W Dig Y) Dig Unit Cu C where
  Z := aimPcd Lc τ kap μ hμ
  H := aimReads Lc τ kap μ hμ
  π := π
  bits := bits
  r_eq := L.r_eq
  van_iff := L.van_iff
  far := L.far
  App _ := False
  app_hd _ := Iff.rfl
  i0 := 0
  blk0 a _ := Prod.ext rfl (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)
  blks a x r e := ⟨0, by
    rw [← e, show (aimPcd Lc τ kap μ hμ).hd x = x from (shape 1).hd_of_zero (Subsingleton.elim (α := Fin 1) _ _)]
    exact Prod.ext rfl (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)⟩
  once t p := once_of_parent _ (chain_parent τ) t p
  ixs := id
  Circ _ _ _ := False
  valid _ _ _ _ v := v.elim
  wired _ _ h := h.elim
  pins _ _ _ h := h.elim
variable [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)]
theorem aim_run : ∃ (M : Type) (_ : Fintype M) (χ : _) (T : M → Finset Cu) (claims : _),
    TrueRun π (aimSys π τ kap Lc bits L μ hμ).cl ((aimSys π τ kap Lc bits L μ hμ).out ∅) M 3 3 χ ∧
    (∀ m, π.weight (aimSys π τ kap Lc bits L μ hμ).cl ((aimSys π τ kap Lc bits L μ hμ).out ∅) ∅ (T m) ≤ 4) ∧
    (aimSys π τ kap Lc bits L μ hμ).risk (fun _ => ∅) (fun _ => ∅) T claims 7 (π.plain χ) = 1 := by
  set S := aimSys π τ kap Lc bits L μ hμ
  let w0 : Broken.W Dig Y := at' (.inr 0) (τ 0) 0
  let w1 : Y → Broken.W Dig Y := fun y => at' (rt 0) (τ y) 0
  let w2 : Y → Broken.W Dig Y := fun y => at' (rt 1) (τ y) 0
  let w3 : Y → Broken.W Dig Y := fun y => at' (rt 2) (τ y) y
  have r0 : TrueRun S.π S.cl (S.out ∅) Unit 0 0 (Sys.det fun _ => ()) := .start ()
  have r3 := S.ask_point (S.ask_point (S.ask_point r0 fun _ => w0) fun m => w1 m.2) fun m => w2 m.2
  let T : ((Unit × Y) × Y) × Y → Finset Cu := fun m => {bits w0, bits (w1 m.1.1.2), bits (w2 m.1.2), bits (w3 m.2)}
  let k : (((Unit × Y) × Y) × Y) × (Pt → Option Y) × (Cu → Option Y) → Kid (Dig × Y) (Broken.W Dig Y × Y) (Broken.W Dig Y) (Fin 1) Co :=
    fun m => ((τ m.1.1.1.2, 0), (w2 m.1.1.2, m.1.2), w3 m.1.2, fun w _ => kap ((S.q0 m.2.2 w).getD 0))
  rw [show (0 + 1 + 1 + 1 : ℝ) = 3 by norm_num] at r3
  refine ⟨_, inferInstance, _, T, fun m => [k m], r3, fun m => (S.weight_le _ _).trans card_le_four, le_antisymm ?_ ?_⟩
  · exact (cut_le _ _).trans_eq (S.total_det _ _ _)
  refine le_trans (S.sure (fun _ => ∅) T _ k fun f => ?_).ge (cut_mono fun x _ a => .inl ⟨_, List.mem_singleton.2 rfl, a, fun d => ?_⟩)
  swap
  · cases d.holds with | mk c p => exact p.1
  set H : Broken.W Dig Y → Y := fun w => f (Lc.e w)
  set a := S.tbl f ∅ (T ((((), H w0), H (w1 (H w0))), H (w2 (H (w1 (H w0))))))
  have q : ∀ w, bits w ∈ T ((((), H w0), H (w1 (H w0))), H (w2 (H (w1 (H w0))))) → S.q0 a.2 w = some (H w) :=
    fun w m => (S.q0_tbl id m).trans (congrArg some (zero_add _))
  have q0 := q w0 (by simp [T])
  have q1 := q (w1 (H w0)) (by simp [T])
  have q2 := q (w2 (H (w1 (H w0)))) (by simp [T])
  have q3 := q (w3 (H (w2 (H (w1 (H w0)))))) (by simp [T])
  have co : ∀ w : Broken.W Dig Y, S.q0 a.2 w = some (H w) → S.Z.Coins (S.q0 a.2) (fun w _ => kap ((S.q0 a.2 w).getD 0)) w := fun w e i => by
    obtain rfl : i = w.2.1 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨_, e, by beta_reduce; rw [e]; exact if_neg id⟩
  let one : Broken.W Dig Y → Wd Dig Y := fun w p => if p = [] then some w.2.2.2 else none
  have un : ∀ w, S.Z.M.Under (S.q0 a.2) (one w) w := fun w p s e => by
    simp only [one] at e
    split_ifs at e with c
    cases e; subst c; exact ⟨_, .nil _, rfl⟩
  refine ⟨⟨.next (.next (.start (w1 (H w0))) () (w2 (H (w1 (H w0))))) () (w3 (H (w2 (H (w1 (H w0)))))),
      .next (.next (.start (one _)) _ (one _)) _ (one _),
      .next (.next (.start rfl) ⟨q1, rfl, rfl⟩ rfl) ⟨q2, rfl, rfl⟩ rfl, rfl, ⟨_, q3⟩,
      ⟨⟨trivial, co _ q1⟩, co _ q2⟩, co _ q3, .next (.next (.start (un _)) (un _)) (un _),
      ⟨one (w1 (H w0)), fun _ => kap ((S.q0 a.2 (w1 (H w0))).getD 0), one (w2 (H (w1 (H w0)))), one (w3 (H (w2 (H (w1 (H w0)))))),
        _, _, ?_, rfl, rfl, rfl, rfl⟩, .inr ⟨_, .nil _, rfl⟩⟩,
    .inr fun _ => ⟨w0, ⟨rfl, _, q0, rfl⟩, fun _ _ e => nomatch e⟩, fun g e => S.tbl_eq e (by simp [T, k]; exact .inr (.inr (.inl rfl)))⟩
  exact congrArg (fun r => Pre.next _ r _) (funext fun _ => congrArg kap (congrArg (·.getD 0) q2))
end aim
section app
/-- (0, s, s, s) lies in App. A proof is one point: (1, s, y, y) claims that s hashes to y in App, and (2, s, y, d) claims a child
(1, s, y, y) with digest d. -/
abbrev TW (Dig : Type) := Fin 3 × Dig × Dig × Dig
def TW.app {Dig : Type} (z : TW Dig) : TW Dig := (0, z.2.1, z.2.1, z.2.1)
def TW.leaf {Dig : Type} (z : TW Dig) : TW Dig := (1, z.2.1, z.2.2.1, z.2.2.1)
variable (Lc : Locator F Φ (TW Dig) Pt) (bits) (L : Link Lc π bits) (η : ℝ)
  (hη : ∀ d, P (fun y => τ y = d) ≤ η)
def toyTru (f : Φ →ₗ[F] Y) (z : TW Dig) : Prop := τ (f (Lc.e z.app)) = z.2.2.1 ∧ (z.1 = 2 → τ (f (Lc.e z.leaf)) = z.2.2.2)
def toyPcd : PCDBlocks F Φ Y Unit (TW Dig) Unit Unit (TW Dig) (TW Dig) (TW Dig) Co Pt (TW Dig) Dig Unit where
  Lc := Lc
  O := {
    pI := [], aI := (), enc := fun _ _ => none, kap := kap
    V := fun x z p _ => p.first [] = some z ∧ z = x ∧ x.1 ≠ 0
    tru := toyTru τ Lc
    Valid := fun f _ x c => (c = x ∧ x.1 ≠ 0) ∧ toyTru τ Lc f c
    gates := fun c => [if c.1 = 2 then (Lc.cube c.leaf, fun y => τ y = c.2.2.2) else (Lc.cube c.app, fun y => τ y = c.2.2.1)]
    δ := η
    gate_den := fun c g hg => by
      obtain rfl := List.mem_singleton.1 hg
      split_ifs <;> exact hη _
    Ext := fun p => (p.first []).getD (0, τ 0, τ 0, τ 0)
    u := 0, J := fun _ => ∅, J_card := fun _ => le_rfl, Bad := fun _ _ _ => False, Bad_meas := fun _ _ _ _ _ h => h
    ε := 0, Bad_den := fun _ _ => P_false.le
    sound := fun f _ x z p' p _ v r _ _ _ t => by
      rw [r.first _ _ v.1, Option.getD_some]
      refine ⟨⟨v.2, t⟩, fun g hg => ?_⟩
      obtain rfl := List.mem_singleton.1 hg
      split_ifs with c
      exacts [t.2 c, t.1]
    u' := 0, tree := fun _ => False, Jc := fun _ _ => ∅, Jt := fun _ _ => ∅, Jc_card := fun _ _ => le_rfl
    Jt_card := fun _ _ => le_rfl, lag := fun _ => .inl rfl }
  M := { τ := τ, ty := fun _ => (), slot := fun _ _ => none, slot_lt := fun _ _ _ h => nomatch h
         data := id, kind := fun _ => .first, lk := fun _ => () }
  o := 0
  hd := id
  blk _ a := a
  hd_hd _ := rfl
  slot_hd _ := rfl
  head_ty _ _ _ _ := rfl
  round_hd _ _ := rfl
  hd_blk _ _ _ := rfl
  blk_inj _ _ _ _ _ := rfl
  tree_kind _ h := h.elim
  key _ _ := τ 0
  which _ := ()
  kids _ c := if c.1 = 2 then [(c.leaf, c.leaf, c.leaf, fun _ _ => kap 0)] else []
  mute _ := True
  mute_ok _ _ _ _ _ _ _ _ := id
  plain := True
  plain_ok _ _ _ := rfl
lemma toy_accept {q : Db (TW Dig) Y} {a y} (n : a.1 ≠ 0) (h : q a = some y) : (toyPcd τ kap Lc η hη).Accept q a a a fun _ _ => kap 0 :=
  ⟨.start a, .start fun p => if p = [] then some a else none, .start rfl, rfl, ⟨y, h⟩, trivial,
    fun _ => ⟨y, h, if_pos trivial⟩, .start fun p s e => by
      split_ifs at e with c
      cases e; subst c; exact ⟨_, .nil _, rfl⟩, ⟨rfl, rfl, n⟩, .inl trivial⟩
def toySys : Sys F Φ Y Unit (TW Dig) Unit Unit (TW Dig) (TW Dig) (TW Dig) Co Pt (TW Dig) Dig Unit Cu C where
  Z := toyPcd τ kap Lc η hη
  H := {
    encx := fun x p => if p = [] then some x else none
    stmt := fun p => ((p.first []).getD (0, τ 0, τ 0, τ 0), (p.first []).getD (0, τ 0, τ 0, τ 0))
    reads := fun x z p' ρ v pos s e => by
      dsimp only at e
      split_ifs at e with c
      cases e; subst c; exact v.2.1 ▸ v.1
    bind := fun x z p' p ρ v r => by rw [r.first _ _ v.1, Option.getD_some, v.2.1]
    injx := fun x x' m a b => Option.some.inj ((a [] x (by simp)).symm.trans (b [] x' (by simp)))
    inji := fun _ _ _ _ _ => rfl }
  π := π
  bits := bits
  r_eq := L.r_eq
  van_iff := L.van_iff
  far := L.far
  App w := w.1 = 0
  app_hd _ := Iff.rfl
  i0 := ()
  blk0 _ _ := rfl
  blks a x _ e := ⟨(), e.symm⟩
  once t p := once_of_parent _ (fun _ _ _ _ _ => rfl) t p
  ixs := id
  Circ _ x c := c = x ∧ x.1 ≠ 0
  valid f _ x c v := ⟨v.1, fun k hk => by
    change k ∈ (if c.1 = 2 then [(c.leaf, c.leaf, c.leaf, fun _ _ => kap 0)] else []) at hk
    by_cases e : c.1 = 2
    · rw [if_pos e] at hk
      obtain rfl := List.mem_singleton.1 hk
      exact ⟨v.2.1, fun h => nomatch h⟩
    · rw [if_neg e] at hk; cases hk⟩
  wired x c hc k hk := by
    change k ∈ (if c.1 = 2 then [(c.leaf, c.leaf, c.leaf, fun _ _ => kap 0)] else []) at hk
    by_cases e : c.1 = 2
    · rw [if_pos e] at hk
      obtain rfl := List.mem_singleton.1 hk
      refine ⟨rfl, fun q hq => ?_⟩
      obtain ⟨y, h, -⟩ := hq _ (List.mem_singleton.2 (if_pos e).symm) c.leaf (fun h => nomatch h) rfl
      exact toy_accept τ kap Lc η hη (fun h => nomatch h) h
    · rw [if_neg e] at hk; cases hk
  pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ := (if_pos trivial).trans (if_pos trivial).symm
/-- below a node of level 2 there is a node of level 1, whose gate in App is true -/
theorem toy_child {H s y d} (h : (toySys π τ kap Lc bits L η hη).Holds H (2, s, y, d)) : τ (H (0, s, s, s)) = y := by
  cases h with | mk c p k =>
  obtain rfl := p.1.1
  cases k _ (List.mem_singleton.2 rfl) with | mk c' p' =>
  obtain rfl := p'.1.1
  exact p'.2 _ (List.mem_singleton.2 rfl) (0, s, s, s) rfl rfl
variable [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)]
theorem toy_run (s : Dig) : ∃ (M : Type) (_ : Fintype M) (χ : _) (T : M → Finset Cu) (k : _ → Kid _ _ _ _ _),
    TrueRun π (toySys π τ kap Lc bits L η hη).cl ((toySys π τ kap Lc bits L η hη).out ∅) M 2 2 χ ∧
    (∀ m, π.weight (toySys π τ kap Lc bits L η hη).cl ((toySys π τ kap Lc bits L η hη).out ∅) ∅ (T m) ≤ 3 ∧ #(T m) ≤ 3) ∧
    (∀ m, (k m).1.1 = 2) ∧
    nn (cut (fun x => (toySys π τ kap Lc bits L η hη).Accepted ∅ (T x.2.2.1) x.2.2.2 (k x.2.2))
      ((toySys π τ kap Lc bits L η hη).final (fun _ => ∅) (fun _ => ∅) T (π.plain χ))) = 1 := by
  set S := toySys π τ kap Lc bits L η hη
  have r0 : TrueRun S.π S.cl (S.out ∅) Unit 0 0 (Sys.det fun _ => ()) := .start ()
  have r2 := S.ask_point (S.ask_point r0 fun _ => (0, s, s, s)) fun m => (1, s, τ m.2, τ m.2)
  rw [show (0 + 1 + 1 : ℝ) = 2 by norm_num] at r2
  let x : (Unit × Y) × Y → TW Dig := fun m => (2, s, τ m.1.2, τ m.2)
  let T : (Unit × Y) × Y → Finset Cu := fun m => {bits (x m).app, bits (x m).leaf, bits (x m)}
  let k : ((Unit × Y) × Y) × (Pt → Option Y) × (Cu → Option Y) → Kid (TW Dig) (TW Dig) (TW Dig) Unit Co :=
    fun m => (x m.1, x m.1, x m.1, fun _ _ => kap 0)
  refine ⟨_, inferInstance, _, T, k, r2, fun m => ⟨(S.weight_le _ _).trans card_le_three, card_le_three⟩, fun _ => rfl, ?_⟩
  refine S.sure (fun _ => ∅) T _ k fun f => ?_
  generalize hm : ((((), f (S.Z.Lc.e (0, s, s, s))), f (S.Z.Lc.e (1, s, τ ((), f (S.Z.Lc.e (0, s, s, s))).2,
    τ ((), f (S.Z.Lc.e (0, s, s, s))).2))) : (Unit × Y) × Y) = m
  have m1 : S.bits (x m).app ∈ T m := mem_insert_self _ _
  have m2 : S.bits (x m).leaf ∈ T m := mem_insert_of_mem (mem_insert_self _ _)
  have m3 : S.bits (x m) ∈ T m := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have n : (x m).1 ≠ 0 := fun h => nomatch h
  refine ⟨toy_accept τ kap Lc η hη n (S.q0_tbl n m3), .inl trivial, fun g e => ⟨?_, fun _ => ?_⟩⟩
  · refine (congrArg τ (S.tbl_eq e m1)).trans ?_
    subst hm; rfl
  · refine (congrArg τ (S.tbl_eq e m2)).trans ?_
    subst hm; rfl
end app
end toys
end QueryPcd
