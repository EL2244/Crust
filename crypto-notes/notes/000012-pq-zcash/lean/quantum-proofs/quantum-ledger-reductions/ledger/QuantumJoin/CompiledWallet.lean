import QuantumEngine.ConcreteCompiler
import QuantumEngine.OneEnergyKeyMean
import FlatLedger.CompilerBridge
/-! Any interactive oracle proof with column knowledge (CK), compiled with chained digests, tree paths and grinding,
meets the engine's hypotheses on wallet proofs. -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace LedgerJoin
open QuantumRewinding QueryEngine TapeTheorems

/-- The compiled wallet proof, one IOP for each type: rounds 0 to r, at most ℓ columns of which t are opened, paths of lb + 1 strings.
Strings are parsed by up (the digest of the message before), top and kid (digests of a tree) and col (a column).
A cell V holds a link and a challenge; ok i is the set of cells whose grinding bits for round i are zero. -/
structure Wallet (Ty Inst Ms Dg Lk V Wit : Type) (r ℓ t : ℕ) where
  (Col Chal : Type)
  [fC : Fintype Chal]
  d0 : Dg
  lk0 : Lk
  m0 : Ms
  up : Ms → Dg
  top : Ms → Fin ℓ → Dg
  kid : Fin ℓ → ℕ → Ms → Dg
  col : Ms → Col
  iop : Ty → IOP Inst Ms Col Chal Wit
  last : ∀ Z, (iop Z).last = r
  len : ∀ Z, (iop Z).ℓ ≤ ℓ
  few : ∀ Z ρ, #((iop Z).pos ρ) ≤ t
  link : V → Lk
  coin : V → Chal
  ok : ℕ → Finset V
  ok_ne : ∀ i, (ok i).Nonempty
  law : ∀ Z i (E : Chal → Prop), (#{v ∈ ok i | E (coin v)} : ℝ) ≤ ((iop Z).law i).P E * #(ok i)
attribute [instance] Wallet.fC
/-- The word that is read, its test, and Brk. -/
structure Word (Pt Lab Ms Col Wit B K Rs : Type) (k ℓ : ℕ) where
  sym : Lab → Ms → K
  Om : Lab → Wit → Fin k → K
  Oms : Lab → (Fin ℓ → Col) → Fin k → K
  y0 : Lab → (Fin ℓ → Col) → Rs → K
  valid : Pt × Ms × Lab → Finset (Fin k → K)
  Brk : Pt × Ms × Lab → B → Wit → Ms × Ms
namespace Wallet
section iop
variable {Ty Inst Ms Dg Lk V Wit : Type} {r ℓ t : ℕ} (A : Wallet Ty Inst Ms Dg Lk V Wit r ℓ t)
def hist (m : ℕ → Ms) (ρ : ℕ → V) : ℕ → List (A.Chal × Ms)
  | 0 => []
  | i + 1 => (A.coin (ρ i), m (i + 1)) :: hist m ρ i
def cols (f : Fin ℓ → A.Col) (p : ℕ) : A.Col := if h : p < ℓ then f ⟨p, h⟩ else A.col A.m0
/-- The verifier, as a test on the last challenge. -/
def ver (Z : Ty) (x : Inst) (f : Fin ℓ → A.Col) (m : ℕ → Ms) (ρ : ℕ → V) (c : A.Chal) : Prop :=
  (A.iop Z).V x (A.hist m ρ r) c (A.cols f)
/-- The bad sets of (CK′): those of (CK), and in the last round all accepted challenges if they are few. -/
def bad (Z : Ty) (x : Inst) (i : ℕ) (f : Fin ℓ → A.Col) (m : ℕ → Ms) (ρ : ℕ → V) (c : A.Chal) : Prop :=
  if i < r then (A.iop Z).B x (A.cols f) (A.hist m ρ i) c
  else A.ver Z x f m ρ c ∧ ((A.iop Z).law r).P (A.ver Z x f m ρ) ≤ (A.iop Z).ε r
def dec (Z : Ty) (x : Inst) (f : Fin ℓ → A.Col) (m : ℕ → Ms) (ρ : ℕ → V) : Wit :=
  (A.iop Z).Dec x (A.hist m ρ r) fun p => if p ∈ range (A.iop Z).ℓ then some (A.cols f p) else none
theorem hist_len (m ρ) : ∀ i, (A.hist m ρ i).length = i
  | 0 => rfl
  | i + 1 => congrArg (· + 1) (hist_len m ρ i)
theorem hist_loc {m m' ρ ρ'} : ∀ i, (∀ j ≤ i, m j = m' j) → (∀ j < i, ρ j = ρ' j) → A.hist m ρ i = A.hist m' ρ' i
  | 0, _, _ => rfl
  | i + 1, a, b => by
    rw [hist, hist, a _ le_rfl, b _ i.lt_succ_self, hist_loc i (fun j h => a j (by omega)) fun j h => b j (by omega)]
theorem bad_loc (Z x i f) {m m' ρ ρ'} (a : ∀ j ≤ i, m j = m' j) (b : ∀ j < i, ρ j = ρ' j) : A.bad Z x i f m ρ = A.bad Z x i f m' ρ' := by
  funext c
  unfold bad ver
  split_ifs with h
  · rw [A.hist_loc i a b]
  · rw [A.hist_loc r (fun j _ => a j (by omega)) fun j _ => b j (by omega)]
theorem bad_small (Z x i f m ρ) : ((A.iop Z).law (min i r)).P (A.bad Z x i f m ρ) ≤ (A.iop Z).ε (min i r) := by
  unfold bad
  split_ifs with h
  · have := (A.iop Z).B_small x (A.cols f) (A.hist m ρ i) (by rw [hist_len, A.last]; exact h)
    rw [hist_len] at this
    rwa [min_eq_left h.le]
  · rw [min_eq_right (not_lt.1 h)]
    by_cases s : ((A.iop Z).law r).P (A.ver Z x f m ρ) ≤ (A.iop Z).ε r
    · exact (Law.P_mono _ fun _ b => b.1).trans s
    · exact (Law.P_mono _ fun _ b => s b.2).trans ((Law.P_false _).trans_le ((A.iop Z).ε0 r))
/-- A transcript that is accepted and has no bad challenge meets the premises of (CK) for the set of all columns. -/
theorem premises {Z x f m ρ} (v : A.ver Z x f m ρ (A.coin (ρ r))) (n : ∀ i ≤ r, ¬ A.bad Z x i f m ρ (A.coin (ρ i))) :
    Good ((A.iop Z).B x (A.cols f)) (A.hist m ρ r) ∧
    (A.iop Z).ε r < ((A.iop Z).law r).P fun c => (A.iop Z).pos c ⊆ range (A.iop Z).ℓ ∧ A.ver Z x f m ρ c := by
  have g : ∀ i ≤ r, Good ((A.iop Z).B x (A.cols f)) (A.hist m ρ i) := fun i => by
    induction i with
    | zero => exact fun _ => trivial
    | succ i ih => exact fun h => ⟨fun b => n i (by omega) ((if_pos (by omega)).mpr b), ih (by omega)⟩
  exact ⟨g r le_rfl, (not_le.1 fun s => n r le_rfl ((if_neg (lt_irrefl r)).mpr ⟨v, s⟩)).trans_le
    (Law.P_mono _ fun c x => ⟨(A.iop Z).pos_sub c, x⟩)⟩
/-- (CK′). -/
theorem ck {Z x f m ρ} (v : A.ver Z x f m ρ (A.coin (ρ r))) (n : ∀ i ≤ r, ¬ A.bad Z x i f m ρ (A.coin (ρ i))) :
    (A.iop Z).R x (A.dec Z x f m ρ) :=
  (A.iop Z).CK _ _ _ (by rw [hist_len, A.last]) (A.premises v n).1 _ Subset.rfl (by rw [A.last]; exact (A.premises v n).2)
end iop

end Wallet

/-- The reading of a statement: it sees the cells of other points only, and makes at most Γ lookups at a place. -/
structure Reader {X Pl : Type} [Fintype X] [LinearOrder X] (pl : X → Pl) (Y St Oth Lab V : Type) [DecidableEq Y] (Γ : ℕ) where
  rd : St → (Oth → V) → Tr Pl X Y Lab
  few : ∀ x g D π, (rd x g).count (lk pl D) π ≤ Γ
  l0 : Lab
variable {W X Y St Ty Inst Lab Ms Dg Lk Oth K Rs Pl Wit : Type} {k r ℓ t N Γ lb : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype St] [Fintype Lab] [Fintype Ms] [Fintype Dg] [Fintype Lk] [Fintype Oth]
  [DecidableEq (Pnt St Dg Lk Oth r)] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
  {pl : X → Pl}
def Reader.reading {V : Type} (R : Reader pl Y St Oth Lab V Γ) : Reading pl Y (Pnt St Dg Lk Oth r) V Lab Γ where
  rd z g := z.elim (fun x => R.rd x.1 fun o => g (.inr o)) fun _ => .ret R.l0
  own z g v := by cases z; exacts [by simp only [Sum.elim_inl, Function.update_of_ne Sum.inr_ne_inl], rfl]
  few z g D π := by cases z; exacts [R.few _ _ _ _, Nat.zero_le _]
/-- The point of round i of a record. -/
def Wallet.point {V : Type} (A : Wallet Ty Inst Ms Dg Lk V Wit r ℓ t) (Oth : Type) (f : Form St Dg Lk r) (i : ℕ) : Pnt St Dg Lk Oth r :=
  (⟨A.d0, A.lk0, A.link, fun _ _ => none⟩ : Fmt Unit V St Dg Lk Oth r 0).point f i
/-- The validator's tests on records: at most N, distinct first points, zero grinding bits, links as in the cells. -/
structure Wallet.Listed {V : Type} (A : Wallet Ty Inst Ms Dg Lk V Wit r ℓ t) (N : ℕ) (l : List (Form St Dg Lk r))
    (g : Pnt St Dg Lk Oth r → V) : Prop where
  len : l.length ≤ N
  dist : (l.map (A.point Oth · 0)).Nodup
  each : ∀ f ∈ l, f.rd = r + 1 ∧ ∀ i ≤ r, g (A.point Oth f i) ∈ A.ok i ∧ A.link (g (A.point Oth f i)) = f.lk i
/-- A wallet proof in a run: the hash and its truncations, the type and instance of a label, the reading R of statements, the records fs that the output lists, the reader bd of proof
bodies (any function of the point and the basis state), and the word. -/
structure Compiled (W : Type) (pl : X → Pl) (Y St Oth : Type) [DecidableEq Y] (A : Wallet Ty Inst Ms Dg Lk (Vl K k Rs) Wit r ℓ t)
    (Lab : Type) (N Γ lb : ℕ) where
  (h hd hw : Ms → Dg)
  ty : Lab → Ty
  inst : Lab → Ms → Inst
  R : Reader pl Y St Oth Lab (Vl K k Rs) Γ
  fs : W → List (Form St Dg Lk r)
  bd : Pnt St Dg Lk Oth r → B2 W X Y (Pnt St Dg Lk Oth r) (Vl K k Rs) → Body Ms (Fin ℓ) (lb + 1)
  O : Word (Pnt St Dg Lk Oth r) Lab Ms A.Col Wit (B2 W X Y (Pnt St Dg Lk Oth r) (Vl K k Rs)) K Rs k ℓ
namespace Compiled
variable {A : Wallet Ty Inst Ms Dg Lk (Vl K k Rs) Wit r ℓ t} (S : Compiled W pl Y St Oth A Lab N Γ lb)
def fmt : Fmt (W × DB X Y) (Vl K k Rs) St Dg Lk Oth r N := ⟨A.d0, A.lk0, A.link, fun a j => (S.fs a.1)[j.1]?⟩
def cmp : Cmp (W × DB X Y) St Dg Lk Oth K Rs k r N (lb + 1) :=
  { S.O with
    F := S.fmt, Lab := Lab, Msg := Ms, Pl := Fin ℓ, Col := A.Col, Wit := Wit
    m0 := A.m0, h := S.h, hd := S.hd, hw := S.hw, up := A.up, top := A.top, kid := A.kid
    col := fun o => A.col (o.elim A.m0 fun v => v (Fin.last lb))
    rd := fun _ => r + 1
    ok := fun _ i => A.ok (min i r)
    eps := fun Z i => (A.iop (S.ty Z)).ε (min i r)
    opn := fun Z ρ => {p | p.1 ∈ (A.iop (S.ty Z)).pos (A.coin (ρ r))}
    rdg := fun x b => (S.R.rd x fun o => b.2 (.inr o)).eval (lk pl b.1.2)
    l0 := S.R.l0
    bd := S.bd
    ty := fun z b => S.R.reading.val z b
    more := fun _ _ _ => True
    Dn := fun Z f m ρ => A.ver (S.ty Z) (S.inst Z (m 0)) f m ρ (A.coin (ρ r))
    B := fun Z i f m ρ => {v | A.bad (S.ty Z) (S.inst Z (m 0)) i f m ρ (A.coin v)}
    dec := fun Z f m => A.dec (S.ty Z) (S.inst Z (m 0)) f m
    Rel := fun Z m w => (A.iop (S.ty Z)).R (S.inst Z m) w }
abbrev data := S.cmp.data
/-- All clauses of the engine's model hold. -/
theorem hyp : S.data.Hyp (r + 1) N t (lb + 1) := Cmp.Iop.hyp
  { rd_pos := fun _ => r.succ_pos
    rd_le := fun _ => le_rfl
    ok_ne := fun _ _ => A.ok_ne _
    few := fun Z ρ => (card_le_card_of_injOn Fin.val (t := (A.iop (S.ty Z)).pos (A.coin (ρ r))) (fun p hp => (mem_filter.1 hp).2)
      Fin.val_injective.injOn).trans (A.few _ _)
    loc := fun Z f f' _ ρ e => (A.iop (S.ty Z)).V_local _ _ _ _ _ fun p hp =>
      dite_congr rfl (fun c => (e ⟨p, c⟩ (mem_filter.2 ⟨mem_univ _, hp⟩)).symm) fun _ => rfl
    B_loc := fun Z i f _ _ _ _ a b => by simp only [cmp, A.bad_loc _ _ i f a b, a 0 (Nat.zero_le _)]
    B_dens := fun Z i f m ρ => le_trans (Nat.cast_le.2 (card_le_card fun v hv => mem_filter.2
      ⟨(mem_inter.1 hv).1, (mem_filter.1 (mem_inter.1 hv).2).2⟩)) ((A.law _ _ _).trans
        (mul_le_mul_of_nonneg_right (A.bad_small _ _ i f m ρ) (Nat.cast_nonneg _)))
    CK := fun _ _ _ _ g => A.ck g.1 fun i hi b => g.2 i (Nat.lt_succ_of_le hi) (mem_filter.2 ⟨mem_univ _, b⟩) }
theorem lab_eq : S.R.reading.val = S.data.lab := funext fun z => by cases z <;> rfl
/-- Check on the body that the reader gives for the record f, with the label Z. -/
def Checks (Z : Lab) (f : Form St Dg Lk r) (b : B2 W X Y (Pnt St Dg Lk Oth r) (Vl K k Rs)) : Prop :=
  S.cmp.Check Z f.ds (fun i => b.2 (A.point Oth f i)) (S.bd (A.point Oth f 0) b)
variable {S}
theorem loc {b : B2 W X Y (Pnt St Dg Lk Oth r) (Vl K k Rs)} (l : A.Listed N (S.fs b.1.1) b.2) {f} (hf : f ∈ S.fs b.1.1) :
    S.fmt.Loc (A.point Oth f 0) (r + 1) (fun i => A.ok (min i r)) b f := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
  refine ⟨fun i i' x x' h h' e => Fin.ext ?_, ⟨⟨j, (List.getElem?_eq_some_iff.1 hj).1.trans_le l.len⟩, hj⟩, rfl, (l.each f hf).1,
    fun i hi => by beta_reduce; rw [min_eq_left (by omega)]; exact (l.each f hf).2 i (by omega)⟩
  obtain ⟨c, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨c', rfl⟩ := List.getElem?_eq_some_iff.1 h'
  exact (l.dist.getElem_inj_iff (hi := by simpa using c) (hj := by simpa using c')).1 (by simp only [List.getElem_map]; exact e)
/-- A listed record whose body passes Check on the value of its reading occurs with that label. -/
theorem occurs {b : B2 W X Y (Pnt St Dg Lk Oth r) (Vl K k Rs)} (l : A.Listed N (S.fs b.1.1) b.2) {f} (hf : f ∈ S.fs b.1.1) {Z}
    (e : (S.R.rd f.st fun o => b.2 (.inr o)).eval (lk pl b.1.2) = Z) (c : S.Checks Z f b) :
    S.data.occ (A.point Oth f 0, (S.bd (A.point Oth f 0) b).msg 0, Z) b :=
  ⟨⟨⟨⟨f, loc l hf, (congrArg (fun p : ℕ → _ => S.cmp.Check Z f.ds (fun i => b.2 (p i)) _) (funext (loc l hf).pt_eq)).mpr c⟩, congrArg _ e, trivial⟩, rfl⟩, e⟩

variable (S) {𝒯 : Two W X Y (Pnt St Dg Lk Oth r) (Vl K k Rs)} {β : Bg} (f : 𝒯.Fl β.d)
/-- The use of the engine on the points of wallet proofs, with thresholds τ by round. -/
def use (ψ : AddChar K ℂ) (τ : ℕ → ℝ) (o : Prop) : Use 𝒯 pl Γ β :=
  ⟨f, S.data, S.R.reading, {z | z.isLeft}, ψ, fun _ i => τ (min i r), o⟩
variable (N) in
/-- The budget of queries to the points of wallet proofs. -/
structure Bud : Prop where
  steps : 𝒯.q ≤ β.Qn
  bud : f.Bud {z | z.isLeft} β.q β.qc β.Q
  rb : (N * (r + 1) : ℕ) ≤ β.rb
  p : 1 ≤ β.p
variable {f}
theorem pay (B : Bud N f) (ψ τ o) {α : ℕ → ℝ} {e cb : ℝ} (e0 : 0 ≤ e) (c0 : 0 ≤ cb) (he : ∀ i ≤ r, α i * (τ i * dens A.ok i) ≤ e)
    (hc : ∀ i ≤ r, α i ≤ cb) : (S.use f ψ τ o).Pay (fun _ i => α (min i r)) e cb :=
  ⟨S.lab_eq, fun _ _ s => mem_filter.2 ⟨mem_univ _, Cmp.shows_pay (C := S.cmp) s⟩, B.bud,
    fun a => le_trans (Nat.cast_le.2 (by convert S.fmt.count_shown a; rfl)) B.rb, B.steps,
    ⟨univ, fun _ _ => subset_univ _, le_mul_of_one_le_left (Nat.cast_nonneg _) B.p⟩, e0, fun _ _ => he _ (min_le_right _ _), c0,
    fun _ _ => hc _ (min_le_right _ _)⟩
variable {ε : ℕ → ℝ} (hε : ∀ Z, ∀ i ≤ r, (A.iop Z).ε i ≤ ε i)
include hε
/-- The hypotheses of Theorems Q and D on one use. -/
theorem use_ok (B : Bud N f) {ψ τ o} {γ : ℕ → ℝ} {e cb η : ℝ} {Φ : FPar} (τ0 : ∀ i ≤ r, 0 < τ i)
    (hγ : ∀ i ≤ r, 1 + ε i / τ i + (if i = 0 ∧ o then 1 else 0) ≤ γ i) (he : ∀ i ≤ r, γ i * (τ i * dens A.ok i) ≤ e)
    (hc : ∀ i ≤ r, γ i ≤ cb) (read : o → ψ ≠ 1 ∧ 3 ≤ Fintype.card K ∧ (∀ a a' x, (a, x) ∈ A.ok 0 → (a', x) ∈ A.ok 0) ∧ S.data.SY ∧
      0.03 + 2 / (Fintype.card K - 2) ≤ η) (none : ¬ o → ∀ u, S.O.valid u = ∅) (η0 : 0 ≤ η)
    (fp : FillPar Φ.ν Φ.ζ Φ.N Φ.N' Φ.J Φ.n Φ.C) (ν : (if o then 1 else 0) + ∑ i ∈ range (r + 1), γ (min i r) ≤ Φ.ν)
    (a : (ℓ : ℝ) ≤ Φ.N) (b : (t : ℝ) ≤ Φ.N') : (S.use f ψ τ o).Ok e cb η (fun i => γ (min i r)) Φ (r + 1) N t (lb + 1) := by
  have m := fun i => min_le_right i r
  have c : ∀ Z i, (S.use f ψ τ o).std.ops.c Z i ≤ γ (min i r) := fun Z i => by
    refine le_trans ?_ (hγ _ (m i))
    show 1 + (A.iop (S.ty Z)).ε (min i r) / τ (min i r) + (if i = 0 then (if o then 1 else 0) else 0) ≤ _
    refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (hε _ _ (m i)) (τ0 _ (m i)).le)) ?_
    by_cases z : i = 0
    · subst z; simp
    · rw [if_neg z]; split_ifs <;> norm_num
  have g0 : ∀ i ≤ r, 0 < γ i := fun i hi => by
    have := (A.iop (S.ty S.R.l0)).ε0 i
    refine lt_of_lt_of_le ?_ (hγ i hi)
    have := div_nonneg (this.trans (hε _ i hi)) (τ0 i hi).le
    split_ifs <;> linarith
  have d : ∀ i, 0 ≤ dens A.ok i := fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have e0 : 0 ≤ e := (mul_nonneg (g0 0 r.zero_le).le (mul_nonneg (τ0 0 r.zero_le).le (d 0))).trans (he 0 r.zero_le)
  have p := S.pay B ψ τ o e0 ((g0 0 r.zero_le).le.trans (hc 0 r.zero_le)) he hc
  exact ⟨S.hyp, p.lab, p.pay, p.bud, p.shown, p.steps, p.zero, fun _ i => τ0 _ (m i), fun Z _ => (A.iop _).ε0 _, e0,
    fun Z i => (mul_le_mul_of_nonneg_right (c Z i) (mul_nonneg (τ0 _ (m i)).le (d _))).trans (he _ (m i)), fun i => g0 _ (m i), c,
    fun i => hc _ (m i), fun x => ⟨(read x).1, (read x).2.1, fun _ => (Nat.zero_min r ▸ (read x).2.2.1 : ∀ a a' x, (a, x) ∈ A.ok (min 0 r) → (a', x) ∈ A.ok (min 0 r)), (read x).2.2.2⟩,
    none, η0, ⟨fp, ν, by simpa [use, Cmp.data, cmp] using a, b⟩⟩
/-- The hypotheses of the flat energy with no read: stiffness x, slack lam, weights α and G by round. -/
theorem one_ok {ψ τ} {α G : ℕ → ℝ} {x lam : ℝ} {P : UP} (x0 : 0 < x) (l0 : 0 ≤ lam) (e0 : 0 ≤ P.e0) (α1 : ∀ i ≤ r, 1 < α i)
    (hG : ∀ i ≤ r, 1 + x * ε i / (α i - 1) ≤ G i) (hτ : ∀ i ≤ r, G i + lam ≤ x * τ i ∧ τ i ≤ 1 / 2 ^ 20)
    (none : ∀ u, S.O.valid u = ∅) (hP : P.Hyp) (top : ∀ i ≤ r, x + G i + P.e0 + 2 ≤ P.ν) (a : (ℓ : ℝ) ≤ P.ℓ) :
    ((S.use f ψ τ False).one x P.e0 lam (fun _ i => α (min i r)) fun _ i => G (min i r)).Ok (r + 1) N t (lb + 1)
      (fun i => α (min i r)) P :=
  have m := fun i => min_le_right i r
  ⟨S.hyp, 𝒯.comp.φ_norm, LayerBudget.fw_diag _ β.hr β.hg, fun Z _ => (A.iop _).ε0 _, x0, e0, l0, fun _ i => α1 _ (m i), fun Z i => by
    rw [if_neg fun h => h.2, add_zero]
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hε _ _ (m i)) x0.le)
      (sub_pos.2 (α1 _ (m i))).le)) (hG _ (m i)), fun _ i => (hτ _ (m i)).1, fun _ i => (hτ _ (m i)).2,
    fun i => one_pos.trans (α1 _ (m i)), fun _ _ => le_rfl, False.elim, fun _ => none, hP, rfl, fun _ i => top _ (m i),
    by simpa [use, Use.one, Cmp.data, cmp] using a⟩
end Compiled
end LedgerJoin
