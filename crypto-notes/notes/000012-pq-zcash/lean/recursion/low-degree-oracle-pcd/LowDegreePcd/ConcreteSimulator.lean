import LowDegreePcd.ConcreteFormat
import LowDegreePcd.CellFullStatement
/-! Non-vacuity of SimRunNonce: any adversary program with a cell-programming simulator meets every
hypothesis of Game.cell_pcd_extraction. -/
namespace LowDegreeOracle
open Finset Classical Module
noncomputable section
variable {F Φ Y W Pt : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y]

theorem Locator.e_inj (Lc : Locator F Φ W Pt) : Function.Injective Lc.e := fun w w' e => by
  by_contra n
  have a : Lc.R ∅ = ∅ := card_eq_zero.1 (Nat.le_zero.1 (Lc.R_card ∅ (by simp)))
  have a' : Lc.R' ∅ = ∅ := card_eq_zero.1 (Nat.le_zero.1 (Lc.R'_card ∅ (by simp)))
  exact Lc.free ∅ ∅ w' (by simp [a]) (by simp [a'])
    (Submodule.mem_sup_right (Submodule.subset_span ⟨w, n, e⟩))

/-- a state machine: query a point, or program a call with density ν -/
structure Mach (Y W Pt St : Type*) [Fintype Y] where
  init : St
  op : ℕ → St → Pt ⊕ (W × (Y → ℝ))
  upd : ℕ → St → Y → St
  w0 : W
  nonneg : ∀ j s x, op j s = .inr x → ∀ y, 0 ≤ x.2 y
  one : ∀ j s x, op j s = .inr x → mean x.2 = 1

namespace Mach
variable {St : Type*} (A : Mach Y W Pt St) (Lc : Locator F Φ W Pt)
def pnt (j : ℕ) (s : St) : Pt := (A.op j s).elim id fun x => Lc.cube x.1
def st (f : Φ →ₗ[F] Y) : ℕ → St
  | 0 => A.init
  | j+1 => A.upd j (st f j) (f (Lc.ev (A.pnt Lc j (st f j))))
def Q (f : Φ →ₗ[F] Y) : ℕ → Finset Pt
  | 0 => ∅
  | j+1 => insert (A.pnt Lc j (A.st Lc f j)) (Q f j)
theorem meas (f g : Φ →ₗ[F] Y) (j) (h : Agree (spanPts F Lc.ev (A.Q Lc f j)) f g) :
    A.st Lc g j = A.st Lc f j ∧ A.Q Lc g j = A.Q Lc f j := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (h.mono (Submodule.span_mono (Set.image_mono (coe_subset.2 (subset_insert _ _)))))
    simp only [st, Q, a, b, h _ (mem_spanPts (mem_insert_self _ _)), and_self]
theorem Q_card (f : Φ →ₗ[F] Y) (j) : (A.Q Lc f j).card ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (card_insert_le _ _).trans (by omega)
def run (n : ℕ) : LRun Y Lc where
  n := n
  T := n
  S j f := spanPts F Lc.ev (A.Q Lc f j)
  S0 _ := by simp [Q, spanPts]
  mono j f := Submodule.span_mono (Set.image_mono (coe_subset.2 (subset_insert _ _)))
  meas j f g h := by simp only [Q, (A.meas Lc f g j h).1, (A.meas Lc f g j h).2]
  dim f := by
    have := (finrank_span_finset_le_card (R := F) ((A.Q Lc f n).image Lc.ev)).trans
      (card_image_le.trans (A.Q_card Lc f n))
    rw [Set.finrank, coe_image] at this; exact this
  prog j f := (A.op j (A.st Lc f j)).getRight?.map fun x => (Lc.e x.1, x.2)
  prog_meas j f g h := by simp only [(A.meas Lc f g j h).1]
  prog_span j f φ ν h := by
    obtain ⟨x, a, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    simp only [Q, pnt, Sum.getRight?_eq_some_iff.1 a, spanPts, coe_insert, Set.image_insert_eq,
      Submodule.span_insert, Sum.elim_inr]
    exact sup_comm _ _
  prog_nonneg j f φ ν h := by
    obtain ⟨x, a, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact A.nonneg _ _ x (Sum.getRight?_eq_some_iff.1 a)
  prog_mean j f φ ν h := by
    obtain ⟨x, a, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact A.one _ _ x (Sum.getRight?_eq_some_iff.1 a)
  Q j f := A.Q Lc f j
  S_eq _ _ := rfl
  Q0 _ := rfl
  Q_mono _ _ := subset_insert _ _
  Q_meas j f g h := by simp only [Q, (A.meas Lc f g j h).1, (A.meas Lc f g j h).2]
  Q_card f := A.Q_card Lc f n
  pt j f := (A.op j (A.st Lc f j)).elim (fun _ => A.w0) Prod.fst
  pt_meas j f g h := by simp only [(A.meas Lc f g j h).1]
  pt_eq j f h := by
    cases e : A.op j (A.st Lc f j) with
    | inl z => simp [e] at h
    | inr x => simp [PRun.pφ, Q, pnt, e]
theorem congr (A' : Mach Y W Pt St) (f : Φ →ₗ[F] Y) (h0 : A'.init = A.init) (j) (h1 : ∀ i < j, A'.op i = A.op i)
    (h2 : ∀ i < j, A'.upd i = A.upd i) : A'.st Lc f j = A.st Lc f j ∧ A'.Q Lc f j = A.Q Lc f j := by
  induction j with
  | zero => exact ⟨h0, rfl⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i hi => h1 i (by omega)) fun i hi => h2 i (by omega)
    simp only [st, Q, pnt, a, b, h1 j (by omega), h2 j (by omega), and_self]
end Mach

variable {T0 Dig Sym C Non : Type*} [PartialOrder T0] {b s : ℕ}
/-- a call of the simulator: the format, slots and data of each round cell, and (through y0) the coins of each
block. The caller has run the indexer, S_0 and the tree queries itself. -/
structure Spec (Dig Sym Y : Type*) (b s : ℕ) where
  fm : ℕ
  slots : ℕ → Fin s → Dig
  data : ℕ → Sym
  y0 : ℕ → Y
  /-- len + 1 cells are programmed, failed grinding tries included; cell k is a try of round rnd k, and
  cell win r is the try of round r that the next round names -/
  len : ℕ
  rnd : ℕ → ℕ
  win : ℕ → ℕ
  win_lt : ∀ k r, rnd k = r + 1 → win r < k ∧ rnd (win r) = r
/-- the rounds exist, and two tries of one round differ outside the slot that the simulator fills -/
def Spec.OK {Y : Type*} (sp : Spec Dig Sym Y b s) (S : Shape T0 s) : Prop := (∀ k, sp.rnd k ≤ S.l sp.fm) ∧
  ∀ k ≤ sp.len, ∀ k' ≤ sp.len, sp.rnd k = sp.rnd k' → (∀ a ≠ S.c0, sp.slots k a = sp.slots k' a) →
    sp.data k = sp.data k' → k = k'
/-- g + 1 tries in each of the rounds 0, …, l; the last try wins -/
def Spec.grind {Dig Sym Y : Type*} {b s : ℕ} (φ l g : ℕ) (slots : ℕ → Fin s → Dig) (data : ℕ → Sym) (y0 : ℕ → Y) :
    Spec Dig Sym Y b s where
  fm := φ
  slots := slots
  data := data
  y0 := y0
  len := l * (g+1) + g
  rnd k := min (k / (g+1)) l
  win r := r * (g+1) + g
  win_lt k r e := by
    have a : r + 1 ≤ k / (g+1) := by omega
    have := (Nat.le_div_iff_mul_le g.succ_pos).1 a
    have d : (r * (g+1) + g) / (g+1) = r := by
      rw [add_comm, Nat.add_mul_div_right _ _ g.succ_pos, Nat.div_eq_of_lt g.lt_succ_self, zero_add]
    rw [add_one_mul, Nat.succ_eq_add_one] at this
    exact ⟨by omega, by rw [d]; omega⟩
/-- such a call is allowed when a counter tells the tries of a round apart -/
theorem Spec.grind_ok {Y : Type*} (S : Shape T0 s) (φ g : ℕ) (slots : ℕ → Fin s → Dig) (data : ℕ → Sym) (y0 : ℕ → Y)
    (h : ∀ k k', k / (g+1) = k' / (g+1) → (∀ a ≠ S.c0, slots k a = slots k' a) → data k = data k' → k = k') :
    (Spec.grind (b := b) φ (S.l φ) g slots data y0).OK S := by
  refine ⟨fun k => min_le_right _ _, fun k a k' c e => h k k' ?_⟩
  have q : ∀ k, k ≤ S.l φ * (g+1) + g → k / (g+1) ≤ S.l φ := fun k hk =>
    Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul g.succ_pos).2 (by rw [Nat.succ_mul, Nat.succ_eq_add_one]; omega))
  have := q k a
  have := q k' c
  simp only [Spec.grind] at e
  omega
structure Job (Dig Sym Y : Type*) (b s : ℕ) where
  sp : Spec Dig Sym Y b s
  j : ℕ
  k : ℕ
  sts : ℕ → Dig
structure SS (Dig Sym Y Non : Type*) (b s : ℕ) where
  h : List (Y × Option Non)
  cnt : ℕ
  m : Option (Job Dig Sym Y b s)

/-- data of the game -/
structure Game (Y Pt T0 Dig Sym C Non : Type*) [PartialOrder T0] (b s : ℕ) where
  S : Shape T0 s
  τ : Y → Dig
  kap : Y → C
  o : Call T0 Dig Sym b s → Y
  nn : Non → Dig
  n : ℕ
  nS : ℕ
  z0 : Pt
  w0 : Call T0 Dig Sym b s
  v0 : Non
  adv : List (Y × Option Non) → Pt ⊕ Spec Dig Sym Y b s
  adv_l : ∀ h sp, adv h = .inr sp → sp.OK S

namespace Game
variable (G : Game Y Pt T0 Dig Sym C Non b s)
def cell (J : Job Dig Sym Y b s) (r : ℕ) (i : Fin (b+1)) : Call T0 Dig Sym b s :=
  (G.S.rt J.sp.fm (J.sp.rnd r), i, Function.update (J.sp.slots r) G.S.c0 (J.sts (J.sp.rnd r)), J.sp.data r)
def at' (J : Job Dig Sym Y b s) (k : ℕ) : Call T0 Dig Sym b s :=
  G.cell J (k / (b+1)) ⟨k % (b+1), Nat.mod_lt _ b.succ_pos⟩
def Start (σ : SS Dig Sym Y Non b s) : Prop := σ.m = none ∧ (G.adv σ.h).isRight ∧ σ.cnt < G.nS
def cur (v : Non) (j : ℕ) (σ : SS Dig Sym Y Non b s) : Pt ⊕ Job Dig Sym Y b s :=
  match σ.m, G.adv σ.h with
  | some J, _ => .inr J
  | none, .inl z => .inl z
  | none, .inr sp => if σ.cnt < G.nS then .inr ⟨sp, j, 0, fun _ => G.nn v⟩ else .inl G.z0
/-- the value is uniform given its coins -/
def dens (x : Call T0 Dig Sym b s) (y0 : Y) : Y → ℝ := fun y =>
  if G.kap (G.o x + y) = G.kap y0 then 1 / P (fun y => G.kap y = G.kap y0) else 0
def nxt (J : Job Dig Sym Y b s) (y : Y) : Job Dig Sym Y b s :=
  ⟨J.sp, J.j, J.k + 1, if J.k % (b+1) = 0 ∧ J.sp.win (J.sp.rnd (J.k / (b+1))) = J.k / (b+1) then
    Function.update J.sts (J.sp.rnd (J.k / (b+1)) + 1) (G.τ (G.o (G.at' J J.k) + y)) else J.sts⟩
def om (ω : Fin G.n → Non) (j : ℕ) : Non := if h : j < G.n then ω ⟨j, h⟩ else G.v0
omit [AddCommGroup Y] in
theorem ppos (y0 : Y) : 0 < P (fun y => G.kap y = G.kap y0) := by
  have : Nonempty Y := ⟨y0⟩
  unfold P
  refine div_pos (Nat.cast_pos.2 (card_pos.2 ⟨y0, by simp⟩)) (by exact_mod_cast Fintype.card_pos)
theorem mean_dens (x y0) (E : Y → Prop) : (mean fun y => G.dens x y0 y * if E (G.o x + y) then 1 else 0)
    = P (fun y => G.kap y = G.kap y0 ∧ E y) / P (fun y => G.kap y = G.kap y0) := by
  rw [← P_equiv (Equiv.addLeft (G.o x)) fun y => G.kap y = G.kap y0 ∧ E y, P_eq_sum, mean, div_right_comm]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : G.kap (G.o x + y) = G.kap y0 <;> by_cases c : E (G.o x + y) <;> simp [dens, a, c]
def mach (ω : Fin G.n → Non) : Mach Y (Call T0 Dig Sym b s) Pt (SS Dig Sym Y Non b s) where
  init := ⟨[], 0, none⟩
  op j σ := (G.cur (G.om ω j) j σ).map id fun J => (G.at' J J.k, G.dens (G.at' J J.k) (J.sp.y0 J.k))
  upd j σ y := ⟨(y, if G.Start σ then some (G.om ω j) else none) :: σ.h, if G.Start σ then σ.cnt + 1 else σ.cnt,
    (G.cur (G.om ω j) j σ).getRight?.bind fun J =>
      if J.k + 1 < (J.sp.len + 1) * (b+1) then some (G.nxt J y) else none⟩
  w0 := G.w0
  nonneg j σ x h y := by
    cases e : G.cur (G.om ω j) j σ <;> rw [e] at h <;> cases h
    simp only [dens]; split_ifs
    · exact (one_div_pos.2 (G.ppos _)).le
    · exact le_rfl
  one j σ x h := by
    cases e : G.cur (G.om ω j) j σ <;> rw [e] at h <;> cases h
    have := fun x y0 => G.mean_dens x y0 fun _ => True
    simp only [if_true, mul_one, and_true] at this
    exact (this _ _).trans (div_self (G.ppos _).ne')

variable (Lc : Locator F Φ (Call T0 Dig Sym b s) Pt) (ω : Fin G.n → Non) (f : Φ →ₗ[F] Y)
abbrev R := (G.mach ω).run Lc G.n
def job (i : ℕ) : Pt ⊕ Job Dig Sym Y b s := G.cur (G.om ω i) i ((G.mach ω).st Lc f i)
def dg (x : Call T0 Dig Sym b s) : Dig := G.τ (G.o x + f (Lc.e x))
variable {G Lc ω f}
theorem of_prog {i} (h : ((G.R Lc ω).prog i f).isSome) : ∃ J, G.job Lc ω f i = .inr J := by
  cases e : G.job Lc ω f i with
  | inl z => unfold job at e; simp [Mach.run, mach] at h; erw [e] at h; cases h
  | inr J => exact ⟨J, rfl⟩
theorem of_job {i J} (e : G.job Lc ω f i = .inr J) :
    (G.R Lc ω).prog i f = some (Lc.e (G.at' J J.k), G.dens (G.at' J J.k) (J.sp.y0 J.k)) ∧
      (G.R Lc ω).pt i f = G.at' J J.k := by
  have : (G.mach ω).op i ((G.mach ω).st Lc f i) = .inr (G.at' J J.k, G.dens (G.at' J J.k) (J.sp.y0 J.k)) := by
    show (G.job Lc ω f i).map _ _ = _
    rw [e]; rfl
  simp [Mach.run, this]

structure Inv (G : Game Y Pt T0 Dig Sym C Non b s) (Lc : Locator F Φ (Call T0 Dig Sym b s) Pt) (ω f) (i : ℕ)
    (J : Job Dig Sym Y b s) : Prop where
  time : i = J.j + J.k
  lt : J.k < (J.sp.len + 1) * (b+1)
  sp : G.adv ((G.mach ω).st Lc f J.j).h = .inr J.sp
  start : G.Start ((G.mach ω).st Lc f J.j)
  non : J.sts 0 = G.nn (G.om ω J.j)
  past : ∀ k < J.k, ((G.R Lc ω).prog (J.j + k) f).isSome ∧ (G.R Lc ω).pt (J.j + k) f = G.at' J k
  link : ∀ r, J.sp.rnd (J.sp.win r) = r → J.sp.win r * (b+1) < J.k → J.sts (r+1) = G.dg Lc f (G.cell J (J.sp.win r) 0)

omit [Fintype Y] in
theorem cell_nxt (J : Job Dig Sym Y b s) (y) {r} (h : r ≤ J.k / (b+1)) (i) : G.cell (G.nxt J y) r i = G.cell J r i := by
  simp only [cell, nxt]; split_ifs with c
  · rw [Function.update_of_ne fun e => by have := (J.sp.win_lt _ _ e).1; omega]
  · rfl
omit [AddCommGroup Y] [Fintype Y] in
theorem at_mul (J : Job Dig Sym Y b s) (r) : G.at' J (r * (b+1)) = G.cell J r 0 := by
  simp [at']

theorem inv : ∀ i J, G.job Lc ω f i = .inr J → Inv G Lc ω f i J := by
  have new : ∀ i J, ((G.mach ω).st Lc f i).m = none → G.job Lc ω f i = .inr J → Inv G Lc ω f i J := by
    intro i J m e
    unfold job cur at e
    rw [m] at e
    cases a : G.adv ((G.mach ω).st Lc f i).h with
    | inl z => rw [a] at e; cases e
    | inr sp =>
      rw [a] at e
      simp only at e
      split_ifs at e with c
      cases e
      exact ⟨rfl, by positivity, a, ⟨m, by simp [a], c⟩, rfl, fun k h => absurd h (Nat.not_lt_zero _),
        fun r _ h => absurd h (Nat.not_lt_zero _)⟩
  intro i
  induction i with
  | zero => exact fun J => new 0 J rfl
  | succ i ih =>
    intro J e
    cases m : ((G.mach ω).st Lc f (i+1)).m with
    | none => exact new _ J m e
    | some J1 =>
      obtain rfl : J1 = J := by
        unfold job cur at e; rw [m] at e; exact Sum.inr.inj e
      obtain ⟨J0, a, c⟩ := Option.bind_eq_some_iff.1 m
      have e0 : G.job Lc ω f i = .inr J0 := Sum.getRight?_eq_some_iff.1 a
      split_ifs at c with lt
      have hp : (G.mach ω).pnt Lc i ((G.mach ω).st Lc f i) = Lc.cube (G.at' J0 J0.k) := by
        show ((G.job Lc ω f i).map _ _).elim _ _ = _
        rw [e0]; rfl
      rw [hp] at c
      cases c
      have I := ih J0 e0
      refine ⟨congrArg Nat.succ I.time, lt, I.sp, I.start, ?_, fun k hk => ?_, fun r hw hr => ?_⟩
      · simp only [nxt]; split_ifs
        · rw [Function.update_of_ne (Nat.succ_ne_zero _).symm]; exact I.non
        · exact I.non
      · have hk' : k ≤ J0.k := Nat.lt_succ_iff.1 hk
        rw [show ∀ y, G.at' (G.nxt J0 y) k = G.at' J0 k from fun y => cell_nxt _ _ (Nat.div_le_div_right hk') _]
        rcases hk'.eq_or_lt with rfl | h
        · show ((G.R Lc ω).prog (J0.j + J0.k) f).isSome ∧ (G.R Lc ω).pt (J0.j + J0.k) f = _
          rw [← I.time, (of_job e0).1, (of_job e0).2]; exact ⟨rfl, rfl⟩
        · exact I.past k h
      · replace hw : J0.sp.rnd (J0.sp.win r) = r := hw
        have hr' : J0.sp.win r * (b+1) ≤ J0.k := Nat.lt_succ_iff.1 hr
        have rd : J0.sp.win r ≤ J0.k / (b+1) := (Nat.le_div_iff_mul_le b.succ_pos).2 hr'
        rw [show (G.nxt J0 _).sp = J0.sp from rfl, cell_nxt _ _ rd]
        rcases hr'.eq_or_lt with h | h
        · simp only [nxt, ← h, Nat.mul_mod_left, Nat.mul_div_cancel _ b.succ_pos, hw, and_self, if_true,
            Function.update_self, at_mul]
          rfl
        · rw [← I.link r hw h]
          simp only [nxt]; split_ifs with z
          · refine Function.update_of_ne (fun e => ?_) _ _
            have := Nat.div_add_mod J0.k (b+1)
            rw [z.1, ← z.2, ← Nat.succ_injective e, mul_comm] at this; omega
          · rfl

theorem Inv.rl {i J} (I : Inv G Lc ω f i J) (k) : J.sp.rnd k ≤ G.S.l J.sp.fm := (G.adv_l _ _ I.sp).1 k
theorem Inv.rle {i J} (I : Inv G Lc ω f i J) {k} (h : k ≤ J.k) : k / (b+1) ≤ J.sp.len :=
  Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul b.succ_pos).2 (h.trans_lt I.lt))
omit [AddCommGroup Y] [Fintype Y] in
theorem hd_cell (J : Job Dig Sym Y b s) {r} (h : J.sp.rnd r ≤ G.S.l J.sp.fm) (i) : G.S.hd (G.cell J r i) = G.cell J r 0 := by
  have : G.S.kind (G.S.rt J.sp.fm (J.sp.rnd r)) ≠ .other := by rw [G.S.kind_rt h]; split_ifs <;> simp
  simp [Shape.hd, cell, this]
theorem cnt_eq (i) : ((range i).filter fun j => G.Start ((G.mach ω).st Lc f j)).card = ((G.mach ω).st Lc f i).cnt ∧
    ((G.mach ω).st Lc f i).cnt ≤ G.nS := by
  induction i with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ i ih =>
    have e : ((G.mach ω).st Lc f (i+1)).cnt = if G.Start ((G.mach ω).st Lc f i) then
      ((G.mach ω).st Lc f i).cnt + 1 else ((G.mach ω).st Lc f i).cnt := rfl
    rw [e, range_add_one, filter_insert]
    split_ifs with c
    · exact ⟨by rw [card_insert_of_notMem (by simp), ih.1], c.2.2⟩
    · exact ih
omit [AddCommGroup Y] [Fintype Y] in
theorem om_upd (j : Fin G.n) (v) {i} (h : i < j.1) : G.om (Function.update ω j v) i = G.om ω i := by
  unfold om; split_ifs
  · exact Function.update_of_ne (fun e => by rw [← e] at h; exact lt_irrefl _ h) _ _
  · rfl
theorem late (j : Fin G.n) (v) {i} (h : i ≤ j.1) :
    (G.mach (Function.update ω j v)).st Lc f i = (G.mach ω).st Lc f i ∧
      (G.mach (Function.update ω j v)).Q Lc f i = (G.mach ω).Q Lc f i :=
  (G.mach ω).congr Lc (G.mach (Function.update ω j v)) f rfl i (fun k hk => by simp only [mach, om_upd j v (hk.trans_le h)])
    fun k hk => by simp only [mach, om_upd j v (hk.trans_le h)]
theorem late_op (j : Fin G.n) (v) {i} (h : i < j.1) :
    (G.mach (Function.update ω j v)).op i ((G.mach (Function.update ω j v)).st Lc f i)
      = (G.mach ω).op i ((G.mach ω).st Lc f i) := by
  rw [(late j v h.le).1]; simp only [mach, om_upd j v h]

omit [AddCommGroup Y] [Fintype Y] in
theorem win_before (J : Job Dig Sym Y b s) {r} (h : J.sp.rnd (J.k / (b+1)) = r + 1) :
    J.sp.win r * (b+1) < J.k ∧ J.sp.rnd (J.sp.win r) = r := by
  obtain ⟨a, c⟩ := J.sp.win_lt _ _ h
  have := Nat.div_mul_le_self J.k (b+1)
  have := Nat.mul_le_mul_right (b+1) (Nat.succ_le_of_lt a)
  rw [Nat.succ_mul] at this
  exact ⟨by omega, c⟩

variable (G Lc)
/-- the game is a SimRunNonce -/
def sim : SimRunNonce Y Non Lc G.S.hd fun x y => G.τ (G.o x + y) where
  n := G.n
  T := G.n
  nS := G.nS
  R := G.R Lc
  R_n _ := rfl
  R_T _ := rfl
  start ω j f := G.Start ((G.mach ω).st Lc f j)
  start_meas ω j f g a h := by rw [((G.mach ω).meas Lc f g j h).1]; exact a
  start_card ω f := by
    refine le_trans (card_le_card_of_injOn Fin.val (fun j hj => ?_) Fin.val_injective.injOn)
      ((cnt_eq (G := G) (Lc := Lc) (ω := ω) (f := f) G.n).1.le.trans (cnt_eq G.n).2)
    simpa using hj
  late_Q ω j v i h := funext fun f => (late j v h).2
  late_prog ω j v i h := funext fun f => by simp only [Mach.run, late_op j v h]
  late_pt ω j v i h := funext fun f => by simp only [Mach.run, late_op j v h]; rfl
  late_start ω j v := funext fun f => by rw [(late j v le_rfl).1]
  hasN x := G.S.kind x.1 = .first
  sv x := x.2.2.1 G.S.c0
  nn := G.nn
  pred ω j f x := j.1 + (G.adv ((G.mach ω).st Lc f j).h).elim (fun _ => 0) (fun sp => sp.win (G.S.rnd x.1 - 1)) * (b+1)
  pred_meas ω j f g h := by rw [((G.mach ω).meas Lc f g j h).1]
  call ω i f hi h := by
    obtain ⟨J, e⟩ := of_prog (G := G) (Lc := Lc) h
    have I := inv i J e
    have tm := I.time
    have rl := I.rl (J.k / (b+1))
    have hj : J.j < G.n := by omega
    rw [(of_job e).2, at', hd_cell J rl]
    have kd : G.S.kind (G.cell J (J.k / (b+1)) 0).1 = _ := G.S.kind_rt rl
    have sv : (G.cell J (J.k / (b+1)) 0).2.2.1 G.S.c0 = J.sts (J.sp.rnd (J.k / (b+1))) := Function.update_self ..
    rw [kd, sv]
    refine ⟨⟨J.j, hj⟩, by simp only; omega, I.start, fun k h1 h2 => ?_, fun c => ?_, fun c => ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hk : k < J.k := by simp only at h2; omega
      refine ⟨(I.past k hk).1, fun x => ?_⟩
      have x := (I.past k hk).2.symm.trans x
      have x1 := congrArg (fun w : Call T0 Dig Sym b s => G.S.rnd w.1) x
      have x2 := congrArg (fun w : Call T0 Dig Sym b s => w.2.1.1) x
      have x3 := congrArg (fun w : Call T0 Dig Sym b s => w.2.2.2) x
      have x4 := fun a => congrArg (fun w : Call T0 Dig Sym b s => w.2.2.1 a) x
      simp only [at', cell, G.S.rnd_rt _ _ (I.rl _)] at x1 x2 x3 x4
      replace x1 := (G.adv_l _ _ I.sp).2 _ (I.rle hk.le) _ (I.rle le_rfl) x1
        (fun a n => by simpa only [Function.update_of_ne n] using x4 a) x3
      have := Nat.div_add_mod k (b+1)
      rw [x1, x2, Nat.div_add_mod] at this; omega
    · have z : J.sp.rnd (J.k / (b+1)) = 0 := by by_contra z; rw [if_neg z] at c; cases c
      rw [z, I.non, om, dif_pos hj]
    · have z : J.sp.rnd (J.k / (b+1)) ≠ 0 := fun z => c (if_pos z)
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero z
      obtain ⟨lt, hw⟩ := win_before J hr
      refine ⟨J.j + J.sp.win r * (b+1), ?_, by simp, by omega, ?_⟩
      · simp only [I.sp, Sum.elim_inr]
        show J.j + J.sp.win (G.S.rnd (G.S.rt _ _) - 1) * _ = _
        rw [G.S.rnd_rt _ _ rl, hr]; rfl
      · rw [(I.past _ lt).2, at_mul, hr, I.link r hw lt]; rfl

variable {Ix St Wit Cl N Sym' : Type*} [Fintype (Φ →ₗ[F] Y)] [Fintype T0] [Fintype Dig] [Fintype Sym]
  (O : IOPBlocks F Φ Y (T0 × Fin (b+1)) Sym' (Fin (b+1)) Ix St Wit Cl C Pt Lc.ev) (ht) (key : St → N → Dig) (which kids)
  (dat mute hm plain hp)

theorem simOK (ω) : (G.S.scheme Lc O ht G.τ G.o key which kids dat mute hm plain hp).SimOK (G.R Lc ω) where
  hf i f h := by
    obtain ⟨J, e⟩ := of_prog (G := G) (Lc := Lc) h
    have I := inv i J e
    show G.S.hd _ = _ ∨ G.S.hd _ ∈ _
    rw [(of_job e).2]
    by_cases z : J.k % (b+1) = 0
    · exact .inl (G.S.hd_of_zero (Fin.ext z))
    · have lt : J.k / (b+1) * (b+1) < J.k := by have := Nat.div_add_mod' J.k (b+1); omega
      rw [at', hd_cell J (I.rl _), ← at_mul, ← (I.past _ lt).2]
      refine .inr (LRun.loc_mono f (i := J.j + J.k / (b+1) * (b+1) + 1) (by have := I.time; omega) ?_)
      exact (LRun.loc_prog (I.past _ lt).1).ge (@mem_insert_self _ (_) _ _)
  rd f x := by
    rintro ⟨i, -, h, rfl⟩
    obtain ⟨J, e⟩ := of_prog (G := G) (Lc := Lc) h
    have rl := (inv i J e).rl (J.k / (b+1))
    show (G.S.fmt b Sym G.τ).Round (G.S.hd _)
    rw [(of_job e).2, at', hd_cell J rl]
    simp only [Fmt1.Round, Shape.fmt, cell, if_true, G.S.kind_rt rl]
    split_ifs <;> simp
  lk f x := by
    rintro ⟨i, hi, h, rfl⟩ k
    obtain ⟨J, e⟩ := of_prog (G := G) (Lc := Lc) h
    have I := inv i J e
    have rl := I.rl (J.k / (b+1))
    rw [(of_job e).2] at k ⊢
    have z : J.sp.rnd (J.k / (b+1)) ≠ 0 := fun z => by
      simp only [Shape.scheme, Shape.fmtD, Shape.fmt, at', cell, z, G.S.k0] at k
      split_ifs at k
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero z
    obtain ⟨lt, hw⟩ := win_before J hr
    rw [hr] at rl
    refine ⟨G.cell J (J.sp.win r) 0, ⟨J.j + J.sp.win r * (b+1), by have := I.time; omega, (I.past _ lt).1,
      (I.past _ lt).2.trans (at_mul J _)⟩, ?_, ?_⟩
    · simp [Shape.scheme, Shape.fmtD, Shape.fmt, at', cell, hr, hw, G.S.prev_rt _ _ rl]
    · have := I.link r hw lt
      simp only [Shape.scheme, Shape.fmtD, Shape.fmt, at']
      simp only [cell, hr, hw, if_true, G.S.chain _ r rl, Option.map_some, Function.update_self] at this ⊢
      rw [this]; rfl

omit [Fintype (Φ →ₗ[F] Y)] [Fintype T0] [Fintype Dig] [Fintype Sym] in
/-- a programmed digest is fresh -/
theorem nuFresh {η : ℝ} (hη : ∀ d r, P (fun y => G.kap y = r ∧ G.τ y = d) ≤ η * P (fun y => G.kap y = r)) (ω) :
    (G.R Lc ω).NuFresh Lc.e (fun x y => G.τ (G.o x + y)) η := fun i f p d h e => by
  obtain ⟨J, j⟩ := of_prog (G := G) (Lc := Lc) h
  have e1 : (G.R Lc ω).pφ i f = Lc.e (G.at' J J.k) := by simp [PRun.pφ, (of_job j).1]
  have e2 : (G.R Lc ω).pν i f = G.dens (G.at' J J.k) (J.sp.y0 J.k) := by simp [PRun.pν, (of_job j).1]
  obtain rfl : G.at' J J.k = p := Lc.e_inj (e1.symm.trans e)
  have := G.mean_dens (G.at' J J.k) (J.sp.y0 J.k) fun y => G.τ y = d
  rw [← e2] at this
  exact this.le.trans ((div_le_iff₀ (G.ppos _)).2 (hη d _))

/-- **For a concrete format and a concrete adversary-with-simulator.** -/
theorem cell_pcd_extraction [Fintype Non] [Nonempty Non] (hk : O.kap = G.kap) {η : ℝ} (hB : G.n ≤ Lc.B)
    (hB1 : O.u + 1 ≤ Lc.B') (hB2 : O.u' ≤ Lc.B') (h0 : 0 ≤ η) (hδ : 0 ≤ O.δ)
    (hη : ∀ d r, P (fun y => G.kap y = r ∧ G.τ y = d) ≤ η * P (fun y => G.kap y = r))
    (hN : ∀ d, P (fun v => G.nn v = d) ≤ η) :
    (G.sim Lc).Pr (fun ω f => ¬ (G.S.scheme Lc O ht G.τ G.o key which kids dat mute hm plain hp).Good (G.R Lc ω) f) ≤
      G.n * O.ε + (G.n.choose 2 + G.n * O.u' + G.nS * G.n * (O.u + 2)) * η + G.n * O.δ :=
  (G.S.scheme Lc O ht G.τ G.o key which kids dat mute hm plain hp).cell_pcd_extraction (G.sim Lc) hB hB1 hB2 h0
    (fun d r => by have := hη d r; rw [← hk] at this; exact this) hδ hN (G.nuFresh Lc hη)
    (G.simOK Lc O ht key which kids dat mute hm plain hp)
end Game

/-- **Individual model, d ≥ 3, oneCurveIop, typed format, programmed cells: closed statement.** The
hypotheses left are the oracle-free IOP X and the masses of coins, digests and nonces. -/
theorem ld_cell_pcd_extraction {K σ J N Cn Ix St Wit Nm : Type*} [Field K] [Fintype K] [Fintype J] [Fintype N]
    [Fintype Cn] [Fintype σ] [Fintype T0] [Fintype Dig] [Fintype Sym] [Inhabited Wit] [Fintype Non]
    [Nonempty Non] {d : ℕ} [Fintype (Dual K (MvPolynomial.restrictDegree σ K d) →ₗ[K] (J → K))]
    (G : Game (J → K) (σ → K) T0 Dig Sym C Non b s) (ho : G.o = 0)
    (bits : Call T0 Dig Sym b s → σ → Bool) (hb : Function.Injective bits) (hd : 3 ≤ d)
    (t1 h1) (L L' : ℕ) (lamW hL lamP hL') (k0 : (Fin (b+1) → C) → Cn) (k1 c0) {g : Gate1 K J N Cn}
    (rows : Wit → Rows1 σ g) (Ts hT) (X : ProxBlocks _ Ix St) (μ ε0 m0 m1 hε) (key : St → Nm → Dig) (which kids)
    (hk : X.kap = G.kap) {η : ℝ} (h0 : 0 ≤ η)
    (hη : ∀ d r, P (fun y => G.kap y = r ∧ G.τ y = d) ≤ η * P (fun y => G.kap y = r))
    (hN : ∀ d, P (fun v => G.nn v = d) ≤ η) :
    let u := L * (Fintype.card σ * d * g.e + 1)
    (G.sim (locIndiv bits hb hd G.n (u + 1))).Pr (fun ω f => ¬ (ldPCD G.S bits hb hd G.n (u + 1) t1 h1 L L' lamW
        hL lamP hL' k0 k1 c0 rows Ts hT X μ ε0 m0 m1 hε G.τ key which kids).Good (G.R _ ω) f) ≤
      G.n * max ε0 (max (L * (g.N0 * μ)) (L * L' * ((Fintype.card σ * d * g.e : ℕ) * μ))) +
        (G.n.choose 2 + G.n * (u : ℕ) + G.nS * G.n * ((u : ℕ) + 2)) * η +
        G.n * (1 / (Fintype.card K : ℝ) ^ Fintype.card J) := by
  intro u
  obtain ⟨S, τ, kap, o, nn, n, nS, z0, w0, v0, adv, al⟩ := G
  cases ho
  exact Game.cell_pcd_extraction ⟨S, τ, kap, 0, nn, n, nS, z0, w0, v0, adv, al⟩ (locIndiv bits hb hd n (u + 1)) _
    (fun t (e : t = (t1, 0)) => e ▸ h1) key which kids _ _ (fun _ _ _ _ _ _ h => h.elim) _ False.elim hk le_rfl le_rfl (Nat.le_succ _) h0 (by show (0:ℝ) ≤ 1 / _; positivity) hη hN

end
end LowDegreeOracle
#print axioms LowDegreeOracle.ld_cell_pcd_extraction
#print axioms LowDegreeOracle.Mach.run
#print axioms LowDegreeOracle.Game.sim
#print axioms LowDegreeOracle.Game.simOK
#print axioms LowDegreeOracle.Game.cell_pcd_extraction
