import Graupel.Keygen.Links.Witness.Orders
import Graupel.Keygen.Whole.Witness.Claims
/-! # The seats and the messages along a run of the relay, and their sums -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole
open Whole.Relay (Path plain uploaders mem_uploaders)
open _root_.Graupel.Keygen.Links.Control (total sums)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi

/-- A key store, the threshold, what rounds 0 to 22 left, the engine's values, the draws of the uploaders and the public values. -/
structure Walk (Λ : Tools) extends Store Λ where
  (T : ℕ) (name : Λ.Name) (past : List Λ.Past) (held : Party → Held) (d : Whole.Drawn) (f : Party → Draw) (P : Whole.Public)
variable {Λ : Tools}
/-- The history on which the uploaders deal. -/
def dealtOn (T N : ℕ) (name : Λ.Name) (past : List Λ.Past) (d : Whole.Drawn) (f : Party → Draw) (ω : Coin) : Λ.Hist :=
  (name, .inr (.opened (fun c => d.value c - (∑ i ∈ uploaders T N ∅, (f i).own) c) ω) :: past.map .inl)
namespace Walk
variable (W : Walk Λ)
def dealt : Λ.Hist := dealtOn W.T W.N W.name W.past W.d W.f (W.P.coin 0)
def streams (i : Party) : Party → Point := pick (· ∈ follows W.T W.N i) fun j => (W.str i j (i, j, .point W.name W.dealt)).2.1
def path : Path := plain W.d W.f W.streams 0 W.P 0 fun _ J => J
def view : ℕ → View := W.path.view W.T W.N ∅
def deal (i : Party) : Party → Point := through W.T W.N i (W.f i).dealt (W.streams i)
def sealing (i : Party) : Party → Point := if i.val < W.T then pick (fun j => Peer W.N i j ∧ j ∉ follows W.T W.N i) fun j =>
  W.deal i j + (W.str i j (i, j, .encrypt W.name W.dealt)).2.1 else 0
/-- The common parts of the replies to rounds 23 to 29. -/
def early : ℕ → Part
  | 23 => .opened (W.path.came W.T W.N ∅) (W.P.coin 0)
  | 24 => .sums (W.path.rows W.T W.N ∅).1 ((W.path.rows W.T W.N ∅).2 + 0)
  | 25 => .coin (W.P.coin 1)
  | 26 => .lengths (∑ i ∈ uploaders W.T W.N ∅, (W.f i).projected W.P.bits) (fun r => W.path.truth (W.view 26) (.second r))
      fun r => W.path.truth (W.view 26) (.third r)
  | 27 => .coin (W.P.coin 2)
  | 28 => .digits fun d => W.path.truth (W.view 28) (.digit d)
  | _ => .lists (W.P.coin 3) (W.path.listed W.T W.N ∅)
def grown (p : ℕ → Part) : ℕ → List (Λ.Past ⊕ Part) | 0 => W.past.map .inl | k + 1 => .inr (p (23 + k)) :: grown p k
/-- The seat of party j after it has sent in round ι, but for the commitments. -/
def bare (ι : ℕ) (j : Party) : Seat Λ :=
  { Seat.blank (Λ := Λ) j with
    round := ι, held := W.held j, hist := (W.name, W.grown W.early (ι - 23)), view := W.view ι
    dealt := if ι < 24 then (default, []) else W.dealt
    draw := if j.val < W.T then if ι < 24 then { W.f j with e := 0 } else W.f j else ⟨0, 0, 0, 0, 0, 0, 0⟩
    sealed := if ι < 25 then 0 else fun k => W.sealing k j
    points := if ι < 24 then 0 else if ι < 29 then if j.val < W.T then W.deal j j else 0 else W.path.point W.T W.N ∅ j + 0 }
def vowOf (j : Party) : Vow × Digest := W.vowed W.T (W.bare 30 j)
def vows (j : Party) : Vow := if j.val < W.N then (W.vowOf j).1 else 0
def openings (j : Party) : Digest := if j.val < W.N then (W.vowOf j).2 else 0
def part (ι : ℕ) : Part := if ι = 30 then .vows W.vows else if ι = 31 then .openings W.openings else W.early ι
def seat (ι : ℕ) (j : Party) : Seat Λ :=
  { W.bare ι j with
    hist := (W.name, W.grown W.part (ι - 23)), vow := if ι < 30 then 0 else (W.vowOf j).1
    opening := if ι < 31 then 0 else (W.vowOf j).2, vows := if ι < 31 then 0 else W.vows }
def spoken (ι : ℕ) (j : Party) : Message := let s := W.seat ι j
  match ι with
  | 24 => { rows := if j.val < W.T then (W.f j).rows W.P.table else 0, sealed := W.sealing j }
  | 26 => { padded := W.padded W.T s 26, shown := if j.val < W.T then (W.f j).projected W.P.bits else 0 }
  | 28 => { padded := W.padded W.T s 28, tags := W.tags s .weights }
  | 29 => { padded := W.padded W.T s 29, list := s.view.list s.points }
  | 30 => { vow := s.vow, tags := W.tags s (.vow s.vow) }
  | 31 => { opening := s.opening, tags := W.tags s (.opening s.opening) }
  | 32 => { tags := W.tags s (.stored s.group) }
  | _ => { padded := W.padded W.T s ι }
/-- The messages of round ι, and what is known of each party after it. -/
def said (ι : ℕ) (j : Party) : Message := if j.val < W.N then W.spoken ι j else {}
def spot (ι : ℕ) (j : Party) : Spot Λ :=
  ⟨W.seat ι j, if ι < 30 then none else some (W.vowOf j), if ι = 32 then some (W.secrets W.T (W.seat 32 j)) else none⟩
/-- The parties at round 22. -/
def start (j : Party) : Spot Λ := ⟨{ Seat.blank j with held := W.held j, round := 22 }, none, none⟩
/-- The fixed answers give the draws and the public values, and the rows add up to the engine's values. -/
structure Tied : Prop where
  (pos : 0 < W.T) (room : W.T ≤ W.N) (most : W.N ≤ 128) (fair : W.Fair) (rows : ∑ j with j.val < W.N, W.held j = W.d.whole)
  (masks : ∀ i : Party, i.val < W.T → masks (W.coins (.masks W.name i)).1 = { W.f i with e := 0 })
  (errors : ∀ i : Party, i.val < W.T → errors (W.coins (.errors W.name i W.dealt)).2.1 = (W.f i).e)
  (gives : Whole.Relay.Gives W.shown W.P) (coins : W.P.coin = W.d.coin)
end Walk

/-! ## Zero-shares cancel, and relayed tags pass -/
theorem pair_sum {ι M : Type} [Fintype ι] [AddCommGroup M] (t : ι → ι → M) (h : ∀ i j, t i j + t j i = 0) (d : ∀ i, t i i = 0) :
    ∑ i, ∑ j, t i j = 0 := (Fintype.sum_prod_type' t).symm.trans (sum_ninvolution Prod.swap (fun p => h p.1 p.2)
  (fun p n e => n ((congrArg (t p.1) (congrArg Prod.fst e)).trans (d _))) (fun _ => mem_univ _) Prod.swap_swap)
theorem signed_sum {M : Type} [AddCommGroup M] (N : ℕ) (y : Party → Party → M) (same : ∀ i j : Party, i.val < N → j.val < N → y i j = y j i) :
    ∑ i with i.val < N, ∑ j, (if i < j then pick (Peer N i) (y i) j else -pick (Peer N i) (y i) j) = 0 := by
  let t (i j : Party) : M := if i.val < N then if i < j then pick (Peer N i) (y i) j else -pick (Peer N i) (y i) j else 0
  have off {i j : Party} (c : ¬ (i.val < N ∧ Peer N i j)) : t i j = 0 := by
    by_cases l : i.val < N
    · simp only [t, pick_neg fun p : Peer N i j => c ⟨l, p⟩, neg_zero, ite_self]
    · exact if_neg l
  refine Eq.trans ?_ (pair_sum t (fun i j => ?_) fun i => off fun c => c.2.2 rfl)
  · simp only [sum_filter, t, sum_ite_irrel, sum_const_zero]
  by_cases c : i.val < N ∧ Peer N i j
  · simp only [t, if_pos c.1, if_pos c.2.1, pick_pos c.2, pick_pos (c := Peer N j) ⟨c.1, c.2.2.symm⟩, same j i c.2.1 c.1]
    rcases lt_or_gt_of_ne c.2.2 with l | l
    · rw [if_neg l.not_gt, if_pos l, neg_add_cancel]
    · rw [if_pos l, if_neg l.not_gt, add_neg_cancel]
  · rw [off c, off fun e => c ⟨e.2.1, e.1, e.2.2.symm⟩, add_zero]
theorem Store.zero_sum {K : Store Λ} (fair : K.Fair) (ι h) : ∑ i with i.val < K.N, K.zero i ι h = 0 :=
  signed_sum K.N (fun i j => (K.str i j (min i j, max i j, .pad ι h)).1) fun i j a b => by rw [fair i j a b, min_comm, max_comm]
theorem Store.tagged {K : Store Λ} (fair : K.Fair) {s : Seat Λ} (hs : s.me.val < K.N) (S : Party → Seat Λ) {e : Party → Echoed} {t : Party → Key}
    (h : ∀ k, k.val < K.N → (S k).me = k ∧ (S k).hist = s.hist ∧ t k = K.tags (S k) (e k) s.me) : K.Tagged s e t := fun k p => .inr <| by
  obtain ⟨me, hist, e⟩ := h k p.1
  rw [e, Store.tags, me, hist, pick_pos (c := Peer K.N k) ⟨hs, p.2.symm⟩, fair k _ p.1 hs]
def usedHom (ι : ℕ) : Padded →+ Padded := .mk' (used ι) fun x y => by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun φ => ?_) (add_zero 0).symm))
  · exact (if_congr .rfl rfl (add_zero 0).symm).trans (apply_ite₂ (· + ·) ..).symm
  · exact (if_congr .rfl rfl (add_zero 0).symm).trans (apply_ite₂ (· + ·) ..).symm
  · cases φ
    exacts [(add_zero 0).symm, (if_congr .rfl rfl (add_zero 0).symm).trans (apply_ite₂ (· + ·) ..).symm,
      (if_congr .rfl rfl (add_zero 0).symm).trans (apply_ite₂ (· + ·) ..).symm,
      (if_congr .rfl rfl (add_zero 0).symm).trans (apply_ite₂ (· + ·) ..).symm]
theorem used_forms (v : View) (h own) : let y (ι φ) := (used ι (v.share h own 1 ι)).2.2.1 φ = v.form φ (h.1 + v.shift) 1
    (∀ r, y 26 (.second r)) ∧ (∀ r, y 26 (.third r)) ∧ ∀ d, y 28 (.digit d) := by
  have e (x : Padded) : let y (ι φ) := (used ι x).2.2.1 φ = x.2.2.1 φ
      (∀ r, y 26 (.second r)) ∧ (∀ r, y 26 (.third r)) ∧ ∀ d, y 28 (.digit d) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun r => ((e _).1 r).trans ?_, fun r => ((e _).2.1 r).trans ?_, fun r => ((e _).2.2 r).trans ?_⟩ <;>
    simp only [View.share, one_smul]

namespace Walk
variable {W : Walk Λ} (h : W.Tied)
theorem listed_eq (j : Party) : W.path.listed W.T W.N ∅ j =
    if j.val < W.N then (W.view 29).list (W.path.point W.T W.N ∅ j + 0) else 0 := by
  unfold Path.listed
  dsimp only
  rw [if_neg (notMem_empty j)]; rfl
theorem share_eq (ι j n) : (W.seat ι j).share W.T n =
    (W.view ι).share (W.held j) (if j.val < W.T then (W.f j).own else 0) (if j = 0 then 1 else 0) n := by
  refine congrArg ((W.view ι).share (W.held j) · _ n) (if_ctx_congr .rfl (fun c => ?_) fun _ => rfl)
  show Draw.own (if j.val < W.T then _ else _) = _
  rw [if_pos c]
  split_ifs <;> rfl
include h
theorem fit : Whole.Relay.Fit W.T W.N ∅ := ⟨h.room, h.most, h.pos, nofun⟩
theorem up {j : Party} : j ∈ uploaders W.T W.N ∅ ↔ j.val < W.T :=
  mem_uploaders.trans ⟨And.right, fun c => ⟨mem_all.2 (c.trans_le h.room), c⟩⟩
theorem sum_up {M : Type} [AddCommMonoid M] (a : Party → M) : ∑ j, (if j.val < W.T then a j else 0) = ∑ j ∈ uploaders W.T W.N ∅, a j := by
  simp only [← up h, sum_ite_mem, univ_inter]
theorem narrow {M : Type} [Zero M] (j : Party) (a : M) :
    (if j.val < W.N then if j.val < W.T then a else 0 else 0) = if j.val < W.T then a else 0 := by
  by_cases c : j.val < W.T
  · rw [if_pos (c.trans_le h.room)]
  · rw [if_neg c, ite_self]
theorem share_sum (ι n) : ∑ j with j.val < W.N, (W.seat ι j).share W.T n = (W.view ι).share W.d.whole (W.path.own W.T W.N ∅) 1 n := by
  have e : ∑ j with j.val < W.N, (W.held j, if j.val < W.T then (W.f j).own else 0, if j = 0 then (1 : Moulin.Fp) else 0) =
      (W.d.whole, W.path.own W.T W.N ∅, 1) := by
    simp only [← prod_mk_sum, h.rows, sum_ite_eq', mem_filter, mem_univ, true_and]
    rw [if_pos (show (0 : Party).val < W.N from h.pos.trans_le h.room), sum_filter, sum_congr rfl fun j _ => narrow h j _, sum_up h]; rfl
  have := congrArg (Whole.Relay.Path.shareHom (W.view ι) n) e
  rw [map_sum] at this
  exact (sum_congr rfl fun j _ => share_eq ι j n).trans this
theorem total_eq {ι} (e : ∀ j, (W.spoken ι j).padded = W.padded W.T (W.seat ι j) ι) :
    total (W.said ι) = used ι ((W.view ι).share W.d.whole (W.path.own W.T W.N ∅) 1 ι) := by
  have zero : ∑ j with j.val < W.N, (if W.pads then W.zero j ι (W.name, W.grown W.part (ι - 23)) else 0) = 0 := by
    split_ifs
    exacts [Store.zero_sum h.fair .., sum_const_zero]
  rw [← add_zero (View.share ..), ← zero, ← share_sum h, ← sum_add_distrib]
  refine Eq.trans ?_ (map_sum (usedHom ι) ..).symm
  rw [sum_filter]
  exact sum_congr rfl fun j _ => (apply_ite Message.padded ..).trans (if_congr .rfl (e j) rfl)
/-- The relay returns the parts of the run. -/
theorem sums_eq {ι} (low : 23 ≤ ι) (high : ι ≤ 31) : sums ι (W.said ι) = W.part ι := by
  have field {M : Type} [AddCommMonoid M] (π : Message → M) (a : Party → M) (ι) (z : π {} = 0)
      (e : ∀ j, π (W.spoken ι j) = if j.val < W.T then a j else 0) : ∑ j, π (W.said ι j) = ∑ j ∈ uploaders W.T W.N ∅, a j := by
    rw [← sum_up h]
    exact sum_congr rfl fun j _ => (apply_ite π ..).trans ((if_congr .rfl (e j) z).trans (narrow h j _))
  have coin (m) : sums 25 m = .coin (total m).2.1 ∧ sums 27 m = .coin (total m).2.1 := ⟨rfl, rfl⟩
  interval_cases ι
  · exact (congrArg (fun x : Padded => Part.opened x.1 x.2.1) (total_eq h fun _ => rfl)).trans (congrArg (Part.opened _ <| · 0) h.coins.symm)
  · have := field Message.rows (fun j => (W.f j).rows W.P.table) 24 rfl fun _ => rfl
    exact congrArg₂ Part.sums (Prod.fst_sum.symm.trans (congrArg Prod.fst this))
      ((Prod.snd_sum.symm.trans (congrArg Prod.snd this)).trans (add_zero _).symm)
  · rw [(coin _).1, total_eq h fun _ => rfl]; exact congrArg Part.coin (congrFun h.coins.symm 1)
  · rw [sums, total_eq h fun _ => rfl, field Message.shown (fun j => (W.f j).projected W.P.bits) 26 rfl fun _ => rfl]
    exact congrArg₂ (Part.lengths _) (funext (used_forms ..).1) (funext (used_forms ..).2.1)
  · rw [(coin _).2, total_eq h fun _ => rfl]; exact congrArg Part.coin (congrFun h.coins.symm 2)
  · rw [sums, total_eq h fun _ => rfl]
    exact congrArg Part.digits (funext (used_forms ..).2.2)
  · refine congrArg₂ Part.lists ((congrArg (·.2.1) (total_eq h fun _ => rfl)).trans (congrFun h.coins.symm 3)) (funext fun j => ?_)
    exact (apply_ite Message.list ..).trans (listed_eq j).symm
  · exact congrArg Part.vows (funext fun j => apply_ite Message.vow ..)
  · exact congrArg Part.openings (funext fun j => apply_ite Message.opening ..)
omit h in
theorem cut_eq {ι} (low : 23 ≤ ι) (high : ι ≤ 31) : (W.part ι).cut W.N = W.part ι := by
  have twice {M : Type} [Zero M] (j : Party) (a : M) :
      (if j.val < W.N then if j.val < W.N then a else 0 else 0) = if j.val < W.N then a else 0 := by split_ifs <;> rfl
  interval_cases ι
  iterate 6 rfl
  · refine congrArg (Part.lists _) (funext fun j => ?_)
    have e := listed_eq (W := W) j
    exact (if_congr .rfl e rfl).trans ((twice j _).trans e.symm)
  · exact congrArg Part.vows (funext fun j => twice j _)
  · exact congrArg Part.openings (funext fun j => twice j _)
end Walk
end Graupel.Keygen.Links.Relay
