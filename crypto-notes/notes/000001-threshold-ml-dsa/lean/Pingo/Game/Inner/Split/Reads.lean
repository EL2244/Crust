import Pingo.Game.Inner.Split.Rules

/-! # Pingo: a call of the true game reads only cells under its layout, and keeps the tapes -/
noncomputable section
namespace Pingo.Game.Splitting
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {T : Tapes Γ} {l : Ledger Γ} {α : Type}

/-- The state with other tapes. -/
def _root_.Pingo.Game.Truth.on (s : Truth Γ) (T : Tapes Γ) : Truth Γ := { s with tapes := T }
/-- The answer, and the state with other tapes. -/
def retape (T : Tapes Γ) (r : α × Truth Γ) : α × Truth Γ := (r.1, r.2.on T)
theorem covering_on (ct j i) (s : Truth Γ) : covering ct j i (s.on T) = retape T <$> covering ct j i s := by
  show (s.cover ct j i).elim _ _ = _
  unfold covering; cases s.cover ct j i
  · simp only [Option.elim, Functor.map_map]; rfl
  · rfl
theorem foldlM_map {β ι : Type} (φ : β → β) (f : β → ι → Common.P β) (h : ∀ r p, f (φ r) p = φ <$> f r p) (u : List ι) (r : β) :
    u.foldlM f (φ r) = φ <$> u.foldlM f r := by
  induction u generalizing r with
  | nil => rfl
  | cons p u ih => simp only [List.foldlM_cons, h, map_bind, bind_map_left, ih]

variable (key : KeyOnly.Public) (part : Parts Γ) (s : Truth Γ)
/-- The call gives the same on the tapes `T`. -/
def Blind (C : Finset (Party Γ)) (l : Ledger Γ) (T : Tapes Γ) (x : Inner Γ) : Prop :=
  truth C key part l x (s.on T) = retape T <$> truth C key part l x s
variable {key part s}
/-- The tapes agree on the cells under the layout of the call. -/
abbrev Fits (l : Ledger Γ) (x : Inner Γ) (T T' : Tapes Γ) : Prop := ∀ L, layoutFor l x = some L → Agree l L T T'

theorem blind_coins {pid} (u : Fits l (.coins pid) s.tapes T) : Blind key part s C l T (.coins pid) := by
  simp only [Blind, truth, map_pure, retape]
  cases e : l.layout pid with
  | none => simp only [Option.elim]
  | some L =>
    have h b k j n U : T (L.group U) (.bit pid b k j n) = s.tapes (L.group U) (.bit pid b k j n) :=
      (u L e _ (.bit pid b k j n) e).symm
    have : Ideal.coins ⟨T, s.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid L =
        Ideal.coins ⟨s.tapes, s.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid L := by
      funext b k; simp only [Ideal.coins, h]
    simp only [Option.elim, Truth.on, this]
theorem blind_kappa {pid n j} (u : Fits l (.kappa pid n j) s.tapes T) : Blind key part s C l T (.kappa pid n j) := by
  simp only [Blind, truth, map_pure, retape]
  cases e : l.layout pid with
  | none => simp only [Option.elim]
  | some L =>
    have h t := (u L e).pieces (x := .kappa pid n (L.S j) t) e
    simp only [Option.elim, h, Truth.on]
theorem blind_point {lst j} (u : Fits l (.point lst j) s.tapes T) : Blind key part s C l T (.point lst j) := by
  simp only [Blind, truth, map_pure, retape]
  cases e : (l.listed lst).bind l.layout with
  | none => rfl
  | some L =>
    have h := (u L e).cells (c := .elem (.toss lst)) e
    simp only [Option.elim, h]; rfl
theorem blind_tryTurn {lst a} (u : Fits l (.tryTurn lst a) s.tapes T) : Blind key part s C l T (.tryTurn lst a) := by
  simp only [Blind, truth, map_pure, retape]
  have h : (∃ L ∈ (l.listed lst).bind l.layout, a = Seeds.coeffs Γ.places (cellsAt s.tapes L (.elem (.toss lst)))) ↔
      ∃ L ∈ (l.listed lst).bind l.layout, a = Seeds.coeffs Γ.places (cellsAt T L (.elem (.toss lst))) :=
    exists_congr fun L => and_congr_right fun e => by rw [(u L e).cells (c := .elem (.toss lst)) e]
  rw [h]; rfl
theorem blind_gate {ct j i} (u : Fits l (.gate ct j i) s.tapes T) : Blind key part s C l T (.gate ct j i) := by
  simp only [Blind, truth]
  cases e : l.place ct with
  | none => rfl
  | some y =>
    obtain ⟨pid, b, L⟩ := y
    have e' : (l.place ct).map (·.2.2) = some L := by rw [e]; rfl
    simp only [Option.elim, covering_on, Functor.map_map, u L e' _ (.gate ct (L.S j) (L.S i)) e']; rfl
theorem blind_tryGate {ct j i g} (u : Fits l (.tryGate ct j i g) s.tapes T) : Blind key part s C l T (.tryGate ct j i g) := by
  simp only [Blind, truth, map_pure, retape]
  cases e : l.place ct with
  | none => simp only [Option.not_mem_none, false_and, exists_false]; rfl
  | some y =>
    have e' : (l.place ct).map (·.2.2) = some y.2.2 := by rw [e]; rfl
    rw [u _ e' _ (.gate ct j i) e']; rfl
theorem blind_reply {ct j x} : Blind key part s C l T (.reply ct j x) := by
  simp only [Blind, truth]
  cases l.place ct with
  | none => rfl
  | some y =>
    obtain ⟨pid, b, L⟩ := y
    refine foldlM_map (retape T) _ (fun r p => ?_) _ (s.sd pid b j + x, s)
    split_ifs
    · simp only [retape, covering_on, Functor.map_map]
    · rfl
theorem blind_cells {pid b k j w} : Blind key part s C l T (.cells pid b k j w) := by
  simp only [Blind, truth, Truth.on]
  cases (l.layout pid).bind fun L => (s.att pid b k j).map (L, ·) with
  | none => rfl
  | some y => simp only [Option.elim, map_bind, map_pure]; rfl
theorem blind_opens {ct j last} : Blind key part s C l T (.opens ct j last) := by
  simp only [Blind, truth, Truth.on]
  cases l.place ct with
  | none => rfl
  | some y => cases last with
    | none => rfl
    | some z => simp only [Option.elim, map_bind, map_pure]; rfl
theorem blind_score {pid b k j c} (u : Fits l (.score pid b k j c) s.tapes T) : Blind key part s C l T (.score pid b k j c) := by
  simp only [Blind, truth, Truth.on]
  cases e : l.layout pid with
  | none => rfl
  | some L => cases s.att pid b k j with
    | none => rfl
    | some a => simp only [Option.elim, Option.bind, Option.map, map_bind, map_pure, (u L e).bits e]; rfl
theorem blind_prove {ct k j} (u : Fits l (.prove ct k j) s.tapes T) : Blind key part s C l T (.prove ct k j) := by
  simp only [Blind, truth, Truth.on]
  cases e : l.place ct with
  | none => simp only [Option.bind, Option.elim, map_pure]; rfl
  | some y =>
    have h := (u y.2.2 (show (l.place ct).map _ = _ by rw [e]; rfl)).masks e rfl (n := ⟨y.1, y.2.1, y.2.2.S j, ct, k, 0⟩) rfl rfl j
    obtain ⟨pid, b, L⟩ := y
    rcases e1 : s.att pid b k j with _ | a <;> rcases e2 : l.twist pid b k j with _ | w <;> rcases e3 : l.scored pid b k j with _ | c <;>
      simp only [Option.bind_some, Option.bind_eq_bind, e1, e2, e3, Option.bind_none, Option.elim_none, map_pure, Option.pure_def,
        Option.elim_some, map_bind, retape, Truth.on, ← h]
    refine bind_congr fun ϱ => congrArg pure ?_
    cases Squares.Secrets.entries _ _ _ with
    | none => rfl
    | some val => simp only [Option.elim_some]; split_ifs <;> rfl
theorem blind_weights {ct j w} (u : Fits l (.weights ct j w) s.tapes T) : Blind key part s C l T (.weights ct j w) := by
  simp only [Blind, truth, Truth.on, map_pure]
  cases e : l.place ct with
  | none => simp only [Option.bind, Option.elim, retape, Truth.on]
  | some y =>
    have h k := (u y.2.2 (show (l.place ct).map _ = _ by rw [e]; rfl)).foldMask e rfl k j
    rcases e1 : l.proved ct j with _ | a <;> rcases e2 : s.vals ct j with _ | w <;>
      simp only [Option.bind_some, Option.bind_eq_bind, Option.bind_none, Option.elim_none, Option.pure_def,
        Option.elim_some, retape, Truth.on, ← h]
theorem blind_coin {ct j x} (u : Fits l (.coin ct j x) s.tapes T) : Blind key part s C l T (.coin ct j x) := by
  simp only [Blind, truth, Truth.on, map_pure]
  cases e : l.place ct with
  | none => simp only [Option.bind, Option.elim, retape, Truth.on]
  | some y =>
    have h k := (u y.2.2 (show (l.place ct).map _ = _ by rw [e]; rfl)).foldMask e rfl k j
    rcases e1 : l.proved ct j with _ | a <;>
      simp only [Option.bind_some, Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, retape, Truth.on, ← h]
/-- Under a view, the layout of its content, and the points of its items. -/
theorem viewed (n : Named l) {vw x y} (e : l.scene vw = some x) (e' : l.place x.ct = some y) {T'}
    (u : ∀ L, ((l.scene vw).bind (l.place ·.ct)).map (·.2.2) = some L → Agree l L T' T) :
    ((l.scene vw).bind (l.place ·.ct)).map (·.2.2) = some y.2.2 ∧ Agree l y.2.2 T' T ∧
      ∀ p, (x.item p).pointAt T' y.2.2 = (x.item p).pointAt T y.2.2 := by
  have h : ((l.scene vw).bind (l.place ·.ct)).map (·.2.2) = some y.2.2 := by rw [e, Option.bind_some, e']; rfl
  obtain ⟨z, hz, hp⟩ := n vw x e
  cases hz.symm.trans e'
  exact ⟨h, u _ h, fun p => (u _ h).pointAt e' rfl (hp p).1 (hp p).2⟩
theorem blind_part (n : Named l) {vw j p} (u : Fits l (.part vw j p) s.tapes T) : Blind key part s C l T (.part vw j p) := by
  simp only [Blind, truth, Truth.on, map_pure, retape]
  rcases e : l.scene vw with _ | x
  · simp only [Option.bind_none, Option.elim_none]
  rcases e' : l.place x.ct with _ | y
  · simp only [Option.bind_some, e', Option.map_none, Option.elim_none]
  obtain ⟨h, a, q⟩ := viewed n e e' u
  simp only [Option.bind_some, e', Option.map_some, Option.elim_some, Scene.partAt, q, fun i => a.cells (c := .elem (.key vw i)) h,
    fun i => a.cells (c := .elem (.blind vw i)) h, fun i => a.pairs (c := .elem (.pad vw i)) h]
theorem blind_respond (n : Named l) {vw j} (u : Fits l (.respond vw j) s.tapes T) : Blind key part s C l T (.respond vw j) := by
  simp only [Blind, truth, Truth.on]
  rcases e : l.scene vw with _ | x
  · simp only [Option.bind_none, Option.elim_none, map_pure, retape, Truth.on]
  rcases e' : l.place x.ct with _ | y
  · simp only [Option.bind_some, e', Option.map_none, Option.elim_none, map_pure, retape, Truth.on]
  obtain ⟨h, a, -⟩ := viewed n e e' u
  simp only [Option.bind_some, e', Option.map_some, Option.elim_some, a.pairs (c := .mask vw) h]
  split_ifs <;> simp only [map_bind, map_pure, retape, Truth.on]
theorem blind_tryKey (n : Named l) (m : Meets C s.tapes T) {vw i z} (u : Fits l (.tryKey vw i z) s.tapes T) :
    Blind key part s C l T (.tryKey vw i z) := by
  simp only [Blind, truth, Truth.on, map_pure]
  rcases e : l.scene vw with _ | x
  · simp only [Option.bind_none, Option.elim_none, retape, Truth.on]
  rcases e' : l.place x.ct with _ | y
  · simp only [Option.bind_some, e', Option.map_none, Option.elim_none, retape, Truth.on]
  obtain ⟨h, a, -⟩ := viewed n e e' u
  have k : keyAt s.tapes y.2.2 vw = keyAt T y.2.2 vw := by
    funext p; unfold keyAt; rw [a.cells (c := .elem (.key vw _)) h]
  simp only [Option.bind_some, e', Option.map_some, Option.elim_some, m.clears]
  rw [k]
  simp only [apply_dite (retape T), apply_ite (retape T)]; rfl

theorem blind (n : Named l) (m : Meets C s.tapes T) {x T' pick} (hx : l.Allows C T' pick x) (u : Fits l x s.tapes T) :
    truth C key part l x (s.on T) = retape T <$> truth C key part l x s := by
  cases x with
  | read G c => simp only [truth, map_pure, retape, Truth.on, m G c hx]
  | coins => exact blind_coins u
  | kappa => exact blind_kappa u
  | point => exact blind_point u
  | tryTurn => exact blind_tryTurn u
  | gate => exact blind_gate u
  | tryGate => exact blind_tryGate u
  | reply => exact blind_reply
  | cells => exact blind_cells
  | opens => exact blind_opens
  | score => exact blind_score u
  | prove => exact blind_prove u
  | weights => exact blind_weights u
  | coin => exact blind_coin u
  | part => exact blind_part n u
  | respond => exact blind_respond n u
  | tryKey => exact blind_tryKey n m u
  | leaf => simp only [truth, map_bind, map_pure]; rfl
  | toss => simp only [truth, Functor.map_map]; rfl
  | commit => simp only [truth, Functor.map_map]; rfl
  | _ => simp only [truth, map_pure]; rfl
end Pingo.Game.Splitting
