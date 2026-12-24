import OutsideTables.Proof.Wire.Screens.Values
import MoulinTables.Proof.Wire.Locks.Rare.Core

/-! # Boards that differ in the sums under Open and Answer alone -/
noncomputable section
namespace OutsideTables.Wire.Screens
open Common SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp)
open MoulinCores (Blur)
open MoulinTables.Wire.Locks (reads_each reads_sample blur_of_drawn keeps_drawn leaves_bind leaves_all)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)

variable (R) in
abbrev OpenSum := Listing p → ℕ → Pick → Fp → R.L × R.K → Board R → Work R (R.L × R.K)
variable (R) in
abbrev AnswerSum := Listing p → ℕ → Pick → Fp → R.L × R.K → Sums R → Board R → Work R (Sums R)
def total (op : OpenSum R) (an : AnswerSum R) : (l : Label R) → l.Msg → Board R → Work R l.Msg
  | .list l, _, _ => honest C (.coin l.coin) <$> hidden (.seeds l.coin)
  | .mask l i π, _, B => (fun r : Fp => B.number l i π - r) <$> rest C B.desk (.mask l i π)
  | .open l i π v, u, B => op l i π v u B
  | .answer l i π v e, u, B => an l i π v e u B
  | .respond l i π v, _, B => B.responded C l i π v
def sendingBy (tot : (l : Label R) → l.Msg → Board R → Work R l.Msg) : Form R :=
  { enrol := (rowForm C Cs).enrol, hand := partHand C Cs, send := sendBy Cs tot }
def host (op : OpenSum R) (an : AnswerSum R) : Host R := board C Cs cap (sendingBy C Cs (total C op an))
/-- What an Answer reads beside lock keys, screens and factors. -/
def body (B : Board R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (e : R.L × R.K) :
    Work R (Sums R × (p.Place → Wrap R) × (R.L × R.K) × Sums R) := do
  let κ ← hidden (.tokens (l.at i).attempt); let w ← B.wraps C (l.at i).attempt
  let r' : R.L × R.K ← rest C B.desk (.open l i π v); let r : Sums R ← rest C B.desk (.answer l i π v e)
  pure (honest C (.attempt (l.at i).attempt) κ, w, r', r)
def lockCell : Cell R := .inl (.inr .locks)
def guardCell (κ : Name) : Cell R := .inl (.inr (.guards κ))
def op₁ : OpenSum R := fun l i π v _ B => do
  let r : R.L × R.K ← rest C B.desk (.open l i π v); let lock ← tab .locks; let g ← tab (.guards (l.at i).kit)
  pure (term (B.held (.open l i π v) lock g) 0 0 (.open l i π v : Label R) - r)
def an₁ : AnswerSum R := fun l i π v e _ B => do
  let x ← body C B l i π v e; let lock ← tab .locks; let g ← tab (.guards (l.at i).kit)
  pure (term (B.held (.answer l i π v e) lock g) (fun t => (0, x.2.1 t, x.1 t)) 0 (.answer l i π v e : Label R) - x.2.2.2)
def op₂ : OpenSum R := fun l i π v u B => do
  let _ : R.L × R.K ← rest C B.desk (.open l i π v); let _ ← tab (.guards (l.at i).kit); pure u
def an₂ (lock : R.L × R.K) : AnswerSum R := fun l i π v e _ B => do
  let x ← body C B l i π v e; let g ← tab (.guards (l.at i).kit)
  pure (sums x.1 x.2.1 g (e + (inner B l i π v lock - told Cs B l i π v x.2.2.1)) lock.2 - x.2.2.2)
def op₃ : OpenSum R := fun _ _ _ _ u _ => pure u
/-- Tokens, or uniform values. -/
def finish (B : Board R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (e e' : R.L × R.K) (κ : Sums R) (w : p.Place → Wrap R) (u : Sums R) : Sums R :=
  let b := decide (B.Passes (l.at i).kit v)
  fun t => (if v = B.number l i π ∧ e.1 = e'.1 then (κ t).1 else (u t).1, if e.2 = e'.2 then update (u t).2 b ((κ t).2 b + ∑ t', w t' t b) else (u t).2)
def an₄ : AnswerSum R := fun l i π v e u B =>
  (fun x => finish B l i π v e (told Cs B l i π v x.2.2.1) x.1 x.2.1 u - x.2.2.2) <$> body C B l i π v e
theorem screen_eq : board C Cs cap (screenForm (R := R) C Cs) = host C Cs cap op₃ (an₄ C Cs) := by
  refine congrArg (fun tot => board C Cs cap (sendingBy C Cs tot)) (funext fun l => funext fun u => funext fun B => ?_)
  cases l <;> first | rfl | simp only [total, an₄, body, map_bind, map_pure, bind_assoc, pure_bind]; rfl

theorem sendBy_eq (tot : (l : Label R) → l.Msg → Board R → Work R l.Msg) (j l) (B : Board R) : sendBy Cs tot j l B =
    if j ∈ B.who l then pure (B.sent l j, B) else if (l.listing.signers \ Cs).erase j ⊆ B.who l then
      sample (unif l.Msg) >>= fun u => tot l u B >>= fun m => let m := m - ∑ i ∈ (l.listing.signers \ Cs).erase j, B.sent l i; pure (m, B.note j l m)
    else sample (unif l.Msg) >>= fun u => pure (u, B.note j l u) := by
  unfold sendBy
  split_ifs with a b
  · rfl
  · simp only [if_pos b, bind_map_left]
  · simp only [if_neg b, pure_bind]

/-! ## Reads that are moved or dropped -/
theorem blur_comm {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (z : Z) (q : Prog Z V α) (k : V z → α → Prog Z V β) :
    Blur ν (call z >>= fun v => q >>= k v) (q >>= fun a => call z >>= fun v => k v a) := blur_of_drawn (call z) fun K r hr => by
  rw [lawWith_call] at hr
  have e : r.2 z = some r.1 := by rw [(mem_ro ν hr).1, update_self]
  rw [lawWith_call_seq, ro_some ν e, PMF.pure_bind, lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun x hx => by rw [lawWith_call_seq, ro_some ν (keeps_drawn hx e), PMF.pure_bind]
theorem blur_board {tot tot' : (l : Label R) → l.Msg → Board R → Work R l.Msg} (h : ∀ l u B, Blur (Cell.law R) (tot l u B) (tot' l u B)) (x B) :
    Blur (Cell.law R) (board C Cs cap (sendingBy C Cs tot) x B) (board C Cs cap (sendingBy C Cs tot') x B) := by
  unfold board
  split_ifs
  swap
  · exact .refl _
  cases x
  case pos.send j l _ =>
    show Blur _ (sendBy Cs tot j l B) (sendBy Cs tot' j l B)
    rw [sendBy_eq, sendBy_eq]
    split_ifs
    · exact .refl _
    · exact .right _ fun u => .left (h l u B) _
    · exact .refl _
  all_goals exact .refl _
/-- Lock keys and guards are read last. -/
theorem last {α β : Type} (κ : Name) (q : Work R α) (k : R.L × R.K → Guard R → α → Work R β) : Blur (Cell.law R)
    (tab .locks >>= fun lock => tab (.guards κ) >>= fun g => q >>= k lock g) (q >>= fun a => tab .locks >>= fun lock => tab (.guards κ) >>= fun g => k lock g a) :=
  (Blur.right _ fun lock => blur_comm (guardCell κ) q (k lock)).trans (blur_comm lockCell q fun lock a => tab (.guards κ) >>= fun g => k lock g a)
theorem blur_part (x B) : Blur (Cell.law R) (board C Cs cap (partForm C Cs) x B) (host C Cs cap (op₁ C) (an₁ C) x B) := by
  refine blur_board C Cs cap (fun l u B => ?_) x B
  cases l with
  | list | respond => exact .refl _
  | mask l i π =>
    simp only [pure_bind, term_mask]
    exact (Blur.drop _ _).trans ((Blur.drop _ _).trans (Blur.drop _ _))
  | «open» l i π v =>
    simp only [pure_bind]
    refine Blur.trans ?_ (last (l.at i).kit (rest C B.desk (.open l i π v)) fun lock g r =>
      pure (term (B.held (.open l i π v) lock g) 0 0 (.open l i π v : Label R) - r))
    exact .right _ fun lock => .right _ fun g => Blur.drop _ (rest C B.desk (.open l i π v) >>= fun r =>
      pure (term (B.held (.open l i π v) lock g) 0 0 (.open l i π v : Label R) - r))
  | answer l i π v e =>
    refine Blur.trans ?_ (last (l.at i).kit (body C B l i π v e) fun lock g x =>
      pure (term (B.held (.answer l i π v e) lock g) (fun t => (0, x.2.1 t, x.1 t)) 0 (.answer l i π v e : Label R) - x.2.2.2))
    simp only [body, bind_assoc, pure_bind]
    exact .right _ fun _ => .right _ fun _ => .right _ fun _ => .right _ fun _ => (Blur.drop _ _).symm
theorem blur_open (an : AnswerSum R) (x B) : Blur (Cell.law R) (host C Cs cap (op₂ C) an x B) (host C Cs cap op₃ an x B) := by
  refine blur_board C Cs cap (fun l u B => ?_) x B
  cases l
  case «open» => exact (Blur.drop _ _).trans (Blur.drop _ _)
  all_goals exact .refl _

/-! ## Posts that read no lock key and no guard -/
/-- The other cells. -/
def Free (c : Cell R) : Prop := c ≠ lockCell ∧ ∀ κ, c ≠ guardCell κ
abbrev Frees {α : Type} (q : Work R α) : Prop := MoulinCores.Wire.Locks.Reads Free q
theorem free_mine (z : Own R) : Frees (mine z : Work R z.Val) := ⟨⟨nofun, nofun⟩, fun _ => trivial⟩
theorem free_hidden (z : Hidden) : Frees (hidden z : Work R _) := ⟨⟨nofun, nofun⟩, fun _ => trivial⟩
theorem free_rest (W : Desk R) (l : Label R) : Frees (rest C W l : Work R l.Msg) := by
  rw [rest_eq]; refine MoulinCores.Wire.Locks.Reads.map _ (reads_each fun _ => ?_); exact free_mine _
theorem free_read (M : Notes R) (z) : Frees (M.read z : Work R _) := by
  unfold Notes.read; cases M.set z
  exacts [free_mine _, trivial]
theorem free_rows (z a) : Frees (rowsOf z a : Work R _) := (free_mine _).map _
theorem free_tokens (B : Board R) (n) : Frees (B.tokens n) := (free_hidden _).map _
theorem free_wraps (B : Board R) (n) : Frees (B.wraps C n) := by
  unfold Board.wraps
  repeat' first | exact trivial | exact free_mine _ | exact free_hidden _ | exact reads_sample _ | exact free_tokens .. | refine MoulinCores.Wire.Locks.Reads.bind ?_ fun _ => ?_ | refine MoulinCores.Wire.Locks.Reads.map _ ?_ | refine reads_each fun _ => ?_ | split_ifs | dsimp only
theorem free_body (B : Board R) (l i π v e) : Frees (body C B l i π v e) :=
  (free_hidden _).bind fun _ => (free_wraps C B _).bind fun _ => (free_rest ..).bind fun _ => (free_rest ..).bind fun _ => trivial
theorem free_responded (B : Board R) (l i π v) : Frees (B.responded C l i π v) := by
  unfold Board.responded
  repeat' first | exact trivial | exact free_mine _ | exact free_hidden _ | exact reads_sample _ | exact free_tokens .. | exact free_rest .. | refine MoulinCores.Wire.Locks.Reads.bind ?_ fun _ => ?_ | refine MoulinCores.Wire.Locks.Reads.map _ ?_ | refine reads_each fun _ => ?_ | split_ifs | dsimp only
theorem free_hand (a b J) (B : Board R) : Frees (partHand C Cs a b J B) := by
  unfold partHand handBy
  repeat' first | exact trivial | exact free_mine _ | exact free_hidden _ | exact reads_sample _ | exact free_tokens .. | exact free_rows .. | refine MoulinCores.Wire.Locks.Reads.bind ?_ fun _ => ?_ | refine MoulinCores.Wire.Locks.Reads.map _ ?_ | refine reads_each fun _ => ?_ | split_ifs | dsimp only

/-- Labels of Open and Answer. -/
def Hot : Label R → Prop | .open .. | .answer .. => True | _ => False
/-- The message of `j` completes the label. -/
def Last (B : Board R) (j : p.Holder) (l : Label R) : Prop := B.Allows C Cs cap (.send j l) ∧ j ∉ B.who l ∧ (l.listing.signers \ Cs).erase j ⊆ B.who l
variable {C Cs cap} {op op' : OpenSum R} {an an' : AnswerSum R} {B : Board R}
theorem hot {j l} (h : Last C Cs cap B j l) : host C Cs cap op an (.send j l) B = sample (unif l.Msg) >>= fun u => total C op an l u B >>= fun m =>
    let m := m - ∑ i ∈ (l.listing.signers \ Cs).erase j, B.sent l i; pure (m, B.note j l m) := by
  simp only [host, board, if_pos h.1, sendingBy, sendBy_eq, if_neg h.2.1, if_pos h.2.2]
theorem leaves_map {α β : Type} {P : β → Prop} {f : α → β} (q : Work R α) (h : ∀ a, P (f a)) : Leaves P (f <$> q) :=
  leaves_bind (leaves_all q) fun a _ => h a
/-- Each post keeps the invariant. -/
theorem keeps (h : Inv C Cs cap B) (x) : Leaves (fun r => Inv C Cs cap r.2 ∧ Next B r.2 ∧
    ∀ l, Done Cs r.2 l → Done Cs B l ∨ ∃ j, x = .send j l ∧ Last C Cs cap B j l) (host C Cs cap op an x B) := by
  have quiet {B' : Board R} (n : Next B B') (w : B'.who = B.who) (j : Jobs C cap B') : Inv C Cs cap B' ∧ Next B B' ∧
      ∀ l, Done Cs B' l → Done Cs B l ∨ ∃ j, x = .send j l ∧ Last C Cs cap B j l := ⟨h.same n w j, n, fun l d => .inl (by unfold Done at d ⊢; rwa [← w])⟩
  have same := quiet (.refl B) rfl h.jobs
  have notes (M : Notes R) (w : M.who = B.who) (s : M.sent = B.sent) := quiet (B' := { B with toNotes := M })
    ⟨fun _ => rfl, fun _ _ e => e, le_rfl, fun _ => w ▸ le_rfl, fun _ _ _ => by rw [← s]⟩ w ⟨h.jobs.fine, h.jobs.count⟩
  unfold host board
  split_ifs with a
  swap
  · exact same
  cases x with
  | oracle z => exact leaves_map _ fun v => notes _ (by cases z <;> rfl) (by cases z <;> rfl)
  | mac | enrol | «show» => exact leaves_map _ fun _ => same
  | key K =>
    refine quiet ⟨fun k => absurd a k, fun _ _ e => e, le_rfl, fun _ => le_rfl, fun _ _ _ => rfl⟩ rfl ⟨fun b J e => ⟨(h.jobs.fine b J e).1, nofun⟩, h.jobs.count⟩
  | hand a' b J =>
    have n := next_job B b J; have j := h.jobs.job a
    have w : (B.withJob b J).who = B.who := by unfold Board.withJob; split_ifs <;> rfl
    refine leaves_bind (P := fun r => ∃ t, r.2 = { B.withJob b J with terms := t }) ?_ ?_
    · exact leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ =>
        leaves_bind (leaves_all _) fun _ _ => ⟨_, rfl⟩
    · rintro ⟨u, _⟩ ⟨t, rfl⟩
      exact quiet ⟨n.key, n.jobs, n.handed.trans (Set.subset_insert _ _), n.who, n.sent⟩ w ⟨j.fine, j.count⟩
  | seeds j l e =>
    refine leaves_bind (P := fun r => r.2.who = B.who ∧ r.2.sent = B.sent) (leaves_map _ fun c => ?_) fun r e => notes _ e.1 e.2
    dsimp only
    generalize B.toNotes = M
    induction List.finRange (p.h + 1) generalizing M with
    | nil => exact ⟨rfl, rfl⟩
    | cons t ts ih => exact ih _
  | send j l =>
    show Leaves _ (sendBy Cs _ j l B)
    have new (c : j ∉ B.who l) (m) : Inv C Cs cap (B.note j l m) ∧ Next B (B.note j l m) ∧ ∀ l', Done Cs (B.note j l m) l' → Done Cs B l' ∨
        ∃ j', (Post.send j l : Post R) = .send j' l' ∧ Last C Cs cap B j' l' := by
      refine ⟨h.note a m, next_note c m, fun l' e => ?_⟩
      by_cases k : l' = l
      · subst k
        exact .inr ⟨j, rfl, a, c, fun i hi => ((mem_note.1 (e.2 (mem_of_mem_erase hi))).resolve_right fun y => ne_of_mem_erase hi y.1)⟩
      · exact .inl ⟨e.1.imp fun _ y => (mem_note.1 y).resolve_right fun y => k y.2, fun _ y => (mem_note.1 (e.2 y)).resolve_right fun y => k y.2⟩
    rw [sendBy_eq]
    split_ifs with c d
    · exact same
    · exact leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun m _ => new c _
    · exact leaves_bind (leaves_all _) fun _ _ => new c _
/-- A post that completes no Open and no Answer runs the same code on all these boards, and reads other cells only. -/
theorem cold {x} (h : ∀ j l, x = .send j l → Last C Cs cap B j l → ¬ Hot l) :
    host C Cs cap op an x B = host C Cs cap op' an' x B ∧ Frees (host C Cs cap op an x B) := by
  unfold host board
  split_ifs with a
  swap
  · exact ⟨rfl, trivial⟩
  cases x with
  | oracle z => exact ⟨rfl, (free_read ..).map _⟩
  | mac => exact ⟨rfl, (free_mine _).map _⟩
  | key => exact ⟨rfl, trivial⟩
  | enrol => exact ⟨rfl, (free_rows ..).map _⟩
  | hand => exact ⟨rfl, (free_hand ..).map _⟩
  | seeds => refine ⟨rfl, .map _ (.map _ (reads_each fun _ => ?_))⟩; exact free_read ..
  | «show» => refine ⟨rfl, .map _ (reads_each fun _ => ?_)⟩; exact free_read ..
  | send j l =>
    show sendBy Cs _ j l B = sendBy Cs _ j l B ∧ Frees (sendBy Cs _ j l B)
    rw [sendBy_eq, sendBy_eq]
    split_ifs with c d
    · exact ⟨rfl, trivial⟩
    · have := h j l rfl ⟨a, c, d⟩
      cases l with
      | «open» | answer => exact absurd trivial this
      | list => exact ⟨rfl, (reads_sample _).bind fun _ => ((free_hidden _).map _).bind fun _ => trivial⟩
      | mask => exact ⟨rfl, (reads_sample _).bind fun _ => ((free_rest ..).map _).bind fun _ => trivial⟩
      | respond => exact ⟨rfl, (reads_sample _).bind fun _ => (free_responded ..).bind fun _ => trivial⟩
    · exact ⟨rfl, (reads_sample _).bind fun _ => trivial⟩

end OutsideTables.Wire.Screens
