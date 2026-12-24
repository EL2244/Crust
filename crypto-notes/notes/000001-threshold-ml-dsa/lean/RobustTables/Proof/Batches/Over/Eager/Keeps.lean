import RobustTables.Proof.Batches.Over.Basic
import MoulinTables.Proof.Engine.Runs.Local

/-! # What the moves of the translator keep: made items, the key, the drawn pieces and the records -/
noncomputable section
namespace RobustTables.Batch.Over.Early
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite leaves_via)
variable {p : Profile} {α β : Type}

section Rules
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
theorem leaves_serve {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → σ → Prog Q' R' (R z × σ)) (s : σ) : Leaves (fun r => P r.1) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask z f ih => exact leaves_seq (k z s) fun b => ih b.1 (h b.1) b.2
theorem leaves_lift {Z : Type} {V : Z → Type} {x : Prog Q R α} (h : Leaves P x) : Leaves P (lift (V := V) x) := leaves_via h _
theorem leaves_elim {o : Option β} {a : Prog Q R α} {b : β → Prog Q R α} (h : Leaves P a) (h' : ∀ y, Leaves P (b y)) : Leaves P (o.elim a b) := by
  cases o; exacts [h, h' _]
theorem fixed_leaves {x : Prog Q R α} (h : Leaves P x) (v : (z : Q) → R z) : ∀ a ∈ (fixed v x).support, P a := by
  induction x with
  | ret a => intro b m; rw [(PMF.mem_support_pure_iff a b).1 m]; exact h
  | draw l f ih => intro a m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) a m
  | ask z f ih => exact ih _ (h _)
end Rules

/-! ## The game -/
/-- No item is made, and a key stays. -/
def Calm (B B' : Book p) : Prop := B'.made = B.made ∧ (B.key ≠ none → B'.key ≠ none)
theorem Calm.refl (B : Book p) : Calm B B := ⟨rfl, id⟩
theorem Calm.trans {B B' B'' : Book p} (a : Calm B B') (b : Calm B' B'') : Calm B B'' := ⟨b.1.trans a.1, fun h => b.2 (a.2 h)⟩
/-- The call makes no item. -/
def Idle : Call p → Prop | .nonce .. | .kit .. | .coin _ => False | _ => True
variable {C C' : Finset p.Party} {N : ℕ} {key : Key}
theorem calm_act (B : Book p) (k : Public) {x : Call p} (h : Idle x) : Leaves (fun r => Calm B r.2) (B.act C C' N k x) := by
  have same := Calm.refl B
  cases x with
  | nonce | kit | coin => exact h.elim
  | key => exact same
  | commit a s => exact leaves_ite (leaves_map _ fun _ => same) same
  | plus => exact leaves_map _ fun _ => same
  | hold j y => show Calm B (ite ..); split_ifs <;> exact same
  | take j a w => show Calm B (ite ..); split_ifs <;> exact same
  | list j l => exact leaves_ite (leaves_ite (leaves_map _ fun _ => same) same) same
  | step j n toss reply more =>
    exact leaves_elim same fun o => leaves_ite (leaves_seq _ fun _ => leaves_ite same (leaves_elim same fun _ =>
      leaves_ite (leaves_seq _ fun _ => same) same)) same
  | ask n =>
    refine leaves_elim same fun r => ?_
    split
    · exact leaves_ite (leaves_map _ fun _ => same) same
    · exact same
  | reclaim j n i =>
    simp only [Book.act]
    split
    · show Calm B (ite ..); split_ifs <;> exact same
    · exact same
  | close => exact same
  | spend j y => simp only [Book.act]; split <;> exact same
  | restart => exact same
theorem calm_step (B : Book p) {x : Call p} (h : Idle x) : Leaves (fun r => Calm B r.2) (Book.step C C' N x B) := by
  unfold Book.step
  split
  · exact calm_act B _ h
  · rename_i e
    split
    · exact leaves_ite (Calm.refl B) (leaves_map _ fun _ => ⟨rfl, fun n => absurd e n⟩)
    · exact Calm.refl B
variable {X : Firm p}
theorem calm_booked (D : Finset p.Party) (s : Desk X.R × Vault p) {x : Call p} (h : Idle x) :
    Leaves (fun r => Calm s.1.book r.1.2) (booked C N key D x s) := leaves_serve (calm_step _ h) _ _
theorem calm_show (j n i k) (s : Desk X.R × Vault p) : Leaves (fun r => Calm s.1.book r.2.1.book) (Wire.move C C' N key (.show j n i k) s) :=
  leaves_elim (Calm.refl _) fun _ => leaves_seq _ fun _ => leaves_ite (leaves_map' (calm_booked univ s trivial) fun _ h => h) (Calm.refl _)
theorem note_book (W : X.Core) (named) (B : Book p) (x : Call p) (r : x.Reply) : (W.note named B x r).1.desk.book = B := by
  show (W.desk.note named B x r).1.book = B
  unfold Desk.note; split <;> rfl
theorem calm_showing {γ : Type} (j n i k) (W : X.Held) (V) {f : Open p → X.Held → X.Rear (γ × X.Held)}
    (h : ∀ o W, Leaves (fun r => r.2.desk = W.desk) (f o W)) : Leaves (fun r => Calm W.desk.book r.2.1.desk.book) (onShowing C C' N key j n i k W V f) :=
  leaves_elim (Calm.refl _) fun o => leaves_ite (leaves_seq _ fun _ => leaves_ite
    (leaves_bind (leaves_lift (calm_show j n i k (W.desk, V))) fun a c => leaves_map' (h o _) fun r e => by
      show Calm _ r.2.desk.book; rw [e]; exact c) (Calm.refl _)) (Calm.refl _)
attribute [local irreducible] Firm.secrets in
theorem calm_late (x : X.Step) (h : ∀ y n, x = .call y n → Idle y) (s : X.Held × Vault p) :
    Leaves (fun r => Calm s.1.desk.book r.2.1.desk.book) (step C C' N key x s) := by
  obtain ⟨W, V⟩ := s
  have same := Calm.refl W.desk.book
  cases x with
  | hash => rw [step]; refine leaves_map _ fun _ => ?_; exact same
  | ask => rw [step]; refine leaves_map _ fun _ => ?_; exact same
  | masks => rw [step]; refine leaves_map _ fun _ => ?_; exact same
  | probe v => rw [step]; generalize secrets v = c; exact leaves_map c fun _ => same
  | judge => rw [step]; refine leaves_map _ fun _ => ?_; exact same
  | pads => exact leaves_ite (leaves_map _ fun _ => same) same
  | call y n =>
    refine leaves_ite (leaves_bind (leaves_lift (calm_booked C' (W.desk, V) (h y n rfl))) ?_) same
    rintro ⟨⟨r, B⟩, V'⟩ c
    have e := note_book W.toCore n B y r
    dsimp only
    generalize W.toCore.note n B y r = z at e
    obtain ⟨D, _ | ⟨j, l, chals⟩⟩ := z
    · show Calm _ D.desk.book; rw [show D.desk.book = B from e]; exact c
    · exact leaves_seq _ fun _ => by show Calm _ D.desk.book; rw [show D.desk.book = B from e]; exact c
  | «show» j n i k => exact leaves_map' (leaves_lift (calm_show j n i k (W.desk, V))) fun _ c => c
  | dispute =>
    exact leaves_elim same fun _ => leaves_ite (leaves_seq _ fun _ => leaves_ite
      (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => same) same) same
  | sign j n l =>
    show Calm _ (Option.elim (W.answered j n) _ _ : Prop × X.Held × Vault p).2.1.desk.book
    cases W.answered j n with
    | none => exact same
    | some a => simp only [Option.elim_some]; split_ifs <;> exact same
  | pair => exact leaves_ite (leaves_map _ fun _ => same) same
  | lanes => rw [step]; refine calm_showing _ _ _ _ W V fun _ _ => ?_; exact leaves_seq _ fun _ => rfl
  | places => rw [step]; refine calm_showing _ _ _ _ W V fun _ _ => ?_; exact rfl
  | dismiss => exact same
theorem calm_move (x : X.Move) (h : ∀ y n, x = .late (.call y n) → Idle y) (s : X.State) :
    Leaves (fun r => Calm s.2.1.desk.book r.2.2.1.desk.book) (Firm.move C C' N key x s) := by
  obtain ⟨G, W, V⟩ := s
  have same := Calm.refl W.desk.book
  cases x with
  | ask | keys | judge => exact leaves_map _ fun _ => same
  | name | spoil | shown | ready | pass | dismiss => exact same
  | lock => exact leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => same) same
  | hold j y => exact leaves_ite (leaves_map' (leaves_lift (calm_late (.call (.hold j y) G.at') (by rintro _ _ ⟨⟩; trivial) (W, V))) fun _ c => c) same
  | commit j a =>
    refine leaves_ite (leaves_bind (leaves_lift (leaves_lift (calm_booked C' (W.desk, V) trivial))) ?_) same
    rintro ⟨⟨r, B⟩, V'⟩ c
    show Calm _ (ite .. : _ × X.State).2.2.1.desk.book
    split_ifs <;> first | exact c | exact same
  | audit | sums | single => exact leaves_ite (leaves_map _ fun _ => same) same
  | late x =>
    have t := leaves_map' (P := fun r : x.Reply × X.State => Calm W.desk.book r.2.2.1.desk.book) (f := fun r => (r.1, G.note ∅ (.late x), r.2))
      (leaves_lift (V := Ahead.Val (X := X)) (calm_late (C := C) (C' := C') (N := N) (key := key) x (fun y n e => h y n (e ▸ rfl)) (W, V))) fun _ c => c
    by_cases hx : ∃ j y n, x = .call (.hold j y) n
    · obtain ⟨j, y, n, rfl⟩ := hx; exact same
    · rw [Firm.move]
      exacts [t, fun j y n e => hx ⟨j, y, n, e⟩]

/-! ## The functionality -/
section Func
variable {G : SeedEngine.Setting} [G.Chosen]
/-- No record is dropped. -/
def Stands (f f' : G.Func) : Prop := ∀ rid, f'.records rid = none → f.records rid = none
theorem stands_note (f : G.Func) (rid B) : Stands f (f.note rid B) := fun n h => by
  by_cases e : n = rid
  · subst e; simp [Func.note] at h
  · simpa [Func.note, e] using h
theorem stands_user (X : G.Profile) (u : G.User) (f : G.Func) : Leaves (fun r => Stands f r.2) (user X u f) := by
  have same : Stands f f := fun _ => id
  cases u with
  | store | give | result | peek => exact same
  | draw => exact leaves_ite (leaves_map _ fun _ => same) same
  | start i x v =>
    simp only [user]
    split
    · exact same
    · refine leaves_ite (leaves_seq _ fun rid => ?_) same
      show Stands f (ite .. : _ × G.Func).2
      split_ifs
      exacts [stands_note f _ _, same]
theorem stands_adversary (M) (z : G.Adv) (f : G.Func) : Leaves (fun r => Stands f r.2) (adversary M z f) := by
  have same : Stands f f := fun _ => id
  cases z with
  | hash => exact leaves_map _ fun _ => same
  | fix | points | «show» => exact same
  | go i n => simp only [adversary]; show Stands f _; repeat' split
              all_goals exact same
  | name rid e => simp only [adversary]; show Stands f _; repeat' split
                  all_goals first | exact same | exact stands_note f _ _
  | enter i n e o =>
    simp only [adversary]
    repeat' split
    all_goals first | exact same | exact leaves_map _ fun _ => stands_note f _ _
  | spoil rid =>
    simp only [adversary]
    repeat' split
    all_goals first | exact same | exact stands_note f _ _
  | judge i n o =>
    simp only [adversary]
    repeat' split
    all_goals first | exact same | exact stands_note f _ _
end Func

end RobustTables.Batch.Over.Early
