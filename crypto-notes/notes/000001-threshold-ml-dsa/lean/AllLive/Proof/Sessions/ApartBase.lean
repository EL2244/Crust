import AllLive.Proof.Sessions.Calls
import Rime.Proof.Sessions.SplitBase
import Rime.Proof.Tools.All
/-! # The log of digests before Factor: what the code logs it has called -/
noncomputable section
namespace AllLive.Proof.Par
open Classical Common Common.Hop Function
open Finset hiding image
variable {G : Setting} {α β : Type}

/-- The watched cells: digests at seeds, sessions, labels, the hash of FIPS 204, and the digests of states. -/
def watchL : Low G → Bool
  | .s (.commit ..) | .s (.session ..) | .s (.label ..) | .f _ | .tok _ => true | _ => false
def markL : (z : Low G) → z.Ans → Dig
  | .s (.commit ..), v | .s (.session ..), v | .s (.label ..), v => v | .f _, o => head o | .tok _, d => d | _, _ => 0
abbrev Log (G : Setting) := Seen (Low.Ans (G := G))
/-- Each entry of the game's log stands in the log of watched calls. -/
def Held (K : Kept G) (L : Log G) : Prop := ∀ e ∈ K.log, ∃ y, ⟨e.1, y⟩ ∈ L ∧ markL e.1 y = e.2
theorem Held.mono {K : Kept G} {L L'} (h : Held K L) (s : L ⊆ L') : Held K L' := fun e he => (h e he).imp fun _ c => ⟨s c.1, c.2⟩
theorem Held.note {K : Kept G} {L} (h : Held K L) {z y} (m : ⟨z, y⟩ ∈ L) : Held (K.note z (markL z y)) L := fun e he => by
  rcases List.mem_cons.1 he with rfl | a
  · exact ⟨y, m, rfl⟩
  · exact h e a
theorem Held.push {K : Kept G} {L} (h : Held K L) (z y) (w : watchL z = true) : Held (K.note z (markL z y)) (if watchL z then ⟨z, y⟩ :: L else L) := by
  rw [if_pos w]; exact (h.mono (List.subset_cons_self _ _)).note List.mem_cons_self
/-- The code logs only what it calls. -/
structure Cov (p : KS G (Low.Ans (G := G)) α) : Prop where
  run : ∀ K L, Held K L → Leaves (fun r => Held r.1.2 r.2) ((p K).serve (logger watchL) L)
theorem cov_pure (a : α) : Cov (pure a : KS G (Low.Ans (G := G)) α) := ⟨fun _ _ h => h⟩
theorem cov_bind {p : KS G (Low.Ans (G := G)) α} {f : α → KS G (Low.Ans (G := G)) β} (h : Cov p) (h' : ∀ a, Cov (f a)) :
    Cov (p >>= f) :=
  ⟨fun K L c => by
    show Leaves _ (((p K).bind _).serve _ _)
    rw [Law.serve_bind]
    exact leaves_bind (h.run K L c) fun r c => (h' r.1.1).run r.1.2 r.2 c⟩
theorem cov_keep {p : KS G (Low.Ans (G := G)) α} (h : ∀ K, Leaves (fun r => r.2.log = K.log) (p K)) : Cov p :=
  ⟨fun K L c => Rime.Share.leaves_imp (Rime.Share.leaves_logger watchL (h K) L) fun _ a e he => (c.mono a.2) e (a.1 ▸ he)⟩
theorem cov_map {p : KS G (Low.Ans (G := G)) α} (f : α → β) (h : Cov p) : Cov (f <$> p) := cov_bind h fun _ => cov_pure _
theorem cov_up (p : L G α) : Cov (up p : KS G (Low.Ans (G := G)) α) := cov_keep fun _ => leaves_map _ fun _ => rfl
theorem cov_modify {f : Kept G → Kept G} (h : ∀ K, (f K).log = K.log) : Cov (modify f : KS G (Low.Ans (G := G)) Unit) :=
  cov_keep fun K => h K
theorem cov_ite {b : Prop} {_ : Decidable b} {p p' : KS G (Low.Ans (G := G)) α} (h : Cov p) (h' : Cov p') :
    Cov (if b then p else p') := by split_ifs <;> assumption
theorem cov_elim {o : Option β} {p : KS G (Low.Ans (G := G)) α} {f : β → KS G (Low.Ans (G := G)) α} (h : Cov p)
    (h' : ∀ b, Cov (f b)) : Cov (o.elim p f) := by cases o <;> [exact h; exact h' _]
theorem cov_each {j : ℕ} {f : Fin j → KS G (Low.Ans (G := G)) α} (h : ∀ i, Cov (f i)) : Cov (each j f) := by
  induction j with
  | zero => exact cov_pure _
  | succ j ih => exact cov_bind (h 0) fun _ => cov_bind (ih fun i => h i.succ) fun _ => cov_pure _
variable (b : Fixed G)
abbrev red (G : Setting) : Sim G (Low.Ans (G := G)) := redrawn false false
theorem cov_ask (x : Point G.r G.κ) : Cov (ask (red G) b x) := cov_keep fun _ => leaves_map _ fun _ => rfl
theorem cov_noted_session (gid mu cms sum) : Cov (noted (red G) b (.session gid mu cms sum) id) :=
  ⟨fun K L c => fun y => c.push (.s (.session gid mu cms sum)) y rfl⟩
theorem cov_noted_label (ssid cts) : Cov (noted (red G) b (.label ssid cts) id) :=
  ⟨fun K L c => fun y => c.push (.s (.label ssid cts)) y rfl⟩
theorem cov_opens (gid j sd) : Cov (opens (red G) b gid j sd) := ⟨fun K L c => by
  rcases e : K.written (gid, j, sd) with _ | v
  · simp only [opens, red, redrawn, reads, e, Option.elim, Option.isSome_none]
    exact fun y => c.push (.s (.commit gid j sd)) y rfl
  · simp only [opens, red, redrawn, reads, e, Option.elim, Option.isSome_some, if_true]
    exact c⟩
theorem cov_onF (p : P α) : Cov (onF (red G) p) := ⟨fun K L c => by
  induction p generalizing K L with
  | ret a => exact c
  | draw q k ih => exact fun b => ih b K L c
  | ask y k ih => exact fun o => ih o _ _ (c.push (.f y) o rfl)⟩
theorem cov_known (i lb k) : Cov (known (red G) b i lb k) :=
  cov_bind (cov_each fun _ => cov_ite (cov_map _ (cov_ask b _)) (cov_pure _)) fun _ => cov_pure _
theorem cov_dealing (ek) : Cov (dealing (red G) b ek) :=
  cov_bind (cov_each fun _ => cov_bind (cov_up _) fun _ => cov_ite (cov_bind (cov_ask b _) fun _ =>
    cov_bind (cov_ask b _) fun _ => cov_pure _) (cov_map _ (cov_up _))) fun _ =>
    cov_bind (cov_each fun _ => cov_ask b _) fun _ => cov_pure _
theorem cov_mask (i ssid lb k v) : Cov (fun K => (red G).mask b i ssid lb k v K) :=
  cov_keep fun K => leaves_map _ fun _ => rfl
theorem cov_step (x s) : Cov (step (red G) b x s) := by
  cases x with
  | deal ek => rw [step]; exact cov_ite (cov_pure _) (cov_ite (cov_map _ (cov_dealing b _)) (cov_pure _))
  | load i p =>
    rw [step]; split
    · exact cov_ite (cov_map _ (cov_ask b _)) (cov_pure _)
    · exact cov_pure _
  | commit i =>
    rw [step]; split
    · refine cov_ite ⟨fun K L c => ?_⟩ (cov_pure _)
      show Leaves _ ((Prog.bind _ _).serve _ _)
      rw [Law.serve_bind]
      simp only [red, redrawn]
      intro ok
      cases ok
      · exact c
      · exact fun y sw => c.push (.tok s.states.length) y rfl
    · exact cov_pure _
  | reveal n ctx msg cms sum =>
    rw [step]; split
    · exact cov_ite (cov_ite (cov_bind (cov_onF _) fun _ => cov_bind (cov_noted_session b _ _ _ _) fun _ => cov_bind (cov_up _) fun _ =>
        cov_bind (cov_modify fun _ => rfl) fun _ => cov_pure _) (cov_pure _)) (cov_pure _)
    · exact cov_pure _
  | flag n sds =>
    rw [step]; split
    · refine cov_bind (cov_each fun _ => cov_opens b _ _ _) fun _ => cov_ite ?_ (cov_pure _)
      exact cov_bind (cov_each fun _ => cov_each fun _ => cov_ask b _) fun _ => cov_bind (cov_each fun _ => cov_up _) fun _ =>
        cov_bind (cov_noted_label b _ _) fun _ => cov_bind (cov_up _) fun _ => cov_elim (cov_pure _) fun _ =>
          cov_bind (cov_modify fun _ => rfl) fun _ => cov_pure _
    · exact cov_pure _
  | respond n want =>
    rw [step]; split
    · refine cov_ite (cov_bind (cov_each fun k => ?_) fun _ => cov_pure _) (cov_pure _)
      split
      · exact cov_ite (cov_bind (cov_known b _ _ _) fun _ => cov_map _ (cov_mask b _ _ _ _ _)) (cov_pure _)
      · exact cov_pure _
    · exact cov_pure _
end AllLive.Proof.Par
