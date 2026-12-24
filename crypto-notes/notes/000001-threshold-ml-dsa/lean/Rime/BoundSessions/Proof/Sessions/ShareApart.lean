import Rime.BoundSessions.Proof.Sessions.ShareSplitBase
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {α β : Type} (C' : PieceSet (Gs ρ W))

def watchL : Low ρ W → Bool | .s _ | .f _ | .tok _ => true | _ => false
def markL : (z : Low ρ W) → z.Ans → Dig | .s x, v => mark x v | .f _, o => head o | .tok _, d => d | _, _ => 0
abbrev Log (ρ : Row) (W : World ρ.n) := Seen (Low.Ans (ρ := ρ) (W := W))
def Held (K : Kept ρ W) (L : Log ρ W) : Prop := ∀ e ∈ K.log, ∃ y, ⟨e.1, y⟩ ∈ L ∧ markL e.1 y = e.2
theorem Held.mono {K : Kept ρ W} {L L'} (h : Held K L) (s : L ⊆ L') : Held K L' := fun e he => (h e he).imp fun _ c => ⟨s c.1, c.2⟩
theorem Held.note {K : Kept ρ W} {L} (h : Held K L) {z y} (m : ⟨z, y⟩ ∈ L) : Held (K.note z (markL z y)) L := fun e he => by
  rcases List.mem_cons.1 he with rfl | a
  · exact ⟨y, m, rfl⟩
  · exact h e a
theorem Held.push {K : Kept ρ W} {L} (h : Held K L) (z y) : Held (K.note z (markL z y)) (⟨z, y⟩ :: L) :=
  (h.mono (List.subset_cons_self _ _)).note List.mem_cons_self
structure Cov (p : KS ρ W Low.Ans α) : Prop where
  run : ∀ K L, Held K L → Leaves (fun r => Held r.1.2 r.2) ((p K).serve (logger watchL) L)
theorem cov_pure (a : α) : Cov (pure a : KS ρ W Low.Ans α) := ⟨fun _ _ h => h⟩
theorem cov_bind {p : KS ρ W Low.Ans α} {f : α → KS ρ W Low.Ans β} (h : Cov p) (h' : ∀ a, Cov (f a)) : Cov (p >>= f) :=
  ⟨fun K L c => by
    show Leaves _ (((p K).bind _).serve _ _)
    rw [Law.serve_bind]
    exact leaves_bind (h.run K L c) fun r c => (h' r.1.1).run r.1.2 r.2 c⟩
theorem cov_keep {p : KS ρ W Low.Ans α} (h : ∀ K, Leaves (fun r => r.2.log = K.log) (p K)) : Cov p :=
  ⟨fun K L c => leaves_imp (leaves_logger watchL (h K) L) fun _ a e he => (c.mono a.2) e (a.1 ▸ he)⟩
theorem cov_up (p : L ρ W α) : Cov (up p : KS ρ W Low.Ans α) := cov_keep fun _ => leaves_map _ fun _ => rfl
theorem cov_ite {b : Prop} {_ : Decidable b} {p p' : KS ρ W Low.Ans α} (h : Cov p) (h' : Cov p') : Cov (if b then p else p') := by
  split_ifs <;> assumption
theorem cov_elim {o : Option β} {p : KS ρ W Low.Ans α} {f : β → KS ρ W Low.Ans α} (h : Cov p) (h' : ∀ b, Cov (f b)) :
    Cov (o.elim p f) := by cases o <;> [exact h; exact h' _]
theorem cov_each {j : ℕ} {f : Fin j → KS ρ W Low.Ans α} (h : ∀ i, Cov (f i)) : Cov (each j f) := by
  induction j with
  | zero => exact cov_pure _
  | succ j ih => exact cov_bind (h 0) fun _ => cov_bind (ih fun i => h i.succ) fun _ => cov_pure _
theorem cov_look (x : Pt ρ W) : Cov (look (redrawn false) x) := ⟨fun K L c => by
  cases x with
  | commit gid i sd =>
    rcases e : K.cells ((gid, i), sd) with _ | v
    · have w : K.written (.commit gid i sd) = false := by simp [Kept.written, e]
      simp only [look, redrawn, reads, w, e]
      exact fun y => c.push (.s (.commit gid i sd)) y
    · have w : K.written (.commit gid i sd) = true := by simp [Kept.written, e]
      simp only [look, redrawn, reads, w, e]
      exact c
  | _ => exact fun y => c.push (.s _) y⟩
theorem cov_onF (p : P α) : Cov (onF (redrawn (ρ := ρ) (W := W) false) p) := ⟨fun K L c => by
  induction p generalizing K L with
  | ret a => exact c
  | draw q k ih => exact fun b => ih b K L c
  | ask y k ih => exact fun o => ih o _ _ (c.push (.f y) o)⟩
theorem cov_offer : Cov (offer (redrawn (ρ := ρ) (W := W) false)) := by
  unfold offer; exact cov_bind (cov_up _) fun _ => cov_look _
theorem cov_close (n : ℕ) {p : KS ρ W Low.Ans α} {f : Tok ρ → KS ρ W Low.Ans α} (h : Cov p) (h' : ∀ a, Cov (f a)) :
    Cov (up (blank call n) >>= fun o => o.elim p fun a => modify (·.note (.tok n) a.cm) >>= fun _ => f a) :=
  ⟨fun K L c b => by
    cases b with
    | none => exact h.run K L c
    | some x => exact fun y sw => (h' ⟨n, 0, 0, y, sw⟩).run _ _ (c.push (.tok n) y)⟩
theorem cov_share (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (x : Masked.Session ρ W) (a : Tok ρ) (X : Dig)
    (u : Fin 64 → B 8) (j : Fin ρ.K) (ch : Challenge) : Cov (share (redrawn false) i E k x a X u j ch) := by
  rw [share]
  refine cov_ite (cov_bind (cov_look _) fun lab => ?_) (cov_pure _)
  generalize modq (a.x j).1 + _ + _ = v
  exact cov_keep fun K => leaves_bind (P := fun r => r.2 = K) (leaves_map _ fun _ => rfl) fun r e => congrArg Kept.log e
theorem cov_step (g i E k room n x l) : Cov (step (redrawn (ρ := ρ) (W := W) false) g i E k room n x l) := by
  cases x with
  | offer => rw [step]; exact cov_ite (cov_bind cov_offer fun _ => cov_pure _) (cov_pure _)
  | commit u salt =>
    rw [step]
    exact cov_ite (cov_close n (cov_pure _) fun _ => cov_bind cov_offer fun _ => cov_pure _) (cov_pure _)
  | reveal u S cms sealed hds ctx M =>
    rw [step]
    split
    · exact cov_ite (cov_ite (cov_bind (cov_onF _) fun _ => cov_bind (cov_look _) fun _ => cov_ite (cov_bind (cov_up _) fun _ =>
        cov_bind (cov_keep fun _ => rfl) fun _ => cov_pure _) (cov_pure _)) (cov_pure _)) (cov_pure _)
    · exact cov_pure _
  | sign u sd =>
    rw [step]
    split
    · refine cov_ite (cov_bind (cov_each fun _ => cov_ite (cov_look _) (cov_pure _)) fun _ => cov_ite ?_ (cov_pure _)) (cov_pure _)
      refine cov_bind (cov_keep fun _ => rfl) fun _ => cov_bind (cov_onF _) fun _ => cov_ite ?_ (cov_pure _)
      exact cov_bind (cov_look _) fun _ => cov_bind (cov_up _) fun _ => cov_bind (cov_each fun _ =>
        cov_elim (cov_pure _) fun _ => cov_share _ _ _ _ _ _ _ _ _) fun _ => cov_pure _
    · exact cov_pure _
theorem few_redrawn (b : Bool) : (redrawn (ρ := ρ) (W := W) b).Few fun _ => true where
  h x K := calls_reads (a := 1) (fun _ => calls_one _) b K.cells x
  f _ := calls_one _
  close _ _ n := Law.calls_mono (calls_blank (a := 1) (fun _ => calls_one _) n) (by omega)
  shown _ := fun _ _ _ _ => trivial
  mask _ _ _ _ _ _ := Law.calls_map.2 (Law.calls_mono (calls_each (n := 1) fun _ => calls_ite (calls_one _) (calls_pure _)) (by omega))
def ending {Q : Type} {R : Q → Type} (m : Sim ρ W R) (weak : Bool) (o : Dealt.Output) (s : State ρ W) : Prog Q R (Bool × Kept ρ W) :=
  if s.base.lost then pure (false, s.kept) else s.base.group.elim (pure (false, s.kept)) fun g =>
    onF m (verdict (Sg ρ W) (claim weak) call g.pk s.base.log o.1 o.2.1 o.2.2.1 o.2.2.2) s.kept
theorem final_eq {Q : Type} {R : Q → Type} (m : Sim ρ W R) (weak sharp o s) :
    final m weak sharp o s = (fun r => r.1 && (!sharp || decide r.2.Apart)) <$> ending m weak o s := by
  unfold final ending
  split_ifs
  · rfl
  · cases s.base.group <;> rfl
theorem answer_keeps {Q : Type} {R : Q → Type} (m : Sim ρ W R) (x) (s : State ρ W) (e : ∀ i l free y, x ≠ .request i l free y) :
    Leaves (fun r => r.2.kept = s.kept) (answer C' m x s) := by
  cases x with
  | request i l free y => exact (e _ _ _ _ rfl).elim
  | _ => exact leaves_map _ fun _ => rfl
theorem parts (T : Tools) : Parts := fun ρ W C' weak B _ _ v N hv hN => by
  let m : Sim ρ W Low.Ans := redrawn false
  have e (b) : (stored C' false m weak b).chance B = (Game.on (Low.law false) begin (answer C' m) fun o s =>
      (fun r => r.1 && (!b || decide r.2.Apart)) <$> ending m weak o s).chance B :=
    on_last _ _ _ B fun o s _ => by rw [final_eq]
  have h := on_split (Low.law false) begin (answer C' m) (ending m weak) B (fun r => r.1 && (!false || decide r.2.Apart))
    (fun r => r.1 && (!true || decide r.2.Apart)) (fun r => decide ¬ r.2.Apart) fun r h => by
      by_cases a : r.2.Apart <;> simp_all
  rw [← e, ← e] at h
  refine h.trans (add_le_add_right ?_ _)
  refine collide_le _ _ _ B watchL T isOra _ markL (fun (s : State ρ W) L => Held s.kept L) (fun _ _ _ _ he => nomatch he)
    (fun x s L o c => ?_) (fun x s L o c => ?_) (fun a s L c => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv
    (fun z z' y' w _ _ => ?_) ((T.owns _ _ _ _ _ _ _ _ _ _ _ B N hN).1 _ _ (steps_of _ (fun _ => calls_lower _ calls_begin)
      (fun x s => calls_lower _ (calls_answer (few_redrawn false) C' x s)) fun a s => calls_lower _ (Law.calls_map.2 ?_)))
  · exact leaves_imp (answer_keeps C' m x s fun _ _ _ _ e => by subst e; cases o) fun r e => e ▸ c
  · by_cases e : ∀ i l free y, x ≠ .request i l free y
    · exact leaves_imp (leaves_logger watchL (answer_keeps C' m x s e) L) fun r a => a.1 ▸ c.mono a.2
    · push Not at e
      obtain ⟨i, l, free, y, rfl⟩ := e
      rw [answer]
      split
      · show Leaves _ ((Prog.bind _ _).serve _ _)
        rw [Law.serve_bind]
        exact leaves_bind ((cov_step ..).run _ L c) fun _ a => a
      · exact c
  · show Leaves _ ((Prog.bind _ _).serve _ _)
    rw [Law.serve_bind]
    refine leaves_bind (P := fun r => Held r.1.2 r.2) ?_ fun r c e A => of_decide_eq_true e fun a ha b hb ab => ?_
    · unfold ending
      split_ifs
      · exact c
      · cases s.base.group with
        | none => exact c
        | some g => exact (cov_onF _).run _ L c
    · obtain ⟨y, m, e⟩ := c a ha; obtain ⟨y', m', e'⟩ := c b hb
      exact A _ m _ m' (e.trans (ab.trans e'.symm))
  · cases x with
    | s x =>
      refine ⟨lower (reads call false s.kept.cells x), Hop.via_map _ _ _, fun _ => ?_⟩
      cases x with
      | commit gid i sd =>
        simp only [reads]
        cases s.kept.cells ((gid, i), sd) with
        | none => exact ⟨le_rfl, fun _ => trivial⟩
        | some v => trivial
      | _ => exact weigh_side _ le_rfl
    | f y => exact ⟨call (Sum.inr (Low.f y)), rfl, fun _ => weigh_side _ le_rfl⟩
    | _ => cases o
  · cases z with
    | s x => exact mass_dig _ (mark x) (law_mark x) _
    | f y => exact mass_dig _ head unif_head _
    | tok n => exact mass_dig _ id (PMF.map_id _) _
    | _ => cases w
  · exact Law.calls_map.1 (final_eq m weak false a s ▸ calls_final (few_redrawn false) weak false a s)
end Rime.BoundSessions.Share
