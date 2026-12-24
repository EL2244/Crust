import Block.Late.Proof.Steps
import Block.Proof.Core.Local
import Block.Proof.First.Top
import Common.Tools.Calls
/-! # What a move does to the board and to the book of the core -/
noncomputable section
namespace Block.Late
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
open _root_.Block.Core (Secrets Public)
variable {g : Table} {Q : Caps} {α β : Type} {bad : ℕ → Prop}

/-- A program on the core with its book. -/
def srvK (g : Table) (Q : Caps) (q : Cored α) (σ : (Public × Secrets) × Book) : PMF (α × (Public × Secrets) × Book) :=
  fixed g (q.serve (answer Q) σ)
theorem srvK_drop (q : Cored α) (σ) : (srvK g Q q σ).map (fun r => (r.1, r.2.1)) = srv g Q q σ.1 := by
  have := serve_abs (h := answer Q) (h' := Core.answer Q) Prod.fst (fun x s => by rw [answer, Functor.map_map]; exact id_map _) q σ
  rw [srv, ← this, Core.fix_map, srvK]
theorem srvK_bind (q : Cored α) (k : α → Cored β) (σ) : srvK g Q (q >>= k) σ = (srvK g Q q σ).bind fun r => srvK g Q (k r.1) r.2 := by
  rw [srvK, serve_seq, Core.fix_bind]; rfl
theorem srvK_map (f : α → β) (q : Cored α) (σ) : srvK g Q (f <$> q) σ = (srvK g Q q σ).map fun r => (f r.1, r.2) := by
  rw [srvK, serve_map, Core.fix_map]; rfl
theorem srvK_keeps {c : Core.Call → Bool} {I : Book → Prop} (hI : ∀ K x r, c x = false → I K → I (K.note x r)) {P : α → Prop}
    {q : Cored α} (h : q.Calls c 0) (l : Leaves P q) : ∀ σ, I σ.2 → ∀ r ∈ (srvK g Q q σ).support, P r.1 ∧ I r.2.2 := by
  induction q with
  | ret a => intro σ i r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨l, i⟩
  | draw d k ih => intro σ i r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) (l b) σ i r hr
  | ask x k ih =>
    intro σ i r hr
    rw [show srvK g Q (.ask x k) σ = _ from Core.fix_bind g (answer Q x σ) _, answer, Core.fix_map, PMF.bind_map] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih y.1 ((h.2 _).mono (Nat.sub_le ..)) (l _) _ (hI _ _ _ (by have := h.1; cases e : c x <;> simp_all) i) r hr
/-- The calls that write the book. -/
def loudC : Core.Call → Bool | .commit .. | .respond .. => true | _ => false
theorem srvK_calm {P : α → Prop} {q : Cored α} (h : q.Calls loudC 0) (l : Leaves P q) (σ) :
    ∀ r ∈ (srvK g Q q σ).support, P r.1 ∧ r.2.2 = σ.2 :=
  srvK_keeps (I := (· = σ.2)) (fun K x r e i => by cases x <;> first | exact i | cases e) h l σ rfl

open Prog.Calls in
theorem ideal_calm (c y) (hy : ∀ a, y ≠ .inr (.inr (.sum a))) (s) : ((Block.shadow Q).ideal bad c (.inl y) s).Calls loudC 0 := by
  have one (x : Core.Call) (h : loudC x = false) : (Common.call x : Cored _).Calls loudC 0 := call_zero h 0
  obtain ⟨⟨p, n⟩, B⟩ := s
  have checks (x) : (Memo.checks bad p B x n).Calls loudC 0 := by
    unfold Memo.checks
    split
    · refine Prog.Calls.ite (Prog.Calls.map ?_) trivial
      unfold Memo.checkAt
      cases n.check (x.1.sid, x.1.view.length) with
      | some _ => trivial
      | none =>
        simp only [Option.elim]
        split
        · exact bind (one _ rfl) fun _ => pure _ 0
        · exact bind (one _ rfl) fun _ => bind (one _ rfl) fun _ => pure _ 0
        · exact bind (one _ rfl).map fun _ => pure _ 0
        · trivial
    · trivial
  rcases y with y | y | y
  · refine Prog.Calls.map ?_
    cases y with
    | name => cases c <;> trivial
    | join => cases c <;> trivial
    | coin sid => cases c <;> exact Prog.Calls.ite (one _ rfl).map.map trivial
    | fetch sid t new =>
      cases c with
      | none => trivial
      | some i =>
        simp only [Prep.answer]
        cases p.may bad i sid t new with
        | none => trivial
        | some N =>
          refine bind (a := 0) ?_ fun _ => pure _ 0
          cases p.drawn sid
          swap; · trivial
          refine sample_bind fun _ => ?_
          dsimp only
          split
          · exact bind (one _ rfl) fun _ => bind (one _ rfl) fun _ => pure _ 0
          · exact bind (one _ rfl).map fun _ => pure _ 0
  · cases y <;> try trivial
    exact Prog.Calls.ite trivial (bind (checks _) fun _ => pure _ 0)
  · cases y <;> try trivial
    · exact (hy _ rfl).elim
    · exact (checks _).map
/-- Messages stay on the board, and new ones meet N. -/
def Grew (N : rounds.At → ℕ → Prop) (B B' : Board rounds) : Prop :=
  (∀ a j, (B'.sent a j).isSome → (B.sent a j).isSome ∨ N a j) ∧ ∀ a j, (B.sent a j).isSome → (B'.sent a j).isSome
theorem Grew.of_eq {N} {B B' : Board rounds} (e : B'.sent = B.sent) : Grew N B B' := ⟨fun _ _ h => .inl (e ▸ h), fun _ _ h => e ▸ h⟩
theorem Grew.trans {N N'} {B B' B'' : Board rounds} (a : Grew N B B') (b : Grew N' B' B'') (e : ∀ a j, N a j → N' a j) : Grew N' B B'' :=
  ⟨fun x j h => (b.1 x j h).elim (fun h => (a.1 x j h).imp_right (e x j)) .inr, fun x j h => b.2 x j (a.2 x j h)⟩
theorem act_grew (B : Board rounds) (i) (y : Act rounds Val F) : Grew (fun a j => j = i ∧ ∃ x, y = .send a x) B (B.act bad i y).2 := by
  cases y with
  | send a x =>
    simp only [Board.act]
    by_cases c : rounds.Member i a ∧ B.sent a i = none
    · refine ⟨fun a' j h => ?_, fun a' j h => ?_⟩ <;> simp only [if_pos c] at h ⊢
      · rcases put_some h with ⟨rfl, rfl⟩ | h; exacts [.inr ⟨rfl, x, rfl⟩, .inl h]
      · rw [put_keeps x c.2 _ _ h]; exact h
    · exact .of_eq (if_neg c)
  | release a => simp only [Board.act]; split; exacts [by split_ifs <;> exact .of_eq rfl, .of_eq rfl]
  | passes a => simp only [Board.act]; split_ifs <;> exact .of_eq rfl
  | _ => exact .of_eq rfl
theorem ideal_grew (c y s) : Leaves (fun r => Grew (fun a j => c = some j ∧ ¬ bad j ∧ ∃ x, y = .inr (.inl (.send a x))) s.2 r.2.2)
    ((Block.shadow Q).ideal bad c (.inl y) s) := by
  obtain ⟨⟨p, n⟩, B⟩ := s
  have act (y : Act rounds Val F) : Grew (fun a j => c = some j ∧ ¬ bad j ∧ ∃ x, (.inr (.inl y) : (Block.scheme Q).Ask) = .inr (.inl (.send a x))) B
      (if ∀ i ∈ c, bad i then (Act.idle (τ := τ) y, (p, n), B) else ((B.act bad (c.getD 0) y).1, (p, n), (B.act bad (c.getD 0) y).2)).2.2 := by
    split_ifs with h
    · exact .of_eq rfl
    · obtain ⟨i, rfl, hon⟩ : ∃ i, c = some i ∧ ¬ bad i := by simpa using h
      exact (act_grew B i y).trans (.of_eq rfl) fun a j ⟨e, x, q⟩ => ⟨e ▸ rfl, e ▸ hon, x, q ▸ rfl⟩
  rcases y with y | y | y
  · exact Core.leaves_map _ fun _ => .of_eq rfl
  · cases y
    case passes a =>
      show Leaves _ (if _ then _ else _)
      split_ifs
      · exact Grew.of_eq rfl
      · refine Core.leaves_seq _ fun _ => Core.leaves_pure ?_
        split_ifs <;> exact .of_eq rfl
    all_goals exact act _
  · cases y
    exacts [Core.leaves_map _ fun _ => .of_eq rfl, Core.leaves_map _ fun _ => .of_eq rfl, Grew.of_eq rfl, Grew.of_eq rfl]
/-- Named sessions and drawn parts stay. -/
def Stays (b b' : Prep) : Prop := (∀ sid x, b.named sid = some x → b'.named sid = some x) ∧ ∀ sid f, b.drawn sid = some f → b'.drawn sid = some f
theorem Stays.refl (b : Prep) : Stays b b := ⟨fun _ _ => id, fun _ _ => id⟩
theorem ideal_stays (c y s) : Leaves (fun r => Stays s.1.1 r.2.1.1) ((Block.shadow Q).ideal bad c (.inl y) s) := by
  obtain ⟨⟨p, n⟩, B⟩ := s
  have same := Stays.refl p
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | y | y
  · have := name_grows (Q := Q) (bad := bad) p ⟨0, default, default, 0⟩ sid t N
    cases c <;> exact ⟨this.named, fun _ _ e => (congrFun (name_same ..).1 _).trans e⟩
  · cases c with
    | none => exact same
    | some i =>
      simp only [Prep.answer]
      cases p.may bad i sid t new with
      | none => exact same
      | some N =>
        cases e : p.drawn sid with
        | none =>
          simp only [Option.elim, _root_.map_bind]
          exact Core.leaves_seq _ fun r => ⟨fun _ _ => id, fun s f q => (update_of_ne (fun c => by rw [c, e] at q; cases q) ..).trans q⟩
        | some f => exact ⟨fun _ _ => id, fun s f' q => by
            show update p.drawn sid (some f) s = _
            rw [← e, update_eq_self]; exact q⟩
  · cases c <;> (simp only [Prep.answer]; split_ifs <;> exact same)
  · cases c <;> (simp only [Prep.answer]; split_ifs; exacts [fun _ => same, same])
  · cases y
    case passes a =>
      show Leaves _ (if _ then _ else _)
      split_ifs
      · exact same
      · refine Core.leaves_seq _ fun _ => Core.leaves_pure ?_
        split_ifs <;> exact same
    all_goals (refine Core.leaves_pure ?_; split_ifs <;> exact same)
  · cases y
    exacts [Core.leaves_map _ fun _ => same, Core.leaves_map _ fun _ => same, same, same]
theorem leaves_and {Z : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw d k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem along_run {ok post i} {p : Party α} (h : Along g ok post p) : ∀ s σ,
    ∀ r ∈ (srvK g Q ((inShadow Q p).serve ((Block.shadow Q).link bad i) s) σ).support,
      post r.1.1 ∧ r.2.2 = σ.2 ∧ Grew (fun a j => j = i ∧ ok a) s.2 r.1.2.2 ∧ Stays s.1.1 r.1.2.1.1 := by
  induction p with
  | ret a => intro s σ r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨h, rfl, .of_eq rfl, .refl _⟩
  | draw d k ih => intro s σ r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) s σ r hr
  | ask y k ih =>
    intro s σ r hr
    have one (w : (Block.scheme Q).Ask) (k : (Block.scheme Q).Ans w → Party α) (hw : ∀ a, w ≠ .inr (.inr (.sum a)))
        (send : ∀ a x, w = .inr (.inl (.send a x)) → ok a)
        (ih : ∀ v s σ, ∀ r ∈ (srvK g Q ((inShadow Q (k v)).serve ((Block.shadow Q).link bad i) s) σ).support,
          post r.1.1 ∧ r.2.2 = σ.2 ∧ Grew (fun a j => j = i ∧ ok a) s.2 r.1.2.2 ∧ Stays s.1.1 r.1.2.1.1)
        (hr : r ∈ (srvK g Q ((Block.shadow Q).ideal bad (some i) (.inl w) s >>= fun r =>
          (inShadow Q (k r.1)).serve ((Block.shadow Q).link bad i) r.2) σ).support) :
        post r.1.1 ∧ r.2.2 = σ.2 ∧ Grew (fun a j => j = i ∧ ok a) s.2 r.1.2.2 ∧ Stays s.1.1 r.1.2.1.1 := by
      rw [srvK_bind] at hr
      obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨⟨a, a'⟩, b⟩ := srvK_calm (ideal_calm _ w hw s) (leaves_and (ideal_grew _ w s) (ideal_stays _ w s)) σ v hv
      obtain ⟨c, d, e, e'⟩ := ih _ _ _ r hr
      exact ⟨c, d.trans b, a.trans e fun x j ⟨q, _, y, u⟩ => ⟨(Option.some.inj q).symm, send _ _ u⟩,
        fun _ _ q => e'.1 _ _ (a'.1 _ _ q), fun _ _ q => e'.2 _ _ (a'.2 _ _ q)⟩
    rcases y with (z | y) | y
    · exact ih _ h s σ r hr
    · exact one (.inl y) k nofun nofun (fun v => ih v (h v)) hr
    · exact one (.inr (.inl y)) k nofun (fun a x e => h.1 a x (by cases e; rfl)) (fun v => ih v (h.2 v)) hr

/-! ## The look at a sum -/
/-- The calls that the look at a sum of attempt k of sid on msg may make, under the view L. -/
def Asks (sid : ℕ) (k : Slot) (msg : Bytes) (L : List In) : Core.Call → Prop
  | .commit s a m => (s, a) = (sid, k) ∧ m = msg
  | .respond s a .. => (s, a) = (sid, k) ∧ ∃ σ L', .sum σ :: L' <:+ L
  | _ => True
open Prog.Calls in
theorem online_asks (p B sid t k msg L₀) (L : List In) (h : L <:+ L₀) (n) :
    (Memo.online bad p B sid t k msg L n).Calls (fun y => decide (¬ Asks sid k msg L₀ y)) 0 := by
  have one (x : Core.Call) (h : Asks sid k msg L₀ x) : (Common.call x : Cored _).Calls (fun y => decide (¬ Asks sid k msg L₀ y)) 0 :=
    call_zero (o := fun y => decide (¬ Asks sid k msg L₀ y)) (decide_eq_false (not_not.2 h)) 0
  have once {β : Type} (o : Option Val) (f : Val → β) {q : Cored β} (h : q.Calls (fun y => decide (¬ Asks sid k msg L₀ y)) 0) :
      (o.elim q fun x => Pure.pure (f x)).Calls (fun y => decide (¬ Asks sid k msg L₀ y)) 0 := by cases o; exacts [h, trivial]
  induction L generalizing n with
  | nil => rw [Memo.online]; trivial
  | cons x L ih =>
    by_cases e : L = []
    · subst e; rw [Memo.online]; exact once _ _ (one (.commit ..) ⟨rfl, rfl⟩).map
    rw [Memo.online]
    swap; · exact e
    refine bind (ih ((List.suffix_cons ..).trans h) n) (b := 0) fun r => ?_
    dsimp only
    split
    exacts [once _ _ (one (.test ..) trivial).map, once _ _ (one (.mask ..) trivial).map, once _ _ (one (.respond ..) ⟨rfl, _, _, h⟩).map, trivial]
/-- What the book gains from such calls. -/
def Gains (sid : ℕ) (k : Slot) (msg : Bytes) (L : List In) (K K' : Book) : Prop :=
  (∀ x m, K'.opened x = some m → K.opened x = some m ∨ x = (sid, k) ∧ m = msg) ∧
    ∀ m ∈ K'.answered, m ∈ K.answered ∨ (∃ σ L', .sum σ :: L' <:+ L) ∧ (K.opened (sid, k) = some m ∨ m = msg)
theorem gains_note {sid k msg L K} (K' : Book) (x r) (h : decide (¬ Asks sid k msg L x) = false) (i : Gains sid k msg L K K') :
    Gains sid k msg L K (K'.note x r) := by
  have a := not_not.1 (of_decide_eq_false h)
  cases x <;> try exact i
  · cases r; · exact i
    refine ⟨fun x m e => ?_, i.2⟩
    rename_i s b m' _
    by_cases c : x = (s, b)
    · subst c; cases (update_self ..).symm.trans e; exact .inr a
    · exact i.1 x m ((update_of_ne c ..).symm.trans e)
  · cases r; · exact i
    refine ⟨i.1, fun m hm => (List.mem_append.1 hm).elim (fun e => .inr ⟨a.2, ?_⟩) (i.2 m)⟩
    exact (i.1 _ _ (a.1 ▸ Option.mem_toList.1 e)).imp_right And.right
/-- The look at a sum leaves the book, or the sum of an attempt is complete. -/
theorem sum_book (b : Prep) (n : Memo) (B) (a : rounds.At) (σ) : ∀ r ∈ (srvK g Q (n.sum bad b B a) σ).support, r.2.2 = σ.2 ∨
    Memo.Known b a ∧ (B.look bad (.sum a)).1.isSome ∧ ∃ k msg, a.1.attempt = some (k, msg) ∧ Gains a.1.sid k msg a.1.view σ.2 r.2.2 := by
  have calm {q : Cored (Option Val × Memo)} {r} (hr : r ∈ (srvK g Q q σ).support) (h : q.Calls loudC 0) : r.2.2 = σ.2 :=
    (srvK_calm h (Core.leaves_true _) σ r hr).2
  unfold Memo.sum
  split
  swap; · exact fun r hr => .inl (calm hr trivial)
  rename_i v e
  split_ifs with kn
  swap; · exact fun r hr => .inl (calm hr trivial)
  unfold Memo.message
  split
  · rename_i k msg q
    split_ifs
    swap; · exact fun r hr => .inl (calm hr trivial)
    exact fun r hr => .inr ⟨kn, by rw [e]; rfl, k, msg, q, (srvK_keeps gains_note (online_asks _ _ _ _ _ _ _ _ (List.suffix_refl _) _).map
      (Core.leaves_true _) σ ⟨fun _ _ => .inl, fun _ => .inl⟩ r hr).2⟩
  all_goals exact fun r hr => .inl (calm hr trivial)
end Block.Late
