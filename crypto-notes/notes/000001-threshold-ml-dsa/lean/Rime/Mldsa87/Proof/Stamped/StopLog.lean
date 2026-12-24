import Rime.Mldsa87.Proof.Stamped.SplitBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Cnt
open Classical Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
section
variable {I Q Z α σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
  (h : (x : Q) → σ → Prog Z V (R x × σ)) (A : I → Prog Q R α) (watch : Z → Bool)
theorem logged_le (T : Tools) (o : Q → Bool) (l : α → σ → Prog Z V Bool) (fin : Seen V → Prop) (Inv : σ → Seen V → Prop)
    (first : Leaves (fun r => Inv r.1.2 r.2) (f.serve (logger watch) []))
    (ora : ∀ x s L, o x → Inv s L → Leaves (fun r => Inv r.2 L) (h x s))
    (step : ∀ x s L, ¬ o x → Inv s L → Leaves (fun r => Inv r.1.2 r.2) ((h x s).serve (logger watch) L))
    (last : ∀ a s L, Inv s L → Leaves (fun r => r.1 → fin r.2) ((l a s).serve (logger watch) L)) :
    (Game.on ν f h l).chance A ≤ ((Game.on ν f h l).logged o watch fun _ _ L => fin L).chance A := by
  rw [← (T.collides I Q α R (Game.on ν f h l) o watch A).1]
  simp only [Game.logged, Game.on, raise_lower]
  refine on_le_inv ν _ _ (fun a (s : σ × Seen V) => (l a s.1).serve (logger watch) s.2) A (fun s => Inv s.1 s.2) _ _
    (leaves_bind first fun _ i => i) (fun x s i => ?_) fun a s i => leaves_imp (last a s.1 s.2 i) fun r hr e => ?_
  · split_ifs with e
    · exact leaves_bind (ora x s.1 s.2 e i) fun _ i => i
    · exact leaves_bind (step x s.1 s.2 e i) fun _ i => i
  · exact @decide_eq_true _ (propDecidable _) (hr (@of_decide_eq_true _ (propDecidable _) e))
end
variable {ρ : Row} {W : World ρ.n} {α β : Type} (C' : PieceSet (Gs ρ W))

def watchL : Low ρ W → Bool | .s x => marked x | .f _ | .tok _ | .dig _ => true | _ => false
def markL : (z : Low ρ W) → z.Ans → Dig | .s x, v => mark x v | .f _, o => B.take 64 o | .tok _, d | .dig _, d => d | _, _ => 0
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
theorem seen_reads (b : Book ρ W) (x : Pt ρ W) (L : Log ρ W) :
    Leaves (fun r => L ⊆ r.2 ∧ (marked x ∧ ¬ b.written x → ∃ y, ⟨.s x, y⟩ ∈ r.2 ∧ mark x y = mark x r.1))
      ((reads call true false b x).serve (logger watchL) L) := by
  cases x with
  | commit gid i sd =>
    simp only [reads]
    rcases e : b.cells ((gid, i), sd) with _ | v
    · exact fun y _ => ⟨List.subset_cons_self _ _, fun _ => ⟨y, List.mem_cons_self, rfl⟩⟩
    · exact ⟨fun _ h => h, fun h => (h.2 (by simp [Book.written, e])).elim⟩
  | stamp gid S cms total pads =>
    simp only [reads]
    rcases e : b.stamps (.stamp gid S cms total pads) with _ | v
    · exact fun y => ⟨List.subset_cons_self _ _, fun _ => ⟨y, List.mem_cons_self, rfl⟩⟩
    · exact ⟨fun _ h => h, fun h => (h.2 (by simp [Book.written, e])).elim⟩
  | digits => exact fun _ => ⟨fun _ h => h, fun h => nomatch h.1⟩
  | offset => exact fun _ => ⟨fun _ h => h, fun h => nomatch h.1⟩
  | _ => exact fun y => ⟨List.subset_cons_self _ _, fun _ => ⟨y, List.mem_cons_self, rfl⟩⟩
theorem cov_look (x : Pt ρ W) : Cov (look salted x) := ⟨fun K L c => by
  show Leaves _ (((reads call true false K.book x).bind _).serve _ _)
  rw [Law.serve_bind]
  refine leaves_bind (seen_reads K.book x L) fun r a => ?_
  show Held (if _ then _ else _) r.2
  split_ifs with e
  · obtain ⟨y, m, q⟩ := a.2 e
    exact q ▸ (c.mono a.1).note (z := .s x) m
  · exact c.mono a.1⟩
theorem cov_onF (p : P α) : Cov (onF (salted (ρ := ρ) (W := W)) p) := ⟨fun K L c => by
  induction p generalizing K L with
  | ret a => exact c
  | draw q k ih => exact fun b => ih b K L c
  | ask y k ih => exact fun o => ih o _ _ (c.push (.f y) o)⟩
theorem cov_offer : Cov (offer (salted (ρ := ρ) (W := W))) := by
  unfold offer; exact cov_bind (cov_up _) fun _ => cov_look _
theorem cov_plan (g i a c) : Cov ((salted (ρ := ρ) (W := W)).plan g i a c) := ⟨fun K L h => by
  show Leaves _ ((planning call (fun _ y => call (Low.f y)) g i a c K).serve _ _)
  unfold planning
  split_ifs
  · intro o
    show Leaves _ (((slots call K.book g.gid i a c.cms).bind _).serve _ (⟨.f g.pk.encode, o⟩ :: L))
    rw [Law.serve_bind]
    refine leaves_bind (leaves_logger watchL (leaves_true _) _) fun r s d e he => ?_
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨d, List.mem_cons_self, rfl⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨o, List.mem_cons_of_mem _ (s.2 List.mem_cons_self), rfl⟩
    · exact (h.mono fun _ m => List.mem_cons_of_mem _ (s.2 (List.mem_cons_of_mem _ m))) e he
  · exact h⟩
theorem cov_share (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (a : Tok ρ W) (ct X : Dig)
    (u : Fin 64 → B 8) (j : Fin ρ.K) (d : Digits ρ) (ch : Challenge) : Cov (share salted i E k a ct X u j d ch) := by
  rw [share]
  refine cov_ite (cov_bind (cov_look _) fun lab => ?_) (cov_pure _)
  generalize bare a.body j d ch _ + _ = v
  exact cov_keep fun K => leaves_bind (P := fun r => r.2 = K) (leaves_map _ fun _ => rfl) fun r e => congrArg Kept.log e
theorem cov_answers (g i E k a total D mu ct d) : Cov (answers (salted (ρ := ρ) (W := W)) g i E k a total D mu ct d) := by
  unfold answers
  refine cov_bind (cov_each fun _ => cov_look _) fun _ => cov_bind (cov_onF _) fun _ => cov_bind (cov_look _) fun _ =>
    cov_bind (cov_up _) fun _ => cov_bind (cov_each fun _ => cov_elim (cov_pure _) fun _ => ?_) fun _ => cov_pure _
  apply cov_share
theorem cov_step (g i E k room n x l) : Cov (step (salted (ρ := ρ) (W := W)) g i E k room n x l) := by
  cases x with
  | offer => rw [step]; exact cov_ite (cov_bind cov_offer fun _ => cov_pure _) (cov_pure _)
  | commit u salt S =>
    rw [step]
    split_ifs with h
    · refine cov_bind (cov_up _) fun _ => cov_elim (cov_pure _) fun b => ⟨fun K L c y => ?_⟩
      exact (cov_bind cov_offer fun _ => cov_pure _).run _ _ (c.push (.tok ⟨n, h.1⟩) y)
    · exact cov_pure _
  | bind u cms total =>
    rw [step]
    split
    · exact cov_ite (cov_ite (cov_bind (cov_plan ..) fun _ => cov_bind (cov_keep fun _ => rfl) fun _ => cov_bind (cov_up _) fun _ =>
        cov_bind (cov_keep fun _ => rfl) fun _ => cov_pure _) (cov_pure _)) (cov_pure _)
    · exact cov_pure _
  | sign u sd ctr ctx M =>
    rw [step]
    split
    · refine cov_ite (cov_bind (cov_each fun _ => cov_ite (cov_look _) (cov_pure _)) fun _ => cov_ite ?_ (cov_pure _)) (cov_pure _)
      refine cov_bind (cov_look _) fun _ => cov_bind (cov_onF _) fun _ => cov_bind (cov_look _) fun _ =>
        cov_bind (cov_keep fun _ => rfl) fun _ => cov_ite ?_ (cov_pure _)
      refine cov_bind (cov_each fun _ => cov_look _) fun _ => cov_ite ?_ (cov_pure _)
      exact cov_bind (cov_up _) fun _ => cov_ite (cov_pure _) (cov_bind (cov_answers ..) fun _ => cov_pure _)
    · exact cov_pure _
def ending {Q : Type} {R : Q → Type} (m : Sim ρ W R) (o : Dealt.Output) (s : State ρ W) : Prog Q R (Bool × Kept ρ W) :=
  if s.base.lost then pure (false, s.kept) else s.base.group.elim (pure (false, s.kept)) fun g =>
    onF m (verdict (Sg ρ W) .released call g.pk s.base.log o.1 o.2.1 o.2.2.1 o.2.2.2) s.kept
theorem final_eq {Q : Type} {R : Q → Type} (m : Sim ρ W R) (sharp o s) :
    final m sharp o s = (fun r => r.1 && (!sharp || decide r.2.Good)) <$> ending m o s := by
  unfold final ending
  split_ifs
  · rfl
  · cases s.base.group <;> rfl
theorem answer_keeps {Q : Type} {R : Q → Type} (m : Sim ρ W R) (x) (s : State ρ W) (e : ∀ i l free y, x ≠ .request i l free y) :
    Leaves (fun r => r.2.kept = s.kept) (answer C' m x s) := by
  cases x with
  | request i l free y => exact (e _ _ _ _ rfl).elim
  | _ => exact leaves_map _ fun _ => rfl
def judged (E : Bool × Kept ρ W → Bool) : Play ρ W :=
  Game.on (Low.law false) begin (answer C' salted) fun o s => E <$> ending salted o s
variable (T : Tools) (B : Player ρ W) (E : Bool × Kept ρ W → Bool)
include T
theorem judged_le (fin : Log ρ W → Prop) (hE : ∀ r L, Held r.2 L → E r → fin L) :
    (judged C' E).chance B ≤ ((judged C' E).logged isOra watchL fun _ _ L => fin L).chance B := by
  refine logged_le _ _ _ B watchL T isOra _ fin (fun (s : State ρ W) L => Held s.kept L) (fun _ _ _ _ he => nomatch he)
    (fun x s L o c => ?_) (fun x s L o c => ?_) fun a s L c => ?_
  · exact leaves_imp (answer_keeps C' salted x s fun _ _ _ _ e => by subst e; cases o) fun r e => e ▸ c
  · by_cases e : ∀ i l free y, x ≠ .request i l free y
    · exact leaves_imp (leaves_logger watchL (answer_keeps C' salted x s e) L) fun r a => a.1 ▸ c.mono a.2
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
    refine leaves_bind (P := fun r => Held r.1.2 r.2) ?_ fun r c e => hE r.1 r.2 c e
    unfold ending
    split_ifs
    · exact c
    · cases s.base.group with
      | none => exact c
      | some g => exact (cov_onF _).run _ L c
omit T in
theorem judged_profile : (judged C' E).Profile isOra (fun _ => false) fun _ => 2 := fun x s o => by
  cases x with
  | s x =>
    refine ⟨lower (reads call true false s.kept.book x), Hop.via_map _ _ _, fun _ => ?_⟩
    cases x with
    | commit gid i sd =>
      simp only [reads]
      cases s.kept.book.cells ((gid, i), sd) with
      | none => exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
      | some v => trivial
    | stamp gid S cms total pads =>
      simp only [reads]
      cases s.kept.book.stamps _ with
      | none => exact ⟨by omega, fun _ => trivial⟩
      | some v => trivial
    | _ => exact ⟨one_le_two, fun _ => trivial⟩
  | f y => exact ⟨call (Sum.inr (Low.f y)), rfl, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
  | _ => cases o
theorem judged_own {N : ℕ} (hN : Sends isOra B N) : (judged C' E).Own isOra (onSide watchL) B (mine ρ N) :=
  have few : (salted (ρ := ρ) (W := W)).Few fun _ => true := few_phase calls_inner false false
  (T.owns _ _ _ _ _ _ _ _ _ _ _ B N hN).1 _ _ (steps_of _ (fun _ => calls_lower _ calls_begin)
    (fun x s => calls_lower _ (calls_answer few C' x s)) fun a s => calls_lower _
      (Law.calls_map.2 (Law.calls_map.1 (final_eq salted false a s ▸ calls_final few false a s))))
variable {v : Gains} {N : ℕ} (hv : v.Bounds isOra B) (hN : Sends isOra B N)
include hv hN
theorem apart_le : (judged C' fun r => decide ¬ r.2.Apart).chance B ≤ v.collide 2 (mine ρ N) (1 / 2 ^ 512) := by
  let E : Bool × Kept ρ W → Bool := fun r => decide ¬ r.2.Apart
  have c := (T.collides _ _ _ _ (judged C' E) isOra watchL B).2 v 2 (mine ρ N) (judged_profile C' E) hv
  have sp : Spread (judged C' E) watchL markL (1 / 2 ^ 512) := fun z z' y' w _ _ => by
    cases z with
    | s x => exact mass_dig _ (mark x) (law_mark x w) _
    | f y => exact mass_dig _ (Rime.B.take 64) unif_head _
    | tok n => exact mass_dig _ id (PMF.map_id _) _
    | dig n => exact mass_dig _ id (PMF.map_id _) _
    | _ => cases w
  refine (judged_le C' T B E (fun L => ¬ Apart markL L) fun r L c e A => ?_).trans
    ((c.1 Dig markL _ (by positivity) sp).1 (judged_own C' T B E hN))
  have e : ¬ r.2.Apart := of_decide_eq_true e
  refine e fun a ha b hb ab => ?_
  obtain ⟨y, m, e⟩ := c a ha; obtain ⟨y', m', e'⟩ := c b hb
  exact A _ m _ m' (e.trans (ab.trans e'.symm))
def rare : (z : Low ρ W) → Set z.Ans | .f y => {o | Rime.B.take 64 o = fun i : Fin 64 => (y.take 64).getD i.val 0} | _ => ∅
theorem head_le : (judged C' fun r => decide ¬ ∀ y d, (Low.f y, d) ∈ r.2.log → y.take 64 ≠ d.bytes).chance B ≤
    max 0 (v.search 2 (mine ρ N) (1 / 2 ^ 512)) := by
  let E : Bool × Kept ρ W → Bool := fun r => decide ¬ ∀ y d, (Low.f y, d) ∈ r.2.log → y.take 64 ≠ d.bytes
  have c := (T.collides _ _ _ _ (judged C' E) isOra watchL B).2 v 2 (mine ρ N) (judged_profile C' E) hv
  have few (z : Low ρ W) (_ : watchL z) : (Low.law false z).toOuterMeasure (rare z) ≤ .ofReal (1 / 2 ^ 512) := by
    cases z with
    | f y => exact mass_dig _ (Rime.B.take 64) unif_head _
    | _ => exact (MeasureTheory.measure_empty (μ := PMF.toOuterMeasure _)).le.trans bot_le
  refine (judged_le C' T B E (fun L => ∃ a ∈ L, a.2 ∈ rare a.1) fun r L c e => ?_).trans
    (c.2 rare _ (by positivity) few (judged_own C' T B E hN))
  have e : ¬ ∀ y d, (Low.f y, d) ∈ r.2.log → y.take 64 ≠ d.bytes := of_decide_eq_true e
  push Not at e
  obtain ⟨y, d, m, q⟩ := e
  obtain ⟨o, m', q'⟩ := c _ m
  refine ⟨_, m', q'.trans (funext fun i => ?_)⟩
  show d i = _
  rw [q, Rime.B.bytes, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
end Rime.Mldsa87.Share.Cnt
