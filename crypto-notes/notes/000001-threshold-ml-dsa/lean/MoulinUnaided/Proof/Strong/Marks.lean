import MoulinUnaided.Proof.Strong.Core
import MoulinUnaided.Proof.Released.ToCore
/-! # A mark that the core answered was released by each honest signer -/
noncomputable section
namespace MoulinUnaided.Strong
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore Finset
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Core (Secrets Public)
open Released (srvK Stays Did Picks Late Longer un grow ideal_grew ideal_stays leaves_and)
variable {g : Table} {Q : Caps} {α β : Type} {bad : ℕ → Prop}

/-! ## The core with both books -/
abbrev Books := ((Public × Secrets) × Released.Book) × Book
def both2 (Q : Caps) (x : Core.Call) (σ : Books) : Prog Oracle Oracle.Answer (x.Reply × Books) := do
  let e ← mark σ.1.1.1 x; let y ← Core.answer Q x σ.1.1
  pure (y.1, (y.2, σ.1.2.note x y.1), σ.2.note e x y.1)
def srv2 (g : Table) (Q : Caps) (q : Cored α) (σ : Books) : PMF (α × Books) := fixed g (q.serve (both2 Q) σ)
theorem fix_both2 (x σ) : fixed g (both2 Q x σ) = (fixed g (Core.answer Q x σ.1.1)).map fun y =>
    (y.1, (y.2, σ.1.2.note x y.1), σ.2.note (markAt g σ.1.1.1 x) x y.1) := by
  rw [both2, Core.fix_bind, fix_mark, PMF.pure_bind, Core.fix_bind]; rfl
theorem srv2_ask (x) (k : x.Reply → Cored α) (σ) : srv2 g Q (.ask x k) σ = (fixed g (both2 Q x σ)).bind fun y => srv2 g Q (k y.1) y.2 :=
  Core.fix_bind g (both2 Q x σ) _
theorem srv2_fst (q : Cored α) (σ) : (srv2 g Q q σ).map (fun r => (r.1, r.2.1)) = srvK g Q q σ.1 := by
  induction q generalizing σ with
  | ret a => exact PMF.pure_map ..
  | draw d k ih => exact (PMF.map_bind ..).trans (congrArg d.bind (funext fun b => ih b σ))
  | ask x k ih =>
    rw [srv2_ask, show srvK g Q (.ask x k) σ.1 = _ from Core.fix_bind g (Released.answer Q x σ.1) _, Released.answer, Core.fix_map, fix_both2,
      PMF.map_bind, PMF.bind_map, PMF.bind_map]
    exact congrArg _ (funext fun y => ih y.1 _)
theorem serve_snd (q : Cored α) (σ : Books) :
    (fun r => (r.1, r.2.1.1, r.2.2)) <$> q.serve (both2 Q) σ = q.serve (answer Q) (σ.1.1, σ.2) :=
  serve_abs (h := both2 Q) (h' := answer Q) (fun σ => (σ.1.1, σ.2)) (fun x s => by simp only [both2, answer, _root_.map_bind, map_pure]) q σ
theorem srv2_map (f : α → β) (q : Cored α) (σ) : srv2 g Q (f <$> q) σ = (srv2 g Q q σ).map fun r => (f r.1, r.2) := by
  rw [srv2, serve_map, Core.fix_map]; rfl
theorem srv2_keeps {c : Core.Call → Bool} {I : Books → Prop} (hI : ∀ x σ, c x = false → I σ → ∀ y ∈ (fixed g (both2 Q x σ)).support, I y.2)
    {P : α → Prop} {q : Cored α} (h : q.Calls c 0) (l : Leaves P q) : ∀ σ, I σ → ∀ r ∈ (srv2 g Q q σ).support, P r.1 ∧ I r.2 := by
  induction q with
  | ret a => intro σ i r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨l, i⟩
  | draw d k ih => intro σ i r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) (l b) σ i r hr
  | ask x k ih =>
    intro σ i r hr
    rw [srv2_ask] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih y.1 ((h.2 _).mono (Nat.sub_le ..)) (l _) _ (hI _ _ (by have := h.1; cases e : c x <;> simp_all) i y hy) r hr
/-- The calls that write the book of marks. -/
def loud : Core.Call → Bool | .test .. | .respond .. => true | _ => false
theorem srv2_calm {P : α → Prop} {q : Cored α} (h : q.Calls loud 0) (l : Leaves P q) (σ) :
    ∀ r ∈ (srv2 g Q q σ).support, P r.1 ∧ r.2.2 = σ.2 :=
  srv2_keeps (I := (·.2 = σ.2)) (fun x s e i y hy => by
    rw [fix_both2] at hy
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    cases x <;> first | exact i | cases e) h l σ rfl
open Prog.Calls in
theorem ideal_calm (c y) (hy : ∀ a, y ≠ .inr (.inr (.sum a))) (s) : ((MoulinUnaided.shadow Q).ideal bad c (.inl y) s).Calls loud 0 := by
  have one (x : Core.Call) (h : loud x = false) : (Common.call x : Cored _).Calls loud 0 := call_zero h 0
  obtain ⟨⟨p, n⟩, B⟩ := s
  have checks (x) : (Memo.checks bad p B x n).Calls loud 0 := by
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
/-- Sessions, drawn parts and sent messages stay. -/
def Lasts (s s' : (MoulinUnaided.shadow Q).Shared) : Prop := Stays s.1.1 s'.1.1 ∧ ∀ a j, (s.2.sent a j).isSome → (s'.2.sent a j).isSome
theorem Lasts.refl (s : (MoulinUnaided.shadow Q).Shared) : Lasts s s := ⟨.refl _, fun _ _ => id⟩
theorem Lasts.trans {s s' s'' : (MoulinUnaided.shadow Q).Shared} (a : Lasts s s') (b : Lasts s' s'') : Lasts s s'' :=
  ⟨⟨fun _ _ q => b.1.1 _ _ (a.1.1 _ _ q), fun _ _ q => b.1.2 _ _ (a.1.2 _ _ q)⟩, fun _ _ q => b.2 _ _ (a.2 _ _ q)⟩
theorem ideal_lasts (c y s) : Leaves (fun r => Lasts s r.2) ((MoulinUnaided.shadow Q).ideal bad c (.inl y) s) :=
  Released.leaves_imp (leaves_and (ideal_grew c y s) (ideal_stays c y s)) fun _ h => ⟨h.2, h.1.2⟩
theorem party_calm {i} (p : Party α) : ∀ s, ((inShadow Q p).serve ((MoulinUnaided.shadow Q).link bad i) s).Calls loud 0 ∧
    Leaves (fun r => Lasts s r.2) ((inShadow Q p).serve ((MoulinUnaided.shadow Q).link bad i) s) := by
  induction p with
  | ret a => exact fun s => ⟨trivial, .refl s⟩
  | draw d k ih => exact fun s => ⟨fun b => (ih b s).1, fun b => (ih b s).2⟩
  | ask y k ih =>
    intro s
    have one (w : (MoulinUnaided.scheme Q).Ask) (k : (MoulinUnaided.scheme Q).Ans w → Party α) (hw : ∀ a, w ≠ .inr (.inr (.sum a)))
        (ih : ∀ v s, ((inShadow Q (k v)).serve ((MoulinUnaided.shadow Q).link bad i) s).Calls loud 0 ∧
          Leaves (fun r => Lasts s r.2) ((inShadow Q (k v)).serve ((MoulinUnaided.shadow Q).link bad i) s)) :
        let q := (MoulinUnaided.shadow Q).ideal bad (some i) (.inl w) s >>= fun r => (inShadow Q (k r.1)).serve ((MoulinUnaided.shadow Q).link bad i) r.2
        q.Calls loud 0 ∧ Leaves (fun r => Lasts s r.2) q :=
      ⟨Prog.Calls.bind (ideal_calm _ w hw s) (b := 0) fun r => (ih _ _).1,
        Hop.leaves_bind (ideal_lasts _ w s) fun r a => Released.leaves_imp (ih _ _).2 fun _ => a.trans⟩
    rcases y with (z | y) | y
    · exact ⟨⟨le_rfl, fun v => (ih v s).1⟩, fun v => (ih v s).2⟩
    · exact one (.inl y) k nofun ih
    · exact one (.inr (.inl y)) k nofun ih

/-! ## The look at a sum -/
def Asked (sid : ℕ) (k : Slot) (msg : Bytes) (L : List In) : Core.Call → Prop
  | .commit s a m => (s, a) = (sid, k) ∧ m = msg
  | .test s a W => (s, a) = (sid, k) ∧ ∃ L', .W W :: L' <:+ L
  | .mask s a _ => (s, a) = (sid, k)
  | .respond s a .. => (s, a) = (sid, k) ∧ ∃ σ L', .sum σ :: L' <:+ L
  | _ => False
open Prog.Calls in
theorem online_asked (p B sid t k msg L₀) (L : List In) (h : L <:+ L₀) (n) :
    (Memo.online bad p B sid t k msg L n).Calls (fun y => decide (¬ Asked sid k msg L₀ y)) 0 := by
  have one (x : Core.Call) (h : Asked sid k msg L₀ x) : (Common.call x : Cored _).Calls (fun y => decide (¬ Asked sid k msg L₀ y)) 0 :=
    call_zero (o := fun y => decide (¬ Asked sid k msg L₀ y)) (decide_eq_false (not_not.2 h)) 0
  have once {β : Type} (o : Option Val) (f : Val → β) {q : Cored β} (h : q.Calls (fun y => decide (¬ Asked sid k msg L₀ y)) 0) :
      (o.elim q fun x => Pure.pure (f x)).Calls (fun y => decide (¬ Asked sid k msg L₀ y)) 0 := by cases o; exacts [h, trivial]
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
    exacts [once _ _ (one (.test ..) ⟨rfl, _, h⟩).map, once _ _ (one (.mask ..) rfl).map, once _ _ (one (.respond ..) ⟨rfl, _, _, h⟩).map, trivial]
/-- A mark of the message, picked on a value W in the view. -/
def Made (g : Table) (key : Key) (pub : Digits) (msg : Bytes) (L : List In) (e : Bytes × Bytes) : Prop :=
  e.1 = msg ∧ ∃ W L' p, .W W :: L' <:+ L ∧ pickAt g key msg (unpack W + pub) = some p ∧ p.ct = e.2
def Gains (g : Table) (key : Key) (pub : Digits) (sid : ℕ) (k : Slot) (msg : Bytes) (L : List In) (B B' : Book) : Prop :=
  (∀ x e, B'.marked x = some e → B.marked x = some e ∨ x = (sid, k) ∧ Made g key pub msg L e) ∧
    ∀ e ∈ B'.answered, e ∈ B.answered ∨ (∃ σ L', .sum σ :: L' <:+ L) ∧ (B.marked (sid, k) = some e ∨ Made g key pub msg L e)
theorem pickAt_eq (key msg w) : Core.pickAt g key msg w = pickAt g key msg w :=
  (PMF.mem_support_pure_iff ..).1 ((Core.fix_pickOn g key msg w).symm.trans (OnCore.fix_pickOn key msg w) ▸ (PMF.mem_support_pure_iff ..).2 rfl)
attribute [local irreducible] Core.pickOn Core.pickAt pickAt unpack in
theorem gains_step {key old z pub d dw sid k msg L B} (x σ) (h : decide (¬ Asked sid k msg L x) = false)
    (i : σ.1.1.1.key = some key ∧ σ.1.1.1.batch sid = some (old, z, pub, .ready d dw) ∧ (∀ m, σ.1.1.1.tries sid k = .opened m → m = msg) ∧
      Gains g key (pub k) sid k msg L B σ.2) : ∀ y ∈ (fixed g (both2 Q x σ)).support, y.2.1.1.1.key = some key ∧
      y.2.1.1.1.batch sid = some (old, z, pub, .ready d dw) ∧ (∀ m, y.2.1.1.1.tries sid k = .opened m → m = msg) ∧
      Gains g key (pub k) sid k msg L B y.2.2 := by
  have a := not_not.1 (of_decide_eq_false h)
  obtain ⟨⟨⟨p, u⟩, K⟩, B'⟩ := σ
  obtain ⟨k1, k2, k3, k4⟩ := i
  dsimp only at k1 k2 k3 k4
  intro y hy
  rw [fix_both2] at hy
  obtain ⟨y, hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have set (st : Core.TryStage) (h : ∀ m, st = .opened m → m = msg) : ∀ m, (p.setTry sid k st).tries sid k = .opened m → m = msg := by
    rwa [Core.Public.setTry_self]
  have core : y.2.1.key = p.key ∧ y.2.1.batch = p.batch ∧ ∀ m, y.2.1.tries sid k = .opened m → m = msg := by
    refine Core.fix_leaves g (P := fun y : x.Reply × Public × Secrets => y.2.1.key = p.key ∧ y.2.1.batch = p.batch ∧
      ∀ m, y.2.1.tries sid k = .opened m → m = msg) ?_ y hy'
    cases x <;> try exact a.elim
    all_goals simp only [Core.answer]
    · obtain ⟨⟨⟩, rfl⟩ := a
      refine Core.leaves_pure ?_; split
      · split_ifs; exacts [⟨rfl, rfl, set _ fun _ e => by cases e; rfl⟩, ⟨rfl, rfl, k3⟩]
      · exact ⟨rfl, rfl, k3⟩
    · obtain ⟨⟨⟩, -⟩ := a
      split
      · refine Core.leaves_seq _ fun r => ?_
        cases r <;> exact ⟨rfl, rfl, set _ nofun⟩
      · exact ⟨rfl, rfl, k3⟩
    · cases a; refine Core.leaves_pure ?_; split; exacts [⟨rfl, rfl, set _ nofun⟩, ⟨rfl, rfl, k3⟩]
    · obtain ⟨⟨⟩, -⟩ := a; refine Core.leaves_pure ?_; split; exacts [⟨rfl, rfl, set _ nofun⟩, ⟨rfl, rfl, k3⟩]
  refine ⟨core.1.trans k1, (congrFun core.2.1 _).trans k2, core.2.2, ?_⟩
  obtain ⟨r, s⟩ := y
  cases x <;> try exact k4
  · cases r; · exact k4
    obtain ⟨⟨⟩, L', suf⟩ := a
    refine ⟨fun x e q => ?_, k4.2⟩
    by_cases c : x = (sid, k)
    swap; · exact k4.1 x e ((update_of_ne c ..).symm.trans q)
    subst c
    have q := (update_self ..).symm.trans q
    simp only [markAt, k1, k2] at q
    split at q
    swap; · cases q
    rename_i e1 e2
    cases e1; cases k3 _ e2
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 q
    exact .inr ⟨rfl, rfl, _, L', p, suf, (pickAt_eq ..).symm.trans hp, rfl⟩
  · cases r; · exact k4
    refine ⟨k4.1, fun e he => (List.mem_append.1 he).elim (fun q => .inr ⟨a.2, ?_⟩) (k4.2 e)⟩
    exact (k4.1 _ _ (a.1 ▸ Option.mem_toList.1 q)).imp_right And.right

/-! ## The invariant -/
structure Marks (g : Table) (bad : ℕ → Prop) (J : Joint) (B : Book) (w : Log (Released.scheme Q)) : Prop where
  marked : ∀ sid k e, B.marked (sid, k) = some e → ∃ t L, J.Drawn sid t ∧ J.Sent (t.lead bad) sid k e.1 L ∧
    ∃ W L' p, .W W :: L' <:+ L ∧ Picks g bad J sid t k e.1 W p ∧ p.ct = e.2
  answered : ∀ e ∈ B.answered, ∃ sid old h S z k, J.Drawn sid (.batch old h S z) ∧
    ∀ j ∈ S, ¬ bad j → Did w j ⟨h, S, e.1, .attempt sid k⟩ e.2
variable {J J' : Joint} {B B' : Book} {w w' : Log (Released.scheme Q)}
theorem Marks.grows (M : Marks g bad J B w) (e : Stays J.b J'.b) (s : ∀ a j, (J.B.sent a j).isSome → (J'.B.sent a j).isSome)
    (l : Longer w w') : Marks g bad J' B w' := by
  refine ⟨fun sid k x q => ?_, fun x q => ?_⟩
  · obtain ⟨t, L, d, ⟨t', S, u⟩, W, L', p, a, b, c⟩ := M.marked sid k x q
    exact ⟨t, L, e.keeps d, ⟨t', S, s _ _ u⟩, W, L', p, a, e.picks d b, c⟩
  · obtain ⟨sid, o, h, S, z, k, d, a⟩ := M.answered x q
    exact ⟨sid, o, h, S, z, k, e.keeps d, fun j hj n => (a j hj n).mono l⟩
/-- The look at a sum. -/
theorem Marks.sum {s st K} (F : J.Inv g bad Q s) (L : Late g bad J st K w) (M : Marks g bad J B w) (a : rounds.At) :
    ∀ r ∈ (srv2 g Q (J.n.sum bad J.b J.B a) (((J.p, J.u), K), B)).support, Marks g bad J r.2.2 w := by
  have calm {q : Cored (Option Val × Memo)} {r} (hr : r ∈ (srv2 g Q q (((J.p, J.u), K), B)).support) (h : q.Calls loud 0) :
      Marks g bad J r.2.2 w := (srv2_calm h (Core.leaves_true _) _ r hr).2 ▸ M
  unfold Memo.sum
  split
  swap; · exact fun r hr => calm hr trivial
  rename_i v full
  split_ifs with kn
  swap; · exact fun r hr => calm hr trivial
  unfold Memo.message
  split
  rotate_left
  · exact fun r hr => calm hr trivial
  · exact fun r hr => calm hr trivial
  · exact fun r hr => calm hr trivial
  rename_i k msg q
  split_ifs
  swap; · exact fun r hr => calm hr trivial
  intro r hr
  obtain ⟨⟨sid, t, att, V⟩, S⟩ := a
  obtain rfl : S = t.S := congrArg Prod.snd kn.1
  obtain rfl : att = _ := q
  have all := total_some (bad := bad) (Option.isSome_of_mem full)
  have lead := all _ (Task.Fit.honest (F.started.fit _ _ kn.2))
  have sent : J.Sent (t.lead bad) sid k msg V := ⟨_, _, lead⟩
  obtain ⟨-, -, d, old, h, S, z, D, dw, (rfl : t = _), -, -, path⟩ := F.board.sent _ _ lead
  have G : Going g bad s J sid old h S z k msg V := ⟨d, sent, fun j hj hon => by
    obtain ⟨-, -, -, _, _, _, _, _, _, e, u, -⟩ := F.board.sent _ _ (all j (mem_filter.2 ⟨hj, hon⟩))
    cases e; exact u⟩
  obtain ⟨D', dw', -, ready, key⟩ := G.ready F
  obtain ⟨-, -, -, -, g₁, g₂⟩ := srv2_keeps gains_step (online_asked _ _ _ _ _ _ _ _ (List.suffix_refl _) _).map (Core.leaves_true _)
    (((J.p, J.u), K), B) ⟨key, ready, fun m e => by
      rcases G.path F with p | ⟨La, -, -, u, -⟩
      · cases e.symm.trans p.1
      · have := e.symm.trans u
        unfold stageAt at this; split at this <;> cases this; rfl, fun _ _ => .inl, fun _ => .inl⟩ r hr
  refine ⟨fun sid' k' e q => (g₁ _ _ q).elim (M.marked _ _ _) ?_, fun e he => (g₂ e he).elim (M.answered e) ?_⟩
  · rintro ⟨c, rfl, u⟩; cases c; exact ⟨_, V, d, sent, u⟩
  rintro ⟨⟨σ, V', suf⟩, he⟩
  cases path.suffix suf (List.cons_ne_nil _ _) with
  | @four W v _ _ =>
    obtain rfl : V = _ := (suf.eq_of_length_le (by cases path <;> simp)).symm
    obtain ⟨rfl, W', L', p, suf', pk, ct⟩ : Made g h.key (J.pub g bad sid (.batch old h S z) k) msg [.sum σ, .v v, .W W, .loaded D dw] e :=
      he.elim (fun c => by
        obtain ⟨t', L₁, d', u, W', L', p, a, b, ct⟩ := M.marked _ _ _ c
        obtain rfl := d'.1.unique d.1
        obtain ⟨m, cmp⟩ := F.board.path _ _ _ _ _ _ _ u sent
        refine ⟨m, W', L', p, cmp.elim a.trans fun q => ?_, m ▸ b, ct⟩
        obtain ⟨_, _, u⟩ := u
        obtain ⟨-, -, -, _, _, _, _, _, _, -, -, -, path'⟩ := F.board.sent _ _ u
        exact (q.eq_of_length_le (by cases path' <;> simp)).symm ▸ a) id
    obtain rfl : W' = W := by simpa using suf'.subset List.mem_cons_self
    refine ⟨sid, old, h, S, z, k, d, fun j hj hon => ?_⟩
    obtain ⟨_, _, _, _, p', W'', d'', mem', pk', u⟩ := L.four _ _ (all j (mem_filter.2 ⟨hj, hon⟩)) _ _ _ _ rfl rfl
    cases d.1.unique d''.1
    obtain rfl : W'' = W' := by simpa using mem'
    cases pk.symm.trans pk'
    exact ct ▸ u
theorem longer_grow (st x r) : Longer w (grow (S := MoulinUnaided.scheme Q) st w x r) := by
  cases x <;> try exact ⟨fun _ _ _ => id, fun _ _ _ => id⟩
  cases r
  exacts [⟨fun _ _ _ => id, fun _ _ _ => id⟩, ⟨fun _ _ _ q => Released.started_add.2 (.inl q), fun _ _ _ q => Released.noted_add.2 (.inl q)⟩]
theorem marks_move {z : Both Q} {K} (F : Fine g bad z) (L : Late g bad z.joint z.1.state K w) (M : Marks g bad z.joint B w)
    (x : Move (Released.scheme Q)) : ∀ r ∈ (srv2 g Q (MoulinUnaided.coreHost Q (un x) z.1) ((z.2, K), B)).support,
      Marks g bad (Both.joint (r.1.2, r.2.1.1)) r.2.2 (grow z.1.state w x r.1.1) := by
  have e : z.1.log.Corrupt = bad := down_corrupt.symm.trans F.log.corrupt
  have calm {r} (hr : r ∈ (srv2 g Q (MoulinUnaided.coreHost Q (un x) z.1) ((z.2, K), B)).support) (c : (MoulinUnaided.coreHost Q (un x) z.1).Calls loud 0)
      (l : Leaves (fun r => Lasts z.1.shared r.2.shared) (MoulinUnaided.coreHost Q (un x) z.1)) :
      Marks g bad (Both.joint (r.1.2, r.2.1.1)) r.2.2 (grow z.1.state w x r.1.1) := by
    obtain ⟨a, b⟩ := srv2_calm c l _ r hr
    rw [b]; exact M.grows a.1 a.2 (longer_grow ..)
  intro r hr
  cases x with
  | oracle y => exact calm hr ⟨le_rfl, fun _ => trivial⟩ fun _ => .refl _
  | corrupt i =>
    refine calm hr ?_ ?_ <;> simp only [MoulinUnaided.coreHost, MoulinUnaided.toShadow] <;> erw [serve_call] <;>
      simp only [Model.answer, capped, Model.static, false_and, if_false]
    exacts [trivial, .refl _]
  | ideal c y =>
    have q : MoulinUnaided.coreHost Q (un (.ideal c y)) z.1 = if ∀ i ∈ c, bad i then (fun r => (some r.1, { z.1 with shared := r.2 })) <$>
        (MoulinUnaided.shadow Q).ideal bad c (.inl y) z.1.shared else pure (none, z.1) := by
      simp only [MoulinUnaided.coreHost, MoulinUnaided.toShadow]; erw [serve_call]; rw [← e]; rfl
    by_cases h : ∀ i ∈ c, bad i
    swap; · exact calm hr (by rw [q, if_neg h]; trivial) (by rw [q, if_neg h]; exact .refl _)
    have l : Leaves (fun r => Lasts z.1.shared r.2.shared) (MoulinUnaided.coreHost Q (un (.ideal c y)) z.1) := by
      rw [q, if_pos h]; exact Hop.leaves_bind (ideal_lasts ..) fun _ => id
    by_cases n : ∀ a, y ≠ .inr (.inr (.sum a))
    · exact calm hr (by rw [q, if_pos h]; exact (ideal_calm c y n _).map) l
    push Not at n
    obtain ⟨a, rfl⟩ := n
    have s := (srv2_keeps (c := fun _ => false) (I := fun _ => True) (fun _ _ _ _ _ _ => trivial) (Prog.Calls.none _ 0) l _ trivial r hr).1
    rw [q, if_pos h, srv2_map] at hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    erw [srv2_map] at hv
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    exact (M.sum F.inv L a u hu).grows s.1 s.2 (longer_grow ..)
  | step i n x =>
    have q : MoulinUnaided.coreHost Q (un (.step i n x)) z.1 = (capped (MoulinUnaided.shadow Q) Q).answer (.step i n x) z.1 := by
      simp only [MoulinUnaided.coreHost, MoulinUnaided.toShadow]; erw [serve_call]
    have t (u : Shown) (s) : ((tailShadow Q u).serve ((MoulinUnaided.shadow Q).link bad i) s).Calls loud 0 ∧
        Leaves (fun r => Lasts s r.2) ((tailShadow Q u).serve ((MoulinUnaided.shadow Q).link bad i) s) := by
      obtain ⟨⟨_ | ⟨sid, sd, l⟩, l'⟩, m'⟩ := u <;> exact ⟨trivial, .refl _⟩
    have one : let p := ((MoulinUnaided.shadow Q).step i n x () (z.1.state i)).serve ((MoulinUnaided.shadow Q).link z.1.log.Corrupt i) z.1.shared
        p.Calls loud 0 ∧ Leaves (fun r => Lasts z.1.shared r.2) p := by
      rw [e, step_shadow, serve_seq]
      exact ⟨Prog.Calls.bind (b := 0) (party_calm _ _).1 fun _ => (t _ _).1,
        Hop.leaves_bind (party_calm _ _).2 fun _ a => Released.leaves_imp (t _ _).2 fun _ => a.trans⟩
    refine calm hr ?_ ?_ <;> rw [q] <;> simp only [Model.answer] <;> split_ifs
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind (b := 0) one.1 fun _ => trivial
    · trivial
    · exact Core.leaves_seq _ fun _ => Hop.leaves_bind one.2 fun _ => id
    · exact .refl _
end MoulinUnaided.Strong
