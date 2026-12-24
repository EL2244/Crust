import MoulinUnaided.Proof.Adaptive.Step
/-! # The steps of honest parties -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' : Board} {s : Pair} {σ' : CS} {n : Memo}
  {α β : Type}

theorem noDraw_seq {Z : Type} {V : Z → Type} {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)
theorem noDraw_each {Z : Type} {V : Z → Type} : ∀ (m : ℕ) (f : Fin m → Prog Z V α), (∀ i, NoDraw (f i)) → NoDraw (each m f)
  | 0, _, _ => trivial
  | m + 1, _, h => noDraw_seq (h 0) fun _ => noDraw_seq (noDraw_each m _ fun i => h i.succ) fun _ => trivial
theorem noDraw_call {Z : Type} {V : Z → Type} (z : Z) : NoDraw (call z : Prog Z V (V z)) := fun _ => trivial
theorem noDraw_pure {Z : Type} {V : Z → Type} (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem noDraw_map {Z : Type} {V : Z → Type} (f : α → β) {p : Prog Z V α} (hp : NoDraw p) : NoDraw (f <$> p) :=
  noDraw_seq hp fun _ => trivial
theorem noDraw_pick {Z : Type} {V : Z → Type} {hash : Bytes → Prog Z V Out} (h : ∀ x, NoDraw (hash x)) (A : Mat) (mu : Bytes)
    (w : Digits) : NoDraw (pick hash A mu w) := by
  unfold pick
  generalize hashPoint A mu w = pts
  generalize ranked A w = rk
  have e1 : NoDraw (each 16 fun j => take 48 <$> hash (pts j)) := by
    apply noDraw_each; intro j; exact noDraw_map _ (h _)
  have e2 (ct : Fin 16 → Bytes) : NoDraw (each 16 fun j => sampleInBall <$> hash (ct j)) := by
    apply noDraw_each; intro j; exact noDraw_map _ (h _)
  apply noDraw_seq e1; intro ct
  apply noDraw_seq (e2 ct); intro c
  exact noDraw_pure _
theorem noDraw_digest {Z : Type} {V : Z → Type} {hash : Bytes → Prog Z V Out} (h : ∀ x, NoDraw (hash x)) (k : PK) (m : Bytes) :
    NoDraw (digest hash k m) := by
  unfold digest
  generalize k.encode = e
  apply noDraw_seq (h _); intro a
  apply noDraw_seq (h _); intro c
  exact noDraw_pure _
theorem noDraw_pickOn {Z : Type} {V : Z → Type} {ask : (z : Oracle) → Prog Z V z.Answer} (h : ∀ z, NoDraw (ask z)) (key : Key)
    (msg : Bytes) (w : Digits) : NoDraw (Core.pickOn ask key msg w) := by
  unfold Core.pickOn
  apply noDraw_seq (h _); intro A
  apply noDraw_seq (noDraw_digest (hash := fun x => ask (.hash x)) (fun x => h _) _ _); intro mu
  exact noDraw_pick (hash := fun x => ask (.hash x)) (fun x => h _) A mu w
theorem pure_of_noDraw {p : Prog Oracle Oracle.Answer α} (h : NoDraw p) : ∃ o, fixed g p = .pure o := ⟨_, Hop.fixed_eval g h⟩
attribute [local irreducible] NoDraw Core.pickOn in
theorem pick_pure (key : Key) (msg : Bytes) (w : Digits) : ∃ o, fixed g (Core.pickOn call key msg w) = .pure o :=
  pure_of_noDraw (noDraw_pickOn (ask := call) (fun z => noDraw_call z) key msg w)

def link (Q : Caps) (bad : ℕ → Prop) (i : ℕ) :
    (y : Oracle ⊕ Ask) → Board × Pair → Prog Oracle Oracle.Answer (Two Oracle.Answer Ask.Ans y × Board × Pair)
  | .inl y, z => (·, z) <$> call y
  | .inr y, z => answer Q truth bad (some i) y z
theorem link_eq (bad : ℕ → Prop) (i : ℕ) : (scheme Q).link bad i = link Q bad i := by
  funext y z; cases y <;> rfl
def link' (Q : Caps) (bad : ℕ → Prop) (i : ℕ) :
    (y : Core.Call ⊕ Ask) → Board × Memo → Cored (Two Core.Call.Reply Ask.Ans y × Board × Memo)
  | .inl y, z => (·, z) <$> call y
  | .inr y, z => answer Q shadow bad (some i) y z
theorem via_core (q : Prog Oracle Oracle.Answer α) (σ' : CS) : lawWith (core Q g) (q.via viaCore) σ' = (fixed g q).map (·, σ') := by
  induction q with
  | ret a => simp only [Prog.via, lawWith, fixed, PMF.pure_map]
  | draw p k ih => simp only [Prog.via, lawWith, fixed, ih, PMF.map_bind]
  | ask x k ih =>
    show lawWith _ (viaCore x >>= fun r => (k r).via viaCore) _ = _
    rw [lawWith_seq, core_oracle, PMF.pure_bind, ih]; rfl
variable {i : ℕ}
theorem real_oracles (q : Prog Oracle Oracle.Answer α) (z : Board × Pair) :
    (onOracles (q.via call)).serve (link Q bad i) z = (·, z) <$> q := by
  rw [via_self, onOracles, serve_via]
  simp only [serve_call]
  exact (serve_still call q z).trans (by rw [via_self])
theorem shad_oracles (q : Prog Oracle Oracle.Answer α) (z : Board × Memo) :
    (onOracles (q.via viaCore)).serve (link' Q bad i) z = (·, z) <$> q.via viaCore := by
  rw [onOracles, serve_via]
  simp only [serve_call]
  exact (serve_still call _ z).trans (by rw [via_self])

/-- The public data of a batch, the pick at fixed oracles, and the weights that a pass leads to. -/
def Board.info (b : Board) (sid : ℕ) := (b.batch sid).bind fun x => (b.hold x.old).map fun h => (x.old, h, x.S, x.k, x.pub)
def pickAt (g : Table) (key : Key) (msg : Bytes) (w : Digits) : Option Pick := (pick_pure (g := g) key msg w).choose
def weightsOf (g : Table) : Place → Weights | .seedCheck r => g (.weights (label r.sid) r.sd) | _ => default
/-- What a step of the honest party `i` notes, and the real board after it. -/
def act (Q : Caps) (g : Table) (bad : ℕ → Prop) (i run : ℕ) (b : Board) : Command τ' ⊕ In → List (Note τ') × Board
  | .inl (.keygen c (.keygen sid)) => ([], b.agree bad i run ⟨sid, none, c.parties, plain c⟩ false)
  | .inl (.reshare h c (.reshare sid old S new)) => ([], b.agree bad i run ⟨sid, some (old, ⟨h.key, plain h.com⟩), S, plain c⟩ new)
  | .inl (.other (.batch sid old S k)) =>
    if ∃ y ∈ b.info sid, y.1 = old ∧ y.2.2.1 = S ∧ y.2.2.2.1 = k then ([], (b.send bad Q i (.load sid)).2) else ([], b)
  | .inl (.sign ⟨h, S, msg, .attempt sid a D dw⟩) => if ∃ y ∈ b.info sid, y.2.1 = ⟨h.key, plain h.com⟩ ∧ y.2.2.1 = S then
      (if (b.send bad Q i (.one ⟨sid, D, dw, a, msg⟩)).1 then [.token ()] else [], (b.send bad Q i (.one ⟨sid, D, dw, a, msg⟩)).2)
    else ([], b)
  | .inl _ => ([], b)
  | .inr (.first sid) => ([], (b.send bad Q i (.first sid)).2)
  | .inr (.seed sid D a) => ([], (b.send bad Q i (.seed sid D a)).2)
  | .inr (.seedCheck r) => ([], (b.send bad Q i (.seedCheck r)).2)
  | .inr (.opened r) => ([], (b.send bad Q i (.opened r (g (.weights (label r.sid) r.sd)) (g (.expandA r.sd.rho)))).2)
  | .inr (.lastCheck r ws A X bits t) => ([], (b.send bad Q i (.lastCheck r ws A X bits t)).2)
  | .inr (.check sid D dw) => ([], (b.send bad Q i (.check sid D dw)).2)
  | .inr (.W r W) => (b.info r.sid).elim ([], b) fun y => (pickAt g y.2.1.key r.msg (unpack W + y.2.2.2.2 r.a)).elim ([], b) fun p =>
      ([], (b.send bad Q i (.two r W p)).2)
  | .inr (.v r W p v) => ([], (b.send bad Q i (.three r W p v)).2)
  | .inr (.sum r W p v σ) => (if (b.send bad Q i (.four r W p v σ)).1 then [.release p.ct] else [], (b.send bad Q i (.four r W p v σ)).2)
  | .inr (.sigma p σ) => ([], b.countAt bad i p σ)
  | .inr (.go p) => ([], tested b bad (some i) p (weightsOf g p))
  | .inr .store => ((b.store bad i run).1.toList.map .key, (b.store bad i run).2)

abbrev RP := Prog (Oracle ⊕ Ask) (Two Oracle.Answer Ask.Ans) (List (Note τ'))
abbrev SP := Prog (Core.Call ⊕ Ask) (Two Core.Call.Reply Ask.Ans) (List (Note τ'))
theorem real_seq {q : Prog Oracle Oracle.Answer α} {o : α} (ho : fixed g q = .pure o) (k : α → RP) (z : Board × Pair) :
    fixed g ((onOracles (q.via call) >>= k).serve (link Q bad i) z) = fixed g ((k o).serve (link Q bad i) z) := by
  simp only [serve_seq, real_oracles, Hop.fixed_bind, Hop.fixed_map, ho, PMF.pure_map, PMF.pure_bind]
theorem shad_seq {q : Prog Oracle Oracle.Answer α} {o : α} (ho : fixed g q = .pure o) (k : α → SP) (z : Board × Memo) :
    lawWith (core Q g) ((onOracles (q.via viaCore) >>= k).serve (link' Q bad i) z) σ' =
      lawWith (core Q g) ((k o).serve (link' Q bad i) z) σ' := by
  simp only [serve_seq, shad_oracles, lawWith_seq, lawWith_map, via_core, ho, PMF.pure_map, PMF.pure_bind]
theorem real_info (sid : ℕ) (k : (Ask.info sid).Ans → RP) :
    fixed g ((call (R := Two Oracle.Answer Ask.Ans) (.inr (.info sid)) >>= k).serve (link Q bad i) (b, s)) =
      fixed g ((k (b.info sid)).serve (link Q bad i) (b, s)) := rfl
theorem weights_pure (p : Place) : fixed g (weightsAt p) = .pure (weightsOf g p) := by cases p <;> rfl
attribute [local irreducible] Core.pickOn in
theorem real_act (i run : ℕ) (x : Command τ' ⊕ In) : fixed g ((step call run x).serve (link Q bad i) (b, s)) =
    .pure ((act Q g bad i run b x).1, (act Q g bad i run b x).2, s) := by
  rcases x with (⟨c, a⟩ | ⟨h, c, a⟩ | ⟨h, S, msg, a⟩ | _ | a) | x
  · cases a <;> rfl
  · cases a <;> rfl
  · cases a with
    | attempt sid a D dw =>
      show fixed g (Prog.serve _ (if ∃ y ∈ b.info sid, _ then _ else _) _) = _
      simp only [act]; split
      · rename_i c; erw [if_pos c]; rfl
      · rename_i c; erw [if_neg c]; rfl
    | _ => rfl
  · rfl
  · cases a with
    | batch sid old S k =>
      show fixed g (Prog.serve _ (if ∃ y ∈ b.info sid, _ then _ else _) _) = _
      simp only [act]; split
      · rename_i c; erw [if_pos c]; rfl
      · rename_i c; erw [if_neg c]; rfl
    | _ => rfl
  · cases x with
    | W r W =>
      refine (real_info r.sid _).trans ?_
      simp only [act]
      cases b.info r.sid with
      | none => rfl
      | some y =>
        refine (real_seq (pick_pure (g := g) y.2.1.key r.msg (unpack W + y.2.2.2.2 r.a)).choose_spec _ _).trans ?_
        simp only [Option.elim, pickAt]
        cases (pick_pure (g := g) y.2.1.key r.msg (unpack W + y.2.2.2.2 r.a)).choose <;> rfl
    | go p =>
      refine (real_seq (weights_pure p) _ _).trans ?_
      simp only [serve_map, serve_call, link, real_test]; rfl
    | _ => rfl

/-- The reduction's step gives the same notes and keeps the invariants. -/
def Stepped (Q : Caps) (g : Table) (l rem : List ℕ) (plan : Plans) (bad : ℕ → Prop) (s : Pair) (b' : Board) (n : Memo) (σ' : CS)
    (i : ℕ) (r : List (Note τ') × Board) (p' : SP) : Prop := ∃ b₂' n₂ σ₂,
  lawWith (core Q g) (p'.serve (link' Q bad i) (b', n)) σ' = .pure ((r.1, b₂', n₂), σ₂) ∧ Both Q g l rem plan bad r.2 s b₂' n₂ σ₂
theorem sends (B : Both Q g l rem plan bad b s b' n σ') {p : Place} (pk : b.Picked g p) (f : Prop → List (Note τ')) :
    Stepped Q g l rem plan bad s b' n σ' i (f (b.send bad Q i p).1, (b.send bad Q i p).2)
      (f <$> call (R := Two Core.Call.Reply Ask.Ans) (.inr (.send p))) :=
  ⟨_, n, σ', by rw [← (B.send i pk).1]; rfl, (B.send i pk).2⟩
theorem looks (B : Both Q g l rem plan bad b s b' n σ') (sid : ℕ) {r : List (Note τ') × Board} {k' : (Ask.info sid).Ans → SP}
    (h : Stepped Q g l rem plan bad s b' n σ' i r (k' (b.info sid))) :
    Stepped Q g l rem plan bad s b' n σ' i r (call (R := Two Core.Call.Reply Ask.Ans) (.inr (.info sid)) >>= k') := by
  obtain ⟨b₂', n₂, σ₂, e', r⟩ := h
  exact ⟨b₂', n₂, σ₂, by rw [Board.info, ← info_eq B sid] at e'; exact e', r⟩
attribute [local irreducible] Core.pickOn in
theorem shad_act (B : Both Q g l rem plan bad b s b' n σ') (i run : ℕ) (x : Command τ' ⊕ In)
    (pl : ∀ t y, (act Q g bad i run b x).2.listed t = some y → plan t = some y) :
    Stepped Q g l rem plan bad s b' n σ' i (act Q g bad i run b x) (step viaCore run x) := by
  have idle : Stepped Q g l rem plan bad s b' n σ' i ([], b) (pure []) := ⟨b', n, σ', rfl, B⟩
  rcases x with (⟨c, a⟩ | ⟨h, c, a⟩ | ⟨h, S, msg, a⟩ | _ | a) | x
  · cases a with
    | keygen sid => exact ⟨_, n, σ', rfl, B.agree ..⟩
    | _ => exact idle
  · cases a with
    | reshare sid old S new => exact ⟨_, n, σ', rfl, B.agree ..⟩
    | _ => exact idle
  · cases a with
    | attempt sid a D dw =>
      refine looks B sid ?_
      simp only [act]; split
      · exact sends B (by trivial) _
      · exact idle
    | _ => exact idle
  · exact idle
  · cases a with
    | batch sid old S k =>
      refine looks B sid ?_
      simp only [act]; split
      · exact sends B (by trivial) fun _ => []
      · exact idle
    | _ => exact idle
  · cases x with
    | opened r =>
      obtain ⟨b₂', n₂, σ₂, e, B₂⟩ := sends (i := i) B (p := .opened r (g (.weights (label r.sid) r.sd)) (g (.expandA r.sd.rho)))
        ⟨rfl, rfl⟩ fun _ => []
      exact ⟨b₂', n₂, σ₂, (shad_seq (o := (g (.weights (label r.sid) r.sd), g (.expandA r.sd.rho))) rfl _ _).trans e, B₂⟩
    | W r W =>
      refine looks B r.sid ?_
      simp only [act]
      cases hy : b.info r.sid with
      | none => exact idle
      | some y =>
        have ho := (pick_pure (g := g) y.2.1.key r.msg (unpack W + y.2.2.2.2 r.a)).choose_spec
        simp only [Option.elim, pickAt]
        generalize (pick_pure (g := g) y.2.1.key r.msg (unpack W + y.2.2.2.2 r.a)).choose = o at ho
        cases o with
        | none => exact ⟨b', n, σ', shad_seq ho _ _, B⟩
        | some p =>
          obtain ⟨b₂', n₂, σ₂, e, B₂⟩ := sends (i := i) B (p := .two r W p) (fun x hx h hh => by
            rw [Board.info, show b.batch r.sid = _ from hx, Option.bind_some, show b.hold x.old = _ from hh] at hy
            cases hy; exact ho) fun _ => []
          exact ⟨b₂', n₂, σ₂, (shad_seq ho _ _).trans e, B₂⟩
    | sum r W p v σ => exact sends B (by trivial) _
    | sigma p σ => exact ⟨_, n, σ', rfl, B.countAt i p σ⟩
    | go p =>
      obtain ⟨b₂', n₂, σ₂, e, B₂⟩ := test_law B (some i) p (ws := weightsOf g p) (.inr fun r e => by subst e; rfl) pl
      refine ⟨b₂', n₂, σ₂, (shad_seq (weights_pure p) _ _).trans ?_, B₂⟩
      simp only [serve_map, serve_call, lawWith_map]
      exact (congrArg _ e).trans (PMF.pure_map ..)
    | store => exact ⟨_, n, σ', by simp only [act, ← (B.store i run).1]; rfl, (B.store i run).2⟩
    | _ => exact sends B (by trivial) fun _ => []
end MoulinUnaided.Adaptive
