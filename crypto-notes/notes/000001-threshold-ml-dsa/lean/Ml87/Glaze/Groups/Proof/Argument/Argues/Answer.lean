import Ml87.Glaze.Groups.Proof.Argument.Argues.Join
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Argues.Answer` for keys on small groups.
/-! # Check and Answer in the two worlds with the board -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {C : Finset (Party Γ.ρ)} {k : Public} {i : Party Γ.ρ} {run Qa Qs : ℕ} {w log : Log (scheme₂ Γ realTest S)}
  {st state : Party Γ.ρ → State₂ Γ} {z : S.State} {o : Own} {b : Board Γ} {n : Noted Γ} {d : Desk Γ} {os : Party Γ.ρ → Option Evidence} {id : Sid}
attribute [local irreducible] boarding board Desk.pen

theorem law_each_pure {Q α σ : Type} {R : Q → Type} {H : (x : Q) → σ → PMF (R x × σ)} {m : ℕ} {f : Fin m → Prog Q R α} {v : Fin m → α} {s : σ}
    (e : ∀ j, lawWith H (f j) s = .pure (v j, s)) : lawWith H (each m f) s = .pure (v, s) := by
  induction m with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (Subsingleton.elim _ _)
  | succ m ih =>
    simp only [each_succ, lawWith_seq, e, PMF.pure_bind, ih fun j => e j.succ, lawWith_pure]
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail v)
/-- What the party reads from the board `b`, where `V` is the answer for each member. -/
def verdicts (T : Finset (Party Γ.ρ)) (V : Board Γ → Party Γ.ρ → Bool) (m : Party Γ.ρ → Bool) (b : Board Γ) (l : Party Γ.ρ) : Bool :=
  if l ∈ T then (if m l then false else V b l) else true
variable {T : Finset (Party Γ.ρ)} {V : Board Γ → Party Γ.ρ → Bool} {Q : Party Γ.ρ → Asks Γ Bool}
theorem law_asking (h : ∀ l, lawWith (asked C i) (Q l) (z, b) = .pure (V b l, z, b)) (m) :
    lawWith (asked C i) (asking T Q m) (z, b) = .pure (verdicts T V m b, z, b) := law_each_pure fun l => by
  unfold verdicts; split
  · dsimp only; split; exacts [rfl, h l]
  · rfl
variable (log state z o d V) in
/-- The check of member `l` in the environment and in the reduction. -/
def Marks (l : Party Γ.ρ) (b : Board Γ) (r : Bool × Near S) (r' : (Bool × Desk Γ) × Game₂ S) : Prop :=
  ∃ ok, r.2.1 = (z, o, none) ∧ r' = ((ok, r.2.2.1), ⟨log, state, z, r.2.2.2⟩) ∧ r.2.2.1.faked = d.faked ∧ r.1 = (if ok then V r.2.2.2 l else false) ∧
    ∀ l' ≠ l, V r.2.2.2 l' = V b l'
theorem tied_marking {f : Party Γ.ρ → Desk Γ → OnBoard S (Bool × Desk Γ)} (marked)
    (h : ∀ l d b, Tied (Marks log state z o d V l b) (lawWith (loose C i os) (Q l) ((z, o, none), d, b)) (lawWith (game₂ g Qa Qs) (f l d) ⟨log, state, z, b⟩)) :
    Tied (fun u u' => ∃ m d' b', u = (verdicts T V m b', (z, o, none), d', b') ∧ u' = ((m, d'), ⟨log, state, z, b'⟩) ∧ d'.faked = d.faked)
      (lawWith (loose C i os) (asking T Q marked) ((z, o, none), d, b)) (lawWith (game₂ g Qa Qs) (marking T marked f d) ⟨log, state, z, b⟩) := by
  rw [asking, forMembers, each_eq_fold _ fun _ => true, marking]
  refine Tied.imp (tied_fold (u := (_, _)) (u' := (_, _)) (I := fun L (u : (Party Γ.ρ → Bool) × Near S) u' => L.Nodup ∧ ∃ m d' b', u.2 = ((z, o, none), d', b') ∧ u' = ((m, d'), ⟨log, state, z, b'⟩) ∧
    d'.faked = d.faked ∧ (∀ l ∈ L, m l = marked l) ∧ ∀ l ∉ L, u.1 l = verdicts T V m b' l) ?_ _
    ⟨List.nodup_finRange _, marked, d, b, rfl, rfl, rfl, fun _ _ => rfl, fun l c => (c (List.mem_finRange l)).elim⟩) ?_
  swap; · rintro ⟨v, _⟩ _ ⟨-, m, d', b', rfl, rfl, a₁, -, a₃⟩; exact ⟨m, d', b', congrArg (·, _) (funext fun l => a₃ l nofun), rfl, a₁⟩
  rintro l L ⟨v, _⟩ _ ⟨a₀, m, d', b', rfl, rfl, a₁, a₂, a₃⟩
  obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 a₀
  have close (a : Bool) (m' : Party Γ.ρ → Bool) (b'' : Board Γ) (c₁ : ∀ l' ≠ l, m' l' = m l') (c₃ : ∀ l' ≠ l, V b'' l' = V b' l') (c₄ : a = verdicts T V m' b'' l) :
      (∀ l' ∈ L, m' l' = marked l') ∧ ∀ l' ∉ L, update v l a l' = verdicts T V m' b'' l' := by
    refine ⟨fun l' c => (c₁ l' fun e => n₁ (e ▸ c)).trans (a₂ l' (.tail _ c)), fun l' c => ?_⟩
    by_cases e : l' = l
    · subst e; rw [update_self, c₄]
    · rw [update_of_ne e, verdicts, c₁ l' e, c₃ l' e]; exact a₃ l' fun c' => (List.mem_cons.1 c').elim e c
  dsimp only
  by_cases hl : l ∈ T ∧ ¬ marked l
  · rw [if_pos hl, if_pos hl.1, if_neg hl.2, lawWith_map, lawWith_map]
    refine Coupled.map (Tied.imp (h l d' b') ?_)
    rintro ⟨a, _, d'', b''⟩ _ ⟨ok, rfl, rfl, c₂, c₄, c₃⟩
    exact ⟨n₂, _, d'', b'', rfl, rfl, c₂.trans a₁, close _ _ b'' (fun _ e => update_of_ne e ..) c₃ (c₄.trans (by cases ok <;> simp [verdicts, hl.1]))⟩
  · have : (if l ∈ T then (if marked l then pure false else Q l) else pure true) = (pure (verdicts T V m b' l) : Asks Γ Bool) := by
      rw [verdicts, a₂ l (.head _)]; split
      · rw [if_pos (not_not.1 fun c => hl ⟨‹_›, c⟩), if_pos (not_not.1 fun c => hl ⟨‹_›, c⟩)]
      · rfl
    rw [if_neg hl, this]
    exact Coupled.pure ⟨n₂, m, d', b', rfl, rfl, a₁, close _ m b' (fun _ _ => rfl) (fun _ _ => rfl) rfl⟩

theorem Begins.check {links ties marked} (h : Begins C k i run Qa Qs log st state (.check id links ties marked) o n d) :
    Claim g C k i run Qa Qs w log st state os (.check id links ties marked) z o d b := by
  by_cases m : ∃ p, (state i).2 id = some p ∧ Checks i p links ties
  swap
  · refine h.quiet ?_ (by rw [check_still fun p e n => m ⟨p, e, n⟩]; exact trivial)
    simp only [beforeStep]
    cases e : (st i).2 id; · rfl
    obtain ⟨p, e₁, f⟩ := h.shadow.back e
    obtain ⟨-, f₂, -, -, -, -, f₇, -, f₉⟩ := face_eq f
    rw [Option.elim_some, if_neg fun c => m ⟨p, e₁, by omega, f₇ ▸ c.2.1, f₂ ▸ c.2.2⟩]; rfl
  obtain ⟨p, e, m⟩ := m
  obtain ⟨q, e', f⟩ := h.shadow.of e
  obtain ⟨f₁, f₂, -, f₄, f₅, -, f₇, -, f₉⟩ := face_eq f
  have c : q.step = 3 ∧ ties i = q.tie ∧ links.length = q.order.quartets := ⟨by have := m.1; omega, f₇ ▸ m.2.1, f₂ ▸ m.2.2⟩
  let V (b : Board Γ) (l) := seenKey b (id, l, (p.lines l).key) ⟨p.seed, at₂ g (.tie p.seed l), ties l⟩
  rw [Claim, check_form e m, lawWith_seq]
  simp only [beforeStep, e', Option.elim_some, if_pos c, bind_map_left]
  rw [lawWith_seq, f₁, f₄, f₅]
  refine Tied.seq (tied_marking (V := V) marked fun l d' b' => ?_) ?_
  · rw [law_post', loose, lawWith_seq, law_pool, PMF.pure_bind]
    rcases (os l).bind Sum.getRight? with _ | π
    · exact Coupled.pure ⟨false, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    simp only [Option.elim_some, lawWith_seq, law_pen, PMF.bind_map]
    rw [board_verifyKey, PMF.map_bind]
    refine Tied.both _ fun u hu => ?_
    by_cases ok : u.1
    · simp only [Function.comp, ok, if_true, lawWith_seq, law_board g Qa Qs h.bad, PMF.map_comp, PMF.bind_map, lawWith_pure]
      exact Tied.both _ fun y hy => Coupled.pure ⟨true, rfl, by simp, pen_faked hu, rfl, fun l' e => tie_other hy (fun c => e (congrArg (·.2.1) c)) _⟩
    · simp only [Function.comp, ok, if_false, lawWith_seq, lawWith_pure, PMF.pure_map, PMF.pure_bind]
      exact Coupled.pure ⟨false, rfl, by simp, pen_faked hu, rfl, fun _ _ => rfl⟩
  · rintro _ _ ⟨m', d', b', rfl, rfl, a⟩
    have like : Like (.check id links ties marked) (.check id links ties m') := .inr (.inl ⟨id, links, ties, marked, m', rfl, rfl⟩)
    rw [law_rest h.late h.bad h.honest (h.allows _ like), closing, check_form e m, lawWith_seq,
      law_asking (V := V) fun l => by rw [law_post', asked, board_seenKey, PMF.pure_map], PMF.pure_bind]
    refine h.tail like (fun y => ?_) a ?_
    · rcases y with y | _ <;> try rfl
      cases y <;> rfl
    · split; exacts [.ses fun _ => trivial, trivial]
theorem Begins.answer {j ls marked} (h : Begins C k i run Qa Qs log st state (.answer id j ls marked) o n d) :
    Claim g C k i run Qa Qs w log st state os (.answer id j ls marked) z o d b := by
  by_cases a : ∃ x ct m c xs ℓ, (state i).1.2.1.pools id = some x ∧ x.stage j = .proved ct m c xs ℓ
  swap
  · refine h.quiet ?_ (by rw [answer_still fun x ct m c xs ℓ e st => a ⟨x, ct, m, c, xs, ℓ, e, st⟩]; exact trivial)
    simp only [beforeStep]
    split
    · rename_i e
      obtain ⟨x, e₁, e₂⟩ := Option.map_eq_some_iff.1 e
      exact (a ⟨x, _, _, _, _, _, h.shadow.ledger ▸ e₁, e₂⟩).elim
    · rfl
  obtain ⟨x, ct, m, c, xs, ℓ, e, stage⟩ := a
  obtain ⟨p, e₁, fit⟩ := h.sound.held id x e
  obtain ⟨q, e', f⟩ := h.shadow.of e₁
  obtain ⟨f₁, f₂, -, f₄, -⟩ := face_eq f
  obtain ⟨y, hy⟩ := answer_form (g := g) (i := i) (run := run) (ls := ls) e e₁ fit stage
  have node (l N) : q.node id l N = p.node id l N := by simp only [Round.node, f₂, f₄]
  let V (b : Board Γ) (l) := seen b (p.node id l (p.order.number j m)) (claimAt g p ⟨p.order.number j m, l, ct, c, xs l, ls l⟩)
  rw [Claim, hy, ← bind_pure_comp, lawWith_seq]
  simp only [beforeStep, e', h.shadow.ledger, e, Option.map_some, stage, bind_map_left, node]
  rw [lawWith_seq, f₁, f₂]
  refine Tied.seq (tied_marking (V := V) marked fun l d' b' => ?_) ?_
  · rw [law_post', loose, lawWith_seq, law_claim, PMF.pure_bind, claimAt_congr f, show (p.node id l (p.order.number j m)).2.1 = l from rfl]
    rcases (os l).bind Sum.getLeft? with _ | π
    · exact Coupled.pure ⟨false, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    simp only [Option.elim_some, lawWith_seq, law_pen, PMF.bind_map]
    rw [board_verify, PMF.map_bind, show ((fun id => some (o.1 id)) (p.node id l (p.order.number j m)).1).getD 0 = p.order.K from (h.sound.round id p e₁).length]
    refine Tied.both _ fun u hu => ?_
    by_cases ok : u.1
    · simp only [Function.comp, ok, if_true, lawWith_seq, law_board g Qa Qs h.bad, PMF.map_comp, PMF.bind_map, lawWith_pure]
      exact Tied.both _ fun y hy => Coupled.pure ⟨true, rfl, by simp, pen_faked hu, rfl, fun l' e => prove_other hy (fun c => e (congrArg (·.2.1) c)) _⟩
    · simp only [Function.comp, ok, if_false, lawWith_seq, lawWith_pure, PMF.pure_map, PMF.pure_bind]
      exact Coupled.pure ⟨false, rfl, by simp, pen_faked hu, rfl, fun _ _ => rfl⟩
  · rintro _ _ ⟨m', d', b', rfl, rfl, a⟩
    have like : Like (.answer id j ls marked) (.answer id j ls m') := .inr (.inr ⟨id, j, ls, marked, m', rfl, rfl⟩)
    rw [law_rest h.late h.bad h.honest (h.allows _ like), closing, hy, ← bind_pure_comp, lawWith_seq,
      law_asking (V := V) fun l => by rw [law_post', asked, board_seen, PMF.pure_map], PMF.pure_bind]
    exact h.tail (os := os) (p := pure _) like (fun _ => rfl) a trivial
/-- **Each step in the two worlds with the board.** -/
theorem Begins.claim {x} (h : Begins C k i run Qa Qs log st state x o n d) : Claim g C k i run Qa Qs w log st state os x z o d b := by
  by_cases hx : Special (.inr x)
  swap; · exact h.calm hx
  cases x <;> try exact hx.elim
  exacts [h.join, h.toss, h.link, h.check, h.ready, h.prove, h.answer]

end Glaze.Game.Joined.Arguing
