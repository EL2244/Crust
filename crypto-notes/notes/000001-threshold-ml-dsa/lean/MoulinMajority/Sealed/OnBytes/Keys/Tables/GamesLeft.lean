import MoulinMajority.Sealed.OnBytes.Keys.Tables.GamesLog
/-! # The game on bytes as one program over both kinds of calls, once the keys and the hash of the committee stand -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable (T : Site) (K : MoulinMajority.Kem)
/-- The public keys and the hash of the committee. -/
abbrev Pinned (G : Setup) := (Party G → Bytes) × Dig
abbrev Dealt (G : Setup) := (types G Unit).Pub × (Party G → (RealKem.real K (T.wire (G := G))).State) × (Party G → Bytes)
/-- The set-up draws spare keys, hedges and seeds, and calls nothing. -/
def drawn {Z : Type} {V : Z → Type} (k : Dealt T K G → Prog Z V β) : Prog Z V β :=
  .draw (unif (Party G × Party G → Dig)) fun u => .draw (unif (Party G → Dig)) fun hedge => .draw (unif (Party G → Dig)) fun x =>
    k (([], ()), fun i => (((fun j => u (pairOf i j), hedge i), {}), { seed := x i, pk := RealKem.publicKeys K x }), RealKem.publicKeys K x)
def toLeft (p : Octets G α) : Mixeds G α := p.via fun z => .ask (.inl z) .ret
def toRight (p : Prog (Oracle G) (Oracle.Ans G) α) : Mixeds G α := p.via fun z => .ask (.inr z) .ret
section Via
variable {Z : Type} {V : Z → Type} (r : (z : Mixed G) → Prog Z V (Mixed.Ans G z))
theorem left_via (p : Octets G α) : (toLeft p).via r = p.via fun z => r (.inl z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.bind (r (.inl x))) (funext ih)
theorem right_via (p : Prog (Oracle G) (Oracle.Ans G) α) : (toRight p).via r = p.via fun z => r (.inr z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.bind (r (.inr x))) (funext ih)
end Via
/-- The order that a move gives to the process. -/
def ordered (w : Pinned G) (l : List (Bytes × KeyInfo)) (x : Command (types G Unit) ⊕ Bid) : Octets G (Command (types G Unit) ⊕ Order G) :=
  x.elim (pure ∘ .inl) fun b => .inr <$> lifted (T.order w.1 (List.ofFn w.2) l b)
def answering (w : Pinned G) : (x : Threshold.Move (onBytes T K G)) → Config (onBytes T K G) → Mixeds G (x.Reply × Config (onBytes T K G))
  | .oracle z, g => .ask (.inl z) fun y => .ret (y, g)
  | .step i run x, g => if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then .draw (.pure ()) fun _ => do
      let o ← toLeft (ordered T w (namesOf (g.state i).1.2) x)
      (fun y => (some (y.1.1, []), stepped g i run x (y.1.1, []) (((g.state i).1.1, y.1.2), y.2) g.shared)) <$> toRight (acting K T.wire i (g.state i) o)
    else pure (none, g)
  | .corrupt _, g => pure (none, g)
  | .ideal c j, g => pure (if ∀ i ∈ c, g.log.Corrupt i then some (g.shared j) else none, g)
variable (win : Goal (layered (T.wire (G := G))) α)
def ending (a : α) (g : Config (onBytes T K G)) : Mixeds G Prop := (· ∨ RealKem.Twice K T.wire (asRead g)) <$> toRight (win a (RealKem.plain (asRead g)))
/-- The game after the set-up y, where the hash of the committee is c. -/
def mixed (A : Threshold.Adversary (onBytes T K G) α) (y : Dealt T K G) (c : Dig) : Mixeds G Prop :=
  (A (begun (onBytes T K G) G.corrupt y).1).serve (answering T K (y.2.2, c)) (begun (onBytes T K G) G.corrupt y).2 >>= fun r => ending T K win r.1 r.2
section Par
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (pin : (Party G → Bytes) → Prog Z V Dig) (r : Pinned G → (z : Mixed G) → Prog Z V (Mixed.Ans G z))
def parHost (x : Threshold.Move (onBytes T K G)) (s : Config (onBytes T K G) × Pinned G) : Prog Z V (x.Reply × Config (onBytes T K G) × Pinned G) :=
  (fun y => (y.1, y.2, s.2)) <$> (answering T K s.2 x s.1).via (r s.2)
/-- The game that reads the hash of the committee first, and reads both kinds of calls by r. -/
def parGame : Game (Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α :=
  .on ν (drawn T K fun y => pin y.2.2 >>= fun c => pure ((begun (onBytes T K G) G.corrupt y).1, (begun (onBytes T K G) G.corrupt y).2, y.2.2, c))
    (parHost T K r) fun a s => (fun b => decide b) <$> (ending T K win a s.1).via (r s.2)
theorem serve_par (p : Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply β) (c w) :
    p.serve (parHost T K r) (c, w) = (fun y => (y.1, y.2, w)) <$> (p.serve (answering T K w) c).via (r w) := by
  induction p generalizing c with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b c)
  | ask x k ih =>
    show (parHost T K r x (c, w) >>= fun y => (k y.1).serve (parHost T K r) y.2) = _ <$> Prog.via _ (answering T K w x c >>= fun y => (k y.1).serve (answering T K w) y.2)
    rw [parHost, bind_map_left, Hop.via_bind, _root_.map_bind]
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem chance_par (A) : (parGame T K win ν pin r).chance A =
    (lazy ν (drawn T K fun y => pin y.2.2 >>= fun c => (mixed T K win A y c).via (r (y.2.2, c))) (fun _ => none) True).toReal := by
  rw [parGame, chance_on, ← lazy_decide]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  refine congrArg (Prog.draw _) (funext fun u => congrArg (Prog.draw _) (funext fun hedge => congrArg (Prog.draw _) (funext fun x => ?_)))
  show (pin _ >>= _ >>= _) = _ <$> (pin _ >>= _)
  rw [LawfulMonad.bind_assoc, _root_.map_bind]
  refine congrArg _ (funext fun c => ?_)
  rw [pure_bind, serve_par, bind_map_left, mixed, Hop.via_bind, _root_.map_bind]
end Par
theorem countable_point (x : Point G) : Countable x.Ans := by
  cases x with
  | keyed _ u => cases u <;> infer_instance
  | _ => infer_instance
theorem countable_octet : ∀ z, Countable (Octet.Ans G z) := fun z => by
  rcases z with (z | f | x) | x
  exacts [by cases z <;> infer_instance, by cases f <;> infer_instance, countable_point x, by cases x <;> infer_instance]
abbrev pinLeft (pk : Party G → Bytes) : Octets G Dig := .ask (.inl (.inr (.inl (T.cohortIn pk)))) .ret
variable {T K win}
theorem answer_left (g : (z : Octet G) → Octet.Ans G z) (w : Pinned G) (c : Config (onBytes T K G)) (h : ∀ i, (c.state i).2.pk = w.1)
    (e : w.2 = g (.inl (.inr (.inl (T.cohortIn w.1))))) (x) :
    fixed g ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer x c) = fixed g ((answering T K w x c).via (onLeft T w.1 (List.ofFn w.2))) := by
  cases x with
  | oracle z => rfl
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; rfl
  | ideal b j => rw [Model.answer, answering]; split_ifs <;> rfl
  | step i run x =>
    rw [Model.answer, answering]
    by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap; · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; rfl
    rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
    refine congrArg (PMF.bind (.pure ())) (funext fun _ => ?_)
    show fixed g (Prog.serve _ (onOracles _) _ >>= _) = fixed g (Prog.via _ (_ >>= _))
    rw [serve_link, Hop.via_bind, left_via, bind_map_left, h i]
    obtain ⟨pk, cx⟩ := w
    dsimp only at e; subst e
    refine Eq.trans (show _ = fixed g ((ordered T (pk, _) (namesOf (c.state i).1.2) x >>= _) >>= _) from rfl) (congrArg (fixed g) ?_)
    rw [LawfulMonad.bind_assoc]
    refine congrArg₂ _ (via_ask _).symm (funext fun o => ?_)
    rw [Hop.via_map, right_via, bind_map_left]
    rfl
theorem leaves_answering (w : Pinned G) (x) (c : Config (onBytes T K G)) (h : ∀ i, (c.state i).2.pk = w.1) :
    Leaves (fun y => ∀ i, (y.2.state i).2.pk = w.1) (answering T K w x c) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => exact h
  | ideal b j => exact h
  | step i run x =>
    rw [answering]; split_ifs
    swap; · exact h
    refine fun _ => Rule.leaves_bind (Rule.leaves_true _) fun o _ => Rule.leaves_bind (leaves_via (acting_keeps i (c.state i) o) _) fun y v j => ?_
    by_cases q : j = i
    · subst q; simp only [stepped, update_self]; exact v.1.trans (h j)
    · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact h j
theorem reach_left (s : Seemly win) (A) : reach T K win A ≤ (parGame T K win (Octet.law G) (pinLeft T) fun w => onLeft T w.1 (List.ofFn w.2)).chance A := by
  have := countable_octet (G := G)
  have l : reach T K win A = (Game.on (Octet.law G) (begun (onBytes T K G) G.corrupt <$> (onBytes T K G).setup)
      (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer fun a g => (fun b => decide b) <$>
        ((· ∨ RealKem.Twice K T.wire (asRead g)) <$> (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) []))).chance A := by
    rw [reach, Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind]
  rw [l]
  refine on_le _ (fun g c t => t.1 = c ∧ (∀ i, (c.state i).2.pk = t.2.1) ∧ t.2.2 = g (.inl (.inr (.inl (T.cohortIn t.2.1))))) (fun g F F' h => ?_)
    (fun g x c t F F' e h => ?_) (fun g a c t e => ?_) A
  · show avg (fixed g (drawn T K fun y => pure (begun (onBytes T K G) G.corrupt y))) F ≤ _
    simp only [drawn, Sessions.mean_draw]
    exact avg_le_avg fun _ _ => avg_le_avg fun _ _ => avg_le_avg fun _ _ => (avg_pure ..).trans_le ((h _ _ (_, _, _) ⟨rfl, fun _ => rfl, rfl⟩).trans_eq (avg_pure ..).symm)
  · obtain ⟨_, w⟩ := t
    obtain ⟨rfl, e₁, e₂⟩ := e
    rw [answer_left g w _ e₁ e₂, parHost, Sessions.mean_map]
    exact avg_le_avg fun y m => h _ _ (_, _) ⟨rfl, leaves_at (leaves_via (leaves_answering w x _ e₁) _) y m, e₂⟩
  · obtain ⟨_, w⟩ := t
    obtain ⟨rfl, -⟩ := e
    obtain ⟨p, u⟩ := s.calls a (RealKem.plain (asRead _))
    refine le_of_eq (congrArg (fun q => fixed g ((fun b => decide b) <$> q) true) ?_)
    rw [ending, Hop.via_map, right_via, u, Common.via_via, Common.via_via]; rfl

/-- No process runs, and nothing is stored. -/
def Idle (c : Config (onBytes T K G)) : Prop := (∀ i, (c.state i).1.2.procs = (fun _ => none) ∧ (c.state i).1.2.records = [] ∧ (c.state i).2.made = []) ∧
  ∀ i r x y n, .step i r x y n ∈ c.log.events → y.stored = none
theorem idle_order {w : Pinned G} (n : ¬ (T.setting w.1).Apart) (l x) :
    Leaves (fun o => ∀ b, o = .inr b → (∃ p p', b = .copy p p') ∨ ∃ p y, b = .feed p y) (ordered T w l x) := by
  rcases x with c | b
  · exact nofun
  refine Rule.leaves_bind (P := fun b => (∃ p p', b = .copy p p') ∨ ∃ p y, b = .feed p y) (leaves_via ?_ _) fun o h b e => Sum.inr.inj e ▸ h
  cases b with
  | copy => exact .inl ⟨_, _, rfl⟩
  | feed => exact .inr ⟨_, _, rfl⟩
  | «open» p task period seed =>
    simp only [Site.order]
    split
    · rw [if_neg fun u => n u.1]; exact .inl ⟨_, _, rfl⟩
    · exact .inl ⟨_, _, rfl⟩
theorem idle_acting (i : Party G) (s : (RealKem.real K (T.wire (G := G))).State) (h : s.1.2.procs = fun _ => none) {o}
    (u : ∀ b, o = .inr b → (∃ p p', b = .copy p p') ∨ ∃ p y, b = .feed p y) :
    Leaves (fun y => y.1.1.stored = none ∧ y.1.2.procs = (fun _ => none) ∧ y.1.2.records = s.1.2.records ∧ y.2 = s.2) (acting K T.wire i s o) := by
  rcases o with c | b
  · cases c <;> exact ⟨rfl, h, rfl, rfl⟩
  obtain ⟨p, p', rfl⟩ | ⟨p, y, rfl⟩ := u b rfl
  · refine ⟨rfl, ?_, ?_, rfl⟩ <;> simp [h, Desk.records]
  · simp only [acting, Desk.step, Desk.give, h]; exact ⟨rfl, h, rfl, rfl⟩
theorem idle_mixed (s : Seemly win) (A) {y : Dealt T K G} (c) (n : ¬ (T.setting y.2.2).Apart) (h : Idle (begun (onBytes T K G) G.corrupt y).2) :
    Leaves (¬ ·) (mixed T K win A y c) := by
  refine Rule.leaves_bind (Hop.leaves_serve (Inv := Idle) _ (fun x g h => ?_) _ _ h) fun r v => ?_
  · cases x with
    | oracle z => exact fun _ => h
    | corrupt i => exact h
    | ideal b j => exact h
    | step i run x =>
      rw [answering]; split_ifs
      swap; · exact h
      refine fun _ => Rule.leaves_bind (leaves_via (idle_order n _ x) _) fun o u => Rule.leaves_bind (leaves_via (idle_acting i (g.state i) (h.1 i).1 u) _) fun y v =>
        ⟨fun j => ?_, fun j r x' y' n' m => ?_⟩
      · by_cases q : j = i
        · subst q; simp only [stepped, update_self]; exact ⟨v.2.1, v.2.2.1.trans (h.1 j).2.1, v.2.2.2 ▸ (h.1 j).2.2⟩
        · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact h.1 j
      · rcases List.mem_cons.1 m with m | m
        · cases m; exact v.1
        · exact h.2 _ _ _ _ _ m
  · refine Rule.leaves_bind (leaves_via (s.dead r.1 _ ?a fun i => (v.1 i).2.1) _) fun b u w => w.elim u ?b
    case a =>
      rintro key ⟨i, run, x, y, n, m, e⟩
      obtain ⟨z, m, q⟩ := List.mem_map.1 (mem_plain.1 m)
      cases z <;> cases q
      cases (v.2 _ _ _ _ _ m).symm.trans e
    case b =>
      rintro ⟨i, -, x, m, -⟩
      rw [show ((asRead r.2).state i).2.made = [] from (v.1 i).2.2] at m; cases m
end MoulinMajority.Sealed.OnBytes.Keys.Making
