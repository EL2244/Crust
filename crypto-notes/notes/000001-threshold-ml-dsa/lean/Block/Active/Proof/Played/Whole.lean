import Block.Active.Proof.Played.LaterSign
import Block.Active.Proof.Played.Values
import Block.Joined.Witness.Premises
/-! # The whole path, from the constants to the goal -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Played
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf dealtOf pubOf Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map' Tried)
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
set_option linter.unusedSectionVars false
variable [Params]
open Block.Joined (setup_ok rules_ok mem_bad box)
attribute [local irreducible] layout handed MoulinBlock.Engine.crs MoulinBlock.EngineWire.matrix Common.each MoulinBlock.EngineWire.Played.session
variable {T : Tools G₃} {σ : Streams T} {α β : Type}

/-! ## A session of the engine in the game -/
theorem walk_base {G : MoulinBlock.Engine.Setup} {F : MoulinBlock.Engine.Face G} {Γ : MoulinBlock.EngineWire.Suite G} {Φ : MoulinBlock.EngineWire.Wider Γ} {ρ L s g ok y x w log r log'}
    (h : Walk (top (F := F) g ok y) (MoulinBlock.EngineWire.lines Φ ρ L s (.inl (.base x)) w) log r log') : r = (none, w) ∧ log' = log := by
  have e : MoulinBlock.EngineWire.lines Φ ρ L s (.inl (.base x)) w = if F.outer x then .ask (.inl (.base x)) fun r => .ret (some r, w) else .ret (none, w) := by
    show _ <$> ((_ <$> ((MoulinBlock.EngineWire.ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _) = _
    rw [MoulinBlock.EngineWire.ground, MoulinBlock.EngineWire.parties, MoulinBlock.Engine.answer]; split_ifs <;> rfl
  rw [e] at h
  split_ifs at h
  · cases h with | ask _ _ m => exact m.elim
  · cases h; exact ⟨rfl, rfl⟩
theorem can_session {p : MoulinBlock.EngineWire.Played.Player (face caps trio {2} 256) T.engine α} {ok} (le : ∀ h, ok h → σ.ok h) {s w a w' v e y t}
    (h : Walk (top σ.g ok ()) (p.serve (MoulinBlock.EngineWire.lines T.wider (rules 4) limits s) w) [] (a, w') [(v, e)]) {c : Cfg T} {b live coins f}
    (hc : c.shared.1 = ((s, w), (b, live), coins)) (hy : named v e.t = y) (ht : taskOf y.key (coinOf e.told) e.t = t) (tn : Taken b v e.t)
    (tk : Takes caps false {2} b y.sid t) (hf : f ∈ (handed y (MoulinBlock.Engine.honestPart e)).support) :
    Can σ (p.via inEngine) c fun r c' => r = a ∧ c' = { c with shared := (((s, w'), ({ enrol caps false {2} b y.sid t with drawn := update b.drawn y.sid (some f) },
      update live y.sid (Live e.t (Joined.Layout.opened e.told))), coins), c.shared.2) } := by
  subst hy ht
  generalize e₁ : (({ enrol caps false {2} b (named v e.t).sid (taskOf (named v e.t).key (coinOf e.told) e.t) with
    drawn := update b.drawn (named v e.t).sid (some f) }, update live (named v e.t).sid (Live e.t (Joined.Layout.opened e.told))), coins) = st₁
  let J (log : List ((ℕ × Entry) × MoulinBlock.Engine.Outputs G₃)) (st : Store trio {2} 256) := (log = [] → st = ((b, live), coins)) ∧ (log = [(v, e)] → st = st₁)
  have Flat.inner' {γ : Type} {q : MoulinBlock.EngineWire.Lines (face caps trio {2} 256) T.engine γ} {log x log'} (m : Walk (top σ.g ok ()) q log x log') (st) (j : J log st) :
      ∃ st', J log' st' ∧ Goes σ ((q.serve (Flat.onStore caps) st).via fun x => .ask (.inl x) .ret) (x, st') := by
    refine (m.sim (h' := atop (rel σ) fun x st => (Flat.onStore caps x st).via fun x => .ask (.inl x) .ret) (I := fun log u => J log u.1)
      (fun y log r log₁ u j m => ?_) (st, ()) j).elim fun u ⟨m', j'⟩ => ⟨u.1, j', by rw [via_serve]; exact m'.serve⟩
    rcases y with (x | ⟨exact, l⟩ | ⟨v', e'⟩) | y
    · exact m.elim
    · obtain ⟨m, rfl⟩ := m
      exact ⟨u, on_goes (On.draw.2 ⟨r, m, .pure _⟩), j⟩
    · obtain ⟨rfl, rfl⟩ := m
      by_cases q : (v', e') :: log = [(v, e)]
      · obtain ⟨q₁, q₂⟩ := List.cons.inj q
        cases q₁
        refine ⟨(st₁, ()), on_goes ?_, nofun, fun _ => rfl⟩
        rw [j.1 q₂, ← e₁]
        exact (congrArg (On σ.tab · _) ((if_pos tn).trans (if_pos tk))).mpr (On.draw.2 ⟨f, hf, .pure _⟩)
      · obtain ⟨y, hy⟩ : ∃ st', On σ.tab (around caps trio {2} 256 (.enter v' e') u.1) (some (), st') := by
          show ∃ st', On σ.tab (ite _ (ite _ _ _) _) _
          split_ifs
          exacts [⟨_, On.draw.2 ⟨_, (PMF.support_nonempty _).some_mem, .pure _⟩⟩, ⟨_, .pure _⟩, ⟨_, .pure _⟩]
        exact ⟨(y, ()), on_goes hy, nofun, (absurd · q)⟩
    · obtain ⟨m, rfl, rfl⟩ := m
      exact ⟨u, .ask _ () ⟨le _ m, rfl⟩ (.ret _ _), j⟩
  obtain ⟨u, m, st, j, e'⟩ := h.unserve.sim (h' := atop (rel σ) fun y c => (inEngine y).serve host c)
    (I := fun t u => ∃ st, J t.2 st ∧ u.1 = { c with shared := (((s, t.1), st), c.shared.2) }) (fun y t r t₁ u ⟨st, j, e⟩ m => by
      suffices Can σ (inEngine y) u.1 fun a c' => a = r ∧ ∃ st, J t₁.2 st ∧ c' = { c with shared := (((s, t₁.1), st), c.shared.2) } by
        obtain ⟨_, c', m', rfl, q⟩ := this; exact ⟨(c', ()), m', q⟩
      rw [e]
      by_cases q : isBase caps T.engine y
      · obtain ⟨x, rfl⟩ : ∃ x, y = .inl (.base x) := by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact ⟨_, rfl⟩ | cases q
        obtain ⟨q₁, q₂⟩ := walk_base m
        obtain ⟨rfl, q₃⟩ := Prod.mk.inj q₁
        refine (can_resource (r := none) (z' := (((s, t.1), st), c.shared.2)) (.ret _ _)).then ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact ⟨none, _, .draw none (Witness.mem_pure _) (.ret _ _), rfl, st, q₂ ▸ j, by rw [q₃]⟩
      · obtain ⟨st', j', o⟩ := Flat.inner' m st j
        refine (can_resource (r := some r) (z' := (((s, t₁.1), st'), c.shared.2)) ?_).then ?_
        · show Goes σ (_ <$> Prog.via _ (ite _ _ _)) _
          rw [if_neg q, via_map]
          exact (o.map _).map _
        · rintro _ _ ⟨rfl, rfl⟩
          exact .pure ⟨rfl, st', j', rfl⟩) (c, ()) ⟨_, ⟨fun _ => rfl, nofun⟩, by rw [← hc]⟩
  exact ⟨a, u.1, by rw [serve_via]; exact m.serve, rfl, by rw [e', j.2 rfl]⟩

/-! ## The start and the goals -/
def start (T : Tools G₃) (str : Crs G₃) : Cfg T := ⟨⟨(), ({2} : Finset ℕ).toList.map .corrupt⟩, fun _ => ((.init, ∅), .init _),
  ((str, .init), (.empty, fun _ _ => False), []), .init _, ()⟩
/-- The string can be drawn, and its matrices are 0. -/
def Origin (str : Crs G₃) : Prop := str ∈ (Moulin.Engine.distM 0 MoulinBlock.Engine.crs).support ∧ str.W = 0
theorem nth_zero (k : Fin 3 → ℕ) : (fun j => MoulinBlock.Engine.nth (0 : MoulinBlock.EngineWire.Matrices) (k j)) = 0 :=
  funext fun j => by unfold MoulinBlock.Engine.nth; split_ifs; exacts [rfl, rfl]
theorem walk_draws {Q S : Type} {R : Q → Type} {h : Host R S} {s} (p : MoulinBlock.Engine.M β) : ∀ a ∈ (Moulin.Engine.distM 0 p).support, Walk h (MoulinBlock.Engine.draws p) s a s := by
  induction p with
  | ret b => intro a m; cases (PMF.mem_support_pure_iff ..).1 m; exact .ret _ _
  | coin n k ih => intro a m; obtain ⟨i, hi, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact .draw i hi (ih i a m)
  | ask x k ih =>
    intro a m
    cases x with
    | hash x => exact ih _ a m
    | gauss s c => obtain ⟨i, hi, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact .draw i hi (ih i a m)
    | pick μ => obtain ⟨i, hi, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact .draw i hi (ih i a m)
/-- A program on the oracles and the engine's streams, in the open game. -/
abbrev Inner (σ : Streams T) (p : Prog (Flat.Ora G₃) (Flat.Ora.Ans _) α) (a : α) : Prop := Goes σ (p.via fun x => .ask (.inl x) .ret) a
theorem Inner.bind {p : Prog (Flat.Ora G₃) (Flat.Ora.Ans _) α} {f : α → Prog (Flat.Ora G₃) (Flat.Ora.Ans _) β} {a b} (h : Inner σ p a) (h' : Inner σ (f a) b) :
    Inner σ (p >>= f) b := by rw [Inner, via_bind]; exact Goes.bind h h'
theorem Inner.true {P : Prop} (h : P) : Inner σ (pure P) True := (eq_true h).symm ▸ Walk.ret _ _
theorem Goes.true {P : Prop} (h : P) : Goes σ (pure P) True := (eq_true h).symm ▸ Walk.ret _ _
theorem game_walk {str} (O : Origin str) {win : Goal (Wired T) α} {p : Moves T α} (h : Can σ p (start T str) fun a c => Goes σ (win a c) True) :
    Goes σ ((rulesOf T).game {2} win fun w => (Flat.lifted (fun _ => p) w).via (carry (τ := τ))) True := by
  obtain ⟨a, c, m, w⟩ := h
  refine Goes.bind (a := (a, c)) (Goes.bind (a := ((), (start T str).state, (start T str).shared)) ?_ ?_) w
  · refine Walk.map (a := ((), fun _ => (Machine.init, ∅), (start T str).shared.1)) _ (Inner.bind (a := str) (Inner.bind (a := str) ?_
      (Inner.bind (a := 0) (.draw 0 MoulinBlock.EngineWire.Witness.matrices_zero (.ret _ _)) ?_)) (.ret _ _))
    · exact Walk.via (walk_draws _ _ O.1)
    · have key (s : Crs G₃) (h : s.W = 0) : Inner σ (pure { s with W := fun j => MoulinBlock.Engine.nth (0 : MoulinBlock.EngineWire.Matrices) (G₃.point j - 1) }) s := by
        rw [(nth_zero _).trans h.symm]; exact .ret _ _
      exact key _ O.2
  · show Goes σ (Prog.serve _ (Prog.via _ (Prog.via _ p)) _) _
    rw [via_via, serve_via]; exact m
section
abbrev Plain (T : Tools G₃) := Log (P₃ T).onBoard
abbrev M₃ (T : Tools G₃) := Flat.board caps T limits 4
structure Told' (cmd : ℕ → Command τ) (w : Plain T) (k : ℕ → ℕ) (notes : List (ℕ × ℕ × Note τ)) : Prop where
  corrupt : ∀ i, w.Corrupt i ↔ i = 2
  started : ∀ i n t, w.Started i n t ↔ n < k i ∧ t = cmd n
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
theorem Told.plain {cmd} {w : Log (Wired T)} {k notes} (h : Told cmd w k notes) : Told' cmd (plain w) k notes := by
  refine ⟨fun i => Iff.trans ?_ (iff_of_eq (congrFun h.corrupt i)), fun i n t => plain_started.trans (h.started i n t), fun i n y => Iff.trans ?_ (h.noted i n y)⟩
  · simp only [Log.Corrupt, Channels.plain, List.mem_map]
    exact ⟨fun ⟨e, m, q⟩ => by cases e <;> cases q; exact m, fun m => ⟨_, m, rfl⟩⟩
  · simp only [Log.Noted, Channels.plain, List.mem_map]
    exact ⟨fun ⟨_, _, _, ⟨e, m, q⟩, l⟩ => by cases e <;> cases q; exact ⟨_, _, _, m, l⟩, fun ⟨_, _, _, m, l⟩ => ⟨_, _, _, ⟨_, m, rfl⟩, l⟩⟩
variable {x : Draw} {old : ℕ} {msg : Bytes} {w : Plain T} {k notes} (W : Told' (cmd x old msg) w k notes)
theorem party {c : ℕ} {P : ℕ → Prop} : w.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem bears {P : ℕ → Prop} {d} (h : ∀ j, P j → j = 2) : (M₃ T).tolerates com (@filter _ P d com.parties) := by
  have : #(@filter _ P d com.parties) ≤ 1 := (card_le_card fun c hc => mem_singleton.2 (h c (mem_filter.1 hc).2)).trans (card_singleton 2).le
  exact ⟨this.trans_lt (by (first | decide | exact of_decide_eq_true rfl)), this⟩
theorem few {P : ℕ → Prop} {d} (h : ∀ j, P j → j = 2) : ¬ 2 ≤ #(@filter _ P d com.parties) :=
  not_le.2 (((card_le_card fun c hc => mem_singleton.2 (h c (mem_filter.1 hc).2)).trans (card_singleton 2).le).trans_lt one_lt_two)
theorem verifies {key : Key} {s} (h : Hop.eval σ.tab ((protocol caps).verify () key msg s)) :
    Inner σ ((P₃ T).onBoard.verify () key msg s) True := on_goes (Witness.mem_of_eq
  ((Hop.fixed_eval σ.tab (p := (protocol caps).verify () key msg s) fun _ _ _ _ _ => trivial).trans (congrArg _ (eq_true h))))
include W
theorem unfair {h c} (n : ¬ (M₃ T).Honest w h c) : c = 2 := by_contra fun e => n ⟨party.2 trivial, fun q => e ((W.corrupt _).1 (party.1 q).1)⟩
theorem stays {s new} : ¬ (M₃ T).Agreed w s (hold x) new := fun ⟨aux, a⟩ => by
  have no (c n) : ¬ w.Started c n (.reshare (hold x) new aux) := fun e => by
    have := ((W.started ..).1 e).2; rcases n with _ | _ | _ | _ | n <;> cases this
  cases s
  · obtain ⟨c, _, p⟩ := a; exact let ⟨n, e⟩ := party.1 p; no c n e
  · exact few (fun c p => p.elim (fun p => let ⟨n, e⟩ := party.1 p; (no c n e).elim) (unfair W)) a
theorem protects (hk : 0 < k 0) (hn : (0, 0, .key (keyOn x)) ∈ notes) (s) : (M₃ T).Protects w s (hold x) := by
  refine ⟨.inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (W.started ..).2 ⟨hk, rfl⟩, (W.noted ..).2 hn⟩⟩, fun h r => ?_⟩
  obtain rfl : h = hold x := by
    induction r with
    | first => rfl
    | next _ a ih => exact absurd (ih ▸ a) (stays W)
  exact bears fun c p => unfair W p
end
theorem forged {x old msg} {w : Plain T} (e : σ.tab = table) (W : Told' (cmd x old msg) w (upto 1) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (Flat.logged ((M₃ T).bearing.unanswered 4) ⟨hold x, msg, sig0 0⟩ w) True := by
  have new : (M₃ T).New w w.Answered true 4 ⟨hold x, msg, sig0 0⟩ := fun h l => by
    obtain rfl : h = hold x := by induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd (ih ▸ a) (stays W)
    rintro ⟨r, -, en, -⟩
    exact few (fun j p => p.elim (fun ⟨y, p⟩ => by obtain ⟨n, -, p⟩ := party.1 p; simpa using (W.noted ..).1 p) (unfair W)) en
  exact Inner.bind (Inner.bind (verifies (e ▸ (Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ 0))) (.true ⟨trivial, (protects W one_pos (by simp) true).1, fun _ _ => trivial⟩))
    (.true ⟨trivial, Threshold.Refused.Proof.new_bearing.2 new⟩)
/-- The goal `signed` with the readers dropped. -/
def signed' : Goal (P₃ T).onBoard (Session τ × Request τ) := fun x g => do
  pure ((← (M₃ T).delivered x g) ∧ ∀ i ∈ x.2.signers, g.log.Answered i x.2 ∧ ∃ n, g.log.Noted i n (.token ()))
theorem signs {x : Draw} {old msg p} {w : Plain T} (F : Fine σ.tab x.A x.s msg p) (W : Told' (cmd x old msg) w (update (upto 4) 0 5)
    [(0, 4, .signature (sig x.A x.s p)), (1, 3, .release []), (0, 3, .release []), (1, 1, .token ()), (0, 1, .token ()), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (Flat.logged signed' (⟨hold x, 0, 4⟩, request (keyOn x) msg) w) True := by
  have notes (y) : y ∈ w.notes 0 4 ↔ y = .signature (sig x.A x.s p) := by
    have := W.noted 0 4 y
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false, show (4 = 3) = False from by (first | decide | exact of_decide_eq_true rfl),
      show (4 = 0) = False from by (first | decide | exact of_decide_eq_true rfl), show (4 = 1) = False from by (first | decide | exact of_decide_eq_true rfl), false_and, and_false] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have lv : (M₃ T).Live w true ⟨hold x, 0, 4⟩ (request (keyOn x) msg) := by
    refine ⟨fun q => absurd ((W.corrupt 0).1 q) (by (first | decide | exact of_decide_eq_true rfl)), (W.started ..).2 ⟨show 4 < 5 by (first | decide | exact of_decide_eq_true rfl), rfl⟩, ⟨(by decide : ({0, 1} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl, fun y hy _ => ?_, .inl rfl⟩,
      bears fun y p => by_contra fun e => p ⟨party.2 trivial, fun q => e ((W.corrupt _).1 (party.1 q))⟩, protects W (by (first | decide | exact of_decide_eq_true rfl)) (by simp) _, .first⟩
    have hy : y = 0 ∨ y = 1 := by simpa [request] using hy
    refine ⟨.inr (party.2 ⟨0, _, .inl ((W.started ..).2 ⟨by rcases hy with rfl | rfl <;> (first | decide | exact of_decide_eq_true rfl), rfl⟩),
      (W.noted ..).2 (by rcases hy with rfl | rfl <;> simp [request])⟩), fun p => ?_,
      party.2 ⟨3, (W.started ..).2 ⟨by rcases hy with rfl | rfl <;> (first | decide | exact of_decide_eq_true rfl), rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using (W.noted ..).1 p
  have ok : Hop.eval σ.tab ((protocol caps).verify () (keyOn x) msg (sig x.A x.s p)) := by
    have := F.valid x.sd.rho
    rw [← F.mat x.sd.rho] at this
    rw [key_snd F, ← F.mat x.sd.rho]; exact (Hop.eval_bind σ.tab (call (Oracle.expandA _)) _).mpr this
  have all {γ : Type} {f : γ → Prog (Flat.Ora G₃) (Flat.Ora.Ans _) Prop} (l : List γ) (h : ∀ y ∈ l, Inner σ (f y) True) :
      Inner σ (l.mapM f) (l.map fun _ => True) := by
    induction l with
    | nil => exact .ret _ _
    | cons y l ih => rw [List.mapM_cons]; exact (h y (by simp)).bind ((ih fun z m => h z (by simp [m])).bind (.ret _ _))
  refine Inner.bind (a := True) (Inner.bind (Inner.bind (all _ fun y m => by obtain rfl := (notes y).1 m; exact verifies ok)
    (.true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (.true ⟨lv, trivial⟩)) (.true ⟨trivial, fun y hy => ?_⟩)
  have hy : y = 0 ∨ y = 1 := by simpa [request] using hy
  exact ⟨⟨[], party.2 ⟨3, (W.started ..).2 ⟨by rcases hy with rfl | rfl <;> (first | decide | exact of_decide_eq_true rfl), rfl⟩, (W.noted ..).2 (by rcases hy with rfl | rfl <;> simp)⟩⟩,
    1, (W.noted ..).2 (by rcases hy with rfl | rfl <;> simp)⟩

/-! ## The two paths -/
theorem can_plain {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Cfg T) : Can σ (p.via oracle) c fun r c' => r = Hop.eval σ.tab p ∧ c' = c := by
  induction p with
  | ret => exact .pure ⟨rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih => exact (can_oracle z c).then fun _ _ ⟨e, e'⟩ => by subst e e'; exact ih _ (n _)
abbrev N₀ : Named := ⟨0, 0, 0, 0, 0, 0, 0⟩
theorem fit : Fit (· ∈ ({2} : Finset ℕ)) com := ⟨le_rfl, by (first | decide | exact of_decide_eq_true rfl), by (first | decide | exact of_decide_eq_true rfl), not_le.1 (few fun _ => mem_singleton.1)⟩
theorem both_pair {S : Finset (Fin 3)} {i j : Fin 3} (hi : i ∈ S \ G₃.C) (hj : j ∈ S \ G₃.C) (l : i < j) : i = 0 ∧ j = 1 := by
  have two {k : Fin 3} (h : k ∈ S \ G₃.C) : k ≠ 2 := fun e => (mem_sdiff.1 h).2 (by rw [mem_bad, e]; (first | decide | exact of_decide_eq_true rfl))
  have := two hi; have := two hj; omega
theorem bad_eq : G₃.C = {2} := by ext j; rw [mem_bad]; revert j; (first | decide | exact of_decide_eq_true rfl)
theorem paths (hP : MoulinBlock.EngineWire.Played.Plays) {num} (codes : Codes T num) {msg p str} (F : Fine table 0 0 msg p) (values : Values str 0) (O : Origin str) :
    Reaches table (Flat.logged signed').onWire (relay T num msg) ∧ Reaches table (Flat.logged ((M₃ T).bearing.unanswered 4)).onWire (forger T num msg) := by
  suffices ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧ ∀ (ok : MoulinBlock.EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok first → ok (stored old) →
      (∀ k, keyFor T k = .inl first ∨ keyFor T k = .inl (stored old) → ok' k) →
      Can ⟨table, g, ok, fl, ok'⟩ (relay T num msg) (start T str) (fun a c => Goes ⟨table, g, ok, fl, ok'⟩ ((Flat.logged signed').onWire a c) True) ∧
      Can ⟨table, g, ok, fl, ok'⟩ (forger T num msg) (start T str) fun a c =>
        Goes ⟨table, g, ok, fl, ok'⟩ ((Flat.logged ((M₃ T).bearing.unanswered 4)).onWire a c) True from
    ⟨fun g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a b c => game_walk O (h.2 ok ok' a b c).1⟩,
      fun g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a b c => game_walk O (h.2 ok ok' a b c).2⟩⟩
  intro g fl
  obtain ⟨Idle, i₀, plays⟩ := hP G₃ (face caps trio {2} 256) T.engine T.wider (rules 4) limits str
  have old_eq : made.old ∪ made.new = univ := (union_self _).trans on_eq
  obtain ⟨a, out, e, w, d, _, -, val, -, hold₁, i₁, len, seeded, walk⟩ := plays g (· = first) .init ∅ 0 made 14 _ (setup_ok trio_ok) made_ok i₀ id
    (fun _ => ⟨by (first | decide | exact of_decide_eq_true rfl), by (first | decide | exact of_decide_eq_true rfl)⟩) (show 0 + _ ≤ 4 by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl)) rfl (rules_ok Joined.Witness.fitting 4 _ made_ok) (Joined.Witness.programs _ _ _ made).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; rfl) values.1
  replace len : w.2.2.1.runs.length = 2 := len.trans (show 0 + _ = 2 by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl))
  obtain ⟨name, odd⟩ := codes (made, nonces made 0) 1 d
  generalize e₀ : num (made, nonces made 0) 1 d = old at name odd
  refine ⟨old, name, fun ok ok' ok₁ ok₂ ok₃ => ?_⟩
  let σ : Streams T := ⟨table, g, ok, fl, ok'⟩
  obtain ⟨f, hf, x₀, K⟩ := val e hold₁ ⟨old, keyOf 0 0, 0, 0⟩ 0
  let x : Draw := ⟨x₀, 0, 0⟩
  have nm : enrol caps false {2} .empty old gen = { Prep.empty with named := update Prep.empty.named old (some (gen, N₀)), count := (1, 0, 0) } :=
    congrArg (fun b : Prep => { b with coins := [] }) (if_pos ⟨rfl, fit, show (0 : ℕ × ℕ × ℕ) + (1, 0, 0) ≤ (1, 0, 2) by (first | decide | exact of_decide_eq_true rfl), trivial⟩)
  have ne : 2 ≠ old := by rintro rfl; omega
  have opens : Gets σ (opening T num) (start T str) fun r c => r = (keyOn x, old, str) ∧ ∃ b live l H, Both old l H 16 ∧ H 2 = [] ∧
      At (cmd x old msg) ((str, w), live, []) c (upto 1) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] (two (held old f x 0) (held old f x 1)) l b ∧
      b.count = (1, 0, 0) ∧ b.named 2 = none ∧ ∀ i, (i, 2, false) ∉ b.fetched := by
    refine Gets.then (P := fun a c => str = a ∧ start T str = c)
      ((can_resource (r := str) (z' := (start T str).shared) (.ret _ _)).mono fun _ _ q => ⟨_, q.1, rfl, q.2.symm⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (can_session (σ := σ) (ok := (· = first)) (y := ⟨old, keyOf 0 0, 0, 0⟩) (t := gen) (fun _ q => q ▸ ok₁)
      (walk (fun d => (0, ⟨num (made, nonces made 0) 1 d, keyOf 0 0, 0, 0⟩)) () []) (c := start T str) rfl (by rw [hold₁.1, e₀]; rfl)
      (by rw [hold₁.1]; exact task_made ..) (by rw [hold₁.1]; exact fun h => Bool.noConfusion h) ⟨rfl, by rw [nm]; simp⟩ hf).lift.then ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .need rfl ?_
    simp only [e₀, nm, if_pos (show (2 : Fin 3) ∈ (made.old ∪ made.new) ∩ G₃.C by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl)),
      show trimmed made 2 (a 2) = a 2 from if_pos (show 2 ∈ G₃.on 0 from on_eq.symm ▸ mem_univ _)]
    refine (can_keygen (cmd := cmd x old msg) (N := N₀) (u := ((str, w), _, [])) F K (one msg) rfl (by simp) (by simp) rfl (ok₃ _ (.inl (by rw [first, ← name]; rfl)))
      ⟨⟨funext fun i => by simp [Log.Corrupt, start], fun _ _ _ => by simp [Log.Started, start, upto], fun _ _ _ => by simp [Log.Noted, start]⟩,
        fun i => ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, rfl, fun _ _ e => by simp [start, Suite.Net.init] at e, rfl⟩).then ?_
    rintro _ c ⟨rfl, l, H, B, h2, A⟩
    exact .pure ⟨rfl, _, _, l, H, B, h2, A, rfl, by simp [Prep.give, Prep.empty, ne], fun i => by simp [Prep.give, Prep.empty, ne]⟩
  refine ⟨Can.then (show Gets σ (signing T num msg) (start T str) fun (a : Key) c =>
    Goes σ ((Flat.logged signed').onWire (⟨⟨a, com⟩, 0, 4⟩, request a msg) c) True from opens.then ?_)
    fun _ _ ⟨a, e, q⟩ => .pure (by subst e; exact q), Can.then opens ?_⟩
  swap
  · rintro _ c ⟨_, rfl, rfl, b, live, l, H, -, -, A, -⟩
    refine (can_oracle _ c).then ?_; rintro _ _ ⟨rfl, rfl⟩
    refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
    refine (can_oracle _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
    exact .pure (forged rfl A.told.plain)
  rintro _ c ⟨rfl, b, live, l, H, B, h2, A, count, fresh, unf⟩
  refine (can_take msg (B := B) (A := A)).then ?_
  rintro _ c ⟨l, B, A⟩
  obtain ⟨a', out', e', w', d', _, said, val', -, hold₂, -, -, -, walk'⟩ := plays g ok w _ _ (loaded old) 8 _ (setup_ok trio_ok) (loaded_ok old) i₁
    (by simp) nofun (by rw [len, bad_eq]; show 2 + #((({0, 1} : Finset (Fin 3)) ∪ ∅) \ {2}) ≤ 4; (first | decide | exact of_decide_eq_true rfl)) (by
      show Option.map _ (w.2.1.seeded (0, old % 2)) = _
      rw [odd, seeded 0 rfl]
      exact congrArg some (funext fun j => (ite_eq_right_iff.2 fun _ => (congrFun (nth_zero fun j => G₃.point j - 1) j).trans (congrFun O.2 j).symm))) (rules_ok Joined.Witness.fitting 4 _ (loaded_ok old))
    (Joined.Witness.programs _ _ _ (loaded old)).1 (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; exact ok₂) (values.2 old)
  rw [len, said rfl, ← hold₂.2.1] at walk'
  obtain ⟨lev, lv, G, hG, pub, X, Y, hE⟩ := val' e' hold₂ x
  have nm' : enrol caps false {2} ((b.join 2).join 2) 2 (bat x old) =
      { (b.join 2).join 2 with named := update b.named 2 (some (bat x old, N₀)), count := (1, 0, 1) } := by
    simp only [enrol, Prep.name, Prep.join, count]
    rw [if_pos ⟨fresh, ⟨fit, (by decide : ({0, 1} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl⟩, show ((1, 0, 0) : ℕ × ℕ × ℕ) + (0, 0, 1) ≤ (1, 0, 2) by (first | decide | exact of_decide_eq_true rfl), rfl⟩]; rfl
  refine (can_session (σ := σ) (y := ⟨2, keyOn x, 0, 0⟩) (t := bat x old) (fun _ => id) (walk' (fun _ => (2, ⟨0, keyOn x, 0, 0⟩)) () []) A.shared
    (by rw [hold₂.1]; rfl) (by rw [hold₂.1, lev]; exact task_loaded ..) (fun _ => .inl rfl) ⟨fresh, by rw [nm']; simp⟩ hG).lift.then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .need rfl (.need rfl ?_)
  simp only [hold₂.1, show (scene (rules 4) str (loaded old)).t = loaded old from rfl, nm', ← pub, lev]
  refine Gets.then (can_sign (N := N₀) (u := ((str, w'), _, [])) msg F ne K Y hE (by exact lv) (by dsimp only; rw [update_self]) (by simp) (by exact unf)
    (ok₃ _ (.inr rfl)) B h2 ⟨by exact A.told, by exact A.state, rfl, by exact A.tame⟩) ?_
  rintro _ c W
  exact .pure (signs (x := x) F W.plain)
attribute [local irreducible] Moulin.pick ranked sampleInBall take Moulin.Witness.answer in
/-- The table with the matrix 0 and a constant hash fits the key 0. -/
theorem fine0 (hA : Accepts row (2 ^ 41) 0) (msg) : Fine table 0 0 msg (Witness.pick0 0) := by
  have t : high (image 0 0) = Witness.key0.2 := congrArg high (funext fun _ => by simp [Common.image_zero, reduceQ])
  have v (κ c) : (maskedImage 0 0 κ c).val = q * (κ c).val := Joined.Path.image_val ⟨0, 0, 0, κ, 0, 0⟩ c
  refine ⟨fun _ => rfl, by simp [size_zero], Witness.bits_zero, fun κ => ⟨fun c => ?_, funext fun c => ?_⟩, fun _ => ?_, ?_, fun rho => ?_⟩
  · rw [v, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (κ c).2 (by (first | decide | exact of_decide_eq_true rfl))
  · rw [reduceQ, v, Nat.cast_mul, show ((q : ℕ) : Fq) = 0 from ZMod.natCast_self _, zero_mul,
      Common.image_zero]; rfl
  · simp only [Middle.pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]; exact Witness.pick_table ..
  · rw [show linearForm (Witness.pick0 0).c (cross row 0 0) (gram row 0) = 0 by simp [linearForm, cross, gram, paired, elt, Poly.mul, sides],
      Int.cast_zero, zero_add]
    exact hA
  · simp only [sig, Prod.fst_zero, modq_zero, scale_zero, add_zero, t, Joined.Path.hints_any]
    exact accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) ⟨rho, 0, _⟩ _
theorem origin0 : Origin (Joined.Path.pathString (box trio {2} 256)) := ⟨Joined.Path.pathString_mem (G := box trio {2} 256), rfl⟩
end Block.Active.Played
