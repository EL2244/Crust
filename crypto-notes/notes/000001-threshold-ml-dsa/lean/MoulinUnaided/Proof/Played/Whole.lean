import MoulinUnaided.Proof.Played.LaterSign
import MoulinUnaided.Proof.Played.Made
import MoulinUnaided.Proof.Played.Values
import MoulinUnaided.Proof.EngineWire.Relay
import MoulinUnaided.Proof.WireKeys.Streams
import MoulinUnaided.Proof.Logged
import MoulinUnaided.Proof.Keyed.Table
/-! # The whole path, from the constants to the goal -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Moulin.Engine (Crs Piece)
open EngineWire.Played (Plays top session nonces trimmed)
open IdealSigner (Oracle)
open Common.Threshold.Witness (leaves_bind leaves_all leaves_mono leaves_map)
open Common.Threshold.Witness.Idle (pr_zero lv_serve)
open MoulinUnaided.Witness (table sig0 accepts_table mem_unif)
open _root_.MoulinUnaided.Joined.Path (upto)
open _root_.MoulinUnaided.Keyed (Fine sig)
attribute [local irreducible] layout handed Engine.crs EngineWire.matrix Common.each session
variable {T : Tools G₃} {σ : Streams T} {α β : Type}

/-! ## A session of the engine in the game -/
theorem walk_base {G : Engine.Setup} {F : Engine.Face G} {Γ : EngineWire.Suite G} {Φ : EngineWire.Wider Γ} {ρ L s g ok y x w log r log'}
    (h : Walk (top (F := F) g ok y) (EngineWire.lines Φ ρ L s (.inl (.base x)) w) log r log') : r = (none, w) ∧ log' = log := by
  have e : EngineWire.lines Φ ρ L s (.inl (.base x)) w = if F.outer x then .ask (.inl (.base x)) fun r => .ret (some r, w) else .ret (none, w) := by
    show _ <$> ((_ <$> ((EngineWire.ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _) = _
    rw [EngineWire.ground, EngineWire.parties, Engine.answer]; split_ifs <;> rfl
  rw [e] at h
  split_ifs at h
  · cases h with | ask _ _ m => exact m.elim
  · cases h; exact ⟨rfl, rfl⟩
theorem can_session {p : EngineWire.Played.Player (rest caps trio {2} 256).face T.engine α} {ok} (le : ∀ h, ok h → σ.ok h) {s w a w' v e}
    (h : Walk (top σ.g ok ()) (p.serve (EngineWire.lines T.wider (rules 4) limits s) w) [] (a, w') [(v, e)]) {c : Cfg T} {b live coins f}
    (hc : c.shared.1 = ((s, w), (b, live), coins)) (tk : Takes caps {2} b v.sid (taskOf v.key e.t)) (hf : f ∈ (handed v (Engine.honestPart e)).support) :
    Can σ (p.via inEngine) c fun r c' => r = a ∧ c' = { c with shared := (((s, w'), ({ b.name caps (· ∈ ({2} : Finset ℕ)) v.sid (taskOf v.key e.t)
      ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (some f) }, update live v.sid (Live e.t (Layout.unlisted e.told))), coins), c.shared.2) } := by
  generalize e₁ : (({ b.name caps (· ∈ ({2} : Finset ℕ)) v.sid (taskOf v.key e.t) ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (some f) },
    update live v.sid (Live e.t (Layout.unlisted e.told))), coins) = st₁
  let J (log : List (Entry × Engine.Outputs G₃)) (st : Store trio {2} 256) := (log = [] → st = ((b, live), coins)) ∧ (log = [(v, e)] → st = st₁)
  have inner' {γ : Type} {q : EngineWire.Lines (rest caps trio {2} 256).face T.engine γ} {log x log'} (m : Walk (top σ.g ok ()) q log x log') (st) (j : J log st) :
      ∃ st', J log' st' ∧ Goes σ ((q.serve (onStore caps) st).via fun x => .ask (.inl x) .ret) (x, st') := by
    refine (m.sim (h' := atop (rel σ) fun x st => (onStore caps x st).via fun x => .ask (.inl x) .ret) (I := fun log u => J log u.1)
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
        exact (congrArg (On σ.tab · _) (if_pos tk)).mpr (On.draw.2 ⟨f, hf, .pure _⟩)
      · obtain ⟨y, hy⟩ : ∃ st', On σ.tab (around caps trio {2} 256 (.enter v' e') u.1) (some (), st') := by
          show ∃ st', On σ.tab (ite _ _ _) _
          split_ifs
          exacts [⟨_, On.draw.2 ⟨_, (PMF.support_nonempty _).some_mem, .pure _⟩⟩, ⟨_, .pure _⟩]
        exact ⟨(y, ()), on_goes hy, nofun, (absurd · q)⟩
    · obtain ⟨m, rfl, rfl⟩ := m
      exact ⟨u, .ask _ () ⟨le _ m, rfl⟩ (.ret _ _), j⟩
  obtain ⟨u, m, st, j, e'⟩ := h.unserve.sim (h' := atop (rel σ) fun y c => (inEngine y).serve host c)
    (I := fun t u => ∃ st, J t.2 st ∧ u.1 = { c with shared := (((s, t.1), st), c.shared.2) }) (fun y t r t₁ u ⟨st, j, e⟩ m => by
      suffices Can σ (inEngine y) u.1 fun a c' => a = r ∧ ∃ st, J t₁.2 st ∧ c' = { c with shared := (((s, t₁.1), st), c.shared.2) } by
        obtain ⟨_, c', m', rfl, q⟩ := this; exact ⟨(c', ()), m', q⟩
      rw [e]
      by_cases q : JoinedWhole.isBase caps T.engine y
      · obtain ⟨x, rfl⟩ : ∃ x, y = .inl (.base x) := by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact ⟨_, rfl⟩ | cases q
        obtain ⟨q₁, q₂⟩ := walk_base m
        obtain ⟨rfl, q₃⟩ := Prod.mk.inj q₁
        refine (can_resource (r := none) (z' := (((s, t.1), st), c.shared.2)) (.ret _ _)).then ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact ⟨none, _, .draw none (Witness.mem_pure _) (.ret _ _), rfl, st, q₂ ▸ j, by rw [q₃]⟩
      · obtain ⟨st', j', o⟩ := inner' m st j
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
def Origin (str : Crs G₃) : Prop := str ∈ (Engine.distM 0 Engine.crs).support ∧ str.W = 0
theorem nth_zero (k : Fin 3 → ℕ) : (fun j => Engine.nth (0 : EngineWire.Matrices) (k j)) = 0 :=
  funext fun j => by unfold Engine.nth; split_ifs; exacts [rfl, rfl]
theorem walk_draws {Q S : Type} {R : Q → Type} {h : Host R S} {s} (p : Engine.M β) : ∀ a ∈ (Engine.distM 0 p).support, Walk h (Engine.draws p) s a s := by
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
abbrev Inner (σ : Streams T) (p : Prog (Ora G₃) (Ora.Ans _) α) (a : α) : Prop := Goes σ (p.via fun x => .ask (.inl x) .ret) a
theorem Inner.bind {p : Prog (Ora G₃) (Ora.Ans _) α} {f : α → Prog (Ora G₃) (Ora.Ans _) β} {a b} (h : Inner σ p a) (h' : Inner σ (f a) b) :
    Inner σ (p >>= f) b := by rw [Inner, via_bind]; exact Goes.bind h h'
theorem Inner.true {P : Prop} (h : P) : Inner σ (pure P) True := (eq_true h).symm ▸ Walk.ret _ _
theorem Goes.true {P : Prop} (h : P) : Goes σ (pure P) True := (eq_true h).symm ▸ Walk.ret _ _
theorem game_walk {str} (O : Origin str) {win : Goal (Wired T) α} {p : Moves T α} (h : Can σ p (start T str) fun a c => Goes σ (win a c) True) :
    Goes σ ((model T).game {2} win fun w => (lifted (fun _ => p) w).via (carry (τ := τ))) True := by
  obtain ⟨a, c, m, w⟩ := h
  refine Goes.bind (a := (a, c)) (Goes.bind (a := ((), (start T str).state, (start T str).shared)) ?_ ?_) w
  · refine Walk.map (a := ((), fun _ => (Machine.init, ∅), (start T str).shared.1)) _ (Inner.bind (a := str) (Inner.bind (a := str) ?_
      (Inner.bind (a := 0) (.draw 0 EngineWire.Witness.matrices_zero (.ret _ _)) ?_)) (.ret _ _))
    · exact Walk.via (walk_draws _ _ O.1)
    · have key (s : Crs G₃) (h : s.W = 0) : Inner σ (pure { s with W := fun j => Engine.nth (0 : EngineWire.Matrices) (G₃.point j - 1) }) s := by
        rw [(nth_zero _).trans h.symm]; exact .ret _ _
      exact key _ O.2
  · show Goes σ (Prog.serve _ (Prog.via _ (Prog.via _ p)) _) _
    rw [via_via, serve_via]; exact m
section
abbrev Plain (T : Tools G₃) := Log (P₃ T).onBoard
abbrev M₃ (T : Tools G₃) := board caps T limits 4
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
variable {x : Draw} {old sid : ℕ} {msg : Bytes} {w : Plain T} {k notes} (W : Told' (cmd x old sid msg) w k notes)
theorem party {c : ℕ} {P : ℕ → Prop} : w.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem bears {P : ℕ → Prop} {d} (h : ∀ j, P j → j = 2) : (M₃ T).tolerates com (@filter _ P d com.parties) := by
  have : #(@filter _ P d com.parties) ≤ 1 := (card_le_card fun c hc => mem_singleton.2 (h c (mem_filter.1 hc).2)).trans (card_singleton 2).le
  exact ⟨this.trans_lt (by decide), this⟩
theorem few {P : ℕ → Prop} {d} (h : ∀ j, P j → j = 2) : ¬ 2 ≤ #(@filter _ P d com.parties) :=
  not_le.2 (((card_le_card fun c hc => mem_singleton.2 (h c (mem_filter.1 hc).2)).trans (card_singleton 2).le).trans_lt one_lt_two)
theorem verifies {key : Key} {s} (h : Hop.eval σ.tab ((protocol caps).verify () key msg s)) :
    Inner σ ((P₃ T).onBoard.verify () key msg s) True := on_goes (Witness.mem_of_eq
  ((Hop.fixed_eval σ.tab (p := (protocol caps).verify () key msg s) fun _ _ _ _ _ => trivial).trans (congrArg _ (eq_true h))))
include W
theorem unfair {h c} (n : ¬ (M₃ T).Honest w h c) : c = 2 := by_contra fun e => n ⟨party.2 trivial, fun q => e ((W.corrupt _).1 (party.1 q).1)⟩
theorem stays {s new} : ¬ (M₃ T).Agreed w s (hold x) new := fun ⟨aux, a⟩ => by
  have no (c n) : ¬ w.Started c n (.reshare (hold x) new aux) := fun e => by
    have := ((W.started ..).1 e).2; rcases n with _ | _ | _ | n <;> cases this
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
theorem forged {x old sid msg} {w : Plain T} (e : σ.tab = table) (W : Told' (cmd x old sid msg) w (upto 1) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (logged ((M₃ T).unanswered 4) ⟨hold x, msg, sig0 0⟩ w) True := by
  have new : (M₃ T).New w w.Answered true 4 ⟨hold x, msg, sig0 0⟩ := fun h l => by
    obtain rfl : h = hold x := by induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd (ih ▸ a) (stays W)
    rintro ⟨r, -, en, -⟩
    exact few (fun j p => p.elim (fun ⟨y, p⟩ => by obtain ⟨n, -, p⟩ := party.1 p; simpa using (W.noted ..).1 p) (unfair W)) en
  exact Inner.bind (Inner.bind (verifies (e ▸ (Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ 0))) (.true ⟨trivial, protects W one_pos (by simp) _⟩)) (.true ⟨trivial, new⟩)
theorem signed {x : Draw} {old sid msg p} {w : Plain T} (F : Fine σ.tab x.A x.s msg p) (W : Told' (cmd x old sid msg) w (update (upto 3) 0 4)
    [(0, 3, .signature (sig x.A x.s p)), (1, 2, .release []), (0, 2, .release []), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (logged (M₃ T).delivered (⟨hold x, 0, 3⟩, request (keyOn x) sid msg) w) True := by
  have notes (y) : y ∈ w.notes 0 3 ↔ y = .signature (sig x.A x.s p) := by
    have := W.noted 0 3 y
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false, show (3 = 2) = False from by decide,
      show (3 = 0) = False from by decide, false_and, and_false] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have lv : (M₃ T).Live w true ⟨hold x, 0, 3⟩ (request (keyOn x) sid msg) := by
    refine ⟨fun q => absurd ((W.corrupt 0).1 q) (by decide), (W.started ..).2 ⟨show 3 < 4 by decide, rfl⟩, ⟨(by decide : ({0, 1} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl, fun y hy _ => ?_, .inl rfl⟩,
      bears fun y p => by_contra fun e => p ⟨party.2 trivial, fun q => e ((W.corrupt _).1 (party.1 q))⟩, protects W (by decide) (by simp) _, .first⟩
    have hy : y = 0 ∨ y = 1 := by simpa [request] using hy
    refine ⟨.inr (party.2 ⟨0, _, .inl ((W.started ..).2 ⟨by rcases hy with rfl | rfl <;> decide, rfl⟩),
      (W.noted ..).2 (by rcases hy with rfl | rfl <;> simp [request])⟩), fun p => ?_,
      party.2 ⟨2, (W.started ..).2 ⟨by rcases hy with rfl | rfl <;> decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using (W.noted ..).1 p
  have ok : Hop.eval σ.tab ((protocol caps).verify () (keyOn x) msg (sig x.A x.s p)) := by
    have := F.valid x.sd.rho
    rw [← F.mat x.sd.rho] at this
    rw [key_snd F, ← F.mat x.sd.rho]; exact (Hop.eval_bind σ.tab (call (Oracle.expandA _)) _).mpr this
  have all {γ : Type} {f : γ → Prog (Ora G₃) (Ora.Ans _) Prop} (l : List γ) (h : ∀ y ∈ l, Inner σ (f y) True) :
      Inner σ (l.mapM f) (l.map fun _ => True) := by
    induction l with
    | nil => exact .ret _ _
    | cons y l ih => rw [List.mapM_cons]; exact (h y (by simp)).bind ((ih fun z m => h z (by simp [m])).bind (.ret _ _))
  exact Inner.bind (Inner.bind (all _ fun y m => by obtain rfl := (notes y).1 m; exact verifies ok)
    (.true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (.true ⟨lv, trivial⟩)

/-! ## The two paths -/
theorem can_plain {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Cfg T) : Can σ (p.via oracle) c fun r c' => r = Hop.eval σ.tab p ∧ c' = c := by
  induction p with
  | ret => exact .pure ⟨rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih => exact (can_oracle z c).then fun _ _ ⟨e, e'⟩ => by subst e e'; exact ih _ (n _)
abbrev N₀ : Named := ⟨0, 0, 0, 0, 0, 0, 0⟩
theorem fit : Fit (· ∈ ({2} : Finset ℕ)) com := ⟨le_rfl, by decide, by decide, not_le.1 (few fun _ => mem_singleton.1)⟩
theorem both_pair {S : Finset (Fin 3)} {i j : Fin 3} (hi : i ∈ S \ G₃.C) (hj : j ∈ S \ G₃.C) (l : i < j) : i = 0 ∧ j = 1 := by
  have two {k : Fin 3} (h : k ∈ S \ G₃.C) : k ≠ 2 := fun e => (mem_sdiff.1 h).2 (by rw [mem_bad, e]; decide)
  have := two hi; have := two hj; omega
theorem bad_eq : G₃.C = {2} := by ext j; rw [mem_bad]; revert j; decide
theorem paths (hP : Plays) {num} (codes : Codes T num) {ω A s msg p str} (F : Fine ω A s msg p) (values : Values str s) (O : Origin str) :
    (Reaches ω (built T) (relay T num msg) ∧ Reaches ω (logged (M₃ T).delivered).onWire (relay T num msg) ∧
      ((∀ rho, Witness.Tested ω (rho, high (image A s)) msg (sig A s p) s []) → Reaches ω (forced T ω) (relay T num msg))) ∧
      (ω = table → Reaches ω (logged ((M₃ T).unanswered 4)).onWire (forger T num msg)) := by
  suffices ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧ ∀ (ok : EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok first → ok (stored old) →
      (∀ k, keyFor T k = .inl first ∨ keyFor T k = .inl (stored old) → ok' k) →
      Can ⟨ω, g, ok, fl, ok'⟩ (relay T num msg) (start T str) (fun a c =>
        Goes ⟨ω, g, ok, fl, ok'⟩ ((logged (M₃ T).delivered).onWire a c) True ∧ Tied c a.1 a.2 ∧ ∃ rho sid, c.log.Noted 0 3 (.signature (sig A s p)) ∧
          Shared c sid s ∧ a = (⟨⟨(rho, high (image A s)), com⟩, 0, 3⟩, request (rho, high (image A s)) sid msg)) ∧
      (ω = table → Can ⟨ω, g, ok, fl, ok'⟩ (forger T num msg) (start T str) fun a c =>
        Goes ⟨ω, g, ok, fl, ok'⟩ ((logged ((M₃ T).unanswered 4)).onWire a c) True) from
    ⟨⟨fun g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a b c => game_walk O ((h.2 ok ok' a b c).1.mono fun _ _ q =>
        q.1.bind (Goes.true ⟨trivial, _, q.2.1⟩))⟩,
      fun g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a b c => game_walk O ((h.2 ok ok' a b c).1.mono fun _ _ q => q.1)⟩,
      fun tested g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a b c => game_walk O ((h.2 ok ok' a b c).1.mono
        fun _ _ ⟨q, q', rho, sid, n, sh, e⟩ => Goes.bind (p := built T _ _) (a := True) (q.bind (Goes.true ⟨trivial, _, q'⟩))
          (Goes.true ⟨trivial, _, s, sid, 0, by subst e; exact ⟨n, tested rho, rfl, sh⟩⟩))⟩⟩,
      fun e g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a b c => game_walk O ((h.2 ok ok' a b c).2 e)⟩⟩
  intro g fl
  obtain ⟨Idle, i₀, plays⟩ := hP G₃ (rest caps trio {2} 256).face T.engine T.wider (rules 4) limits str
  have old_eq : made.old ∪ made.new = univ := (union_self _).trans on_eq
  obtain ⟨a, out, e, w, d, _, -, val, -, hold₁, i₁, len, seeded, walk⟩ := plays g (· = first) .init ∅ 0 made 14 _ (setup_ok trio_ok) made_ok i₀ id
    (fun _ => ⟨by decide, by decide⟩) (show 0 + _ ≤ 4 by rw [old_eq, bad_eq]; decide) rfl (rules_ok 4 _ made_ok) (Joined.Witness.programs made_ok).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; rfl) values.1
  replace len : w.2.2.1.runs.length = 2 := len.trans (show 0 + _ = 2 by rw [old_eq, bad_eq]; decide)
  obtain ⟨name, odd⟩ := codes (made, nonces made 0) 1 d
  generalize e₀ : num (made, nonces made 0) 1 d = old at name odd
  refine ⟨old, name, fun ok ok' ok₁ ok₂ ok₃ => ?_⟩
  let σ : Streams T := ⟨ω, g, ok, fl, ok'⟩
  obtain ⟨f, hf, x₀, K⟩ := val e hold₁ ⟨old, keyOf 0 0, 0, 0⟩ A
  let x : Draw := ⟨x₀, A, s⟩
  obtain ⟨Mid, keys, signs⟩ := later T σ old
  have nm : Prep.empty.name caps (· ∈ ({2} : Finset ℕ)) old gen N₀ = { Prep.empty with named := update Prep.empty.named old (some (gen, N₀)), count := (1, 0, 0) } :=
    if_pos ⟨rfl, fit, by decide⟩
  have opens : Gets σ (opening T num) (start T str) fun r c => r = (keyOn x, old, str) ∧ ∃ b live, (∀ sid msg, Told (cmd x old sid msg) c.log (upto 1)
      [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) ∧ Mid f x c.state c.shared.2.1 ∧ c.shared.1 = ((str, w), (b, live), []) ∧ b.count = (1, 0, 0) ∧
      ∀ sid ≠ old, b.named sid = none ∧ ∀ i, (i, sid, false) ∉ b.fetched := by
    refine Gets.then (P := fun a c => str = a ∧ start T str = c)
      ((can_resource (r := str) (z' := (start T str).shared) (.ret _ _)).mono fun _ _ q => ⟨_, q.1, rfl, q.2.symm⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (can_session (σ := σ) (ok := (· = first)) (fun _ q => q ▸ ok₁) (walk (fun d => ⟨num (made, nonces made 0) 1 d, keyOf 0 0, 0, 0⟩) () []) (c := start T str) rfl
      (by rw [hold₁.1, e₀]; erw [task_made]; exact ⟨rfl, by rw [nm]; simp⟩) (e₀ ▸ hf)).lift.then ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .need rfl ?_
    simp only [e₀, hold₁.1, show (Engine.scene (rules 4) str made).t = made from rfl, task_made, nm,
      if_pos (show (2 : Fin 3) ∈ (made.old ∪ made.new) ∩ G₃.C by rw [old_eq, bad_eq]; decide),
      show trimmed made 2 (a 2) = a 2 from if_pos (show 2 ∈ G₃.on 0 from on_eq.symm ▸ mem_univ _)]
    refine (keys _ f _ x _ _ _ _ N₀ msg p F (fun _ => ⟨funext fun i => by simp [Log.Corrupt, start], fun _ _ _ => by simp [Log.Started, start, upto],
      fun _ _ _ => by simp [Log.Noted, start]⟩) rfl rfl K (by simp) (by simp) rfl (ok₃ _ (.inl (by rw [first, ← name]; rfl)))).then ?_
    rintro _ c ⟨rfl, told, mid, sh⟩
    exact .pure ⟨rfl, _, _, told, mid, sh, rfl, fun sid ne => ⟨by simp [Prep.give, Prep.empty, ne], fun i => by simp [Prep.give, Prep.empty, ne]⟩⟩
  refine ⟨Can.then (show Gets σ (signing T num msg) (start T str) fun (a : Key × ℕ) c =>
    Goes σ ((logged (M₃ T).delivered).onWire (⟨⟨a.1, com⟩, 0, 3⟩, request a.1 a.2 msg) c) True ∧ Tied c ⟨⟨a.1, com⟩, 0, 3⟩ (request a.1 a.2 msg) ∧
      c.log.Noted 0 3 (.signature (sig A s p)) ∧ Shared c a.2 s ∧ a.1 = (x.sd.rho, high (image A s)) from opens.then ?_)
    fun _ _ ⟨a, e, q⟩ => .pure (by subst e; exact ⟨q.1, q.2.1, _, a.2, q.2.2.1, q.2.2.2.1, by rw [← q.2.2.2.2]; rfl⟩), fun e => Can.then opens ?_⟩
  swap
  · rintro _ c ⟨_, rfl, rfl, b, live, told, mid, sh, count, fresh⟩
    refine (can_oracle _ c).then ?_; rintro _ _ ⟨rfl, rfl⟩
    refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
    refine (can_oracle _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
    subst e
    exact .pure (forged rfl (told 0 msg).plain)
  rintro _ c ⟨rfl, b, live, told, mid, sh, count, fresh⟩
  obtain ⟨a', out', e', w', d', _, said, val', -, hold₂, -, -, -, walk'⟩ := plays g ok w _ _ (loaded old) 8 _ (setup_ok trio_ok) (loaded_ok old) i₁
    (by simp) nofun (by rw [len, bad_eq]; show 2 + #((({0, 1} : Finset (Fin 3)) ∪ ∅) \ {2}) ≤ 4; decide) (by
      show Option.map _ (w.2.1.seeded (0, old % 2)) = _
      rw [odd, seeded 0 rfl]
      exact congrArg some (funext fun j => (ite_eq_right_iff.2 fun _ => (congrFun (nth_zero fun j => G₃.point j - 1) j).trans (congrFun O.2 j).symm))) (rules_ok 4 _ (loaded_ok old))
    (Joined.Witness.programs (loaded_ok old)).1 (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; exact ok₂) (values.2 old)
  rw [len, said rfl, ← hold₂.2.1] at walk'
  obtain ⟨-, even⟩ := codes (loaded old, nonces (loaded old) 2) 0 d'
  generalize e₁ : num (loaded old, nonces (loaded old) 2) 0 d' = sid at even
  have ne : sid ≠ old := by rintro rfl; omega
  obtain ⟨lv, G, hG, pub, X, Y⟩ := val' e' hold₂ x sid
  have nm' : b.name caps (· ∈ ({2} : Finset ℕ)) sid (bat x old) N₀ = { b with named := update b.named sid (some (bat x old, N₀)), count := (1, 0, 1) } := by
    rw [Prep.name]; simp only [count]
    exact if_pos ⟨(fresh sid ne).1, ⟨fit, (by decide : ({0, 1} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl⟩, by decide⟩
  refine (can_session (σ := σ) (fun _ => id) (walk' (fun d => ⟨num (loaded old, nonces (loaded old) 2) 0 d, keyOn x, 0, 0⟩) () []) sh
    (by rw [hold₂.1, e₁]; erw [task_loaded]; exact ⟨(fresh sid ne).1, by rw [nm']; simp⟩) (e₁ ▸ hG)).lift.then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .need rfl (.need rfl ?_)
  simp only [e₁, hold₂.1, show (Engine.scene (rules 4) str (loaded old)).t = loaded old from rfl, task_loaded, nm', ← pub]
  refine Gets.then (signs _ f _ x G X sid msg _ _ _ _ _ N₀ p F ne (by exact told sid msg) (by exact mid) rfl K Y (by rw [update_self]; exact lv) (by simp)
    (by simp) (by exact (fresh sid ne).2) (ok₃ _ (.inr rfl)) (by simp)) ?_
  rintro _ c ⟨W, tied, sh⟩
  exact .pure ⟨signed (x := x) F W.plain, tied, (W.noted ..).2 (.head _), sh, key_snd (x := x) F⟩
theorem walk_played {ω} {win : Goal (Wired T) α} {p : Moves T α} (h : Reaches ω win p) :
    Walk (still ω) (played (model T) win fun _ => p) () True () := by
  obtain ⟨old, -, w⟩ := h (fun y => (T.prf default (.inl y.2)).1) fun y => (T.prf default (.inr (T.suite.hashed y.2))).2
  have key (k : PairKey T) (x) (K : PairKey T → Option (Octets 32)) (i : ∀ h y, K h = some y → y = default) : ∃ K', (∀ h y, K' h = some y → y = default) ∧
      Walk (still ω) (underKeys (RO := Oracle.Answer) T.prf (.inr (k, x)) K) () (T.prf default x, K') () := by
    rcases e : K k with _ | y
    · refine ⟨update K k (some default), fun h y q => ?_, ?_⟩
      · by_cases c : h = k
        exacts [by subst c; simpa using q.symm, i h y (by simpa [c] using q)]
      · simp only [underKeys, Suite.lookup, e]; exact .draw default (mem_unif _) (.ret _ _)
    · exact ⟨K, i, by simp only [underKeys, Suite.lookup, e, i _ _ e]; exact .ret _ _⟩
  obtain ⟨u, m, -⟩ := (w (fun _ => True) (fun _ => True) trivial trivial fun _ _ => trivial).sim
    (h' := atop (still ω) fun y K => (merged T y).serve (underKeys T.prf) K) (I := fun _ u => ∀ h y, u.1 h = some y → y = default)
    (fun y _ r _ u i m => by
      rcases y with (z | y) | y
      · exact ⟨u, .ask r () m (.ret _ _), i⟩
      all_goals
        obtain ⟨-, rfl⟩ := m
        obtain ⟨K', i', o⟩ := key _ _ u.1 i
        exact ⟨(K', ()), Walk.bind o (.ret _ _), i'⟩) (fun _ => none, ()) nofun
  refine Walk.map (a := (True, u.1)) Prod.fst ?_
  rw [serve_via]; exact m.serve
theorem chance_pos {ω} {win : Goal (Wired T) α} {p : Moves T α} (h : Reaches ω win p) : 0 < watched (model T) win fun _ => p :=
  Walk.pos (g := ω) (fun z => by cases z <;> exact mem_unif _) (walk_played h)
attribute [local irreducible] Moulin.pick ranked sampleInBall take Moulin.Witness.answer in
/-- The table with the matrix 0 and a constant hash fits the key 0. -/
theorem fine0 (msg) : Fine table 0 0 msg (Witness.pick0 0) := by
  have t : high (image 0 0) = Witness.key0.2 := congrArg high (funext fun _ => by simp [Common.image_zero, reduceQ])
  have v (κ c) : (maskedImage 0 0 κ c).val = q * (κ c).val := Path.image_val ⟨0, 0, 0, κ, 0, 0⟩ c
  refine ⟨fun _ => rfl, by simp [size_zero], Witness.bits_zero, fun κ => ⟨fun c => ?_, funext fun c => ?_⟩, fun _ => ?_, ?_, fun rho => ?_⟩
  · rw [v, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (κ c).2 (by decide)
  · rw [reduceQ, v, Nat.cast_mul, show ((q : ℕ) : Fq) = 0 from ZMod.natCast_self _, zero_mul,
      Common.image_zero]; rfl
  · simp only [Middle.pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]; exact Witness.pick_table ..
  · rw [show linearForm (Witness.pick0 0).c (cross .small 0 0) (gram .small 0) = 0 by simp [linearForm, cross, gram, paired, elt, Poly.mul, sides],
      Int.cast_zero, zero_add]
    exact Path.admitted
  · simp only [sig, Prod.fst_zero, modq_zero, scale_zero, add_zero, t, Path.hints_any]
    exact accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) ⟨rho, 0, _⟩ _
theorem origin0 : Origin (Moulin.Proof.Wit.pathString (box trio {2} 256)) := ⟨Moulin.Proof.Wit.pathString_mem (G := box trio {2} 256), rfl⟩
theorem same : Watched := fun _ _ _ _ => rfl
theorem needed : Needed := fun T i k A hi => by
  let I : Event (Wired T) → Prop | .step j _ x _ _ => ¬ (j = i ∧ starts k (x.map id (·.1))) | .corrupt j => j = 2
  refine pr_zero _ _ (leaves_map _ _ (WireKeys.leaves_serve (WireKeys.leaves_via ?_ _) _ _))
  refine leaves_bind _ _ (leaves_mono _ (P := fun r => ∀ e ∈ r.2.log.events, I e) ?_ fun x hx => ?_)
  · refine leaves_bind _ _ (leaves_all _ fun r => leaves_mono _ (lv_serve (fun g : Cfg T => ∀ e ∈ g.log.events, I e) _
      (Witness.logged_answer (dead T i k) I (fun _ _ _ _ _ _ h => h.2) fun _ _ h => h.elim) _ _ (leaves_all _ fun _ => trivial) fun e m => ?_)
      fun _ h => h.2)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    exact mem_singleton.1 (mem_toList.1 hj)
  refine leaves_bind _ _ (leaves_bind _ _ (leaves_all _ fun _ => ?_))
  rintro ⟨⟨-, n, sid, a, _, pub, W, Z, -, -, all⟩, mem⟩
  obtain ⟨b, -, -, -, -, -, w, v, s, z, r₁, -, r₂, r₃, r₄, -⟩ := all i mem fun c => hi (hx _ c)
  have no {L y} (r : Witness.padded x.2.log id n x.1.2 L y) : ¬ starts k (L.head?.elim (.inl (.sign x.1.2)) .inr) := fun q =>
    let ⟨_, _, r⟩ := r; let ⟨_, _, _, m, e, _⟩ := r i mem; hx _ m ⟨rfl, e ▸ q⟩
  fin_cases k
  exacts [no r₁ trivial, no r₂ trivial, no r₃ trivial, no r₄ trivial]
theorem delivers (hP : Plays) : Delivers := fun _ _ msg c => chance_pos (paths hP c (fine0 msg) values origin0).1.1
theorem forges (hP : Plays) : Forges := fun _ _ msg c => chance_pos ((paths hP c (fine0 msg) values origin0).2 rfl)
theorem made_of (hP : Plays) : Made := fun _ _ msg _ _ _ _ _ _ _ _ F₀ Ψ _ _ c ha hb =>
  ⟨made_pos F₀ Ψ ha hb (paths hP c (fine0 msg) values origin0).1.2.1, made_pos F₀ Ψ ha hb ((paths hP c (fine0 msg) values origin0).2 rfl)⟩
theorem forces (hP : Plays) : Forced := ⟨_, _, fun _ _ c => pos_iff_ne_zero.2 (walk_fixed.1 (walk_played
  ((paths hP c MoulinUnaided.Keyed.fine values_keyed ⟨Moulin.Proof.Wit.keyedString_mem (G := box trio {2} 256), rfl⟩).1.2.2 MoulinUnaided.Keyed.tested)))⟩
end MoulinUnaided.OneKey.Played
