import MoulinUnaided.Requests.Proof.Path.Sign
import Common.Threshold.Refused.Proof.Bearing
/-! # The whole path, from the constants to the goal -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played
open MoulinUnaided.Lists (τ' rounds' State wide)
open OneKey.Played
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Moulin.Engine (Crs Piece)
open EngineWire.Played (Plays session nonces trimmed)
open IdealSigner (Oracle)
open Common.Threshold.Witness (leaves_bind leaves_all leaves_mono leaves_map)
open Common.Threshold.Witness.Idle (pr_zero lv_serve)
open MoulinUnaided.Witness (table sig0 accepts_table mem_unif)
open _root_.MoulinUnaided.Joined.Path (upto)
open _root_.MoulinUnaided.Keyed (Fine sig)
attribute [local irreducible] layout handed Engine.crs EngineWire.matrix Common.each session
variable {T : Tools G₃} {σ : Streams T} {α β : Type}

/-! ## A session of the engine in the game -/
theorem can_session {p : EngineWire.Played.Player (rest caps trio {2} 256).face T.engine α} {ok} (le : ∀ h, ok h → σ.ok h) {s w a w' v e}
    (h : Walk (EngineWire.Played.top σ.g ok ()) (p.serve (EngineWire.lines T.wider (rules 4) limits s) w) [] (a, w') [(v, e)]) {c : Cfg T} {b live coins f}
    (hc : c.shared.1 = ((s, w), (b, live), coins)) (tk : Takes caps {2} b v.sid (taskOf v.key e.t)) (hf : f ∈ (handed v (Engine.honestPart e)).support) :
    Can σ (p.via inEngine) c fun r c' => r = a ∧ c' = { c with shared := (((s, w'), ({ b.name caps (· ∈ ({2} : Finset ℕ)) v.sid (taskOf v.key e.t)
      ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (some f) }, update live v.sid (Live e.t (Layout.unlisted e.told))), coins), c.shared.2) } := by
  generalize e₁ : (({ b.name caps (· ∈ ({2} : Finset ℕ)) v.sid (taskOf v.key e.t) ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (some f) },
    update live v.sid (Live e.t (Layout.unlisted e.told))), coins) = st₁
  let J (log : List (Entry × Engine.Outputs G₃)) (st : Store trio {2} 256) := (log = [] → st = ((b, live), coins)) ∧ (log = [(v, e)] → st = st₁)
  have inner' {γ : Type} {q : EngineWire.Lines (rest caps trio {2} 256).face T.engine γ} {log x log'} (m : Walk (EngineWire.Played.top σ.g ok ()) q log x log') (st) (j : J log st) :
      ∃ st', J log' st' ∧ Goes σ ((q.serve (Bare.onStore caps) st).via fun x => .ask (.inl x) .ret) (x, st') := by
    refine (m.sim (h' := atop (rel σ) fun x st => (Bare.onStore caps x st).via fun x => .ask (.inl x) .ret) (I := fun log u => J log u.1)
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
      by_cases q : isBase caps T.engine y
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
/-- On any streams, the open game has a path to the goal that reads under two keys alone. -/
def Reaches (ω : Middle.Table) (win : Goal (Wired T) α) (p : Moves T α) : Prop := ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧
  ∀ (ok : EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok first → ok (stored old) →
    (∀ k, keyFor T k = .inl first ∨ keyFor T k = .inl (stored old) → ok' k) →
    Walk (rel ⟨ω, g, ok, fl, ok'⟩) ((model T).game {2} win fun w => (Bare.lifted (fun _ => p) w).via (carry (τ := τ'))) () True ()
def spite : Goal (P₃ T).onBoard (Forgery τ' × Request τ') := fun x g => do
  pure ((← (Bare.board caps T limits 4).bearing.unanswered 4 x.1 g) ∧ g.log.Started 0 2 (.sign x.2) ∧ g.log.Noted 0 2 (.release []))
/-- The goal of the relay, on the protocol with no readers. -/
def took : Goal (P₃ T).onBoard (Session τ' × Request τ') := fun x g => do
  pure ((← (Bare.board caps T limits 4).delivered x g) ∧ ∀ i ∈ x.2.signers, g.log.Started i 2 (.sign x.2) ∧ g.log.Noted i 2 (.release []))
def start (T : Tools G₃) (str : Crs G₃) : Cfg T := ⟨⟨(), ({2} : Finset ℕ).toList.map .corrupt⟩, fun _ => (((.init, fun _ => none), ∅), .init _),
  ((str, .init), (.empty, fun _ _ => False), []), .init _, ()⟩
/-- A program on the oracles and the engine's streams, in the open game. -/
abbrev Inner (σ : Streams T) (p : Prog (OneKey.Ora G₃) (OneKey.Ora.Ans _) α) (a : α) : Prop := Goes σ (p.via fun x => .ask (.inl x) .ret) a
theorem Inner.bind {p : Prog (OneKey.Ora G₃) (OneKey.Ora.Ans _) α} {f : α → Prog (OneKey.Ora G₃) (OneKey.Ora.Ans _) β} {a b} (h : Inner σ p a) (h' : Inner σ (f a) b) :
    Inner σ (p >>= f) b := by rw [Inner, via_bind]; exact Goes.bind h h'
theorem Inner.true {P : Prop} (h : P) : Inner σ (pure P) True := (eq_true h).symm ▸ Walk.ret _ _
theorem Goes.true {P : Prop} (h : P) : Goes σ (pure P) True := (eq_true h).symm ▸ Walk.ret _ _
theorem game_walk {str} (O : Origin str) {win : Goal (Wired T) α} {p : Moves T α} (h : Can σ p (start T str) fun a c => Goes σ (win a c) True) :
    Goes σ ((model T).game {2} win fun w => (Bare.lifted (fun _ => p) w).via (carry (τ := τ'))) True := by
  obtain ⟨a, c, m, w⟩ := h
  refine Goes.bind (a := (a, c)) (Goes.bind (a := ((), (start T str).state, (start T str).shared)) ?_ ?_) w
  · refine Walk.map (a := ((), fun _ => ((Machine.init, fun _ => none), ∅), (start T str).shared.1)) _ (Inner.bind (a := str) (Inner.bind (a := str) ?_
      (Inner.bind (a := 0) (.draw 0 EngineWire.Witness.matrices_zero (.ret _ _)) ?_)) (.ret _ _))
    · exact Walk.via (walk_draws _ _ O.1)
    · have key (s : Crs G₃) (h : s.W = 0) : Inner σ (pure { s with W := fun j => Engine.nth (0 : EngineWire.Matrices) (G₃.point j - 1) }) s := by
        rw [(nth_zero _).trans h.symm]; exact .ret _ _
      exact key _ O.2
  · show Goes σ (Prog.serve _ (Prog.via _ (Prog.via _ p)) _) _
    rw [via_via, serve_via]; exact m
section
abbrev Bared (T : Tools G₃) := Log (P₃ T).onBoard
abbrev holding (x : Draw) : Holding τ' := ⟨keyOn x, crew⟩
abbrev M₃ (T : Tools G₃) := Bare.board caps T limits 4
structure Told' (cmd : ℕ → Command τ') (w : Bared T) (k : ℕ → ℕ) (notes : List (ℕ × ℕ × Note τ')) : Prop where
  corrupt : ∀ i, w.Corrupt i ↔ i = 2
  started : ∀ i n t, w.Started i n t ↔ n < k i ∧ t = cmd n
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
theorem Told.plain {cmd} {w : Log (Wired T)} {k notes} (h : Told cmd w k notes) : Told' cmd (plain w) k notes := by
  refine ⟨fun i => Iff.trans ?_ (iff_of_eq (congrFun h.corrupt i)), fun i n t => plain_started.trans (h.started i n t), fun i n y => Iff.trans ?_ (h.noted i n y)⟩
  · simp only [Log.Corrupt, Channels.plain, List.mem_map]
    exact ⟨fun ⟨e, m, q⟩ => by cases e <;> cases q; exact m, fun m => ⟨_, m, rfl⟩⟩
  · simp only [Log.Noted, Channels.plain, List.mem_map]
    exact ⟨fun ⟨_, _, _, ⟨e, m, q⟩, l⟩ => by cases e <;> cases q; exact ⟨_, _, _, m, l⟩, fun ⟨_, _, _, m, l⟩ => ⟨_, _, _, ⟨_, m, rfl⟩, l⟩⟩
variable {x : Draw} {old sid : ℕ} {msg : Bytes} {ls : List Slot} {w : Bared T} {k notes} (W : Told' (cmd x old sid msg ls) w k notes)
theorem party {c : ℕ} {P : ℕ → Prop} : w.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem bears {P : ℕ → Prop} {d} (h : ∀ j, P j → j = 2) : (M₃ T).tolerates crew (@filter _ P d crew.parties) := by
  have : #(@filter _ P d crew.parties) ≤ 1 := (card_le_card fun c hc => mem_singleton.2 (h c (mem_filter.1 hc).2)).trans (card_singleton 2).le
  exact ⟨this.trans_lt (by decide), this⟩
theorem few {P : ℕ → Prop} {d} (h : ∀ j, P j → j = 2) : ¬ 2 ≤ #(@filter _ P d crew.parties) :=
  not_le.2 (((card_le_card fun c hc => mem_singleton.2 (h c (mem_filter.1 hc).2)).trans (card_singleton 2).le).trans_lt one_lt_two)
theorem verifies {key : Key} {s} (h : Hop.eval σ.tab ((protocol caps).verify () key msg s)) :
    Inner σ ((P₃ T).onBoard.verify () key msg s) True := on_goes (Witness.mem_of_eq
  ((Hop.fixed_eval σ.tab (p := (protocol caps).verify () key msg s) fun _ _ _ _ _ => trivial).trans (congrArg _ (eq_true h))))
include W
theorem unfair {h c} (n : ¬ (M₃ T).Honest w h c) : c = 2 := by_contra fun e => n ⟨party.2 trivial, fun q => e ((W.corrupt _).1 (party.1 q).1)⟩
theorem stays {s new} : ¬ (M₃ T).Agreed w s (holding x) new := fun ⟨aux, a⟩ => by
  have no (c n) : ¬ w.Started c n (.reshare (holding x) new aux) := fun e => by
    have := ((W.started ..).1 e).2; rcases n with _ | _ | _ | n <;> cases this
  cases s
  · obtain ⟨c, _, p⟩ := a; exact let ⟨n, e⟩ := party.1 p; no c n e
  · exact few (fun c p => p.elim (fun p => let ⟨n, e⟩ := party.1 p; (no c n e).elim) (unfair W)) a
theorem protects (hk : 0 < k 0) (hn : (0, 0, .key (keyOn x)) ∈ notes) (s) : (M₃ T).Protects w s (holding x) := by
  refine ⟨.inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (W.started ..).2 ⟨hk, rfl⟩, (W.noted ..).2 hn⟩⟩, fun h r => ?_⟩
  obtain rfl : h = holding x := by
    induction r with
    | first => rfl
    | next _ a ih => exact absurd (ih ▸ a) (stays W)
  exact bears fun c p => unfair W p
end
theorem forged {x old sid msg ls m k notes} {w : Bared T} (e : σ.tab = table) (W : Told' (cmd x old sid msg ls) w k notes) (hk : 0 < k 0)
    (hn : (0, 0, .key (keyOn x)) ∈ notes) (no : m ≠ msg ∨ ∀ n y, (1, n, .release y) ∉ notes) :
    Inner σ (Bare.logged ((M₃ T).bearing.unanswered 4) ⟨holding x, m, sig0 0⟩ w) True := by
  have new : (M₃ T).New w w.Answered true 4 ⟨holding x, m, sig0 0⟩ := fun h l => by
    obtain rfl : h = holding x := by induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd (ih ▸ a) (stays W)
    rintro ⟨r, ⟨-, rm⟩, en, all, -⟩
    refine few (fun j p => p.elim (fun ⟨y, p⟩ => ?_) (unfair W)) en
    obtain ⟨n, p, -⟩ := party.1 p
    obtain rfl : r = request (keyOn x) sid msg ls := by have := ((W.started ..).1 p).2; rcases n with _ | _ | _ | n <;> cases this; rfl
    obtain ⟨y, q⟩ := all 1 (by simp [request]) (by_contra fun c => absurd (unfair W c) (by decide))
    obtain ⟨n, -, q⟩ := party.1 q
    exact no.elim (fun c => absurd rm.symm c) fun c => absurd ((W.noted ..).1 q) (c _ _)
  exact Inner.bind (Inner.bind (verifies (e ▸ (Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table m table (call <| Oracle.hash ·) (fun _ => rfl) _ 0)))
    (.true ⟨trivial, (protects W hk hn false).1, fun _ _ => trivial⟩)) (.true ⟨trivial, Common.Threshold.Refused.Proof.new_bearing.2 new⟩)
theorem signed {x : Draw} {old sid msg p ls} {w : Bared T} (F : Fine σ.tab x.A x.s msg p) (W : Told' (cmd x old sid msg ls) w (update (upto 3) 0 4)
    [(0, 3, .signature (sig x.A x.s p)), (1, 2, .release []), (0, 2, .release []), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (Bare.logged (M₃ T).delivered (⟨holding x, 0, 3⟩, request (keyOn x) sid msg ls) w) True := by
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
  have lv : (M₃ T).Live w true ⟨holding x, 0, 3⟩ (request (keyOn x) sid msg ls) := by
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
  have all {γ : Type} {f : γ → Prog (OneKey.Ora G₃) (OneKey.Ora.Ans _) Prop} (l : List γ) (h : ∀ y ∈ l, Inner σ (f y) True) :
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
theorem can_bet (e : σ.tab = table) (key m) (c : Cfg T) : Can σ (bet T key m) c fun r c' => r = ⟨⟨key, crew⟩, m, sig0 0⟩ ∧ c' = c := by
  refine (can_oracle _ c).then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
  refine (can_oracle _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
  exact .pure ⟨by rw [e]; rfl, rfl⟩
theorem paths (hP : Plays) {num} (codes : Codes T num) {ω A s msg p str} (F : Fine ω A s msg p) (values : Values str s) (O : Origin str) :
    (∀ ls : List Slot, ls.Nodup → (∀ a ∈ ls, a.1 = 0) → ∀ a ∈ ls, Reaches ω (Bare.logged took).onWire (relay T num msg ls a) ∧
      (ω = table → (∀ m ≠ msg, Reaches ω (Bare.logged spite).onWire (second T num msg ls a m)) ∧ Reaches ω (Bare.logged spite).onWire (half T num msg ls))) ∧
      (ω = table → Reaches ω (Bare.logged ((M₃ T).bearing.unanswered 4)).onWire (forger T num msg)) := by
  suffices ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧ ∀ (ok : EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok first → ok (stored old) →
      (∀ k, keyFor T k = .inl first ∨ keyFor T k = .inl (stored old) → ok' k) →
      (∀ ls : List Slot, ls.Nodup → (∀ a ∈ ls, a.1 = 0) → ∀ a ∈ ls, (Can ⟨ω, g, ok, fl, ok'⟩ (relay T num msg ls a) (start T str) fun a c =>
        Goes ⟨ω, g, ok, fl, ok'⟩ ((Bare.logged took).onWire a c) True) ∧ (ω = table → (∀ m ≠ msg, Can ⟨ω, g, ok, fl, ok'⟩ (second T num msg ls a m) (start T str)
          fun a c => Goes ⟨ω, g, ok, fl, ok'⟩ ((Bare.logged spite).onWire a c) True) ∧ Can ⟨ω, g, ok, fl, ok'⟩ (half T num msg ls) (start T str)
          fun a c => Goes ⟨ω, g, ok, fl, ok'⟩ ((Bare.logged spite).onWire a c) True)) ∧
      (ω = table → Can ⟨ω, g, ok, fl, ok'⟩ (forger T num msg) (start T str) fun a c =>
        Goes ⟨ω, g, ok, fl, ok'⟩ ((Bare.logged ((M₃ T).bearing.unanswered 4)).onWire a c) True) from
    ⟨fun ls nd blk a mem => ⟨fun g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a₁ b c => game_walk O ((h.2 ok ok' a₁ b c).1 ls nd blk a mem).1⟩,
      fun e => ⟨fun m ne g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a₁ b c => game_walk O ((((h.2 ok ok' a₁ b c).1 ls nd blk a mem).2 e).1 m ne)⟩,
        fun g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a₁ b c => game_walk O (((h.2 ok ok' a₁ b c).1 ls nd blk a mem).2 e).2⟩⟩⟩,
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
  skip
  have nm : Prep.empty.name caps (· ∈ ({2} : Finset ℕ)) old gen N₀ = { Prep.empty with named := update Prep.empty.named old (some (gen, N₀)), count := (1, 0, 0) } :=
    if_pos ⟨rfl, fit, by decide⟩
  have opens : Gets σ (opening T num) (start T str) fun r c => r = (keyOn x, old, str) ∧ ∃ b live, (∀ sid msg ls, Told (cmd x old sid msg ls) c.log (upto 1)
      [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) ∧ (∃ l H, Both old l H 16 ∧ H 1 = [] ∧ Tame c.shared.2.1 ∧ ∀ i, (c.state i).1.1 = two (OneKey.Played.held old f x 0, fun _ => none) (OneKey.Played.held old f x 1, fun _ => none) i ∧
        (c.state i).2 = l i ∧ ∀ n < upto 1 i, n ∈ (c.state i).1.2) ∧ c.shared.1 = ((str, w), (b, live), []) ∧ b.count = (1, 0, 0) ∧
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
    refine (can_keygen (u := ((str, w), _, [])) F K (one (x := x) (old := old) (sid := 0) (l := []) []) rfl (N := N₀) (by simp) (by simp) rfl
      (ok₃ _ (.inl (by rw [first, ← name]; rfl))) ⟨⟨funext fun i => by simp [Log.Corrupt, start], fun _ _ _ => by simp [Log.Started, start, upto],
        fun _ _ _ => by simp [Log.Noted, start]⟩, fun i => ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, rfl, ⟨fun _ _ e => (nomatch (show (none : Option _) = some _ from e)), rfl⟩⟩).then ?_
    rintro _ c ⟨rfl, l, H, B, h1, A⟩
    refine .pure ⟨rfl, _, _, fun sid msg ls => ⟨A.told.corrupt, fun i n t => (A.told.started i n t).trans (and_congr_right fun h => ?_), A.told.noted⟩,
      ⟨l, H, B, h1, A.tame, A.state⟩, A.shared, rfl, fun sid ne => ⟨by simp [Prep.give, Prep.empty, ne], fun i => by simp [Prep.give, Prep.empty, ne]⟩⟩
    obtain rfl : n = 0 := by unfold upto at h; split_ifs at h <;> omega
    rfl
  suffices ∀ ls, Gets σ (ready T num) (start T str) fun r c => ∃ sid g X D dw l H b u, r.1 = keyOn x ∧ r.2.1 = sid ∧ (∀ a : Slot, a.1 = 0 → r.2.2 a = (g 0).pub a ∧ u.2.1 sid a) ∧
      sid ≠ old ∧ Tried g X ∧ D = x.M - X.M ∧ (∀ a : Slot, a.1 = 0 → dw a = packed x.A ((g 0).lifted true .small a) - (X.tries a).mw) ∧ Both old l H 25 ∧
      At (cmd x old sid msg ls) u c (upto 2) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]
        (two (lm f g x 0 old sid D dw, fun _ => none) (lm f g x 1 old sid D dw, fun _ => none)) l b by
    have signs (ls) (nd : ls.Nodup) (blk : ∀ a ∈ ls, a.1 = 0) (a₁) (mem : a₁ ∈ ls) : Gets σ (signing T num msg ls a₁) (start T str) fun r c => r.1 = keyOn x ∧
        Told (cmd x old r.2 msg ls) c.log (update (upto 3) 0 4) [(0, 3, .signature (sig A s p)), (1, 2, .release []), (0, 2, .release []),
          (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] := by
      refine (this ls).then ?_
      rintro ⟨_, _, pub⟩ c ⟨sid, G, X, D, dw, l, H, b, u, rfl, rfl, pb, ne, Y, hD, hw, B, At⟩
      dsimp only at pb ⊢
      rw [(pb a₁ (blk a₁ mem)).1]
      exact (can_sign (x := x) D dw msg F ne K Y nd blk mem (fun a h => (pb a (blk a h)).2) (ok₃ _ (.inr rfl)) hD hw B At).then fun _ _ W => .pure ⟨rfl, W⟩
    refine ⟨fun ls nd blk a₁ mem => ⟨Can.then (signs ls nd blk a₁ mem) ?_, fun e => ⟨fun m ne => Can.then (signs ls nd blk a₁ mem) ?_, Can.then (P := fun r c =>
      ∃ sid, r = some (keyOn x, sid) ∧ Told (cmd x old sid msg ls) c.log (update (upto 2) 0 3) [(0, 2, .release []), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))])
        (Can.mono (Gets.then (P' := fun r c => r.1 = keyOn x ∧ Told (cmd x old r.2 msg ls) c.log (update (upto 2) 0 3) _) (this ls) ?_)
          fun _ _ ⟨⟨_, sid⟩, e, q, W⟩ => ⟨sid, by cases q; exact e, W⟩) ?_⟩⟩, fun e => Can.then opens ?_⟩
    · rintro _ c ⟨⟨_, sid⟩, rfl, rfl, W⟩
      refine .pure (Inner.bind (signed (x := x) F W.plain) (.true ⟨trivial, fun i hi => ?_⟩))
      have hi : i = 0 ∨ i = 1 := by simpa [request] using hi
      exact ⟨(W.plain.started ..).2 ⟨by rcases hi with rfl | rfl <;> decide, rfl⟩, (W.plain.noted ..).2 (by rcases hi with rfl | rfl <;> simp)⟩
    · rintro _ c ⟨⟨_, sid⟩, rfl, rfl, W⟩
      refine (can_bet e _ _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
      exact .pure (Inner.bind (forged e W.plain (by decide) (by simp) (.inl ne)) (.true ⟨trivial, (W.plain.started ..).2 ⟨by decide, rfl⟩, (W.plain.noted ..).2 (by simp)⟩))
    · rintro ⟨_, _, pub⟩ c ⟨sid, G, X, D, dw, l, H, b, u, rfl, rfl, pb, ne, Y, hD, hw, B, At⟩
      exact (can_half (x := x) D dw msg F ne K nd mem (fun a h => (pb a (blk a h)).2) (ok₃ _ (.inr rfl)) B At).then fun _ _ W => .pure ⟨rfl, W⟩
    · rintro _ c ⟨sid, rfl, W⟩
      refine (can_bet e _ _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
      exact .pure (Inner.bind (forged e W.plain (by decide) (by simp) (.inr (by simp))) (.true ⟨trivial, (W.plain.started ..).2 ⟨by decide, rfl⟩, (W.plain.noted ..).2 (by simp)⟩))
    · rintro _ c ⟨_, rfl, rfl, b, live, told, -⟩
      exact (can_bet e _ _ _).mono fun _ _ ⟨q, q'⟩ => by subst q q'; exact forged e (told 0 msg []).plain one_pos (by simp) (.inr (by simp))
  refine fun ls => opens.then ?_
  rintro _ c ⟨rfl, b, live, told, ⟨l, H, B, h1, tame, st⟩, sh, count, fresh⟩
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
  simp only [e₁, hold₂.1, show (Engine.scene (rules 4) str (loaded old)).t = loaded old from rfl, task_loaded, nm']
  refine Gets.then (can_load (x := x) (ls := ls) msg F ne K Y (u := ((str, w'), update live sid (Live (loaded old) (Layout.unlisted e'.told)), []))
    (N := N₀) (by simp) (by simp) (by exact (fresh sid ne).2) (ok₃ _ (.inr rfl)) B h1 ⟨by exact told sid msg ls, st, rfl, tame⟩) ?_
  rintro _ c ⟨D, dw, l, H, hD, hw, B, At⟩
  exact .pure ⟨sid, G, X, D, dw, l, H, _, _, rfl, rfl, fun a h => ⟨(pub a h).symm, by simpa using lv a h⟩, ne, Y, hD, hw, B, At⟩
end MoulinUnaided.Requests.Played
