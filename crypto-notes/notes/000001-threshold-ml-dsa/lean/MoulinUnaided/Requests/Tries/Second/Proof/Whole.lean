import MoulinUnaided.Requests.Tries.Second.Proof.Sign
import MoulinUnaided.Tries.Second.Proof.Engine
import MoulinUnaided.Proof.Active.Played
import MoulinUnaided.Active.Main
/-! # The paths of the relay and the forger in the game with all streams left open -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played.Again
open MoulinUnaided.Lists (τ' rounds' State wide)
open OneKey.Played hiding Cfg Can Gets Told At Goes
open MoulinUnaided.Active.Tries.Second (twice)
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Moulin.Engine (Crs Piece)
open EngineWire.Played (session nonces trimmed)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table sig0 accepts_table mem_unif)
open _root_.MoulinUnaided.Joined.Path (upto)
open _root_.MoulinUnaided.Keyed (Fine sig)
attribute [local irreducible] layout handed Engine.crs EngineWire.matrix Common.each session
variable {T : Tools G₃} {σ : Streams T} {α β : Type}
def topNamed (σ : Streams T) (ok : EngineWire.Handle G₃ → Prop) : Host (Two (Engine.Top.Reply (rest caps trio {2} 256).face)
    fun _ : EngineWire.Read G₃ => EngineWire.Wide.Ans T.engine) (List (Entry × Engine.Outputs G₃))
  | .inl y => EngineWire.Played.top (Γ := T.engine) σ.g ok () (.inl y)
  | .inr y => EngineWire.Played.top (F := (rest caps trio {2} 256).face) (Γ := T.engine) σ.g ok () (.inr (y.2.handle, T.engine.flat y.2))
theorem can_session {p : EngineWire.Played.Player (rest caps trio {2} 256).face T.engine α} {ok} (le : ∀ h, ok h → σ.ok h) {s w a w' v e}
    (h : Walk (EngineWire.Played.top σ.g ok ()) (p.serve (EngineWire.lines T.wider (rules 6) twice s) w) [] (a, w') [(v, e)]) {c : Cfg T} {b live coins f}
    (hc : c.shared.1 = ((s, w), (b, live), coins)) (tk : Joined.Many.Takes 2 caps {2} b v.sid (taskOf v.key e.t)) (hf : f ∈ (handed v (Engine.honestPart e)).support) :
    Can σ (p.via inEngine) c fun r c' => r = a ∧ c' = { c with shared := (((s, w'), ({ Joined.Many.name 2 caps {2} b v.sid (taskOf v.key e.t) with drawn := update b.drawn v.sid (some f) }, update live v.sid (Live e.t (Layout.unlisted e.told))), coins), c.shared.2) } := by
  generalize e₁ : (({ Joined.Many.name 2 caps {2} b v.sid (taskOf v.key e.t) with drawn := update b.drawn v.sid (some f) },
    update live v.sid (Live e.t (Layout.unlisted e.told))), coins) = st₁
  let J (log : List (Entry × Engine.Outputs G₃)) (st : Store trio {2} 256) := (log = [] → st = ((b, live), coins)) ∧ (log = [(v, e)] → st = st₁)
  have inner' {γ : Type} {q : EngineWire.Named.Lines (rest caps trio {2} 256).face T.engine γ} {log x log'} (m : Walk (topNamed σ ok) q log x log') (st) (j : J log st) :
      ∃ st', J log' st' ∧ Goes σ ((q.serve (Tries.onStore 2 caps) st).via fun x => .ask (.inl x) .ret) (x, st') := by
    refine (m.sim (h' := atop (rel σ) fun x st => (Tries.onStore 2 caps x st).via fun x => .ask (.inl x) .ret) (I := fun log u => J log u.1)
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
      · obtain ⟨y, hy⟩ : ∃ st', On σ.tab (Tries.around 2 caps trio {2} 256 (.enter v' e') u.1) (some (), st') := by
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
      · obtain ⟨st', j', o⟩ := inner' ((Active.Played.unvia (Eq.mpr (congrArg (Walk _ · _ _ _) (engine_forgets _ _ _ T.wider (rules 6) twice s y t.1).1) m)).mono
          (by rintro (z | z) _ _ _ h <;> (cases h with | ask _ _ a m => cases m; exact a))) st j
        refine (can_resource (r := some r) (z' := (((s, t₁.1), st'), c.shared.2)) ?_).then ?_
        · show Goes σ (_ <$> Prog.via _ (ite _ _ _)) _
          rw [if_neg q, via_map]
          exact (o.map _).map _
        · rintro _ _ ⟨rfl, rfl⟩
          exact .pure ⟨rfl, st', j', rfl⟩) (c, ()) ⟨_, ⟨fun _ => rfl, nofun⟩, by rw [← hc]⟩
  exact ⟨a, u.1, by rw [serve_via]; exact m.serve, rfl, by rw [e', j.2 rfl]⟩
def start (T : Tools G₃) (str : Crs G₃) : Cfg T := ⟨⟨(), ({2} : Finset ℕ).toList.map .corrupt⟩, fun _ => (((.init, fun _ => none), ∅), .init _),
  ((str, .init), (.empty, fun _ _ => False), []), .init _, ()⟩
/-- A program on the oracles and the engine's streams, in the open game. -/
abbrev Inner (σ : Streams T) (p : Prog (Active.Ora G₃) (Active.Ora.Ans _) α) (a : α) : Prop := Goes σ (p.via fun x => .ask (.inl x) .ret) a
theorem Inner.bind {p : Prog (Active.Ora G₃) (Active.Ora.Ans _) α} {f : α → Prog (Active.Ora G₃) (Active.Ora.Ans _) β} {a b} (h : Inner σ p a) (h' : Inner σ (f a) b) :
    Inner σ (p >>= f) b := by rw [Inner, via_bind]; exact Goes.bind h h'
theorem Inner.true {P : Prop} (h : P) : Inner σ (pure P) True := (eq_true h).symm ▸ Walk.ret _ _
abbrev Bared (T : Tools G₃) := Log (P₃ T).onBoard
abbrev M₃ (T : Tools G₃) := Tries.board 2 caps T twice 6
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
section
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
    Inner σ (Tries.logged ((M₃ T).bearing.unanswered 4) ⟨holding x, m, sig0 0⟩ w) True := by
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
    Inner σ (Tries.logged (M₃ T).delivered (⟨holding x, 0, 3⟩, request (keyOn x) sid msg ls) w) True := by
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
  have all {γ : Type} {f : γ → Prog (Active.Ora G₃) (Active.Ora.Ans _) Prop} (l : List γ) (h : ∀ y ∈ l, Inner σ (f y) True) :
      Inner σ (l.mapM f) (l.map fun _ => True) := by
    induction l with
    | nil => exact .ret _ _
    | cons y l ih => rw [List.mapM_cons]; exact (h y (by simp)).bind ((ih fun z m => h z (by simp [m])).bind (.ret _ _))
  exact Inner.bind (Inner.bind (all _ fun y m => by obtain rfl := (notes y).1 m; exact verifies ok)
    (.true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (.true ⟨lv, trivial⟩)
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
/-- The key of parties 0 and 1 in the try with runs from `o`. -/
def tryKey (o : ℕ) : EngineWire.Handle G₃ := (.inr (made, nonces made o), 0, 1)
/-- The keys of the second try: for its session, and for its stored shares. -/
def Later (T : Tools G₃) (h : EngineWire.Handle G₃) : Prop := h = tryKey 2 ∨ ∃ old, T.name old = (made, nonces made 2) ∧ h = stored old
theorem path {num} (codes : Tries.Second.Codes T num) (msg g fl) {ok : EngineWire.Handle G₃ → Prop} {ok' : T.suite.Handle → Prop} (ok₀ : ok (tryKey 0)) (ok₂ : ∀ h, Later T h → ok h)
    (ok₃ : ∀ k h, keyFor T k = .inl h → Later T h → ok' k) : let str := Moulin.Proof.Wit.pathString (box trio {2} 256)
    (∀ ls : List Slot, ls.Nodup → (∀ a ∈ ls, a.1 = 0) → ∀ a ∈ ls, Can ⟨table, g, ok, fl, ok'⟩ (Tries.Second.relay T num msg ls a) (start T str) fun a c =>
      Inner ⟨table, g, ok, fl, ok'⟩ (Tries.logged Tries.Second.taken a (plain c.log)) True) ∧
    Can ⟨table, g, ok, fl, ok'⟩ (Tries.Second.forger T num msg) (start T str) fun a c =>
      Inner ⟨table, g, ok, fl, ok'⟩ (Tries.logged ((M₃ T).bearing.unanswered 4) a (plain c.log)) True := by
  intro str
  let σ : Streams T := ⟨table, g, ok, fl, ok'⟩
  have F := fine0 msg
  have O : Origin str := origin0
  obtain ⟨Idle, i₀, plays⟩ := EngineWire.Played.Again.seated G₃ (rest caps trio {2} 256).face T.engine T.wider (rules 6) twice str
  have old_eq : made.old ∪ made.new = univ := (union_self _).trans on_eq
  have two' : #((made.old ∪ made.new) \ G₃.C) = 2 := by rw [old_eq, bad_eq]; decide
  obtain ⟨a₁, out₁, e₁, w₁, d₁, _, -, -, val₁, -, hold₁, i₁, len₁, -, walk₁⟩ := plays g ok .init ∅ 0 made 14 _ (setup_ok trio_ok) made_ok i₀ id
    (fun _ => ⟨by decide, by decide⟩) (show 0 + _ ≤ 6 by rw [two']; decide) rfl (rules_ok 6 _ made_ok) (Joined.Witness.programs made_ok).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; exact ok₀) values.1
  replace len₁ : w₁.2.2.1.runs.length = 2 := len₁.trans (by rw [two']; rfl)
  have apart : (made, nonces made 2) ≠ (made, nonces made 0) := fun q => by
    have := congrFun (Prod.mk.inj q).2 0
    rw [nonces, nonces, if_pos (by rw [old_eq, bad_eq]; decide), if_pos (by rw [old_eq, bad_eq]; decide)] at this
    have := Sum.inl.inj this; omega
  obtain ⟨a, out, e, w, d, _, -, -, val, -, hold₂, i₂, len, seeded, walk⟩ := plays g ok w₁ _ _ made 14 _ (setup_ok trio_ok) made_ok i₁
    (by rw [len₁]; exact fun q => q.elim apart id) (fun _ => ⟨by decide, by decide⟩) (by rw [len₁, two']; decide) rfl (rules_ok 6 _ made_ok) (Joined.Witness.programs made_ok).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; rw [len₁]; exact ok₂ _ (.inl rfl)) values.1
  replace len : w.2.2.1.runs.length = 4 := len.trans (by rw [two', len₁])
  rw [len₁] at walk
  obtain ⟨name₁, res₁⟩ := codes (made, nonces made 0) (0 / 2 + 1) d₁
  obtain ⟨name, res⟩ := codes (made, nonces made 2) (2 / 2 + 1) d
  generalize q₁ : num (made, nonces made 0) (0 / 2 + 1) d₁ = fst at name₁ res₁
  generalize q₂ : num (made, nonces made 2) (2 / 2 + 1) d = old at name res
  have ne : old ≠ fst := fun q => apart (name.symm.trans (q ▸ name₁))
  have st : Later T (stored old) := .inr ⟨old, name, rfl⟩
  obtain ⟨f₁, hf₁, -⟩ := val₁ e₁ hold₁ ⟨fst, keyOf 0 0, 0, 0⟩ 0
  obtain ⟨f, hf, x₀, K⟩ := val e hold₂ ⟨old, keyOf 0 0, 0, 0⟩ 0
  let x : Draw := ⟨x₀, 0, 0⟩
  have nm₁ : Joined.Many.name 2 caps {2} .empty fst gen = { Prep.empty with named := update Prep.empty.named fst (some (gen, N₀)), count := (1, 0, 0) } :=
    if_pos ⟨rfl, fit, by decide⟩
  let b₁ : Prep := { Prep.empty with named := update Prep.empty.named fst (some (gen, N₀)), count := (1, 0, 0), drawn := update Prep.empty.drawn fst (some f₁) }
  have free : b₁.named old = none := update_of_ne ne ..
  have nm : Joined.Many.name 2 caps {2} b₁ old gen = { b₁ with named := update b₁.named old (some (gen, N₀)), count := (2, 0, 0) } :=
    if_pos ⟨free, fit, show ((1, 0, 0) + (1, 0, 0) : ℕ × ℕ × ℕ) ≤ (2, 0, 1) by decide⟩
  have opens : Gets σ (Tries.Second.opening T num) (start T str) fun r c => r = (keyOn x, old, str) ∧ ∃ b live, (∀ sid msg ls, Told (cmd x old sid msg ls) c.log (upto 1)
      [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) ∧ (∃ l H, Both old l H 16 ∧ H 1 = [] ∧ Tame c.shared.2.1 ∧
        ∀ i, (c.state i).1.1 = two (OneKey.Played.held old f x 0, fun _ => none) (OneKey.Played.held old f x 1, fun _ => none) i ∧
        (c.state i).2 = l i ∧ ∀ n < upto 1 i, n ∈ (c.state i).1.2) ∧ c.shared.1 = ((str, w), (b, live), []) ∧ b.count = (2, 0, 0) ∧
      ∀ sid ≠ old, sid ≠ fst → b.named sid = none ∧ ∀ i, (i, sid, false) ∉ b.fetched := by
    refine Gets.then (P := fun a c => str = a ∧ start T str = c)
      ((can_resource (r := str) (z' := (start T str).shared) (.ret _ _)).mono fun _ _ q => ⟨_, q.1, rfl, q.2.symm⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Gets.then (P := fun _ c => ∃ lv, c = { start T str with shared := (((str, w₁), (b₁, lv), []), (start T str).shared.2) }) ?_ ?_
    · unfold Tries.Second.attempt
      refine (can_session (σ := σ) (fun _ => id) (walk₁ (fun d => ⟨num (made, nonces made 0) (0 / 2 + 1) d, keyOf 0 0, 0, 0⟩) () []) (c := start T str) rfl
        (by rw [hold₁.1, q₁]; erw [task_made]; exact ⟨rfl, by rw [nm₁]; simp⟩) (q₁ ▸ hf₁)).lift.then ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine .need rfl ?_
      simp only [q₁, hold₁.1, show (Engine.scene (rules 6) str made).t = made from rfl, task_made, nm₁]
      exact .pure ⟨_, rfl⟩
    rintro _ _ ⟨lv, rfl⟩
    refine Gets.then (P := fun r c => r = (old, mine str (some (a 2))) ∧ ∃ lv, c = { start T str with shared := (((str, w), ({ b₁ with
      named := update b₁.named old (some (gen, N₀)), count := (2, 0, 0), drawn := update b₁.drawn old (some f) }, lv), []), (start T str).shared.2) }) ?_ ?_
    · unfold Tries.Second.attempt
      refine (can_session (σ := σ) (fun _ => id) (walk (fun d => ⟨num (made, nonces made 2) (2 / 2 + 1) d, keyOf 0 0, 0, 0⟩) () []) (b := b₁) (live := lv) (coins := []) (by rfl)
        (by rw [hold₂.1, q₂]; erw [task_made]; exact ⟨free, by rw [nm]; simp⟩) (q₂ ▸ hf)).lift.then ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine .need rfl ?_
      simp only [q₂, hold₂.1, show (Engine.scene (rules 6) str made).t = made from rfl, task_made, nm,
        if_pos (show (2 : Fin 3) ∈ (made.old ∪ made.new) ∩ G₃.C by rw [old_eq, bad_eq]; decide),
        show trimmed made 2 (a 2) = a 2 from if_pos (show 2 ∈ G₃.on 0 from on_eq.symm ▸ mem_univ _)]
      exact .pure ⟨rfl, _, rfl⟩
    rintro _ _ ⟨rfl, lv, rfl⟩
    refine (can_keygen (σ := σ) (z := x) (old := old) (b := { b₁ with
      named := update b₁.named old (some (gen, N₀)), count := (2, 0, 0), drawn := update b₁.drawn old (some f) }) (u := ((str, w), lv, [])) F K
      (one (x := x) (old := old) (sid := 0) (l := []) []) rfl (N := N₀) (update_self ..) (update_self ..) rfl
      (ok₃ _ _ (by rw [tryKey, ← name]; rfl) (.inl rfl)) ⟨⟨funext fun i => by simp [Log.Corrupt, start], fun _ _ _ => by simp [Log.Started, start, upto],
        fun _ _ _ => by simp [Log.Noted, start]⟩, fun i => ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, by rfl,
        ⟨fun _ _ e => (nomatch (show (none : Option _) = some _ from e)), rfl⟩⟩).then ?_
    rintro _ c ⟨rfl, l, H, B, h1, A⟩
    refine .pure ⟨rfl, _, _, fun sid msg ls => ⟨A.told.corrupt, fun i n t => (A.told.started i n t).trans (and_congr_right fun h => ?_), A.told.noted⟩,
      ⟨l, H, B, h1, A.tame, A.state⟩, A.shared, rfl, fun sid ne ne' => ⟨by simp [Prep.give, Prep.empty, b₁, ne, ne'], fun i => by simp [Prep.give, Prep.empty, b₁, ne]⟩⟩
    obtain rfl : n = 0 := by unfold upto at h; split_ifs at h <;> omega
    rfl
  refine ⟨fun ls nd blk a₁ mem => Can.then (P := fun r c => ∃ y : Key × ℕ, r = some y ∧ y.1 = keyOn x ∧ Told (cmd x old y.2 msg ls) c.log (update (upto 3) 0 4)
    [(0, 3, .signature (sig 0 0 (Witness.pick0 0))), (1, 2, .release []), (0, 2, .release []), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) (opens.then ?_) ?_, Can.then opens ?_⟩
  rotate_left
  · rintro _ c ⟨⟨_, sid⟩, rfl, rfl, W⟩
    refine .pure (Inner.bind (signed (x := x) F W.plain) (.true ⟨trivial, fun i hi => ?_⟩))
    have hi : i = 0 ∨ i = 1 := by simpa [request] using hi
    exact ⟨(W.plain.started ..).2 ⟨by rcases hi with rfl | rfl <;> decide, rfl⟩, (W.plain.noted ..).2 (by rcases hi with rfl | rfl <;> simp)⟩
  · rintro _ c ⟨_, rfl, rfl, b, live, told, -⟩
    exact (can_bet rfl _ _ _).mono fun _ _ ⟨q, q'⟩ => by subst q q'; exact forged rfl (told 0 msg []).plain one_pos (by simp) (.inr (by simp))
  rintro _ c ⟨rfl, b, live, told, ⟨l, H, B, h1, tame, sts⟩, sh, count, fresh⟩
  obtain ⟨a', out', e', w', d', _, -, said, val', -, hold₃, -, -, -, walk'⟩ := plays g ok w _ _ (loaded old) 8 _ (setup_ok trio_ok) (loaded_ok old) i₂
    (fun q => q.elim (fun q => nomatch (Prod.mk.inj q).1) fun q => q.elim (fun q => nomatch (Prod.mk.inj q).1) id) nofun
    (by rw [len, bad_eq]; show 4 + #((({0, 1} : Finset (Fin 3)) ∪ ∅) \ {2}) ≤ 6; decide) (by
      show Option.map _ (w.2.1.seeded (0, old % 3)) = _
      rw [res, show (2 / 2 + 1) % 3 = 2 from rfl, show w.2.1.seeded (0, 2) = some 0 from seeded 0 rfl]
      exact congrArg some (funext fun j => (ite_eq_right_iff.2 fun _ => (congrFun (nth_zero fun j => G₃.point j - 1) j).trans (congrFun O.2 j).symm))) (rules_ok 6 _ (loaded_ok old))
    (Joined.Witness.programs (loaded_ok old)).1 (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; exact ok₂ _ st) (values.2 old)
  rw [len, said rfl, ← hold₃.2.1] at walk'
  obtain ⟨-, even⟩ := codes (loaded old, nonces (loaded old) 4) 0 d'
  generalize e₃ : num (loaded old, nonces (loaded old) 4) 0 d' = sid at even
  have ne₂ : sid ≠ old := by rintro rfl; omega
  have ne₁ : sid ≠ fst := by rintro rfl; omega
  obtain ⟨lv, G, hG, pub, X, Y⟩ := val' e' hold₃ x sid
  have nm' : Joined.Many.name 2 caps {2} b sid (bat x old) = { b with named := update b.named sid (some (bat x old, N₀)), count := (2, 0, 1) } := by
    unfold Joined.Many.name Prep.nameUpTo; simp only [count]
    exact if_pos ⟨(fresh sid ne₂ ne₁).1, ⟨fit, (by decide : ({0, 1} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl⟩, by decide⟩
  unfold Tries.Second.signing
  refine (can_session (σ := σ) (fun _ => id) (walk' (fun d => ⟨num (loaded old, nonces (loaded old) 4) 0 d, keyOn x, 0, 0⟩) () []) sh
    (by rw [hold₃.1, e₃]; erw [task_loaded]; exact ⟨(fresh sid ne₂ ne₁).1, by rw [nm']; simp⟩) (e₃ ▸ hG)).lift.then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .need rfl (.need rfl ?_)
  simp only [e₃, hold₃.1, show (Engine.scene (rules 6) str (loaded old)).t = loaded old from rfl, task_loaded, nm']
  refine Gets.then (can_load (x := x) (ls := ls) msg F ne₂ K Y (u := ((str, w'), update live sid (Live (loaded old) (Layout.unlisted e'.told)), []))
    (N := N₀) (by simp) (by simp) (by exact (fresh sid ne₂ ne₁).2) (ok₃ _ _ rfl st) B h1 ⟨by exact told sid msg ls, sts, rfl, tame⟩) ?_
  rintro _ c ⟨D, dw, l, H, hD, hw, B, At⟩
  rw [← pub a₁ (blk a₁ mem)]
  exact (can_sign (x := x) D dw msg F ne₂ K Y nd blk mem (fun a h => by simpa using lv a (blk a h)) (ok₃ _ _ rfl st) hD hw B At).then fun _ _ W => .pure ⟨rfl, W⟩

end MoulinUnaided.Requests.Played.Again
