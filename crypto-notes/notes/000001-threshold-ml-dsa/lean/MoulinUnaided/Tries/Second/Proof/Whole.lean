import MoulinUnaided.Tries.Second.Proof.Keygen
import MoulinUnaided.Tries.Second.Proof.Engine
import MoulinUnaided.Proof.Active.Played
import MoulinUnaided.Active.Main
import Common.Threshold.Refused.Proof.Paired
/-! # The path of the forger in the game with all streams left open -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played.Again
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite MoulinUnaided.Joined MoulinUnaided.Played
open Moulin.Engine (Crs Tossed)
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Keyed (Fine)
open MoulinUnaided.Witness (mem_pure mem_unif One Sent set_set set_runs)
open _root_.MoulinUnaided.Joined.Path (two two_zero two_one two_set upto bump bump_two shift_eq fixed_map')
open _root_.MoulinUnaided.Joined.WirePath (Said)
open MoulinUnaided.Active.Tries.Second (twice)
open EngineWire.Played (top nonces trimmed)
open MoulinUnaided.Witness (table sig0 accepts_table)
attribute [local irreducible] layout handed Engine.crs EngineWire.matrix Common.each EngineWire.Played.session
variable {T : Tools G₃} {σ : Streams T} {α β : Type}
def topNamed (σ : Streams T) (ok : EngineWire.Handle G₃ → Prop) : Host (Two (Engine.Top.Reply (rest caps trio {2} 256).face)
    fun _ : EngineWire.Read G₃ => EngineWire.Wide.Ans T.engine) (List (Entry × Engine.Outputs G₃))
  | .inl y => top (Γ := T.engine) σ.g ok () (.inl y)
  | .inr y => top (F := (rest caps trio {2} 256).face) (Γ := T.engine) σ.g ok () (.inr (y.2.handle, T.engine.flat y.2))
theorem can_session {p : EngineWire.Played.Player (rest caps trio {2} 256).face T.engine α} {ok} (le : ∀ h, ok h → σ.ok h) {s w a w' v e}
    (h : Walk (top σ.g ok ()) (p.serve (EngineWire.lines T.wider (rules 4) twice s) w) [] (a, w') [(v, e)]) {c : Cfg T} {b live coins f}
    (hc : c.shared.1 = ((s, w), (b, live), coins)) (tk : Many.Takes 2 caps {2} b v.sid (taskOf v.key e.t)) (hf : f ∈ (handed v (Engine.honestPart e)).support) :
    Can σ (p.via inEngine) c fun r c' => r = a ∧ c' = { c with shared := (((s, w'), ({ Many.name 2 caps {2} b v.sid (taskOf v.key e.t) with drawn := update b.drawn v.sid (some f) }, update live v.sid (Live e.t (Layout.unlisted e.told))), coins), c.shared.2) } := by
  generalize e₁ : (({ Many.name 2 caps {2} b v.sid (taskOf v.key e.t) with drawn := update b.drawn v.sid (some f) },
    update live v.sid (Live e.t (Layout.unlisted e.told))), coins) = st₁
  let J (log : List (Entry × Engine.Outputs G₃)) (st : Store trio {2} 256) := (log = [] → st = ((b, live), coins)) ∧ (log = [(v, e)] → st = st₁)
  have inner' {γ : Type} {q : EngineWire.Named.Lines (rest caps trio {2} 256).face T.engine γ} {log x log'} (m : Walk (topNamed σ ok) q log x log') (st) (j : J log st) :
      ∃ st', J log' st' ∧ Goes σ ((q.serve (Active.Tries.onStore 2 caps) st).via fun x => .ask (.inl x) .ret) (x, st') := by
    refine (m.sim (h' := atop (rel σ) fun x st => (Active.Tries.onStore 2 caps x st).via fun x => .ask (.inl x) .ret) (I := fun log u => J log u.1)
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
      · obtain ⟨y, hy⟩ : ∃ st', On σ.tab (Active.Tries.around 2 caps trio {2} 256 (.enter v' e') u.1) (some (), st') := by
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
      · obtain ⟨st', j', o⟩ := inner' ((Active.Played.unvia (Eq.mpr (congrArg (Walk _ · _ _ _) (engine_forgets _ _ _ T.wider (rules 4) twice s y t.1).1) m)).mono
          (by rintro (z | z) _ _ _ h <;> (cases h with | ask _ _ a m => cases m; exact a))) st j
        refine (can_resource (r := some r) (z' := (((s, t₁.1), st'), c.shared.2)) ?_).then ?_
        · show Goes σ (_ <$> Prog.via _ (ite _ _ _)) _
          rw [if_neg q, via_map]
          exact (o.map _).map _
        · rintro _ _ ⟨rfl, rfl⟩
          exact .pure ⟨rfl, st', j', rfl⟩) (c, ()) ⟨_, ⟨fun _ => rfl, nofun⟩, by rw [← hc]⟩
  exact ⟨a, u.1, by rw [serve_via]; exact m.serve, rfl, by rw [e', j.2 rfl]⟩
def start (T : Tools G₃) (str : Crs G₃) : Cfg T := ⟨⟨(), ({2} : Finset ℕ).toList.map .corrupt⟩, fun _ => ((.init, ∅), .init _),
  ((str, .init), (.empty, fun _ _ => False), []), .init _, ()⟩
/-- A program on the oracles and the engine's streams, in the open game. -/
abbrev Inner (σ : Streams T) (p : Prog (Active.Ora G₃) (Active.Ora.Ans _) α) (a : α) : Prop := Goes σ (p.via fun x => .ask (.inl x) .ret) a
theorem Inner.bind {p : Prog (Active.Ora G₃) (Active.Ora.Ans _) α} {f : α → Prog (Active.Ora G₃) (Active.Ora.Ans _) β} {a b} (h : Inner σ p a) (h' : Inner σ (f a) b) :
    Inner σ (p >>= f) b := by rw [Inner, via_bind]; exact Goes.bind h h'
theorem Inner.true {P : Prop} (h : P) : Inner σ (pure P) True := (eq_true h).symm ▸ Walk.ret _ _
abbrev Plain (T : Tools G₃) := Log (P₃ T).onBoard
abbrev M₃ (T : Tools G₃) := Active.Tries.board 2 caps T twice 4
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
section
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
end
theorem forged {x old sid msg} {w : Plain T} (e : σ.tab = table) (W : Told' (cmd x old sid msg) w (upto 1) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (Active.Tries.logged ((M₃ T).bearing.unanswered 4) ⟨hold x, msg, sig0 0⟩ w) True := by
  have new : (M₃ T).New w w.Answered true 4 ⟨hold x, msg, sig0 0⟩ := fun h l => by
    obtain rfl : h = hold x := by induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd (ih ▸ a) (stays W)
    rintro ⟨r, -, en, -⟩
    exact few (fun j p => p.elim (fun ⟨y, p⟩ => by obtain ⟨n, -, p⟩ := party.1 p; simpa using (W.noted ..).1 p) (unfair W)) en
  exact Inner.bind (Inner.bind (verifies (e ▸ (Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ 0))) (.true ⟨trivial, .inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (W.started ..).2 ⟨one_pos, rfl⟩, (W.noted ..).2 (by simp)⟩⟩,
    fun _ _ => trivial⟩)) (.true ⟨trivial, Common.Threshold.Refused.Proof.new_bearing.2 new⟩)
theorem can_plain {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Cfg T) : Can σ (p.via oracle) c fun r c' => r = Hop.eval σ.tab p ∧ c' = c := by
  induction p with
  | ret => exact .pure ⟨rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih => exact (can_oracle z c).then fun _ _ ⟨e, e'⟩ => by subst e e'; exact ih _ (n _)
/-- The key of parties 0 and 1 in the try with runs from `o`. -/
def tried (o : ℕ) : EngineWire.Handle G₃ := (.inr (made, nonces made o), 0, 1)
theorem path {num} (codes : Active.Tries.Second.Codes T num) (msg g fl) {ok : EngineWire.Handle G₃ → Prop} {ok' : T.suite.Handle → Prop} (ok₀ : ok (tried 0)) (ok₂ : ok (tried 2))
    (ok₃ : ∀ k, keyFor T k = .inl (tried 2) → ok' k) : let str := Moulin.Proof.Wit.pathString (box trio {2} 256)
    Can ⟨table, g, ok, fl, ok'⟩ (Active.Tries.Second.forger T num msg) (start T str) fun a c =>
      Inner ⟨table, g, ok, fl, ok'⟩ (Active.Tries.logged ((M₃ T).bearing.unanswered 4) a (plain c.log)) True := by
  intro str
  let σ : Streams T := ⟨table, g, ok, fl, ok'⟩
  have F := fine0 msg
  obtain ⟨Idle, i₀, plays⟩ := EngineWire.Played.Again.seated G₃ (rest caps trio {2} 256).face T.engine T.wider (rules 4) twice str
  have old_eq : made.old ∪ made.new = univ := (union_self _).trans on_eq
  have two : #((made.old ∪ made.new) \ G₃.C) = 2 := by rw [old_eq, bad_eq]; decide
  obtain ⟨a₁, out₁, e₁, w₁, d₁, _, -, -, val₁, -, hold₁, i₁, len₁, -, walk₁⟩ := plays g ok .init ∅ 0 made 14 _ (setup_ok trio_ok) made_ok i₀ id
    (fun _ => ⟨by decide, by decide⟩) (show 0 + _ ≤ 4 by rw [two]; decide) rfl (rules_ok 4 _ made_ok) (Joined.Witness.programs made_ok).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; exact ok₀) values.1
  replace len₁ : w₁.2.2.1.runs.length = 2 := len₁.trans (by rw [two]; rfl)
  have apart : (made, nonces made 2) ≠ (made, nonces made 0) := fun q => by
    have := congrFun (Prod.mk.inj q).2 0
    rw [nonces, nonces, if_pos (by rw [old_eq, bad_eq]; decide), if_pos (by rw [old_eq, bad_eq]; decide)] at this
    have := Sum.inl.inj this; omega
  obtain ⟨a, out, e, w, d, _, -, -, val, -, hold₂, -, -, -, walk⟩ := plays g ok w₁ _ _ made 14 _ (setup_ok trio_ok) made_ok i₁
    (by rw [len₁]; exact fun q => q.elim apart id) (fun _ => ⟨by decide, by decide⟩) (by rw [len₁, two]; exact le_rfl) rfl (rules_ok 4 _ made_ok) (Joined.Witness.programs made_ok).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; rw [len₁]; exact ok₂) values.1
  rw [len₁] at walk
  have name₁ := codes (made, nonces made 0) d₁
  have name := codes (made, nonces made 2) d
  generalize q₁ : num (made, nonces made 0) d₁ = fst at name₁
  generalize q₂ : num (made, nonces made 2) d = old at name
  have ne : old ≠ fst := fun q => apart (name.symm.trans (q ▸ name₁))
  obtain ⟨f₁, hf₁, -⟩ := val₁ e₁ hold₁ ⟨fst, keyOf 0 0, 0, 0⟩ 0
  obtain ⟨f, hf, x₀, K⟩ := val e hold₂ ⟨old, keyOf 0 0, 0, 0⟩ 0
  let x : Draw := ⟨x₀, 0, 0⟩
  have nm₁ : Many.name 2 caps {2} .empty fst gen = { Prep.empty with named := update Prep.empty.named fst (some (gen, N₀)), count := (1, 0, 0) } :=
    if_pos ⟨rfl, fit, by decide⟩
  let b₁ : Prep := { Prep.empty with named := update Prep.empty.named fst (some (gen, N₀)), count := (1, 0, 0), drawn := update Prep.empty.drawn fst (some f₁) }
  have free : b₁.named old = none := update_of_ne ne ..
  have nm : Many.name 2 caps {2} b₁ old gen = { b₁ with named := update b₁.named old (some (gen, N₀)), count := (2, 0, 0) } := if_pos ⟨free, fit, show ((1, 0, 0) + (1, 0, 0) : ℕ × ℕ × ℕ) ≤ (2, 0, 1) by decide⟩
  have opens : Gets σ (Active.Tries.Second.opening T num) (start T str) fun r c => r = keyOn x ∧ Told (cmd x old 0 []) c.log (upto 1)
      [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] := by
    refine Gets.then (P := fun a c => str = a ∧ start T str = c)
      ((can_resource (r := str) (z' := (start T str).shared) (.ret _ _)).mono fun _ _ q => ⟨_, q.1, rfl, q.2.symm⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Gets.then (P := fun _ c => ∃ lv, c = { start T str with shared := (((str, w₁), (b₁, lv), []), (start T str).shared.2) }) ?_ ?_
    · unfold Active.Tries.Second.attempt
      refine (can_session (σ := σ) (fun _ => id) (walk₁ (fun d => ⟨num (made, nonces made 0) d, keyOf 0 0, 0, 0⟩) () []) (c := start T str) rfl
        (by rw [hold₁.1, q₁]; erw [task_made]; exact ⟨rfl, by rw [nm₁]; simp⟩) (q₁ ▸ hf₁)).lift.then ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine .need rfl ?_
      simp only [q₁, hold₁.1, show (Engine.scene (rules 4) str made).t = made from rfl, task_made, nm₁]
      exact .pure ⟨_, rfl⟩
    rintro _ _ ⟨lv, rfl⟩
    refine Gets.then (P := fun r c => r = (old, mine str (some (a 2))) ∧ ∃ lv, c = { start T str with shared := (((str, w), ({ b₁ with
      named := update b₁.named old (some (gen, N₀)), count := (2, 0, 0), drawn := update b₁.drawn old (some f) }, lv), []), (start T str).shared.2) }) ?_ ?_
    · unfold Active.Tries.Second.attempt
      refine (can_session (σ := σ) (fun _ => id) (walk (fun d => ⟨num (made, nonces made 2) d, keyOf 0 0, 0, 0⟩) () []) (b := b₁) (live := lv) (coins := []) (by rfl)
        (by rw [hold₂.1, q₂]; erw [task_made]; exact ⟨free, by rw [nm]; simp⟩) (q₂ ▸ hf)).lift.then ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine .need rfl ?_
      simp only [q₂, hold₂.1, show (Engine.scene (rules 4) str made).t = made from rfl, task_made, nm,
        if_pos (show (2 : Fin 3) ∈ (made.old ∪ made.new) ∩ G₃.C by rw [old_eq, bad_eq]; decide),
        show trimmed made 2 (a 2) = a 2 from if_pos (show 2 ∈ G₃.on 0 from on_eq.symm ▸ mem_univ _)]
      exact .pure ⟨rfl, _, rfl⟩
    rintro _ _ ⟨rfl, lv, rfl⟩
    refine (can_keygen (σ := σ) (z := x) (old := old) (cmd := cmd x old 0 []) (b := { b₁ with
      named := update b₁.named old (some (gen, N₀)), count := (2, 0, 0), drawn := update b₁.drawn old (some f) }) (u := ((str, w), lv, [])) F K (one (x := x) (old := old) (sid := 0) []) rfl (N := N₀) (update_self ..) (update_self ..) rfl
      (ok₃ _ (by rw [tried, ← name]; rfl)) ⟨⟨funext fun i => by simp [Log.Corrupt, start], fun _ _ _ => by simp [Log.Started, start, upto],
        fun _ _ _ => by simp [Log.Noted, start]⟩, fun i => ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, by rfl, by exact ⟨nofun, rfl⟩⟩).mono ?_
    rintro _ c ⟨rfl, l, H, B, h1, A⟩
    exact ⟨rfl, A.told⟩
  refine Can.then opens ?_
  rintro _ c ⟨_, rfl, rfl, told⟩
  refine (can_oracle _ c).then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
  refine (can_oracle _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
  exact .pure (forged (msg := msg) (sid := 0) rfl ⟨told.plain.corrupt, fun i n t => (told.plain.started i n t).trans (and_congr_right fun h => by
    obtain rfl : n = 0 := by unfold upto at h; split_ifs at h <;> omega
    rfl), told.plain.noted⟩)
end MoulinUnaided.OneKey.Played.Again
