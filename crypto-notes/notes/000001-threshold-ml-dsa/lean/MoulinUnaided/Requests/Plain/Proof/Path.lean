import MoulinUnaided.Requests.Plain.Statement
import MoulinUnaided.Requests.Proof.Path.Whole
/-! # The paths of Requests/Witness reach this win too -/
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

open MoulinUnaided.Requests.Tries.Plain (won wonAfter)
theorem plain_at {x old sid msg ls m k notes} {w : Bared T} (e : σ.tab = table) (W : Told' (cmd x old sid msg ls) w k notes) (hk : 0 < k 0)
    (hn : (0, 0, .key (keyOn x)) ∈ notes) (no : m ≠ msg ∨ ∀ n y, (1, n, .release y) ∉ notes) :
    Inner σ (Bare.logged (won (S := (P₃ T).onBoard)) ⟨holding x, m, sig0 0⟩ w) True := by
  refine Inner.bind (verifies (e ▸ (Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table m table (call <| Oracle.hash ·) (fun _ => rfl) _ 0)))
    (.true ⟨trivial, (protects W hk hn false).1, fun r _ rm ⟨c, y, q⟩ => ?_⟩)
  obtain ⟨n, p, -⟩ := party.1 q
  obtain rfl : r = request (keyOn x) sid msg ls := by have := ((W.started ..).1 p).2; rcases n with _ | _ | _ | n <;> cases this; rfl
  refine ⟨1, by simp [request], fun q => by simpa using (W.corrupt 1).1 q, fun ⟨y, q⟩ => ?_⟩
  obtain ⟨n, -, q⟩ := party.1 q
  exact no.elim (fun c => absurd rm.symm c) fun c => absurd ((W.noted ..).1 q) (c _ _)
theorem plain_paths (hP : Plays) {num} (codes : Codes T num) {ω A s msg p str} (F : Fine ω A s msg p) (values : Values str s) (O : Origin str) :
    (∀ ls : List Slot, ls.Nodup → (∀ a ∈ ls, a.1 = 0) → ∀ a ∈ ls, Reaches ω (Bare.logged took).onWire (relay T num msg ls a) ∧
      (ω = table → (∀ m ≠ msg, Reaches ω (Bare.logged (wonAfter (S := (P₃ T).onBoard))).onWire (second T num msg ls a m)) ∧ Reaches ω (Bare.logged (wonAfter (S := (P₃ T).onBoard))).onWire (half T num msg ls))) ∧
      (ω = table → Reaches ω (Bare.logged ((M₃ T).bearing.unanswered 4)).onWire (forger T num msg)) := by
  suffices ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧ ∀ (ok : EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok first → ok (stored old) →
      (∀ k, keyFor T k = .inl first ∨ keyFor T k = .inl (stored old) → ok' k) →
      (∀ ls : List Slot, ls.Nodup → (∀ a ∈ ls, a.1 = 0) → ∀ a ∈ ls, (Can ⟨ω, g, ok, fl, ok'⟩ (relay T num msg ls a) (start T str) fun a c =>
        Goes ⟨ω, g, ok, fl, ok'⟩ ((Bare.logged took).onWire a c) True) ∧ (ω = table → (∀ m ≠ msg, Can ⟨ω, g, ok, fl, ok'⟩ (second T num msg ls a m) (start T str)
          fun a c => Goes ⟨ω, g, ok, fl, ok'⟩ ((Bare.logged (wonAfter (S := (P₃ T).onBoard))).onWire a c) True) ∧ Can ⟨ω, g, ok, fl, ok'⟩ (half T num msg ls) (start T str)
          fun a c => Goes ⟨ω, g, ok, fl, ok'⟩ ((Bare.logged (wonAfter (S := (P₃ T).onBoard))).onWire a c) True)) ∧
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
      exact .pure (Inner.bind (plain_at e W.plain (by decide) (by simp) (.inl ne)) (.true ⟨trivial, [], party.2 ⟨2, (W.plain.started ..).2 ⟨by decide, rfl⟩, (W.plain.noted ..).2 (by simp)⟩⟩))
    · rintro ⟨_, _, pub⟩ c ⟨sid, G, X, D, dw, l, H, b, u, rfl, rfl, pb, ne, Y, hD, hw, B, At⟩
      exact (can_half (x := x) D dw msg F ne K nd mem (fun a h => (pb a (blk a h)).2) (ok₃ _ (.inr rfl)) B At).then fun _ _ W => .pure ⟨rfl, W⟩
    · rintro _ c ⟨sid, rfl, W⟩
      refine (can_bet e _ _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
      exact .pure (Inner.bind (plain_at e W.plain (by decide) (by simp) (.inr (by simp))) (.true ⟨trivial, [], party.2 ⟨2, (W.plain.started ..).2 ⟨by decide, rfl⟩, (W.plain.noted ..).2 (by simp)⟩⟩))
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
