import MoulinUnaided.Refused.Plain.Moved.Statement
import MoulinUnaided.Refused.Plain.Proof
/-! # The path of Plain.Split reaches this win too -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played Middle
open Moulin.Engine (Crs)
open EngineWire.Played (Plays top session nonces trimmed)
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Keyed (Fine sig)
open MoulinUnaided.Witness (One table sig0 accepts_table)
open _root_.MoulinUnaided.Joined.Path (two two_zero upto Tried bump)
open MoulinUnaided.Plain (asking halfway)
attribute [local irreducible] layout handed Engine.crs EngineWire.matrix Common.each session
variable {T : Tools G₃} {σ : Streams T} {s g : ℕ → Fetched} {me : Fetched} {x : Draw} {X : Batch} {old sid : ℕ} {b : Prep} {msg : Bytes} {p}
theorem moved_at {w : Plain T} (e : σ.tab = table) (W : Told' (cmd x old sid msg) w (update (upto 2) 0 3)
    [(0, 2, .release []), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (logged (Plain.Moved.won (S := (opened caps T limits 4).onBoard)) ⟨hold x, msg, sig0 0⟩ w) True := by
  have ans {c r} (q : w.Answered c r) : c = 0 ∧ r = request (keyOn x) sid msg := by
    obtain ⟨y, q⟩ := q
    obtain ⟨n, st, nt⟩ := party.1 q
    obtain ⟨rfl, rfl, -⟩ : c = 0 ∧ n = 2 ∧ y = [] := by simpa using (W.noted ..).1 nt
    exact ⟨rfl, Command.sign.inj ((W.started ..).1 st).2⟩
  refine Inner.bind (verifies (e ▸ (Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ 0)))
    (.true ⟨trivial, (protects W (by decide) (by simp) true).1, fun r _ _ ⟨c, q⟩ => ?_⟩)
  obtain ⟨-, rfl⟩ := ans q
  exact ⟨1, by simp [request], fun q => by simpa using (W.corrupt 1).1 q, fun q => by simpa using (ans q).1⟩
theorem moved_path (hP : Plays) {num} (codes : Codes T num) {p str} (F : Fine table 0 0 msg p) (values : Values str 0) (O : Origin str) :
    Reaches table (logged (Plain.Moved.won (S := (opened caps T limits 4).onBoard))).onWire (halfway T num msg) := by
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
  let σ : Streams T := ⟨table, g, ok, fl, ok'⟩
  obtain ⟨f, hf, x₀, K⟩ := val e hold₁ ⟨old, keyOf 0 0, 0, 0⟩ 0
  let x : Draw := ⟨x₀, 0, 0⟩
  have nm : Prep.empty.name caps (· ∈ ({2} : Finset ℕ)) old gen N₀ = { Prep.empty with named := update Prep.empty.named old (some (gen, N₀)), count := (1, 0, 0) } :=
    if_pos ⟨rfl, fit, by decide⟩
  have opens : Gets σ (opening T num) (start T str) fun r c => r = (keyOn x, old, str) ∧ ∃ b live, (∀ sid msg, Told (cmd x old sid msg) c.log (upto 1)
      [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) ∧ Mid old f x c.state c.shared.2.1 ∧ c.shared.1 = ((str, w), (b, live), []) ∧ b.count = (1, 0, 0) ∧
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
    refine (keys (x := x) (N := N₀) F (fun _ => ⟨funext fun i => by simp [Log.Corrupt, start], fun _ _ _ => by simp [Log.Started, start, upto],
      fun _ _ _ => by simp [Log.Noted, start]⟩) rfl rfl K (by simp) (by simp) rfl (ok₃ _ (.inl (by rw [first, ← name]; rfl)))).then ?_
    rintro _ c ⟨rfl, told, mid, sh⟩
    exact .pure ⟨rfl, _, _, told, mid, sh, rfl, fun sid ne => ⟨by simp [Prep.give, Prep.empty, ne], fun i => by simp [Prep.give, Prep.empty, ne]⟩⟩
  refine game_walk (σ := σ) O (Can.then (show Gets σ (asking T num msg) (start T str) fun k c => k = keyOn x ∧ ∃ sid, Told (cmd x old sid msg) c.log
    (update (upto 2) 0 3) [(0, 2, .release []), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] from opens.then ?_) ?_)
  swap
  · rintro _ c ⟨_, rfl, rfl, sid, told⟩
    refine (can_oracle _ c).then ?_; rintro _ _ ⟨rfl, rfl⟩
    refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
    refine (can_oracle _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
    exact .pure (moved_at rfl told.plain)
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
  refine .need rfl ?_
  simp only [e₁, hold₂.1, show (Engine.scene (rules 4) str (loaded old)).t = loaded old from rfl, task_loaded, nm']
  obtain ⟨t, l, H, B, h1, st⟩ := mid
  exact (can_ask (N := N₀) F ne K Y (u := (_, _, _)) (by dsimp only; rw [update_self]; exact lv) (update_self ..) (update_self ..) (by exact (fresh sid ne).2) (ok₃ _ (.inr rfl)) B h1
    ⟨by exact told sid msg, by exact st, rfl, by exact t⟩).mono fun _ _ q => ⟨q.1, sid, q.2⟩
end MoulinUnaided.OneKey.Played

namespace MoulinUnaided.Plain.Moved
open Common Common.Threshold Common.Channels OneKey.Played
theorem wins (hF : EngineWire.Forgets) (hR : Readers) (hP : EngineWire.Played.Plays) : Wins := fun T _ msg _ _ _ _ _ _ _ _ F₀ Ψ _ _ c ha hb hf =>
  Active.Played.active_pos hF hR F₀ Ψ ha hb hf (win' := won) (fun a w => by
    have A := Active.alike w
    simp only [Active.logged, OneKey.logged, onLog, won, via_bind, via_pure, Active.forget_inner, Unsigned, Log.Born, A.corrupt, A.started, A.noted, A.party, A.given, A.answered])
    (moved_path hP c (fine0 msg) OneKey.Played.values origin0)
end MoulinUnaided.Plain.Moved
