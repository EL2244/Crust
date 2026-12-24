import Block.Active.Bought.Proof.Values
/-! # The path through the whole game -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map')
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
set_option linter.unusedSectionVars false
variable [Params]
open Block.Joined (setup_ok rules_ok mem_bad box)
attribute [local irreducible] layout handed MoulinBlock.Engine.crs MoulinBlock.EngineWire.matrix Common.each MoulinBlock.EngineWire.Played.session
variable {T : Tools G₃} {σ : Streams T} {α : Type}
theorem can_draw {μ : PMF α} {a} (h : a ∈ μ.support) (c : Cfg T) : Can σ (sample μ) c fun r c' => r = a ∧ c' = c := ⟨a, c, .draw a h (.ret _ _), rfl, rfl⟩
section
variable {x : Draw} {old : ℕ} {msg : Bytes} {w : Played.Plain T} {k notes} (W : Told' (cmd x old msg) w k notes)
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
/-- The goal `signed` with the readers dropped. -/
def signed' : Goal (P₃ T).onBoard (Session τ × Request τ) := fun x g => do
  pure ((← (M₃ T).delivered x g) ∧ ∃ i ∈ x.2.signers, (∀ j ∈ x.2.signers, g.log.Corrupt j ↔ j ≠ i) ∧
    g.log.Answered i x.2 ∧ ∃ n, g.log.Noted i n (.token ()))
theorem signs {x : Draw} {old msg p} {w : Played.Plain T} (F : Fine σ.tab x.A x.s msg p) {k} (hk : k 0 = 5) (W : Told' (cmd x old msg) w k
    [(0, 4, .signature (sig x.A x.s p)), (0, 3, .release []), (0, 1, .token ()), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) :
    Inner σ (Flat.logged signed' (⟨hold x, 0, 4⟩, request (keyOn x) msg) w) True := by
  have near {y : ℕ} (hy : y ∈ (request (keyOn x) msg).signers) : y = 0 ∨ y = 2 := by simpa [request] using hy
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
    refine ⟨fun q => absurd ((W.corrupt 0).1 q) (show (0 : ℕ) ≠ 2 by decide), (W.started ..).2 ⟨show 4 < k 0 by omega, rfl⟩,
      ⟨(by decide : ({0, 2} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl, fun y hy cl => ?_, .inl rfl⟩,
      bears fun y p => by_contra fun e => p ⟨party.2 trivial, fun q => e ((W.corrupt _).1 (party.1 q))⟩, protects W (by omega) (by simp) _, .first⟩
    obtain rfl : y = (0 : ℕ) := (near hy).resolve_right fun q => cl.2 (party.2 ((W.corrupt y).2 q))
    refine ⟨.inr (party.2 ⟨0, _, .inl ((W.started ..).2 ⟨by omega, rfl⟩), (W.noted ..).2 (by simp [request])⟩), fun p => ?_,
      party.2 ⟨3, (W.started ..).2 ⟨by omega, rfl⟩⟩, nofun⟩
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
    (.true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (.true ⟨lv, trivial⟩)) (.true ⟨trivial, 0, by simp [request], fun y hy => ?_,
      ⟨[], party.2 ⟨3, (W.started ..).2 ⟨by omega, rfl⟩, (W.noted ..).2 (by simp)⟩⟩, 1, (W.noted ..).2 (by simp)⟩)
  rw [W.corrupt]
  rcases near hy with rfl | rfl <;> simp

theorem path (hP : MoulinBlock.EngineWire.Played.Plays) {num} (codes : Codes T num) {msg p str} (F : Fine table 0 0 msg p) (values : Values str) (O : Origin str) :
    Reaches table (Flat.logged signed').onWire (relay T num msg) := by
  intro g fl
  obtain ⟨Idle, i₀, plays⟩ := hP G₃ (face caps trio {2} 256) T.engine T.wider (rules 4) limits str
  have old_eq : made.old ∪ made.new = univ := (union_self _).trans on_eq
  obtain ⟨a, out, e, w, d, _, -, val, -, hold₁, i₁, len, seeded, walk⟩ := plays g (· = Played.first) .init ∅ 0 made 14 _ (setup_ok trio_ok) made_ok i₀ id
    (fun _ => ⟨by (first | decide | exact of_decide_eq_true rfl), by (first | decide | exact of_decide_eq_true rfl)⟩) (show 0 + _ ≤ 4 by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl)) rfl (rules_ok Joined.Witness.fitting 4 _ made_ok) (Joined.Witness.programs _ _ _ made).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; rfl) values.1
  replace len : w.2.2.1.runs.length = 2 := len.trans (show 0 + _ = 2 by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl))
  obtain ⟨name, odd⟩ := codes (made, nonces made 0) 1 d
  generalize e₀ : num (made, nonces made 0) 1 d = old at name odd
  refine ⟨old, name, fun ok ok' ok₁ ok₂ ok₃ => ?_⟩
  let σ : Streams T := ⟨table, g, ok, fl, ok'⟩
  obtain ⟨f, hf, x₀, K, own⟩ := val e hold₁ ⟨old, keyOf 0 0, 0, 0⟩ 0
  let x : Draw := ⟨x₀, 0, 0⟩
  have nm : enrol caps false {2} .empty old gen = { Prep.empty with named := update Prep.empty.named old (some (gen, N₀)), count := (1, 0, 0) } :=
    congrArg (fun b : Prep => { b with coins := [] }) (if_pos ⟨rfl, fit, show (0 : ℕ × ℕ × ℕ) + (1, 0, 0) ≤ (1, 0, 2) by (first | decide | exact of_decide_eq_true rfl), trivial⟩)
  have ne : 2 ≠ old := by rintro rfl; omega
  have opens : Gets σ (opening T num) (start T str) fun r c => r = (keyOn x, old, str, x.M, modq x.s.1) ∧ ∃ b live l H, Both old l H 16 ∧ H 2 = [] ∧
      At (cmd x old msg) ((str, w), live, []) c (upto 1) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] (two (held old f x 0) (held old f x 1)) l b ∧
      b.count = (1, 0, 0) ∧ b.named 2 = none ∧ ∀ i, (i, 2, false) ∉ b.fetched := by
    refine Gets.then (P := fun a c => str = a ∧ start T str = c)
      ((can_resource (r := str) (z' := (start T str).shared) (.ret _ _)).mono fun _ _ q => ⟨_, q.1, rfl, q.2.symm⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (can_session (σ := σ) (ok := (· = Played.first)) (y := ⟨old, keyOf 0 0, 0, 0⟩) (t := gen) (fun _ q => q ▸ ok₁)
      (walk (fun d => (0, ⟨num (made, nonces made 0) 1 d, keyOf 0 0, 0, 0⟩)) () []) (c := start T str) rfl (by rw [hold₁.1, e₀]; rfl)
      (by rw [hold₁.1]; exact task_made ..) (by rw [hold₁.1]; exact fun h => Bool.noConfusion h) ⟨rfl, by rw [nm]; simp⟩ hf).lift.then ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .need rfl ?_
    simp only [e₀, nm, if_pos (show (2 : Fin 3) ∈ (made.old ∪ made.new) ∩ G₃.C by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl)),
      show trimmed made 2 (a 2) = a 2 from if_pos (show 2 ∈ G₃.on 0 from on_eq.symm ▸ mem_univ _)]
    refine (can_keygen (cmd := cmd x old msg) (N := N₀) (u := ((str, w), _, [])) F K (one msg) rfl (by simp) (by simp) rfl (ok₃ _ (.inl (by rw [Played.first, ← name]; rfl)))
      ⟨⟨funext fun i => by simp [Log.Corrupt, Played.start], fun _ _ _ => by simp [Log.Started, Played.start, upto], fun _ _ _ => by simp [Log.Noted, Played.start]⟩,
        fun i => ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, rfl, fun _ _ e => by simp [Played.start, Suite.Net.init] at e, rfl⟩).then ?_
    rintro _ c ⟨rfl, l, H, B, h2, A⟩
    exact .pure ⟨by rw [own, K.own.2]; simp [x], _, _, l, H, B, h2, A, rfl, by simp [Prep.give, Prep.empty, ne], fun i => by simp [Prep.give, Prep.empty, ne]⟩
  refine game_walk O (Can.then (Gets.then (P' := fun (a : Key) c =>
    Goes σ ((Flat.logged signed').onWire (⟨⟨a, com⟩, 0, 4⟩, request a msg) c) True) opens ?_) fun _ _ ⟨a, e, q⟩ => .pure (by subst e; exact q))
  rintro _ c ⟨rfl, b, live, l, H, B, h2, A, count, fresh, unf⟩
  refine (can_take msg ⟨_, _, _, rfl, two_zero .., rfl, A⟩).then ?_
  rintro _ c ⟨k, m, l', hk, hm, hl, A⟩
  obtain ⟨a', out', e', w', d', _, said, val', -, hold₂, -, -, -, walk'⟩ := plays g ok w _ _ (loaded old) 8 _ (setup_ok trio_ok) (loaded_ok old) i₁
    (by simp) nofun (by rw [len, bad_eq]; show 2 + #((({0, 2} : Finset (Fin 3)) ∪ ∅) \ {2}) ≤ 4; (first | decide | exact of_decide_eq_true rfl)) (by
      show Option.map _ (w.2.1.seeded (0, old % 2)) = _
      rw [odd, seeded 0 rfl]
      exact congrArg some (funext fun j => (ite_eq_right_iff.2 fun _ => (congrFun (nth_zero fun j => G₃.point j - 1) j).trans (congrFun O.2 j).symm))) (rules_ok Joined.Witness.fitting 4 _ (loaded_ok old))
    (Joined.Witness.programs _ _ _ (loaded old)).1 (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; exact ok₂) (values.2 old)
  rw [len, said rfl, ← hold₂.2.1] at walk'
  obtain ⟨ζ, val'⟩ := val'
  obtain ⟨lev, lv, G, hG, X, Y⟩ := val' e' hold₂ x
  have nm' : enrol caps false {2} (b.join 2) 2 (bat x old) =
      { b.join 2 with named := update b.named 2 (some (bat x old, N₀)), count := (1, 0, 1) } := by
    simp only [enrol, Prep.name, Prep.join, count]
    rw [if_pos ⟨fresh, ⟨fit, (by decide : ({0, 2} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl⟩, show ((1, 0, 0) : ℕ × ℕ × ℕ) + (0, 0, 1) ≤ (1, 0, 2) by (first | decide | exact of_decide_eq_true rfl), rfl⟩]; rfl
  refine (can_draw (a := ζ) (mem_unif _) _).lift.then ?_; rintro ζ _ ⟨rfl, rfl⟩
  refine (can_draw (a := 0) (Witness.mem_each fun _ => Witness.zero_dither _ _) _).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_session (σ := σ) (y := ⟨2, keyOn x, fun _ => ζ, 0⟩) (t := bat x old) (fun _ => id) (walk' (fun _ => (2, ⟨0, keyOn x, fun _ => ζ, 0⟩)) () []) A.shared
    (by rw [hold₂.1]; rfl) (by rw [hold₂.1, lev]; exact task_loaded ..) (fun _ => .inl rfl) ⟨fresh, by rw [nm']; simp⟩ hG).lift.then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .need rfl (.need rfl ?_)
  simp only [hold₂.1, show (scene (rules 4) str (loaded old)).t = loaded old from rfl, nm', lev,
    if_pos (show (2 : Fin 3) ∈ ((loaded old).old ∪ (loaded old).new) ∩ G₃.C from mem_inter.2 ⟨mem_union_left _ in2, bad_eq ▸ mem_singleton_self _⟩)]
  refine Gets.then (can_sign (N := N₀) (u := ((str, w'), _, [])) msg F ne K Y (by exact lv) (by dsimp only; rw [update_self]) (by simp) (by exact unf)
    (B 0 (.inl rfl)).2 ((congrFun (B 0 (.inl rfl)).1 2).trans h2) ⟨k, m, l', hk, hm, hl, by exact A.told, by exact A.state, rfl, by exact A.tame⟩) ?_
  rintro _ c ⟨k, hk, W⟩
  exact .pure (signs (x := x) F hk W.plain)
end Block.Active.Bought
