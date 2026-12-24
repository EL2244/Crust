import Moulin.IdealSigner.Released.Witness.Statement
import Moulin.IdealSigner.Witness.Proof
import Moulin.IdealSigner.Proof.Released.Digests
import Moulin.Proof.Acceptance
import Quantum.Proof.BaseServe
/-! # The witnesses and the control for late approval -/
noncomputable section
namespace Moulin.IdealSigner.Released.Witness
open Common Classical Function
open Moulin.Witness (key challenge)
open IdealSigner.Witness hiding step keyed next asking_serve
open Common.Hop (chance_on calls_add)
open Shared.Gauss
open Shared.Gauss.Core (leaves_ite support_fixed)
open Shared.Gauss.Four (ends_bind ends_then ends_pure)
open Late (Whole begin)
attribute [local irreducible] ranked offsetBy

abbrev last (new : Fresh) (r : Output × Whole) : Prog Oracle Oracle.Answer Bool :=
  wins (call <| Oracle.hash ·) new r.1 { r.2.2.1 with log := r.2.2.2.released }
theorem step {C x σ B} {k : x.Reply → Prog Call Call.Reply Output} {l : Output × Whole → Prog Oracle Oracle.Answer Bool}
    (r : x.Reply × State) (h : r ∈ (fixed table (answer C key x σ)).support)
    (h' : true ∈ (fixed table ((k r.1).serve (Late.host C) (key, r.2, B.note r.2.log.head? x r.1) >>= l)).support) :
    true ∈ (fixed table ((Prog.ask x k).serve (Late.host C) (key, σ, B) >>= l)).support := by
  change true ∈ (fixed table ((Late.host C x (key, σ, B) >>= fun y => (k y.1).serve (Late.host C) y.2) >>= l)).support
  rw [LawfulMonad.bind_assoc, Late.host, bind_map_left]
  exact mem_bind r h h'
theorem keyed {C : Caps} {new} {k : Option LateSeed → Option ((Bool × Bool) × Vec 6 Fp) → Prog Call Call.Reply Output}
    (h : true ∈ (fixed table ((k (some 0) (some (testBits key, opened))).serve (Late.host C) (key, made, .empty) >>= last new)).support) :
    0 < (game C new).chance fun _ => .ask (.mask 0 0) fun _ => .ask (.seed 0) fun sd => .ask .publish (k sd) := by
  rw [game, chance_on]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ table
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨m, hm⟩ := (wide (5 * 256)).support_nonempty
  refine mem_draw key key_mem (step (_, ⟨[(0, ⟨0, none, false⟩)], false, none, [], []⟩)
    (by rw [answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact mem_draw m hm (here _)) ?_)
  refine step (_, ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], []⟩) (mem_draw 0 (PMF.mem_support_uniformOfFintype _) (here _)) ?_
  refine step (some (testBits key, opened), made) (mem_draw (fun _ => 1) (PMF.mem_support_uniformOfFintype _) ?_) h
  simp only [table, show maskedImage 0 key (fun _ => 1) = opened from rfl, if_pos kept]; exact here _
abbrev Rule := State → Book → List (Bytes × Bytes)
theorem game_eq (C new) : game C new = gameBy (fun _ B => B.released) C new := rfl
abbrev lastBy (cl : Rule) (new : Fresh) (r : Output × Whole) : Prog Oracle Oracle.Answer Bool :=
  wins (call <| Oracle.hash ·) new r.1 { r.2.2.1 with log := cl r.2.2.1 r.2.2.2 }
theorem keyedBy {cl : Rule} {C : Caps} {new} {k : Option LateSeed → Option ((Bool × Bool) × Vec 6 Fp) → Prog Call Call.Reply Output}
    (h : true ∈ (fixed table ((k (some 0) (some (testBits key, opened))).serve (Late.host C) (key, made, .empty) >>= lastBy cl new)).support) :
    0 < (gameBy cl C new).chance fun _ => .ask (.mask 0 0) fun _ => .ask (.seed 0) fun sd => .ask .publish (k sd) := by
  rw [gameBy, chance_on]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ table
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨m, hm⟩ := (wide (5 * 256)).support_nonempty
  refine mem_draw key key_mem (step (_, ⟨[(0, ⟨0, none, false⟩)], false, none, [], []⟩)
    (by rw [answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact mem_draw m hm (here _)) ?_)
  refine step (_, ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], []⟩) (mem_draw 0 (PMF.mem_support_uniformOfFintype _) (here _)) ?_
  refine step (some (testBits key, opened), made) (mem_draw (fun _ => 1) (PMF.mem_support_uniformOfFintype _) ?_) h
  simp only [table, show maskedImage 0 key (fun _ => 1) = opened from rfl, if_pos kept]; exact here _

theorem get_other {σ : State} {no} {j j' : Fin 4} (e : j' ≠ j) (τ') : (σ.setAttempt no j τ').attempt no j' = σ.attempt no j' := by
  obtain ⟨r, p, k, l, g⟩ := σ
  simp only [State.attempt, State.setAttempt]
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases c : b.1 = no
    · obtain ⟨b1, b2⟩ := b; subst c; simp [List.lookup, update_of_ne e]
    · have : (no == b.1) = false := by simpa using Ne.symm c
      simp only [List.map_cons, if_neg c, List.lookup, this]; exact ih
theorem asking_serve {β : Type} (C) (p : Prog Oracle Oracle.Answer β) (σ) : (asking p).serve (Late.host C) σ = (·, σ) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
/-- The fixed signature wins while nothing is released. -/
theorem open_win (new r p b) : true ∈ (fixed table (wins (call <| Oracle.hash ·) new
    ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ ⟨r, p, some pub, b, []⟩)).support := by
  rw [fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  · exact ⟨pub, rfl, .inl ⟨_, rfl, ⟨(ok_iff ..).2 ⟨by simp [size, centred], rfl⟩, by simp [weight]⟩, by cases new <;> simp [Fresh.Holds]⟩⟩
attribute [local irreducible] pick digest in
theorem forges : Forges := fun new => by
  refine ⟨keyed ?_, IdealSigner.Witness.forges.2.2 new⟩
  obtain ⟨d, hd⟩ := (each 4 fun _ => Size.small.dither).support_nonempty
  let τ (j : Fin 4) := Attempt.make .small (still.nonce j) noise.E 0 0 (d j)
  let σ : State := { made with blocks := [((0, .small), τ)] }
  have g0 : σ.attempt (0, .small) 0 = some (τ 0) := by simp [σ, State.attempt]
  refine step (_, σ) (by
    rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
    exact mem_draw (still, fun _ => (noise, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
  obtain ⟨mu, hmu⟩ := (fixed table (digest (call <| Oracle.hash ·) pub.1 [])).support_nonempty
  refine step (_, { σ.setAttempt (0, .small) 0 _ with log := [([], mu)] }) (by
    rw [answer, g0]
    exact mem_bind mu hmu (mem_bind _ ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  change true ∈ (fixed table (wins (call <| Oracle.hash ·) new
    ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ ⟨_, _, some pub, _, []⟩)).support
  exact open_win new _ _ _

/-! ## A rejection -/
def hush : Coin := (fun _ => ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
theorem hush_E : hush.E = 0 := by decide +kernel
theorem rejects_at (k : Size) {L : ℤ} (h : -2 ^ 39 < L) (h' : L ≤ 0) : ¬ Accepts k.row L 0 := fun a => by
  have m : min (2 ^ 37) P - 1 = 2 ^ 37 - 1 := by decide
  simp only [Accepts, Admitted, ZMod.val_zero, Nat.zero_div, mul_zero, zero_add, m, Nat.cast_zero, sub_zero] at a
  have lo : 0 < k.row.lo := by cases k <;> decide
  have hi : k.row.hi + 2 ^ 39 < 16476570255361 := by cases k <;> decide
  have v : (((L : Fp)).val : ℤ) = L % (16476570255361 : ℕ) := ZMod.val_intCast L
  have := a.1.trans a.2.1; have := a.2.2
  omega
attribute [local irreducible] asking picking challenge
theorem meets : Meets := fun k b => by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun _ => ?_, fun _ => ?_, by norm_num⟩
  · iterate 5 refine ⟨Nat.zero_le _, fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 35
    exact calls_add (n := 1 * 35) (m := 0) (calls_asking _ 1 (fun _ => le_rfl) _ _ _) fun _ =>
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · iterate 5 refine ⟨by simp [Call.isOracle], fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 2
    exact calls_add (n := 0 * 35) (m := 2) (calls_asking _ 0 (fun _ => le_rfl) _ _ _) fun _ =>
      ⟨by simp [Call.isOracle], fun _ => ⟨by simp [Call.isOracle], fun _ => trivial⟩⟩
/-- The run to a rejection, with more code after it. -/
theorem rejected_then (k new) (tail : Output → Prog Call Call.Reply Output) (h : ∀ r b l o, true ∈ (fixed table
    ((tail ⟨some ([], fixedSig), []⟩).serve (Late.host ⟨0, 1, 1⟩) (key, ⟨r, true, some pub, b, l⟩, ⟨o, []⟩) >>= last new)).support) :
    0 < (game ⟨0, 1, 1⟩ new).chance fun i => finisher k false i >>= tail := by
  refine keyed ?_
  obtain ⟨d, hd⟩ := (each 4 fun _ => k.dither).support_nonempty
  obtain ⟨lo, hi⟩ := form_small k
  let τ (j : Fin 4) := Attempt.make k (still.nonce j) hush.E 0 0 (d j)
  let σ : State := { made with blocks := [((0, k), τ)] }
  have g0 : σ.attempt (0, k) 0 = some (τ 0) := by simp [σ, State.attempt]
  let w := (0 : Mat).app (τ 0).y.1 + (τ 0).y.2
  let p : Pick := ⟨ranked 0 (rounded w 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩
  let σ₁ : State := { σ.setAttempt (0, k) 0 { τ 0 with stage := .opened (some p) } with log := [([], take 64 Moulin.Witness.answer)] }
  have g1 : σ₁.attempt (0, k) 0 = some { τ 0 with stage := .opened (some p) } := get_set g0 _
  let v : Fp := (linearForm p.c (cross k.row (τ 0).x key) (gram k.row key) : ℤ) + (τ 0).E + (τ 0).r
  have hv : v = (linearForm challenge.1 (cross k.row 0 key) (gram k.row key) : ℤ) := by
    simp only [v, τ, p, Attempt.make, still_nonce, hush_E, add_zero, Nat.cast_zero]
  let σ₂ := σ₁.setAttempt (0, k) 0 { τ 0 with stage := .tested (some p) p.c v }
  have g2 : σ₂.attempt (0, k) 0 = some { τ 0 with stage := .tested (some p) p.c v } := get_set g1 _
  refine step (_, σ) (by
    rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
    exact mem_draw (still, fun _ => (hush, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
  refine step (some w, σ₁) (by
    rw [answer, g0]
    exact mem_bind (take 64 Moulin.Witness.answer) (here _) (mem_bind (some p)
      ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  change true ∈ (fixed table (((asking (picking (LateSeed.rho 0) (reduceQ opened) w) >>= _) >>= tail).serve (Late.host _) (key, σ₁, _) >>= _)).support
  rw [LawfulMonad.bind_assoc, Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine mem_bind (some p) (picking_full _ _) ?_
  refine step (some v, σ₂) (by rw [answer, g1]; exact here _) ?_
  refine step (some none, σ₂.setAttempt (0, k) 0 { τ 0 with stage := .spent }) (by
    have : ¬ Accepts k.row v (τ 0).r := hv ▸ rejects_at k lo hi
    rw [answer, g2]; dsimp only; rw [if_pos rfl, if_neg this]
    exact here _) ?_
  exact h _ _ _ _
theorem rejected : Rejected := fun k new => by
  simpa only [bind_pure] using rejected_then k new pure fun _ _ _ _ => open_win new _ _ _
theorem plays : Plays := fun k => by
  obtain ⟨-, a, b, -⟩ := meets k false
  have e : (player k).shadow = fun i => finisher k false i >>= fun o => Quantum.every (S := (player k).S)
      (fun x : Bool => .ask (.oracle (.hash [if x then 1 else 0])) fun y => .ret ((y 0).val : ZMod 2)) >>= fun _ => .ret o :=
    funext fun i => Quantum.shadow_after ..
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨?_, fun i => Quantum.caps_after.2 (Law.spends_of_calls (a i) le_rfl fun _ _ _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩)⟩, fun i => ?_, by norm_num, fun new => ?_⟩
  · change ∑ z : (Fin 1 → Bool) × (Fin 1 → ZMod 2) × Unit, ‖(if z.2.1 0 = 0 then ((√2 : ℝ) : ℂ)⁻¹ else 0 : ℂ)‖ ^ 2 = 1
    simp only [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
    simp [apply_ite]
  · rw [e]; exact calls_add (m := 0) (b i) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · rw [e]
    exact rejected_then k new _ fun _ _ _ _ => step (_, _) (here _) (step (_, _) (here _) (open_win new _ _ _))
theorem leaves_open (k new) : 0 < (game ⟨0, 1, 1⟩ new).chance (leaver k) := by
  refine keyed ?_
  obtain ⟨d, hd⟩ := (each 4 fun _ => k.dither).support_nonempty
  let τ (j : Fin 4) := Attempt.make k (still.nonce j) hush.E 0 0 (d j)
  let σ : State := { made with blocks := [((0, k), τ)] }
  have g0 : σ.attempt (0, k) 0 = some (τ 0) := by simp [σ, State.attempt]
  let w := (0 : Mat).app (τ 0).y.1 + (τ 0).y.2
  let p : Pick := ⟨ranked 0 (rounded w 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩
  let σ₁ : State := { σ.setAttempt (0, k) 0 { τ 0 with stage := .opened (some p) } with log := [([], take 64 Moulin.Witness.answer)] }
  have g1 : σ₁.attempt (0, k) 0 = some { τ 0 with stage := .opened (some p) } := get_set g0 _
  let v : Fp := (linearForm p.c (cross k.row (τ 0).x key) (gram k.row key) : ℤ) + (τ 0).E + (τ 0).r
  let σ₂ := σ₁.setAttempt (0, k) 0 { τ 0 with stage := .tested (some p) p.c v }
  refine step (_, σ) (by
    rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
    exact mem_draw (still, fun _ => (hush, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
  refine step (some w, σ₁) (by
    rw [answer, g0]
    exact mem_bind (take 64 Moulin.Witness.answer) (here _) (mem_bind (some p)
      ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  change true ∈ (fixed table ((asking (picking (LateSeed.rho 0) (reduceQ opened) w) >>= _).serve (Late.host _) (key, σ₁, _) >>= _)).support
  rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine mem_bind (some p) (picking_full _ _) ?_
  refine step (some v, σ₂) (by rw [answer, g1]; exact here _) ?_
  change true ∈ (fixed table (wins (call <| Oracle.hash ·) new
    ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ ⟨_, _, some pub, _, []⟩)).support
  exact open_win new _ _ _
/-- In the stated game the message of the left attempt stays open after the release of the other. -/
theorem stays_open (k) : 0 < (game ⟨0, 1, 2⟩ .message).chance (twice k) := by
  rw [game_eq]
  refine keyedBy ?_
  obtain ⟨d, hd⟩ := (each 4 fun _ => k.dither).support_nonempty
  obtain ⟨lo, hi⟩ := form_small k
  generalize hL : linearForm challenge.1 (cross k.row 0 key) (gram k.row key) = L at lo hi
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = L + (2 ^ 41 + 2 ^ 39 : ℕ) := ⟨(L + (2 ^ 41 + 2 ^ 39 : ℕ)).toNat, by omega⟩
  let τ (j : Fin 4) := Attempt.make k (still.nonce j) noise.E 0 0 (d j)
  let σ : State := { made with blocks := [((0, k), τ)] }
  have g0 : σ.attempt (0, k) 0 = some (τ 0) := by simp [σ, State.attempt]
  have g0' : σ.attempt (0, k) 1 = some (τ 1) := by simp [σ, State.attempt]
  let w := (0 : Mat).app (τ 0).y.1 + (τ 0).y.2
  let w' := (0 : Mat).app (τ 1).y.1 + (τ 1).y.2
  let p : Pick := ⟨ranked 0 (rounded w 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩
  let p' : Pick := ⟨ranked 0 (rounded w' 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩
  let σ₀ : State := { σ.setAttempt (0, k) 0 { τ 0 with stage := .opened (some p) } with log := [([], take 64 Moulin.Witness.answer)] }
  have f0 : σ₀.attempt (0, k) 0 = some { τ 0 with stage := .opened (some p) } := get_set g0 _
  have f1 : σ₀.attempt (0, k) 1 = some (τ 1) := (get_other (σ := σ) (by decide) _).trans g0'
  let σ₁ : State := { σ₀.setAttempt (0, k) 1 { τ 1 with stage := .opened (some p') } with
    log := [([0], take 64 Moulin.Witness.answer), ([], take 64 Moulin.Witness.answer)] }
  have g1 : σ₁.attempt (0, k) 0 = some { τ 0 with stage := .opened (some p) } := (get_other (σ := σ₀) (by decide) _).trans f0
  let v : Fp := (linearForm p.c (cross k.row (τ 0).x key) (gram k.row key) : ℤ) + (τ 0).E + (τ 0).r
  have hv : v = y := by
    simp only [v, τ, p, Attempt.make, still_nonce, hL, noise_E, add_zero]
    rw [← Int.cast_natCast y, hy, Int.cast_add, Int.cast_natCast]
  let σ₂ := σ₁.setAttempt (0, k) 0 { τ 0 with stage := .tested (some p) p.c v }
  have g2 : σ₂.attempt (0, k) 0 = some { τ 0 with stage := .tested (some p) p.c v } := get_set g1 _
  refine step (_, σ) (by
    rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
    exact mem_draw (still, fun _ => (noise, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
  refine step (some w, σ₀) (by
    rw [answer, g0]
    exact mem_bind (take 64 Moulin.Witness.answer) (here _) (mem_bind (some p)
      ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  refine step (some w', σ₁) (by
    rw [answer, f1]
    exact mem_bind (take 64 Moulin.Witness.answer) (here _) (mem_bind (some p')
      ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  change true ∈ (fixed table ((asking (picking (LateSeed.rho 0) (reduceQ opened) w) >>= _).serve (Late.host _) (key, σ₁, _) >>= _)).support
  rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine mem_bind (some p) (picking_full _ _) ?_
  refine step (some v, σ₂) (by rw [answer, g1]; exact here _) ?_
  refine step (some (some ((τ 0).y.1 + scale p.c (modq key.1))), σ₂.setAttempt (0, k) 0 { τ 0 with stage := .spent }) (by
    have : Accepts k.row v (τ 0).r := hv ▸ accepts_at k (by omega) (by omega)
    rw [answer, g2]; dsimp only; rw [if_pos rfl, if_pos this]
    exact here _) ?_
  change true ∈ (fixed table (wins (call <| Oracle.hash ·) .message
    ⟨some ([0], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ ⟨_, _, some pub, _, Book.released _⟩)).support
  rw [fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  · exact ⟨pub, rfl, .inl ⟨_, rfl, ⟨(ok_iff ..).2 ⟨by simp [size, centred], rfl⟩, by simp [weight]⟩, by
      simp [Fresh.Holds, Book.note, Book.empty, σ₀, σ₁, update_apply]⟩⟩
/-- Where a release closes nothing, finisher k true does win. -/
theorem twin (k new) : 0 < (gameBy (fun _ _ => []) ⟨0, 1, 1⟩ new).chance (finisher k true) := by
  refine keyedBy ?_
  obtain ⟨d, hd⟩ := (each 4 fun _ => k.dither).support_nonempty
  obtain ⟨lo, hi⟩ := form_small k
  generalize hL : linearForm challenge.1 (cross k.row 0 key) (gram k.row key) = L at lo hi
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = L + (2 ^ 41 + 2 ^ 39 : ℕ) := ⟨(L + (2 ^ 41 + 2 ^ 39 : ℕ)).toNat, by omega⟩
  let τ (j : Fin 4) := Attempt.make k (still.nonce j) noise.E 0 0 (d j)
  let σ : State := { made with blocks := [((0, k), τ)] }
  have g0 : σ.attempt (0, k) 0 = some (τ 0) := by simp [σ, State.attempt]
  let w := (0 : Mat).app (τ 0).y.1 + (τ 0).y.2
  let p : Pick := ⟨ranked 0 (rounded w 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩
  let σ₁ : State := { σ.setAttempt (0, k) 0 { τ 0 with stage := .opened (some p) } with log := [([], take 64 Moulin.Witness.answer)] }
  have g1 : σ₁.attempt (0, k) 0 = some { τ 0 with stage := .opened (some p) } := get_set g0 _
  let v : Fp := (linearForm p.c (cross k.row (τ 0).x key) (gram k.row key) : ℤ) + (τ 0).E + (τ 0).r
  have hv : v = y := by
    simp only [v, τ, p, Attempt.make, still_nonce, hL, noise_E, add_zero]
    rw [← Int.cast_natCast y, hy, Int.cast_add, Int.cast_natCast]
  let σ₂ := σ₁.setAttempt (0, k) 0 { τ 0 with stage := .tested (some p) p.c v }
  have g2 : σ₂.attempt (0, k) 0 = some { τ 0 with stage := .tested (some p) p.c v } := get_set g1 _
  refine step (_, σ) (by
    rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
    exact mem_draw (still, fun _ => (noise, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
  refine step (some w, σ₁) (by
    rw [answer, g0]
    exact mem_bind (take 64 Moulin.Witness.answer) (here _) (mem_bind (some p)
      ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  change true ∈ (fixed table ((asking (picking (LateSeed.rho 0) (reduceQ opened) w) >>= _).serve (Late.host _) (key, σ₁, _) >>= _)).support
  rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine mem_bind (some p) (picking_full _ _) ?_
  refine step (some v, σ₂) (by rw [answer, g1]; exact here _) ?_
  refine step (some (some ((τ 0).y.1 + scale p.c (modq key.1))), σ₂.setAttempt (0, k) 0 { τ 0 with stage := .spent }) (by
    have : Accepts k.row v (τ 0).r := hv ▸ accepts_at k (by omega) (by omega)
    rw [answer, g2]; dsimp only; rw [if_pos rfl, if_pos this]
    exact here _) ?_
  change true ∈ (fixed table (wins (call <| Oracle.hash ·) new
    ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ ⟨_, _, some pub, _, []⟩)).support
  exact open_win new _ _ _

/-! ## A release -/
theorem next {C g x k l} {σ : Whole} {E : x.Reply × State → Prop} (h : Four.Ends g (answer C σ.1 x σ.2.1) E)
    (n : ∀ y, E y → Four.Ends g ((k y.1).serve (Late.host C) (σ.1, y.2, σ.2.2.note y.2.log.head? x y.1) >>= l) (· = false)) :
    Four.Ends g ((Prog.ask x k : Prog Call Call.Reply Output).serve (Late.host C) σ >>= l) (· = false) := by
  change Four.Ends g ((Late.host _ x σ >>= fun y => (k y.1).serve (Late.host _) y.2) >>= l) _
  rw [LawfulMonad.bind_assoc, Late.host, bind_map_left]
  exact ends_bind h n
attribute [local irreducible] pick digest in
theorem closed : Closed := fun k new => by
  refine ⟨?_, twin k new⟩
  rw [game, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  suffices e : ∀ s, Four.Ends g ((finisher k true ()).serve (Late.host ⟨0, 1, 1⟩) (s, State.empty, .empty) >>= last new) (· = false) from
    fun h => Bool.noConfusion (ends_then (g := g) (p := sample Stock.key) e true h)
  intro s
  refine next (σ := (s, State.empty, .empty)) (E := fun y => y.2.blocks = [])
    (support_fixed g (leaves_ite (fun _ _ => rfl) fun _ => rfl)) fun y h => ?_
  refine next (E := fun y => y.2.blocks = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ => h, h])) fun y h => ?_
  refine next (E := fun y => y.2.blocks = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ _ => h, h])) fun y h => ?_
  refine next (E := fun z => Stuck (· = .made) z.2) (support_fixed g (leaves_ite (fun _ _ _ b hb j => ?_) fun _ b hb => ?_)) fun y h => ?_
  · rw [h, List.nil_append, List.mem_singleton] at hb; subst hb; rfl
  · rw [h] at hb; cases hb
  let Open (σ : State) (B : Book) := Stuck (· = .made) σ ∨
    ∃ x ∈ σ.key, B.opened ((0, k), 0) = some ([], muAt (fun x => g (.hash x)) x.1 [])
  refine next (E := fun z => ∀ B : Book, Open z.2 (B.note z.2.log.head? (.commit (0, k) 0 [] 0 0) z.1)) (by
    simp only [answer]
    split
    swap; · exact ends_pure fun _ => .inl h
    split_ifs
    swap; · exact ends_pure fun _ => .inl h
    refine ends_bind (P := (· = muAt (fun x => g (.hash x)) _ [])) (fun b hb => ?_) fun mu e => ends_then fun _ =>
      ends_pure fun B => .inr ⟨_, ‹_›, (update_self ..).trans (congrArg (fun m => some ([], m)) e)⟩
    rw [fixed_digest (H := fun x => g (.hash x)) fun _ => rfl, fixed_mu] at hb; exact (PMF.mem_support_pure_iff ..).1 hb) fun y h => ?_
  replace h := h .empty
  change Four.Ends g ((asking _ >>= _).serve (Late.host _) (s, y.2, Book.note .empty _ _ _) >>= _) _
  generalize Book.note .empty _ _ _ = B at h ⊢
  rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine ends_then fun p => next (E := fun z => Open z.2 B) (ends_pure ?_) fun y h => ?_
  · split
    · exact .inr (h.resolve_left fun c => by have := c.get ‹_›; cases this)
    · exact h
  refine next (E := fun z => z.1.map Option.isSome = some true → ∃ x ∈ z.2.key, ([], muAt (fun x => g (.hash x)) x.1 []) ∈
    (B.note z.2.log.head? (.release (0, k) 0) z.1).released) (ends_pure ?_) fun y h => ?_
  · split
    swap; · nofun
    obtain ⟨x, hx, e⟩ := h.resolve_left fun c => by have := c.get ‹_›; cases this
    split_ifs
    exacts [fun _ => ⟨x, hx, by simp only [Book.note, e, Option.toList_some]; exact List.mem_cons_self⟩, nofun, nofun]
  intro b hb
  change b ∈ (fixed g (wins (call <| Oracle.hash ·) new ⟨if y.1.map Option.isSome = some true then _ else none, []⟩ _)).support at hb
  rw [fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_false] at hb
  · exact (PMF.mem_support_pure_iff ..).1 hb
  · rintro ⟨x, hx, ⟨f, hf, -, fresh⟩ | ⟨_, e, -⟩⟩
    swap; · cases e
    obtain ⟨c, rfl⟩ := Option.ite_none_right_eq_some.1 hf |>.imp_right Option.some.inj
    obtain ⟨x', hx', m⟩ := h c
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    cases new <;> exact fresh (List.mem_map_of_mem m)
attribute [local irreducible] pick digest in
theorem seen_closes (k new) : (gameBy seen ⟨0, 1, 1⟩ new).chance (leaver k) = 0 := by
  rw [gameBy, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  suffices e : ∀ s, Four.Ends g ((leaver k ()).serve (Late.host ⟨0, 1, 1⟩) (s, State.empty, .empty) >>= lastBy seen new) (· = false) from
    fun h => Bool.noConfusion (ends_then (g := g) (p := sample Stock.key) e true h)
  intro s
  refine next (σ := (s, State.empty, .empty)) (E := fun y => y.2.blocks = [])
    (support_fixed g (leaves_ite (fun _ _ => rfl) fun _ => rfl)) fun y h => ?_
  refine next (E := fun y => y.2.blocks = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ => h, h])) fun y h => ?_
  refine next (E := fun y => y.2.blocks = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ _ => h, h])) fun y h => ?_
  refine next (E := fun z => Stuck (· = .made) z.2) (support_fixed g (leaves_ite (fun _ _ _ b hb j => ?_) fun _ b hb => ?_)) fun y h => ?_
  · rw [h, List.nil_append, List.mem_singleton] at hb; subst hb; rfl
  · rw [h] at hb; cases hb
  refine next (E := fun z => Stuck (· = .made) z.2 ∨ ∃ x ∈ z.2.key, ([], muAt (fun x => g (.hash x)) x.1 []) ∈ z.2.log) (by
    simp only [answer]
    split
    swap; · exact ends_pure (.inl h)
    split_ifs
    swap; · exact ends_pure (.inl h)
    refine ends_bind (P := (· = muAt (fun x => g (.hash x)) _ [])) (fun b hb => ?_) fun mu e => ends_then fun _ =>
      ends_pure (.inr ⟨_, ‹_›, List.mem_cons.2 (.inl (congrArg (fun m => (([] : Bytes), m)) e.symm))⟩)
    rw [fixed_digest (H := fun x => g (.hash x)) fun _ => rfl, fixed_mu] at hb; exact (PMF.mem_support_pure_iff ..).1 hb) fun y h => ?_
  change Four.Ends g ((asking _ >>= _).serve (Late.host _) (s, y.2, Book.note _ _ _ _) >>= _) _
  generalize Book.note _ _ _ _ = B
  rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine ends_then fun p => next (E := fun z => z.1.isSome → (∃ x ∈ z.2.key, ([], muAt (fun x => g (.hash x)) x.1 []) ∈ z.2.log) ∧
    ¬ Stuck (fun s => ∀ p c v, s ≠ .tested p c v) z.2) (ends_pure ?_) fun y h => ?_
  · split
    · exact fun _ => ⟨h.resolve_left (fun c => by have := c.get ‹_›; cases this), fun c => c.get (get_set ‹_› _) _ _ _ rfl⟩
    · nofun
  intro b hb
  change b ∈ (fixed g (wins (call <| Oracle.hash ·) new ⟨if y.1.isSome then _ else none, []⟩ _)).support at hb
  rw [fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_false] at hb
  · exact (PMF.mem_support_pure_iff ..).1 hb
  · rintro ⟨x, hx, ⟨f, hf, -, fresh⟩ | ⟨_, e, -⟩⟩
    swap; · cases e
    obtain ⟨c, rfl⟩ := Option.ite_none_right_eq_some.1 hf |>.imp_right Option.some.inj
    obtain ⟨⟨x', hx', m⟩, ns⟩ := h c
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    rw [show seen y.2 _ = y.2.log from if_neg ns] at fresh
    cases new <;> exact fresh (List.mem_map_of_mem m)
attribute [local irreducible] pick digest in
/-- Under the wrong rule the same caller never wins, so it tells the two games apart. -/
theorem all_closes (k) : (gameBy all ⟨0, 1, 2⟩ .message).chance (twice k) = 0 := by
  rw [gameBy, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  suffices e : ∀ s, Four.Ends g ((twice k ()).serve (Late.host ⟨0, 1, 2⟩) (s, State.empty, .empty) >>= lastBy all .message) (· = false) from
    fun h => Bool.noConfusion (ends_then (g := g) (p := sample Stock.key) e true h)
  intro s
  have lose (σ : State) : Four.Ends g (wins (call <| Oracle.hash ·) .message ⟨none, []⟩ σ) (· = false) := fun b hb => by
    rw [fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_false] at hb
    · exact (PMF.mem_support_pure_iff ..).1 hb
    · rintro ⟨_, -, ⟨_, h, -⟩ | ⟨_, h, -⟩⟩ <;> cases h
  refine next (σ := (s, State.empty, .empty)) (E := fun y => y.2.blocks = [] ∧ y.2.log = [])
    (support_fixed g (leaves_ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩)) fun y h => ?_
  refine next (E := fun y => y.2.blocks = [] ∧ y.2.log = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ => h, h])) fun y h => ?_
  refine next (E := fun y => y.2.blocks = [] ∧ y.2.log = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ _ => h, h])) fun y h => ?_
  refine next (E := fun z => z.2.log = [] ∧ (z.2.blocks = [] ∨ z.2.key.isSome ∧ ∀ j, ∃ τ, z.2.attempt (0, k) j = some τ ∧ τ.stage = .made))
    (support_fixed g (leaves_ite (fun c _ _ => ⟨h.2, .inr ⟨c.1, fun j => ⟨_, by simp [State.attempt, h.1]; rfl, rfl⟩⟩⟩)
      fun _ => ⟨h.2, .inl h.1⟩)) fun y h => ?_
  obtain ⟨hl, hb | ⟨hk, ha⟩⟩ := h
  · have n {σ : State} (h : σ.blocks = []) (j) : σ.attempt (0, k) j = none := by simp [State.attempt, h]
    refine next (E := fun z => z.2.blocks = []) (by
      simp only [answer, n hb]; split <;> first | exact ends_pure hb | contradiction | simp_all) fun y hb => ?_
    refine next (E := fun z => z.2.blocks = []) (by
      simp only [answer, n hb]; split <;> first | exact ends_pure hb | contradiction | simp_all) fun y hb => ?_
    change Four.Ends g ((asking _ >>= _).serve (Late.host _) (s, y.2, _) >>= _) _
    rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
    refine ends_then fun p => next (E := fun z => z.2.blocks = []) (by simp only [answer, n hb]; exact ends_pure hb) fun y hb => ?_
    refine next (E := fun z => z.1 = none) (by simp only [answer, n hb]; exact ends_pure rfl) fun y h => ?_
    obtain ⟨r, σ⟩ := y
    obtain rfl : r = none := h
    exact lose _
  obtain ⟨⟨pk, t⟩, hk⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨⟨x, E, r, a, e, w, st⟩, at0, rfl⟩ := ha 0
  obtain ⟨⟨x', E', r', a', e', w', st'⟩, at1, rfl⟩ := ha 1
  refine next (E := fun z => z.2.key = some (pk, t) ∧ z.2.log.length = 1 ∧ z.2.attempt (0, k) 1 = some ⟨x', E', r', a', e', w', .made⟩ ∧
      ∀ B : Book, (B.note z.2.log.head? (.commit (0, k) 0 [] 0 0) z.1).opened ((0, k), 0) ≠ none) (by
    simp only [answer, hk, at0, hl, List.length_nil, Nat.zero_lt_two, if_true]
    exact ends_then fun mu => ends_then fun p => ends_pure ⟨hk, rfl, (get_other (σ := y.2) (by decide) _).trans at1, fun B => by
      simp [Book.note]⟩) fun y h => ?_
  obtain ⟨hk, hl, at1, op⟩ := h
  replace op := op .empty
  change Four.Ends g ((Prog.ask _ _ : Prog Call Call.Reply Output).serve (Late.host _) (s, y.2, Book.note .empty _ _ _) >>= _) _
  generalize Book.note .empty _ _ _ = B at op ⊢
  refine next (E := fun z => [0] ∈ z.2.log.map Prod.fst ∧
      (B.note z.2.log.head? (.commit (0, k) 1 [0] 0 0) z.1).opened ((0, k), 0) ≠ none) (by
    simp only [answer, hk, at1, hl, Nat.one_lt_two, if_true]
    exact ends_then fun mu => ends_then fun p => ends_pure ⟨by simp, by
      simp only [Book.note]; rw [update_of_ne (by simp)]; exact op⟩) fun y h => ?_
  obtain ⟨hl, op⟩ := h
  change Four.Ends g ((asking _ >>= _).serve (Late.host _) (s, y.2, Book.note B _ _ _) >>= _) _
  generalize Book.note B _ _ _ = B at op ⊢
  rw [Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine ends_then fun p => next (E := fun z => [0] ∈ z.2.log.map Prod.fst) (ends_pure (by split <;> exact hl)) fun y hl => ?_
  refine next (E := fun z => [0] ∈ z.2.log.map Prod.fst) (ends_pure (by split; split_ifs; all_goals exact hl)) fun y hl => ?_
  obtain ⟨r, σ⟩ := y
  rcases r with _ | _ | z
  · exact lose _
  · exact lose _
  intro b hb
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 op
  change b ∈ (fixed g (wins (call <| Oracle.hash ·) .message ⟨some ([0], _), []⟩
    { σ with log := all σ { B with released := (B.opened ((0, k), 0)).toList ++ B.released } })).support at hb
  rw [hm, fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_false] at hb
  · exact (PMF.mem_support_pure_iff ..).1 hb
  · rintro ⟨x, hx, ⟨f, ⟨⟩, -, fresh⟩ | ⟨_, e, -⟩⟩
    · exact fresh hl
    · cases e
theorem leaves : Witness.Leaves := fun k new => ⟨leaves_open k new, seen_closes k new⟩
theorem own : Own := fun k => ⟨stays_open k, all_closes k⟩
open Acceptance Finset in
theorem admits_at {n : ℕ} (h1 : 1341888974713 ≤ n) (h2 : n < 10687737810809) :
    Accepts Row.small ((10687737810808 : ℕ) : Fp) (((10687737810808 : ℕ) : Fp) - (n : Fp)) := by
  have c (a b : ℕ) (h : b ≤ a) (h' : a < 16476570255361) : ((a : Fp) - (b : Fp)).val = a - b := by
    rw [← Nat.cast_sub h, ZMod.val_natCast_of_lt (by unfold P; omega)]
  unfold Accepts Admitted
  dsimp only
  rw [c _ n (by omega) (by omega)]
  have m : min (2 ^ 37 * ((10687737810808 - n) / 2 ^ 37) + 2 ^ 37) P = 2 ^ 37 * ((10687737810808 - n) / 2 ^ 37) + 2 ^ 37 :=
    min_eq_left (by unfold P; omega)
  rw [m, c _ _ (by omega) (by omega), c _ _ (by omega) (by omega)]
  simp only [Row.small]
  omega
open Acceptance Finset in
theorem tight : Tight := fun h => by
  have a := h ((10687737810808 : ℕ) : Fp)
  have s := (geometric 1341888974713 10687737810809 (by norm_num)).trans (sum_cast_le (Ico 1341888974713 10687737810809)
    (univ.filter fun y : Fp => Accepts Row.small ((10687737810808 : ℕ) : Fp) (((10687737810808 : ℕ) : Fp) - y))
    (fun n => Real.exp (-(n : ℝ) / scale)) (fun _ => (Real.exp_pos _).le)
    (fun n hn => (mem_Ico.1 hn).2.trans (by unfold P; norm_num))
    fun n hn => mem_filter.2 ⟨mem_univ _, admits_at (mem_Ico.1 hn).1 (mem_Ico.1 hn).2⟩)
  have l : 0.6228 ≤ Real.exp (-((1341888974713 : ℕ) : ℝ) / scale) := by
    refine (exp_neg_ge (y := 0.47341) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)).trans (Real.exp_le_exp.2 ?_)
    rw [scale_eq]; norm_num
  have u : Real.exp (-((10687737810809 : ℕ) : ℝ) / scale) ≤ 0.02306 := by
    rw [neg_div]
    refine exp_neg_le (y := 3.7704) (by norm_num) ?_ (by simp only [sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    rw [scale_eq]; norm_num
  have d := density_ge
  have d0 : 0 < density := (mul_pos_iff_of_pos_left scale_pos).1 (lt_of_lt_of_le (by norm_num) d)
  have e : density * (scale * (0.6228 - 0.02306)) ≤ 0.605 :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (sub_le_sub l u) scale_pos.le).trans s) d0.le).trans a
  nlinarith
end Moulin.IdealSigner.Released.Witness
