import MoulinTracked.Signer.Witness.Statement
import MoulinTracked.Signer.Proof.Lattices
import Moulin.IdealSigner.Witness.Proof
/-! # Proofs of the witnesses -/
noncomputable section
namespace MoulinTracked.Signer.Witness
open Common Moulin Classical Function
open Moulin.Witness (key challenge)
open IdealSigner (Oracle Caps Attempt Output wide)
open IdealSigner.Witness (lazy_mem table mem_bind mem_draw here pick_full opened kept valid key_mem pub)
open Common.Hop (chance_on calls_add calls_via)
attribute [local irreducible] ranked offsetBy
variable [K : Kit]

theorem step {C x σ} {k : x.Reply → Prog Call Call.Reply Output} {l : Output × Pair × State → Prog Oracle Oracle.Answer Bool}
    (r : x.Reply × State) (h : r ∈ (fixed table (answer C key x σ)).support)
    (h' : true ∈ (fixed table ((k r.1).serve (host C) (key, r.2) >>= l)).support) :
    true ∈ (fixed table ((Prog.ask x k).serve (host C) (key, σ) >>= l)).support := by
  change true ∈ (fixed table ((host C x (key, σ) >>= fun y => (k y.1).serve (host C) y.2) >>= l)).support
  rw [LawfulMonad.bind_assoc, host, bind_map_left]
  exact mem_bind r h h'
theorem get_set {σ : State} {no j τ} (h : σ.attempt no j = some τ) (τ') : (σ.setAttempt no j τ').attempt no j = some τ' := by
  obtain ⟨r, p, k, l, g, d⟩ := σ
  simp only [State.attempt, State.setAttempt] at h ⊢
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases e : b.1 = no
    · simp [List.lookup, e]
    · have : (no == b.1) = false := by simpa using Ne.symm e
      simp only [List.map_cons, if_neg e, List.lookup, this] at h ⊢; exact ih h
theorem asking_serve {β : Type} (C) (p : Prog Oracle Oracle.Answer β) (σ) : (asking p).serve (host C) σ = (·, σ) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
abbrev made : State := ⟨[(0, ⟨0, some 0, false⟩)], true, some pub, [], [], []⟩
theorem keyed {C : Caps} {new} (χ : PMF Pair) (hχ : key ∈ χ.support) {k : Option LateSeed → Option ((Bool × Bool) × Vec 6 Fp) → Prog Call Call.Reply Output}
    (h : true ∈ (fixed table ((k (some 0) (some (testBits key, opened))).serve (host C) (key, made) >>= fun r =>
      wins (call <| Oracle.hash ·) new r.1 r.2.2)).support) :
    0 < (Game.on Oracle.law ((fun s => ((), s, State.empty)) <$> sample χ) (host C) fun o σ => wins (call <| Oracle.hash ·) new o σ.2).chance
      fun _ => .ask (.mask 0 0) fun _ => .ask (.seed 0) fun sd => .ask .publish (k sd) := by
  rw [chance_on]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ table
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ h => by cases h) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨m, hm⟩ := (wide (5 * 256)).support_nonempty
  refine mem_draw key hχ (step (_, ⟨[(0, ⟨0, none, false⟩)], false, none, [], [], []⟩)
    (by rw [answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact mem_draw m hm (here _)) ?_)
  refine step (_, ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], [], []⟩) (mem_draw 0 (PMF.mem_support_uniformOfFintype _) (here _)) ?_
  refine step (some (testBits key, opened), made) (mem_draw (fun _ => 1) (PMF.mem_support_uniformOfFintype _) ?_) h
  simp only [table, show maskedImage 0 key (fun _ => 1) = opened from rfl, if_pos kept]; exact here _
theorem calls_asking (c : Call → Bool) (n : ℕ) (h : ∀ z, (c (.oracle z)).toNat ≤ n) (rho t w) : Law.Calls c (asking (picking rho t w)) (n * 35) := by
  have one (y) : Law.Calls (fun _ => true) (call (Oracle.hash y) : Prog Oracle Oracle.Answer Out) 1 := Hop.calls_one _
  refine calls_via (c := fun _ => true) (calls_add (n := 1) (m := 34) (Hop.calls_one _) fun _ => calls_add (n := 2) (m := 32)
    (Moulin.Proof.Chain.calls_digest one ..) fun _ => ?_) fun z => ⟨(h z).trans (by simp), fun _ => trivial⟩
  rw [IdealSigner.pick_eq _ .c32]; exact Shared.Gauss.Core.calls_map _ (Moulin.Proof.Chain.calls_steer one ..)
theorem picking_full (t w) : some ⟨ranked 0 (rounded w 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩ ∈
    (fixed table (picking (LateSeed.rho 0) t w)).support :=
  mem_bind (0 : Mat) (here _) (mem_bind (take 64 Moulin.Witness.answer) (here _)
    ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl))
attribute [local irreducible] asking picking challenge
def coinAt (n : ℕ) : Coin := (fun l => if l.val = n then 0 else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
def Plain : Prop := (noise (coinAt 12) = 0 ∧ noise (coinAt 10) = 2 ^ 41 ∧ noise (coinAt 11) = 2 ^ 43) ∧ K.lo + 2 ^ 37 ≤ 2 ^ 41 ∧ 10 ^ 13 ≤ K.hi
theorem accepts_at (h : Plain) {y : ℕ} (h1 : 2 ^ 41 ≤ y) (h2 : y < 10 ^ 13) : Accepts row y 0 := by
  have lo := h.2.1; have hi := h.2.2
  have v (a : ℕ) (ha : a ≤ y) : ((y : Fp) - a).val = y - a := by
    rw [← Nat.cast_sub ha, ZMod.val_natCast, Nat.mod_eq_of_lt (by simp only [Moulin.P]; omega)]
  have e : min (2 ^ 37 * 0 + 2 ^ 37) Moulin.P - 1 = 2 ^ 37 - 1 := by decide +kernel
  simp only [Accepts, Admitted, ZMod.val_zero, Nat.zero_div, e, v _ (show 2 ^ 37 - 1 ≤ y by omega), v _ (show 2 ^ 37 * 0 ≤ y by omega)]
  show K.lo ≤ _ ∧ _ ∧ _ < K.hi
  omega
theorem passing (h : Plain) (F : Fp) : ∃ u : Coin, Accepts row (F + noise u) 0 := by
  obtain ⟨a, b, c⟩ := h.1
  have lt : F.val < 16476570255361 := ZMod.val_lt F
  rw [← ZMod.natCast_zmod_val F]
  generalize F.val = n at lt
  by_cases x : n < 2 ^ 41
  · exact ⟨coinAt 10, by rw [b, ← Nat.cast_add]; exact accepts_at h (by omega) (by omega)⟩
  by_cases y : n < 10 ^ 13
  · exact ⟨coinAt 12, by rw [a, ← Nat.cast_add]; exact accepts_at h (by omega) (by omega)⟩
  refine ⟨coinAt 11, ?_⟩
  have : ((n + 2 ^ 43 : ℕ) : Fp) = (n + 2 ^ 43 - 16476570255361 : ℕ) := by
    rw [Nat.cast_sub (by omega), show ((16476570255361 : ℕ) : Fp) = 0 from ZMod.natCast_self _, sub_zero]
  rw [c, ← Nat.cast_add, this]; exact accepts_at h (by omega) (by omega)
theorem plays (plain : Plain) : Plays := fun j => by
  refine ⟨fun _ => ?_, fun _ => ?_, key_mem, (fun h => ⟨(keyed (.pure key) ((PMF.mem_support_pure_iff ..).2 rfl) h).trans_eq (by
    rw [started, chance_on, chance_on]; exact congrArg (fun p : PMF Bool => (p true).toReal) (PMF.pure_bind ..)), keyed _ key_mem h⟩) ?_⟩
  · iterate 6 refine ⟨Nat.zero_le _, fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 35
    exact calls_add (n := 1 * 35) (m := 0) (calls_asking _ 1 (fun _ => le_rfl) _ _ _) fun _ =>
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · iterate 6 refine ⟨by simp [Call.isOracle], fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 2
    exact calls_add (n := 0 * 35) (m := 2) (calls_asking _ 0 (fun _ => le_rfl) _ _ _) fun _ =>
      ⟨by simp [Call.isOracle], fun _ => ⟨by simp [Call.isOracle], fun _ => trivial⟩⟩
  obtain ⟨d, hd⟩ := (each K.m fun _ => dither K.d₁ K.d₂).support_nonempty
  obtain ⟨a⟩ := K.nePub; obtain ⟨β⟩ := K.neSec
  obtain ⟨u, hu⟩ := passing plain (linearForm challenge.1 (cross row (K.source.nonce a β j) key) (gram row key) : ℤ)
  let τ (i : Slot) := Attempt.make K.size (K.source.nonce a β i) (noise u) 0 0 (d i)
  let σ₀ : State := { made with drawn := [(0, a)] }
  let σ : State := { σ₀ with blocks := [(0, τ)] }
  have g0 : σ.attempt 0 j = some (τ j) := rfl
  let w := (0 : Mat).app (τ j).y.1 + (τ j).y.2
  let p : Pick := ⟨ranked 0 (rounded w 0 0) 0, take 48 Moulin.Witness.answer, challenge.1⟩
  let σ₁ : State := { σ.setAttempt 0 j { τ j with stage := .opened (some p) } with log := [([], take 64 Moulin.Witness.answer)] }
  have g1 : σ₁.attempt 0 j = some { τ j with stage := .opened (some p) } := get_set g0 _
  let v : Fp := (linearForm p.c (cross row (τ j).x key) (gram row key) : ℤ) + (τ j).E + (τ j).r
  let σ₂ := σ₁.setAttempt 0 j { τ j with stage := .tested (some p) p.c v }
  have g2 : σ₂.attempt 0 j = some { τ j with stage := .tested (some p) p.c v } := get_set g1 _
  refine step (some a, σ₀) (by
    rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]; exact mem_draw a (PMF.mem_support_uniformOfFintype _) (here _)) ?_
  refine step (_, σ) (by
    rw [answer, show σ₀.drawn.lookup 0 = some a from rfl]; dsimp only
    rw [if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
    exact mem_draw (β, fun _ => (u, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
  refine step (some w, σ₁) (by
    rw [answer, g0]
    exact mem_bind (take 64 Moulin.Witness.answer) (here _) (mem_bind (some p)
      ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
  change true ∈ (fixed table ((asking (picking (LateSeed.rho 0) (reduceQ opened) w) >>= _).serve (host _) (key, σ₁) >>= _)).support
  rw [Moulin.Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine mem_bind (some p) (picking_full _ _) ?_
  refine step (some v, σ₂) (by rw [answer, g1]; exact here _) ?_
  refine step (some (some ((τ j).y.1 + scale p.c (modq key.1))), σ₂.setAttempt 0 j { τ j with stage := .spent }) (by
    have : Accepts row v (τ j).r := by
      show Accepts row (_ + _ + 0) 0
      rw [add_zero]; exact hu
    rw [answer, g2]; dsimp only; rw [if_pos rfl, if_pos this]
    exact here _) ?_
  change true ∈ (fixed table (wins (call <| Oracle.hash ·) .message ⟨none, if true = true ∧ ∑ i, challenge.1 i ^ 2 = 49 then [key] else []⟩
    (σ₂.setAttempt 0 j { τ j with stage := .spent }))).support
  rw [if_pos ⟨rfl, Moulin.Witness.challenge_weight⟩, fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  · exact ⟨pub, rfl, .inr ⟨key, List.mem_singleton_self _, valid⟩⟩
omit K in
theorem signs : Signs := ⟨@plays lines18 (by unfold Plain; decide +kernel), @plays lines35 (by unfold Plain; decide +kernel),
  fun k => @plays (four k) (by cases k <;> (unfold Plain; decide +kernel))⟩
omit K in
theorem undrawn : Undrawn := fun C s no σ => ⟨fun h a => by rw [answer, h], fun h => by rw [answer, if_neg fun d => h d.2.1]⟩
end MoulinTracked.Signer.Witness
