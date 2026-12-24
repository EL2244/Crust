import Refine.Nunatak.Witness.JoinedSignedRun
import Nunatak.Whole.Proof.Natural
/-!
# The game with signed replies can be played, won and lost

The follower of Witness/JoinedBound now carries the signed replies of round 1. If ML-KEM never fails, which is not expected of stock
ML-KEM, and each signer answers with a signature that verifies, which is shown for toys alone, it reaches the hand-over on a pair that counts, with nothing forged.
With no bound on its work it then wins if some pair passes the verifier, and with no signature it does not win. Under a verifier
that accepts every signature, an adversary holds back round 1 of party 0, gives party 2 the reply that party 0 would send, and
checked passes on it. Under a verifier that refuses every signature nothing is forged. The game ends at the forged reply, so no
control shows a key taken after it. Two keys that are drawn alike can be equal, so the wins come as often as the list of keys is
distinct and short. No batch and no signing of the threshold key is played here.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Signed.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function MeasureTheory
open _root_.Nunatak.Engine.Keygen (Str32 PState third)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme shut Valid two)
open _root_.Nunatak.Whole.Bound renaming pairAt → runOf
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Joined.Witness (Passes keyAt the_key)
open Refine.Nunatak.Joined.Bound.Witness (crossRun cross_calls run_pair Ready)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (the)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} {Γ : Scheme} (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- The stages that follow key generation between party c + 1 of run a and party c + 2 of run b, carry the signed replies, name that
pair, and give an output for the key with no further call. -/
def follower (a b : Fin 2) (out : Key → Output) : Stages B Γ where
  σ := Unit
  first := (fun _ => (Nat.pair a b, ())) <$> (crossRun c ρ n cs (Nat.pair a b)).serve (carry c) fun _ => none
  rest _ key _ := pure (out key)
/-- Passes the deliveries on with no signed bytes, and keeps the digest in the last reply. It holds back round 1 of party 0 (the
round stands in the last place of the call), and answers with the head that party 0 would send. -/
def holding : (m : Bound.Run B) → Bytes → Prog (Run B Γ) Run.Reply (m.Reply × Bytes)
  | .start ρ, d => (·, d) <$> call (R := Run.Reply) (.start ρ)
  | .deliver k i z r, d => if r = some 1 ∧ i = 0 then pure (some (headOf 0 d), d) else
      (fun o : Option (Bytes × Option Γ.Sig) => (o.map (·.1), (((o.map (·.1)).getD []).drop 21).take 64)) <$>
        call (R := Run.Reply) (.deliver k i z none)
  | .oracle z, d => (·, d) <$> call (R := Run.Reply) (.oracle z)
  | .opens k i, d => (·, d) <$> call (R := Run.Reply) (.opens k i)
/-- In party 1's place: one run, rounds 0 and 1 through holding, and then round 2 of party 2 on that head with the signature σ. -/
def planter (σ : Γ.Sig) : Stages B Γ where
  σ := Unit
  first := do
    call (R := Run.Reply) (.start ρ)
    let (last, d) ← (bears (fun r i x _ => call (R := Bound.Run.Reply) (.deliver 0 i x (some r)))
      (thinks cs fun z => call (R := Bound.Run.Reply) (.oracle z)) 1 ρ 2 0 (.init 1 ρ n) [[], [], []] []).serve holding []
    let _ ← call (R := Run.Reply) (.deliver 0 2 last (some (headOf 0 d, σ)))
    pure (0, ())
  rest _ _ _ := pure ⟨.new U8, .new U8⟩
/-- The verifier draws nothing, and under each pair of keys the signer answers with a signature that verifies. -/
def Sound (Γ : Scheme) : Prop := (∀ pk m σ, NoDraw (Γ.verify pk m σ)) ∧ Leaves Signs Γ.keygen
/-- The chance that the keys of the list are distinct, short and nonempty. -/
def listed (enc : Γ.PK → alloc.vec.Vec U8) (own : alloc.vec.Vec U8) : ℝ :=
  world.Pr ((fun ks => Keyed (identity c (fun i => (ks i).1) enc own)) <$> pairsOf Γ c)
/-- A toy with a key of one bit. A signature is the message, and the verifier tests it if strict holds and else accepts. -/
def toy (strict : Bool) : Scheme :=
  ⟨Bool, Unit, Bytes, (·, ()) <$> sample (unif Bool), fun _ m => pure (some m), fun _ m σ => pure (strict → σ = m)⟩
/-- **The premises hold together**: those on the outside calls, those on the scheme and the keys at both toys, the one on the
verifier at ML-DSA-65 on fixed hashes, and those on the counts for each follower. -/
def Met : Prop := (∃ (B : Keygen.Hashes) (_ : Linked.Outside B) (D : Whole.Outside) (e : _) (K : _) (kg : _),
    Reads (B := B) D e e K kg ∧ Correct B) ∧
  (∀ strict c, Sound (toy strict) ∧ ∃ enc own, 0 < listed (Γ := toy strict) c enc own) ∧
  (toy true).verify true [0] [] = pure False ∧ (∀ pk m σ, (toy false).verify pk m σ = pure True) ∧
  (∀ H X P pk m σ, NoDraw (((World.plain H X).mldsa false Stock.key P 55).verify pk m σ)) ∧
  ∀ (B : Keygen.Hashes) (Γ : Scheme) c ρ n cs a b out, let A : Stages B Γ := follower c ρ n cs a b out
    A.Short ∧ A.Makes 2 2 20 2240 0 0 0 20 ∧ ∀ x key, Carries (A.rest x key true) 0
/-- **The follower reaches the hand-over on a pair that counts**, of one run or of two, with nothing forged, on every draw. -/
def Follows : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) T (c : Party) (keys : Identity)
  (ks : Party → Γ.PK × Γ.SK) ρ n cs (a b : Fin 2) out, Game.Points B T.1 → Takes B → Correct B → Keyed keys →
  (∀ pk m σ, NoDraw (Γ.verify pk m σ)) → (∀ i ≠ c, Signs (ks i)) →
  Leaves (fun r => r.1.1 = Nat.pair a b ∧ r.2.forged = none ∧ r.2.w.broke = false ∧
      Nunatak.Whole.Bound.Wins c (Nat.pair a b, True) (r.2.w.runs.map (·.note)) ∧
      ∃ u ∈ kept r.2.w.plain a (c + 1), ∃ v ∈ kept r.2.w.plain b (c + 2), ∃ K, OneKey c u v K)
    (((follower c ρ n cs a b out).first.serve (runs C T c (fun i => (ks i).1) keys fun _ _ => False)
      ⟨⟨[], false⟩, [], none⟩).via fun y => Γ.sign (ks y.1).2 y.2)
/-- **The game can be won with no forged reply**, in both forms, if some pair passes under each key that the records give. -/
def Sure : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) (D : Whole.Outside) (c : Party) enc own ρ n cs
  (a b : Fin 2) (strong : Bool), Takes B → Correct B → Sound Γ →
  (∀ S, ∃ o, Passes ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s) o) →
  let A : Adversary B Γ := fun _ => (own, follower c ρ n cs a b fun key => (the (Passes key)).getD ⟨.new U8, .new U8⟩)
  listed c enc own ≤ chance C D c enc {Nat.pair a b} strong A ∧
    ∀ T, Game.Points B T.1 → Leaves (·.2.2.forged = none) (game C D T c enc {Nat.pair a b} strong A)
/-- **An honest run is no win.** -/
def Loses : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) (D : Whole.Outside) T (c : Party) enc own ρ n cs
  (a b : Fin 2) (strong : Bool), Game.Points B T.1 → Takes B → Correct B → Sound Γ →
  Leaves (fun r => ¬ (r.1 ∨ r.2.2.forged.isSome))
    (game (Γ := Γ) C D T c enc Set.univ strong fun _ => (own, follower c ρ n cs a b fun _ => ⟨.new U8, .new U8⟩))
/-- **Under a verifier that accepts every signature, checked passes on a reply that no run sent**, on each draw with a distinct and
short list of keys, and the game is won as often. -/
def Planted : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) (D : Whole.Outside) enc own J strong ρ n cs
  (σ : Γ.Sig), Takes B → Correct B → (∀ pk m σ, Γ.verify pk m σ = pure True) →
  let A : Adversary B Γ := fun _ => (own, planter ρ n cs σ)
  listed 1 enc own ≤ chance C D 1 enc J strong A ∧ ∀ T, Game.Points B T.1 →
    Leaves (fun r => Keyed r.2.1 → (∃ y, r.2.2.forged = some (0, y, σ)) ∧ ∀ t ∈ r.2.2.w.runs, t.sent 1 0 = none)
      (game C D T 1 enc J strong A)
/-- **Under a verifier that refuses every signature, nothing is forged**, whatever the adversary. -/
def Refused : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) (D : Whole.Outside) T c enc J strong
  (A : Adversary B Γ), Game.Points B T.1 → (∀ pk m σ, Γ.verify pk m σ = pure False) →
  Leaves (·.2.2.forged = none) (game C D T c enc J strong A)

variable {c ρ n cs} {C : Linked.Outside B} {D : Whole.Outside} {T : Game.Tables B × Whole.Tables} {keys : Identity}
  {enc : Γ.PK → alloc.vec.Vec U8} {own : alloc.vec.Vec U8}
theorem odds_le {α β : Type} {E : α → Prop} {E' : β → Prop} (p : world.Prog α) {f : α → world.Prog β} (h : ∀ a, E a → Leaves E' (f a)) :
    Code.odds (E <$> p) ≤ Code.odds (E' <$> (p >>= f)) := by
  induction p with
  | ret a =>
    by_cases e : E a
    · exact (PMF.coe_le_one _ _).trans (Code.odds_of_leaves (h a e)).ge
    · exact (Code.odds_of_never (p := .ret a) e).le.trans zero_le
  | draw l k ih =>
    refine (Code.odds_draw ..).le.trans (le_trans ?_ (Code.odds_draw E' l fun x => k x >>= f).ge)
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | ask x => exact x.elim
theorem odds_and {α : Type} {E G : α → Prop} {p : world.Prog α} (h : Leaves G p) :
    Code.odds (E <$> p) ≤ Code.odds ((fun a => G a ∧ E a) <$> p) := by
  induction p with
  | ret a => rw [Code.odds_ret, Code.odds_ret, eq_true (show G a from h), true_and]
  | draw l k ih =>
    rw [Code.odds_draw, Code.odds_draw]
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x (h x)) _
  | ask x => exact x.elim
theorem le_above {f : Game.Tables B × Whole.Tables → world.Prog Prop} {x : ENNReal} (h : ∀ T, Game.Points B T.1 → x ≤ Code.odds (f T)) :
    x.toReal ≤ above fun T => world.Pr (f T) := by
  have le (T) : ENNReal.ofReal (world.Pr (f T)) ≤ 1 := (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)
  have one := iInf_le_of_le (f := fun u : Game.Tables B × Whole.Tables → ENNReal => ⨅ (_ : Measurable u)
    (_ : ∀ T, .ofReal (world.Pr (f T)) ≤ u T), ∫⁻ T, u T ∂tables B) (a := 1) (fun _ => 1)
    (iInf_le_of_le measurable_const (iInf_le_of_le le (by simp)))
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top one) (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_)
  refine le_trans (by simp) (lintegral_mono_ae (μ := tables B) (f := fun _ => x) ?_)
  exact (Measure.quasiMeasurePreserving_fst.ae (Game.points (B := B))).mono fun T p =>
    ((h T p).trans (Env.ofReal_pr _ _).ge).trans (hu T)
theorem keys_sign (h : Leaves Signs Γ.keygen) : Leaves (fun ks => ∀ i, Signs (ks i)) (pairsOf Γ c) := by
  refine Code.leaves_bind (Whole.leaves_via h _) fun a ha => Code.leaves_bind (Whole.leaves_via h _) fun b hb i => ?_
  unfold two
  split
  exacts [ha, hb]
/-- The game on one draw of the keys, from the game on a distinct and short list. -/
theorem on_keys {J strong} {S : Stages B Γ} {ks : Party → Γ.PK × Γ.SK} {E : Prop × Identity × State B Γ → Prop}
    (no : ¬ Keyed (identity c (fun i => (ks i).1) enc own) → E (False, identity c (fun i => (ks i).1) enc own, ⟨⟨[], false⟩, [], none⟩))
    (yes : Keyed (identity c (fun i => (ks i).1) enc own) → Leaves (fun r => E (r.1, identity c (fun i => (ks i).1) enc own, r.2))
      ((play C D T c (fun i => (ks i).1) (identity c (fun i => (ks i).1) enc own) J strong S).via (signer ks))) :
    Leaves E ((onKeys C D T c (fun i => (ks i).1) enc J strong fun _ => (own, S)).via (signer ks)) := by
  unfold onKeys
  dsimp only
  split
  · rw [via_map]; exact Code.leaves_map (yes ‹_›)
  · exact no ‹_›

theorem met : Met := by
  obtain ⟨B, C, keys, D, e, K, kg, -, -, k, -, R⟩ := publicMet
  refine ⟨⟨B, C, D, e, K, kg, R, k⟩, fun strict c => ⟨⟨fun _ _ _ => trivial, fun _ m => ⟨m, rfl, fun _ => rfl⟩⟩, ?_⟩,
    congrArg Prog.ret (eq_false fun h => nomatch h rfl), fun _ _ _ => congrArg Prog.ret (eq_true nofun),
    fun H X P pk m σ => (congrArg NoDraw (Nunatak.Whole.accepts_pure H _ m σ)).mpr trivial,
    fun B Γ c ρ n cs a b out => ⟨fun _ _ _ => trivial, ?_, fun _ _ => trivial⟩⟩
  · let key (b : U8) : alloc.vec.Vec U8 := .from [b] (by simp; scalar_tac)
    refine ⟨fun b : Bool => if b then key 1#u8 else key 0#u8, key 2#u8, ENNReal.toReal_pos (ne_of_gt ?_) (PMF.apply_ne_top _ _)⟩
    have good : Keyed (identity (Γ := toy strict) c (fun i => (two c (true, ()) (false, ()) i).1)
        (fun b : Bool => if b then key 1#u8 else key 0#u8) (key 2#u8)) := by
      have e : identityKeys (identity (Γ := toy strict) c (fun i => (two c (true, ()) (false, ()) i).1)
          (fun b : Bool => if b then key 1#u8 else key 0#u8) (key 2#u8)) =
          fun p => [if p = c then 2 else if p = c + 1 then 1 else 0] := funext fun p => by
        rcases Honest.three_cases p with rfl | rfl | rfl <;> rcases Honest.three_cases c with rfl | rfl | rfl <;> rfl
      unfold Linked.Keyed Distinct
      rw [e]
      exact ⟨⟨fun _ => nofun, by clear * -; revert c; decide⟩, fun _ => by simp⟩
    have pos (b : Bool) : unif Bool b ≠ 0 := PMF.mem_support_uniformOfFintype _
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero (pos true) (mul_ne_zero (pos false) one_ne_zero)))
      (Bound.Witness.one_draw (unif Bool) (fun a => sample (unif Bool) >>= fun b => pure (Keyed (identity (Γ := toy strict) c
        (fun i => (two c (a, ()) (b, ()) i).1) (fun b : Bool => if b then key 1#u8 else key 0#u8) (key 2#u8)))) true
        (Bound.Witness.one_draw _ _ false (Code.odds_of_leaves (E := id) (p := pure _) good).ge))
  have each {o : Run B Γ → Bool} {o' : Bound.Run B → Bool} (s : ∀ ρ, o (.start ρ) = o' (.start ρ))
      (d : ∀ k i z m r, o (.deliver k i z m) = o' (.deliver k i z r)) (q : ∀ z, o (.oracle z) = o' (.oracle z))
      (w : ∀ k i, o (.opens k i) = o' (.opens k i)) {m} (h : (crossRun c ρ n cs (Nat.pair a b)).Calls o' m) :
      (follower (Γ := Γ) c ρ n cs a b out).first.Calls o m := by
    refine Prog.Calls.map ((h.serve (k := 1) (fun x M => ?_) _).mono (one_mul _).le)
    rw [one_mul]
    cases x with
    | start ρ => exact s ρ ▸ .map (.call _)
    | deliver k i z r => exact d k i z _ r ▸ .map (.call _)
    | oracle z => exact q z ▸ .map (.call _)
    | opens k i => exact w k i ▸ .map (.call _)
  have all {o : Run B Γ ⊕ Whole.Move → Bool} {m} (key both)
      (h : (follower (Γ := Γ) c ρ n cs a b out).first.Calls (fun y => o (.inl y)) m) : Prog.Calls o (do
      let (_, x) ← (follower (Γ := Γ) c ρ n cs a b out).first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      (follower c ρ n cs a b out).rest x key both : Second B Γ Output) m := by
    refine .bind_le (a := 1 * m) (b := 0) (h.via fun y => ?_) (fun _ => trivial) (by omega)
    rw [one_mul]; exact Prog.Calls.call (o := o) _
  have st := cross_calls (c := c) (ρ := ρ) (n := n) (cs := cs) (o := (· matches .start _)) (s := 1) (d := 0) (a := 0) le_rfl
    (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (Nat.pair a b)
  have de := cross_calls (c := c) (ρ := ρ) (n := n) (cs := cs) (o := (· matches .deliver ..)) (s := 0) (d := 1) (a := 0) le_rfl
    (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (Nat.pair a b)
  have or := cross_calls (c := c) (ρ := ρ) (n := n) (cs := cs) (o := (· matches .oracle _)) (s := 0) (d := 0) (a := 1) le_rfl
    (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (Nat.pair a b)
  exact ⟨each (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) st, fun key both =>
    ⟨all key both (each (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) st),
      all key both (each (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) de),
      all key both (each (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) or),
      all key both (each (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) de)⟩,
    fun _ _ _ => ⟨trivial, trivial, trivial⟩⟩

variable (W : Words64) (P : Game.Points B T.1) (t : Takes B) (k : Correct B) (Y : Keyed keys) {ks : Party → Γ.PK × Γ.SK}
  (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (S : ∀ i ≠ c, Signs (ks i))
include W P t Y V in
theorem ready_after (a b : Fin 2) (out) : After (Serves c ρ n cs C T keys ks (runOf c (Nat.pair a b)))
    (fun r => r.1.1 = Nat.pair a b ∧ r.2.forged = none ∧ ∃ f x, Ready c ρ n cs C T (Nat.pair a b) f x r.2.w)
    (((follower c ρ n cs a b out).first.serve (runs C T c (fun i => (ks i).1) keys fun _ _ => False)
      ⟨⟨[], false⟩, [], none⟩).via (signer ks)) := by
  unfold follower
  dsimp only
  rw [serve_map, via_map, serve_carried, Functor.map_map]
  exact (cross_going ks W P t Y V _ (run_pair (c := c) a b).2.2).map fun r ⟨f, x, sg, g, A, s⟩ => ⟨rfl, g.1, f, x, g.2.1.ended A s⟩
include W P t k Y V S in
theorem ready (a b : Fin 2) (out) : Leaves (fun r => r.1.1 = Nat.pair a b ∧ r.2.forged = none ∧ ∃ f x, Ready c ρ n cs C T (Nat.pair a b) f x r.2.w)
    (((follower c ρ n cs a b out).first.serve (runs C T c (fun i => (ks i).1) keys fun _ _ => False)
      ⟨⟨[], false⟩, [], none⟩).via (signer ks)) := (ready_after W P t Y V a b out).leaves (serves ks k S _)
theorem follows : Follows := fun W B Γ C T c keys ks ρ n cs a b out P t k Y V S =>
  Code.leaves_mono (ready W P t k Y V S a b out) fun _ ⟨e, f, _, _, w, s, u, hu, v, hv, one, _⟩ =>
    ⟨e, f, w, s, u, (run_pair a b).1 ▸ hu, v, (run_pair a b).2.1 ▸ hv, _, one⟩
include W P t Y V in
/-- The follower's game ends with the test of its output under the key of the records. -/
theorem follower_after {J strong} (a b : Fin 2) (out) (j : Nat.pair a b ∈ J) :
    After (Serves c ρ n cs C T keys ks (runOf c (Nat.pair a b))) (fun r => r.2.forged = none ∧ ∃ f x u v, let K := keyAt B (Joined.Witness.session c ρ n cs C.toOutside T f x)
      OneKey c u v K ∧ Joined.Witness.Made C.toOutside T K (c + 1) u ∧ Joined.Witness.Made C.toOutside T K (c + 2) v ∧
        (r.1 ↔ Code.wins (Nunatak.Whole.corrupt c) K strong (out (K.a, image K.a.2 K.s)) (handOver c u v)))
      ((play C D T c (fun i => (ks i).1) keys J strong (follower c ρ n cs a b out)).via (signer ks)) := by
  unfold play
  rw [via_bind]
  refine (ready_after W P t Y V a b out).bind ?_
  rintro ⟨⟨_, _⟩, s⟩ ⟨rfl, f, y, x, wb, win, u, hu, v, hv, one, m₁, m₂⟩
  dsimp only
  rw [if_neg (not_not.2 ⟨win, j⟩), Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  exact ⟨f, y, x, u, v, one, m₁, m₂, or_iff_right (by rw [show s.w.broke = false from wb]; nofun)⟩
include W P t k Y V S in
theorem follower_ends {J strong} (a b : Fin 2) (out) (j : Nat.pair a b ∈ J) :
    Leaves (fun r => r.2.forged = none ∧ ∃ f x u v, let K := keyAt B (Joined.Witness.session c ρ n cs C.toOutside T f x)
      OneKey c u v K ∧ Joined.Witness.Made C.toOutside T K (c + 1) u ∧ Joined.Witness.Made C.toOutside T K (c + 2) v ∧
        (r.1 ↔ Code.wins (Nunatak.Whole.corrupt c) K strong (out (K.a, image K.a.2 K.s)) (handOver c u v)))
      ((play C D T c (fun i => (ks i).1) keys J strong (follower c ρ n cs a b out)).via (signer ks)) :=
  (follower_after W P t Y V a b out j).leaves (serves ks k S _)
include W P t k V in
theorem sure_keys {a b : Fin 2} {strong} (s : ∀ S, ∃ o, Passes ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s) o) (h : ∀ i, Signs (ks i)) :
    Leaves (fun r => r.2.2.forged = none ∧ (Keyed (identity c (fun i => (ks i).1) enc own) → r.1))
      ((onKeys C D T c (fun i => (ks i).1) enc {Nat.pair a b} strong fun _ =>
        (own, follower c ρ n cs a b fun key => (the (Passes key)).getD ⟨.new U8, .new U8⟩)).via (signer ks)) := by
  refine on_keys (fun no => ⟨rfl, no⟩) fun Y =>
    Code.leaves_mono (follower_ends W P t k Y V (fun i _ => h i) a b _ (Set.mem_singleton _)) ?_
  rintro r ⟨f, y, x, u, v, one, -, -, e⟩
  generalize Joined.Witness.session c ρ n cs C.toOutside T y x = S at e
  obtain ⟨o, eo, p⟩ := Whole.the_holds (s S)
  rw [Option.mem_def.1 eo] at e
  exact ⟨f, fun _ => e.2 (.inr fun pk x => ⟨p pk x, fun ⟨j, r, f, _⟩ => by cases f⟩)⟩
theorem sure : Sure := fun W B Γ C D c enc own ρ n cs a b strong t k ⟨V, G⟩ s => by
  refine ⟨le_above fun T P => (odds_and (keys_sign G)).trans (odds_le _ fun ks h => ?_),
    fun T P => Code.leaves_bind (keys_sign G) fun ks h => Code.leaves_mono (sure_keys W P t k V s h) fun _ => And.left⟩
  exact Code.leaves_mono (sure_keys W P t k V s h.1) fun _ x => .inl (x.2 h.2)
theorem loses : Loses := fun W B Γ C D T c enc own ρ n cs a b strong P t k ⟨V, G⟩ => by
  refine Code.leaves_bind (keys_sign G) fun ks h => on_keys (fun _ => by simp) fun Y =>
    Code.leaves_mono (follower_ends W P t k Y V (fun i _ => h i) a b _ (Set.mem_univ _)) ?_
  rintro r ⟨f, y, x, u, v, one, m₁, m₂, e⟩
  generalize Joined.Witness.session c ρ n cs C.toOutside T y x = S at one m₁ m₂ e
  let Z : Whole.Scene := ⟨D, T.2, Nunatak.Whole.corrupt c, keyAt B S, S.key, S.key, Engine.Exchange.coded⟩
  have J := (Joined.Witness.joint_made (Y := Z) W P rfl one m₁ m₂).signing.whole
  rintro (x | x)
  swap
  · rw [show r.2.forged = none from f] at x; cases x
  rcases e.1 x with x | x
  · rw [show (handOver c u v).broke = false from J] at x; cases x
  · obtain ⟨r, er, hr⟩ := spec_imp_exists (Mldsa.verifies .MlDsa65 u.pk.deref u.pk.deref (.new U8) (.new U8) default).2.2
    refine (x u.pk.deref (by simpa using one.1.1.2.1)).1 ?_
    show mldsa.verify.verify_internal _ _ (.new U8) (.new U8) = _
    rw [er]
    cases r
    · rfl
    · have := hr.1 rfl
      have l : (bytes (Slice.new U8).val).length ≠ (Mldsa.par .MlDsa65).sigLen := by decide +kernel
      rw [Fips204.verifyInternal, Fips204.verifyMu, if_pos (.inr l)] at this
      cases this

/-! ## Verifiers that accept or refuse every signature -/

/-- An invariant of the runs holds of the last state of the game. -/
theorem play_keeps {pk J strong} {A : Stages B Γ} {I : State B Γ → Prop}
    (first : Leaves (fun r => I r.2) ((A.first.serve (runs C T c pk keys fun _ _ => False) ⟨⟨[], false⟩, [], none⟩).via (signer ks)))
    (step : ∀ closed m s, I s → Leaves (fun r => I r.2) (runs C T c pk keys closed m s)) :
    Leaves (fun r => I r.2) ((play C D T c pk keys J strong A).via (signer ks)) := by
  unfold play
  rw [via_bind]
  refine Code.leaves_bind first ?_
  rintro ⟨⟨j, x⟩, s⟩ i
  refine Whole.leaves_via ?_ _
  have alone (y : nunatak.keygen.Share) (key) : Leaves (fun r : Prop × State B Γ => I r.2) (do
      let (o, s) ← (A.rest x key false).serve (fun
        | .inl m, s => runs C T c pk keys (Bound.named c j) m s
        | .inr m, s => pure (lonely T m, s)) s
      pure (s.w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ ok false, s) : Signing Γ _) :=
    Code.leaves_bind (Code.leaves_serve_inv (I := I) (fun m s h => by cases m; exacts [step _ _ s h, h]) _ i) fun _ h => h
  dsimp only
  split
  · exact i
  rcases kept s.w.plain (runOf c j (c + 1)) (c + 1) with _ | y <;> rcases kept s.w.plain (runOf c j (c + 2)) (c + 2) with _ | y' <;> dsimp only
  · exact i
  · rcases the (Names y') with _ | key
    exacts [i, alone y' key]
  · rcases the (Names y) with _ | key
    exacts [i, alone y key]
  rcases the (OneKey c y y') with _ | K
  · exact i
  refine Code.leaves_bind (Code.leaves_serve_inv (I := fun u : State B Γ × Code.State => I u.1) (fun m u h => ?_) _ i) fun _ h => h
  cases m
  · exact Code.leaves_map (step _ _ _ h)
  · exact Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => h)
/-- After a forged reply the state stands still. -/
theorem forged_stays {pk closed} (m : Run B Γ) {s : State B Γ} (f : s.forged.isSome) : Leaves (fun r => r.2 = s) (runs C T c pk keys closed m s) := by
  cases m <;> simp only [runs, f, true_or, if_true]
  case deliver =>
    split
    · rfl
    · split <;> rfl
  all_goals rfl
theorem digest_shown {fresh coins} (l : (runDigest C T.1 c ρ keys fresh coins n cs).length = 64) (p : Party) :
    ((Keygen.Witness.shown C T.1 c ρ keys fresh coins n cs 1 p).drop 21).take 64 = runDigest C T.1 c ρ keys fresh coins n cs := by
  have := Keygen.Witness.headOf_length p []
  rw [Keygen.Witness.shown, if_pos rfl, headOf, List.append_assoc _ (runDigest ..), List.drop_left' (by simpa [headOf] using this),
    List.take_left' l]
section Plant
variable {cs : Party → (kem B).Coins} (ks) {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins}
variable (C T keys) in
/-- A call through holding, on the runs with their callers. -/
def held (m : Bound.Run B) (u : Bytes × State B Γ) : world.Prog (m.Reply × Bytes × State B Γ) :=
  ((fun r => (r.1.1, r.1.2, r.2)) <$> (holding m u.1).serve (runs C T 1 (fun i => (ks i).1) keys fun _ _ => False) u.2).via (signer ks)
variable (ρ n cs C T keys fresh coins) in
/-- One honest run in which party 0 stands at round 1 at most. -/
def Holding (sg : Party → ℕ) (u : Bytes × State B Γ) : Prop := u.2.forged = none ∧ ∃ r sg', u.2.w.runs = [r] ∧ sg' 2 = sg 2 ∧
  sg' 0 = min (sg 0) 1 ∧ Keygen.Witness.Reached C T.1 1 ρ keys fresh coins n cs sg' r.toLinked ∧ r.sent 1 0 = none ∧
  (sg 2 = 2 → u.1 = runDigest C T.1 1 ρ keys fresh coins n cs)
include k in
theorem shown_zero : Keygen.Witness.shown C T.1 1 ρ keys fresh coins n cs 1 0 = headOf 0 (runDigest C T.1 1 ρ keys fresh coins n cs) := by
  rw [Keygen.Witness.shown, if_pos rfl, List.length_eq_zero_iff.1 ((reply_length (Keygen.Witness.agrees k) Nat.one_lt_two 0).trans rfl),
    List.append_nil]
include W P t k Y in
theorem holding_send (sg : Party → ℕ) (u : Bytes × State B Γ) (i : Party) (hi : i ≠ 1) (h : Holding ρ n C T keys cs fresh coins sg u)
    (l : sg i < 2) (m : sg (third i 1) = sg i + if i = 1 + 1 then 0 else 1) :
    Leaves (fun r => ∃ o, r.1 = some o ∧ Holding ρ n C T keys cs fresh coins (update sg i (sg i + 1)) r.2 ∧
      (sg i < 9 → o = Keygen.Witness.shown C T.1 1 ρ keys fresh coins n cs (sg i) i) ∧
      (sg i = 1 → (runDigest C T.1 1 ρ keys fresh coins n cs).length = 64))
    ((call (R := Bound.Run.Reply) (.deliver 0 i (Honest.inputOf (wires C.toOutside T.1 1 ρ fresh coins n cs) (sg i) i) (some (sg i)))).serve
      (held C T keys ks) u) := by
  obtain ⟨d, s⟩ := u
  obtain ⟨f, r, sg', er, e₂, e₀, rv, quiet, dig⟩ := h
  rw [serve_call, held, holding]
  split
  · rename_i back
    obtain ⟨one, rfl⟩ := back
    replace one : sg 0 = 1 := Option.some.inj one
    have two : sg 2 = 2 := m.trans (by rw [one]; rfl)
    refine ⟨_, rfl, ⟨f, r, sg', er, e₂, by rw [e₀, update_self, one]; rfl, rv, quiet, fun _ => dig two⟩, fun _ => ?_,
      fun _ => rv.long (i := 2) (by decide) (e₂.trans two)⟩
    rw [one, shown_zero k, ← dig two]
  rename_i back
  have same : sg' i = sg i := by
    rcases Honest.three_cases i with rfl | rfl | rfl
    · have : sg 0 ≠ 1 := fun a => back ⟨congrArg some a, rfl⟩
      omega
    · exact absurd rfl hi
    · exact e₂
  obtain ⟨x, ph, xs, go⟩ := call_met Keygen.bound W P t (Keygen.Witness.agrees k) Y rv hi (by omega)
  obtain ⟨o, v, eo, rv', ho⟩ := go (Honest.inputOf (wires C.toOutside T.1 1 ρ fresh coins n cs) (sg i) i) []
    (fun _ => by rw [if_neg (by omega), same]) (by omega)
  have d := runs_deliver (shut' := fun _ _ => False) (pk := fun i => (ks i).1) (k := 0) (m := none) (y := none) f (by rw [er]; rfl) ph hi
    (input_short (Keygen.Witness.agrees k) _ (by omega) i) rfl eo
  rw [serve_map, serve_call]
  erw [d]
  simp only [Functor.map_map, via_map]
  refine Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun σ _ => ?_)
  rw [same] at ho rv' xs
  have long (one : sg i = 1) := rv'.long hi (by rw [update_self, one])
  refine ⟨o, rfl, ⟨if_neg (by omega), _, _, by rw [er]; rfl, ?_, ?_, rv', (called_sent eo ?_).trans quiet, fun two => ?_⟩, ho, long⟩
  · by_cases z : 2 = i
    · subst z; rw [update_self, update_self]
    · rw [update_of_ne z, update_of_ne z, e₂]
  · by_cases z : 0 = i
    · subst z
      have : sg 0 ≠ 1 := fun a => back ⟨congrArg some a, rfl⟩
      rw [update_self, update_self]; omega
    · rw [update_of_ne z, update_of_ne z, e₀]
  · by_cases z : 0 = i
    · subst z
      exact .inr fun a => back ⟨congrArg some (xs.symm.trans a.symm), rfl⟩
    · exact .inl z
  · rcases Honest.three_cases i with rfl | rfl | rfl
    · rw [update_of_ne (by decide)] at two
      have : sg 0 ≠ 1 := fun a => back ⟨congrArg some a, rfl⟩
      have : sg 2 = sg 0 + 1 := m
      omega
    · exact absurd rfl hi
    · rw [update_self] at two
      have one : sg 2 = 1 := by omega
      show (o.drop 21).take 64 = _
      rw [ho (by omega), one]
      exact digest_shown (long one) _
include W P t k Y in
theorem planted_first (σ : Γ.Sig) (all : ∀ pk m σ, Γ.verify pk m σ = pure True) :
    Leaves (fun r => (∃ y, r.2.forged = some (0, y, σ)) ∧ ∀ t ∈ r.2.w.runs, t.sent 1 0 = none)
      (((planter ρ n cs σ).first.serve (runs C T 1 (fun i => (ks i).1) keys fun _ _ => False) ⟨⟨[], false⟩, [], none⟩).via (signer ks)) := by
  obtain ⟨x₀, e, h₀⟩ := started W C.toOutside T.1 (Classical.arbitrary (Prf B)) 1 ρ P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  have h (f a) : Keygen.Witness.Reached C T.1 1 ρ keys f a n cs (fun _ => 0)
      ⟨⟨ρ, f, a, fun i => .live (x₀ f a i), fun _ _ => none⟩, fun _ => none⟩ := ⟨⟨rfl, rfl, rfl⟩, fun i hi => ⟨_, by
    show _ = PState.init i ρ (update f 1 n i); rw [update_of_ne hi], fit_init .., _, rfl, h₀ f a i⟩,
    fun _ _ _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ e => nomatch e⟩
  unfold planter
  dsimp only
  rw [serve_seq, serve_call, via_bind]
  simp only [runs, Bound.runs, Keygen.Bound.host, e]
  intro f a
  show Leaves _ (Prog.via _ (Prog.serve _ (_ >>= _) _))
  rw [serve_seq, via_bind, serve_serve_pair, via_map, via_serve, bind_map_left]
  refine Code.leaves_bind (bears_leaves (Keygen.Witness.agrees k) (unrefused cs C.toOutside T.1 1 n P t f a) (held C T keys ks)
    (fun z => call (R := Bound.Run.Reply) (.oracle z)) (fun _ _ => rfl)
    (fun r i x _ => call (R := Bound.Run.Reply) (.deliver 0 i x (some r))) (Holding ρ n C T keys cs f a) 2 (by decide)
    (holding_send W P t k Y ks) 2 0 le_rfl (fun _ => 0) _ (.init 1 ρ n) ⟨rfl, _, fun _ => 0, rfl, rfl, rfl, h f a, rfl, nofun⟩ (fun _ _ => rfl)
    (by show _ = PState.init 1 ρ (update f 1 n 1); rw [update_self]) (fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩) ?_
  rintro ⟨last, d, s⟩ ⟨sg, ⟨fo, r, sg', er, e₂, -, rv, quiet, dig⟩, at', la⟩
  have two : sg 2 = 2 := at' 2 (by decide)
  obtain rfl : last = _ := la (by decide)
  obtain rfl : d = _ := dig two
  have long := rv.long (i := 2) (by decide) (e₂.trans two)
  obtain ⟨x, ph, xs, go⟩ := call_met Keygen.bound W P t (Keygen.Witness.agrees k) Y rv (i := 2) (by decide) (by omega)
  obtain ⟨o, v, eo, -, -⟩ := go (before C T.1 1 ρ keys f a n cs (0 + 2)) (headOf 0 (runDigest C T.1 1 ρ keys f a n cs))
    (fun _ => by rw [if_pos (e₂.trans two)]; rfl) fun _ => (shown_zero k).symm
  have d := runs_deliver (shut' := fun _ _ => False) (pk := fun i => (ks i).1) (k := 0)
    (m := some (headOf 0 (runDigest C T.1 1 ρ keys f a n cs), σ)) (y := some (headOf 0 (runDigest C T.1 1 ρ keys f a n cs))) fo
    (by rw [show s.w.runs = _ from er]; rfl) ph (by decide) (shown_short (Keygen.Witness.agrees k) Nat.one_lt_two (fun _ => long) 1)
    (by rw [taken, all, map_pure, if_pos ⟨trivial, by rw [Keygen.Witness.headOf_length, long]; decide⟩]) eo
  dsimp only
  rw [serve_seq, serve_call]
  erw [d]
  rw [xs, e₂, two, if_neg (show ¬ (2 : ℕ) = 1 by decide), show s.w.runs = _ from er]
  refine ⟨⟨_, if_pos ⟨rfl, rfl, (by simp [show r.sent 1 (third 2 1) = none from quiet] :
    (List.findIdx? (fun u => decide (u.sent 1 (third 2 1) = some (headOf 0 (runDigest C T.1 1 ρ keys f a n cs)))) [r]) = none)⟩⟩,
    fun t ht => ?_⟩
  cases List.mem_singleton.1 ht
  exact (called_sent eo (.inl (by decide))).trans quiet
end Plant
theorem planted : Planted := fun W B Γ C D enc own J strong ρ n cs σ t k all => by
  intro A
  have play (T) (P : Game.Points B T.1) (ks : Party → Γ.PK × Γ.SK) : Leaves (fun r => r.2.1 = identity 1 (fun i => (ks i).1) enc own ∧
      (Keyed r.2.1 → (∃ y, r.2.2.forged = some (0, y, σ)) ∧ ∀ t ∈ r.2.2.w.runs, t.sent 1 0 = none))
        ((onKeys C D T 1 (fun i => (ks i).1) enc J strong A).via (signer ks)) :=
    on_keys (fun no => ⟨rfl, fun y => absurd y no⟩) fun Y => Code.leaves_mono
      (play_keeps (I := fun s => (∃ y, s.forged = some (0, y, σ)) ∧ ∀ t ∈ s.w.runs, t.sent 1 0 = none) (planted_first W P t k Y ks σ all)
        fun _ m s h => Code.leaves_mono (forged_stays m (by obtain ⟨⟨_, e⟩, -⟩ := h; rw [e]; rfl)) fun _ e => e ▸ h) fun _ h => ⟨rfl, fun _ => h⟩
  exact ⟨le_above fun T P => odds_le _ fun ks Y => Code.leaves_mono (play T P ks) fun r h => .inr (by
      obtain ⟨⟨_, e⟩, -⟩ := h.2 (h.1 ▸ Y); rw [e]; rfl),
    fun T P => Code.leaves_bind (Code.leaves_true _) fun ks _ => Code.leaves_mono (play T P ks) fun _ => And.right⟩
include W P Y in
/-- With no signed bytes taken, each call returns, and round 2 refuses. -/
theorem refusing {pk closed} (no : ∀ pk m σ, Γ.verify pk m σ = pure False) (m : Run B Γ) (s : State B Γ)
    (h : s.forged = none ∧ s.w.broke = false ∧ ∀ t ∈ s.w.runs, Keygen.Bound.Live C T.1 t.toLinked) :
    Leaves (fun r => r.2.forged = none ∧ r.2.w.broke = false ∧ ∀ t ∈ r.2.w.runs, Keygen.Bound.Live C T.1 t.toLinked)
      (runs C T c pk keys closed m s) := by
  have G (n cs) := (@generates W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.1
  have K (n cs) := (@Keygen.bound W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).1
  have live (m) := Keygen.Bound.host_live (Classical.arbitrary (Prf B)) c G K Y m s.w h.2
  cases m with
  | oracle => exact h
  | start ρ =>
    simp only [runs, h.1]
    exact Code.leaves_map (Whole.leaves_via (Code.leaves_mono (live (.start ρ)) fun _ x => ⟨rfl, x⟩) _)
  | opens j i =>
    simp only [runs, h.1, Bound.runs]
    refine Code.leaves_map (Whole.leaves_via ?_ _)
    split
    · exact ⟨rfl, h.2⟩
    · exact Code.leaves_map (Code.leaves_mono (live (.opens j i)) fun _ x => ⟨rfl, x⟩)
  | other i m =>
    simp only [runs]
    split
    exacts [h, fun _ => h]
  | abroad i x cts =>
    simp only [runs]
    split
    exacts [h, fun _ => h]
  | deliver j i z signed =>
    rcases et : s.w.runs[j]? with _ | r
    · simp only [runs, et]; exact h
    rcases ph : r.phase i with x | _ | _
    swap; · simp only [runs, et, ph]; exact h
    swap; · simp only [runs, et, ph]; exact h
    by_cases stop : i = c ∨ 2 ^ 30 ≤ z.length
    · simp only [runs, et, ph, stop, or_true, if_true]; exact h
    obtain ⟨hi, short⟩ := not_or.1 stop
    have v : taken (pk (third i c)) signed = pure none := by
      rcases signed with _ | m
      · rfl
      · rw [taken, no, map_pure, if_neg fun a => a.1]
    have lv := h.2.2 r (List.mem_of_getElem? et)
    obtain ⟨⟨o, u⟩, e, lu⟩ := Keygen.Bound.called_live c G K Y lv ph (not_le.1 short) (y := []) (by simp)
    rw [runs_deliver h.1 et ph hi (not_le.1 short) v e]
    refine Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => ⟨if_neg fun ⟨two, passed, _⟩ => ?_, h.2.1,
      fun t ht => (List.mem_or_eq_of_mem_set ht).elim (h.2.2 t) fun e => e ▸ lu⟩)
    obtain ⟨⟨own, st, held⟩, bd⟩ := lv.1 i x ph
    obtain ⟨d, ed⟩ := Option.isSome_iff_exists.1 (bd two)
    obtain ⟨z', ez, -⟩ := Game.slice_of_length (x := z) (by omega)
    obtain ⟨y', ey, by'⟩ := Game.slice_of_length (x := []) (by decide)
    letI := C.X T.1 (r.fresh i) (r.coins i)
    obtain ⟨w, ew, g⟩ := Game.value_of_spec ((K _ _ own).checked ⟨x, d⟩ st (if lower i = c then z' else y') (if lower i = c then y' else z')
      held (held.place.2.1.symm.trans two))
    replace e := Option.mem_def.1 e
    simp only [Linked.called, two, ez, ey, ed, Option.bind_some, ew, Option.map_some, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false,
      if_true] at e
    cases w with
    | Err => cases e; cases passed
    | Ok w =>
      obtain ⟨_, a, -⟩ := Keygen.Bound.gives_ok g
      have empty (p m g) : Keygen.named p m g [] = .error .Malformed := if_pos (by simp)
      unfold unbound at a
      split at a
      · rw [by', empty] at a
        generalize Keygen.named _ _ _ (bytes z'.val) = first at a
        cases first <;> cases a
      · rw [by', empty] at a
        cases a
theorem refused : Refused := fun W B Γ C D T c enc J strong A P no => by
  refine Code.leaves_bind (Code.leaves_true _) fun ks _ => ?_
  unfold onKeys
  dsimp only
  split
  swap
  · rfl
  erw [via_map]
  exact Code.leaves_map (Code.leaves_mono (play_keeps
    (I := fun s => s.forged = none ∧ s.w.broke = false ∧ ∀ t ∈ s.w.runs, Keygen.Bound.Live C T.1 t.toLinked)
    (Whole.leaves_via (Code.leaves_serve_inv (refusing W P ‹_› no) _ ⟨rfl, rfl, by simp⟩) _) fun _ => refusing W P ‹_› no) fun _ => And.left)

end Refine.Nunatak.Joined.Signed.Witness
