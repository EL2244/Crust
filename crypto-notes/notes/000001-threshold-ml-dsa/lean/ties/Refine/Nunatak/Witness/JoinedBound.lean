import Refine.Nunatak.Witness.JoinedBoundRun
import Refine.Nunatak.Witness.JoinedWins
import Refine.Nunatak.Proof.Keygen.Bound.Returns
/-!
# The game over the design's links can be played, won and lost

The follower starts two runs and plays the corrupt party by the protocol between two instances, of one run or of both, by calls
of the oracles. If ML-KEM never fails, which is not expected of stock ML-KEM, the pair counts and its instances hold shares of
one key. With no bound on its work the follower wins if some pair passes the verifier under that key, and with no signature it
does not win. At the marked hashes of Witness/JoinedWins it wins with a chance above 0. An adversary that opens both instances
before it names them wins on no draw. No batch and no signing is played here.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Bound.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function MeasureTheory
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Keygen (Str32 third)
open _root_.Nunatak.Whole.Bound renaming pairAt → runOf
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Joined.Witness (Passes keyAt marked marking the_key)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (the)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- The adversary that follows key generation between party c + 1 of run a and party c + 2 of run b, names that pair, and gives
an output for the key with no further call. -/
def follower (a b : Fin 2) (out : Key → Output) : Adversary B where
  σ := Unit
  first := (fun _ => (Nat.pair a b, ())) <$> crossRun c ρ n cs (Nat.pair a b)
  rest _ key _ := pure (out key)
/-- The adversary A, but that it opens both instances of its pair before it names them. -/
def spoiled (A : Adversary B) : Adversary B := { A with
  first := do
    let r ← A.first
    let _ ← call (R := Run.Reply) (.opens (runOf c r.1 (c + 1)) (c + 1))
    let _ ← call (R := Run.Reply) (.opens (runOf c r.1 (c + 2)) (c + 2))
    pure r }
/-- **The premises hold together**: those on the outside calls for some function in place of KMAC, and those on the adversary for
each follower. -/
def Met : Prop := (∃ (B : Keygen.Hashes) (_ : Linked.Outside B) (keys : Identity) (D : Whole.Outside) (e : B32 ≃ GF) (K : _) (kg : _),
    Reads (B := B) D e e K kg ∧ Keyed keys ∧ Correct B) ∧
  ∀ (B : Keygen.Hashes) c ρ n cs a b out, let A : Adversary B := follower c ρ n cs a b out
    A.Short ∧ A.Makes 2 2 20 2240 0 0 0 ∧ ∀ x key, Carries (A.rest x key true) 0
/-- **The follower reaches the hand-over on a pair that counts**, of one run or of two, on every draw. -/
def Follows : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Linked.Outside B) T (c : Party) (keys : Identity) ρ n cs (a b : Fin 2) out,
  Game.Points B T.1 → Takes B → Correct B → Keyed keys →
  Leaves (fun r => r.1.1 = Nat.pair a b ∧ r.2.broke = false ∧
      Nunatak.Whole.Bound.Wins c (Nat.pair a b, True) (r.2.runs.map (·.note)) ∧
      ∃ u ∈ kept r.2.plain a (c + 1), ∃ v ∈ kept r.2.plain b (c + 2), ∃ K, OneKey c u v K)
    ((follower c ρ n cs a b out).first.serve (runs C T c keys fun _ _ => False) ⟨[], false⟩)
/-- **The game can be won**, in both forms, if some pair passes under each key that the records give. -/
def Sure : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Linked.Outside B) (D : Whole.Outside) (c : Party) (keys : Identity) ρ n cs
  (a b : Fin 2) (strong : Bool), Takes B → Correct B → Keyed keys →
  (∀ S, ∃ o, Passes ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s) o) →
  chance C D c keys {Nat.pair a b} strong (follower c ρ n cs a b fun key => (the (Passes key)).getD ⟨.new U8, .new U8⟩) = 1
/-- **The game is won**, in both forms and on each pair of the two runs, by a follower with one fixed output, at outside calls
under which the premises of Carried can be met. -/
def Won : Prop := Words64 → ∃ (B : Keygen.Hashes) (C : Linked.Outside B) (keys : Identity) (n : Str32) (cs : Party → (kem B).Coins)
  (o : Output), Correct B ∧ Keyed keys ∧ (∃ D e K kg, Reads (B := B) D e e K kg) ∧
  ∀ D strong (a b : Fin 2), 0 < chance C D 2 keys {Nat.pair a b} strong (follower 2 (.refl _) n cs a b fun _ => o)
/-- **An honest run is no win.** -/
def Loses : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Linked.Outside B) (D : Whole.Outside) T (c : Party) (keys : Identity) ρ n cs
  (a b : Fin 2) (strong : Bool), Game.Points B T.1 → Takes B → Correct B → Keyed keys →
  Leaves (¬ ·) (game C D T c keys Set.univ strong (follower c ρ n cs a b fun _ => ⟨.new U8, .new U8⟩))
/-- **A pair whose instances were both opened is no win**, whatever the adversary. -/
def Opened : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Linked.Outside B) (D : Whole.Outside) T (c : Party) (keys : Identity)
  (strong : Bool) (A : Adversary B), Game.Points B T.1 → Keyed keys → Leaves (¬ ·) (game C D T c keys Set.univ strong (spoiled c A))

variable {c ρ n cs} {C : Linked.Outside B} {D : Whole.Outside} {T : Game.Tables B × Whole.Tables} {keys : Identity}
theorem met : Met := by
  obtain ⟨B, C, keys, D, e, K, kg, Y, -, k, -, R⟩ := publicMet
  refine ⟨⟨B, C, keys, D, e, K, kg, R, Y, k⟩, fun B c ρ n cs a b out => ⟨fun _ _ _ => trivial,
    ⟨(cross_calls (s := 1) (d := 0) (a := 0) le_rfl (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) _).map, fun key both => ?_,
    fun _ _ _ => ⟨trivial, trivial, trivial⟩⟩, fun _ _ => trivial⟩⟩
  have all {o : Run B ⊕ Whole.Move → Bool} {m} (h : (crossRun c ρ n cs (Nat.pair a b)).Calls (fun y => o (.inl y)) m) : Prog.Calls o (do
      let (_, x) ← (follower c ρ n cs a b out).first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      (follower c ρ n cs a b out).rest x key both : Second B Output) m := by
    refine .bind_le (a := 1 * m) (b := 0) (h.map.via fun y => ?_) (fun _ => trivial) (by omega)
    rw [one_mul]; exact Prog.Calls.call (o := o) _
  exact ⟨all (cross_calls (s := 1) (d := 0) (a := 0) le_rfl (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) _),
    all (cross_calls (s := 0) (d := 1) (a := 0) le_rfl (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) _),
    all (cross_calls (s := 0) (d := 0) (a := 1) le_rfl (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) _)⟩
theorem run_pair (a b : Fin 2) : runOf c (Nat.pair a b) (c + 1) = a ∧ runOf c (Nat.pair a b) (c + 2) = b ∧
    ∀ i, runOf c (Nat.pair a b) i < 2 := by
  have ne : c + 2 ≠ c + 1 := (Joined.Witness.near c).2.2
  simp only [Nunatak.Whole.Bound.pairAt, Nat.unpair_pair, Nunatak.Engine.Keygen.Bind.pair, if_true, if_neg ne, true_and]
  intro i
  split
  exacts [a.2, b.2]
variable (W : Words64) (P : Game.Points B T.1) (t : Takes B) (k : Correct B) (Y : Keyed keys)
variable (c ρ n cs C T) in
/-- The state at the end of the follower's first stage, on the draws of its pair. -/
def Ready (j : ℕ) (fresh : Party → Str32) (coins : Party → Party → (kem B).Coins) (w : Keygen.Bound.World B) : Prop :=
  w.broke = false ∧ Nunatak.Whole.Bound.Wins c (j, True) (w.runs.map (·.note)) ∧
    ∃ u ∈ kept w.plain (runOf c j (c + 1)) (c + 1), ∃ v ∈ kept w.plain (runOf c j (c + 2)) (c + 2),
      let K := keyAt B (Joined.Witness.session c ρ n cs C.toOutside T fresh coins)
      OneKey c u v K ∧ Joined.Witness.Made C.toOutside T K (c + 1) u ∧ Joined.Witness.Made C.toOutside T K (c + 2) v
include W P t k Y in
theorem first_eq (a b : Fin 2) (out) : ∃ w : _ → _ → _ → _ → Keygen.Bound.World B,
    (follower c ρ n cs a b out).first.serve (runs C T c keys fun _ _ => False) ⟨[], false⟩ =
      (sample (unif (Party → Str32)) >>= fun f => sample (unif (Party → Party → (kem B).Coins)) >>= fun x =>
        sample (unif (Party → Str32)) >>= fun f' => sample (unif (Party → Party → (kem B).Coins)) >>= fun x' =>
          pure ((Nat.pair a b, ()), w f x f' x')) ∧
    ∀ f x f' x', Ready c ρ n cs C T (Nat.pair a b) (pick (runOf c (Nat.pair a b)) f f') (pick (runOf c (Nat.pair a b)) x x') (w f x f' x') := by
  obtain ⟨last, w, e, h⟩ := cross_eq (ρ := ρ) (n := n) (cs := cs) (C := C) W P t k Y _ (run_pair (c := c) a b).2.2 fun _ _ => False
  refine ⟨w, ?_, fun f x f' x' => let ⟨_, g, s⟩ := h f x f' x'; g.ended (Keygen.Witness.agrees k) s⟩
  unfold follower
  rw [serve_map, e]
  rfl
include W P t k Y in
theorem ready (a b : Fin 2) (out) : Leaves (fun r => r.1.1 = Nat.pair a b ∧ ∃ f x, Ready c ρ n cs C T (Nat.pair a b) f x r.2)
    ((follower c ρ n cs a b out).first.serve (runs C T c keys fun _ _ => False) ⟨[], false⟩) := by
  obtain ⟨w, e, h⟩ := first_eq (c := c) (ρ := ρ) (n := n) (cs := cs) (C := C) W P t k Y a b out
  rw [e]
  exact fun f x f' x' => ⟨rfl, _, _, h f x f' x'⟩
theorem follows : Follows := fun W B C T c keys ρ n cs a b out P t k Y =>
  Game.leaves_mono (ready W P t k Y a b out) fun _ ⟨e, _, _, w, s, u, hu, v, hv, one, _⟩ =>
    ⟨e, w, s, u, (run_pair a b).1 ▸ hu, v, (run_pair a b).2.1 ▸ hv, _, one⟩
theorem le_chance {J strong} {A : Adversary B} {x : ENNReal} (h : ∀ T, Game.Points B T.1 → x ≤ Code.odds (game C D T c keys J strong A)) :
    x.toReal ≤ chance C D c keys J strong A ∧ chance C D c keys J strong A ≤ 1 := by
  have le (T) : ENNReal.ofReal (world.Pr (game C D T c keys J strong A)) ≤ 1 := (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)
  have one := iInf_le_of_le (f := fun u : Game.Tables B × Whole.Tables → ENNReal => ⨅ (_ : Measurable u)
    (_ : ∀ T, .ofReal (world.Pr (game C D T c keys J strong A)) ≤ u T), ∫⁻ T, u T ∂tables B) (a := 1) (fun _ => 1)
    (iInf_le_of_le measurable_const (iInf_le_of_le le (by simp)))
  refine ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top one) (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_),
    ENNReal.toReal_le_of_le_ofReal zero_le_one (one.trans_eq ENNReal.ofReal_one.symm)⟩
  refine le_trans (by simp) (lintegral_mono_ae (μ := tables B) (f := fun _ => x) ?_)
  exact (Measure.quasiMeasurePreserving_fst.ae (Game.points (B := B))).mono fun T p =>
    ((h T p).trans (Env.ofReal_pr _ _).ge).trans (hu T)
theorem sure : Sure := fun W B C D c keys ρ n cs a b strong t k Y s => by
  have x := le_chance (C := C) (D := D) (c := c) (keys := keys) (J := {Nat.pair a b}) (strong := strong) (x := 1)
    (A := follower c ρ n cs a b fun key => (the (Passes key)).getD ⟨.new U8, .new U8⟩) fun T P => ?_
  · exact le_antisymm x.2 x.1
  rw [← id_map (game ..)]
  refine (Code.odds_of_leaves (Code.leaves_bind (ready W P t k Y a b _) ?_)).ge
  rintro ⟨⟨_, _⟩, w⟩ ⟨rfl, f, x, -, win, u, hu, v, hv, one, -⟩
  dsimp only
  rw [if_neg (not_not.2 ⟨win, Set.mem_singleton _⟩), Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  obtain ⟨o, e, a⟩ := Whole.the_holds (s _)
  refine .inr (.inr fun pk x => ⟨?_, fun ⟨j, r, f, _⟩ => by simp [handOver, State.find] at f⟩)
  show mldsa.verify.verify_internal _ _ ((the _).getD _ : Output).msg ((the _).getD _ : Output).sig ≠ _
  rw [e]; exact a pk x
theorem one_draw {α : Type} (l : PMF α) (k : α → world.Prog Prop) (a) {x : ENNReal} (h : x ≤ Code.odds (k a)) :
    l a * x ≤ Code.odds (sample l >>= k) := by
  rw [← id_map (sample l >>= _)]
  rw [← id_map (k a)] at h
  exact (mul_le_mul_right h _).trans ((ENNReal.le_tsum a).trans (Code.odds_draw id l _).ge)
theorem won : Won := fun W => by
  obtain ⟨σ, l, e⟩ := Refine.Nunatak.Witness.zero_verifies
  obtain ⟨D₀⟩ := Refine.Nunatak.Witness.wholeOutside
  let o : Output := ⟨.from (unbytes [0, 0]) (by rw [unbytes_length]; scalar_tac), .from (unbytes σ) (by rw [unbytes_length]; scalar_tac)⟩
  have t := Joined.Witness.marked_takes
  obtain ⟨_, _, D₁, e₀, K, _, R, -⟩ := Joined.Witness.met
  refine ⟨marked, publicOutside _ (Joined.Witness.marked_runs D₀.sign), threeKeys, 0, marking, o, Joined.Witness.marked_correct,
    threeKeys_keyed, ⟨D₁, e₀, K, _, Joined.Witness.marked_reads R.2.2.1 R.2.2.2⟩, fun D strong a b => ?_⟩
  generalize publicOutside _ (Joined.Witness.marked_runs D₀.sign) = C
  let x := unif (Party → Str32) 0 * unif (Party → Party → (kem marked).Coins) fun _ _ => (0, 0)
  have pos : x ≠ 0 := mul_ne_zero (PMF.mem_support_uniformOfFintype _) (PMF.mem_support_uniformOfFintype _)
  have fin : x ≠ ⊤ := ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  refine lt_of_lt_of_le (ENNReal.toReal_pos (mul_ne_zero pos pos) (ENNReal.mul_ne_top fin fin)) (le_chance fun T P => ?_).1
  obtain ⟨w, e₁, d⟩ := first_eq (c := 2) (ρ := .refl _) (n := 0) (cs := marking) (C := C) W P t Joined.Witness.marked_correct
    threeKeys_keyed a b fun _ => o
  unfold game
  erw [e₁]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [mul_assoc]
  refine one_draw _ _ _ (one_draw _ _ _ (Joined.Witness.two_draws _ _ _ _ _ ?_))
  obtain ⟨-, win, u, hu, v, hv, one, -⟩ := d 0 (fun _ _ => (0, 0)) 0 fun _ _ => (0, 0)
  have same {α : Type} (y : Party → α) : pick (runOf 2 (Nat.pair a b)) y y = y := funext fun _ => ite_self _
  erw [same, same] at one
  obtain ⟨a, s⟩ := Joined.Witness.key_zero C.toOutside T 0 0
  rw [if_neg (not_not.2 ⟨win, Set.mem_singleton _⟩), Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  refine .inr (.inr fun pk x => ⟨?_, fun ⟨j, r, f, _⟩ => by simp [handOver, State.find] at f⟩)
  rw [a, s, image_zero] at x
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Mldsa.verifies .MlDsa65 pk pk o.msg o.sig default).2.2
  show mldsa.verify.verify_internal _ _ o.msg o.sig ≠ _
  rw [eb, hb.2 (by simpa [o, x, Mldsa.par, expandA] using e)]
  simp
theorem loses : Loses := fun W B C D T c keys ρ n cs a b strong P t k Y => by
  refine Code.leaves_bind (ready W P t k Y a b _) ?_
  rintro ⟨⟨_, _⟩, w⟩ ⟨rfl, f, x, wb, win, u, hu, v, hv, one, m₁, m₂⟩
  dsimp only
  rw [if_neg (not_not.2 ⟨win, Set.mem_univ _⟩), Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  generalize Joined.Witness.session c ρ n cs C.toOutside T f x = S at one m₁ m₂
  let Z : Whole.Scene := ⟨D, T.2, Nunatak.Whole.corrupt c, keyAt B S, S.key, S.key, Engine.Exchange.coded⟩
  have J := (Joined.Witness.joint_made (Y := Z) W P rfl one m₁ m₂).signing.whole
  show ¬ (w.broke = true ∨ Code.wins _ _ strong ⟨.new U8, .new U8⟩ (handOver c u v))
  rintro (x | x | x)
  · rw [show w.broke = false from wb] at x; cases x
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

/-! ## Openings -/

/-- No call has failed, and no note holds a check passed by the corrupt party. -/
def Sane (C : Linked.Outside B) (T : Game.Tables B × Whole.Tables) (c : Party) (w : Keygen.Bound.World B) : Prop :=
  (w.broke = false ∧ ∀ t ∈ w.runs, Keygen.Bound.Live C T.1 t.toLinked) ∧ ∀ t ∈ w.runs, t.note.passed c = none
include W P Y in
theorem sane_runs (s) (m : Run B) (w) (h : Sane C T c w) : Leaves (fun r => Sane C T c r.2) (runs C T c keys s m w) := by
  have live (m) := Keygen.Bound.host_live (Classical.arbitrary (Prf B)) c (fun n cs => (@generates W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.1)
    (fun n cs => (@Keygen.bound W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).1) Y m w h.1
  have set {j u} (x : u.note.passed c = none) : ∀ t ∈ w.runs.set j u, t.note.passed c = none := fun t ht =>
    (List.mem_or_eq_of_mem_set ht).elim (h.2 t) fun e => e ▸ x
  cases m with
  | oracle => exact h
  | start ρ =>
    refine Nunatak.Engine.Keygen.Bind.leaves_and (live (.start ρ)) (Code.leaves_map (Code.leaves_mono (Code.leaves_true _) ?_))
    intro r _ t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact h.2 t ht
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht; rfl
  | deliver j i z src =>
    refine ⟨live (.deliver j i z src), ?_⟩
    show (fun r : Option Bytes × Keygen.Bound.World B => ∀ t ∈ r.2.runs, t.note.passed c = none) _
    split
    · exact h.2
    rename_i u e
    split
    swap
    · exact h.2
    split
    · exact h.2
    rename_i z
    split
    · exact h.2
    refine set (Eq.trans ?_ (h.2 u (List.mem_of_getElem? e)))
    unfold Keygen.Bound.noted
    split_ifs <;> first | rfl | exact update_of_ne (fun x => z (.inl x.symm)) ..
  | opens j i =>
    simp only [runs]
    split
    · exact h
    refine Code.leaves_map ⟨live (.opens j i), ?_⟩
    show (fun r : Option _ × Keygen.Bound.World B => ∀ t ∈ r.2.runs, t.note.passed c = none) _
    split
    · exact h.2
    rename_i u e
    split
    · exact h.2
    · exact set (h.2 u (List.mem_of_getElem? e))
/-- An opening marks its instance and keeps the other marks. -/
theorem opens_eq {i : Party} (hi : i ≠ c) (j) (w : Keygen.Bound.World B) : ∃ o w', runs C T c keys (fun _ _ => False) (.opens j i) w =
    pure (o, w') ∧ (∀ t, w'.runs[j]? = some t → t.note.opened i) ∧
      ∀ (a : ℕ) p, (∀ t, w.runs[a]? = some t → t.note.opened p) → ∀ t, w'.runs[a]? = some t → t.note.opened p := by
  simp only [runs, if_false, Keygen.Bound.host]
  rcases e : w.runs[j]? with _ | u
  · exact ⟨_, w, rfl, fun t x => (by rw [e] at x; cases x), fun _ _ => id⟩
  have l := (List.getElem?_eq_some_iff.1 e).1
  simp only [if_neg hi]
  refine ⟨_, _, rfl, fun t x => ?_, fun a p old t x => ?_⟩
  · rw [List.getElem?_set_self l] at x; cases x; exact update_self ..
  by_cases y : j = a
  · subst y
    rw [List.getElem?_set_self l] at x; cases x
    show update u.note.opened i true p = true
    by_cases z : p = i
    · rw [z, update_self]
    · rw [update_of_ne z]; exact old u e
  · rw [List.getElem?_set_ne y] at x; exact old t x
theorem opened : Opened := fun W B C D T c keys strong A P Y => by
  obtain ⟨c₁, c₂, -⟩ := Joined.Witness.near c
  refine Code.leaves_bind (P := fun r => Sane C T c r.2 ∧ ∀ i ≠ c, ∀ t, r.2.runs[runOf c r.1.1 i]? = some t → t.note.opened i)
    (Nunatak.Engine.Keygen.Bind.leaves_and (Game.leaves_serve (sane_runs W P Y _) _ ⟨⟨rfl, by simp⟩, by simp⟩) ?_) ?_
  · unfold spoiled
    dsimp only
    rw [serve_seq]
    refine Code.leaves_bind (Code.leaves_true _) fun r _ => ?_
    obtain ⟨o, w, e, x, -⟩ := opens_eq (C := C) (T := T) (keys := keys) c₁ (runOf c r.1.1 (c + 1)) r.2
    obtain ⟨o', w', e', x', y⟩ := opens_eq (C := C) (T := T) (keys := keys) c₂ (runOf c r.1.1 (c + 2)) w
    rw [serve_seq, serve_call, e, pure_bind, serve_seq, serve_call, e', pure_bind]
    intro i hi
    rcases (by decide : ∀ c i : Party, i ≠ c → i = c + 1 ∨ i = c + 2) c i hi with rfl | rfl
    exacts [y _ _ x, x']
  rintro ⟨⟨j, x⟩, w⟩ ⟨s, o⟩
  dsimp only at s o ⊢
  rw [if_pos]
  · show ¬ w.broke = true
    simp [s.1.1]
  rintro ⟨⟨-, i, m, e, pa, no, -⟩, -⟩
  rw [List.getElem?_map] at e
  obtain ⟨u, eu, rfl⟩ := Option.map_eq_some_iff.1 e
  by_cases z : i = c
  · rw [z, s.2 u (List.mem_of_getElem? eu)] at pa; cases pa
  · exact no (o i z u eu)

end Refine.Nunatak.Joined.Bound.Witness
