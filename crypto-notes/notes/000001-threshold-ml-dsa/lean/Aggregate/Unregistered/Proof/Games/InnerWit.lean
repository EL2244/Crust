import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Inner.Proof.GameBase.Wit
import Aggregate.Unregistered.Proof.Games.InnerShape
import Aggregate.Unregistered.Proof.Games.MessageWit
/-! # Witnesses for the game of the inner proof for unregistered keys

This module checks that the statements on the inner verifier for unregistered keys (section 5 of specs/unregistered-keys.md)
are not vacuous. It builds a small instance `TL`, `baseL`, `FL` with finitely many inputs of the hash. Under the
hypothesis `InnerPinsStmt`, `ok_witness` shows that the hypotheses of `InnerEndStmt` hold together on this instance
for each pinned size class, each count s with 16 < s <= 2^nu and all digest words. -/
open Aggregate.Iop.Fields Compressed


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.InnerGame.Any

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner.Open
open Aggregate.Iop.Inner hiding Parts Rm leafItem packB
open Aggregate.Iop.Inner.Any (Parts Rm leafItem packB pinnedClasses cols₁ any6 any8 any10)
open Aggregate.Iop.FoldGame.Any (Pair caps foldGame Rooms)
open Aggregate.Iop.Fields (K E4)

open Aggregate.Circuit.Unregistered.Gm.Wit (key muW)

attribute [local irreducible] positions key

variable {T : Sorts} {U Y : Type} (L : Reader T U Y)

variable [Inhabited T.Ws] [Fintype Y] [Nonempty Y]

/-- These are the sorts of the witness instance. A hashed input is either a list of at most 1008 Boolean entries or a row
of 342 words, and it carries one of three labels. Three sorts, among them the values of the hash, are `Stream`, the
tag of a start and a signer's message are Booleans, and the salt and the message of a round are `Unit`. -/
abbrev TL : Sorts :=
  ⟨Unit, Bool, Fin 3, {l : List Bool // l.length ≤ 1008} ⊕ (Fin 342 → Word), Unit, Stream,
    Stream, Stream, Bool⟩

instance : Inhabited TL.Ws := ⟨.inr 0⟩

instance : Finite TL.Ws :=
  have : Finite {l : List Bool // l.length ≤ 1008} := (List.finite_length_le Bool 1008).to_subtype
  (inferInstance : Finite ({l : List Bool // l.length ≤ 1008} ⊕ (Fin 342 → Word)))

theorem finite_cells : Finite (Cell TL) :=
  Finite.of_surjective
    (fun x : (Fin 3 × TL.Ws) ⊕ Bool ⊕ Stream => match x with
      | .inl w => (.hash () w.1 w.2 : Cell TL)
      | .inr (.inl s) => .start ⟨(), s, ()⟩
      | .inr (.inr p) => .step p ()) fun c => match c with
    | .hash _ l w => ⟨.inl (l, w), rfl⟩
    | .start ⟨_, s, _⟩ => ⟨.inr (.inl s), rfl⟩
    | .step k _ => ⟨.inr (.inr k), rfl⟩

/-- The base game over `TL`, in which lists are hashed under label 0. A list of at most 1008 entries is encoded as itself,
and a longer list as the zero row. Every predicate of the game is false, its first two maps are the identity, and its
other maps are constantly zero, empty or `none`. -/
def frameL : Game TL :=
  ⟨id, id, fun _ => 0, 0, fun ρ => if h : ρ.length ≤ 1008 then .inl ⟨ρ, h⟩ else default,
    fun _ => False, fun _ => 0, fun _ => 0, fun _ => [], fun _ _ => none, fun _ => [], fun _ => [],
    fun _ _ => False, fun _ _ => False, fun _ => False, fun _ => False, fun _ _ => False,
    fun _ => False, fun _ => 0, fun _ _ _ => False, fun _ _ _ => False⟩

/-- The game `frameL` extended with keys, which are hashed under label 2. An input counts as a key exactly if it is a row,
and every entry names the key digest 0. All further predicates are false. -/
def baseL : GameK TL :=
  ⟨frameL, 2, fun w => w.isRight, fun _ => 0, fun _ => False, fun _ _ => False, fun _ => False, fun _ _ _ => False,
    fun _ _ _ => False⟩

/-- The reader of the fold of claims over `TL`, with tag `false`, one system and a map from streams to `E4` that gives
uniform challenges. The system carries the sizes of system 13 in section 6 of specs/unregistered-keys.md
(MU = 20, MR = 19, nu = 8, one inner proof, cut = 294912). A row f reads as its 342 words and as the key `key (f 0 =
1)`, while a list reads as the empty key and, for each entry t, as seven zero words followed by the words of `muW t`. -/
noncomputable def FL : FoldGame.Any.Reader TL E4 :=
  ⟨false, [⟨0, 20, 19, 20, 8, 1, 20, 8, 294912, [], Finset.univ⟩], fun _ => none, fun _ => 0,
    (takes bitsE (by norm_num)).choose, algebraMap K E4 Circuit.xK,
    fun w => w.elim (fun _ => []) fun f => key (f 0 = 1), muW, fun _ => List.replicate 7 0,
    fun w => w.elim (fun ρ => ρ.1.flatMap fun t => List.replicate 7 0 ++ FoldGame.Any.muWords (muW t))
      fun f => List.ofFn fun i => BitVec.ofNat 64 (f i).val⟩

theorem FL_ok : FL.Ok baseL caps 1008 := by
  refine ⟨fun e => ?_, ⟨fun t => by cases t <;> rfl, fun ρ ρ' h h' e => ?_⟩,
    fun _ h _ h' _ => (List.mem_singleton.1 h).trans (List.mem_singleton.1 h').symm, fun s hs => ?_⟩
  · have h := congrArg (fun μ => Pr μ {e}) (takes bitsE (by norm_num)).choose_spec
    simp only [Pr_map, Pr_uniform_eq_chance] at h
    have h0 : ∀ {C : Type} [Fintype C] (B : Set C), (0 : ℝ) ≤ (chance B : ℚ) := fun B => by
      unfold chance; positivity
    rw [ENNReal.ofReal_eq_ofReal_iff (h0 _) (h0 _)] at h
    exact (Rat.cast_injective h).trans (chance_one e)
  · have := e
    simp only [baseL, frameL, dif_pos h, dif_pos h', Sum.inl.injEq, Subtype.mk.injEq] at this
    exact this
  · obtain rfl := List.mem_singleton.1 hs
    refine ⟨⟨by simp, by simp, by simp, by simp, by simp, ⟨le_rfl, by norm_num, fun _ h => by cases h⟩,
      fun _ _ => Finset.mem_univ _⟩, ?_, by norm_num [caps], by norm_num⟩
    rw [Top.card_E4]
    norm_num [caps]

theorem ok_witness (hp : InnerPinsStmt) : ∀ c ∈ pinnedClasses, ∀ s, 16 < s → s ≤ 2 ^ c.1.n →
    ∀ (clear : ℕ → ℕ → BitVec 64) (e4 : (Fin 4 → K) → E4),
    ∃ L : Reader TL Unit Stream, L.e4 = e4 ∧ ⟨c.1, c.2.rm β s, cols₁, clear⟩ ∈ L.head ⟨(), true, ()⟩ ∧
      Uniform baseL.frame L.stream caps ∧ L.Reads FL baseL ∧ L.AtPins ∧ FL.Ok baseL caps 1008 ∧
      Finite (Cell TL) := by
  intro c hc s h16 hs clear e4
  let h : Head := ⟨c.1, c.2.rm β s, cols₁, clear⟩
  let b : Labels TL := ⟨fun _ => 1, fun _ => 1, 1, 1⟩
  let R : (List (Entry TL) → FlatQ Unit Stream TL.Ws (List (Leaving E4))) → Reader TL Unit Stream := fun q =>
    ⟨fun st => if st.tag = true then some h else none, fun _ => 0, b, fun _ => q,
      fun _ _ => (), id, fun _ _ _ => [], e4, default⟩
  have only : ∀ (st : Start TL) h', h' ∈ (if st.tag = true then some h else none) → st.tag = true ∧ h = h' :=
    fun st h' hh' => by
      by_cases ht : st.tag = true
      · exact ⟨ht, Option.some.inj ((if_pos ht).symm.trans hh')⟩
      · exact absurd ((if_neg ht).symm.trans hh') (by simp)
  have pins : ∀ q, (R q).AtPins := fun q st h' hh' => by
    obtain ⟨-, rfl⟩ := only st h' hh'
    exact ⟨c, hc, s, h16, hs, rfl, rfl, rfl⟩
  have hP : Pinned h.blank := (hp TL _ _ (R fun _ => .done none) (pins _) ⟨(), true, ()⟩ h rfl).1
  choose q hq using fun ρ : List (Entry TL) => (inner_shape.1 TL TL.Ws (wordOfCell FL) e4 b h (FL.pairs ρ) 0 0
    hP).2.2.2.1 Unit
  refine ⟨R q, rfl, rfl, ⟨small_stream 448 (by norm_num), small_stream 507 (by norm_num), chance_one,
      fun _ => Nat.zero_le _⟩, ⟨by decide, fun n lab hl => ?_, fun st h' hh' => ?_⟩, pins q, FL_ok, finite_cells⟩
  · obtain rfl : lab = 1 := by simpa [R, b] using hl
    exact ⟨by decide, by decide⟩
  · obtain ⟨ht, rfl⟩ := only st h' hh'
    exact ⟨by rw [ht]; decide, hq⟩

end Aggregate.Iop.InnerGame.Any
