import Refine.Nunatak.Proof.Joined.Runs
import Refine.Nunatak.Proof.Whole.StartJoint
import Refine.Nunatak.Proof.Whole.StartBase
import Refine.Nunatak.Proof.Whole.KeepSeeds
import Common.LowBits.Proof.GameMiss
/-! # The hand-over from the shares to the parties -/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 PairKey)
open _root_.Nunatak.Whole (Raw Agree BatchCall BatchReply corrupt piecesOf keyOf refusal)
open _root_.Nunatak.Whole.Bytes (RunCall RunReply realRuns)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine (b32Bytes)
open Refine.Nunatak.Engine.Exchange (padLen)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output sigOf)
open Refine.Nunatak.Whole (Joint Scene Ground Runs firstU noBooks below_inj the_eq)
open Refine.Nunatak.Code (Honest Alive Listed Approved noNotes value value_ok Logged)
open _root_.Nunatak.Engine (RandState)
open Refine.Nunatak.Batch (the)

theorem names_one {y} {k k' : Key} (a : Names y k) (b : Names y k') : k' = k := by
  obtain ⟨⟨ρ, A⟩, t⟩ := k
  obtain ⟨⟨ρ', A'⟩, t'⟩ := k'
  obtain ⟨e, e'⟩ := PK.encode_inj (a.2.1.symm.trans b.2.1)
  obtain rfl : ρ = ρ' := e
  obtain rfl : A = A' := a.1.trans b.1.symm
  have x : modq (low t) = modq (low t') := below_inj a.2.2 b.2.2
  have h : high t = high t' := e'
  rw [← LowBits.scaleUp_high_add_low t, ← LowBits.scaleUp_high_add_low t', h, x]
theorem pair_one {a b} {v v' : ModPair} (x : IsPair a b v) (y : IsPair a b v') : v' = v :=
  Prod.ext (below_inj y.1 x.1) (below_inj y.2 x.2)
theorem common_one {c u v} {K K' : Keys} (a : OneKey c u v K) (b : OneKey c u v K') : K' = K := by
  have d : ∀ c : Party, c + 1 ≠ c + 2 := by decide
  have pieces : K'.piece = K.piece ∧ K'.pair = K.pair := by
    constructor <;> funext J <;> by_cases e : J = c + 1
    · exact pair_one (a.2.1.2 J (e ▸ d c)).1 (b.2.1.2 J (e ▸ d c)).1
    · exact pair_one (a.1.2 J e).1 (b.1.2 J e).1
    · exact (b.2.1.2 J (e ▸ d c)).2.symm.trans (a.2.1.2 J (e ▸ d c)).2
    · exact (b.1.2 J e).2.symm.trans (a.1.2 J e).2
  have m : K'.a = K.a := congrArg Prod.fst (names_one a.1.1 b.1.1)
  have s : K'.s = K.s := by rw [a.2.2.1, b.2.2.1, pieces.1]
  cases K; cases K'; simp_all
theorem names_of {H y} {st : Keygen.State H} {sh} (S : Keygen.IsShare H y st sh) : the (Names y) = some sh.key :=
  the_eq S.key fun _ b => names_one S.key b

/-- The first state with parties that hold the key and no mark. -/
theorem joint_of {Y : Scene} (party : Party → Option nunatak.party.Party)
    (at' : ∀ p, Honest Y.c p → ((party p).isSome ↔ Alive Y.K) ∧ ∀ x ∈ party p, Tracks Y.C.O Y.K p x noNotes ⟨[], [], [], []⟩ ∧
      x.preparing = none ∧ x.seen.val = []) (reached : ∀ p, ∀ x ∈ party p, Reached Y.calling x) :
    Joint Y 0 ⟨party, fun _ => [], fun _ => [], ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, fun _ => [], [], [], [], false⟩ noBooks firstU := by
  have z {α : Type} {Q : α → Prop} : ∀ a ∈ ([] : List α), Q a := fun _ h => absurd h List.not_mem_nil
  have L : Listed ⟨[], [], [], []⟩ (fun _ => []) ⟨[], [], [], []⟩ :=
    ⟨by simp, by simp, by simp, by simp, by simp [State.find], by simp, by simp⟩
  have G : Ground Y firstU.1.1 ⟨[], [], [], []⟩ (fun _ => []) ⟨[], [], [], []⟩ := by
    constructor <;> first | exact L | exact z | exact rfl | exact fun _ _ => (if_neg List.not_mem_nil).symm
  have R : Whole.Runs Y firstU.1.1 := by
    constructor <;> first | exact z | exact .nil | exact ⟨z, z, z⟩ | exact ⟨z, z⟩
  refine ⟨⟨rfl, fun p hp => ⟨⟨rfl, rfl⟩, rfl, G, ⟨.nil, .nil⟩, by simp [firstU, RandState.init, State.find],
      by simp [Approved, noBooks, noNotes], ?_, by simp [noBooks, noNotes], by simp [firstU, RandState.init]⟩,
      fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨by simp [noBooks, noNotes], by simp [noBooks, noNotes], by simp [noBooks, noNotes],
        by simp [Logged, firstU, RandState.init]⟩, by simp [firstU, RandState.init, State.find], by simp [noBooks, noNotes]⟩,
    ⟨R, rfl⟩, fun p hp => ?_, nofun, ⟨le_rfl, fun _ => le_rfl⟩, reached⟩
  · obtain ⟨a, b⟩ := at' p hp
    show match party p with | none => _ | some x => _
    cases e : party p with
    | none => rw [e] at a; exact ⟨fun y => by simpa using a.2 y, rfl, by simp [firstU, RandState.init]⟩
    | some x => rw [e] at a b; exact ⟨a.1 rfl, (b x rfl).1⟩
  · obtain ⟨-, b⟩ := at' p hp
    show match party p with | some x => _ | none => _
    cases e : party p with
    | none => rfl
    | some x => rw [e] at b; exact ⟨by rw [(b x rfl).2.1]; trivial, by rw [(b x rfl).2.2]; rfl, nofun, nofun, nofun⟩

variable {B : Keygen.Hashes} {C : Keygen.Game.Outside B} {D : Whole.Outside} {T : Keygen.Game.Tables B × Whole.Tables} {c : Party}
  {h : Engine.Exchange.Coded} {rs : Held B} {k : ℕ} {R : Engine.Keygen.Run field (kem B) (Keygen.Game.Rec (Raw padLen))}
  {y y' : nunatak.keygen.Share} {u v : Engine.Keygen.Share} {n n' cs cs'}
  (d : rs[k]? = some R) (me : (R.party (c + 1)).me = c + 1) (me' : (R.party (c + 2)).me = c + 2)
  (S : Keygen.IsShare (Keygen.Game.hashes T.1 cs C n) y (R.party (c + 1)) u)
  (S' : Keygen.IsShare (Keygen.Game.hashes T.1 cs' C n') y' (R.party (c + 2)) v)
  (A : Agree c expandA u v) (same : copyAt rs k (c + 1) c = copyAt rs k (c + 2) c)
include d me me' A same
theorem of_key : Keygen.OfKey (Keygen.Game.hashes T.1 cs C n) (scene D T c h rs k u v).K (R.party (c + 1)) u ∧
    Keygen.OfKey (Keygen.Game.hashes T.1 cs' C n') (scene D T c h rs k u v).K (R.party (c + 2)) v := by
  have three : ∀ c p : Party, p ≠ c + 2 → p = c + 1 ∨ p = c := by decide
  have ne : ∀ c : Party, c ≠ c + 1 := by decide
  simp only [copyAt, d, Option.elim_some] at same
  refine ⟨⟨rfl, A.2.2.2.2.2.symm, fun p z => ?_⟩, congrArg Prod.fst A.1, A.2.2.2.2.2.symm.trans (congrArg Prod.snd A.1), fun p z => ?_⟩
  · rw [me] at z
    exact ⟨if_neg z, by simp only [scene, pairAt, copyAt, d, if_neg z, Option.elim_some]; rfl⟩
  · rw [me'] at z
    rcases three c p z with rfl | rfl
    · exact ⟨if_pos rfl, by simp only [scene, pairAt, copyAt, d, if_true, Option.elim_some]; rfl⟩
    · exact ⟨(if_neg (ne p)).trans A.2.2.1, by simp only [scene, pairAt, copyAt, d, if_neg (ne p), Option.elim_some, same]; rfl⟩
omit d me me' A same in
theorem part_of {H y} {st : Keygen.State H} {sh K p} (S : Keygen.IsShare H y st sh) (O : Keygen.OfKey H K st sh) (me : st.me = p) :
    PartOf K p y := by
  refine ⟨?_, fun J z => ⟨(O.2.2 J (me ▸ z)).1 ▸ (S.pieces J (me ▸ z)).1, (S.keys J).trans (O.2.2 J (me ▸ z)).2.symm⟩⟩
  rw [O.2.1, O.1]; exact S.key
include S S'
theorem common_of : the (OneKey c y y') = some (scene D T c h rs k u v).K := by
  have O := of_key (D := D) (h := h) (n := n) (n' := n') (cs := cs) (cs' := cs') (C := C) (T := T) d me me' A same
  have a : OneKey c y y' (scene D T c h rs k u v).K := ⟨part_of S O.1 me, part_of S' O.2 me', rfl, A.2.2.2.1, A.2.2.2.2.1⟩
  exact the_eq a fun _ b => common_one a b
theorem fair_of : (scene D T c h rs k u v).Fair := ⟨fun p => congrArg b32Bytes (ite_self _).symm, S.key.1⟩
theorem joint_hand (G : Keygen.Generates) (W : Words64) (P : Keygen.Game.Points B T.1) :
    Joint (scene D T c h rs k u v) 0 (handOver c y y') noBooks firstU := by
  have O := of_key (D := D) (h := h) (n := n) (n' := n') (cs := cs) (cs' := cs') (C := C) (T := T) d me me' A same
  have made {n cs y} {st : Keygen.State (Keygen.Game.hashes T.1 cs C n)} {sh p} (S : Keygen.IsShare _ y st sh)
      (O : Keygen.OfKey _ (scene D T c h rs k u v).K st sh) (me : st.me = p) :
      ∃ r, nunatak.party.Party.from_share y = .ok r ∧ (r.isSome ↔ Alive (scene D T c h rs k u v).K) ∧ ∀ x ∈ r,
        (Tracks D.O (scene D T c h rs k u v).K p x noNotes ⟨[], [], [], []⟩ ∧ x.preparing = none ∧ x.seen.val = []) ∧
        Reached (scene D T c h rs k u v).calling x := by
    obtain ⟨r, run, a, b⟩ := WP.spec_imp_exists ((@G W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.2.1 D.O _ y st sh noNotes S O rfl rfl)
    have t := part_of S O me
    refine ⟨r, run, a, fun x hx => ⟨⟨me ▸ (b x hx).1, (b x hx).2.2.2.2⟩, ?_⟩⟩
    obtain rfl : r = some x := hx
    exact .share ⟨_, p, S.party.trans (congrArg _ me), t.2, t.1.2.1, t.1.2.2, t.1.1⟩ run
  obtain ⟨r, e, a⟩ := made S O.1 me
  obtain ⟨r', e', a'⟩ := made S' O.2 me'
  have pick (p : Party) : value (nunatak.party.Party.from_share (if p = c + 1 then y else y')) = some (if p = c + 1 then r else r') := by
    split
    · rw [e, value_ok]
    · rw [e', value_ok]
  have three : ∀ c p : Party, p ≠ c → p ≠ c + 1 → p = c + 2 := by decide
  unfold handOver
  simp only [pick, reduceCtorEq, exists_false, decide_false, Option.join_some]
  refine joint_of _ (fun p hp => ?_) fun p x hx => ?_
  · have z : p ≠ c := fun e => hp ⟨rfl, e.symm⟩
    rw [if_neg z]
    by_cases o : p = c + 1
    · rw [if_pos o, o]; exact ⟨a.1, fun x hx => (a.2 x hx).1⟩
    · rw [if_neg o, three c p z o]; exact ⟨a'.1, fun x hx => (a'.2 x hx).1⟩
  · split at hx
    · cases hx
    split at hx
    exacts [(a.2 x hx).2, (a'.2 x hx).2]

end Refine.Nunatak.Joined
