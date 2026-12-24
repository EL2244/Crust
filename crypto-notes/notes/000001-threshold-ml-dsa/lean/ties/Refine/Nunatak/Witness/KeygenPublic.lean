import Refine.Nunatak.Statement.JoinedPublic
import Refine.Nunatak.Statement.KeygenBound
import Refine.Nunatak.Witness.KeygenRead
import Refine.Nunatak.Witness.JoinedKmac
/-!
# The premises of the games on the public calls can be met

The outside calls of the standing witnesses stay, apart from the digest of a run, which no longer reads a table. Three keys of
one byte each stand for the identity keys.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen Game
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Labels (streamsOf Within wireDesign kmac)
open _root_.Nunatak.Whole (rawOf)
open Refine.Nunatak.Engine
open Refine.Nunatak.Engine.Exchange (padLen)

/-- **The premises hold together** at constant hashes, with an ML-KEM that never fails and some function in place of KMAC. -/
def PublicMet : Prop := ∃ (B : Hashes) (_ : Linked.Outside B) (keys : Linked.Identity) (D : Whole.Outside) (e : B32 ≃ GF) (K : _)
  (kg : _), Linked.Keyed keys ∧ Takes B ∧ Correct B ∧ Coded ∧ Joined.Reads (B := B) D e e K kg
/-- **They hold at the design's hashes of key generation**, under the premises of Together and TogetherRead. -/
def PublicTogether : Prop := AmpleKeygen → ∀ (X : nunatak.Ext) pk en de, @KemRuns X pk en de →
  (∀ seed m : Bytes, seed.length = 64 → m.length = 32 → en (pk seed) m ≠ none) →
  (∀ ek m m' : Bytes, m.length = 32 → m'.length = 32 → en ek m = none → en ek m' = none) →
  ∃ B keys kg, IsDesign B pk en de ∧ Nonempty (Linked.Outside B) ∧ Linked.Keyed keys ∧ Takes B ∧ Coded ∧
    Game.Expands B (streams B) ∧ Game.Expands B (Nunatak.Whole.Bytes.joint padLen kmac kg) ∧
    ∀ (e : B32 ≃ GF) k s, Within (F := gfField) e (streamsOf (rawOf padLen kmac k s).1) →
      (Nunatak.Engine.Keygen.Wire.readBy (reading e) (Nunatak.Whole.Bytes.joint padLen kmac kg) k (.inl s)).1.1 =
        wireDesign (F := gfField) (M := etaMac) e e padLen kmac k s
/-- **They hold at KMAC, the design's hashes and the crate's bodies for signing**, under the premises of MetAtKmac. -/
def PublicAtKmac : Prop := AmpleEngine → AmpleKeygen → (Injective fun k => (rawOf padLen kmac k 0).1) →
  ∀ (X : nunatak.Ext) pk en de, @KemRuns X pk en de →
  (∀ seed m : Bytes, seed.length = 64 → m.length = 32 → en (pk seed) m ≠ none) →
  (∀ ek m m' : Bytes, m.length = 32 → m'.length = 32 → en ek m = none → en ek m' = none) →
  ∃ (B : Hashes) (_ : Linked.Outside B) (keys : Linked.Identity) (D : Whole.Outside) (e : B32 ≃ GF) (kg : _),
    IsDesign B pk en de ∧ Linked.Keyed keys ∧ D.sign = made X ∧ D.O = realOracles ∧ Joined.Reads (B := B) D e e kmac kg ∧
    Joined.AtKmac B D e e

variable {B : Hashes}
def IsRun (x : Bytes) : Prop := ascii "nunatak/keygen-run" <+: x
theorem request_no_run (ρ : Roles) (y : Bytes) : ¬ IsRun (ascii "nunatak/keygen" ++ [.ofNat 256 (3 * ρ 0 + ρ 1)] ++ y) := by
  rintro ⟨t, e⟩
  have a : ascii "nunatak/keygen-run" = ascii "nunatak/keygen" ++ 45 :: ascii "run" := by decide +kernel
  rw [a, List.append_assoc, List.append_assoc] at e
  have x : 45 = (3 * (ρ 0).val + (ρ 1).val) % 256 := congrArg Fin.val (List.cons.inj (List.append_cancel_left e)).1
  have := (ρ 0).2; have := (ρ 1).2
  rw [Nat.mod_eq_of_lt (by omega)] at x
  omega
def publicHashes (T : Tables B) (n : Str32) (cs : Party → (kem B).Coins) : Hashes :=
  { hashes T n cs with sha x := if IsRun x then B.sha x else (hashes T n cs).sha x }
def publicCalls (T : Tables B) (n : Str32) (cs : Party → (kem B).Coins) (K : nunatak.Ext) : nunatak.Ext :=
  { calls T n cs K with hash_sid := fun x => if IsRun (bytes x.val) then K.hash_sid x else (calls T n cs K).hash_sid x }
/-- **A value of Linked.Outside.** -/
def publicOutside (K : nunatak.Ext) (R : @Runs K B) : Linked.Outside B where
  X T n cs := publicCalls T n cs K
  H := publicHashes
  runs T n cs P := by
    have r := calls_run T n cs K R P
    let X := calls T n cs K
    let H := onto B (hashes T n cs)
    refine @Runs.mk (publicCalls T n cs K) (onto B (publicHashes T n cs)) (@Runs.stream X H r) (fun x => ?_) (@Runs.digest X H r) (@Runs.mac X H r) (@Runs.weights X H r)
      (@Runs.head X H r) (@Runs.point X H r) (@Runs.hedge X H r) (@Runs.coins X H r) (@Runs.sizes X H r) (@Runs.publicKey X H r)
      (@Runs.encaps X H r) (@Runs.decaps X H r) (@Runs.belowQ X H r) (@Runs.below X H r) (@Runs.plenty X H r)
    show spec (ite (IsRun (bytes x.val)) _ _) fun r : Std.Array U8 64#usize => bytes r.val = ite (IsRun (bytes x.val)) _ _
    split
    exacts [@Runs.sha K B R x, @Runs.sha (calls T n cs K) _ r x]
  tables T n cs x h := by
    refine Eq.trans ?_ (hashes_tables T n cs x (proper_iff.1 ((proper_iff (H := onto B (publicHashes T n cs))).2 h)))
    cases x with
    | sha ρ b₀ b₁ => exact congrArg read64 (if_neg (by rw [List.append_assoc]; exact request_no_run ρ _))
    | _ => rfl
  records := hashes_records
  links T n cs := ⟨((outside K R).links T n cs).1, fun st r i j tag x l => by
    refine Eq.trans ?_ (((outside K R).links T n cs).2 st r i j tag x l)
    have e : (publicHashes T n cs).sha (str64 st.sid ++ tag) = (hashes T n cs).sha (str64 st.sid ++ tag) := by
      show ite _ _ _ = _
      split
      · exact (if_pos (by simp [str64_length, l])).symm
      · rfl
    exact congrArg (fun s => x.mapIdx fun m b => b ^^^ (hashes T n cs).str (str32 (st.keys (third i j))) s (label "pad") (3 * r + i) m) e⟩
  own := (outside K R).own
  digest _ _ _ x := if_pos ⟨x, rfl⟩
/-- The keys 0, 1 and 2, of one byte each. -/
def threeKeys : Linked.Identity :=
  let key (b : U8) : alloc.vec.Vec U8 := .from [b] (by simp; scalar_tac)
  Array.make 3#usize [key 0#u8, key 1#u8, key 2#u8]
theorem threeKeys_keyed : Linked.Keyed threeKeys := by
  have e : identityKeys threeKeys = fun p => [.ofNat 256 p.val] := funext fun p => by
    rcases Honest.three_cases p with rfl | rfl | rfl <;> rfl
  unfold Linked.Keyed Distinct
  rw [e]
  exact ⟨⟨by decide, by decide⟩, fun _ => by simp⟩
theorem publicMet : PublicMet := by
  obtain ⟨e, h⟩ := isBits
  obtain ⟨D, -, -, f⟩ := outside_of h (table_runs someTables Whole.noPlan [] (Joined.Witness.shown e))
    (table_defined someTables Whole.noPlan [] (Joined.Witness.shown e))
    (str := fun _ _ _ _ _ => 255) (fun _ _ _ _ => (WP.spec_ok _).2 ones_gives) fun _ _ _ _ => ones_pointed
  exact ⟨_, publicOutside _ (runs D.sign), threeKeys, D, e, Joined.Witness.showing, Joined.Witness.records _,
    threeKeys_keyed, takes, fun _ _ => rfl, coded, takes,
    Joined.Witness.expands _ fun _ _ => by simp [HH], f.trans (Joined.Witness.shown_eq e).symm, Joined.Witness.showing_one⟩
theorem designed (A : AmpleKeygen) (X : nunatak.Ext) (pk en de) (h : @KemRuns X pk en de)
    (a : ∀ seed m : Bytes, seed.length = 64 → m.length = 32 → en (pk seed) m ≠ none)
    (b : ∀ ek m m' : Bytes, m.length = 32 → m'.length = 32 → en ek m = none → en ek m' = none) :
    ∃ B, IsDesign B pk en de ∧ Nonempty (Linked.Outside B) ∧ Takes B ∧ ∀ x, (B.sha x).length = 64 := by
  obtain ⟨H, R, d⟩ := keygenJoins A X pk en de h
  refine ⟨H, d, ⟨publicOutside _ R⟩, ⟨fun s m => ?_, fun ek m m' => ?_⟩, fun x => ?_⟩
  · rw [d.kem.1, d.kem.2.1]; exact a s m
  · rw [d.kem.2.1]; exact b ek m m'
  · rw [d.sha]; simp [Fips204.Keccak.sha3]
theorem publicTogether : PublicTogether := fun A X pk en de h a b => by
  obtain ⟨B, d, o, t, l⟩ := designed A X pk en de h a b
  refine ⟨B, threeKeys, Joined.Witness.records B, d, o, threeKeys_keyed, t, coded,
    ⟨fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ _ => l _⟩, Joined.Witness.expands _ fun _ _ => l _, fun e k s w => ?_⟩
  have y := (Nunatak.Whole.exact gfField etaMac e e padLen).2 kmac k s
  exact Prod.ext (y.1 w) y.2
theorem publicAtKmac : PublicAtKmac := fun A A' one X pk en de h a b => by
  obtain ⟨B, d, ⟨C⟩, t, l⟩ := designed A' X pk en de h a b
  obtain ⟨e, i⟩ := isBits
  obtain ⟨D, s, o, f⟩ := (served A X).game e i
  exact ⟨B, C, threeKeys, D, e, Joined.Witness.records B, d, threeKeys_keyed, s, o,
    ⟨t, Joined.Witness.expands _ fun _ _ => l _, f, one⟩, d.str, f, t, fun _ _ => l _, one⟩

end Refine.Nunatak.Keygen.Witness
