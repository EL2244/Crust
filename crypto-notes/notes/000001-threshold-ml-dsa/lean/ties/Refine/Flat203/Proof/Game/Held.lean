import Refine.Flat203.Proof.Game.Cells
import Refine.Flat.Proof.Game.Count
import Refine.Flat.Proof.Game.Shown
import Refine.Flat203.Statement.Held
import Aggregate.Flat3.Main
import Aggregate.Half.Main
/-! # The games on the forms on held keys at 203 bits -/
noncomputable section
namespace Refine.Flat203
open Aeneas Aeneas.Std Classical Common Finset _root_.Aggregate _root_.Aggregate.Form Refine.Flat aggregate_flat_verify_203
open Refine.Aggregate (Sha Block bytes slice)
open Aggregate.Flat3 (Val)
open Aggregate.Flat (Addr addr Table)
open Aggregate.Flat.Ring (Stream)

attribute [local irreducible] Accepts

theorem keys_le (y : Play) : y.keys.length ≤ 1024 := by
  unfold Play.keys
  split
  · simpa using ‹_›
  · simp
theorem holdable_keys {y : Play} (h : Holdable y.keys) : Holdable (y.list.val.map fun k => bytes k.val) := by
  unfold Play.keys at h
  split at h
  · exact h
  · exact absurd h.1 (by decide)

/-! ## The checks read the table at the signers' addresses alone -/

theorem digestOf_cut (M : Table) (x : Aggregate.Flat.Shown) (y mu ct) :
    Aggregate.Flat3.digestOf y (x.cut M) #x.signers (fun j => x.key (x.index j)) mu ct =
      Aggregate.Flat3.digestOf y M #x.signers (fun j => x.key (x.index j)) mu ct := by
  unfold Aggregate.Flat3.digestOf
  dsimp only
  congr 1
  funext h j t
  exact if_ctx_congr Iff.rfl (fun hj => by rw [cut_index x M hj]) fun _ => rfl
theorem whole_cut (M : Table) (x : Aggregate.Flat.Shown) (π) :
    Aggregate.Flat3.system.verify (x.cut M, x) π = Aggregate.Flat3.system.verify (M, x) π := by
  refine verify_congr Aggregate.Flat3.core _ _ π rfl rfl rfl (funext fun id => ?_)
  simp only [Aggregate.Flat3.verify, digestOf_cut]
theorem half_cut (M : Table) (x : Aggregate.Half.Shown) (π) :
    Aggregate.Half.system.verify (x.cut M, x) π = Aggregate.Half.system.verify (M, x) π := by
  refine verify_congr Aggregate.Half.core _ _ π rfl rfl rfl (funext fun id => ?_)
  simp only [Aggregate.Half.verify, Aggregate.Half.dataOf, digestOf_cut M x.toShown]
theorem passed_half {y : Play} {G : In → Val} {T : Addr → Stream}
    (h : Passed y.keys (textOf y.messages) (bytes y.object.val) G T .Half) :
    Accepts G (Aggregate.Half.system.verify (Streams.matrices Aggregate.Flat.Ring.source T, y.half.1) y.half.2) := by
  simp only [Passed] at h
  unfold Play.half
  exact h
theorem half_rel {M : Table} {x : Aggregate.Half.Shown} {w} (h : Aggregate.Half.system.rel (M, x) w) : x.Holds M w := by
  unfold Aggregate.Half.system Outer.Compiled.system at h
  dsimp only at h
  exact h
theorem half_admitted {b T} (x : Aggregate.Half.Shown) (hk : #x.signers ≤ 1024) (h : Placed T x.keys x.signers) (l) :
    (halfD b).admitted T l x := admitted_of x.toShown hk h
theorem half_asserts {b} (y : Play) : (halfD b).asserts y.half.1 = ((signersOf y.keys.length (bytes y.object.val)).sort (· ≤ ·)).map
    fun i => (y.keys.getD i [], textOf y.messages i) := rfl
theorem half_sound {b G T} (z : Aggregate.Half.Shown × List Iop.Word)
    (h : Accepts G (Aggregate.Half.system.verify (Streams.matrices Aggregate.Flat.Ring.source T, z.1) z.2)) (s) :
    Accepts G ((halfD b).proof.verify ((halfD b).stmt T s z.1) z.2) := (congrArg (Accepts G) (half_cut _ _ _)).mpr h

section
variable (holds : Holds) (listed : Listed) (verifies : Verifies) {h : Sha} {G : In → Val} {T : Addr → Stream}
  (hf : cells.withStreams.Frames h (both G T))
include holds listed verifies hf

theorem code_spec (form : pins.Form) (y : Play) : ∃ r, code form h y = .ok r ∧ ∀ pairs ∈ r,
    let s := signersOf y.keys.length (bytes y.object.val)
    pairs = (s.sort (· ≤ ·)).map (fun i => (y.keys.getD i [], textOf y.messages i)) ∧ Placed T y.keys s ∧
      Passed y.keys (textOf y.messages) (bytes y.object.val) G T form := by
  let X : Ext := ⟨h, slice Tables.terms, slice Tables.constants⟩
  have hu : Under X G T := ⟨terms_slice, constants_slice, hf⟩
  obtain ⟨o, e, ho⟩ := WP.spec_imp_exists (holds G T hu Unit ⟨⟩ () y.list)
  unfold code
  dsimp only
  rw [e]
  cases o with
  | Err _ => exact ⟨none, bind_ok _ _, nofun⟩
  | Ok kept =>
    have hk : y.keys = y.list.val.map fun k => bytes k.val := if_pos (by simpa using ho.1.2.1)
    rw [← hk] at ho
    obtain ⟨v, e', hv⟩ := WP.spec_imp_exists (verifies G T hu _ kept ho _ Unit own ⟨⟩ () y.messages _ _ form y.object (listed _ _))
    simp only [bind_ok]
    rw [e']
    cases v with
    | Err _ => exact ⟨none, bind_ok _ _, nofun⟩
    | Ok indices =>
      refine ⟨_, bind_ok _ _, ?_⟩
      rintro _ ⟨rfl⟩
      obtain ⟨a, b⟩ := verdict_accepted hv.1
      exact ⟨pairs_of hv.2 fun i => (y.keys.getD i [], textOf y.messages i), a, b⟩

theorem code_eq (form : pins.Form) (y : Play) : let o := bytes y.object.val; let s := signersOf y.keys.length o
    code form h y = .ok (if Holdable y.keys ∧ verdict y.keys.length o (countOf y.messages) (Placed T y.keys s)
      (Passed y.keys (textOf y.messages) o G T form) = .accepted
    then some ((s.sort (· ≤ ·)).map fun i => (y.keys.getD i [], textOf y.messages i)) else none) := by
  let X : Ext := ⟨h, slice Tables.terms, slice Tables.constants⟩
  have hu : Under X G T := ⟨terms_slice, constants_slice, hf⟩
  obtain ⟨o, e, ho⟩ := WP.spec_imp_exists (holds G T hu Unit ⟨⟩ () y.list)
  unfold code
  dsimp only
  rw [e]
  cases o with
  | Err _ => exact (bind_ok _ _).trans (by rw [if_neg fun c => ho.2 (holdable_keys c.1)])
  | Ok kept =>
    have hk : y.keys = y.list.val.map fun k => bytes k.val := if_pos (by simpa using ho.1.2.1)
    rw [← hk] at ho
    obtain ⟨v, e', hv⟩ := WP.spec_imp_exists (verifies G T hu _ kept ho _ Unit own ⟨⟩ () y.messages _ _ form y.object (listed _ _))
    simp only [bind_ok]
    rw [e']
    cases v with
    | Err x =>
      refine (bind_ok _ _).trans (congrArg Result.ok (if_neg fun c => ?_).symm)
      cases x <;> first | exact hv | exact nomatch c.2.symm.trans hv
    | Ok indices =>
      refine (bind_ok _ _).trans (congrArg Result.ok ((if_pos (And.intro ho.1 hv.1)).trans ?_).symm)
      exact congrArg some (pairs_of hv.2 fun i => (y.keys.getD i [], textOf y.messages i)).symm

variable {b : Fips204.Bound}
theorem sound_wholeD : Sound (F := wholeD b) (code .Whole) Play.whole h G T := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec holds listed verifies hf .Whole y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, a, c⟩ := hr pairs hp
  refine ⟨fun _ => admitted_of y.whole.1 ((card_signers _ _).trans (keys_le y)) a, fun _ => ?_, fun _ => id⟩
  exact (congrArg (Accepts G) (whole_cut _ _ _)).mpr c
theorem sound_wholeE (t) : Sound (F := wholeE b T) (code .Whole) Play.whole h G t := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec holds listed verifies hf .Whole y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, -, c⟩ := hr pairs hp
  exact ⟨fun _ => trivial, fun _ => c, fun _ => id⟩
theorem sound_halfD : Sound (F := halfD b) (code .Half) Play.half h G T := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec holds listed verifies hf .Half y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, a, c⟩ := hr pairs hp
  refine ⟨half_admitted y.half.1 ((card_signers _ _).trans (keys_le y)) a, ?_, ?_⟩
  · exact half_sound y.half (passed_half c)
  · rewrite [half_asserts]; exact fun _ => id
theorem sound_halfE (t) : Sound (F := halfE b T) (code .Half) Play.half h G t := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec holds listed verifies hf .Half y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, -, c⟩ := hr pairs hp
  exact ⟨fun _ => trivial, fun _ => c, fun _ => id⟩
end

theorem refined_of (holds : Holds) (listed : Listed) (verifies : Verifies) : Refined :=
  fun form _ _ _ hf y => code_eq holds listed verifies hf form y

theorem carried_of (holds : Holds) (listed : Listed) (verifies : Verifies) : Carried := by
  intro b U r sha
  have hf (G : In → Val) (T : Addr → Stream) : cells.withStreams.Frames (sha G T) (both G T) := apart.2 (both G T) r
  refine ⟨@fun _ A => ?_, @fun T _ A => ?_, @fun _ A => ?_, @fun T _ A => ?_⟩
  · exact cells_le (F := wholeD b) (fun G T => sound_wholeD holds listed verifies (hf G T)) A
  · exact cells_le (F := wholeE b T) (fun G t => sound_wholeE holds listed verifies (hf G T) t) A
  · exact cells_le (F := halfD b) (fun G T => sound_halfD holds listed verifies (hf G T)) A
  · exact cells_le (F := halfE b T) (fun G t => sound_halfE holds listed verifies (hf G T) t) A

theorem wholeBound_of (holds : Holds) (listed : Listed) (verifies : Verifies) : WholeBound := by
  intro b U n _ _
  let i : Fintype In := inferInstance
  refine ⟨fun A hA => ?_, fun T A hA => ?_⟩
  · let _ : Fintype (wholeD b).proof.In := i
    have whole (pk T s) : (readingWhole A).whole pk T s = relayed Play.whole cells.withStreams (fun c => call (Sum.inl c))
        (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) A pk := by
      refine (relayed_via _ _ _ (Lazy.fromTable T) A pk).trans ?_
      congr 1
      funext z
      cases z <;> rfl
    have le := bytes_le (F := wholeD b) cells.withStreams
      (fun T => Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) (fun G T => both G T)
      (fun _ _ z => by cases z <;> rfl) (sha := id) (unif_read cells_inj cells_width _ _ _ _)
      (fun G T r => sound_wholeD holds listed verifies (apart.2 (both G T) r)) A _ whole
    have hashes : Hashes (readingWhole A).whole n := fun pk T s => by
      rw [whole]
      refine relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk)
      · exact ⟨le_rfl, fun _ => trivial⟩
      · cases z
        · exact ⟨le_rfl, fun _ => trivial⟩
        · trivial
    have reads : (readingWhole A).Reads Aggregate.Flat.Shown.places n 1024 := fun pk _ => by
      refine ⟨relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk), relayed_leaves _ _ _ (fun y => (places_length _).trans_le ((card_signers _ _).trans (keys_le y))) A pk⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
      · cases z
        · exact ⟨Nat.zero_le 1, fun _ => trivial⟩
        · exact ⟨le_rfl, fun _ => trivial⟩
    obtain ⟨h1, h2, h3⟩ := (Aggregate.Flat3.classical b).2 U n n (readingWhole A) hashes
    exact ⟨le.trans h1, le.trans h2, h3 reads⟩
  · let _ : Fintype (wholeE b T).proof.In := i
    refine le_trans (bytes_le (F := wholeE b T) cells.withStreams
      (fun _ => Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) (fun G _ => both G T)
      (fun _ _ z => by cases z <;> rfl) (unif_fixed cells_inj cells_width _ _ _ T)
      (fun G t r => sound_wholeE holds listed verifies (apart.2 (both G T) r) t) A (fixedWhole T A) fun _ _ _ => rfl) ?_
    refine ((Aggregate.Flat3.classical b).1 U n).2 _ (fixedWhole T A) fun pk _ _ => relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases z
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial

theorem halfBound_of (holds : Holds) (listed : Listed) (verifies : Verifies) : HalfBound := by
  intro b U n _ _
  let i : Fintype In := inferInstance
  refine ⟨fun A hA => ?_, fun T A hA => ?_⟩
  · let _ : Fintype (halfD b).proof.In := i
    have whole (pk T s) : (readingHalf A).whole pk T s = relayed Play.half cells.withStreams (fun c => call (Sum.inl c))
        (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) A pk := by
      refine (relayed_via _ _ _ (Lazy.fromTable T) A pk).trans ?_
      congr 1
      funext z
      cases z <;> rfl
    have le := bytes_le (F := halfD b) cells.withStreams
      (fun T => Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) (fun G T => both G T)
      (fun _ _ z => by cases z <;> rfl) (sha := id) (unif_read cells_inj cells_width _ _ _ _)
      (fun G T r => sound_halfD holds listed verifies (apart.2 (both G T) r)) A _ whole
    have hashes : Hashes (readingHalf A).whole n := fun pk T s => by
      rw [whole]
      refine relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk)
      · exact ⟨le_rfl, fun _ => trivial⟩
      · cases z
        · exact ⟨le_rfl, fun _ => trivial⟩
        · trivial
    have reads : (readingHalf A).Reads (fun x : Aggregate.Half.Shown => x.places) n 1024 := fun pk _ => by
      refine ⟨relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk), relayed_leaves _ _ _ (fun y => (places_length _).trans_le ((card_signers _ _).trans (keys_le y))) A pk⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
      · cases z
        · exact ⟨Nat.zero_le 1, fun _ => trivial⟩
        · exact ⟨le_rfl, fun _ => trivial⟩
    obtain ⟨h1, h2, h3⟩ := Aggregate.Half.onDemand b U n n (readingHalf A) hashes
    exact ⟨le.trans h1, le.trans h2, h3 reads⟩
  · let _ : Fintype (halfE b T).proof.In := i
    refine le_trans (bytes_le (F := halfE b T) cells.withStreams
      (fun _ => Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) (fun G _ => both G T)
      (fun _ _ z => by cases z <;> rfl) (unif_fixed cells_inj cells_width _ _ _ T)
      (fun G t r => sound_halfE holds listed verifies (apart.2 (both G T) r) t) A (fixedHalf T A) fun _ _ _ => rfl) ?_
    refine (Aggregate.Half.classical b U n).2 _ (fixedHalf T A) fun pk _ _ => relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases z
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial

theorem counted_of (holds : Holds) (listed : Listed) (verifies : Verifies) : Counted := by
  intro n T _ _ _ A hA
  refine ⟨?_, ?_⟩
  · refine missed_le cells_inj cells_width (Aggregate.Flat3.system).finite (Aggregate.Flat3.system).inhabited 
      (Aggregate.Flat3.system.on (Aggregate.Flat.Under (Streams.matrices Aggregate.Flat.Ring.source T))).rel (Aggregate.Flat3.system).verify (Aggregate.Flat3.system).extract 
      (Aggregate.Flat3.extracts _).1 T (code .Whole)
      (fun y : Play => (((Streams.matrices Aggregate.Flat.Ring.source T), y.whole.1), y.whole.2)) _ (fun G r y => ?_) (fun y log hw => ?_) A hA
    · obtain ⟨o, e, ho⟩ := code_spec holds listed verifies (apart.2 (both G T) r) .Whole y
      refine ⟨o, e, fun h1 => ?_⟩
      obtain ⟨pairs, rfl⟩ := Option.isSome_iff_exists.1 h1
      exact (ho pairs rfl).2.2
    · dsimp only at hw ⊢
      generalize (Aggregate.Flat3.system).extract log _ _ = d at hw ⊢
      generalize y.whole.1 = z at hw ⊢
      generalize Streams.matrices Aggregate.Flat.Ring.source T = M at hw ⊢
      exact hw (under_self M _)
  · refine missed_le cells_inj cells_width (Aggregate.Half.system).finite (Aggregate.Half.system).inhabited 
      (Aggregate.Half.system.on fun y => Aggregate.Flat.Under (Streams.matrices Aggregate.Flat.Ring.source T) (y.1, y.2.toShown)).rel
      (Aggregate.Half.system).verify (Aggregate.Half.system).extract 
      (Aggregate.Half.extracts _).1 T (code .Half)
      (fun y : Play => (((Streams.matrices Aggregate.Flat.Ring.source T), y.half.1), y.half.2)) _ (fun G r y => ?_) (fun y log hw => ?_) A hA
    · obtain ⟨o, e, ho⟩ := code_spec holds listed verifies (apart.2 (both G T) r) .Half y
      refine ⟨o, e, fun h1 => ?_⟩
      obtain ⟨pairs, rfl⟩ := Option.isSome_iff_exists.1 h1
      exact (ho pairs rfl).2.2
    · dsimp only at hw ⊢
      generalize (Aggregate.Half.system).extract log _ _ = d at hw ⊢
      generalize y.half.1 = z at hw ⊢
      generalize Streams.matrices Aggregate.Flat.Ring.source T = M at hw ⊢
      exact hw (under_self M _)

end Refine.Flat203
