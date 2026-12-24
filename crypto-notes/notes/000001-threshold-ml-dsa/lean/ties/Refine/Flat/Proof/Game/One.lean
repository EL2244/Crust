import Refine.Flat.Proof.Game.Cells
import Refine.Flat.Proof.Game.Count
import Refine.Flat.Proof.Game.Shown
import Refine.Flat.Statement
import Aggregate.Flat.Main
/-! # The games at 142 bits -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common Finset _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate aggregate_flat_verify
open Aggregate.Reader (Val)
open Aggregate.Flat (Addr addr form byDigest digestSystem Table)
open Aggregate.Flat.Ring (Stream)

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

theorem run_fields (a b c d e f e' f') : Aggregate.Flat.Suite.run ⟨a, b, c, d, e, f⟩ = Aggregate.Flat.Suite.run ⟨a, b, c, d, e', f'⟩ := rfl
theorem run_table (T T' : Table) : (Aggregate.Flat.withDigest T).run = (Aggregate.Flat.withDigest T').run :=
  run_fields ..
/-- The check reads the table at the signers' addresses alone. -/
theorem verify_cut (M : Table) (x : Aggregate.Flat.Shown) (π) :
    digestSystem.verify (x.cut M, x) π = digestSystem.verify (M, x) π := by
  have e (y) : x.data (x.cut M) y = x.data M y := by
    unfold Aggregate.Flat.Shown.data Aggregate.Flat.digestedOf
    congr 1
    funext h j t
    exact if_ctx_congr Iff.rfl (fun hj => by rw [cut_index x M hj]) fun _ => rfl
  refine verify_congr Aggregate.Flat.digestCore _ _ π rfl rfl rfl (funext fun id => ?_)
  simp only [Aggregate.Flat.Shown.verify, e, run_table (x.cut M) M]

section
variable (holds : Holds) (listed : Listed) (verifies : Verifies) {h : Sha} {G : In → Val} {T : Addr → Stream}
  (hf : cells.withStreams.Frames h (both G T))
include holds listed verifies hf

set_option linter.auxLemma false in
theorem code_spec (dig : Bool) (y : Play) : ∃ r, code dig h y = .ok r ∧ ∀ pairs ∈ r,
    let s := signersOf y.keys.length (bytes y.object.val)
    pairs = (s.sort (· ≤ ·)).map (fun i => (y.keys.getD i [], textOf y.messages i)) ∧ (dig → Placed T y.keys s) ∧
      if dig then Accepts G (digestSystem.verify (Streams.matrices Aggregate.Flat.Ring.source T, y.shown.1) y.shown.2)
      else Accepts G (Aggregate.Flat.system.verify y.plain.1 y.plain.2) := by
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
    simp only [bind_ok]
    generalize hkind : code.match_1 _ dig y.small _ _ _ _ = kind
    have hd : digested kind = dig ∧ small kind = y.small := by
      subst hkind; cases dig <;> cases y.small <;> exact ⟨rfl, rfl⟩
    obtain ⟨v, e', hv⟩ := WP.spec_imp_exists (verifies G T hu _ kept ho _ Unit own ⟨⟩ () y.messages _ _ kind y.object (listed _ _))
    rw [e']
    cases v with
    | Err _ => exact ⟨none, bind_ok _ _, nofun⟩
    | Ok indices =>
      refine ⟨_, bind_ok _ _, ?_⟩
      rintro _ ⟨rfl⟩
      obtain ⟨a, b⟩ := verdict_accepted hv.1
      unfold Passed at b
      rw [hd.1] at a b
      rw [hd.2] at b
      exact ⟨pairs_of hv.2 fun i => (y.keys.getD i [], textOf y.messages i), a, b⟩

set_option linter.auxLemma false in
theorem code_eq (dig : Bool) (y : Play) : let o := bytes y.object.val; let s := signersOf y.keys.length o
    code dig h y = .ok (if Holdable y.keys ∧ verdict y.keys.length o (countOf y.messages) (dig → Placed T y.keys s)
      (if dig then Accepts G (digestSystem.verify (Streams.matrices Aggregate.Flat.Ring.source T, y.shown.1) y.shown.2)
        else Accepts G (Aggregate.Flat.system.verify y.plain.1 y.plain.2)) = .accepted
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
    simp only [bind_ok]
    generalize hkind : code.match_1 _ dig y.small _ _ _ _ = kind
    have hd : digested kind = dig ∧ small kind = y.small := by
      subst hkind; cases dig <;> cases y.small <;> exact ⟨rfl, rfl⟩
    obtain ⟨v, e', hv⟩ := WP.spec_imp_exists (verifies G T hu _ kept ho _ Unit own ⟨⟩ () y.messages _ _ kind y.object (listed _ _))
    rw [e']
    unfold Passed at hv
    rw [hd.1, hd.2] at hv
    cases v with
    | Err x =>
      refine (bind_ok _ _).trans (congrArg Result.ok (if_neg fun c => ?_).symm)
      cases x <;> first | exact hv | exact nomatch c.2.symm.trans hv
    | Ok indices =>
      refine (bind_ok _ _).trans (congrArg Result.ok ((if_pos (And.intro ho.1 hv.1)).trans ?_).symm)
      exact congrArg some (pairs_of hv.2 fun i => (y.keys.getD i [], textOf y.messages i)).symm

variable {b : Fips204.Bound}
theorem sound_plain (t) : Sound (F := form b) (code false) Play.plain h G t := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec holds listed verifies hf false y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, -, c⟩ := hr pairs hp
  exact ⟨fun _ => trivial, fun _ => c, fun _ => id⟩
theorem sound_digest : Sound (F := byDigest b digestSystem) (code true) Play.shown h G T := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec holds listed verifies hf true y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, a, c⟩ := hr pairs hp
  refine ⟨fun _ => admitted_of y.shown.1 ((card_signers _ _).trans (keys_le y)) (a rfl), fun _ => ?_, fun _ => id⟩
  exact (congrArg (Accepts G) (verify_cut _ _ _)).mpr c
theorem sound_fixed (t) : Sound (F := extracted b T) (code true) Play.shown h G t := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec holds listed verifies hf true y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, -, c⟩ := hr pairs hp
  exact ⟨fun _ => trivial, fun _ => c, fun _ => id⟩
end

theorem refined_of (holds : Holds) (listed : Listed) (verifies : Verifies) : Refined :=
  fun dig _ _ _ hf y => code_eq holds listed verifies hf dig y

theorem carried_of (holds : Holds) (listed : Listed) (verifies : Verifies) : Carried := by
  intro b U r sha
  have hf (G : In → Val) (T : Addr → Stream) : cells.withStreams.Frames (sha G T) (both G T) := apart.2 (both G T) r
  refine ⟨@fun _ T A => ?_, @fun _ A => ?_, @fun T _ A => ?_⟩
  · exact cells_le (F := form b) (fun G t => sound_plain holds listed verifies (hf G T) t) A
  · exact cells_le (F := byDigest b digestSystem) (fun G T => sound_digest holds listed verifies (hf G T)) A
  · exact cells_le (F := extracted b T) (fun G t => sound_fixed holds listed verifies (hf G T) t) A

theorem bound_of (holds : Holds) (listed : Listed) (verifies : Verifies) : Bound := by
  intro b U n _ _
  let i : Fintype In := inferInstance
  refine ⟨fun A hA => ?_, fun A hA => ?_, fun T A hA => ?_⟩
  · let _ : Fintype (form b).proof.In := i
    refine le_trans (bytes_le (F := form b) cells (fun _ c => padded <$> call (Sum.inr c)) (fun G _ c => padded (G c))
      (fun _ _ _ => rfl) (unif_plain cells_inj cells_width _ _ _) (fun G t r => sound_plain holds listed verifies
        (Framing.frames_both (Framing.frames_patch cells_inj.left _ r)) t) A (plainly A) fun _ _ _ => rfl) ?_
    refine Aggregate.Flat.bound b U (plainly A) n fun pk _ _ => relayed_calls _ _ _ (fun _ => ?_) (fun _ => ?_) (hA pk)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
  · let _ : Fintype (byDigest b digestSystem).proof.In := i
    have whole (pk T s) : (reading A).whole pk T s = relayed Play.shown cells.withStreams (fun c => call (Sum.inl c))
        (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) A pk := by
      refine (relayed_via _ _ _ (Lazy.fromTable T) A pk).trans ?_
      congr 1
      funext z
      cases z <;> rfl
    have le := bytes_le (F := byDigest b digestSystem) cells.withStreams
      (fun T => Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) (fun G T => both G T)
      (fun _ _ z => by cases z <;> rfl) (sha := id) (unif_read cells_inj cells_width _ _ _ _)
      (fun G T r => sound_digest holds listed verifies (apart.2 (both G T) r)) A _ whole
    have hashes : Hashes (reading A).whole n := fun pk T s => by
      rw [whole]
      refine relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk)
      · exact ⟨le_rfl, fun _ => trivial⟩
      · cases z
        · exact ⟨le_rfl, fun _ => trivial⟩
        · trivial
    have reads : (reading A).Reads Aggregate.Flat.Shown.places n 1024 := fun pk _ => by
      refine ⟨relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk), relayed_leaves _ _ _ (fun y => (places_length _).trans_le ((card_signers _ _).trans (keys_le y))) A pk⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
      · cases z
        · exact ⟨Nat.zero_le 1, fun _ => trivial⟩
        · exact ⟨le_rfl, fun _ => trivial⟩
    obtain ⟨h1, h2, h3⟩ := (Aggregate.Flat.digestBound b).2.1 U n n (reading A) hashes
    exact ⟨le.trans h1, le.trans h2, h3 reads⟩
  · let _ : Fintype (extracted b T).proof.In := i
    refine le_trans (bytes_le (F := extracted b T) cells.withStreams
      (fun _ => Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) (fun G _ => both G T)
      (fun _ _ z => by cases z <;> rfl) (unif_fixed cells_inj cells_width _ _ _ T)
      (fun G t r => sound_fixed holds listed verifies (apart.2 (both G T) r) t) A (fixed T A) fun _ _ _ => rfl) ?_
    refine ((Aggregate.Flat.digestBound b).1 U n).2 _ (fixed T A) fun pk _ _ => relayed_calls _ _ _ (fun _ => ?_) (fun z => ?_) (hA pk)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases z
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial

theorem counted_of (holds : Holds) (listed : Listed) (verifies : Verifies) : Counted := by
  intro n T _ _ _ A hA
  refine ⟨?_, ?_⟩
  · refine missed_le cells_inj cells_width (Aggregate.Flat.system).finite (Aggregate.Flat.system).inhabited Aggregate.Flat.system.rel (Aggregate.Flat.system).verify (Aggregate.Flat.system).extract Aggregate.Flat.extracts.1 T (code false)
      (fun y : Play => y.plain) _ (fun G r y => ?_) (fun y log hw => ?_) A hA
    · obtain ⟨o, e, ho⟩ := code_spec holds listed verifies (apart.2 (both G T) r) false y
      refine ⟨o, e, fun h1 => ?_⟩
      obtain ⟨pairs, rfl⟩ := Option.isSome_iff_exists.1 h1
      exact (ho pairs rfl).2.2
    · exact hw
  · refine missed_le cells_inj cells_width (digestSystem).finite (digestSystem).inhabited 
      (digestSystem.on (Aggregate.Flat.Under (Streams.matrices Aggregate.Flat.Ring.source T))).rel (digestSystem).verify (digestSystem).extract 
      (Aggregate.Flat.digestExtracts _).1 T (code true)
      (fun y : Play => (((Streams.matrices Aggregate.Flat.Ring.source T), y.shown.1), y.shown.2)) _ (fun G r y => ?_) (fun y log hw => ?_) A hA
    · obtain ⟨o, e, ho⟩ := code_spec holds listed verifies (apart.2 (both G T) r) true y
      refine ⟨o, e, fun h1 => ?_⟩
      obtain ⟨pairs, rfl⟩ := Option.isSome_iff_exists.1 h1
      exact (ho pairs rfl).2.2
    · dsimp only at hw ⊢
      generalize (digestSystem).extract log _ _ = d at hw ⊢
      generalize y.shown.1 = z at hw ⊢
      generalize Streams.matrices Aggregate.Flat.Ring.source T = M at hw ⊢
      exact hw (under_self M _)

end Refine.Flat
