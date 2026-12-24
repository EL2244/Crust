import Refine.MoulinSealedBound.Moves.Proof.KeyDefs
import Refine.MoulinSealedBound.Keys.Proof.MakingBase
import Refine.MoulinSealedBound.Keys.Proof.Committee
/-! # The bytes of a committee, and its hash -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinSealedBound.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Aeneas.Std.WP
open Refine.Moulin (keyIn CommitteeIs)
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G} {ρ : ℕ}
/-- The machine of the game with one committee, at committee ρ. -/
def alone (M : Machine G) (ρ : ℕ) : Keys.Machine G :=
  ⟨⟨ρ, M.T.context ρ⟩, M.X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, M.seeds, M.i, M.spare, M.hedge⟩
theorem alone_suits (h : Suits M.T G M.X.K) (ρ) : Keys.Suits (M.alone ρ).T G (M.alone ρ).X.K := ⟨h.laid, h.context ρ, h.sized, h.valid, h.wide⟩
theorem bytes_length (h : Suits M.T G M.X.K) (ρ) : (M.T.bytes M.pk ρ).length = 3 + 1568 * #(G.members ρ) + 96 := Keys.Machine.bytes_length (alone_suits h ρ)
theorem key_in (h : Suits M.T G M.X.K) {j} (hj : j ∈ G.members ρ) : keyIn (M.T.bytes M.pk ρ) j = M.pk j := Keys.Machine.key_member (alone_suits h ρ) hj
theorem formed_of (h : Suits M.T G M.X.K) (ap : Set.InjOn M.pk (G.members ρ)) : Formed (G.threshold ρ) #(G.members ρ) (M.T.bytes M.pk ρ) :=
  Keys.Machine.formed_of (alone_suits h ρ) fun _ hi _ hj e => ap hi hj ((key_in h hi).symm.trans (e.trans (key_in h hj)))
theorem apart_of (h : Suits M.T G M.X.K) (f : Formed (G.threshold ρ) #(G.members ρ) (M.T.bytes M.pk ρ)) : Set.InjOn M.pk (G.members ρ) := fun i hi j hj e =>
  Keys.Machine.apart_of (alone_suits h ρ) f i hi j hj ((key_in h hi).trans (e.trans (key_in h hj).symm))
theorem sizes (h : Suits M.T G M.X.K) {i} (hi : i ∈ G.members ρ) :
    3 ≤ G.threshold ρ ∧ G.threshold ρ ≤ #(G.members ρ) ∧ #(G.members ρ) ≤ 128 ∧ G.params ρ = .c32 := Keys.Machine.sizes (alone_suits h ρ) hi
theorem at_home (M : Machine G) : M.i ∈ G.members M.home := mem_filter.2 ⟨mem_univ _, rfl⟩
theorem bytes_brief (h : Suits M.T G M.X.K) (ρ) : (M.T.bytes M.pk ρ).length < 2 ^ 60 := by have := h.laid.card_le ρ; rw [bytes_length h]; omega
/-- The code reads a committee with members whose keys differ, and refuses each other one. -/
theorem reading_cases {β : Type} (h : Suits M.T G M.X.K) (ρ) (refused : Option β) (f : committee.Committee → Option β) :
    (∃ c, CommitteeIs (G := G) c ρ (M.T.bytes M.pk ρ) ∧ Set.InjOn M.pk (G.members ρ) ∧ reading M.T M.pk ρ refused f = f c) ∨
      ¬ ((G.members ρ).Nonempty ∧ Set.InjOn M.pk (G.members ρ)) ∧ reading M.T M.pk ρ refused f = refused := by
  rcases (G.members ρ).eq_empty_or_nonempty with z | ⟨i, hi⟩
  · have n : ¬ ((G.members ρ).Nonempty ∧ Set.InjOn M.pk (G.members ρ)) := fun u => u.1.ne_empty z
    obtain ⟨r, er, hr⟩ := spec_imp_exists (Refine.Moulin.committee_read (slice (M.T.bytes M.pk ρ)))
    have c : ((M.T.bytes M.pk ρ).getD 1 0).val = 0 := by rw [Site.bytes, z]; rfl
    simp only [slice_bytes (bytes_brief h ρ) h.wide, c] at hr
    rw [if_neg (by omega)] at hr
    subst hr
    exact .inr ⟨n, (after_ok er _).trans (if_neg n)⟩
  obtain ⟨r, er, ⟨rfl, na⟩ | ⟨c, rfl, hc⟩⟩ := Keys.Machine.read_committee (alone_suits h ρ) hi
  · have n : ¬ ((G.members ρ).Nonempty ∧ Set.InjOn M.pk (G.members ρ)) := fun u => na (Keys.Machine.apart_of (alone_suits h ρ) (formed_of h u.2))
    exact .inr ⟨n, (after_ok er _).trans (if_neg n)⟩
  · exact .inl ⟨c, hc, apart_of h hc.2.1, after_ok er _⟩
/-- The hash of a committee with members. -/
theorem cx_of (M : Machine G) (h : (G.members ρ).Nonempty) : M.cx ρ = List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk ρ]) := by
  obtain ⟨j, hj⟩ := Finset.min_of_nonempty h
  have e : G.committee j = ρ := (mem_filter.1 (mem_of_min hj)).2
  have v := Hop.eval_each (α := Dig) M.octet fun j : Party G => fn (Sealed.OnBytes.hashIn "cohort" [M.T.bytes M.pk (G.committee j)])
  rw [cx, Site.cohorts, Hop.eval_map]
  rw [hj, ← e]; exact congrArg List.ofFn (congrFun v j)
theorem cx_at (M : Machine G) (j : Party G) : M.cx (G.committee j) = List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk (G.committee j)]) :=
  M.cx_of ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
theorem spot_cohort (h : Suits M.T G M.X.K) (n : (G.members ρ).Nonempty) :
    M.spot (.hash (.rid [List.replicate ρ 0] [])) = M.X.hashOf "cohort" [M.T.bytes M.pk ρ] := by
  have e : M.T.input M.pk (.hash (.rid [List.replicate ρ 0] []) : Spot G) = some (Sealed.OnBytes.hashIn "cohort" [M.T.bytes M.pk ρ]) := by
    simp only [Site.input, List.headD_cons, List.length_replicate]
    rw [if_neg fun u => ?_, if_pos ⟨by simp, by simp, n, by simp, by have := bytes_brief h ρ; simp; omega⟩]
    have := congrArg (fun l : Bytes => l.head?) (Option.some.inj u.2)
    cases ρ <;> cases this
  show Hop.eval M.octet ((M.T.input M.pk (.hash (.rid [List.replicate ρ 0] []) : Spot G)).elim _ _) = _
  rw [e]; exact Fixed.nth_self _
/-- The test of a start on the hashes of its committees. -/
theorem eval_admits (Fp : FurtherPart) (h : Suits M.T G M.X.K) (b : Wallet G) (t : MoulinMajority.Task G) (κ : Ring G) (parts) :
    (G.members t.committee).Nonempty → (G.members (target t)).Nonempty → Hop.eval (M.asks b) (admits t κ parts) = decide (parts.getD 3 [] = M.cx t.committee ∧
      if t matches .reshare .. then parts.getD 1 [] = [3] ∧ parts.getD 6 [] = M.cx (target t) else parts.getD 1 [] ≠ [3]) := fun n n' => by
  have v {ρ} (n : (G.members ρ).Nonempty) : List.ofFn (M.asks b (.old κ (.hash (cohort ρ)))) = M.cx ρ := by
    rw [(Fp G M b).2.2.2.2, M.cx_of n, ← spot_cohort h n]; rfl
  rw [← v n, ← v n']
  exact decide_eq_decide.2 (by cases t <;> exact Iff.rfl)
theorem admits_plain (t : MoulinMajority.Task G) (κ : Ring G) (parts) : NoDraw (admits t κ parts) ∧ Law.Calls noted (admits t κ parts) 0 :=
  ⟨fun _ _ => trivial, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end Machine
end Refine.MoulinSealedBound.Moves
