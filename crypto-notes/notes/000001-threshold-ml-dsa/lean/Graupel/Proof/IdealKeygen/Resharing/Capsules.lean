import Graupel.Proof.IdealKeygen.Resharing.Solvers
import Graupel.Proof.Resharing.CcaMain
import Graupel.Proof.Resharing.KeyNames
import Graupel.Proof.Resharing.KeyRows
open Common.Hop Graupel.Proof Graupel.Reshare.Out
/-! # Graupel across resharing after the ideal key generation: one capsule, and the counts of capsules and keys -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Reshare.Keys
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
attribute [local irreducible] rings Law.Calls
theorem kem_encs (x) : Law.Calls (KemCall.encTo none) (kemCaller F C A x) (2 ^ 40) :=
  Law.calls_mono (toKem_sends F C none _ (caller_sends F C A none _ (sendTo_le C _)) x) (by norm_num [perRequest])
theorem kem_decs (x) : Law.Calls KemCall.isDec (kemCaller F C A x) (2 ^ 40) :=
  Law.calls_mono (toKem_decs F C _ (caller_from F C A) x) (by norm_num)
theorem fromCca : FromCca := fun E L kem F C A => by
  refine ⟨fun x s => ?_, fun ρ cap keeps => ?_⟩
  · refine (calls_congr (c' := KemCall.encTo (some s)) fun y => ?_).2 (toKem_sends F C (some s) _ (fun y => ?_) x)
    · cases y
      · simp only [KemCall.encTo, KemCall.toward, Option.all_some]; exact decide_eq_decide.2 eq_comm
      · rfl
    by_cases c : s ∈ C
    · refine (calls_congr (c' := fun _ => false) ?_).2 (Law.calls_mono (Out.calls_none _) (Nat.zero_le _))
      rintro ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [sendTo]
      rintro rfl _; exact c
    · refine Law.calls_mono (caller_sends F C A (some s) _ (sendTo_le C _) y) ?_
      by_cases m : s.2.val < L.n s.1 <;> simp [perRequest, Member, most, m, c]
  have le : outer F C A ≤ outerCca F C A ρ cap := add_le_add_left (add_le_add_right (max_le (rungs_nonneg ..)
    (ladder L kem _ _ _ _ cap _ _ ρ.mean ρ.worst ρ.spread fun x =>
      ⟨(calls_congr (c' := KemCall.encTo none) fun y => by cases y <;> rfl).2 (kem_encs F C A x),
        (calls_congr (c' := KemCall.isDec) fun y => by cases y <;> rfl).2 (kem_decs F C A x), keeps x⟩)) _) _
  exact ⟨le, fun _ _ _ _ => ⟨bound_outer le, quantumBound_outer le⟩⟩
attribute [local irreducible] Keys.Few Reshare.Solver.Names in
open Reshare.Solver (keysAt) in
theorem keys_named (level) : Reshare.Solver.Names Prod.fst ((toPrf F C level).run (caller F C A) ()) ∅ (keysAt L level) := by
  have sends := caller_from F C A; have keeps := caller_keeps F C A
  generalize caller F C A = B at sends keeps
  refine few_aside _ _ _ _ _ (.mono (empty_subset (setUp level)) ?_)
  have room : #(setUp (L := L) (CT := kem.CT) level) + 0 + perSend level * (255 * 2 ^ 32) + perKeep level * 2 ^ 32 ≤ keysAt L level := by
    unfold setUp perSend perKeep
    rcases level with _ | _ | _ | _ | _ | _ | _ | n
    case succ.zero =>
      have := (card_union_le (univ.image fun p : Party × Party => (.dealt p.1 p.2 : Name L kem.CT)) (univ.image .hk)).trans
        (add_le_add card_image_le card_image_le)
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at this
      show #(_ ∪ _) + 0 + 0 * _ + 0 * _ ≤ 2 ^ 14 + 128 * (L.last + 1)
      omega
    all_goals simp [keysAt]
  refine Keys.Held.few (P := fun y => ∃ k, y = (issued C k, k, .start C level k.2))
    (Keys.Held.map (P := fun _ => True) ?_ fun k _ => ⟨k, rfl⟩) (by omega) ?_
  · unfold closed
    induction rings L kem with
    | ret => trivial
    | draw q f ih => exact fun b _ => ih b
    | ask e => exact e.elim
  rintro _ ⟨k, rfl⟩
  refine few_serve (a := perSend level) (a' := perKeep level) (fun t K => Keys.Known level C t.2 K) (fun t => slots level C t.2)
    (fun x t K i => (vault_names level C F t.1 x t.2 K i).map (f := fun y => (y.1, t.1, y.2)) fun _ z => z) _ _ _ _ _ _ (sends _) (keeps _)
    (known_start level C _) (le_of_eq_of_le ?_ room)
  simp [slots, filled, Vault.start]
attribute [local irreducible] toCca Reshare.Solver.Names Proof.Whole.Costs in
theorem rows : Rows := fun E L kem F C => by
  have run (A : Adversary F) (s j) : (cca F C s j).run A = (toCca s j).run (kemCaller F C A) := (composes ..).trans (composes ..)
  have asks (A : Adversary F) (s j x) : Asks ((cca F C s j).run A x) (2 ^ 40) := by rw [run]; exact toCca_asks s j (kem_decs F C A) x
  refine ⟨fun A => ⟨fun x => ⟨(calls_congr (c' := KemCall.encTo none) fun y => by cases y <;> rfl).2 (kem_encs F C A x),
    (calls_congr (c' := KemCall.isDec) fun y => by cases y <;> rfl).2 (kem_decs F C A x)⟩,
    fun level => Solver.run_prf F C A level ▸ keys_named F C A level, fun s j => ⟨run A s j, asks A s j⟩⟩,
    fun B q d h M s j caps' sends a => ?_⟩
  have t : Graupel.Solver.Counted (cca F C s j) (isOracle F) (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_picked F C _, rfl⟩, ((pays_toStores F C).comp ((pays_toKem F C).comp (pays_toCca (d := 1) (p := 0) s j))).own
      (k := 2 ^ 15) sends (price_le F (by norm_num)) (by rintro (_ | _); exacts [le_rfl, Bool.toNat_le _]) (by omega)⟩
  exact t.row caps' (by omega) (asks _ s j) a
end Graupel.Reshare.AfterKeygen
