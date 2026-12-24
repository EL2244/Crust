import Rime.Proof.Game.All
import Rime.Proof.Shake.FullSpot
import Rime.Proof.Shake.Spec
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Bound
namespace Fully
variable {ρ : Row} {W : World ρ.n} {β : Type} (C : Whole.Coding (signer ρ W)) (x : Tests) (k : Model.Counts) (least : Prop) (weak : Bool)
theorem few {p : X (signer ρ W) β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls Sum.isLeft ((raise (lower (p.via C.text))).via (Wide.Slot.sortedB C.L)) n := by
  rw [raise_lower, Small.via_via]
  exact one_mul n ▸ calls_via h fun z => by cases z <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem slots (hρ : ρ ∈ allowed) : Wide.Slots (plain x k least weak (bytes C true)) Sum.isLeft Plain (Wide.bytes C)
    (fun rho => .inl (.a rho)) (fun _ A => A) (Wide.Slot.sortedB C.L) (work (setting ρ W) (Share.work ρ)) := by
  obtain ⟨a, b, c⟩ := work_holds ρ hρ W
  refine ⟨Small.hash_countable _, ⟨(⟨0, fun _ => none, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩ :
      Model.State ρ W)⟩, fun z => by cases z <;> exact (bind_pure _).symm, fun β p => ?_, fun rho s => ⟨id, rfl, fun _ => rfl⟩,
    fun c s u h => ?_, few C a, fun c s h => ?_, fun f s => few C (c ..)⟩
  · let e : Whole.Hash → Key ⊕ Whole.Hash := fun | .a rho => .inl rho | z => .inr z
    let m : (z : Whole.Hash) → Wide.Apart (Whole.Hash.Ans C.L) (e z) → z.Ans C.L := fun | .a _ => id | .o _ => id
    refine Eq.trans ?_ (tools.tables.1 _ _ β _ (Wide.Apart (Whole.Hash.Ans C.L)) (Whole.Hash.law C.L)
      (laws (fun _ => unif Mat) (Whole.Hash.law C.L)) e m p
      (fun a b h => by cases a <;> cases b <;> simp_all [e]) fun z => by cases z <;> exact PMF.map_id _)
    congr 2; funext z; cases z <;> rfl
  · rcases c with (y | rho) | _
    · exact ⟨.o y, Whole.shown C true y, rfl⟩
    · exact (u rho rfl).elim
    · cases h
  · rcases c with z | y
    · exact (h rfl).elim
    · exact few C (b x y s)
def spotsAns (_ : Unit) (y : Hash ⊕ Model.Move ρ W) := Prod.fst <$> (toSpots C).host y ()
theorem spots_weigh (y : Bytes) (k : ℕ) : ∃ q, (toSpots C).host (.inl (.inl y)) () = q ∧
    Weigh (Wide.Ask.isOra Sum.isLeft) k (Prod.fst <$> q) (max k 1) := by
  rcases Classical.em (∃ p, spot p = y) with h | h
  · exact ⟨_, spots_pos C h (), rfl, le_max_left .., fun _ => trivial⟩
  · exact ⟨_, spots_neg C h (), le_max_right .., fun _ => trivial⟩
theorem spots_reads : (toSpots C).Reads Sum.isLeft (Wide.Ask.isOra Sum.isLeft) (fun _ => ()) (spotsAns C) (max · 1) := by
  refine ⟨fun s y _ => ?_, fun _ y k e => ?_⟩
  · rcases y with (y | y) | y
    · rcases Classical.em (∃ p, spot p = y) with h | h
      · exact (spots_pos C h s).trans (congrArg (fun p => (·, s) <$> Prod.fst <$> p) (spots_pos C h ())).symm
      · exact (spots_neg C h s).trans (congrArg (fun p => (·, s) <$> Prod.fst <$> p) (spots_neg C h ())).symm
    · rfl
    · rfl
  · rcases y with (y | y) | y
    · have a := spots_weigh C y k
      unfold spotsAns
      generalize (toSpots C).host (.inl (.inl y)) () = p at a ⊢
      obtain ⟨q, rfl, b⟩ := a
      exact b
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · cases e
theorem spots_pass {A : Model.Player (full C) (Model.Output ρ W)} {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    (spotted v).Bounds (Wide.Ask.isOra Sum.isLeft) ((toSpots C).run A) ∧ Sends (Wide.Ask.isOra Sum.isLeft) ((toSpots C).run A) N :=
  Wide.forwards tools ⟨()⟩ (spots_reads C)
    ⟨fun _ => trivial, fun | .inl _, _, u, _ => (u rfl).elim | .inr _, _, _, _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial⟩
    (fun _ => trivial) (fun | .inl _, _, u => (u rfl).elim | .inr _, _, _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial) b n
end Fully
open Rime.Shake.Fully
theorem full_le : Full := by
  intro ρ hρ W C' ld y fit ok x k weak v N hx hk w hw A pos b n
  obtain ⟨b₀, n₀⟩ := spots_pass (code w) b n
  obtain ⟨b₁, n₁⟩ := (Wide.passing tools).1 _ _ _ _ Sum.isLeft Plain (fun rho => .inl (.a rho)) (fun _ A => A) _ _ N (fun _ => rfl) b₀ n₀
  have s := slots (code w) x k False weak hρ
  rw [chance_plain, spots_eq]
  refine Wide.hidden_of (Hop.chance_nonneg _ _) (Wide.Hid.hides tools Wide.facts.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ s _ N b₀ n₀)
    ((Wide.Swap.exact tools _ _ _ _ _ _ _ _ _ _ _ _ _ s).trans_le ?_)
  rw [← chance_plain]
  exact ((Model.claims.2.1 ρ hρ W C' ld y fit ok x k weak _ N hx hk).2 w hw).1 true _ ⟨pos_under (pos_under pos _ _) _ _, b₁⟩ n₁
end Rime.Shake
