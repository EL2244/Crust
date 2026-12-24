import Refine.SeedEngineFirm.Proof.Honest.Hands.Claims
import Refine.SeedEngineFirm.Proof.Sheet.Run.Tests
/-! # The rows of a test are linear -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
open Slots (TestOk Claims)
open Track (Sited)
variable {ι R T : Type} [CommRing R] {M : (ι → R) → Prop} {C : Field R T} {pt slot : ℕ → R} {B : Plan} {t : Test} {x : ι → Mem}

theorem parts_laid {c : ι → Check.Parts R} (h : PartsIn M c) (L : Lin M) (D : Checks R) (b : ℕ) : (∃ n, ∀ l, (c l).size D b = n) ∧
    (∀ k, M fun l => ((c l).laid D b).X () k) ∧ ∀ k, M fun l => ((c l).laid D b).Y () k := by
  obtain ⟨n, hn⟩ := h.2.1.length
  have e (l : ι) : (c l).near D b = 0 := by simp [Check.Parts.near, h.1 l, upto, Nat.div_eq_zero_iff]; omega
  refine ⟨⟨_, fun l => by rw [Check.Parts.size, e, Check.Parts.far, hn]⟩, fun k => ?_, fun k => ?_⟩ <;>
    simp only [Check.Parts.laid, e, Check.Parts.far, lay, hn, Nat.not_lt_zero, if_false]
  exacts [h.2.1.getD L.zero _, h.2.2.1.getD L.zero _]
theorem rows_maybe {r : ι → Rows R} (h : RowsIn M r) (q : Option ℕ) (n m : ℕ) : RowsIn M fun l => q.elim (r l) fun c => (r l).input (n + c) m := by
  cases q
  exacts [h, rows_input h ..]
section
variable (ht : TestOk C B t) (S : Seen C M B t x) (j : ℕ) {rest : ι → ℕ → List R} {r : ι → Rows R} (hr : RowsIn M r)
include ht S hr
theorem in_levels {σ : ι → ℕ → Claims R} {n} (hσ : ∀ k < n, Each (fun p : ι → (ℕ → Vec) → Check.Parts R => PartsIn M fun l => p l (x l).points) (σ · k))
    (hk : ∀ k < n, (∀ i, M fun l => (rest l k).getD i 0) ∧ ∀ a ∈ (step B (nats t.levels.val)[k]!).mask, ∃ c, IsWire B a.val C.whole c) :
    RowsIn M fun l => Prove.levels C B t (x l) j (σ l) (rest l) n (r l) := by
  refine rows_appends hr (Each.flatMap_const _ fun k m => Each.map_const _ fun i _ => ⟨each_flatten (each_mapIdx (hσ k (List.mem_range.1 m)) fun s p hp => ?_),
    S.lin.sub ((hk k (List.mem_range.1 m)).1 _) (S.lin.mul _ ?_)⟩)
  · obtain ⟨⟨n, hn⟩, X, Y⟩ := parts_laid hp S.lin C.toChecks (Slots.blocks t k)
    simp only [hn]
    refine Each.map_const _ fun _ _ => ⟨?_, ?_⟩ <;> simp only [fold]
    exacts [S.lin.mul _ (S.lin.sum _ fun _ _ => S.lin.mul _ (X _)), S.lin.sum _ fun _ _ => S.lin.mul _ (Y _)]
  · cases e : (step B (nats t.levels.val)[k]!).mask with
    | none => exact S.lin.zero
    | some a => obtain ⟨_, c⟩ := (hk k (List.mem_range.1 m)).2 a e; exact (S.whole _ c.1 c.2.1).getD S.lin.zero _
theorem in_tally {cs : ι → List (Check.Parts R)} (hc : Each (PartsIn M) cs) (o : ℕ → R)
    (hk : ∀ k ≤ t.levels.val.length + t.lasts.val.length, M fun l => (rest l k).getD 0 0) :
    RowsIn M fun l => Prove.tally C B t (x l) j (rest l) (cs l) o false (r l) := by
  have head {a : Wire} (h : IsWire B a.val C.whole 1) : M fun l => Slots.head C (x l) a := (S.whole _ h.1 h.2.1).getD S.lin.zero 0
  have X (s : ℕ) : M fun l => (cs l)[s]?.elim 0 fun p => p.xw.getD 0 0 := each_elim hc S.lin.zero (fun _ h => h.2.1.getD S.lin.zero 0) s
  have Y (s : ℕ) : M fun l => (cs l)[s]?.elim 0 fun p => p.yw.getD 0 0 := each_elim hc S.lin.zero (fun _ h => h.2.2.1.getD S.lin.zero 0) s
  have Z (s : ℕ) : M fun l => (cs l)[s]?.elim 0 (·.z) := each_elim hc S.lin.zero (fun _ h => h.2.2.2) s
  have formed : Each (fun a => PartsIn M (fun l => (a l).1) ∧ ∃ n, ∀ l, (a l).2 = n) fun l =>
      if t.lasts.val = [] then (cs l).zipIdx.filter (·.1.xw ≠ []) else [] := by
    split
    · refine each_filter hc.zipIdx fun a h => ?_
      obtain ⟨n, hn⟩ := h.1.2.1.length
      exact ⟨decide (n ≠ 0), fun l => by rw [← hn l]; simp⟩
    · exact .nil
  obtain ⟨I, hI⟩ := each_same formed (f := (·.2)) fun _ h => h.2
  have find (l : ι) (b : ℕ) : (if t.lasts.val = [] then (cs l).zipIdx.filter (·.1.xw ≠ []) else []).findIdx? (·.2 = b) = I.findIdx? (· = b) := by
    rw [← hI l, List.findIdx?_map]; rfl
  obtain ⟨n, hn⟩ := hr.2.1.length
  simp only [Prove.tally, find, hn, Bool.false_eq_true, if_false, sub_zero]
  refine rows_row ((Each.const t.rows.val.zipIdx).foldl (T := RowsIn M) ?_ ((Each.const t.lasts.val.zipIdx).foldl (T := RowsIn M) ?_
    (rows_appends (rows_appends hr (formed.map fun a h => ⟨h.1.2.1.zipWith h.1.2.2.1 fun _ _ p q => ⟨p, q⟩, S.lin.neg h.1.2.2.2⟩))
      (Each.map_const _ fun a ha => ⟨.nil, S.lin.add (S.lin.mul _ (X _)) (hk _ ?_)⟩)))) (hk _ le_rfl)
  · rintro u _ hu ⟨⟨b, s⟩, hb, rfl⟩
    cases b with
    | none => exact hu
    | some a =>
      have k := rows_product hu (S.lin.mul (Prove.at' C B j s) (head ((ht.blinds t.rows.val (by simp)).2 a (List.fst_mem_of_mem_zipIdx hb))))
        (S.lin.sub ((Each.const (t.lasts.val.zipIdx.filter (·.1.slot.val = s))).sum S.lin (f := fun l a => o a.2 * (cs l)[s]?.elim 0 fun p => p.yw.getD 0 0)
          (by rintro _ ⟨_, -, rfl⟩; exact S.lin.mul _ (Y s))) (Z s))
      obtain ⟨m, hm⟩ := hu.2.2.1.length
      simp only [Option.elim_some, hm]
      exact rows_maybe k ..
  · rintro u _ hu ⟨a, ha, rfl⟩
    exact rows_product hu (S.lin.mul _ (head (ht.lasts.2.2.2 _ (List.fst_mem_of_mem_zipIdx ha)).2.2.1)) (X _)
  · have := List.snd_lt_of_mem_zipIdx ha; omega
end
/-- The rows of a test at holders, where no coin is a node. -/
theorem in_told (L : Sited C pt slot B) (ht : TestOk C B t) (S : Seen C M B t x) {j views check n o} {msg : ι → ℕ → Bytes} {word : ι → ℕ → ℕ → Vec}
    {rest : ι → List Vec} {r z : ι → Rows R} (hr : RowsIn M r)
    (hk : ∀ k ≤ t.levels.val.length + t.lasts.val.length, ∀ i, M fun l => (C.values (rest l)[k]!).getD i 0)
    (hm : ∀ k < t.levels.val.length, ∀ a ∈ (step B (nats t.levels.val)[k]!).mask, ∃ c, IsWire B a.val C.whole c)
    (e : ∀ l, Scene.toldIn ⟨B, x l, j, views, msg l, some (word l), check⟩ C t n (rest l) o (r l) = some (true, z l)) : RowsIn M z := by
  have e (l) := Run.toldIn_cases (e l)
  choose σ stop le claims _ e using e
  have all (l) : stop l = t.levels.val.length ∧ z l = Prove.tally C B t (x l) j (fun k => C.values (rest l)[k]!)
      ((σ l t.levels.val.length).map (· (x l).points)) (fun i => (C.values o[i]!).getD 0 0) false
      (Prove.levels C B t (x l) j (σ l) (fun k => C.values (rest l)[k]!) t.levels.val.length (r l)) := by
    have := e l
    dsimp only at this
    split at this
    · exact absurd (Prod.mk.inj this.2).1 nofun
    · exact ⟨by have := le l; omega, (Prod.mk.inj this).2⟩
  have cl (k) (hk : k ≤ t.levels.val.length) := in_after L ht S views n hk fun l => claims l k ((all l).1 ▸ hk)
  rw [funext fun l => (all l).2]
  exact in_tally ht S j (in_levels ht S j hr (fun k h => cl k h.le) fun k h => ⟨hk k (by omega), hm k h⟩) ((cl _ le_rfl).map fun _ h => h) _
    fun k h => hk k h 0

end Refine.SeedEngineFirm.Honest.Hold
