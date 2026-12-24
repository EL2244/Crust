import Refine.SeedEngineFirm.Proof.Dispute.Carrier
import Refine.SeedEngineFirm.Proof.Dispute.Reads
import Refine.SeedEngineFirm.Proof.Dispute.Keys
import Refine.SeedEngineFirm.Proof.Dispute.Spots
import Refine.SeedEngineFirm.Proof.Slots.Steps
/-! # Answers are short -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem flat_le {α β : Type} {l : List α} {f : α → List β} {n k : ℕ} (h : ∀ a ∈ l, (f a).length ≤ n) (hk : l.length ≤ k) :
    (l.flatMap f).length ≤ k * n := by
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ n fun x m => ?_).trans (by simpa using Nat.mul_le_mul_right n hk)
  obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
  exact h a m'
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → r.length = l.length ∧ ∀ y ∈ r, ∃ a, f a = some y
  | [], r, e => by obtain rfl : r = [] := by simpa using e.symm
                   simp
  | a :: l, r, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, ey, s, es, rfl⟩ := e
    obtain ⟨h1, h2⟩ := mapM_some es
    exact ⟨by simp [h1], List.forall_mem_cons.2 ⟨⟨a, ey⟩, h2⟩⟩
theorem put_le {P} (L : Laws C P I) (w : Prop) (y : R) : (C.put w y).length ≤ 704 := by
  unfold Dead.put
  split
  · have g := L.known
    clear L
    cases g
    · simp [deadK, fieldK, checkK, encode, Vec.ks, kBytes]
    · simp [deadF, fieldF, checkF, encode, Vec.fs, fBytes_length]
    · simp [deadP, fieldP, checkP, encode, Vec.ts, pack, (pCoeffs_spec _).1]
    · have e : (⟨.ofNat _ 22⟩ : Usize).val = 22 := by
        show 22 % 2 ^ System.Platform.numBits = 22
        rcases System.Platform.numBits_eq with h | h <;> rw [h]
      simp only [deadL, fieldL, encode, Vec.ls, pack, List.map_singleton, List.flatMap_singleton, le_length, (coordsL_spec _).1, e]
      omega
  · obtain ⟨-, p8, -, w3, -⟩ := L.shape
    have : (C.coords y).length = C.parts := by
      unfold Dead.coords
      split
      · next h => exact (epsilon_spec h).1
      · simp
    exact (flat_le (n := 3) (k := 8) (fun a _ => by rw [le_length]; exact w3) (by omega)).trans (by omega)
theorem puts_le {P} (L : Laws C P I) {l : List R} {k} (h : l.length ≤ k) : (l.flatMap (C.put True)).length ≤ k * 704 :=
  flat_le (fun y _ => put_le L _ y) h
theorem between_le (a z : ℕ) : (between (cuts a z)).length ≤ 82 := by simp [between, cuts]
theorem range_le {α : Type} (l : List α) (a z : ℕ) : (range' l a z).length ≤ z - a := List.length_take_le ..

theorem answer_lt {len} (L : Laws C v.P I) (F : Facts v.toSeen len) (T' : TestFacts C v len) {a o} (ho : IsOwn C a v o) (q : Ask) :
    ∀ x ∈ answer C v o q, x.length < 2 ^ 50 := by
  have hc := cap_eq
  have G : Framed v.P := F.plan.1.toFramed
  have s16 := G.slots_bounds.2
  have n32 := G.terms.2.2.1
  have ht := T'.test.2.1
  have l32 := ht.lasts_le
  intro x e
  unfold answer at e
  dsimp only at e
  split at e
  · obtain rfl := Option.some.inj e
    have blinds : ∀ (l : List (Option Wire)) (f : ℕ → List R), l = [] ∨ l.length = v.P.terms.slots.val → (∀ s, (f s).length ≤ 1) →
        (l.zipIdx.flatMap fun a => a.1.toList.flatMap fun b => Slots.head C.toField v.x b :: f a.2).length ≤ 16 * 2 := fun l f h hf =>
      flat_le (fun a _ => (flat_le (n := 2) (k := 1) (fun _ _ => by simpa using hf a.2) (Option.length_toList_le ..)).trans (by omega))
        (by rcases h with h | h <;> simp [h, s16])
    have b1 := blinds _ (fun s => if v.t.levels.val = [] then [] else [o.replay.rows.getD s 0]) (ht.blinds v.t.rows.val (by simp)).1 fun _ => by split <;> simp
    have b2 := blinds _ (fun s => [o.gap.getD s 0]) (ht.blinds v.t.gap.val (by simp)).1 fun _ => le_rfl
    have b3 := flat_le (l := v.t.lasts.val) (f := fun a => [o.replay.x.getD a.slot.val 0, Slots.head C.toField v.x a.blind]) (n := 2) (fun _ _ => le_rfl) l32
    have := ho.shape.2.1
    refine (puts_le L (k := 2 ^ 33) ?_).trans_lt (by norm_num)
    simp only [onStart, List.length_cons, List.length_append]
    omega
  · split at e <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at e
    subst e
    have lv := ht.levels.1
    have b64 := ht.counts.1
    have f := ho.shape.1 o.replay.first (by simp)
    have := flat_le (l := v.t.levels.val.zipIdx) (n := 14 * 2) (k := 64) (f := fun p => (List.range (step v.P p.1.val).count.val).flatMap fun m =>
      ((step v.P p.1.val).mask.toList.map fun a => point C v.toSeen a.val m) ++ [(o.replay.levels.getD p.2 []).getD m 0 * (factors C v o).getD 0 0])
      (fun p m => flat_le (fun _ _ => by simp) (by
        obtain ⟨h1, h2⟩ := List.mem_zipIdx' m
        have k := (T'.places.1 _ h1).1.2.2.2
        have b : Slots.blocks v.t p.2 ≤ 8 := (ht.counts.2.1 _ (by
          rw [Slots.blocks, getElem!_pos (nats v.t.blocks.val) _ (by simpa [← lv] using h1)]; exact List.getElem_mem _)).2
        rw [getElem!_pos _ _ (by simpa using h1)] at k
        simp only [nats, List.getElem_map, ← h2] at k
        rw [List.length_range, k]; omega)) (by simp; omega)
    refine (puts_le L (k := 2 ^ 12) ?_).trans_lt (by norm_num)
    simp only [onLevels, List.length_cons, List.length_append, List.length_map] at this ⊢
    omega
  · obtain ⟨S, -, e⟩ := Option.bind_eq_some_iff.1 e
    unfold onCut at e
    split at e
    swap; · cases e
    split at e
    · obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
      exact (puts_le L ((mapM_some ey).1 ▸ between_le ..)).trans_lt (by norm_num)
    · obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨h1, h2⟩ := mapM_some ey
      rw [← List.flatMap_id]
      refine (flat_le (n := 704) (k := 81) (fun z m => ?_) (h1 ▸ (range_le ..).trans (by omega))).trans_lt (by norm_num)
      obtain ⟨u, eu⟩ := h2 z m
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 eu
      exact put_le L ..
  · split at e <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at e
    exact e ▸ (puts_le L (k := 82) (by rw [List.length_map]; exact between_le ..)).trans_lt (by norm_num)
  · split at e <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at e
    next h =>
    subst e
    have lt : q.n[0]! < v.P.lines.val.length := by
      rcases List.mem_append.1 h.1 with m | m
      exacts [(ht.small _ m).1, (ht.whole _ m).1]
    have ok := (F.lines _ lt).1
    have p1 := pairs_le G ok q.n[1]!
    have p2 := linear_le G ok q.n[1]!
    have p3 := flat_le (l := pairs v.P (line v.P q.n[0]!) q.n[1]!) (f := fun p => [p.1, p.2]) (n := 2) (fun _ _ => le_rfl) p1.le
    refine (flat_le (k := 2 ^ 35) (fun _ _ => put_le L ..) ?_).trans_lt (by norm_num)
    rw [reads, List.length_append, List.length_map]; omega
  · split at e
    swap; · cases e
    next h =>
    obtain ⟨c, ec, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e
    swap; · cases e
    obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨h1, h2⟩ := mapM_some ey
    have m := G.deg_bounds
    have en : ∀ e, (entries v.P c.load e).length ≤ 2 ^ 32 * 8 := fun e => by
      unfold entries
      rcases (carrier_kinds F h.1.1 ec).2.2 with ⟨s, most, k, B, -⟩ | ⟨-, ep, -⟩
      · rw [B.carry]
        exact flat_le (fun _ _ => (List.length_filterMap_le ..).trans (by rw [List.length_range]; split <;> omega)) (by have := B.length; omega)
      · rw [ep]; simp
    have f1 : y.flatten.length ≤ 2 ^ 32 * 8 * 704 := by
      rw [← List.flatMap_id]
      refine flat_le (fun z m => ?_) (h1 ▸ en _)
      obtain ⟨u, eu⟩ := h2 z m
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 eu
      exact put_le L ..
    have f2 := flat_le (l := keysOn o c.load) (f := fun a => spotValue o.setup a.2 (siteOf v.P v.rid v.views q.n[0]! c q.n[1]! a.1)) (n := 1472) (k := 2 ^ 32)
      (fun a _ => by rw [spotValue_length]; exact (F.sites _ _ _ h.1 c ec).inside.2) (by
        unfold keysOn
        split
        · rw [← ho.covers.2.2, List.length_zip, ho.covers.1]
          exact (min_le_left ..).trans ((List.length_filter_le ..).trans (covers_le _))
        · have := listed_le c.load.senders
          have := List.length_erase_le (a := o.me) (l := listed c.load.senders)
          rw [List.length_map]; omega)
    rw [List.length_append]
    exact lt_of_le_of_lt (Nat.add_le_add f1 f2) (by norm_num)
  · split at e
    · cases e
    obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
    have h1 := (mapM_some ey).1
    have g : (gaps v.P C.whole).length ≤ 32 * 16 := (List.length_filter_le ..).trans (by
      rw [List.length_product, List.length_range, List.length_range]; exact Nat.mul_le_mul (by omega) s16)
    have := F.sums.1
    have := listed_le (preparers v.P)
    have := List.length_erase_le (a := o.me) (l := listed (preparers v.P))
    refine (puts_le L (k := 2 ^ 33) ?_).trans_lt (by norm_num)
    rw [List.length_append, h1, tieSums, List.length_append, List.length_map]
    split
    · refine (Nat.add_le_add_left (List.length_filterMap_le ..) _).trans ?_
      simp; omega
    · simp; omega
  · split at e
    swap; · cases e
    unfold onPair at e
    dsimp only at e
    split at e <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at e
    subst e
    split
    · exact (puts_le L (k := 82) (by rw [List.length_map]; exact between_le ..)).trans_lt (by norm_num)
    · exact (flat_le (k := 81) (fun _ _ => put_le L ..) ((range_le ..).trans (by omega))).trans_lt (by norm_num)
  · cases e

end Refine.SeedEngineFirm.Dispute
