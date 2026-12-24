import Flurry.Proof.ToPoolOff
import Flurry.Proof.Base.AheadHook
import Flurry.Proof.Base.Ring
import Common.Basic
import Common.MLDSA
import Common.HintMlwe.Proof.Sample
import Common.Tools.Mean
import Common.Oracle
import Common.Dist
import Common.Prog
import Common.Hardness
/-! # The game with answers found ahead is the player of the pool, where each nonce is drawn -/
noncomputable section
open Common
namespace Flurry.ToPool
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} (g : (z : Bytes ⊕ Own G) → Plain G z) (A : Mat)

/-- An honest party may still bind the request, and T is the size of each set that opened its key. -/
def Owes (m : Mem G) (ct : Request G) (T : ℕ) : Prop :=
  (∃ j ∈ ct.S \ G.C, ¬ m.Bound ct j) ∧ ∀ e ∈ m.opened, e.2.1 = ct.kid → #e.2.2.D = T
structure Sums (m : Mem G) (K : Mid G) (P : Slot G → Pair) : Prop where
  early : ∀ ct, K.early ct = image A (K.sum ct)
  plant : ∀ kid p, K.plant kid = some p → p.1 < K.count ∧ p.2 = image A (K.secret p.1)
  pool : ∀ ct T, Owes m ct T → P (ct, T) = K.sum ct
/-- The player's state is Kept, but for the pads written at Open, and the pool holds the sums of the requests that are still
open. -/
def OnRel (m : Mem G) (s : Mid G × Unit) (t : Kept G × (Slot G → Pair)) : Prop :=
  (∃ op, t.1 = { s.1.toKept with opens := op }) ∧ Sums A m s.1 t.2
theorem Owes.mono {m m' : Mem G} (o : m.opened ⊆ m'.opened) (r : m.revealed ⊆ m'.revealed) {ct T} (h : Owes m' ct T) :
    Owes m ct T := ⟨h.1.imp fun _ h => ⟨h.1, fun ⟨a, b, c⟩ => h.2 ⟨a, b, r c⟩⟩, fun e he => h.2 e (o he)⟩
theorem mid_write (K : Mid G) (st sd v) : K.write True st sd v = { K with toKept := K.toKept.write st sd v } := by
  simp only [Mid.write, Kept.write, true_and]
theorem image_plus (x y : Pair) : image A (x + y) = image A x + image A y := (HintMlwe.image_add A x y).symm
theorem image_last (c : Fin 256 → ℤ) (s x y : Pair) :
    image A (scale₂ c s + (x + y)) - scale c (image A s) - image A y = image A x := by
  rw [show image A (scale₂ c s + (x + y)) - scale c (image A s) = image A (x + y) from Ahead.image_hint A ringFacts c s (x + y),
    image_plus, add_sub_cancel_right]
theorem size_of {m : Mem G} (hm : m.Inv) {κ k} (hk : m.keys κ = some k) :
    (∃ e ∈ m.opened, e.2.1 = k.kid ∧ #e.2.2.D = #k.D) ∧ ∀ e ∈ m.opened, e.2.1 = k.kid → #e.2.2.D = #k.D := by
  obtain ⟨e, he, hg, -⟩ := (hm.keys κ k hk).2.2.2.2.2.2.1
  exact ⟨⟨_, he, rfl, congrArg _ hg.2.1⟩, fun e' he' h => by rw [hm.opened.2.2.1 e' he' _ he h]; exact congrArg _ hg.2.1⟩
variable (D : Kernel (Pool.Call.Reply (I := Slot G)) (Slot G → Pair))
theorem on_reveal
    (hE : ∀ i s, D (.early i) s = ((G.row i.2).wide 1).map fun x => (image A x, update s i (s i + x)))
    (hL : ∀ i s, D (.last i) s = ((G.row i.2).wide 1).map fun x => (x + s i, update s i 0))
    (m : Mem G) (κ n : ℕ) (k : Key G) (d a msg) (ct : Request G) (hm : m.Inv) (hk : m.keys κ = some k) (hc : ct.kid = k.kid)
    (hi : k.i ∈ ct.S) (nb : ¬ m.Bound ct k.i) :
    Le (still g) (under g D) (OnRel A m) ((ahead A true).reveal m n k a ct) ((sim A (pooled A)).reveal m n k a ct) fun o =>
      OnRel A (o.elim m fun _ => m.afterReveal κ n k d a msg ct) := by
  have eL := reads_still g
  have eR := reads_under g D
  rintro ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
  have owes : Owes m ct #k.D := ⟨⟨k.i, mem_sdiff.2 ⟨hi, (hm.keys κ k hk).2.1⟩, nb⟩, hc ▸ (size_of hm hk).2⟩
  have hP : P (ct, #k.D) = K.sum ct := hs.pool _ _ owes
  have back {ct' T} (h : Owes (m.afterReveal κ n k d a msg ct) ct' T) : Owes m ct' T :=
    Owes.mono (m := m) (m' := m.afterReveal κ n k d a msg ct) (fun _ h => h) (List.subset_cons_self _ _) h
  simp only [sim, ahead, if_true, after_bind, after_sample, Option.elim, after_ite, after_spins eL, after_spins eR, after_get,
    after_need, after_test, after_padsOf eR, after_pads eL, after_act, pooled, after_known _ _ _ (run_readF (hash_under g _) _ _), run_map, run_bind, run_pure, run_call, under_game, hE, hL,
    run_readF (hash_under g _), after_known _ _ _ (run_readF (f := fipsCall) (hash_still g) _ _), mean_map, mean_bind,
    mean_pure, after_modify, after_set, after_pure, mid_write, hP, reduceCtorEq, or_false]
  refine mean_mono _ fun sd _ => ?_
  split_ifs with hf hq
  · cases hp : K.plant k.kid with
    | none => exact hF _ _ _ ⟨⟨_, rfl⟩, hs⟩
    | some p =>
      dsimp only
      rw [mean_comm]
      refine mean_mono _ fun out _ => mean_mono _ fun x _ => ?_
      rw [(hs.plant _ _ hp).2, hs.early ct, image_last]
      refine hF _ _ _ ⟨⟨_, rfl⟩, hs.early, hs.plant, fun ct' T h => ?_⟩
      have ne : ct' ≠ ct := by
        rintro rfl
        obtain ⟨j, hj, nj⟩ := h.1
        by_cases e : j = k.i
        · exact nj ⟨_, _, by rw [e]; exact List.mem_cons_self⟩
        · obtain ⟨r, y, b⟩ := hf j hj e; exact nj ⟨r, y, List.mem_cons_of_mem _ b⟩
      exact (update_of_ne (fun e => ne (congrArg Prod.fst e)) _ _).trans (hs.pool _ _ (back h))
  · exact hF _ _ _ ⟨⟨_, rfl⟩, hs⟩
  · refine mean_mono _ fun x _ => hF _ _ _ ⟨⟨_, rfl⟩, fun ct' => ?_, hs.plant, fun ct' T h => ?_⟩
    · by_cases e : ct' = ct
      · subst e; simp only [update_self, image_plus]; exact congrArg (· + image A x) (hs.early ct')
      · simp only [update_of_ne e]; exact hs.early ct'
    · by_cases e : ct' = ct
      · subst e
        obtain ⟨x, hx, e1, e2⟩ := (size_of hm hk).1
        obtain rfl : T = #k.D := (h.2 x hx (e1.trans hc.symm)).symm.trans e2
        simp only [update_self]
      · simp only [update_of_ne e]
        exact (update_of_ne (fun e' => e (congrArg Prod.fst e')) _ _).trans (hs.pool _ _ (back h))
theorem on_parts
    (hE : ∀ i s, D (.early i) s = ((G.row i.2).wide 1).map fun x => (image A x, update s i (s i + x)))
    (hL : ∀ i s, D (.last i) s = ((G.row i.2).wide 1).map fun x => (x + s i, update s i 0)) :
    Parts (still g) (under g D) (ahead A true) (sim A (pooled A)) (OnRel A) := by
  have eL := reads_still g
  have eR := reads_under g D
  refine ⟨fun _ _ _ _ o r h => ⟨h.1, h.2.early, h.2.plant, fun ct T w => h.2.pool ct T (w.mono o r)⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, on_reveal g A D hE hL, ?_, ?_, ?_⟩
  · rintro m x ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩
    refine ⟨_, run_readH eL x K.toKept u, (run_readH eR x _ P).trans ?_⟩
    cases x <;> rfl
  · rintro m y ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩
    exact ⟨_, run_readF (f := fipsCall) (hash_still g) y K.toKept u, run_readF (hash_under g _) y _ P⟩
  · rintro m x d ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩
    exact ⟨⟨_, rfl⟩, hs.early, hs.plant, hs.pool⟩
  · rintro m grp i ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
    simp only [sim, ahead, redrawn, shutBare, pointsOf, after_bind, after_sample, Option.elim, after_points eL,
      after_points eR, after_modify, after_pure]
    exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => hF _ _ _ ⟨⟨_, rfl⟩, hs.early, hs.plant, hs.pool⟩
  · rintro m o k ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
    simp only [sim, ahead, redrawn, after_bind, after_sample, Option.elim, after_ite, after_turns eL, after_turns eR, after_get,
      after_piecePads eR, after_act, pooled, run_map, run_sample, mean_map, after_modify, after_pure, mid_write]
    split_ifs
    · refine mean_mono _ fun _ _ => mean_mono _ fun s _ => hF _ _ _ ⟨⟨_, rfl⟩, hs.early, fun kid p hp => ?_, hs.pool⟩
      change update K.plant k.kid (some (K.count, image A s)) kid = some p at hp
      show p.1 < K.count + 1 ∧ p.2 = image A (update K.secret K.count s p.1)
      by_cases e : kid = k.kid
      · rw [e, update_self] at hp
        obtain rfl := Option.some.inj hp
        exact ⟨Nat.lt_succ_self _, by rw [update_self]⟩
      · rw [update_of_ne e] at hp
        have := hs.plant kid p hp
        exact ⟨this.1.trans (Nat.lt_succ_self _), by rw [update_of_ne this.1.ne]; exact this.2⟩
    · exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => hF _ _ _ ⟨⟨_, rfl⟩, hs.early, hs.plant, hs.pool⟩
  · rintro m κ k r w v ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
    simp only [sim, ahead, redrawn, masked, dealing, based, after_bind, Option.elim, after_base eL, after_base eR,
      after_byPair eL, after_byPair eR, after_modify]
    exact hF _ _ _ ⟨⟨_, rfl⟩, hs.early, hs.plant, hs.pool⟩
  · rintro m κ k r w v tag ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
    simp only [sim, ahead, redrawn, masked, dealing, based, after_bind, Option.elim, after_base eL, after_base eR,
      after_byPair eL, after_byPair eR, after_modify, after_get, test, after_need, after_sample, true_implies]
    split_ifs
    exacts [mean_mono _ fun _ _ => hF _ _ _ ⟨⟨_, rfl⟩, hs.early, hs.plant, hs.pool⟩, hF _ _ _ ⟨⟨_, rfl⟩, hs⟩]
  · rintro m k ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
    simp only [sim, ahead, redrawn, shutBare, after_bind, Option.elim, after_modify, after_sample, after_pure]
    exact mean_mono _ fun _ _ => hF _ _ _ ⟨⟨_, rfl⟩, hs.early, hs.plant, hs.pool⟩
  · rintro m n k a ct w e b ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
    simp only [sim, ahead, settle, masksBy, Kept.share, after_bind, Option.elim, after_masks eL, after_masks eR, after_turns eL,
      after_turns eR, after_get, after_ite, after_sample, after_set, after_pure, Pi.zero_apply, zero_add, after_test]
    split_ifs
    exacts [hF _ _ _ ⟨⟨_, rfl⟩, hs⟩, mean_mono _ fun _ _ => hF _ _ _ ⟨⟨_, rfl⟩, hs.early, hs.plant, hs.pool⟩,
      hF _ _ _ ⟨⟨_, rfl⟩, hs⟩]
  · rintro m k j x ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
    simp only [sim, ahead, redrawn, masked, dealing, based, logs, after_byPair eL, after_byPair eR]
    exact hF _ _ _ ⟨⟨_, rfl⟩, hs⟩
  · rintro m k j x tag ⟨K, u⟩ ⟨_, P⟩ ⟨⟨op, rfl⟩, hs⟩ F F' hF
    simp only [guard, sim, ahead, redrawn, masked, dealing, based, after_bind, Option.elim, after_byPair eL, after_byPair eR,
      after_pure, true_implies, and_assoc, and_self]
    exact hF _ _ _ ⟨⟨_, rfl⟩, hs⟩
end Flurry.ToPool
