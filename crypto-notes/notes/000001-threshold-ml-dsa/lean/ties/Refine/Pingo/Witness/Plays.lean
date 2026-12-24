import Refine.Pingo.Proof.Plays.Chunks
import Refine.Pingo.Witness.World
/-! # The premises of Plays can be met -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo renaming Pick → MPick
open Common (Prog each call)
open List (ofFn)
namespace Witness.Plays
open Pl

def halves : PMF ℕ := ⟨fun n => 2⁻¹ ^ (n + 1), by
  have := ENNReal.summable.hasSum (f := fun n : ℕ => (2⁻¹ : ENNReal) ^ (n + 1))
  rwa [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, ENNReal.mul_inv_cancel (by simp) (by simp)] at this⟩
/-- Each value has some mass. -/
def full (α : Type) [Nonempty α] [Countable α] : PMF α := halves.map (exists_surjective_nat α).choose
theorem full_all {α : Type} [Nonempty α] [Countable α] (v : α) : v ∈ (full α).support := by
  obtain ⟨n, rfl⟩ := (exists_surjective_nat α).choose_spec v
  exact (PMF.mem_support_map_iff ..).2 ⟨n, pow_ne_zero _ (by simp), rfl⟩
instance : Finite Relation.Leaf := Finite.of_fintype _
/-- The first row, with the printed rotation, the rules of the specification, and draws that can give each value. -/
abbrev fam : Family where
  row := family.row
  places := family.places
  tw := Scores.printed
  draws := ⟨Unit, full _, fun _ _ _ _ _ => full _, fun _ _ _ => full _, fun _ => full _⟩
  X := Unit
  deal := pure (0, (), fun _ _ => ⟨0, 0, 0⟩)
  rules := .spec family.row.active family.row.dev2
def layout : Layout fam := ⟨(.refl _ : Fin 5 ↪o Fin 5), 1, 1⟩
def tr : Bytes := Fips204.real.h key₀.pk.encode 64
def world (c : Core) (ρ : Rest) (σ : Sets fam.row.T fam.row.f → Bytes) : World fam where
  K := ⟨layout.S.toEmbedding, (4 : Fin 5), bytes (zeros 64#usize).val, tr, σ, fun _ => bytes (zeros 32#usize).val, fun _ => some (0, 0), 1, 1⟩
  O := outside c ρ family.row ⟨1024, 0, 0, 0⟩ (Fips204.toMat rows₀)
  L := layout
  key := key₀
  part _ := ⟨0, 0, 0⟩
  toW := ρ.toW
  drew _ _ := True
  kept _ _ := True
  live e := c.live e 1

theorem agrees {c : Core} {ρ : Rest} {key} (hc : c.Own key) (hρ : ρ.Own key family.row key₀) (σ) : (world c ρ σ).Agree := by
  refine ⟨List.mem_of_getElem? (i := 0) rfl, ⟨rfl, rfl, rfl, Nat.one_pos⟩, rfl, fun _ _ => rfl, fun _ _ _ _ w h => (hρ.2.1 _ _ _ _ w h).2.2, hρ.2.2.1,
    fun _ _ c _ _ _ => ?_, ?_, ?_,
    ?_, fun _ _ _ _ _ => ⟨(), full_all _, trivial⟩, ?_, fun l h n c f i v i' _ _ hl _ => ⟨(), full_all _, hl⟩, fun _ _ _ => full_all _⟩
  · have : Relation.whole (0 : Fin 128 → ℤ) = 0 := funext fun m => by simp [Relation.whole]
    show ∑ t, Relation.spin _ (Relation.whole 0) t ^ 2 ≤ _
    simp only [this, Relation.spin, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [zero_pow two_ne_zero, Finset.sum_const_zero]; exact sq_nonneg _
  · exact fun pid y hy => (hc.2.1 pid 1 1).2 y hy
  · intro e x y he h
    obtain ⟨r, hr, q⟩ := hc.2.2 e 1 x he
    cases (show some r = _ from hr.symm.trans h); exact q
  · intro e x d he h
    obtain ⟨r, hr, q⟩ := hc.2.2 e 1 x he
    cases (show some r = _ from hr.symm.trans h)
    obtain ⟨l, g⟩ := d
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 q.1
    refine ⟨fun _ _ => v, fix 64 g, Prod.ext ?_ (ofFn_fix _ _ q.2.2).symm⟩
    exact congrArg (· :: []) (ZMod.val_natCast_of_lt (q.2.1 v (by simp))).symm
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ _ - e
    obtain ⟨y, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    exact ⟨y.1, (), full_all _, trivial, rfl⟩

/-- The premises on the code, with its own draws, and the premises of Plays hold in one world, those on the draws if each queue of
the rounding ends within 2^56 turns on all seeds. There a named pool is joined to the model's, the step
replies on the encoding of a request, and some request to reveal is approved. -/
theorem agree (hw : Words64) : ∃ (_ : Ext) (Γ : Family) (key : key.Key) (W : World Γ) (live : _) (ok : _) (v : Vault Γ) (request fresh : Bytes)
    (x : Salt) (y y' : In Γ) (m r : Bytes) (s' : Stage), IsKey key W.K ∧ MeetsRest key W.O live ∧ (Prompt → Meets key W.K W.O live) ∧ W.Agree ∧
    W.Same v (.named request fresh) (.named x) ∧ W.Approved ok y ∧ W.Encodes (.named x) y m ∧
    (∀ u, W.step ok u y m (.named request fresh) = some (.ok r, s')) ∧ (∃ n b cm sum, y' = .reveal n b cm sum) ∧ W.Approved ok y' ∧
    W.L.blocks.val = 1 ∧ W.L.size.val = 1 := by
  obtain ⟨key, σ, h, ht⟩ := signer_key hw
  obtain ⟨x, T, ρ, hx, hρ⟩ := exists_fit hw key h.row.1 (arr 64#usize (fix _ tr))
  let key' := fitted key x (arr 64#usize (fix _ tr)) T
  have eS (c) : (world c ρ σ).K.S = (signer σ).S := Function.Embedding.ext fun _ => rfl
  have k (c) : IsKey key' (world c ρ σ).K := ⟨h.row, ⟨h.names.1, (bytes_arr ..).trans (ofFn_fix _ _ List.length_ofFn)⟩,
    ⟨h.set.1.trans (congrArg ofFn (funext fun p => congrArg Fin.val (DFunLike.congr_fun (eS c) p).symm)), h.set.2⟩, by rw [eS]; exact h.seeds, h.pairs, h.turns⟩
  obtain ⟨c, hc⟩ := exists_core hw (k ⟨fun _ _ _ => none, fun _ _ => none, fun _ => false, fun _ _ => False⟩)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hc.2.1 (poolName (world c ρ σ).K.kid (request (ofFn (world c ρ σ).K.party) (world c ρ σ).L.blocks (world c ρ σ).L.size)
    ((world c ρ σ).request (.coins fun _ => 0))) 1 1).1 List.length_ofFn Nat.one_pos (by norm_num))
  refine ⟨Witness.world, fam, key', world c ρ σ, c.live, fun _ => some (Finset.univ.map layout.S.toEmbedding, [], []), ⟨fun _ _ => none, 0⟩, _,
    ofFn (0 : Salt), 0, .coins fun _ => 0, .reveal 0 0 0 (.inr 0), _, y.2, .coins (poolName (world c ρ σ).K.kid
      (request (ofFn (world c ρ σ).K.party) (world c ρ σ).L.blocks (world c ρ σ).L.size) ((world c ρ σ).request (.coins fun _ => 0))) y.1, k c, hρ.1 (world c ρ σ).O _ (hc.1 (world c ρ σ).O),
    fun hp => meets hw key' (world c ρ σ).K h.row.1 hc hρ _ _ fun t e => by cases ht _ e; exact ⟨hp, hx, shape_is _⟩,
    agrees hc hρ σ, ⟨rfl, rfl⟩, trivial, rfl, fun _ => ?_, ⟨_, _, _, _, rfl⟩, ⟨_, rfl, rfl, Nat.zero_lt_succ _⟩, rfl, rfl⟩
  rw [World.step, Signer.pooling, Signer.start, get_next, World.request, need_yes (chunks_length _), need_yes (chunk_fn _ _)]
  rw [show (world c ρ σ).O.start (poolName (world c ρ σ).K.kid (request (ofFn (world c ρ σ).K.party) (world c ρ σ).L.blocks (world c ρ σ).L.size)
    (ofFn fun _ : Place fam => ofFn (0 : Salt)).flatten) (world c ρ σ).K.blocks (world c ρ σ).K.size = some y from hy]
  rfl
end Witness.Plays

end Refine.Pingo
