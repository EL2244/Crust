import KeyMoves.Witness.EngineFrames
import KeyMoves.Witness.EngineForms
import MoulinCores.Proof.Join.Figures

/-! # The premises of `UnforgeableServed` hold together

The design serves all whole set-ups at 4 to 25 lines, with the errors of proofs/key-moves-by-rows.md and proofs/seed-engine.md. Batches run on one slot. Each
form of the key has a check ring of its own,
with one value in each element. The number of strings is a multiple of the number of values under each label, by the least common multiple.

**Limits.** The check rings are not those of Table 1 of proofs/key-moves-by-rows.md, and `Γ` has 256 values here. Layouts are picked for each `C` and `C⁺`. Names, labels and splits come by
choice, so the plan is not shown to be cheap. No course is played on this design. -/
noncomputable section
namespace KeyMoves.Witness.Engine
open Common Finset Function Classical
open MoulinCores (bits)
open KeyMoves.OnEngine
open MoulinTables.Run (Frame)

/-- In each epoch and for `N = 3f + 1`, a committee has `f` lines in `C_K`, and each set of `2f + 1` or more lines has working keys. Each message has a
string. Batches hold up to 512 items, digests have 64 bytes and MACs 32, residue fields have `2^256` elements, and `2f + 1` lines sign. -/
def PremisesHold : Prop := ∃ (T : Sorts) (D : Design T) (C : Picks T), D.Ok (1 / 2 ^ 242) (1 / 2 ^ 251) (1 / 2 ^ 252) ∧ C.Ok D ∧ D.Serves false 25 ∧
  ∀ g, (∃ π : Plan D g, π.Ok C (2 ^ 256) 512 (bits 256) ∧ π.rank = Moulin.ranked ∧ ∀ w, let t := π.at' w
      (∀ P r m, ∃ s, t.X.read P r s = some m) ∧ Sizes t.F ∧ t.p.N ≤ 25 ∧ t.p.T = 2 * t.p.f + 1) ∧
    ∀ epoch, ∀ f ∈ Icc 1 8, ∃ K : Com T, K.epoch = epoch ∧ K.N = 3 * f + 1 ∧ #(K.bad D) = f ∧
      ∀ L ⊆ K.all, 2 * f + 1 ≤ #L → ∀ heard list, Fields.Ok D g ⟨K, L, heard, list, .first⟩
/-- Counts of `2^128` for each hash, `2^118` other calls and `2^113` on items. -/
def Within (wire engine moves items : ℕ) : Prop := wire ≤ 2 ^ 128 ∧ engine ≤ 2 ^ 128 ∧ moves ≤ 2 ^ 118 ∧ items ≤ 2 ^ 113
/-- **The last term can be small.** On some design with a plan that meets the premises, if the caps of any number of names sum to these counts, their errors sum to under `2^-122`, as for one key.
If each name has these caps, `2^20` names add under `2^-102`. -/
def Live : Prop := ∃ (T : Sorts) (D : Design T) (C : Picks T), D.Ok (1 / 2 ^ 242) (1 / 2 ^ 251) (1 / 2 ^ 252) ∧ C.Ok D ∧ D.Serves false 25 ∧
  ∀ g, ∃ π : Plan D g, π.Ok C (2 ^ 256) 512 (bits 256) ∧ (∀ w, Sizes (π.at' w).F) ∧ ∀ (c : OnEngine.Serving D g → Plan.Caps) (S : Finset _),
    let e := ∑ w ∈ S, π.price (2 ^ 256) 512 (bits 256) c w
    (Within (∑ w ∈ S, (c w).wire) (∑ w ∈ S, (c w).engine) (∑ w ∈ S, (c w).moves) (∑ w ∈ S, (c w).items) → e ≤ bits 122) ∧
    ((∀ w, Within (c w).wire (c w).engine (c w).moves (c w).items) → #S ≤ 2 ^ 20 → e ≤ bits 102)
/-- **The last term against the floor.** At 25 lines and `2^128` for each cap of each name, it lies under `2^-94`, the floor at `2^65` attempts, for `2^21` names and over it for `2^22`. -/
def Row : Prop := ∀ (p : MoulinTables.Profile) (F : Frame p), Sizes F → p.N = 25 →
  let one := F.error (2 ^ 256) (2 ^ 128) (3 * 2 ^ 128) + 2 * (2 ^ 128 + (3 * 2 ^ 128 + 6 * F.most * 2 ^ 128)) * (1 / 2 ^ 256)
  2 ^ 21 * one ≤ 1 / 2 ^ 94 ∧ 1 / 2 ^ 94 < 2 ^ 22 * one

section Countable
set_option synthInstance.maxSize 4000
variable {T : Sorts} [Countable T.Prof] [Countable T.Name] {p : MoulinTables.Profile}
instance : Countable (Origin T) := .of_equiv _ (proxy_equiv% (Origin T))
instance : Countable (Fields T) := .of_equiv _ (proxy_equiv% (Fields T))
instance : Countable MoulinTables.Position := .of_equiv _ (proxy_equiv% MoulinTables.Position)
instance : Countable (MoulinTables.Listing p) := .of_equiv _ (proxy_equiv% (MoulinTables.Listing p))
instance : Countable (MoulinTables.View p) := .of_equiv _ (proxy_equiv% (MoulinTables.View p))
instance : Countable (MoulinTables.Wire.Label p) := .of_equiv _ (proxy_equiv% (MoulinTables.Wire.Label p))
instance (t : Team) : Countable t.Mark := .of_equiv _ (proxy_equiv% t.Mark)
end Countable

theorem mark_finite {t : Team} (m : t.Mark) : Finite m.Val ∧ Nonempty m.Val := by
  rcases m with _ | _ | ⟨_ | _ | _, _⟩ | _ <;> exact ⟨inferInstance, inferInstance⟩
/-- The values under the labels of a team have a bounded number. -/
theorem mark_bound (t : Team) : ∃ n, ∀ m : t.Mark, Nat.card m.Val ≤ n := by
  let R := t.F.R
  refine ⟨(univ.sup fun u : t.G.Use => Nat.card (u.Ans _)) + Nat.card (t.F.Index → MoulinTables.Fp) + Nat.card (Vec 5 Fq × Vec 6 Fq) + Nat.card (R.K × R.K) +
    Nat.card (MoulinTables.Wire.Terms R) + Nat.card Unit, ?_⟩
  rintro (u | _ | ⟨_ | _ | _, _⟩ | _)
  · have := le_sup (f := fun u : t.G.Use => Nat.card (u.Ans _)) (mem_univ u); exact this.trans (by omega)
  · change Nat.card (t.F.Index → MoulinTables.Fp) ≤ _; omega
  · change Nat.card (Vec 5 Fq × Vec 6 Fq) ≤ _; omega
  · change Nat.card (R.K × R.K) ≤ _; omega
  · change Nat.card (MoulinTables.Wire.Terms R) ≤ _; omega
  · change Nat.card Unit ≤ _; omega
theorem data_finite : {d : Data | d.Ok}.Finite :=
  (Finset.finite_toSet (range 26 ×ˢ range 26 ×ˢ (Icc 1 25).powerset ×ˢ (Icc 1 25).powerset ×ˢ (Icc 1 25).powerset)).subset fun d ⟨a, b, c, e, f, g, h, i⟩ => by
    have s : Icc 1 d.1 ⊆ Icc 1 25 := Icc_subset_Icc_right c
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_powerset]
    exact ⟨by omega, by omega, e.trans s, g.trans (h.trans s), h.trans s⟩
/-- One team for each set-up, and one multiple for all. -/
theorem exists_teams : ∃ (team : Data → Team) (n : ℕ), n ≠ 0 ∧ ∀ d, d.Ok → Fits (team d) d ∧ ∀ m : (team d).Mark, Nat.card m.Val ∣ n := by
  obtain ⟨t₀, -⟩ := exists_team (4, 1, Icc 1 4, ∅, {1}) ⟨rfl, le_rfl, by decide, Subset.rfl, by decide, empty_subset _, by decide, rfl⟩
  let team (d : Data) : Team := if h : d.Ok then (exists_team d h).choose else t₀
  choose b hb using fun d => mark_bound (team d)
  let sizes := (Icc 1 (data_finite.toFinset.sup b)).filter fun n => ∃ d, d.Ok ∧ ∃ m : (team d).Mark, Nat.card m.Val = n
  refine ⟨team, sizes.lcm id, fun z => ?_, fun d h => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.lcm_eq_zero_iff.1 z
    exact absurd (mem_Icc.1 (mem_filter.1 hn).1).1 (by simp_all)
  · simp only [team, dif_pos h]; exact (exists_team d h).choose_spec
  · obtain ⟨_, _⟩ := mark_finite m
    exact Finset.dvd_lcm (f := id) (mem_filter.2 ⟨mem_Icc.2 ⟨Nat.card_pos, (hb d m).trans (le_sup (data_finite.mem_toFinset.2 h))⟩, d, h, m, rfl⟩)
theorem exists_split {S V : Type} [Finite S] [Finite V] (h : Nat.card V ∣ Nat.card S) : Nonempty (S ≃ V × Fin (Nat.card S / Nat.card V)) :=
  Finite.card_eq.1 (by rw [Nat.card_prod, Nat.card_fin, Nat.mul_div_cancel' h])

theorem premisesHold : PremisesHold := by
  obtain ⟨c, ok, e₁, e₂, e₃, forms⟩ := exists_forms
  obtain ⟨team, n, n0, fits⟩ := exists_teams
  have : NeZero n := ⟨n0⟩
  let T := sorts c (ZMod n) Unit ℕ
  obtain ⟨⟨R, reads, room⟩, sound⟩ := combSound _ c (ZMod n) Unit ℕ 25 ok
  obtain ⟨H, hH⟩ := namesExist T inferInstance inferInstance inferInstance
  let D : Design T := designOf H R false ⟨0, ()⟩
  obtain ⟨C, hC⟩ := picksExist _ D
  have serves : D.Serves false 25 := room ▸ designOf_serves H R false ⟨0, ()⟩
  refine ⟨T, D, C, ⟨hH, fun _ => (sound R reads room).mono e₁ e₂ e₃⟩, hC, serves, fun g => ⟨?_, fun epoch f hf => ?_⟩⟩
  · let data (K : Com T) (L : Finset ℕ) : Data := (K.N, K.f, L, K.bad D ∩ L, C.plus K)
    have good (w : Serving D g) : (data w.1.K w.1.L).Ok := by
      obtain ⟨adm, fit, sub, -⟩ := w.2
      obtain ⟨eN, h25⟩ := adm.1.2.2.2.2.2 rfl
      obtain ⟨p₁, p₂, p₃⟩ := hC.plus _ adm
      have := (fit.2.1 rfl).2.2
      exact ⟨eN, adm.1.threshold_eq.2, h25, sub, by change 2 * w.1.K.f + 1 ≤ #w.1.L; omega, inter_subset_left.trans p₁, p₂, p₃⟩
    obtain ⟨label, hl⟩ := exists_injective_nat ((w : Serving D g) × (team (data w.1.K w.1.L)).Mark)
    have split (w : Serving D g) (m : (team (data w.1.K w.1.L)).Mark) : Nonempty (T.S ≃ m.Val × Fin (Nat.card T.S / Nat.card m.Val)) := by
      obtain ⟨_, _⟩ := mark_finite m
      refine exists_split (((fits _ (good w)).2 m).trans ?_)
      rw [Nat.card_prod, Nat.card_zmod]; exact Dvd.intro_left _ rfl
    exact ⟨⟨fun K L => team (data K L), (forms _).some, fun w m => label ⟨w, m⟩, _, fun w m => (split w m).some, (rule D).idle, Moulin.ranked⟩,
      ⟨(rule_ok D).1, hl, fun w => (fits _ (good w)).1.1⟩, rfl, fun w => (fits _ (good w)).1.2⟩
  · obtain ⟨σ, lists⟩ := serves.lists
    have := mem_Icc.1 hf
    obtain ⟨K, -, a, b, e, adm, bad, -⟩ := lists epoch (3 * f + 1) (by omega) (by omega) (by simp; omega)
    obtain rfl : f = K.f := by omega
    exact ⟨K, a, b, bad, fun L sub hL heard list => ⟨adm, (serves.first K L adm.1 sub (by omega)).1, sub, trivial⟩⟩
theorem card_digests {p} {F : Frame p} (S : Sizes F) : (Fintype.card F.Dg : ℝ) = 2 ^ 256 * 2 ^ 256 := by rw [S.hash.1, ← pow_add]; exact Nat.cast_pow 2 512
theorem error_le {p} {F : Frame p} (S : Sizes F) (N : p.N ≤ 25) (h m : ℕ) :
    F.error (2 ^ 256) h (3 * m) ≤ (28 * h + 171 * m) ^ 2 * (3 / (2 ^ 256 * 2 ^ 256)) + (42 * h + 258 * m) / 2 ^ 256 := by
  have : (p.N : ℝ) ≤ 25 := by exact_mod_cast N
  simp only [Frame.error, card_digests S, S.hash.2, S.fields.1, S.fields.2.1, S.fields.2.2.2, SeedEngine.parts]
  push_cast
  calc _ ≤ 3 * ((25 + 3) * (h + (2 + (p.N + 1) * 0) * (3 * m)) + 3 * m : ℝ) ^ 2 / (2 ^ 256 * 2 ^ 256) + 3 * m * (1 / 2 ^ 256 + 1 / 2 ^ 256) +
        (h + (2 + (p.N + 1) * 0) * (3 * m)) * (14 * (1 / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 2 ^ 256)) := by gcongr <;> norm_num
    _ = _ := by ring
theorem live : Live := by
  obtain ⟨T, D, C, a, b, c, d⟩ := premisesHold
  refine ⟨T, D, C, a, b, c, fun g => ?_⟩
  obtain ⟨π, e, -, s⟩ := (d g).1
  have all (c : OnEngine.Serving D g → Plan.Caps) (S : Finset _) (h : Within (∑ w ∈ S, (c w).wire) (∑ w ∈ S, (c w).engine) (∑ w ∈ S, (c w).moves)
      (∑ w ∈ S, (c w).items)) : ∑ w ∈ S, π.price (2 ^ 256) 512 (bits 256) c w ≤ bits 122 := by
    have a₁ : ∑ w ∈ S, ((c w).wire : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h.1
    have a₂ : ∑ w ∈ S, ((c w).engine : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h.2.1
    have a₃ : ∑ w ∈ S, ((c w).moves : ℝ) ≤ 2 ^ 118 := by exact_mod_cast h.2.2.1
    have a₄ : ∑ w ∈ S, ((c w).items : ℝ) ≤ 2 ^ 113 := by exact_mod_cast h.2.2.2
    have sq := sum_sq_le_sq_sum_of_nonneg (s := S) (f := fun w => (28 * (c w).engine + 171 * (c w).moves : ℝ)) fun _ _ => by positivity
    have up : (∑ w ∈ S, (28 * (c w).engine + 171 * (c w).moves : ℝ)) ^ 2 ≤ (28 * 2 ^ 128 + 171 * 2 ^ 118) ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]; gcongr
    refine (sum_le_sum (g := fun w => (28 * (c w).engine + 171 * (c w).moves : ℝ) ^ 2 * (3 / (2 ^ 256 * 2 ^ 256)) +
      (42 * (c w).engine + 264 * (c w).moves + 2 * (c w).wire + 6144 * (c w).items) / 2 ^ 256) fun w _ => ?_).trans ?_
    · refine (add_le_add (error_le (s w).2.1 (s w).2.2.1 _ _) le_rfl).trans (le_of_eq ?_)
      rw [MoulinCores.Join.bits_ofNat 256]; push_cast; ring
    · rw [sum_add_distrib, ← sum_mul, ← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
        MoulinCores.Join.bits_ofNat 122]
      calc _ ≤ (28 * 2 ^ 128 + 171 * 2 ^ 118 : ℝ) ^ 2 * (3 / (2 ^ 256 * 2 ^ 256)) + (42 * 2 ^ 128 + 264 * 2 ^ 118 + 2 * 2 ^ 128 + 6144 * 2 ^ 113) / 2 ^ 256 := by
            have := sq.trans up
            gcongr
        _ ≤ _ := by norm_num
  refine ⟨π, e, fun w => (s w).2.1, fun c S => ⟨all c S, fun h n => ?_⟩⟩
  refine (sum_le_card_nsmul S _ (bits 122) fun w _ => by simpa using all c {w} (by simpa using h w)).trans ?_
  have : (#S : ℝ) ≤ 2 ^ 20 := by exact_mod_cast n
  rw [nsmul_eq_mul, MoulinCores.Join.bits_ofNat 122, MoulinCores.Join.bits_ofNat 102]
  exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
theorem row : Row := fun p F S N => by
  simp only [Frame.error, card_digests S, S.hash.2, S.fields.1, S.fields.2.1, S.fields.2.2.2, S.most, N, SeedEngine.parts]
  norm_num

end KeyMoves.Witness.Engine
