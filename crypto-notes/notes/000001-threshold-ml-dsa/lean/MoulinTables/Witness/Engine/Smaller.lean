import MoulinTables.Witness.Engine.Passes
import MoulinTables.Witness.Engine.Smaller.Tools

/-! # Batches with no kit take the smaller check ring, and coins come from a stream -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness SeedEngine.Specified Frame
open MoulinCores (bits)
open MoulinCores.Run.Witness (checkOf)
open MoulinCores.Run.Witness.Nine (Small Big card_small card_big embed fifteen)
open MoulinTables.Witness (large rows_ok)
open scoped ENNReal

variable (κ : ℕ) [Fact (κ ≤ 8)]
instance : Fintype (Low tower.high 17) := Fintype.ofFinite _
/-- The check ring modulo `2^17`. -/
@[reducible] def lower : Smaller (words κ) where
  size := 16
  check := checkOf (((tower.low.spots (small κ)).map tower.emb).map (Ideal.Quotient.mk (Ideal.span {(2 : tower.high.R) ^ (16 + 1)})))
    (residues_low tower.high 16 ▸ fifteen)
  emb := (Ideal.Quotient.mk _).comp tower.emb
  points := ⟨fun _ => rfl, fun _ => rfl⟩
  char := char_low tower.high (by norm_num)
/-- The frame with 13 levels, 5,900 weights a side, this ring, and streams of `n` strings of 32 bytes. -/
@[reducible] def streamed (n : ℕ) : Frame large :=
  { resize (frame κ counted) 13 5900 with small := lower κ, Tail := Bytes32 n, tail := inferInstance, tail' := inferInstance }
/-- An element of `K` takes one string, and an element of the two rings 22 and 17. -/
theorem card_coins (n : ℕ) : Fintype.card (streamed κ n).Coins = (2 ^ 256) ^ (40 * 11801) := by
  have ι : Fintype.card tower.high.ι = 256 := Nat.pow_right_injective le_rfl ((card_basis tower.high).trans card_big)
  have a : Fintype.card ((streamed κ n).check none).Λ = 2 ^ 256 := cardK
  have b : Fintype.card ((streamed κ n).check (some false)).Λ = (2 ^ 256) ^ 22 :=
    Nat.card_eq_fintype_card.symm.trans ((card_ring tower.high).trans (by rw [ι, ← pow_mul, ← pow_mul]))
  have c : Fintype.card ((streamed κ n).check (some true)).Λ = (2 ^ 256) ^ 17 :=
    Nat.card_eq_fintype_card.symm.trans ((card_low tower.high (m := 17) (by norm_num)).trans (by rw [ι, ← pow_mul, ← pow_mul]))
  rw [Fintype.card_pi, Fintype.prod_option, Fintype.prod_bool]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, a, b, c]
  generalize 2 ^ 256 = x
  simp only [← pow_mul, ← pow_add, ← pow_succ]
theorem short_sizes {p : Profile} {F : Frame p} {o : F.Order} (h : o.kits = 0) (x : F.Spot) (n) (hx : o.Has x.item) (e : x.sort = .ring n) : n ≤ 16 := by
  have no {a : F.Index} : ¬ o.Has (false, a) := fun z => absurd (h ▸ z : a.val < 0) (Nat.not_lt_zero _)
  rcases x with ((⟨_, _, b⟩ | ⟨_, _, b⟩ | _) | ⟨_, _ | _⟩ | _) | _ | _ | _ | _ | _ | _ | _ <;> first | exact (no hx).elim | cases e
  all_goals first | decide | exact Fin.le_def.2 (by simp [Root.size] <;> omega)

/-- **The smaller ring and coins from a stream.** On the row 17 of 25 beside 8, one deployment takes a check ring of characteristic `2^17` for the batches
with no kit and the ring modulo `2^22` for all others. Its programs read all coins as strings of 32 bytes from a stream that never runs out. A first batch of
128 nonces and coins with no kit passes on the messages of the engine, but for `390/2^256`. -/
theorem smaller_streamed : ∃ F : Frame large, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧ F.small.size = 16 ∧
    Fintype.card F.R.Slot = 1 ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧
    ∃ J : Bool → Course F.Tail, (∀ i t, ¬ (J i).Short t) ∧ (∀ i k, ∀ d ∈ (J i).rules k, d = .element) ∧
    ∃ D : F.Deployment, D.Ok (2 ^ 256) (bits 256) ∧ (∀ o, (D.plan o).small ↔ o.kits = 0) ∧ ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
      (∀ x y, X.profile.parse x = some y → Specified.Follows (G := F.setting C C') J y.prog) ∧ Suffices X.profile 0 ∧ ∃ write, ∀ g s ring known lead back,
        let u := Honest.plan X ⟨128, 0, 128, fun _ => g⟩ s ring known write lead back
        mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨strings, card⟩ : ∃ n, Fintype.card (streamed 0 n).Coins = (2 ^ 256) ^ n := ⟨_, card_coins 0 _⟩
  let F := streamed 0 strings
  have cnt : F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted :=
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have s := Sizes.sizes F rfl cnt
  have room : Roomy F := ⟨s.1.trans (by simp [F]), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul s.1 s.2.1
      _ < 8 ^ 13 := by norm_num⟩
  have z₀ := sized 0 counted 13 5900
  have z : Sized F := ⟨z₀.most, z₀.hash, ⟨z₀.fields.1, z₀.fields.2.1, z₀.fields.2.2.1, (residues_low tower.high 16).trans card_big⟩, z₀.strings⟩
  have f := frame_ok 0 counted 13 5900
  have fo : F.Ok := ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  obtain ⟨read, rd⟩ := deployed_reads F (.refl ℕ)
  obtain ⟨φ, fits, even⟩ := fits_all strings F.Coins card
  let plan (o : F.Order) : F.Plan := { Plain.plan e (bare F) with small := decide (o.kits = 0), coins := fun _ => (course strings true).read φ }
  have ok : Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) :=
    ⟨rows_ok.1, rings_ok 0, fo, (by decide : 1 ≤ 8), fun o _ => Plain.plan_with fo.preparers room e (bare F) o (fun _ b => Empty.elim b)
      (decide (o.kits = 0)) (fun _ => (course strings true).read φ) (fun _ => by convert even) fun h => short_sizes (of_decide_eq_true h), Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
  refine ⟨F, cnt, z, rfl, Fintype.card_fin 1, rfl, Fintype.card_fin _, Fintype.card_fin _, course strings, never_short _,
    fun _ _ _ h => List.eq_of_mem_replicate h, _, ok, fun o => decide_eq_true_iff, fun C C' h => ?_⟩
  intro X
  have one : Subsingleton (F.setting C C').Expansion := ⟨fun _ _ => Prod.ext (funext fun t => t.1.elim) (funext fun t => t.1.elim)⟩
  have coins (o : F.Order) (r) : (o.program (X.layout o)).coins r = (course strings true).read (Coins.at C C' ∘ φ) := funext fun y =>
    (congrArg (Coins.at C C') (if_neg (never_short _ _ _))).trans (if_neg (never_short _ _ _)).symm
  have prog {x y} (hy : X.profile.parse x = some y) : ∃ o : F.Order, y.prog = o.program (X.layout o) := by
    rcases x with o | x
    · simp only [Rules.profile] at hy
      split_ifs at hy; cases hy; exact ⟨o, rfl⟩
    · cases hy
  refine ⟨fun x y hy => ?_, ⟨∅, by simp, fun x y hy t _ => ?_⟩, ?_⟩
  · obtain ⟨o, e⟩ := prog hy
    obtain ⟨ok', Rest, r₁, r₂, e', bij⟩ := fits
    exact e ▸ ⟨fun r => ⟨true, _, ⟨ok', Rest, r₁, r₂, e', ((Deploy.coinsEquiv C C').symm.prodCongr (.refl Rest)).bijective.bijOn_univ.comp bij⟩, coins o r⟩,
      fun b => ⟨false, _, fits_none _ 0, funext fun _ => Subsingleton.elim ..⟩⟩
  · obtain ⟨o, e⟩ := prog hy
    exact e ▸ ⟨fun r u => by rw [coins]; exact (if_neg (never_short _ _ _)).trans (if_neg (never_short _ _ _)).symm, fun _ _ => Subsingleton.elim ..⟩
  · obtain ⟨write, hw⟩ := rd plan C C'
    exact ⟨fun _ => write, fun g s ring known lead back => (Honest.batch_passes_on_engine _ _ C C' _ _ _ _ s ring known _ lead back
      ((deploys _ _ _ _ _ ok).1 C C' h) ⟨le_rfl, Nat.zero_le _, le_rfl⟩ (fun _ => rfl) (fun P r m hm => hw P r m hm) fun _ b => Empty.elim b).trans
      (Passes.node_small z rfl _ ok _ ⟨le_rfl, Nat.zero_le _, le_rfl⟩)⟩
/-- **Control.** A check ring that is too small cannot test a value: there is no way into it at all. So, by hand, a batch with a kit cannot take the ring modulo `2^17`. -/
theorem too_small {H σ : Type} {w : MoulinCores.Run.Words H σ 21} (c : Smaller w) (m : Fin 22) (h : c.size < m) : IsEmpty ((w.kind m).Into c.check) := ⟨fun ι => by
  have := c.char
  have z := (ι.zero (w.alg (2 ^ (c.size.val + 1) : ℕ)) ⟨_, rfl⟩).1 (by rw [map_natCast, map_natCast, CharP.cast_eq_zero, mul_zero])
  change ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (m.val + 1))) (w.pr (w.alg _)) = 0 at z
  rw [w.pr_alg, map_natCast, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at z
  exact absurd (Fin.lt_def.1 h) (by omega)⟩

end MoulinTables.Run.Witness
