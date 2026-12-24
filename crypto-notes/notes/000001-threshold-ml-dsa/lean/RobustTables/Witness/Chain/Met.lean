import RobustTables.Witness.Chain.Fits
import RobustTables.Witness.Chain.Rings
import RobustTables.Witness.Chain.Course

/-! # The premises on batches and the run together are met among 4 and among 25 holders

The frame, the names and the layouts are those of the witness for batches, but that nonces lie on `κ` slots. The reading of requests refuses all that are not allowed. -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinTables.Run.Witness (Sized Roomy counted exists_pairs Gates repack)
open MoulinCores (bits Picked)
open RobustTools (Extra)
open RobustTables.Witness.Rows (panel card_panel panel_mono crew le_crew)
open Batch Batch.Witness

section Slotted
variable (p : Profile) [Few p] (g : Gates) (κ n : ℕ)
/-- The frame of batches, with nonces on the first `κ` slots. -/
@[reducible] def slotted : Frame p := { frame p g with nonceSlot := fun a => Fin.ofNat (p.f + 1) (a % κ) }
/-- The same with `n` names for rounds and for numbers of bundles. -/
abbrev framed := repack (slotted p g κ) (packer p g) n
theorem framed_spare {C C'} (P : ((framed p g κ n).setting C C').Program) (h : 3 * p.f + 1 ≤ #P.preparers) : P.Spare := by
  have k : Fintype.card ((framed p g κ n).setting C C').σ = p.f + 1 := Fintype.card_fin _
  refine ⟨by rw [k]; change 2 * p.f + _ ≤ _; omega, k.le, fun B hB => (mem_powersetCard.1 hB).2.trans (by rw [k]), fun A _ hA => ?_⟩
  obtain ⟨O, o₁, o₂⟩ := exists_subset_card_eq (s := A) (n := p.f + 1) (by change _ ≤ _ + p.f at hA; omega)
  exact ⟨O, o₁, o₂.trans k.symm, fun j _ hj => mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem hj, o₂]⟩⟩
end Slotted
theorem card_slots {f κ : ℕ} {d : DecidableEq (Fin (f + 1))} (one : 1 ≤ κ) (top : κ ≤ f + 1) (hf : f ≤ 8) :
    #(@image _ _ d (fun a => Fin.ofNat (f + 1) (a % κ)) (range 128)) = κ := by
  rw [show @image _ _ d (fun a => Fin.ofNat (f + 1) (a % κ)) (range 128) = ({i | i.val < κ} : Finset (Fin (f + 1))) from ?_, Fin.card_filter_val_lt, min_eq_right top]
  ext i
  simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
  refine ⟨?_, fun h => ⟨i, by omega, Fin.ext ?_⟩⟩
  · rintro ⟨a, -, rfl⟩
    exact (Nat.mod_le _ _).trans_lt (Nat.mod_lt _ one)
  · rw [Fin.val_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt i.2]
theorem attempts_eq {p : Profile} (F : Frame p) (r : ℕ) (b : Name) : (yard F r).firm.attempts b = List.range' (128 * b) 128 := by
  simp [Firm.attempts, yard, items, List.filterMap_map, comp_def]

theorem met {f T₁ T₂ κ : ℕ} (r : ℕ) (one : 1 ≤ f) (hf : f ≤ 8) (hs : (3 * f + 1).choose f ≤ 5200300) (h₁ : f + 1 ≤ T₁) (h₂ : T₁ ≤ T₂) (h₃ : T₂ ≤ 2 * f + 1)
    (low : 1 ≤ κ) (top : κ ≤ f + 1) : ∃ (d : MoulinTables.Chains) (F : Frame (row f T₁ T₂ (devs 17 d))) (R : (yard F r).firm.Course) (_ : Fintype F.R.R₁),
      ChainMet _ d F (yard F r) R κ := by
  obtain ⟨d, fit, x, y⟩ := MoulinTables.chainsExist .three (T₁ - f) (T₂ - f) (by omega) (by omega) (by omega) (by omega)
  have s := Sampled.smooth_pos .three
  have u := MoulinTables.Witness.wide_enough (n := 17) (by omega) (by linarith [s.1]) x.2.2.1
  have v := MoulinTables.Witness.wide_enough (n := 16) (by omega) (by linarith [s.2]) y.2.2.1
  have pos : 0 < (3 * f + 1).choose f := Nat.choose_pos (by omega)
  have big (b) : 2 * f + 1 ≤ #(crew (3 * f + 1) (2 * f + 1) b) := le_crew (by omega) b
  let p := row f T₁ T₂ (devs 17 d)
  have all : #(univ : Finset p.Party) = 3 * f + 1 := card_fin _
  have : Few p := ⟨show 3 * f + 1 + f ≤ 200 by omega, le_rfl, show 2 * f + 1 ≤ 200 by omega⟩
  have cnt : counted.wide.Counted 55 70 60 ∧ counted.narrow.Counted 63 95 70 ∧ counted.kit.Counted :=
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  let n := Fintype.card (Run.Witness.Tag (slotted p counted κ)) + (slotted p counted κ).depth + 1
  let F := framed p counted κ n
  obtain ⟨room, deep⟩ := roomy p F (show 3 * f + 1 ≤ 25 by omega) rfl cnt rfl (Fintype.card_fin _) (Fintype.card_fin _)
  have z : Sized F := let h := sized_sizes p counted n; ⟨h.1, h.2, h.3, h.4⟩
  have fo₀ := sized_ok p counted n (all ▸ show 2 * f + 1 ≤ 3 * f + 1 by omega) (Nat.sub_add_cancel pos) fun _ => ⟨fun _ => subset_univ _, fun _ => subset_univ _⟩
  have fo : F.Ok := ⟨fo₀.1, fo₀.2, fo₀.3, fo₀.4, fo₀.5, fo₀.6, fo₀.7⟩
  have fo' : (slotted p counted κ).Ok := ⟨fo₀.1, fo₀.2, fo₀.3, fo₀.4, fo₀.5, fo₀.6, fo₀.7⟩
  have ok : (yard F r).firm.Ok (bits 256) :=
    { profile := ⟨by simp [p, row]; omega, ⟨show 3 * f + 1 ≤ 256 by omega, show _ - 1 + 1 ≤ _ by omega, h₁, h₁.trans h₂⟩,
        fun _ => ⟨fun _ => card_panel _ _ (h₂.trans (h₃.trans (big _))), fun _ => card_panel _ _ (h₃.trans (big _))⟩, ⟨u.1, v.1, u.2, v.2⟩,
        Honest.ranked_injective⟩
      holders := ⟨rfl, rfl, rfl⟩, rings := rings_ok p, salts := le_rfl, items := items_ok, crews := big
      panels := fun _ => ⟨fun _ => rfl, fun _ => rfl, union_subset (filter_subset _ _) (filter_subset _ _)⟩
      nested := fun _ => .inl (panel_mono _ _ h₂) }
  have hit (s : Fin (f + 1)) : ∃ a < 128, Fin.ofNat (f + 1) a = s := ⟨s, by omega, Fin.ext (Nat.mod_eq_of_lt s.2)⟩
  obtain ⟨decode, onto⟩ := exists_decode F
  obtain ⟨D, inj⟩ := rings_checked p
  let _ : Fintype F.R.R₁ := D.points
  have apart (s t) (e : s ≠ t) := ((rings_text p).slots.2 s t e).2.1
  let R := course (X := (yard F r).firm) κ ok D apart (.refl _)
  have good : R.Ok := course_ok ok D apart _ low top (attempts_eq F r)
  have zone (b) : #(R.zone b) = lanes (yard F r).firm κ b := card_zone ok D apart _ low top b
  have parts (rid S) (a : F.Index) : (128 * lot F rid S + a.val) / 128 = lot F rid S ∧ (128 * lot F rid S + a.val) % 128 = a.val := by
    have lt : a.val < 128 := a.2
    omega
  refine ⟨d, F, R, _, rfl, ⟨fit, rfl⟩, ⟨x, y⟩, cnt, z, ⟨rfl, Fintype.card_fin _, Fintype.card_fin _, deep⟩, rings_text p, ok,
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card Common.q 11 (by norm_num)), fun rid S a h i k => ?_, fun C hC => ?_, ⟨card_slots low top hf, hit⟩,
    fun a a' => Fin.ext_iff.trans (show a % κ % (f + 1) = a' % κ % (f + 1) ↔ _ by simp only [Nat.mod_eq_of_lt ((Nat.mod_lt _ low).trans_le top)]),
    fun _ => ⟨_, rfl⟩, fun b => by rw [attempts_eq, List.length_range'], good, ⟨rfl, D.residues⟩, ?_, ⟨rfl, rfl⟩, inj, fun b => And.intro (by rw [zone, lanes]) (by rw [zone]; rfl), fun _ => rfl,
    fun s => (decode s).filter fun o => decide (Allowed κ o), fun C C' h => ?_⟩
  · obtain ⟨e₁, e₂⟩ := parts rid S a
    exact ⟨congrArg₂ (panel · · T₁) ((congrArg _ e₁).trans (crew_lot F rid h)) e₂, congrArg₂ (panel · · T₂) ((congrArg _ e₁).trans (crew_lot F rid h)) e₂⟩
  · obtain ⟨C', a, -, b⟩ := exists_subsuperset_card_eq (subset_univ C) hC ((show f ≤ 3 * f + 1 by omega).trans_eq all.symm)
    exact ⟨⟨C', b⟩, a⟩
  · show Fintype.card Dig = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (pow_mul 2 8 64).symm
  obtain ⟨e⟩ := exists_pairs room C C'
  have large (c) : 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ := by
    rcases c with _ | c | _ | _
    exacts [(SeedEngine.Witness.residues_galoisField 2 256).ge, c.elim, z.fields.2.1.ge, z.fields.2.2.2.ge]
  have whole (S : Finset p.Party) : 3 * f + 1 ≤ #S ↔ S = univ := ⟨fun h => eq_univ_of_card _ ((card_le_univ S).antisymm ((Fintype.card_fin _).trans_le h)), fun h => h ▸ all.ge⟩
  let X : Batch.Rules F C C' := ⟨fun s => (decode s).filter fun o => decide (Allowed κ o), fun o => laid e (bundled o) o.crew, fun _ _ s => nth _ s.unpair.1⟩
  have taken {s o} (h : X.request s = some o) : o.Fits ∧ Allowed κ o := by
    obtain ⟨h, fits⟩ := Option.filter_eq_some_iff.1 h
    exact ⟨of_decide_eq_true fits, of_decide_eq_true (Option.filter_eq_some_iff.1 h).2⟩
  refine ⟨extra F C C' id large, X, rfl,
    ⟨⟨card_salt, card_salt, rfl⟩, fun o => ⟨fun ⟨_, h⟩ => taken h, fun fits => ?_⟩, fun m g => ?_, fun o => ⟨fun _ => rfl, rfl, rfl, fun _ => rfl⟩, fun o =>
      ⟨fun x hx => (packed_iff fo' (by omega) (by omega) ((checked_use _ _ x).1 hx)).trans (whole _), reads_back (packer_reads p counted).1 (packer_reads p counted).2⟩⟩,
    ⟨⟨ok, h, C'.2⟩, fo, laid_ok e le_rfl room bundled _ _ fun o x b hx =>
      ⟨framed_spare p counted κ n _ (bundled_spec hx).1, (checked_use _ _ x).2 (bundled_spec hx).2.1, round_bundled hx⟩, yard_ok F rfl r, one, Nat.one_le_two_pow, large⟩,
    good, Nat.two_pow_pos _, (by decide : 0 < 128), fun t o rid a h some => ?_⟩
  · obtain ⟨s, hs⟩ := onto (some o)
    exact ⟨s, by simp only [X, Rules.request, hs, Option.filter_some, decide_eq_true fits.1, decide_eq_true fits.2, if_true]⟩
  · exact ⟨Nat.pair (Finite.equivFin _ m) (Finite.equivFin _ g), fun _ _ => by simp [X, nth_self],
      by simp only [Batch.Witness.extra, id, Nat.unpair_pair]; erw [nth_self]; rfl⟩
  · obtain ⟨e₁, e₂⟩ := parts rid o.crew a
    have many : 2 * p.f + κ ≤ #((yard F r).firm.crew (lot F rid o.crew)) :=
      ((taken h).2.resolve_left ((Nat.zero_le _).trans_lt some).ne').trans_eq (congrArg card (crew_lot F rid (taken h).1.2.1).symm)
    exact congrArg (Fin.ofNat (f + 1)) (congrArg₂ (· % ·) e₂ ((congrArg (lanes (yard F r).firm κ) e₁).trans (if_pos many)))

/-- **The premises on batches and the run together are met** among 4 holders beside 1 and among 25 beside 8, for each number `κ` of slots for nonces from 1 to `f + 1`. -/
theorem chain_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun κ low top => ?_, fun κ low top => ?_⟩
  · obtain ⟨d, F, R, _, h⟩ := met (f := 1) (T₁ := 2) (T₂ := 3) 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) low top
    exact ⟨_, d, F, _, R, _, _, rfl, h⟩
  · obtain ⟨d, F, R, _, h⟩ := met (f := 8) (T₁ := 12) (T₂ := 17) 12 (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) low top
    exact ⟨_, d, F, _, R, _, _, rfl, h⟩

end RobustTables.Chain.Witness
