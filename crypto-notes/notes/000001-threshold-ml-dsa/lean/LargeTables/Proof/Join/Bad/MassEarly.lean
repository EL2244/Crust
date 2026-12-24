import LargeTables.Proof.Join.Bad.MassTools
import LargeTables.Proof.Join.Keeps.Facts.Base
import LargeTables.Proof.Join.Values.Run

/-! # An early name -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}

/-- The slots of e in list 1, from the values of a first batch. -/
theorem opened_first (ok : Setup F X C C') {f : F.setting.Func} {g} {L : F.Layout} {w y} (h : f.made g = some ((F.firstBatch.program L).outs C' w y)) (t s) :
    (trueOpened f g).1 t s = w.1 .long (.packed t) s + w.1 .long (.r t) s := by
  have used : (F.shape .long .laned).used = univ := (ok.frame.shapes .long .laned).1
  have one (x : F.LongWire) (ho : (F.firstBatch.program L).output .long x) (hu : ((F.firstBatch.program L).shape .long x).used = univ) :
      F.long.Has (.id _) univ F.setting.f' (fun l => point (f.outs l g) .long x) (w.1 .long x) := by
    obtain ⟨m', hm, has⟩ := F.long.has_fill univ C' (w.1 .long x) (y .long x) univ
    rw [ok.sets.2, card_univ] at has
    exact has.congr (fun l _ => by rw [point_outs h ho, hu]) fun s => hm s (mem_univ s)
  have := ((one (.packed t) ⟨_, rfl, rfl⟩ used).add (one (.r t) ⟨_, rfl, rfl⟩ used)).extend (subset_univ (F.shown F.setting.f'))
    (by rw [show #(F.shown F.setting.f') = F.setting.f' + 1 from ok.frame.engine.shown.2]; omega) s
  exact this

/-- A lane of the masks that dealers outside C' add. -/
theorem lane_masks (priv : p.Party → F.setting.Priv) (t s b) :
    F.long.out ((∑ j ∈ univ \ C', F.feed (ρ := .long) (.inl t) (F.readLong t) j (priv j)) s) (F.lane b .long) = ∑ j ∈ F.dealers (.inl t) \ C', (priv j).1.1 (t, s, b) := by
  rw [Finset.sum_apply, map_sum, Finset.sum_apply]
  have e : F.dealers (.inl t) \ C' = (univ \ C').filter (· ∈ F.dealers (.inl t)) := by ext; simp [and_comm]
  rw [e, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold Frame.feed
  split_ifs
  · show F.long.out (F.long.inn fun b => (priv j).1.1 (t, s, F.downL.lane b)) (F.downL.lane.symm b) = _
    rw [F.long.out_inn, Equiv.apply_symm_apply]
  · simp

/-- Sums of cells with one free summand at each place meet given values rarely. -/
theorem cells_mass (ok : Setup F X C C') (rid : F.Dg) (K : Entry → F.long.A) :
    mean (unif (Cells F)) (fun c => ind (∀ e, ∑ j ∈ F.dealers (.inl (F.keyAt e).1) \ C', (((c (rid, j)).1 (F.keyAt e)).val : F.long.A) = K e)) ≤ 1 / 2 ^ 297 := by
  have some (e : Entry) : (F.dealers (.inl (F.keyAt e).1) \ C').Nonempty := by
    rw [sdiff_nonempty]
    intro h
    have := card_le_card h
    rw [ok.frame.dealers.1, ok.sets.2] at this
    omega
  let d (e : Entry) : p.Party := (some e).choose
  have hd (e : Entry) : d e ∈ F.dealers (.inl (F.keyAt e).1) \ C' := (some e).choose_spec
  let put (c : Cells F) (v : Entry → Fin (2 ^ 33)) : Cells F := fun z =>
    (fun a => if h : z.1 = rid ∧ ∃ e, F.keyAt e = a ∧ d e = z.2 then v h.2.choose else (c z).1 a, (c z).2)
  have hit (c v e) : (put c v (rid, d e)).1 (F.keyAt e) = v e := by
    have h : (rid, d e).1 = rid ∧ ∃ e', F.keyAt e' = F.keyAt e ∧ d e' = (rid, d e).2 := ⟨rfl, e, rfl, rfl⟩
    exact (dif_pos h).trans (congrArg v (F.keyAt.injective h.2.choose_spec.1))
  have miss (c v e j) (hj : j ≠ d e) : (put c v (rid, j)).1 (F.keyAt e) = (c (rid, j)).1 (F.keyAt e) :=
    dif_neg fun ⟨_, e', h₁, h₂⟩ => hj (h₂.symm.trans (congrArg d (F.keyAt.injective h₁)))
  rw [mean_resample put (fun c e => (c (rid, d e)).1 (F.keyAt e)) (fun c v => ?_) fun c v => funext (hit c v)]
  · refine mean_le _ fun c _ => ?_
    have size : F.long.N = 2 ^ 64 := ok.frame.messages.sizes.2
    let S : Set (Entry → Fin (2 ^ 33)) := {v | ∀ e, ((v e).val : F.long.A) =
      K e - ∑ j ∈ (F.dealers (.inl (F.keyAt e).1) \ C').erase (d e), (((c (rid, j)).1 (F.keyAt e)).val : F.long.A)}
    have hS : S.encard ≤ (1 : ℕ) := by
      rw [Nat.cast_one, Set.encard_le_one_iff]
      intro v v' hv hv'
      funext e
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 ((hv e).trans (hv' e).symm)
      rw [size, Nat.mod_eq_of_lt ((v e).2.trans (by norm_num)), Nat.mod_eq_of_lt ((v' e).2.trans (by norm_num))] at this
      exact Fin.ext this
    refine le_trans (mean_ind_mono _ (E' := fun v => v ∈ S) fun v _ h e => ?_) ((mean_unif_set S 1 hS).trans ?_)
    · rw [← h e, ← add_sum_erase _ _ (hd e), hit, sum_congr rfl fun j hj => by rw [miss c v e j (ne_of_mem_erase hj)], add_sub_cancel_right]
    · rw [Nat.cast_one]
      refine ENNReal.div_le_div_left ?_ 1
      have nine : 9 ≤ Fintype.card Entry := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; norm_num
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, show 297 = 33 * 9 from rfl, pow_mul]
      exact pow_le_pow_right₀ (one_le_pow₀ one_le_two) nine
  · funext z
    refine Prod.ext (funext fun a => ?_) rfl
    by_cases h : z.1 = rid ∧ ∃ e, F.keyAt e = a ∧ d e = z.2
    · refine (dif_pos h).trans ?_
      show (c (rid, d h.2.choose)).1 (F.keyAt h.2.choose) = (c z).1 a
      rw [h.2.choose_spec.1, h.2.choose_spec.2, ← h.1]
    · exact (dif_neg h).trans (dif_neg h)

theorem setKey_made (f : F.setting.Func) (g : F.Dg) : ∃ new, (setKey C' key f g).made g = some (refill C' f g new) ∧ (∀ t, new .long (.r t) = none) ∧
    ∀ t, new .long (.packed t) = some (mixed (ρ := .long) (fun e : Entry => (F.keyAt e).1 = t) (fun e => pos .long (F.keyAt e).2)
      (fun e => coefficient key.2 e + 4) (slotsAt f g .long (.packed t))) :=
  ⟨_, by simp only [setKey, update_self]; rfl, fun _ => rfl, fun _ => rfl⟩

theorem early_mass' (ok : Setup F X C C') {f : F.setting.Func} {i n rid g} {B : F.setting.Record} {x} (hB : f.records rid = some B) (hx : B.x = .inl (.first, x))
    (hp : X.program .first = some B.prog) (fresh : B.first = none) (all : ∀ j ∉ C, (B.priv j).isSome) (hC : C ⊆ C') {shift} (y) (o : F.Opened) :
    mean (unif (Cells F)) (fun c => let f' := fillF C' c f; let B' := (f'.records rid).getD B
      mean B.prog.pieces fun piece => ind (trueOpened (setKey C' key (firstAt f' i n rid g B' (B.prog.outs C' (valuesOf C' f' B' piece shift) y)) g) g = o)) ≤
      1 / 2 ^ 297 := by
  obtain ⟨bx, prog, priv, first⟩ := B
  obtain rfl : prog = F.firstBatch.program (X .first) := (Option.some.inj hp).symm
  let val (e : Entry) : F.long.A := (named (fun e' : Entry => (F.keyAt e').1 = (F.keyAt e).1) (fun e' => pos .long (F.keyAt e').2)
    (fun e' => ((coefficient key.2 e' : ℤ) : F.long.A) + 4) ((F.keyAt e).2.1, F.lane (F.keyAt e).2.2 .long)).getD 0
  refine le_trans (mean_mono _ fun c _ => mean_le _ fun piece _ => ind_mono fun h e => ?_) (cells_mass ok rid fun e =>
    F.long.out (o.1 (F.keyAt e).1 (F.keyAt e).2.1) (F.lane (F.keyAt e).2.2 .long) - val e -
      F.long.out (shift.1 .long (.r (F.keyAt e).1) (F.keyAt e).2.1) (F.lane (F.keyAt e).2.2 .long))
  have hide : Hides (F := F) ⟨bx, _, priv, first⟩ := ⟨fresh, x, hx⟩
  have hB' : ((fillF C' c f).records rid).getD ⟨bx, F.firstBatch.program (X .first), priv, first⟩ =
      ⟨bx, F.firstBatch.program (X .first), fun j => if j ∈ C' then priv j else (priv j).map fun _ => conv (c (rid, j)), first⟩ := by
    simp only [fillF, hB, Option.map_some, Option.getD_some, if_pos hide]
  rw [hB'] at h
  generalize fillF C' c f = f' at h
  have up (B o) : (firstAt f' i n rid g B o).made g = some o := by simp only [firstAt, update_self]
  generalize hf : firstAt f' i n rid g _ _ = f₁ at h
  have made := (congrArg (·.made g) hf).symm.trans (up _ _)
  simp only at made
  obtain ⟨new, set, n₁, n₂⟩ := setKey_made (C' := C') (key := key) f₁ g
  rw [refill_outs ok.sets.2 made] at set
  rw [← h, opened_first ok set, map_add, Pi.add_apply]
  have named' : ∃ e', (F.keyAt e').1 = (F.keyAt e).1 ∧ pos .long (F.keyAt e').2 = ((F.keyAt e).2.1, F.lane (F.keyAt e).2.2 .long) := ⟨e, rfl, rfl⟩
  simp only [reset, n₁, n₂, Option.getD_some, Option.getD_none, mixed, valuesOf]
  rw [F.long.out_inn, Program.run_source (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
  simp only [val, named, dif_pos named', Option.getD_some]
  show _ = _ + F.long.out ((∑ j ∈ univ \ C', F.feed (ρ := .long) (.inl (F.keyAt e).1) (F.readLong _) j _ + shift.1 .long (.r (F.keyAt e).1)) _) _ - _ - _
  rw [Pi.add_apply, map_add, Pi.add_apply, lane_masks, add_sub_cancel_left, add_sub_cancel_right]
  refine sum_congr rfl fun j hj => ?_
  have out := (mem_sdiff.1 hj).2
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all j fun h => out (hC h))
  simp only at ha
  simp only [if_neg out, ha, Option.map_some, Option.getD_some, conv]

end LargeTables.Run.Over.Bad
