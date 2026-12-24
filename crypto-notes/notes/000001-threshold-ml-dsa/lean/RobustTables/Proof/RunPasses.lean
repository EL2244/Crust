import RobustTables.Proof.RunPasses.Shares
import RobustTables.Statement.Run.Game
import RobustTools.Proof.EntriesForm
import RobustTools.Proof.WordsLaw
import SeedEngine.Proof.CheckVerdict

/-! # The run for `u`: true replies pass -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open SeedEngine.Points (Shares)
open RobustTools (basis word entry)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C' : Finset p.Party} {G : Y.Ground} {b : Name} {u v : Y.Sight} {ε : ℝ}

/-- The rule on the layout of one batch in the premises. -/
abbrev Lays (Y : X.Course) (b : Name) : Prop := #(Y.zone b) + 2 * p.f ≤ #(X.crew b) ∧ ∀ a ∈ X.attempts b, Y.slotOf a ∈ Y.zone b ∧ (Y.group a).val < Y.width b ∧
  ∀ a' ∈ X.attempts b, Y.group a = Y.group a' → Y.slotOf a = Y.slotOf a' → a = a'
/-- **The terms of round 1, under any words, decode to `u - r`.** -/
theorem decode_first (hR : X.R.Ok ε) (tw : Doubles Y) (lay : Lays Y b) (hf : #C' = p.f) (j₀ : p.Party) {a} (ha : a ∈ X.attempts b) (c : Fin 256)
    (w : Sets p.Party p.f → RobustTools.Coeffs p.Party X.R.R₁) :
    Y.slots₁.decode (X.crew b) (fun j => u.terms C' G b j (.inl (Y.group a, c)) + word Y.slots₁ (X.crew b) (Y.zone b) w j) (Y.slotOf a) =
      X.R.up₁ ((product (G.under.x a) G.under.s c : Short) - G.under.r a c) := by
  let S := {a' ∈ (X.attempts b).toFinset | Y.group a' = Y.group a}
  have := (RobustTools.Proof.wordDecodes _ _ _ _ Y.slots₁ p.f (X.crew b) w (fun t j => ∑ a' ∈ S with Y.slotOf a' = t, G.form C' j a' c)
    fun t => ∑ a' ∈ S with Y.slotOf a' = t, G.form ∅ j₀ a' c).1 (Y.zone b) (by omega) (fun s _ => Shares.sum _ fun a' h => by
      obtain rfl := (mem_filter.1 h).2; exact hf ▸ (shares_form j₀ hR tw a' c).of_univ _) _ (lay.2 a ha).1
  rw [sum_eq_single_of_mem a (by simp [S, ha]) fun a' h ne => (ne ((lay.2 a ha).2.2 a' (List.mem_toFinset.1 (mem_filter.1 (mem_filter.1 h).1).1)
    (mem_filter.1 (mem_filter.1 h).1).2.symm (mem_filter.1 h).2.symm).symm).elim, form_value j₀ tw] at this
  refine Eq.trans (congrArg (Y.slots₁.decode _ · _) (funext fun j => congrArg (· + _) ?_)) this
  refine (sum_fiberwise_of_maps_to (s := S) (t := Y.zone b) (g := Y.slotOf) (fun a' h => (lay.2 a' (List.mem_toFinset.1 (mem_filter.1 h).1)).1) _).symm.trans ?_
  exact sum_congr rfl fun t _ => (sum_congr rfl fun a' h => by rw [(mem_filter.1 h).2]).trans (mul_sum ..).symm
theorem true_first (hR : X.R.Ok ε) (tw : Doubles Y) (lay : Lays Y b) (hf : #C' = p.f) (j₀ : p.Party) {a} (ha : a ∈ X.attempts b) (c : Fin 256) :
    Y.slots₁.decode (X.crew b) (fun j => u.terms C' G b j (.inl (Y.group a, c))) (Y.slotOf a) =
      X.R.up₁ ((product (G.under.x a) G.under.s c : Short) - G.under.r a c) := by
  simpa [word, RobustTools.wordPiece] using decode_first (u := u) (G := G) hR tw lay hf j₀ ha c 0

/-! ## Earlier views -/
theorem start_congr (h : v.said.head? = u.said.head?) (j) : v.start C' G b j = u.start C' G b j := by
  have e₁ : v.first = u.first := by simp only [Sight.first, h]
  have e₂ : v.weight = u.weight := by funext a c; simp only [Sight.weight, h]
  unfold Sight.start Sight.joined
  rw [e₁, e₂]
theorem folded_congr {n : ℕ} (h : ∀ k ≤ n, v.said[k]? = u.said[k]?) (j l) : v.folded C' G b j l n = u.folded C' G b j l n := by
  induction n with
  | zero => exact start_congr (by simpa only [List.head?_eq_getElem?] using h 0 le_rfl) j
  | succ n ih => simp only [Sight.folded, ih fun k hk => h k (by omega), Sight.kept, Sight.coin, h (n + 1) le_rfl]
theorem folded_take {n k : ℕ} (h : n < k) (j l) : Sight.folded C' G b j { u with said := u.said.take k } l n = u.folded C' G b j l n :=
  folded_congr (fun i hi => List.getElem?_take_of_lt (by omega)) j l
theorem folded_off (lay : Lays Y b) {s} (hs : s ∉ Y.zone b) (j l n k) : (u.folded C' G b j l n).X s k = 0 := by
  induction n generalizing k with
  | zero =>
    have e {m} (g : Name → Vec m X.R.R₁) : u.joined b g s = fun _ => 0 := funext fun i => sum_eq_zero fun a ha =>
      (hs ((mem_filter.1 ha).2 ▸ (lay.2 a (List.mem_toFinset.1 (mem_filter.1 ha).1)).1)).elim
    simp only [Sight.folded, Sight.start, e, if_neg hs, List.ofFn_const, List.getD_eq_getElem?_getD]
    cases h : (_ : List Y.Λ)[k]? with
    | none => rfl
    | some x =>
      have := List.mem_of_getElem? h
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at this
      rcases this with (⟨-, e⟩ | ⟨-, e⟩) | e <;> exact e
  | succ n ih => simp [Sight.folded, Triple.next, SeedEngine.fold, ih]

/-! ## The tested values -/
variable (j₀ : p.Party) (hX : X.Ok ε) (hf : #C' = p.f)
include hX hf
theorem wide : 2 * #C' < #(X.crew b) := by have := hX.crews b; have := hX.holders.2.1; omega
/-- After a true first reply, the first claim has no error in any slot. -/
theorem start_zero (tw : Doubles Y) (lay : Lays Y b) (h : u.AllTrue C' G b) (pos : 0 < u.said.length) (s) {n} (hn : 2816 ≤ n) :
    SeedEngine.inner n ((u.start ∅ G b j₀).X s) ((u.start ∅ G b j₀).Y s) - (u.start ∅ G b j₀).Z s = 0 := by
  obtain ⟨t, e⟩ := h 0 pos
  have hd : u.said.head? = some u.said[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos]
  rw [start_error s j₀ hn]
  refine sum_eq_zero fun a ha => sum_eq_zero fun c _ => ?_
  generalize u.said[0] = y at t e hd
  obtain ⟨_ | _ | _, z⟩ := y
  · have := e a (List.mem_toFinset.1 (mem_filter.1 ha).1) c
    rw [true_first hX.rings tw lay hf j₀ (List.mem_toFinset.1 (mem_filter.1 ha).1)] at this
    simp only [Sight.first, hd, form_value j₀ tw, this, sub_self, map_zero, mul_zero]
  all_goals simp [Sight.Takes] at t
variable (ok : Y.Ok) {l : List ℕ} (hl : Y.blocks b = some l) (len : u.said.length = l.length + 2) (h : u.AllTrue C' G b)
include ok hl len h
theorem folded_zero {n} (hn : n ≤ l.length) : (u.folded ∅ G b j₀ l n).error (l.drop n).prod = 0 := by
  have bl := ok.blocks b
  simp only [hl] at bl
  induction n with
  | zero => exact sum_eq_zero fun s _ => start_zero j₀ hX hf ok.twice (ok.layout b) h (by omega) s bl.2.2.le
  | succ n ih =>
    have g : l.getD n 0 = l[n] := List.getD_eq_getElem _ _ hn
    have r := bl.2.1 _ (List.getElem_mem hn)
    rw [Sight.folded, SeedEngine.Proof.Check.error_next_true ok.ring.2.1 (g ▸ r.1) (g ▸ r.2), g, ← List.prod_cons, ← List.drop_eq_getElem_cons hn, ih (by omega), mul_zero]
    intro m hm
    rw [mem_Ico] at hm
    have m15 : m < 15 := by omega
    obtain ⟨t, e⟩ := h (n + 1) (by omega)
    have hd : u.said[n + 1]? = some u.said[n + 1] := List.getElem?_eq_getElem _
    have tk : (u.said.take (n + 1)).length = n + 1 := List.length_take_of_le (by omega)
    generalize u.said[n + 1] = y at t e hd
    obtain ⟨_ | x | _, z⟩ := y
    · simp [Sight.Takes, tk] at t
    · have ne : X.crew b ≠ ∅ := (card_pos.1 (by have := wide hX hf (b := b); omega)).ne_empty
      have := e ⟨m, m15⟩ (by simp only [Sight.frame, tk, hl, Option.getD_some, Nat.add_sub_cancel]; rwa [if_pos (by omega)])
      simp only [Sight.terms, tk, hl, Option.getD_some, Nat.add_sub_cancel, folded_take n.lt_succ_self, sum_sub_distrib] at this
      rw [sum_comm, ((shares_mask j₀ n m).mono (by omega)).interpolate (Set.subset_univ _) (wide hX hf), sum_congr rfl fun s _ =>
        ((SeedEngine.Proof.levelShares _ _ _ _ _ _ _ Y.node default _ _ (shared_folded j₀ hX.rings ok.twice l n)).1 _ _ _ s).interpolate
          (Set.subset_univ _) (wide hX hf)] at this
      simp only [Sight.kept, hd, dif_pos m15, this, add_sub_cancel]
    · simp [Sight.Takes, tk, hl] at t; omega
theorem opened_true (s) : u.opened b s = (u.folded ∅ G b j₀ l l.length).X s 0 := by
  obtain ⟨t, e⟩ := h (l.length + 1) (by omega)
  have hd : u.said.getLast? = some u.said[l.length + 1] := by
    rw [List.getLast?_eq_getElem?, show u.said.length - 1 = l.length + 1 by omega]; exact List.getElem?_eq_getElem _
  have tk : (u.said.take (l.length + 1)).length = l.length + 1 := List.length_take_of_le (by omega)
  generalize u.said[l.length + 1] = y at t e hd
  obtain ⟨_ | _ | x, z⟩ := y
  · simp [Sight.Takes, tk] at t
  · simp [Sight.Takes, tk, hl] at t
  simp only [Sight.opened, hd]
  split_ifs with hs
  · have := e s hs
    simp only [Sight.terms, hl, Option.getD_some, folded_take l.length.lt_succ_self] at this
    exact this.trans ((((shared_folded j₀ hX.rings ok.twice l _ s).1 0).mono (by omega)).interpolate (Set.subset_univ _) (wide hX hf))
  · exact (folded_off (ok.layout b) hs ..).symm
omit hl len h in
/-- **On true replies all tested values are zero,** with folds and with none, for all coins. -/
theorem tested_zero (len : u.said.length = Sight.rounds Y b) (h : u.AllTrue C' G b) (i) : ∑ s, u.tested ∅ G b j₀ i s = 0 := by
  cases hl : Y.blocks b with
  | none =>
    simp only [Sight.rounds, hl, Option.elim] at len
    simp only [Sight.tested, hl]
    cases i
    exacts [sum_eq_zero fun s _ => start_zero j₀ hX hf ok.twice (ok.layout b) h (by omega) s le_rfl, sum_const_zero]
  | some l =>
    simp only [Sight.rounds, hl, Option.elim] at len
    simp only [Sight.tested, hl]
    exact (SeedEngine.Proof.Check.tested_eq_zero_iff _ _).2 ⟨by simpa using folded_zero j₀ hX hf ok hl len h le_rfl, opened_true j₀ hX hf ok hl len h⟩ i
omit hl len h in
/-- The points on the tested wires share the tested values, with a degree `d` that leaves room for a blind. -/
theorem tested_shared : ∃ d, p.f + d < #(X.crew b) ∧ ∀ i s, Y.pts.Shares (Y.slotsΛ.a s) (X.crew b) d (u.tested C' G b · i s) (u.tested ∅ G b j₀ i s) := by
  have bl := ok.blocks b
  cases hl : Y.blocks b with
  | none =>
    simp only [hl] at bl
    have := shared_start (u := u) (G := G) (b := b) (C' := C') j₀ hX.rings ok.twice
    refine ⟨2 * #C', by omega, fun i s => ?_⟩
    simp only [Sight.tested, hl]
    cases i
    exacts [(SeedEngine.Proof.noFold _ _ _ _ _ _ _ _ _ _ s (this s).1 (this s).2.1 (this s).2.2).of_univ _, Shares.zero ..]
  | some l =>
    refine ⟨#C', by have := wide hX hf (b := b); omega, fun i s => ?_⟩
    simp only [Sight.tested, hl]
    exact (SeedEngine.Proof.Rows.shares_tested (shared_folded j₀ hX.rings ok.twice l _) _ i s).of_univ _
end RobustTables.Passes

namespace RobustTables
open Passes Finset
/-- **True replies pass.** The terms of round 1 decode to `e_u`, and after true replies all entries of the tally sum to zero. -/
theorem runPasses : RunPasses := by
  intro p X Y _ _ C U ε G b u fine ok
  obtain ⟨j₀, -⟩ := card_pos.1 (show 0 < #(X.crew b) by have := wide fine.ok fine.card (b := b); omega)
  refine ⟨fun K a ha c => (true_first fine.ok.rings ok.twice (ok.layout b) fine.card j₀ ha c).symm, fun len h β w => ?_⟩
  obtain ⟨d, hd, sh⟩ := tested_shared (u := u) (G := G) (b := b) j₀ fine.ok fine.card ok
  rw [((RobustTools.Proof.entryForm_of RobustTools.Proof.wordForm _ _ _ _ _ Y.slotsΛ p.f d default C _ U ∅ β _ _ w).2 hd sh).2]
  simp only [tested_zero j₀ fine.ok fine.card ok len h, mul_zero, sum_const_zero]
end RobustTables
