import MoulinMajority.Sealed.Identify.Proof.MissPlan
/-! # The potential, where the exponent counts the batches that carry the tag -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Miss
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof MoulinMajority.Live
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles}

section
variable (on : PrepRun G → Prop) {V : World G × State G × Bool → List β}
  {vals : World G × State G × Bool → World G → PrepRun G → PrepResult G → OutputShares → β}
/-- The batch that a move may pass, if it counts. -/
def passesOn (z : World G × State G × Bool) (x : Move G) : PMF (Option (World G × PrepRun G × PrepResult G)) :=
  (z.1.ahead z.2.1.takes x).map fun y => (batchOf y).filter fun ξ => on ξ.2.1
variable {on}
theorem passesOn_sub {z : World G × State G × Bool} {x ξ} (h : some ξ ∈ (passesOn on z x).support) : some ξ ∈ (passes z x).support := by
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
  exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, (Option.filter_eq_some_iff.1 e).1⟩
theorem step_on (q : List β → X Bool) (wt : ℕ → ℝ≥0∞) (hG : G.Ok)
    (R : Live.Reads V fun z w' a κ aim => if on a then vals z w' a κ aim :: V z else V z) {z : World G × State G × Bool} {T : Tab Ora.Ans} (h : Reach z T)
    (un : z.2.2 = false) (x : Move G) : ∑' r, lazyT Ora.law (middleHost x z) T r *
        (if r.1.2.2.2 = true then 0 else wt (V r.1.2).length * lazy Ora.law (q (V r.1.2)) r.2 true) ≤
      ∑' ξ, passesOn on z x ξ * match ξ with
        | none => wt (V z).length * lazy Ora.law (q (V z)) T true
        | some ξ => wt ((V z).length + 1) * ∑' b, (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (vals z ξ.1 ξ.2.1 ξ.2.2) b *
            lazy Ora.law (q (b :: V z)) T true := by
  refine (pass_step q wt hG R h un x).trans_eq ?_
  rw [nextVals, avg_bind]
  refine Eq.trans (tsum_congr fun y => congrArg _ ?_) (avg_map' (z.1.ahead z.2.1.takes x) (fun y => (batchOf y).filter fun ξ : World G × PrepRun G × PrepResult G => on ξ.2.1) _).symm
  dsimp only [Function.comp]
  cases batchOf y with
  | none => exact avg_pure ..
  | some ξ =>
    by_cases c : on ξ.2.1
    · rw [Option.filter_some, if_pos (decide_eq_true c)]
      simp only [if_pos c]
      refine (avg_map' ..).trans (Eq.trans ?_ (congrArg (wt ((V z).length + 1) * ·)
        (avg_map' _ (vals z ξ.1 ξ.2.1 ξ.2.2) fun b => lazy Ora.law (q (b :: V z)) T true).symm))
      unfold avg
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun aim => mul_left_comm ..
    · rw [Option.filter_some, if_neg (by simpa using c)]
      simp only [if_neg c]
      exact (avg_map' ..).trans (avg_const ..)
theorem length_on (hG : G.Ok) (R : Live.Reads V fun z w' a κ aim => if on a then vals z w' a κ aim :: V z else V z) {z : World G × State G × Bool} {T}
    (h : Reach z T) (un : z.2.2 = false) (x : Move G) :
    ∀ r ∈ (lazyT Ora.law (middleHost x z) T).support, r.1.2.2.2 = false → (V r.1.2).length ≤ (V z).length + 1 := by
  intro r hr ur
  have le := step_on (fun _ => pure true) (fun k => if k ≤ (V z).length + 1 then 0 else 1) hG R h un x
  have zero := le.trans_eq (ENNReal.tsum_eq_zero.2 fun ξ => by cases ξ <;> simp)
  have := ENNReal.tsum_eq_zero.1 (le_zero_iff.1 zero) r
  by_contra c
  simp [ur, c, lazy_pure, (PMF.mem_support_iff _ _).1 hr] at this
theorem live_on (hG : G.Ok) (R : Live.Reads V fun z w' a κ aim => if on a then vals z w' a κ aim :: V z else V z)
    (init : V (World.empty, GameState.init.2, false) = []) (bad : β → X Bool) {c m n : ℕ} {p : ℝ≥0∞} (hp : p < 1)
    (calls : ∀ b, Law.Calls (fun _ => true) (bad b) c) (A : Adversary G α) (moves : Law.Calls (fun _ => true) (A ()) m)
    (new : ∀ z x T, Reach z T → z.2.2 = false → T.size ≤ ((1024 + c) * m : ℕ) → ∀ ξ, some ξ ∈ (passes z x).support →
      ∑' b, (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (vals z ξ.1 ξ.2.1 ξ.2.2) b * lazy Ora.law (bad b) T true ≤ 1 - p)
    (last : α → World G × State G × Bool → X Bool)
    (fin : ∀ o z T, Reach z T → lazy Ora.law (last o z) T true ≤
      if z.2.2 = false ∧ n ≤ (V z).length then lazy Ora.law (listFail bad (V z)) T true else 0) :
    lazy Ora.law (middleGame A last) (fun _ => none) true ≤ (1 - p) ^ n := by
  let Inv (k : ℕ) (z : World G × State G × Bool) (T : Tab Ora.Ans) : Prop := Reach z T ∧ (z.1.Oks ∧ z.2.1.Tame) ∧
    T.size + (1024 * k : ℕ) ≤ (1024 * m : ℕ) ∧ (z.2.2 = false → (V z).length + k ≤ m)
  let Ψ (z : World G × State G × Bool) (T : Tab Ora.Ans) : ℝ≥0∞ :=
    if z.2.2 = true then 0 else (1 - p)⁻¹ ^ (V z).length * lazy Ora.law (listFail bad (V z)) T true
  have ne : (1 - p) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have nt : (1 - p) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have keeps k x z T (h : Inv (k + 1) z T) : ∀ r ∈ (lazyT Ora.law (middleHost x z) T).support, Inv k r.1.2 r.2 := fun r hr => by
    obtain ⟨tame, sz⟩ := size_spends Ora.law _ _ (spends_midHost x z h.2.1) T r hr
    refine ⟨reach_step h.1 x r hr, tame, le_trans ?_ h.2.2.1, fun ur => ?_⟩
    · calc _ ≤ T.size + (1024 : ℕ) + (1024 * k : ℕ) := by gcongr
        _ = _ := by push_cast; ring
    · have un : z.2.2 = false := by
        by_contra d
        exact absurd (lost_step (by simpa using d) x T r hr) (by simp [ur])
      have := length_on hG R h.1 un x r hr ur
      have := h.2.2.2 un
      omega
  have step k x z T (h : Inv (k + 1) z T) : ∑' r, lazyT Ora.law (middleHost x z) T r * Ψ r.1.2 r.2 ≤ Ψ z T := by
    by_cases d : z.2.2 = true
    · exact (avg_le_of _ _ 0 fun r hr => (if_pos (lost_step d x T r hr)).le).trans zero_le
    · have un : z.2.2 = false := by simpa using d
      refine ((step_on (listFail bad) ((1 - p)⁻¹ ^ ·) hG R h.1 un x).trans (((tsum_congr fun ξ => by cases ξ <;> rfl).le).trans
        (pot_step bad p hp (V z) T (passesOn on z x) (fun ξ => (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (vals z ξ.1 ξ.2.1 ξ.2.2))
        (fun T' => Common.Ext T T' ∧ T'.size ≤ ((1024 + c) * m : ℕ)) (fun u hu => ⟨grows _ _ u hu, ?_⟩) ?_))).trans_eq (if_neg d).symm
      · refine (size_calls Ora.law (calls_listFail calls _) T u hu).trans ?_
        have l : (V z).length ≤ m := le_trans (Nat.le_add_right ..) (h.2.2.2 un)
        calc _ ≤ ((1024 * m : ℕ) : ℕ∞) + (c * m : ℕ) := add_le_add (le_self_add.trans h.2.2.1) (by exact_mod_cast Nat.mul_le_mul_left c l)
          _ = _ := by push_cast; ring
      · rintro _ hξ ξ rfl T' hT'
        exact new z x T' (fun g hg => h.1 g (hT'.1.agrees hg)) un hT'.2 ξ (passesOn_sub hξ)
  have start : Inv m (World.empty, GameState.init.2, false) fun _ => none :=
    ⟨reach_init, calm_init, by rw [size_empty, zero_add], fun _ => by rw [init]; simp⟩
  refine (lazy_serve_moves Ora.law middleHost last (fun k z T => if Inv k z T then (1 - p) ^ n * Ψ z T else ⊤) (fun k o z T => ?_)
    (fun k x z T => ?_) (A ()) m _ _ moves).trans_eq ?_
  · split_ifs with h
    · refine (fin o z T h.1).trans ?_
      split_ifs with e
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le e.2
        simp only [Ψ, e.1, Bool.false_eq_true, if_false]
        rw [hd, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel ne nt, one_pow, one_mul]
        exact le_mul_of_one_le_left' (one_le_pow_of_one_le' (ENNReal.one_le_inv.2 tsub_le_self) d)
      · exact zero_le
    · exact le_top
  · by_cases h : Inv (k + 1) z T
    · rw [if_pos h]
      refine (avg_mono' _ (F' := fun r => (1 - p) ^ n * Ψ r.1.2 r.2) fun r hr => (if_pos (keeps k x z T h r hr)).le).trans ?_
      unfold avg
      simp only [mul_left_comm _ ((1 - p) ^ n), ENNReal.tsum_mul_left]
      gcongr
      exact step k x z T h
    · rw [if_neg h]; exact le_top
  · rw [if_pos start]
    simp only [Ψ, init, Bool.false_eq_true, if_false, List.length_nil, pow_zero, listFail, lazy_pure, PMF.pure_apply, if_true, mul_one]
end

variable {tag : Dig → Dig → Prop} {w w' : World G} {s s' : State G} {ds ds' : List (Due G)} {no : ℕ} {D : Due G}
theorem tagAt_iff (hG : G.Ok) (W : Well w g s ds) (hD : ds[no]? = some D) (l : Bool) :
    TagAt tag (w, s, l) no ↔ tag (D.base.reply 1).sid (D.base.reply 2).sid :=
  ⟨fun ⟨_, pin, u⟩ => (pin.unique hG W.sane (pins_of W hD)).1 ▸ u, fun u => ⟨D, pins_of W hD, u⟩⟩
/-- The entry of session number no, if it carries the tag. -/
def entryIf (tag : Dig → Dig → Prop) (z : World G × State G × Bool) (no : ℕ) : Option (Live.Entry G) := if TagAt tag z no then batchAt z no else none
theorem entryIf_none {z : World G × State G × Bool} (h : batchAt z no = none) : entryIf tag z no = none := by rw [entryIf, h, ite_self]
theorem entryIf_stays (hG : G.Ok) (W : Well w g s ds) (W' : Well w' g s' (ds ++ ds')) (e : w.Grows w') (hno : no < w.committed.length) (l l' : Bool) :
    entryIf tag (w', s', l') no = entryIf tag (w, s, l) no := by
  have lt : no < ds.length := W.owes.length ▸ hno
  have hD : ds[no]? = some ds[no] := List.getElem?_eq_getElem lt
  rw [entryIf, entryIf, batchAt_stays hG W W' e hno l l', propext (tagAt_iff hG W hD l),
    propext (tagAt_iff hG W' (by rw [List.getElem?_append_left lt, hD]) l')]
theorem tagged_eq {z z' : World G × State G × Bool} (e : z'.1.committed = z.1.committed)
    (old : ∀ no < z.1.committed.length, entryIf tag z' no = entryIf tag z no) : tagged tag z' = tagged tag z := by
  rw [tagged, e]
  exact List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))
theorem tagged_snoc {z z' : World G × State G × Bool} {y} (e : z'.1.committed = z.1.committed ++ [y])
    (old : ∀ no < z.1.committed.length, entryIf tag z' no = entryIf tag z no) :
    tagged tag z' = (entryIf tag z' z.1.committed.length).toList ++ tagged tag z := by
  change List.filterMap (entryIf tag z') _ = _ ++ List.filterMap (entryIf tag z) _
  rw [e, List.length_append, List.length_singleton, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.filterMap_append, List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))]
  cases h : entryIf tag z' z.1.committed.length <;> simp [h]
theorem reads_tagged (hG : G.Ok) : Live.Reads (tagged (G := G) tag) fun z w' a κ aim =>
    if tag (a.transcript.reply 1).sid (a.transcript.reply 2).sid then drawnOf z w' a κ aim :: tagged tag z else tagged tag z where
  keep g z x h un r hr ur nb := by
    obtain ⟨w, s, l⟩ := z
    obtain rfl : l = false := un
    obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
    have e := grows_step hG (planned G hG) W.sane hr
    have old (no) (m : no < w.committed.length) : entryIf tag r.2 no = entryIf tag (w, s, false) no := by
      rcases step_dues hG W hr ur with ⟨-, W'⟩ | ⟨w', a, κ, I, aim, -, π, u, -, -, -, W'⟩
      · exact entryIf_stays (ds' := []) hG W (by rwa [List.append_nil]) e m _ _
      · exact entryIf_stays hG W W' e m _ _
    rcases nb with e | ⟨I, v, e, n⟩
    · exact tagged_eq e old
    · refine (tagged_snoc e old).trans (congrArg (·.toList ++ tagged tag (w, s, false)) (?_ : _ = none))
      refine entryIf_none (batchAt_none fun y hy => ?_)
      cases (List.getElem?_concat_length ..).symm.trans ((congrArg (·[w.committed.length]?) e).symm.trans hy)
      exact fun b => n (isBatch_iff.2 b)
  adds g z w' a κ I h un P := by
    rintro ⟨x, f, hy⟩ lk bt sound aim - π u r hr ur
    obtain ⟨w, s, l⟩ := z
    obtain rfl : l = false := un
    obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
    have W' := well_new hG W P lk sound r hr
    have pw : w'.committed = w.committed := P.grows.passed
    have hD : (ds ++ [w'.due a κ s])[w.committed.length]? = some (w'.due a κ s) := W.owes.length ▸ List.getElem?_concat_length ..
    have four : 4 ≤ (a.transcript.upto (a.transcript.past.length - 1)).past.length := (pins_of W' hD).pays.long.2 (isBatch_iff.1 bt).new
    rw [Transcript.upto_size] at four
    refine (tagged_snoc (z := (w, s, false)) (congrArg (· ++ [(I, _)]) pw) fun no m =>
      entryIf_stays hG W W' (grows_pass hG W.sane P lk hy _) m false r.2.2).trans ?_
    have e : entryIf tag (w'.with I (w'.added a κ aim π + Live.wideOf a u), r.2.1, r.2.2) w.committed.length =
        if tag (a.transcript.reply 1).sid (a.transcript.reply 2).sid then some (drawnOf (w, s, false) w' a κ aim) else none := by
      rw [entryIf, batchAt_new hG W pw (isBatch_iff.1 bt) W' false r.2.2, propext (tagAt_iff hG W' hD r.2.2)]
      simp only [World.due, a.transcript.reply_upto (k := 1) (by omega : 1 - 1 < a.transcript.past.length - 1),
        a.transcript.reply_upto (k := 2) (by omega : 2 - 1 < a.transcript.past.length - 1)]
    refine (congrArg (·.toList ++ tagged tag (w, s, false)) e).trans ?_
    split_ifs <;> rfl
theorem taggedFail : TaggedFail := fun G α A tag δ m k M hG pos moves => by
  set u : ℝ≥0∞ := δ + oldPoints ((1024 + 35) * M + 1 + 2) with hu
  by_cases big : 1 ≤ u
  · exact (PMF.coe_le_one _ _).trans (one_le_pow₀ big)
  have e : 1 - (1 - u) = u := ENNReal.sub_sub_cancel ENNReal.one_ne_top (not_le.1 big).le
  have pos : u ≠ 0 := fun z => pos (le_zero_iff.1 (z ▸ hu ▸ le_self_add))
  rw [← e]
  refine live_on hG (reads_tagged (tag := tag) hG) rfl (Live.Entry.fails δ m) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero pos)
    (calls_fails δ m) A moves (fun z x T reach un size ξ hξ => e.symm ▸ fails_new hG reach un size hξ) _ fun o z T _ => ?_
  rw [allFail]
  split_ifs
  · exact le_rfl
  · rw [lazy_pure, PMF.pure_apply, if_neg nofun]
end MoulinMajority.Sealed.Identify.Miss
