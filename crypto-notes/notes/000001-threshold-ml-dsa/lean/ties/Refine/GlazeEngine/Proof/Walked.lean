import Refine.GlazeEngine.Proof.Through
import Refine.MoulinUnaided.Proof.Engine.Path
import Refine.MoulinUnaided.Proof.Engine.Join
import Glaze.Game.Proof.Engine.Fits
import Glaze.Game.Proof.Engine.Masks
/-! # The rounds of the program, the lanes and the handed products against the model's party -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Common _root_.Moulin Finset
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Form
open _root_.Glaze.Game.OnEngine hiding Fits
open _root_.Moulin.Engine (Setup Scene Got Sent Var Cell Results Heard Rounds nth)
variable {G : Setup} {r : Request} {D : Scene G} {j : Moulin.Engine.Party G} {σ : Seat}
set_option maxRecDepth 4000

/-- Rounds that open no toss, list nothing, read the opened values alone, and open at most n forms. All forms meet ok. -/
def Tame (ok : Form → Prop) : Rounds G (Option Results) → ℕ → Prop
  | .done o, _ => ∀ x ∈ o, ∀ f ∈ x.held, ok f
  | .step toss say v k, n => toss = false ∧ say = false ∧ (∀ h : Heard G, k h = k ⟨0, 0, h.v⟩) ∧ v.length ≤ n ∧ (∀ f ∈ v, ok f) ∧
      ∀ h, Tame ok (k h) (n - v.length)
theorem walk_path {β ω : Type} {read : List (Form × Fp) → ω} {h : Holder} {τ given why} {keep : Results → β} {s₀}
    (F : Rounds G (Option Results)) : ∀ {n}, Tame (fun f => h.share f = D.share j τ f) F n → ∀ seen s₁ heard tr out, seen.flatten = s₀ ++ s₁ →
    Goes (Runs.walk read h why keep F seen) tr out → ∀ rs : List (Got G), rs.map (·.body.vals) = tr.map (·.2) →
    ∃ o g seen, ∃ ms : List (Sent G), out = (keep o, read (s₀ ++ seen)) ∧ o.held.map h.share = o.held.map (D.share j τ) ∧
      ms.map (·.body.vals) = tr.map (·.1) ∧ seen.length ≤ s₁.length + n ∧
      Engine.Path (D.shows j τ given F heard s₁).run (ms.zip rs) (some (some o, g, seen)) := by
  induction F with
  | done b =>
    intro n tame seen s₁ heard tr out e go rs _
    rcases b with _ | o <;> rw [Runs.walk] at go <;> cases go
    exact ⟨o, heard, s₁, [], by rw [e], List.map_congr_left (tame o rfl), rfl, by omega, .ret _⟩
  | step toss say v k ih =>
    rintro n ⟨rfl, rfl, same, few, ok, tame⟩ seen s₁ heard tr out e go rs hrs
    rw [Runs.walk] at go
    cases go with
    | @round _ _ y t _ len go =>
      obtain ⟨r, rs, rfl, rfl, hr⟩ : ∃ r l, rs = r :: l ∧ r.body.vals = y ∧ l.map (·.body.vals) = t.map (·.2) := by
        rcases rs with _ | ⟨r, l⟩
        · cases hrs
        · exact ⟨r, l, rfl, (List.cons.inj hrs).1, (List.cons.inj hrs).2⟩
      obtain ⟨o, g, seen, ms, e, held, hm, le, path⟩ := ih _ (tame _) _ (s₁ ++ v.zip r.body.vals) ⟨heard.g, heard.y, r.body.vals⟩ _ _
        (by rw [List.flatten_append, e, List.flatten_singleton, List.append_assoc]) go rs hr
      refine ⟨o, g, seen, { body := { vals := v.map (D.share j τ), y := Pi.single j 0 } } :: ms, e, held,
        by simp [hm, List.map_congr_left ok], by rw [List.length_append, List.length_zip] at le; omega, ?_⟩
      rw [Scene.shows]
      simp only [Bool.false_eq_true, false_and, if_false]
      refine Engine.Path.step (t := [_]) (.send r (.ret _)) (Engine.pass ⟨by simpa using len.ge, False.elim⟩ ?_)
      rw [same]
      exact path

/-! ## The model's program reads the slots of the pool alone -/
theorem spot_inside (h : Fits r) {k x} (hk : k < r.A) (hx : x.Used r.n) : Inside r (.inl (r.spot k x)) :=
  (Nat.mod_le _ _).trans_lt (Request.place_lt h.2.1 hk hx)
theorem product_inside (h : Fits r) {k x y} (hk : k < r.A) (hp : Paired r.n x y) : Inside r (.inr (r.product k x y)) :=
  (Nat.mod_le _ _).trans_lt (List.idxOf_lt_length_of_mem (Request.place_pair h.2.1 hk hp).1)
theorem carried_inside (h : Fits r) (cells t) {k s m} (hk : k < r.A) (hm : Masks r.n s m) :
    (r.wires cells t k).carried r.n r.far m ∈ reads (Inside r) :=
  (reading r.n r.far _ s m h.2.1 hm).1 _ (fun _ _ => rfl) (fun _ hy => one_reads (spot_inside h hk hy.1))
    fun _ _ p _ _ _ => one_reads (product_inside h hk p)
theorem output_inside (h : Fits r) (cells t) {k v} (hk : k < r.A) (hv : v < 23) :
    (r.wires cells t k).output r.n r.far v ∈ reads (Inside r) := by
  have x (y : Fresh) (hy : y.Used r.n) : (r.wires cells t k).x y ∈ reads (Inside r) := one_reads (spot_inside h hk hy)
  unfold Wires.output
  split_ifs with a b c
  · exact carried_inside h cells t (m := .mask 0) hk (masks_mask.2 ⟨rfl, rfl⟩)
  · exact x _ b
  · exact x _ (show v - 5 < 3 by omega)
  all_goals
    exact add_mem (add_mem (one_reads (product_inside h hk (paired_key (by omega) (by omega))))
      (Submodule.smul_mem _ _ (x _ (show (v - 8) / 3 < 5 by omega)))) (Submodule.smul_mem _ _ (x _ (show (v - 8) % 3 < 3 by omega)))
theorem rounds_tame (h : Fits r) (cells) : ∀ (ls : List (List (Fresh × ℕ))) t n, (∀ l ∈ ls, ∀ y ∈ l, y.2 < r.A ∧ ∃ s, Masks r.n s y.1) →
    (ls.map List.length).sum ≤ n → Tame (· ∈ reads (Inside r)) (r.rounds (G := G) cells ls t) n
  | [], t, _, _, _ => fun _ e f hf => by
    obtain rfl := Option.some.inj e
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    have := List.mem_range.1 hi
    exact output_inside h cells t (by omega) (by omega)
  | l :: ls, t, n, each, few => by
    rw [List.map_cons, List.sum_cons] at few
    refine ⟨rfl, rfl, fun _ => rfl, by rw [List.length_map]; omega, fun f hf => ?_,
      fun _ => rounds_tame h cells ls _ _ (fun l hl => each l (.tail _ hl)) (by rw [List.length_map]; omega)⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hk, s, hm⟩ := each l (.head _) y hy
    exact sub_mem (carried_inside h cells t hk hm) (one_reads (spot_inside h hk hm.used))
theorem program_tame (h : Fits r) (cells) : Tame (· ∈ reads (Inside r)) (r.program (G := G) cells) 2097152 := by
  unfold Request.program
  split_ifs
  · refine rounds_tame h cells _ _ _ (fun l hl y hy => ?_) (le_trans (le_of_eq ?_) (Request.opened_le h.2.1 h.2.2.2))
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
      have := List.mem_product.1 hy
      exact ⟨List.mem_range.1 this.2, s, List.mem_range.1 hs, this.1⟩
    · rw [← sum_opens h.2.1, Finset.sum_mul, List.map_map]
      simp only [Function.comp_def, List.length_product, List.length_range]
      rfl
  · exact nofun
theorem Tame.mono {ok ok' : Form → Prop} (e : ∀ f, ok f → ok' f) : ∀ (F : Rounds G (Option Results)) {n}, Tame ok F n → Tame ok' F n
  | .done _, _, h => fun x hx f hf => e f (h x hx f hf)
  | .step _ _ _ k, _, ⟨a, b, c, d, ok, h⟩ => ⟨a, b, c, d, fun f hf => e f (ok f hf), fun g => mono e (k g) (h g)⟩

/-! ## The seat -/
theorem Sits.least (S : Sits r D j σ) : decide (σ.place = 0) = true ↔ ∀ i ∈ D.t.old, j ≤ i := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 S.place
  have up : (Engine.signers D).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have mem {i} : i ∈ D.t.old ↔ i ∈ Engine.signers D := (Finset.mem_sort _).symm
  rw [decide_eq_true_iff]
  refine ⟨fun z i hi => ?_, fun h => by_contra fun z => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (mem.1 hi)
    rcases Nat.eq_zero_or_pos n with rfl | p
    · exact (e.symm.trans (by simp [z])).le
    · exact e ▸ (List.pairwise_iff_getElem.1 up _ _ lt hn (by omega)).le
  · exact absurd (e ▸ List.pairwise_iff_getElem.1 up 0 _ (by omega) lt (by omega)) (h _ (mem.2 (List.getElem_mem _))).not_gt
theorem Sits.share (S : Sits r D j σ) {a b : List Fp} {τ : Var → Fp} (same : ∀ v, Inside r v → τ v = (a ++ b).getD (placeOf r v) 0) {f : Form}
    (hf : f ∈ reads (Inside r)) : (holder r (some (a, b, decide (σ.place = 0)))).share f = D.share j τ f := by
  refine congrArg₂ (· + ·) (sum_congr rfl fun v _ => ?_) (if_congr S.least rfl rfl)
  by_cases c : Inside r v
  · exact congrArg _ ((if_pos c).trans (same v c).symm)
  · rw [hf v c, zero_mul, zero_mul]
theorem Sits.counted (h : Sits r D j σ) : #{i ∈ D.t.old | i < j} = σ.place ∧ σ.signers.length = D.T :=
  Met.Sits.counted (k := .keygen) (D := { D with L := (MoulinUnaided.Layout.placing .keygen).layout .keygen (Runs.row .small) none }) ⟨⟨_, _, rfl⟩, h.signers, h.place⟩
theorem slots_nodup : (shownSlots r).Nodup := ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
theorem Sits.shown_iff (h : Sits r D j σ) {x : Fin 192 × Cell} : D.L.Shown D.t x.1 x.2 ↔ x ∈ shownSlots r := by
  simp only [shownSlots, List.mem_filter, decide_eq_true_eq, Moulin.Engine.Layout.Shown, h.layout, Request.layout, true_and, iff_and_self]
  exact fun _ => List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩
attribute [local irreducible] shownSlots
theorem lanes (h : Sits r D j σ) (cells) {seen : List (Form × Fp)} (f) (few : seen.length ≤ 2097152) :
    let n := (shownSlots r).length; let w := nth (filled P (n + seen.length) f)
    Met.read (first r cells ++ seen) f = Met.lane D (Sum.elim (fun x => w ((shownSlots r).idxOf x)) fun i => w (n + i)) cells seen := by
  dsimp only
  have len : (first r cells).length = (shownSlots r).length := List.length_map _
  have whole (l : List (Form × Fp)) (n) (e : l.length = n) : Met.read l f = ∑ i ∈ range n, nth (filled P n f) i • l.getD i 0 := by
    subst e; rw [Met.read, sum_range]; exact sum_congr rfl fun i _ => by rw [nth, dif_pos i.2, List.getD_eq_getElem _ _ i.2]; rfl
  rw [whole _ _ (by rw [List.length_append, len]), sum_range_add, Met.lane]
  generalize nth (filled P _ f) = w
  refine congrArg₂ _ ?_ ?_
  · simp only [Sum.elim_inl]
    rw [sum_range]
    refine .trans ?_ (Met.sum_idx slots_nodup _ (fun _ => h.shown_iff) fun i x => w i • (Moulin.Engine.one (.inr x), cells x.1 x.2)).symm
    refine sum_congr rfl fun i _ => ?_
    have lt : i.val < (first r cells).length := i.2.trans_eq len.symm
    rw [List.getD_append _ _ _ _ lt, List.getD_eq_getElem _ _ lt]; simp only [first, List.getElem_map, Fin.getElem_fin]
  · simp only [Sum.elim_inr]
    rw [Fin.sum_univ_eq_sum_range fun i => w ((shownSlots r).length + i) • seen.getD i 0]
    refine (sum_congr rfl fun i _ => ?_).trans (sum_subset (range_subset_range.2 few) fun i _ hi => ?_)
    · rw [List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left]
    · rw [List.getD_eq_default _ _ (by simpa using hi), smul_zero]
/-- A member's share of a product gains what the model's coordinator returns for it. -/
theorem handed {ε ω : Type} {E : Engine ε ω} {ch : Chan} {s s' : Prep ε} {l i} {g : Got G} (h : Sits r D j σ) (eh : E.held = held r)
    (party : ch.party) (pl : ch.place = σ.place) (sg : ch.parties.signers = σ.signers) (hv : s.products.length = 16384 * r.pairs.length)
    (hy : (readMod P (l.own.getD i [])).length = (held r σ.place σ.signers.length).length)
    (hr : ∀ p c, g.held p c = (readMod P (l.own.getD i [])).getD ((held r σ.place σ.signers.length).idxOf (16384 * p.val + c.val)) 0)
    (took : s.takeProducts E ch l i = .ok s') (p : Fin 192) (c : Cell) (lt : p.val < r.pairs.length) :
    s'.products.getD (16384 * p.val + c.val) 0 = s.products.getD (16384 * p.val + c.val) 0 + D.back j g (p, c) := by
  rw [Prep.takeProducts, if_pos party, eh, pl, sg] at took
  obtain ⟨_, -, took⟩ := bound took
  obtain ⟨_, -, took⟩ := bound took
  cases took
  have := c.2
  have mem : 16384 * p.val + c.val ∈ held r σ.place σ.signers.length ↔ p.val % D.T = #{i ∈ D.t.old | i < j} ∧ ¬ D.L.Shown D.t p c := by
    rw [h.counted.1, h.shown_iff (x := (p, c)), ← h.counted.2]
    have inj : 16384 * p.val + c.val ∈ shown r ↔ (p, c) ∈ shownSlots r := by
      refine ⟨fun m => ?_, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩
      obtain ⟨⟨q, d⟩, m, e⟩ := List.mem_map.1 m
      have := d.2; dsimp only at e
      rwa [show p = q from Fin.ext (by omega), show c = d from Fin.ext (by omega)]
    rw [held, List.mem_filter, List.mem_range, decide_eq_true_eq, inj, show (16384 * p.val + c.val) / 16384 = p.val by omega]
    exact and_iff_right (by omega)
  refine (Met.fold_at (held r σ.place σ.signers.length) _ _ (List.nodup_range.filter _) hy _ (by omega)).trans ?_
  rw [Scene.back, hr]; simp only [mem]
end Refine.GlazeEngine
