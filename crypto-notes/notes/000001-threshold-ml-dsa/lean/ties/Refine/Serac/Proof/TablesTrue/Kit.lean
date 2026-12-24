import Refine.Serac.Proof.TablesTrue.Draw
import Refine.Serac.Proof.TablesTrue.Masses
/-! # The coin and the cells on true values -/
noncomputable section
namespace Refine.Serac.Proof.OnBits
open Aeneas Aeneas.Std Result Finset serac
open _root_.MoulinCores (Scale topMasses)
open _root_.MoulinCores.Circuits
open Refine.NunatakCores (Lawful Script item numeral summed weight)
open Refine.NunatakCores.Proof (run_bind_ok item_ok)
open Refine.NunatakCores.Proof.Values (pure_ok mapM_ok foldlM_ok keep_ok add_ok pop)
variable {C B P : Type} {S : tables.Sums C B P} {Good : C → Prop} {v : B → Bit} {u : P → Bit}

theorem first_alias : ∀ k ∈ [320, 384, 480], ∀ g < 10, (digitCells k g)[0]!.2 = 0 := by decide +kernel
theorem forall₂_map {α β γ : Type} {f : α → γ} {g : β → γ} {l : List α} {l' : List β} (h : List.Forall₂ (fun a b => g b = f a) l l') :
    l'.map g = l.map f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [a, ih]
theorem forty (f : ℕ → Bit) : ((List.range 10).map fun g => (List.range 4).map fun i => f (4 * g + i)).flatten = (List.range 40).map f := rfl
theorem cleared (f : ℕ → Bit) (τ : Bit) : ((List.range 40).map f).take 29 ++ (((List.range 40).map f).drop 29).map (· * (1 + τ)) ++ [τ] =
    (List.range 41).map fun j => if j < 29 then f j else if j < 40 then f j * (1 + τ) else if j = 40 then τ else 0 := rfl

theorem coin_ok (L : Summing S Good v u) {k : ℕ} (hk : Scale k) {fair out : List B} {c c'} (hl : fair.length = 557)
    (e : Draw.coin S k fair c = ok (out, c')) (g : Good c') : Good c ∧ out.map v =
      (List.range 41).map (coinBit k (fun g => tableOf 15 47 (digitCells k g)) (coinOf fun i => (fair.map v)[i]!)) := by
  unfold Draw.coin at e
  obtain ⟨digits, c1, e1, k1⟩ := run_bind_ok e
  obtain ⟨top, c2, e2, k2⟩ := run_bind_ok k1
  obtain ⟨high, c3, e3, k3⟩ := run_bind_ok k2
  obtain ⟨rfl, rfl⟩ := pure_ok k3
  obtain ⟨tk, tg⟩ := tablesDraw_holds.2 k hk
  generalize hy : (fun i => (fair.map v)[i]! : ℕ → Bit) = y
  have hy (i : ℕ) : (fair.map v)[i]! = y i := congrFun hy i
  obtain ⟨g2, h3⟩ := mapM_ok Good (fun x w => v w = v x * (1 + v top)) _ (fun x _ c w c' e g => by
    obtain ⟨g0, d⟩ := keep_ok L.toLawful e g
    exact ⟨g0, by rw [d (by simp)]; simp; ring⟩) _ _ _ e3 g
  obtain ⟨g1, h2⟩ := below_ok (n := 0) (j := 0) L (by omega) rfl (by simp) e2 g2
  have h2 : v top = topCarries k (coinOf y) 47 := by
    rw [h2 ⟨rfl, by simp⟩, topCarries, ← tk, show (fair.drop 510).length = 47 by simp [hl]]
    refine below_congr fun i hi => ?_
    rw [pad, dif_pos hi]
    show _ = 1 + y (510 + i)
    rw [← hy]; simp
  obtain ⟨g0, h1⟩ := mapM_ok Good (fun g (l : List B) => l.map v = (List.range 4).map fun i =>
      digitBit (fun g => tableOf 15 47 (digitCells k g)) (coinOf y) (4 * g + i)) _ (fun i hi c w c' e g => by
    have hi := List.mem_range.1 hi
    obtain ⟨forms, d1, f1, f2⟩ := run_bind_ok e
    obtain ⟨ga, r⟩ := mapM_ok Good (fun x w => v w = v x.1 * v x.2.1 + x.2.2.elim 0 v) _ (fun x _ c w c' e g => by
      obtain ⟨g0, d⟩ := keep_ok L.toLawful e g
      exact ⟨g0, by rw [d (by simp)]; simp⟩) _ _ _ f2 g
    obtain ⟨-, t1, t2⟩ := tg ⟨i, hi⟩
    obtain ⟨gb, ln, r'⟩ := draw_ok (m := 15) (t := 47) (a := 51 * i) (y := y) L (by omega) rfl t1 t2 (by simp [hl]; omega)
      (fun j hj => by rw [← hy]; simp [hj]) (by simp)
      (.inr (first_alias k (by rcases hk with rfl | rfl | rfl <;> simp) i hi)) f1 ga
    refine ⟨gb, (forall₂_map r).trans (List.ext_getElem (by simp [ln]) fun j h1 h2 => ?_)⟩
    have hj : j < 4 := by simpa using h2
    have := r' ⟨j, hj⟩ (forms[j]'(by omega)) (by simp)
    simp only [List.getElem_map, List.getElem_range, this, List.map_nil, List.sum_nil, add_zero, digitBit,
      dif_pos (show 4 * i + j < 40 by omega), show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]
    rfl) _ _ _ e1 g1
  have all : digits.flatten.map v = (List.range 40).map (digitBit (fun g => tableOf 15 47 (digitCells k g)) (coinOf y)) := by
    rw [List.map_flatten, forall₂_map h1, forty]
  refine ⟨g0, ?_⟩
  rw [List.map_append, List.map_append, List.map_take, forall₂_map h3, ← Function.comp_def (· * (1 + v top)) v, ← List.map_map, List.map_drop,
    all, List.map_singleton, cleared, h2]
  rfl

theorem numeral_low (l : List B) : numeral v l = low (fun i => (l.map v)[i]!) l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, low_succ, low_congr (y := fun i => (l.map v)[i]!) fun j hj => by simp [hj, List.getElem?_append_left], ← ih]
    simp [numeral, Nat.ofDigits_append]
theorem summed_snoc (l : List (List B)) (a b : B) : summed v (l ++ [[a, b]]) = summed v l + 2 ^ l.length * ((v a).val + (v b).val) := by
  simp [summed, Nat.ofDigits_append]

theorem cells_ok (L : Summing S Good v u) {e : ℕ} {shown : List P} {β E out : List B} {x y : ℕ → Bit} {c c'}
    (hs : ∀ i p, shown[i]? = some p → u p = bitAt e i) (hβ : ∀ i w, β[i]? = some w → v w = x i) (hE : ∀ i w, E[i]? = some w → v w = y i)
    (h : Draw.cells S shown β E c = ok (out, c')) (g : Good c') : Good c ∧ out.length = 64 ∧
      ∀ a, 0 < a → ∀ w ∈ out[a]?, v w = ∏ i : Fin 6 with a.testBit i.val, plus (plus (bitAt e) x) y (35 + i.val) := by
  unfold Draw.cells at h
  obtain ⟨b0, c1, e1, k_1⟩ := run_bind_ok h
  obtain ⟨p0, c2, e2, k_2⟩ := run_bind_ok k_1
  obtain ⟨f0, c3, e3, k_3⟩ := run_bind_ok k_2
  obtain ⟨E0, c4, e4, k_4⟩ := run_bind_ok k_3
  obtain ⟨b0', c5, e5, k_5⟩ := run_bind_ok k_4
  obtain ⟨p0', c6, e6, k_6⟩ := run_bind_ok k_5
  obtain ⟨start, c7, e7, k_7⟩ := run_bind_ok k_6
  obtain ⟨all, c8, e8, k_8⟩ := run_bind_ok k_7
  obtain ⟨sum, c9, e9, e10⟩ := run_bind_ok k_8
  obtain ⟨hb0, rfl⟩ := item_ok e1
  obtain ⟨hp0, rfl⟩ := item_ok e2
  obtain ⟨hE0, rfl⟩ := item_ok e4
  obtain ⟨hb0', rfl⟩ := item_ok e5
  obtain ⟨hp0', rfl⟩ := item_ok e6
  generalize ht : (fun i : Fin 6 => ((sum.drop 35).map v)[i.val]!) = t
  obtain ⟨g9, h10⟩ := products_ok L.toLawful (j := number t) (number_lt t) e10 g
  obtain ⟨g8, ls, h9⟩ := add_ok L.toLawful e9 g9
  have H := foldlM_ok Good (fun (pre : List ℕ) (s : List (List B) × B) => s.1.length = pre.length + 1 ∧ weight s.1 = 2 * (pre.length + 1) ∧
    summed v s.1 = low (plus (bitAt e) x) (pre.length + 1) + low y (pre.length + 1) ∧
    (pre.length < 40 → v s.2 = carry (bitAt e) x (pre.length + 1))) _ ?_ e8 g8
  · obtain ⟨g6, d7⟩ := L.and _ _ _ _ _ e7 H.1
    obtain ⟨g2, d3⟩ := L.flip _ _ _ _ _ e3 g6
    obtain ⟨la, lw, hsum, -⟩ := H.2 ⟨rfl, rfl, by
      simp [summed, low, plus, carry, d3, hβ _ _ hb0, hs _ _ hp0, hE _ _ hE0, add_comm], fun _ => by
      simp [carry, d7, hβ _ _ hb0', hs _ _ hp0', mul_comm]⟩
    simp only [List.length_range'] at la lw hsum
    rw [la] at ls
    have digits (i) (hi : i < 41) : (sum.map v)[i]! = plus (plus (bitAt e) x) y i := by
      have := h9 (by omega)
      rw [numeral_low, ls, hsum, la, ← low_plus] at this
      rw [← bitAt_low (plus (plus (bitAt e) x) y) hi, ← this, bitAt_low _ hi]
    have l6 : (sum.drop 35).length = 6 := by simp [ls]
    obtain ⟨lo, -, A⟩ := h10 (by omega) fun i w hw => by
      have hi : i < 6 := l6 ▸ (List.getElem?_eq_some_iff.1 hw).1
      rw [bitAt_number t ⟨i, hi⟩, ← ht]; exact (map_at hw).symm
    rw [l6] at lo
    refine ⟨g2, lo, fun a ha w hw => ?_⟩
    have : a < 64 := by have := (List.getElem?_eq_some_iff.1 hw).1; omega
    rw [A a w ha hw, inside_prod a this _ (number_lt t)]
    refine prod_congr rfl fun i _ => ?_
    rw [bitAt_number, ← ht, ← digits _ (by omega)]
    simp
  · intro pre i post s c s' c' el h g
    obtain ⟨lt, ei⟩ := List.getElem?_eq_some_iff.1 (at_pre el)
    simp only [List.length_range', List.getElem_range', one_mul] at lt ei
    obtain rfl : i = pre.length + 1 := by omega
    obtain ⟨b, d1, f1, k_9⟩ := run_bind_ok h
    obtain ⟨both, d2, f2, k_10⟩ := run_bind_ok k_9
    obtain ⟨p, d3, f3, k_11⟩ := run_bind_ok k_10
    obtain ⟨fl, d4, f4, k_12⟩ := run_bind_ok k_11
    obtain ⟨z, d5, f5, k_13⟩ := run_bind_ok k_12
    obtain ⟨next, d6, f6, k_14⟩ := run_bind_ok k_13
    obtain ⟨rfl, rfl⟩ := pure_ok k_14
    obtain ⟨hb, rfl⟩ := item_ok f1
    obtain ⟨hp, rfl⟩ := item_ok f3
    obtain ⟨hz, rfl⟩ := item_ok f5
    have last : Good d5 ∧ (pre.length + 1 < 40 → v next = x (pre.length + 1) * v s.2 + v both * bitAt e (pre.length + 1)) := by
      split at f6
      · obtain ⟨b', _, f7, k_15⟩ := run_bind_ok f6
        obtain ⟨p', _, f8, k_16⟩ := run_bind_ok k_15
        obtain ⟨lin, _, f9, k_17⟩ := run_bind_ok k_16
        obtain ⟨hb', rfl⟩ := item_ok f7
        obtain ⟨hp', rfl⟩ := item_ok f8
        obtain ⟨ga, da⟩ := keep_ok L.toLawful k_17 g
        obtain ⟨gb, db⟩ := L.and _ _ _ _ _ f9 ga
        exact ⟨gb, fun _ => by rw [da (by simp)]; simp [db, hβ _ _ hb', hs _ _ hp']⟩
      · obtain ⟨rfl, rfl⟩ := pure_ok f6
        exact ⟨g, fun h => absurd h ‹_›⟩
    obtain ⟨g3, d4⟩ := L.flip _ _ _ _ _ f4 last.1
    obtain ⟨g1, d2⟩ := L.xor _ _ _ _ _ f2 g3
    refine ⟨g1, fun ⟨i1, i2, i3, i4⟩ => ?_⟩
    have i4 := i4 (by omega)
    simp only [List.length_append, List.length_singleton]
    refine ⟨by omega, by simp [weight] at i2 ⊢; omega, ?_, fun h => ?_⟩
    · have : v fl = plus (bitAt e) x (pre.length + 1) := by rw [d4, d2, i4, hβ _ _ hb, hs _ _ hp, plus]; ring
      rw [summed_snoc, i3, i1, low_succ _ (pre.length + 1), low_succ _ (pre.length + 1), this, hE _ _ hz]; ring
    · rw [last.2 h, d2, i4, hβ _ _ hb, carry.eq_2 _ _ (pre.length + 1)]; ring

end Refine.Serac.Proof.OnBits
