import Faest.Proof.IdealOwEm
/-! The sum over the keys that are still possible. -/
namespace Faest.Ideal.Ow
open Prog hiding pure bind
open Enum
variable {κ n : Nat} {x0 : BitVec κ} {y : BitVec n}

def Alive (x0 : BitVec κ) (y : BitVec n) (t : Tab κ n) (k : BitVec n) : Prop :=
  ∀ e ∈ t, e.k = x0 → e.x ≠ k ∧ e.y ≠ k ^^^ y

theorem alive_cons {e : Ent κ n} {t k} :
    Alive x0 y (e :: t) k ↔ (e.k = x0 → e.x ≠ k ∧ e.y ≠ k ^^^ y) ∧ Alive x0 y t k := List.forall_mem_cons

theorem wf_planted {t k} (ht : WF t) (h : Alive x0 y t k) : WF (t ++ [planted x0 y k]) := by
  refine List.pairwise_append.2 ⟨ht, List.pairwise_singleton _ _, fun e he e' he' hc => ?_⟩
  obtain rfl := List.mem_singleton.1 he'
  have := h e he hc.1
  exact hc.2.elim this.1 this.2

theorem find_append_some {c : CipherQ κ n} {t a} (h : find c t = some a) (u) : find c (t ++ u) = some a := by
  unfold find at *
  rw [List.find?_append]
  cases hf : List.find? _ t with
  | none => rw [hf] at h; cases h
  | some e => rw [hf] at h; exact h

theorem find_planted {c : CipherQ κ n} {t k} (h : find c t = none) (hc : ¬Hits x0 y c k) :
    find c (t ++ [planted x0 y k]) = none := by
  rw [find_none] at *
  intro e he hk
  rcases List.mem_append.1 he with he | he
  · exact h e he hk
  · obtain rfl := List.mem_singleton.1 he
    exact fun h' => hc ⟨hk.symm, h'.symm⟩

theorem not_hits {c : CipherQ κ n} {t a k} (h : find c t = some a) (ha : Alive x0 y t k) : ¬Hits x0 y c k := by
  obtain ⟨e, he, e1, e2, -⟩ := find_some h
  rintro ⟨h1, h2⟩
  have := ha e he (e1.trans h1)
  rw [h2] at e2
  cases hd : c.fwd <;> simp only [hd, ite_true, ite_false, Bool.false_eq_true] at e2
  · exact this.2 e2
  · exact this.1 e2

theorem used_planted (c : CipherQ κ n) (t k) : used c (t ++ [planted x0 y k]) =
    used c t ++ if c.key = x0 then [if c.fwd then k ^^^ y else k] else [] := by
  unfold used
  rw [List.filter_append, List.map_append]
  congr 1
  by_cases h : c.key = x0
  · simp [planted, h]
  · have : ¬x0 = c.key := fun h' => h h'.symm
    simp [planted, h, this]

theorem lsum_unused_snoc (l : List (BitVec n)) (v) (g : BitVec n → Rat) :
    lsum (unusedG n (l ++ [v])) g = lsum (unusedG n l) fun a => ind (a ≠ v) * g a := by
  have : unusedG n (l ++ [v]) = (unusedG n l).filter fun a => decide (a ≠ v) := by
    unfold unusedG
    rw [List.filter_filter]
    congr 1; funext a
    by_cases h : a = v <;> simp [h]
  rw [this, lsum_filter]
  refine lsum_congr fun a _ => ?_
  by_cases h : a = v
  · simp [h, ind_false]
  · simp [h, ind_true]

theorem fresh_term {c : CipherQ κ n} {t k} (ht : WF t) (hf : find c t = none) (hk : c.key = x0)
    (g : BitVec n × Tab κ n → Rat) :
    ind (Alive x0 y t k) * (ind (¬Hits x0 y c k) * (lazyE c (t ++ [planted x0 y k])).expect g) =
      lsum (unusedG n (used c t)) (fun a => ind (Alive x0 y (mk c a :: t) k) *
        g (a, (mk c a :: t) ++ [planted x0 y k])) / (2 ^ n - (cnt x0 t + 1)) := by
  have key (a) : Alive x0 y (mk c a :: t) k ↔
      Alive x0 y t k ∧ ¬Hits x0 y c k ∧ a ≠ if c.fwd then k ^^^ y else k := by
    rw [alive_cons, mk_k]
    unfold Hits mk
    cases c.fwd <;> simp [hk] <;> grind
  by_cases h : Alive x0 y t k ∧ ¬Hits x0 y c k
  · have hc : cnt c.key (t ++ [planted x0 y k]) = cnt x0 t + 1 := by
      rw [← used_length, used_planted, List.length_append, used_length, hk]; simp
    rw [ind_true h.1, ind_true h.2, Rat.one_mul, Rat.one_mul,
      expect_lazyE_fresh (wf_planted ht h.1) (find_planted hf h.2), used_planted, ite_eq_left hk, lsum_unused_snoc, hc]
    push_cast
    congr 1
    refine lsum_congr fun a _ => ?_
    rw [ind_congr (key a), ind_congr (p := _ ∧ _) (q := a ≠ _) ⟨fun h => h.2.2, fun h' => ⟨h.1, h.2, h'⟩⟩]
    rfl
  · rw [← Rat.mul_assoc, ← ind_and, ind_false h, Rat.zero_mul, lsum_congr (g := fun _ => 0) fun a _ => by
      rw [ind_false fun h' => h ⟨((key a).1 h').1, ((key a).1 h').2.1⟩, Rat.zero_mul], lsum_zero]
    simp [Rat.div_def]

theorem other_term {c : CipherQ κ n} {t k} (ht : WF t) (hk : find c t ≠ none ∨ c.key ≠ x0) (ha : Alive x0 y t k)
    (g : BitVec n × Tab κ n → Rat) :
    ind (¬Hits x0 y c k) * (lazyE c (t ++ [planted x0 y k])).expect g =
      (lazyE c t).expect fun r => g (r.1, r.2 ++ [planted x0 y k]) := by
  cases hf : find c t with
  | some a => rw [ind_true (not_hits hf ha), Rat.one_mul, lazyE_hit hf, lazyE_hit (find_append_some hf _)]; rfl
  | none =>
    have hk := hk.resolve_left fun h => h hf
    have hh : ¬Hits x0 y c k := fun h => hk h.1
    have hu : used c (t ++ [planted x0 y k]) = used c t := by rw [used_planted, ite_eq_right hk, List.append_nil]
    rw [ind_true hh, Rat.one_mul, expect_lazyE_fresh ht hf,
      expect_lazyE_fresh (wf_planted ht ha) (find_planted hf hh), ← used_length, ← used_length, hu]
    rfl

variable (x0 y) (K : List (BitVec n))
noncomputable def mass (t : Tab κ n) : Rat := lsum K fun k => ind (Alive x0 y t k)
variable {x0 y K}

theorem lsum_pt (hK : K.Nodup) (v : BitVec n) : lsum K (fun k => ind (k = v)) ≤ 1 := by
  rw [lsum_ind_eq_of_nodup hK]; exact ind_le_one _

theorem mass_le (hK : K.Nodup) {t : Tab κ n} (ht : WF t) : mass x0 y K t ≤ 2 ^ n - cnt x0 t := by
  have h := lsum_ind_le_length hK (s := unusedG n (used ⟨false, x0, 0⟩ t)) (p := Alive x0 y t) fun k _ hk =>
    mem_unusedG.2 fun hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      have := List.mem_filter.1 he
      exact (hk e this.1 (by simpa using this.2)).1 rfl
  rw [length_unusedG (used_nodup ht _), used_length] at h
  have h2 := congrArg (Nat.cast : Nat → Rat) (Nat.sub_add_cancel (cnt_le ht x0))
  simp only [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat] at h2
  unfold mass; grind

theorem le_mass (hK : K.Nodup) (t : Tab κ n) : K.length - 2 * cnt x0 t ≤ mass x0 y K t := by
  induction t with
  | nil =>
    rw [mass, lsum_congr (g := fun _ => 1) fun k _ => ind_true (p := Alive x0 y [] k) (fun _ h => absurd h List.not_mem_nil), lsum_const]
    simp [cnt]; grind
  | cons e t ih =>
    rw [cnt_cons]
    split
    · have := lsum_mono (l := K) (f := fun k => ind (Alive x0 y t k))
        (g := fun k => ind (Alive x0 y (e :: t) k) + (ind (k = e.x) + ind (k = e.y ^^^ y))) fun k _ => by
          refine Rat.le_trans (ind_mono (q := Alive x0 y (e :: t) k ∨ k = e.x ∨ k = e.y ^^^ y) fun h => ?_)
            (Rat.le_trans (ind_or_le _ _) (Rat.add_le_add_left.2 (ind_or_le _ _)))
          by_cases h1 : k = e.x
          · exact .inr (.inl h1)
          by_cases h2 : k = e.y ^^^ y
          · exact .inr (.inr h2)
          · exact .inl (alive_cons.2 ⟨fun _ => ⟨fun h => h1 h.symm, fun h => h2 (by rw [h, xor_cancel])⟩, h⟩)
      rw [lsum_add, lsum_add] at this
      have h1 := lsum_pt hK e.x
      have h2 := lsum_pt hK (e.y ^^^ y)
      unfold mass at *
      push_cast; grind
    · rename_i h
      rw [Nat.add_zero, mass, lsum_congr (g := fun k => ind (Alive x0 y t k)) fun k _ =>
        ind_congr (alive_cons.trans ⟨fun h => h.2, fun h' => ⟨fun h'' => absurd h'' h, h'⟩⟩)]
      exact ih

/-- Removing one key. -/
theorem drop_one (hK : K.Nodup) (A Q : BitVec n → Prop) (v) (h : ∀ k, k ≠ v → Q k) :
    lsum K (fun k => ind (A k)) - 1 ≤ lsum K (fun k => ind (A k) * ind (Q k)) ∧
      lsum K (fun k => ind (A k) * ind (Q k)) ≤ lsum K fun k => ind (A k) := by
  refine ⟨?_, lsum_mono fun k _ => by rw [← ind_and]; exact ind_mono (·.1)⟩
  have := lsum_mono (l := K) (f := fun k => ind (A k)) (g := fun k => ind (A k) * ind (Q k) + ind (k = v)) fun k _ => by
    rw [← ind_and]
    refine Rat.le_trans (ind_mono fun ha => ?_) (ind_or_le _ _)
    by_cases hv : k = v
    · exact .inr hv
    · exact .inl ⟨ha, h k hv⟩
  rw [lsum_add] at this
  have := lsum_pt hK v
  grind

/-- A lower bound `A i r * m - B i r` for `i` known pairs, `r` remaining calls and `m` possible keys. -/
structure Affine (N M : Rat) (p : Nat) (A B : Nat → Nat → Rat) : Prop where
  stop : ∀ (i r : Nat) m, i + r ≤ p → M - 2 * i ≤ m → m ≤ N - i → A i r * m - B i r ≤ m - 1
  skip : ∀ (i r : Nat) m, i + r + 1 ≤ p → M - 2 * i ≤ m → m ≤ N - i → A i (r + 1) * m - B i (r + 1) ≤ A i r * m - B i r
  step : ∀ (i r : Nat) m m', i + r + 1 ≤ p → M - 2 * i ≤ m → m ≤ N - i → m - 1 ≤ m' → m' ≤ m →
    A i (r + 1) * m - B i (r + 1) ≤ A (i + 1) r * m' - B (i + 1) r * ((N - i) / (N - (i + 1)))

theorem sum_miss (hK : K.Nodup) {p A B} (h : Affine (2 ^ n) K.length p A B) (hp : p < 2 ^ n) (P : Pr κ n (BitVec n)) :
    ∀ t r, WF t → P.CallsAt x0 r → cnt x0 t + r ≤ p → A (cnt x0 t) r * mass x0 y K t - B (cnt x0 t) r ≤
      lsum K fun k => ind (Alive x0 y t k) * miss x0 y k P (t ++ [planted x0 y k]) := by
  induction P using Pr.ind with
  | h1 a =>
    intro t r ht _ hr
    simp only [miss_pure]
    exact Rat.le_trans (h.stop _ r _ hr (le_mass hK t) (mass_le hK ht))
      (drop_one hK (Alive x0 y t) (fun k => a ≠ k) a fun k h h' => h h'.symm).1
  | h2 j f ih =>
    intro t r ht hc hr
    simp only [miss_unif, ← avg_mul_left, ← avg_lsum]
    exact le_avg fun i => ih i t r ht (hc i) hr
  | h3 c f ih =>
    intro t r' ht hc hr
    obtain ⟨r, hd, hc'⟩ := callsAt_query hc
    simp only [miss_query]
    by_cases hk : find c t ≠ none ∨ c.key ≠ x0
    · refine Rat.le_trans (b := A (cnt x0 t) r * mass x0 y K t - B (cnt x0 t) r) (by
        rcases hd with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact h.skip _ r _ hr (le_mass hK t) (mass_le hK ht)
        · exact Rat.le_refl) ?_
      rw [lsum_congr (g := fun k => (lazyE c t).expect fun s =>
        ind (Alive x0 y t k) * miss x0 y k (f s.1) (s.2 ++ [planted x0 y k])) fun k _ => by
          by_cases ha : Alive x0 y t k
          · rw [other_term ht hk ha, expect_mul_left]
          · rw [expect_mul_left, ind_false ha, Rat.zero_mul, Rat.zero_mul], ← expect_lsum]
      refine le_expect_on (all_lazyE ht c) fun s hs => ?_
      have := ih s.1 s.2 r hs.1 (hc' _)
      rcases hs.2.2 with h2 | ⟨h1, -, h2⟩
      · rw [h2] at this ⊢; exact this (by omega)
      · have hk : (mk c s.1).k ≠ x0 := by rw [mk_k]; exact hk.resolve_left fun h => h h1
        have e : Alive x0 y s.2 = Alive x0 y t := by
          funext k; rw [h2, alive_cons]; simp [hk]
        have e2 : cnt x0 s.2 = cnt x0 t := by rw [h2, cnt_cons, ite_eq_right hk]; rfl
        unfold mass at *
        rw [e, e2] at this; exact this (by omega)
    · have hf : find c t = none := Classical.byContradiction fun h => hk (.inl h)
      have hx : c.key = x0 := Classical.byContradiction fun h => hk (.inr h)
      obtain rfl : r' = r + 1 := hd.elim (·.2) fun h => absurd hx h.1
      have hd := drop_one hK (Alive x0 y t) (fun k => ¬Hits x0 y c k) (if c.fwd then c.blk else c.blk ^^^ y) fun k h h' =>
        h (by rw [h'.2]; split <;> simp [xor_cancel])
      refine Rat.le_trans (h.step _ r _ _ hr (le_mass hK t) (mass_le hK ht) hd.1 hd.2) ?_
      have e1 : lsum K (fun k => ind (Alive x0 y t k) * ind (¬Hits x0 y c k)) =
          lsum (unusedG n (used c t)) (fun a => mass x0 y K (mk c a :: t)) / (2 ^ n - (cnt x0 t + 1)) := by
        unfold mass
        rw [lsum_comm, ← lsum_div]
        refine lsum_congr fun k _ => ?_
        simpa only [expect_const, Rat.mul_one] using fresh_term (y := y) (k := k) ht hf hx fun _ => 1
      have e2 : ((unusedG n (used c t)).length : Rat) = 2 ^ n - cnt x0 t := by
        rw [length_unusedG (used_nodup ht _), used_length, hx]
        have h2 := congrArg (Nat.cast : Nat → Rat) (Nat.sub_add_cancel (cnt_le ht x0))
        simp only [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat] at h2
        grind
      simp only [fresh_term ht hf hx]
      rw [lsum_div, lsum_comm, e1]
      have e3 := lsum_mono (l := unusedG n (used c t))
        (f := fun a => A (cnt x0 t + 1) r * mass x0 y K (mk c a :: t) + -B (cnt x0 t + 1) r) fun a ha => by
          have e : cnt x0 (mk c a :: t) = cnt x0 t + 1 := by rw [cnt_cons, mk_k, ite_eq_left hx]
          have := ih a _ r (wf_mk ht hf (mem_unusedG.1 ha)) (hc' _) (by omega)
          rw [e, Rat.sub_eq_add_neg] at this
          exact this
      rw [lsum_add, lsum_mul_left, lsum_const, e2] at e3
      have h0 : ((cnt x0 t + 1 : Nat) : Rat) ≤ 2 ^ n := Rat.le_of_lt (cast_lt (by omega))
      refine Rat.le_trans ?_ (div_le_div_right' (by push_cast at h0; grind) e3)
      simp only [Rat.div_def]; grind

end Faest.Ideal.Ow
