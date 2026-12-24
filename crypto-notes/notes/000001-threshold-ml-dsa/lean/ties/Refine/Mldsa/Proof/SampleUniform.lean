import Refine.Mldsa.Proof.SampleBall
/-! # RejNTTPoly: the loops, turn by turn -/
namespace Refine.Mldsa.Sample
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

theorem kept_succ (x : ℕ → Fin 256) (t : ℕ) :
    kept x (t + 1) = kept x t ++ if candidate x t < q then [candidate x t] else [] := by
  rw [kept, List.range_succ, List.map_append, List.filter_append, ← kept]
  by_cases c : candidate x t < q <;> simp [c]

/-- a holds the first values, up to 256, that the first t candidates give, with zeros after them, and j is their number. -/
def Holds (x : ℕ → Fin 256) (t : ℕ) (a : Poly) (j : ℕ) : Prop :=
  j = min 256 (kept x t).length ∧ Red a ∧ ∀ k < 256, (a.val[k]!).val = (kept x t).getD k 0

theorem keep_spec (x : ℕ → Fin 256) (t : ℕ) (a : Poly) (j : Usize) (block : Array U8 168#usize)
    (hb : ∀ k < 168, (block.val[k]!).val = (x (3 * t + k)).val) (h : Holds x t a j.val) :
    sample.keep_below_q a j block ⦃ r => Holds x (t + 56) r.2 r.1.val ⦄ := by
  unfold sample.keep_below_q sample.keep_below_q_loop
  refine range_loop _ 56 (fun u s => Holds x (t + u) s.1 s.2.val) _ _ _ rfl (by simp) (by exact h) ?_ ?_
  · rintro i it it' ⟨a, j⟩ hi e ⟨hj, hr, hv⟩
    dsimp only at hj hr hv ⊢
    simp only [sample.keep_below_q_loop.body, e, bind_tc_ok]
    step as ⟨i0, h0⟩
    step with read_spec as ⟨y0, e0⟩
    step as ⟨w0, c0⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step with read_spec as ⟨y1, e1⟩
    step as ⟨w1, c1⟩
    have b0 : w0.val = (x (3 * (t + i.val))).val := by
      rw [show 3 * (t + i.val) = 3 * t + i0.val by omega, ← hb _ (by omega), ← e0, c0]; scalar_tac
    have b1 : w1.val = (x (3 * (t + i.val) + 1)).val := by
      rw [show 3 * (t + i.val) + 1 = 3 * t + i4.val by omega, ← hb _ (by omega), ← e1, c1]; scalar_tac
    have l0 := (x (3 * (t + i.val))).isLt
    have l1 := (x (3 * (t + i.val) + 1)).isLt
    clear c0 c1 e0 e1
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    step with read_spec as ⟨y2, e2⟩
    step as ⟨i12, h12⟩
    step as ⟨w2, c2⟩
    have b2 : w2.val = (x (3 * (t + i.val) + 2)).val % 128 := by
      rw [show 3 * (t + i.val) + 2 = 3 * t + i10.val by omega, ← hb _ (by omega), ← e2, c2, ← h12]; scalar_tac
    clear c2 e2
    step as ⟨i14, h14⟩
    step as ⟨z, hz⟩
    have ez : z.val = candidate x (t + i.val) := by unfold candidate; omega
    have hq : ring.Q.val = q := by unfold ring.Q; rfl
    have ks := kept_succ x (t + i.val)
    rw [← ez] at ks
    split
    · rename_i d
      have d' : z.val < q := hq ▸ d
      rw [if_pos d'] at ks
      split
      · rename_i c
        have c' : j.val < 256 := c
        step as ⟨a1, ha⟩
        step as ⟨j1, hj1⟩
        refine ⟨_, rfl, by rw [← Nat.add_assoc, ks, List.length_append, List.length_singleton]; dsimp only; omega,
          ha ▸ hr.set j z c' d', fun k hk => ?_⟩
        dsimp only at hk ⊢
        rw [ha, set_get _ _ _ _ c', ← Nat.add_assoc, ks]
        split_ifs with g
        · rw [List.getD_append_right _ _ _ _ (by omega), show k - (kept x (t + i.val)).length = 0 by omega]; rfl
        · rcases Nat.lt_or_gt_of_ne g with g | g
          · rw [List.getD_append _ _ _ _ (by omega)]; exact hv k hk
          · rw [hv k hk, List.getD_eq_default (kept x (t + i.val)) 0 (by omega),
              List.getD_eq_default (kept x (t + i.val) ++ [z.val]) 0 (by simp; omega)]
      · rename_i c
        have c' : ¬ j.val < 256 := c
        refine (WP.spec_ok _).2 ⟨_, rfl, by rw [← Nat.add_assoc, ks, List.length_append]; dsimp only; omega, hr, fun k hk => ?_⟩
        dsimp only at hk ⊢
        rw [← Nat.add_assoc, ks, List.getD_append _ _ _ _ (by omega)]; exact hv k hk
    · rename_i d
      have d' : ¬ z.val < q := hq ▸ d
      rw [if_neg d', List.append_nil] at ks
      exact (WP.spec_ok _).2 ⟨_, rfl, by unfold Holds; rw [← Nat.add_assoc, ks]; exact ⟨hj, hr, hv⟩⟩
  · rintro it ⟨a, j⟩ e h
    simp only [sample.keep_below_q_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

theorem uniform_loop_spec {f i} (s : keccak.Stream) (h : Gives s f i) :
    sample.try_uniform_loop s (Array.repeat 256#usize 0#u32) (Array.repeat 168#usize 0#u8) 0#usize 0#usize ⦃ r =>
      ∃ m ≤ 6, Gives r.1 f (i + 168 * m) ∧ Holds (fun j => f (i + j)) (56 * m) r.2.1 r.2.2.val ∧ (r.2.2.val = 256 ∨ m = 6) ∧
        ∀ u < m, (kept (fun j => f (i + j)) (56 * u)).length < 256 ⦄ := by
  have hB : sample.UNIFORM_BLOCKS.val = 6 := by unfold sample.UNIFORM_BLOCKS; rfl
  unfold sample.try_uniform_loop
  refine loop.spec_decr_nat (fun x => 6 - x.2.2.2.2.val) (fun x => x.2.2.2.2.val ≤ 6 ∧ Gives x.1 f (i + 168 * x.2.2.2.2.val) ∧
    Holds (fun j => f (i + j)) (56 * x.2.2.2.2.val) x.2.1 x.2.2.2.1.val ∧
    ∀ u < x.2.2.2.2.val, (kept (fun j => f (i + j)) (56 * u)).length < 256) _ _ _ ?_
    ⟨Nat.zero_le _, h, ⟨rfl, fun k hk => by rw [repeat_get (n := 256#usize) _ hk]; decide,
      fun k hk => by rw [repeat_get (n := 256#usize) _ hk]; simp [kept]⟩, fun u hu => absurd hu (Nat.not_lt_zero u)⟩
  rintro ⟨s, a, block, j, m⟩ ⟨h6, hg, hh, hu⟩
  dsimp only at h6 hg hh hu ⊢
  unfold sample.try_uniform_loop.body
  split
  · rename_i c0
    have c0' : j.val < 256 := c0
    split
    · rename_i c
      have c' : m.val < 6 := hB ▸ c
      step as ⟨s0, back, hs0, hback⟩
      step as ⟨st, s1, hl, hr, hg1⟩
      have l0 : s0.val.length = 168 := by rw [hs0]; exact block.property
      have hb : ∀ k < 168, ((back s1).val[k]!).val = (f (i + (3 * (56 * m.val) + k))).val := fun k hk => by
        rw [hback, Array.from_slice_val _ _ (by rw [hl, l0]; rfl), read_get hr (l0 ▸ hk)]; congr 2; omega
      step with keep_spec (fun j => f (i + j)) (56 * m.val) a j (back s1) hb hh as ⟨j1, a1, h1⟩
      step as ⟨m1, hm⟩
      rw [l0] at hg1
      refine ⟨by omega, ?_, ?_, fun u hu' => ?_, by omega⟩
      · rw [hm, show i + 168 * (m.val + 1) = i + 168 * m.val + 168 by omega]; exact hg1
      · rw [hm, show 56 * (m.val + 1) = 56 * m.val + 56 by omega]; exact h1
      · rw [hm] at hu'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu' with hu' | rfl
        · exact hu u hu'
        · have := hh.1; omega
    · rename_i c
      have c' : ¬ m.val < 6 := hB ▸ c
      exact (WP.spec_ok _).2 ⟨_, h6, hg, hh, .inr (by omega), hu⟩
  · rename_i c
    have c' : ¬ j.val < 256 := c
    exact (WP.spec_ok _).2 ⟨_, h6, hg, hh, .inl (by have := hh.1; dsimp only; omega), hu⟩

variable {X : Xof} {b : Bound} {M : Bytes} {t j : ℕ} {a : Poly}
theorem Holds.ends (h : Holds (X.G M) t a j) (ht : t ≤ b.ntt) (e : j = 256 ∨ t = b.ntt) : j = 256 ↔ (rejNTTPoly X b M).isSome := by
  have := (kept_prefix (X.G M) ht).length_le
  have h1 := h.1
  rw [rejNTTPoly, kept_eq, first256, List.length_map]
  rcases e with e | rfl <;> split_ifs <;> simp <;> omega
theorem Holds.value (h : Holds (X.G M) t a j) (ht : t ≤ b.ntt) (e : j = 256 ∨ t = b.ntt) : ∀ v ∈ rejNTTPoly X b M, rq a = v := by
  intro v hv
  have hj : j = 256 := (h.ends ht e).2 (Option.isSome_of_mem hv)
  have h1 := h.1
  rw [Option.mem_def, rejNTTPoly, kept_eq, first256_eq_some, List.length_map] at hv
  refine Vector.ext fun k hk => ?_
  have hk' : k < (kept (X.G M) b.ntt).length := hk.trans_le hv.1
  rw [rq, Vector.getElem_ofFn, h.2.2 k (by omega), ← getD_prefix (kept_prefix (X.G M) ht) (by omega) 0 0]
  refine Eq.trans ?_ (hv.2 ⟨k, hk⟩).symm
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']

end Refine.Mldsa.Sample
