import Refine.GlazeLasting.Proof.Coin.Base
import Refine.GlazeProof.Proof.HashDraws
import Refine.Glaze.Proof.Retry
/-! # The words of a lane -/
noncomputable section
namespace Refine.GlazeLasting.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open Glaze (F Four Runs Flow cshake stream firstKept draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Coin (Has word_zero word_one)

section
variable {α β γ σ : Type}
theorem firstKept_skip {w : ℕ} {keep : Common.Bytes → Option α} {f : Flow} {i : ℕ} (h : keep (Mldsa.read f i w) = none) :
    firstKept w keep f i = firstKept w keep f (i + w) := by
  have sh (t : ℕ) : i + w * (t + 1) = i + w + w * t := by ring
  unfold firstKept
  by_cases e : ∃ t, (keep (Mldsa.read f (i + w + w * t) w)).isSome
  · have e' : ∃ t, (keep (Mldsa.read f (i + w * t) w)).isSome := by obtain ⟨t, ht⟩ := e; exact ⟨t + 1, by rwa [sh]⟩
    have z : Nat.find e' = Nat.find e + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨by rw [sh]; exact Nat.find_spec e, fun n hn => ?_⟩
      cases n with
      | zero => simp [h]
      | succ n => rw [sh]; exact Nat.find_min e (by omega)
    rw [dif_pos e, dif_pos e']
    simp only [z, sh]
  · rw [dif_neg e, dif_neg]
    rintro ⟨t, ht⟩
    cases t with
    | zero => simp [h] at ht
    | succ t => exact e ⟨t, by rwa [sh] at ht⟩
theorem firstKept_lt {w : ℕ} (hw : 0 < w) {keep : Common.Bytes → Option α} {f : Flow} {i : ℕ} {p} (h : firstKept w keep f i = some p) : i < p.2 := by
  unfold firstKept at h
  split at h
  · cases h; exact Nat.lt_add_of_pos_right (Nat.mul_pos hw (Nat.succ_pos _))
  · cases h
/-- A second test on kept values. -/
theorem firstKept_bind {w : ℕ} (keep : Common.Bytes → Option α) (g : α → Option β) (f : Flow) (i : ℕ) :
    firstKept w (fun x => (keep x).bind g) f i = (firstKept w keep f i).bind fun x =>
      (g x.1).elim (firstKept w (fun x => (keep x).bind g) f x.2) fun y => some (y, x.2) := by
  by_cases e : ∃ t, (keep (Mldsa.read f (i + w * t) w)).isSome
  · obtain ⟨t, ht⟩ := e
    induction t generalizing i with
    | zero =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ht
      rw [Nat.mul_zero, Nat.add_zero] at hv
      rw [Glaze.firstKept_first hv, Option.bind_some]
      cases c : g v with
      | none => exact firstKept_skip (by simp [hv, c])
      | some y => exact Glaze.firstKept_first (by simp [hv, c])
    | succ t ih =>
      cases hv : keep (Mldsa.read f i w) with
      | none =>
        rw [firstKept_skip hv, firstKept_skip (by simp [hv])]
        exact ih (i + w) (by rwa [show i + w + w * t = i + w * (t + 1) by ring])
      | some v =>
        rw [Glaze.firstKept_first hv, Option.bind_some]
        cases c : g v with
        | none => exact firstKept_skip (by simp [hv, c])
        | some y => exact Glaze.firstKept_first (by simp [hv, c])
  · rw [show firstKept w keep f i = none from dif_neg e, Option.bind_none]
    refine dif_neg fun ⟨t, ht⟩ => e ⟨t, ?_⟩
    cases c : keep (Mldsa.read f (i + w * t) w) <;> simp_all
/-- A loop that draws in each turn, keeps what g keeps, and ends with n kept values. -/
theorem while_draws (body : σ → Result (ControlFlow σ γ)) (t : ℕ → Option (α × ℕ)) (g : α → Option β) (d : ℕ → Option (β × ℕ))
    (hd : ∀ j, d j = (t j).bind fun x => (g x.1).elim (d x.2) fun y => some (y, x.2))
    (ht : ∀ j x, t j = some x → j < x.2) (hd' : ∀ j x, d j = some x → j < x.2)
    (R : List β → ℕ → σ → Prop) (n : ℕ) (post : γ → List β × ℕ → Prop)
    (hs : ∀ s xs j, R xs j s → xs.length < n → Runs (body s) (t j) fun r x => ∃ s', r = cont s' ∧ R (xs ++ (g x.1).toList) x.2 s')
    (he : ∀ s xs j, R xs j s → xs.length = n → body s ⦃ r => ∃ y, r = done y ∧ post y (xs, j) ⦄)
    (s : σ) (i : ℕ) (h0 : R [] i s) : Runs (loop body s) (draws d n i) post := by
  rw [Glaze.draws_eq_foldlM]
  have key : ∀ m a s xs j, R xs j s → xs.length + m = n → Runs (loop body s)
      ((List.range' a m).foldlM (fun (p : List β × ℕ) _ => (d p.2).map fun q => (p.1 ++ [q.1], q.2)) (xs, j)) post := by
    intro m
    induction m with
    | zero =>
      intro a s xs j h e
      rw [Glaze.loop_turn]
      refine Glaze.Runs.step (spec_mono (he s xs j h e) ?_)
      rintro _ ⟨y, rfl, p⟩
      exact Glaze.Runs.ok p
    | succ m ih =>
      intro a s xs j h e
      rw [List.range'_succ, List.foldlM_cons]
      dsimp only
      cases c : d j with
      | none =>
        refine Glaze.loop_div' body (fun s => ∃ j, R xs j s ∧ d j = none) ?_ s ⟨j, h, c⟩
        rintro s ⟨j, h1, h2⟩
        have := hs s xs j h1 (by omega)
        rw [hd] at h2
        cases c' : t j with
        | none => rw [c'] at this; exact .inl this
        | some x =>
          rw [c'] at this h2
          cases cg : g x.1 with
          | some y => simp [cg] at h2
          | none =>
            refine .inr (spec_mono this ?_)
            rintro _ ⟨s', rfl, p⟩
            exact ⟨s', rfl, x.2, by simpa [cg] using p, by simpa [cg] using h2⟩
      | some y =>
        have inner : ∀ k s j, R xs j s → d j = some y → y.2 - j ≤ k → Runs (loop body s)
            ((List.range' (a + 1) m).foldlM (fun (p : List β × ℕ) _ => (d p.2).map fun q => (p.1 ++ [q.1], q.2)) (xs ++ [y.1], y.2)) post := by
          intro k
          induction k with
          | zero => intro s j _ h2 h3; have := hd' j y h2; omega
          | succ k ihk =>
            intro s j h1 h2 h3
            have := hs s xs j h1 (by omega)
            rw [hd] at h2
            cases c' : t j with
            | none => simp [c'] at h2
            | some x =>
              rw [c'] at this h2
              rw [Glaze.loop_turn]
              refine Glaze.Runs.step (spec_mono this ?_)
              rintro _ ⟨s', rfl, p⟩
              cases cg : g x.1 with
              | some z =>
                simp only [cg, Option.bind_some, Option.elim_some, Option.some.injEq] at h2
                subst h2
                exact ih _ s' _ _ (by simpa [cg] using p) (by simp; omega)
              | none =>
                have := ht j x c'
                exact ihk s' x.2 (by simpa [cg] using p) (by simpa [cg] using h2) (by omega)
        exact inner _ s j h c le_rfl
  exact key n 0 s [] i h0 (by simp)
end

theorem draw_p_runs {f j} (s : mldsa.keccak.Stream) (h : Gives s f j) :
    Runs (pairs.draw_p s) (sample f j) fun r q => Word r.1 q.1 ∧ Gives r.2 f q.2 := by
  unfold pairs.draw_p pairs.draw_p_loop sample
  have key := fun b hb => Glaze.Runs.firstKept (fun (x : mldsa.keccak.Stream × zeroize.Zeroizing (Std.Array U8 8#usize)) => pairs.draw_p_loop.body x.1 x.2) 6
    (fun x => if number x % 2 ^ 44 < Moulin.P then some ((number x % 2 ^ 44 : ℕ) : F) else none) f
    (fun x j => Gives x.1 f j ∧ bytes (x.2.val.val.drop 6) = List.replicate 2 0)
    (fun y q => Gives y.1 f q.2 ∧ (y.2.val : F) = q.1) (s, b) j ⟨h, hb⟩ ?_
  · refine Glaze.Runs.step ?_
    step as ⟨b, hb⟩
    rw [← Option.map_id' (x := firstKept _ _ _ _)]
    refine Glaze.Runs.map (key b (by rw [hb]; exact Glaze.Argument.zeros_drop _ _)) ?_
    rintro ⟨s1, v⟩ q - ⟨h1, h2⟩
    refine spec_bind (MoulinUnaided.fp_reduce v) fun x hx => (spec_ok _).2 ⟨Coin.Word.congr hx h2, h1⟩
  · rintro ⟨s, b⟩ j ⟨hs, hb⟩
    unfold pairs.draw_p_loop.body
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Refine.Moulin.P_eq]
    step as ⟨s1, back, h1, h2, h3⟩
    step with Mldsa.squeeze_spec s s1 hs as ⟨t, y, e1, e2, e3⟩
    have n : s1.val.length = 6 := h2
    step as ⟨a2, ha2⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨v, hv⟩
    have eb : (back y).val = y.val ++ b.val.val.drop 6 := by rw [h3, Glaze.Argument.setSlice_zero _ _ (by simp; omega), e1, n]
    have vi : i.val = number (Mldsa.read f j 6) := by
      refine (Glaze.Argument.le_word a2 i hi).trans ?_
      rw [ha2, eb, bytes_append, hb, number_zeros, e2, n]
    have v2 : i2.val = 2 ^ 44 - 1 := by rw [hi2, hi1]; simp [U64.size, U64.numBits]
    have vv : v.val = number (Mldsa.read f j 6) % 2 ^ 44 := by rw [hv, Scalar.and_low v2, vi]
    rw [n] at e3
    have hP : v < 16476570255361#u64 ↔ v.val < Moulin.P := Iff.rfl
    rw [← vv]
    simp only [ct.open, bind_tc_ok]
    by_cases c : v.val < Moulin.P
    · rw [if_pos (by simp [hP, c]), if_pos c]; exact (spec_ok _).2 ⟨_, rfl, e3, rfl⟩
    · rw [if_neg (by simp [hP, c]), if_neg c]
      exact (spec_ok _).2 ⟨_, rfl, e3, by dsimp only; rw [eb, List.drop_left' (e1.trans n), hb]⟩

def unit (v : F) : Option Fˣ := if h : v ≠ 0 then some (.mk0 v h) else none
theorem nonzero_eq (f : Flow) (j : ℕ) : nonzero f j = (sample f j).bind fun x => (unit x.1).elim (nonzero f x.2) fun y => some (y, x.2) := by
  have : nonzero f = firstKept 6 (fun x => (if number x % 2 ^ 44 < Moulin.P then some ((number x % 2 ^ 44 : ℕ) : F) else none).bind unit) f := by
    unfold nonzero
    congr 1
    funext x
    by_cases c : number x % 2 ^ 44 < Moulin.P
    · by_cases c' : ((number x % 2 ^ 44 : ℕ) : F) ≠ 0
      · rw [if_pos c, Option.bind_some, unit, dif_pos c']; exact dif_pos ⟨c, c'⟩
      · rw [if_pos c, Option.bind_some, unit, dif_neg c']; exact dif_neg fun h => c' h.2
    · rw [if_neg c]; exact dif_neg fun h => c h.1
  rw [this]
  exact firstKept_bind ..

theorem words_runs {l L} (h : LayoutIs l L) (view : Std.Array U8 64#usize) (lane : Usize) (hl : lane.val < 5) :
    Runs (claims.words l view lane) (words cshake L (bytes view.val) lane.val) fun r ρ =>
      Has r.1.val (L.masks + 1) (fun o => if h : o < L.masks + 1 then ρ.1 ⟨o, h⟩ else 0) ∧
      Has r.2.val L.sources fun s => if h : s < L.sources then ρ.2 ⟨s, h⟩ else 0 := by
  have hm := h.fits.masks_le; have hsrc := h.fits.sources_le
  unfold claims.words words
  simp only [Std.lift, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (Glaze.Argument.labelled_after _ "glaze-lasting/lane" (by decide) (by decide) (by simp)) fun x hx => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Argument.after_string x _ hx (by simp)) fun x1 hx1 => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Argument.after_string x1 _ hx1 (by simp)) fun x2 hx2 => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Argument.after_finish x2 hx2) fun s hs => ?_)
  have e : stream cshake "glaze-lasting/lane" [bytes view.val, le 1 lane.val] = cshake "glaze-lasting/lane" ([] ++ Fips204.Keccak.encodeString (bytes view.to_slice.val) ++
      Fips204.Keccak.encodeString (bytes (Array.make 1#usize [UScalar.cast .U8 lane]).to_slice.val)) := by
    have : (UScalar.cast .U8 lane).val = lane.val := by scalar_tac
    rw [← this, le_one]
    simp [stream, Glaze.strings]
  rw [← e] at hs
  generalize stream cshake "glaze-lasting/lane" [bytes view.val, le 1 lane.val] = f at hs
  refine Glaze.Runs.bind (Q := fun r q => Holding r.2.val q.1 ∧ Gives r.1 f q.2) ?_ ?_
  · unfold claims.words_loop0
    refine while_draws _ (sample f) some (sample f) (fun j => by cases sample f j <;> rfl) (fun j x => firstKept_lt (by omega))
      (fun j x => firstKept_lt (by omega)) (fun xs j (σ : mldsa.keccak.Stream × alloc.vec.Vec U64) => Holding σ.2.val xs ∧ Gives σ.1 f j) _ _ ?_ ?_ _ _ ⟨rfl, hs⟩
    · rintro ⟨s, v⟩ xs j ⟨h1, h2⟩ hn
      have := Coin.holding_length h1
      dsimp only at *
      unfold claims.words_loop0.body
      refine Glaze.Runs.step (spec_mono (Coin.masks_spec h) fun i1 hi1 => Glaze.Runs.step ?_)
      step as ⟨i2, hi2⟩
      rw [if_pos (by scalar_tac), ← Option.map_id' (x := sample f j)]
      refine Glaze.Runs.map (draw_p_runs s h2) ?_
      rintro ⟨w, s1⟩ q - ⟨c, g⟩
      dsimp only at *
      step as ⟨v1, hv1⟩
      exact ⟨_, rfl, hv1 ▸ Coin.holding_append h1 (congrArg (fun x => [x]) c), g⟩
    · rintro ⟨s, v⟩ xs j ⟨h1, h2⟩ hn
      have := Coin.holding_length h1
      dsimp only at *
      unfold claims.words_loop0.body
      step with Coin.masks_spec h as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  rintro ⟨s4, psi⟩ ⟨ψ, i⟩ hψ ⟨h1, h2⟩
  dsimp only at *
  have lψ : ψ.length = L.masks + 1 := Glaze.draws_length hψ
  refine Glaze.Runs.bind (Q := fun r q => Holding r.val (q.1.map fun u : Fˣ => (u : F))) ?_ ?_
  · unfold claims.words_loop1
    refine while_draws _ (sample f) unit (nonzero f) (nonzero_eq f) (fun j x => firstKept_lt (by omega))
      (fun j x => firstKept_lt (by omega)) (fun xs j (σ : mldsa.keccak.Stream × alloc.vec.Vec U64) =>
        Holding σ.2.val (xs.map fun u : Fˣ => (u : F)) ∧ Gives σ.1 f j) _ _ ?_ ?_ _ _ ⟨rfl, h2⟩
    · rintro ⟨s, v⟩ xs j ⟨h1, h2⟩ hn
      have := Coin.holding_length h1
      rw [List.length_map] at this
      dsimp only at *
      unfold claims.words_loop1.body
      refine Glaze.Runs.step (spec_mono (Coin.sources_spec h) fun i1 hi1 => ?_)
      rw [if_pos (by scalar_tac), ← Option.map_id' (x := sample f j)]
      refine Glaze.Runs.map (draw_p_runs s h2) ?_
      rintro ⟨w, s1⟩ q - ⟨c, g⟩
      dsimp only at *
      step with Coin.fp_ne c word_zero as ⟨b, hb⟩
      by_cases z : q.1 ≠ 0
      · rw [if_pos (hb.2 z)]
        step as ⟨v1, hv1⟩
        refine ⟨_, rfl, ?_, g⟩
        rw [hv1, unit, dif_pos z, List.map_append]
        exact Coin.holding_append h1 (congrArg (fun x => [x]) c)
      · rw [if_neg fun e => z (hb.1 e)]
        exact (spec_ok _).2 ⟨_, rfl, by rw [unit, dif_neg z]; simpa using h1, g⟩
    · rintro ⟨s, v⟩ xs j ⟨h1, h2⟩ hn
      have := Coin.holding_length h1
      rw [List.length_map] at this
      dsimp only at *
      unfold claims.words_loop1.body
      step with Coin.sources_spec h as ⟨i1, hi1⟩
      rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, h1⟩
  rintro omega ⟨ω, i'⟩ hω h3
  have lω : ω.length = L.sources := Glaze.draws_length hω
  refine Glaze.Runs.ok ⟨(lψ ▸ Has.of h1).congr fun o ho => by simp [ho], ?_⟩
  have := Has.of h3
  rw [List.length_map, lω] at this
  exact this.congr fun o ho => by simp [ho, lω]

end Refine.GlazeLasting.Lanes
