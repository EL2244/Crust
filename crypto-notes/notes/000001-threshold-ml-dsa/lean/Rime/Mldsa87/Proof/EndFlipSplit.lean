import Rime.Mldsa87.Proof.EndFlipKeep
import Rime.Mldsa87.Proof.EndFlipLast
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Cell ρ T) → z.Ans Cn)

theorem ending_given (o : Dig × Bytes) (s : State ρ T) :
    indB (Hop.eval g (ending O .plain .given o s)) = given (Hop.eval g (close O o s)) := by
  unfold ending close given
  cases s.dealt with
  | none => simp [indB]
  | some t =>
    simp only [Option.elim_some, eval_map, eval_bind, read_plain]
    cases Hop.eval g (accepted (fun y => cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) ⟨s.rho, s.A, high t.2⟩ o.1 o.2) with
    | none => simp [indB]
    | some y => by_cases c : ¬ s.lost ∧ y ∉ s.given <;> simp [indB, c]
theorem ending_unset (o : Dig × Bytes) (s : State ρ T) :
    indB (Hop.eval g (ending O .plain .unset o s)) = unset (Hop.eval g (close O o s)) := by
  unfold ending close unset
  cases s.dealt with
  | none => simp [indB]
  | some t =>
    simp only [Option.elim_some, eval_map, eval_bind, read_plain]
    cases Hop.eval g (accepted (fun y => cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) ⟨s.rho, s.A, high t.2⟩ o.1 o.2) with
    | none => simp [indB]
    | some y =>
      have e := claim_none O g s.slots y
      simp only [Option.elim_some, eval_map, Option.some.injEq, Prod.mk.injEq, exists_eq_left', indB]
      by_cases l : s.lost
      · simp [l]
      · by_cases c : Hop.eval g (claim (Cn := Cn) O .plain s.slots y) = none
        · simp [l, c]
          exact fun x hx k h1 h2 h3 => e.1 c ⟨x, hx, k, h1, h2, h3⟩
        · have := mt e.2 c
          simp [l, c]
          exact not_not.1 this
theorem close_snd (o : Dig × Bytes) (s : State ρ T) : (Hop.eval g (close O o s)).2 = s := by
  unfold close; rw [eval_map]
theorem close_fst (o : Dig × Bytes) (s : State ρ T) (y : Bytes) (i : Option (Info ρ T))
    (h : (Hop.eval g (close O o s)).1 = some (y, i)) : i = Hop.eval g (probe O s.slots y) := by
  unfold close at h
  rw [eval_map] at h
  cases hd : s.dealt with
  | none => simp [hd] at h
  | some t =>
    simp only [hd, Option.elim_some, eval_bind, read_plain] at h
    cases ha : Hop.eval g (accepted (fun y => cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) ⟨s.rho, s.A, high t.2⟩ o.1 o.2) with
    | none => simp [ha] at h
    | some y' =>
      simp only [ha, Option.elim_some, eval_map, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, h.1]
theorem flipped_ne {L : Label ρ T} {b : Bool} {r : Res ρ T} (h : flipped L b r ≠ 0) : label r = some L := by
  unfold flipped at h; split_ifs at h with c; exacts [c.2.1, absurd rfl h]
theorem tsum_flipped (b : Bool) (r : Res ρ T) : ∑' L, flipped L b r = (label r).elim 0 fun L => flipped L b r := by
  cases e : label r with
  | none => exact ENNReal.tsum_eq_zero.2 fun L => by_contra fun c => by rw [flipped_ne c] at e; cases e
  | some L₀ =>
    refine tsum_eq_single L₀ fun L ne => by_contra fun c => ne ?_
    have := flipped_ne c; rw [e] at this; exact (Option.some.inj this).symm
theorem split (o : Dig × Bytes) (s : State ρ T) (inv : Inv O g s) :
    given (Hop.eval g (close O o s)) ≤ unset (Hop.eval g (close O o s)) + ∑' L, flipped L true (Hop.eval g (close O o s)) := by
  set r := Hop.eval g (close O o s) with hr
  have r2 : r.2 = s := close_snd O g o s
  unfold given
  split_ifs with gw
  swap; · exact zero_le
  obtain ⟨l, y, i, e1, ny⟩ := gw
  unfold unset
  split_ifs with uw
  · exact le_self_add
  have hi := close_fst O g o s y i e1
  have : ∃ e ∈ i, ∃ k, e.d.All e.β k ∧ e.v.Lone k ∧ e.v.x k = y := by
    by_contra c; exact uw ⟨l, y, i, e1, c⟩
  obtain ⟨e, he, k, all, lone, xk⟩ := this
  rw [Option.mem_def] at he
  obtain ⟨sl, ev, eβ, ep⟩ := probe_some O g s.slots y e (hi ▸ he)
  rw [r2] at l ny
  have seat : ∃ ki : Fin ρ.K × Fin ρ.n, e.d.a.fits ∧ e.v.Lone ki.1 ∧ e.v.x ki.1 = y ∧ ki.2 ∈ e.d.a.H ∧
      (e.p ki.1 = none ∨ r.2.used e.tk ki.2 ≠ some (some e.mu)) := by
    rw [r2]
    by_cases pn : e.p k = none
    · exact ⟨(k, e.d.a.lead), all.1, lone, xk, inv.1 _ _ sl all.1, .inl pn⟩
    · by_contra c
      push Not at c
      have used : ∀ j ∈ e.d.a.H, s.used e.tk j = some (some e.mu) := fun j hj => (c (k, j) all.1 lone xk hj).2
      have p : (pk g ((vw O g e.d e.tk e.mu).x k)).isSome := by
        rw [← ev, ← congrFun ep k]; exact Option.isSome_iff_ne_none.2 pn
      rcases inv.2.2 _ _ _ k sl p (eβ ▸ all) used with c' | c'
      · exact l c'
      · rw [← ev, xk] at c'; exact ny c'
  have lab : label r = some ⟨e.tk, e.d, e.mu, seat.choose.1, seat.choose.2⟩ := by
    unfold label; rw [e1, he]; simp only [dif_pos seat]
  refine le_trans ?_ (le_add_self.trans (add_le_add le_rfl (ENNReal.le_tsum ⟨e.tk, e.d, e.mu, seat.choose.1, seat.choose.2⟩)))
  have kk : seat.choose.1 = k := (seat.choose_spec.2.1 k (by rw [xk, seat.choose_spec.2.2.1])).symm
  unfold flipped
  rw [if_pos ⟨by rw [r2]; exact l, lab, y, e, by rw [e1, he], fun j hj _ => by rw [kk]; exact all.2 j hj,
    by rw [kk]; exact all.2 _ seat.choose_spec.2.2.2.1⟩]
theorem down_le (r : Res ρ T) : ∑' L, flipped L false r ≤ unset r := by
  rw [tsum_flipped]
  cases e : label r with
  | none => exact zero_le
  | some L =>
    simp only [Option.elim_some]
    unfold flipped
    split_ifs with c
    swap; · exact zero_le
    obtain ⟨l, -, y, f, e1, -, tails⟩ := c
    unfold label at e
    rw [e1] at e
    simp only at e
    split_ifs at e with h
    obtain ⟨fits, lone, xk, hi, -⟩ := h.choose_spec
    cases e
    unfold unset
    have nu : ¬ ∃ f' ∈ some f, ∃ k, f'.d.All f'.β k ∧ f'.v.Lone k ∧ f'.v.x k = y := by
      rintro ⟨f', hf, k, all, -, xk'⟩
      cases hf
      have : k = h.choose.1 := lone k (by rw [xk', xk])
      subst this
      have := all.2 _ hi
      rw [tails] at this; cases this
    rw [if_pos ⟨l, y, some f, e1, nu⟩]
end Rime.Mldsa87.Ideal.Flipping
