import Rime.Mldsa87.Proof.EndFlipBase
import Rime.Mldsa87.Proof.EndFlipPair
import Rime.Mldsa87.Proof.EndFlipTurn
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Cell ρ T) → z.Ans Cn)

theorem put_ne {ι κ N : Type} (v : ι → κ → N) (k : ι) (i : κ) (c : N) (k' : ι) (j : κ) (h : k' ≠ k ∨ j ≠ i) :
    put v k i c k' j = v k' j := by
  unfold put
  by_cases e : k' = k
  · subst e; rw [update_self, update_of_ne (h.resolve_left (not_not.2 rfl))]
  · rw [update_of_ne e]
variable (L : Label ρ T) (v₀ : Fin ρ.K → Fin ρ.n → Fin (2 ^ 128))
abbrev at₀ : Addr ρ T := (some L.d, L.tk, L.mu)
def with_ (c : Fin (2 ^ 128)) : (z : Cell ρ T) → z.Ans Cn := update g (.coins (at₀ L)) (put v₀ L.k L.i c)
def Bad (s : State ρ T) : Prop :=
  s.lost ∨ ((pk g ((vw O g L.d L.tk L.mu).x L.k)).isSome ∧ s.used L.tk L.i = some (some L.mu))
variable {c c' : Fin (2 ^ 128)}
theorem peek_le (s : State ρ T) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (hs : ¬ Bad O g L s) (r)
    (hr : ¬ Bad O g L r.2) :
    fixed (with_ g L v₀ c) (answer O .plain (.peek tk mu i) s) r ≤ fixed (with_ g L v₀ c') (answer O .plain (.peek tk mu i) s) r := by
  rcases hsl : s.slots tk with _ | d
  · simp only [answer, hsl]; rfl
  rw [fixed_answer_peek O _ s tk mu i d hsl, fixed_answer_peek O _ s tk mu i d hsl]
  simp only [with_, gm_update, vw_update]
  split_ifs with gd nm
  · rw [PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun fail => mul_le_mul' le_rfl ?_
    split_ifs with ab
    · exact le_rfl
    have coinsOf (c₀ : Fin (2 ^ 128)) (a : Addr ρ T) : with_ g L v₀ c₀ (.coins a) =
        if h : a = at₀ L then h ▸ put v₀ L.k L.i c₀ else g (.coins a) := by
      unfold with_
      split_ifs with h
      · subst h; exact update_self ..
      · exact update_of_ne (by simpa using h) _ _
    have pkw (c₀ : Fin (2 ^ 128)) (y : Bytes) : pk (with_ g L v₀ c₀) y = pk g y := pk_update g _ _ y
    have all_put (k : Fin ρ.K) (h : k ≠ L.k ∨ L.i ∉ d.a.H) :
        d.All (put v₀ L.k L.i c) k ↔ d.All (put v₀ L.k L.i c') k := by
      unfold Data.All
      refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
      have : k ≠ L.k ∨ j ≠ L.i := h.imp id fun n e => n (e ▸ hj)
      rw [put_ne _ _ _ _ _ _ this, put_ne _ _ _ _ _ _ this]
    by_cases ea : ((some d, tk, mu) : Addr ρ T) = at₀ L
    swap
    · refine (congrArg (fun p : PMF _ => p r) (after_congr O (with_ g L v₀ c) (with_ g L v₀ c') s d tk mu i _
        (fun y => by rw [pkw, pkw]) (fun k => ?_) (fun k => ?_))).symm.le
      · rw [coinsOf, coinsOf, dif_neg ea, dif_neg ea, pkw, pkw]
      · rw [coinsOf, coinsOf, dif_neg ea, dif_neg ea, pkw, pkw]
    obtain ⟨rfl, rfl, rfl⟩ : d = L.d ∧ tk = L.tk ∧ mu = L.mu := by
      simp only [at₀, Prod.mk.injEq, Option.some.injEq] at ea; exact ea
    have cc (c₀ : Fin (2 ^ 128)) : with_ g L v₀ c₀ (.coins (some L.d, L.tk, L.mu)) = put v₀ L.k L.i c₀ := by
      rw [coinsOf, dif_pos rfl]
    by_cases ii : i = L.i ∧ (pk g ((vw O g L.d L.tk L.mu).x L.k)).isSome
    · obtain ⟨rfl, pp⟩ := ii
      refine le_of_eq_of_le ?_ zero_le
      by_contra h
      rcases after_support O (with_ g L v₀ c) s L.d L.tk L.mu L.i _ r ((PMF.mem_support_iff _ _).2 h) with l | u
      · exact hr (.inl l)
      · exact hr (.inr ⟨pp, u⟩)
    refine (congrArg (fun p : PMF _ => p r) (after_congr O (with_ g L v₀ c) (with_ g L v₀ c') s L.d L.tk L.mu i _
      (fun y => by rw [pkw, pkw]) (fun k => ?_) (fun k => ?_))).symm.le
    · rw [cc, cc, pkw, pkw]
      by_cases h : k ≠ L.k ∨ L.i ∉ L.d.a.H
      · rw [all_put k h]
      push Not at h
      obtain ⟨rfl, hi⟩ := h
      have off : ¬ ((pk g ((vw O g L.d L.tk L.mu).x L.k)).isSome = true ∧
          ∀ j ∈ L.d.a.H, update s.used L.tk (update (s.used L.tk) i (some (some L.mu))) L.tk j = some (some L.mu)) := by
        rintro ⟨pp, all⟩
        have u := all L.i hi
        by_cases e : i = L.i
        · exact ii ⟨e, pp⟩
        · rw [update_self, update_of_ne (Ne.symm e)] at u
          exact hs (.inr ⟨pp, u⟩)
      exact ⟨fun h => (off ⟨h.1, h.2.2⟩).elim, fun h => (off ⟨h.1, h.2.2⟩).elim⟩
    · rw [cc, cc, pkw, pkw]
      by_cases e : k ≠ L.k ∨ i ≠ L.i
      · rw [put_ne _ _ _ _ _ _ e, put_ne _ _ _ _ _ _ e]
      · push Not at e
        obtain ⟨hk, hi⟩ := e
        subst hk hi
        have pp : (pk g ((vw O g L.d L.tk L.mu).x L.k)).isSome = false := by
          by_contra h; exact ii ⟨rfl, Bool.not_eq_false _ |>.mp h⟩
        rw [pp, Bool.false_and, Bool.false_and]
  · exact le_rfl
  · exact le_rfl
theorem label_some {r : Res ρ T} (h : label r = some L) : ∃ y e, r.1 = some (y, some e) ∧ e.tk = L.tk ∧ e.d = L.d ∧
    e.mu = L.mu ∧ (e.p L.k = none ∨ r.2.used e.tk L.i ≠ some (some e.mu)) := by
  unfold label at h
  rcases e1 : r.1 with _ | ⟨y, _ | e⟩ <;> simp only [e1] at h
  · cases h
  · cases h
  · split_ifs at h with c
    cases h
    exact ⟨y, e, rfl, rfl, rfl, rfl, c.choose_spec.2.2.2.2⟩
theorem close_congr (G G' : (z : Cell ρ T) → z.Ans Cn) (hf : ∀ y, G' (.f y) = G (.f y)) (hg : ∀ h, G' (.gm h) = G (.gm h))
    (hv : ∀ d tk mu, vw O G' d tk mu = vw O G d tk mu) (hp : ∀ y, pk G' y = pk G y) (o : Dig × Bytes) (s : State ρ T) :
    (Hop.eval G' (close O o s)).1 = (Hop.eval G (close O o s)).1.map fun yi =>
      (yi.1, yi.2.map fun e => { e with β := G' (.coins (some e.d, e.tk, e.mu)) }) := by
  have acc (k : PK) : Hop.eval G' (accepted (fun y => cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) k o.1 o.2) =
      Hop.eval G (accepted (fun y => cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) k o.1 o.2) := by
    unfold accepted
    cases Strong.sigDecode o.2 with
    | none => rfl
    | some x => simp only [Option.elim, eval_bind, eval_pure]; rw [show ∀ y, Hop.eval G' (cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) =
        Hop.eval G (cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) from hf, show ∀ y, Hop.eval G' (cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) =
        Hop.eval G (cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) from hf]
  have prb (y : Bytes) : Hop.eval G' (probe O s.slots y) = (Hop.eval G (probe O s.slots y)).map fun e =>
      { e with β := G' (.coins (some e.d, e.tk, e.mu)) } := by
    have ec (H : (z : Cell ρ T) → z.Ans Cn) (z : Cell ρ T) : Hop.eval H (cell (Cn := Cn) z) = H z := rfl
    have hv' : ∀ d tk mu, Hop.eval G' (view O .plain d tk mu) = Hop.eval G (view (T := T) O .plain d tk mu) := hv
    have hp' : ∀ y, Hop.eval G' (pick (read O .plain s.slots) ρ.filt y) = Hop.eval G (pick (read O .plain s.slots) ρ.filt y) := by
      intro y; rw [read_plain]; exact hp y
    unfold probe
    split_ifs
    · rw [eval_bind, eval_bind, ec, ec, hg]
      split
      · simp only [eval_bind, ec, eval_each, eval_pure, Option.map_some, hv', hp', addr]
        rw [if_neg (by decide : Mode.plain ≠ Mode.first)]
      · rfl
    · rfl
  unfold close
  simp only [eval_map]
  cases s.dealt with
  | none => rfl
  | some t =>
    simp only [Option.elim_some, eval_bind, read_plain]
    rw [acc]
    cases Hop.eval G (accepted (fun y => cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) ⟨s.rho, s.A, high t.2⟩ o.1 o.2) with
    | none => rfl
    | some y => simp only [Option.elim_some, eval_map, Option.map_some, prb]
end Rime.Mldsa87.Ideal.Flipping
