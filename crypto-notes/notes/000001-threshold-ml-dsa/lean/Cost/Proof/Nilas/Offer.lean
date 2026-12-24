import Cost.Proof.Nilas.Offers
/-! # Offer inside `toCore` -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas.Core
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_fst ev_at ev_both ev_up image_wide)
variable {α β : Type} {P : Params} {L U ℓ k m m' m'' n n' b g γ : ℕ} {E : Library} {v w t₀ : Val} {c c' c'' : Code} {a : Rho × Mat} {d : Desk P (stock L)}

theorem place_range {C : Committee (stock L).PK} {i : ℕ} {x} (h : C.Ok) (e : C.key i = some x) : 1 ≤ i ∧ i ≤ 128 := by
  have := h.2.2.1; have := h.2.2.2.2
  unfold Committee.key at e
  split_ifs at e
  have := (List.getElem?_eq_some_iff.1 e).1
  omega
theorem offer_sum {t t' j x₁ x₂ x₃ x₄ x₅ : ℕ} (h : x₅ = x₄ + (x₂ + x₃ + 1) + 1) (h' : x₁ = x₂ + x₃ + 1) (hj : j = x₂ + 3) (ht : t ≤ t') :
    1 + 5 + 1 + 1 + 1 + 3 + 1 + 2 * x₅ + 1 + max (1 + 9) (3 + 5 + 1 + 3 + 1 + 5 + 1 + 2 * x₅ + 1 + max 1 2 + 1 + max (2 ^ 20 + 400 * x₁ + 9 + 1) 1 + 1 +
      max (t + j + 8 + 10 + 1 + 1500000000 + 3) (3 + 9) + 1) + 11 ≤ 2 ^ 31 + t' + 420 * x₅ := by
  rw [max_eq_left (Nat.le_add_left 1 _), max_eq_right (show 1 ≤ 2 by decide), max_eq_left (show 3 + 9 ≤ t + j + 8 + 10 + 1 + 1500000000 + 3 by omega)]
  exact Nat.add_le_of_le_sub (by omega) (Nat.add_le_of_le_sub' (by omega) (max_le (by omega) (by omega)))
theorem offer_le {x₂ x₃ x₄ x₅ : ℕ} (h : x₅ = x₄ + (x₂ + x₃ + 1) + 1) : x₂ + 3 ≤ x₅ + 8 ∧ x₄ ≤ x₅ := by omega
/-- On (the code of the request, the desk). -/
theorem offer_made (P : Params) [Ok P] (U u : ℕ) (hU : U < 2 ^ 64) (hu : u < 2 ^ 64) : Made 42000 fun c => ∀ L g γ a t₀ n (d : Desk P (stock L)) p C i w,
    deskAt U a t₀ n d w → Ex lib 0 (LP P L g γ) (pair (code (p, C, i)) w) (coreHost P (stock L) U u a (.offer p C i) d) (res U n t₀ a) c
      (2 ^ 31 + toll g ((code (p, C, i)).size + 8) + 420 * (code (p, C, i)).size) := by
  apply Exists.intro
  refine ⟨fun L g γ a t₀ n d p C i w pd => ?_, ?_⟩
  · let v := pair (code (p, C, i)) w
    have sz : (code (p, C, i)).size = (code p).size + ((code C).size + (code i).size + 1) + 1 := rfl
    have sz' : (code (C, i)).size = (code C).size + (code i).size + 1 := rfl
    have pp : sized (code (p, C, i)).size p (code p) := ⟨rfl, (offer_le sz).2⟩
    have lc : (code (.list C : Priv (stock L).PK P.b)).size = (code C).size + 3 := by
      change (pair (num 1) (code C)).size = _; rw [Val.size, Val.size, Nat.size_one, Nat.add_comm (1 + 1)]
    rw [offer_eq]
    have keys : Ev lib v (fun p : ℕ => d.g.keys[p]?) (table (maybe keyPair)) _ _ := (state_keys (get_state (ev_snd pd))).as fun _ e => e.1
    have key := ex_opt (J := LP P L g γ) (fun o : Option ((stock L).PK × (stock L).SK) => o.elim (pure (.error .malformed, d)) fun k =>
      if p ∉ d.g.corrupt ∧ C.Ok ∧ C.t = P.T ∧ C.key i = some k.1 then priv P (stock L) (.list C) >>= seated U a u d p C i
      else pure (.error .malformed, d)) (ev_at keys (ev_in (E := lib) (.comp .fst .fst) 3 rfl pp)) (fun _ => ex_pure (refused .malformed inferInstance (ev_snd pd) le_rfl)) fun k hk => by
      have hp : p < 2 ^ 32 := ((List.getElem?_eq_some_iff.1 hk).1).trans pd.1.2.2.2.2.1.1.2
      obtain ⟨k, _, rfl, -⟩ := k
      let v' := pair v (code k)
      have mem := evMem (h := state_corrupt (get_state (ev_in (E := lib) (v := v') (.comp .snd .fst) 3 rfl pd))) (h' := ev_in (E := lib) (v := v') (.comp .fst (.comp .fst .fst)) 5 rfl pp)
      have test := (inferInstance : Ev lib v' (¬ p ∈ d.g.corrupt) (sized 2) _ _).andThen fun _ =>
        evAfter (v := v') (c' := .pair (.comp .fst .snd) (.comp .snd (.comp .fst .fst))) (k := 9) ((listed_made P).spec lib L k.1 C i) rfl
      have asked := (priv_ex (P := P) (g := g) (γ := γ) (.list C)).after (v := v') (c' := .pair (.num 1) (.comp .fst (.comp .snd (.comp .fst .fst)))) (k := 10) rfl
      exact ex_if test (fun ok => ex_then asked fun h => (show h.w = code h.a from h.ok) ▸
        (seated_made P U u hU hu).spec L g γ a t₀ n d p C i h.a w _ hp ok.2.1 ok.2.2.1 (place_range ok.2.1 ok.2.2.2) pd)
        fun _ => ex_pure (refused .malformed inferInstance (ev_in (E := lib) (v := v') (.comp .snd .fst) 3 rfl pd) le_rfl)
    exact key.mono (fun _ _ => id) (offer_sum sz sz' lc (toll_mono g (lc.le.trans (offer_le sz).1)))
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas.Core
