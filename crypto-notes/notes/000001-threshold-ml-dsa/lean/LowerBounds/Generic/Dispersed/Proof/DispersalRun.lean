import LowerBounds.Generic.Dispersed.Proof.DispersalAlgebra
/-! # One form for the games G1 and G2, and the step of the flooding -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Dispersal
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {S : Signer} {F : Type} [Field F] [Fintype F] {ρ : Params S F} {E : ρ.Enc}

/-- The table of the noise, and the values before the noise. -/
abbrev Kept (ρ : Params S F) := Tab fun x : Fin ρ.N × Slot ρ.N => x.2.Noise
abbrev Vals (ρ : Params S F) (E : ρ.Enc) := Format → Bytes → Finset (Fin ρ.N) → Fin ρ.N → ℕ → ZMod E.P
abbrev fresh (ρ : Params S F) := fun x : Fin ρ.N × Slot ρ.N => unif x.2.Noise

/-- The replies, with random noise on the values `V`. -/
def box (V : Vals ρ E) (d : ρ.Public E) (C : Finset (Fin ρ.N)) (ks : Fin ρ.N → Key F) :
    (x : ρ.Request) → List ρ.Ask × Kept ρ → Game (ρ.Response x × List ρ.Ask × Kept ρ)
  | .inl ((i, msg, A), φ), u => if ρ.Answers C ((i, msg, A), φ) then
      (fun r => (some (Params.send φ (V φ msg A i) r.1), u.1, r.2)) <$> look (fresh ρ) (i, Params.slot φ d i msg A) u.2
    else pure (none, u)
  | .inr x, u => pure ((ρ.approve d.pk C ks x u.1).1, (ρ.approve d.pk C ks x u.1).2, u.2)
/-- The run on given data, with its verdict. -/
def run (B : ρ.Forger E) (V : Vals ρ E) (d : ρ.Public E) (sk : S.Γ.SK) (key : Key F) (sh : Fin ρ.N → ρ.Shares E) : Game Prop := do
  let ks := fun i => ρ.master key (.key d.eta i)
  let r ← (B.run (d, ρ.held B.corrupt ks, ρ.held B.corrupt sh)).serve (box V d B.corrupt ks) ([], fun _ => none)
  ρ.wins d.pk B.corrupt r.2.1 r.1 (ρ.sigAt (sk, key) (S.rep d.pk r.1.1))

/-- **The flooding.** Values that differ by short integers give runs that differ by `δ` for each answer. -/
theorem flood (B : ρ.Forger E) (V V' : Vals ρ E) (d : ρ.Public E) (sk : S.Γ.SK) (key : Key F) (sh : Fin ρ.N → ρ.Shares E)
    {δ : ℝ} {Qs : ℕ} (hB : ∀ v, (B.run v).Calls (ρ.answered B.corrupt) Qs)
    (near : ∀ i msg A φ, ρ.Answers B.corrupt ((i, msg, A), φ) → ∃ a : Fin φ.np → ℤ,
      (∀ ν : Fin φ.np, V φ msg A i ν = V' φ msg A i ν + a ν) ∧ ∑ ν, ((a ν).natAbs : ℝ) ≤ δ * (2 * φ.Bsm + 1)) :
    mean (law (run B V d sk key sh)) ind ≤ mean (law (run B V' d sk key sh)) ind + Qs * .ofReal δ := by
  simp only [run, mean_law_bind]
  let out (U : Vals ρ E) (z : Fin ρ.N × Slot ρ.N) (e : z.2.Noise) := Params.send z.2.format (U z.2.format z.2.msg z.2.set z.1) e
  refine rel_le (ρ.answered B.corrupt) _ _
    (fun u u' => u.1 = u'.1 ∧ ∀ z, (u.2 z).map (out V z) = (u'.2 z).map (out V' z)) _ ?_
    (fun r => mean_le_one _ ind_le_one) (fun a t t' h => by rw [h.1]) _ (hB _) ⟨rfl, fun _ => rfl⟩
  rintro (⟨⟨i, msg, A⟩, φ⟩ | x) ⟨g, T⟩ ⟨g', T'⟩ ⟨rfl, hT⟩ φ₁ φ₂ c one h
  · by_cases ha : ρ.Answers B.corrupt ((i, msg, A), φ)
    swap
    · simp only [box, if_neg ha, mean_law_pure]
      exact (h _ (g, T) (g, T') ⟨rfl, hT⟩).trans le_self_add
    have mark : ((ρ.answered B.corrupt (.inl ((i, msg, A), φ))).toNat : ℝ≥0∞) = 1 := by simp [Params.answered, ha]
    rw [mark, one_mul]
    simp only [box, if_pos ha, mean_law_map]
    have hz := hT (i, Params.slot φ d i msg A)
    dsimp only at hT hz
    unfold look
    rcases e₁ : T (i, Params.slot φ d i msg A) with _ | v <;> rcases e₂ : T' (i, Params.slot φ d i msg A) with _ | v' <;>
      rw [e₁, e₂] at hz
    · obtain ⟨a, ha, hs⟩ := near i msg A φ ha
      simp only [mean_law_map, law_sample]
      let cen (e : Fin φ.np → Fin (2 * φ.Bsm + 1)) : Fin φ.np → ℤ := fun ν => ((e ν).val : ℤ) - φ.Bsm
      have inj : Injective cen := fun e e' h => funext fun ν => Fin.ext (by have := congrFun h ν; simp only [cen] at this; omega)
      let next (e : Fin φ.np → Fin (2 * φ.Bsm + 1)) := φ₂ (some (Params.send φ (V' φ msg A i) e), g,
        put T' (i, Params.slot φ d i msg A) e) + c
      let G (u : Fin φ.np → ℤ) : ℝ≥0∞ := if h : ∃ e, cen e = u then min 1 (next h.choose) else 1
      calc _ ≤ mean (unif (Fin φ.np → Fin (2 * φ.Bsm + 1))) fun e => G fun ν => ((e ν).val : ℤ) - φ.Bsm + a ν := by
            refine mean_mono _ fun e _ => ?_
            simp only [G]
            split_ifs with hu
            swap
            · exact one _
            have same : Params.send φ (V φ msg A i) e = Params.send φ (V' φ msg A i) hu.choose := by
              funext ν
              have := congrFun hu.choose_spec ν
              simp only [cen] at this
              simp only [Params.send, ha ν, this]
              push_cast
              rw [add_assoc, add_comm (a ν : ZMod E.P)]
            refine le_min (one _) ?_
            rw [same]
            refine h _ (g, _) (g, put T' (i, Params.slot φ d i msg A) hu.choose) ⟨rfl, fun z => ?_⟩
            by_cases hz : z = (i, Params.slot φ d i msg A)
            · subst hz
              dsimp only
              erw [put_self, put_self]
              exact congrArg some same
            · dsimp only; erw [put_ne _ _ hz, put_ne _ _ hz]; exact hT z
        _ ≤ _ := smudge_mean φ.Bsm a G (fun u => by simp only [G]; split_ifs; exacts [min_le_left _ _, le_rfl]) hs
        _ ≤ _ := by
            refine add_le_add ?_ le_rfl
            rw [← mean_add_const]
            refine mean_mono _ fun e _ => ?_
            have hu : ∃ e', cen e' = cen e := ⟨e, rfl⟩
            have : G (cen e) ≤ next e := by
              simp only [G, dif_pos hu, inj hu.choose_spec]
              exact min_le_right _ _
            exact this
    · simp at hz
    · simp at hz
    · simp only [mean_law_pure]
      have same : Params.send φ (V φ msg A i) v = Params.send φ (V' φ msg A i) v' := Option.some.inj hz
      rw [same]
      exact (h _ (g, T) (g, T') ⟨rfl, hT⟩).trans le_self_add
  · simp only [box, mean_law_pure]
    exact (h _ ((ρ.approve d.pk B.corrupt _ x g).2, T) (_, T') ⟨rfl, hT⟩).trans le_self_add

/-- The true values. -/
def trueVals (d : ρ.Public E) (sh : Fin ρ.N → ρ.Shares E) : Vals ρ E := fun φ msg A i =>
  Params.value φ d (S.rep d.pk msg) A (sh i)
/-- After G1, the game is the run on the true values. -/
theorem mixed_eq (B : ρ.Forger E) : mixed ρ.noise B.corrupt (fun _ => ρ.withNoise E B) ρ.N = (do
    let _ ← sample (unif (Fin ρ.N → Key F))
    let k ← S.Γ.keygen
    let key ← sample (unif (Key F))
    let eta ← sample (unif (Key F))
    let pd ← sample E.keygen
    let ct ← sample (E.enc pd.1 (k.2, key))
    let sh ← sample (ρ.deal E pd.2)
    run B (trueVals ⟨k.1, pd.1, ct, eta⟩ sh) ⟨k.1, pd.1, ct, eta⟩ k.2 key sh) := by
  simp only [mixed, aside, Params.withNoise, via_bind, via_sample, via_elim_via, serve_seq, serve_sample, serve_elim,
    bind_map_left, map_bind, via_serve, serve_serve_pair, run, Functor.map_map, id_map']
  refine congrArg _ (funext fun ks => congrArg _ (funext fun k => congrArg _ (funext fun key => congrArg _ (funext fun eta =>
    congrArg _ (funext fun pd => congrArg _ (funext fun ct => congrArg _ (funext fun sh => ?_)))))))
  congr 2
  funext x u
  rcases x with ⟨⟨i, msg, A⟩, φ⟩ | x
  · by_cases ha : ρ.Answers B.corrupt ((i, msg, A), φ)
    · have hi : i ∉ B.corrupt ∧ i.val < ρ.N := ⟨ha.1, i.2⟩
      simp only [box, if_pos ha, bind_pure_comp, via_map, serve_map, Functor.map_map, trueVals]
      erw [via_call, if_pos hi, serve_call, keeps_inr]
    · simp only [box, if_neg ha, via_pure, serve_pure, map_pure]
  · simp only [box, via_pure, serve_pure, map_pure]

variable [Fact E.P.Prime]
/-- The simulated values. -/
def simVals (D : Finset (Fin ρ.N)) (d : ρ.Public E) (x : S.Γ.SK × Key F) (sh : Fin ρ.N → ρ.Shares E) : Vals ρ E :=
  fun φ msg A i => ρ.simulated E φ D d (S.rep d.pk msg) A sh (ρ.circuit x d.eta (S.rep d.pk msg) A) i
/-- The simulation under the keys is the run on the simulated values and uniform shares. -/
theorem opened_eq (B : ρ.Forger E) (D : Finset (Fin ρ.N)) (pub : E.Pub) (ct : E.Ct) (k : S.Γ.PK × S.Γ.SK) (key eta : Key F) :
    ρ.opened (ρ.simulation E B D pub ct) k key eta = (do
      let sh ← sample (unif (Fin ρ.N → ρ.Shares E))
      run B (simVals D ⟨k.1, pub, ct, eta⟩ (k.2, key) sh) ⟨k.1, pub, ct, eta⟩ k.2 key sh) := by
  simp only [Wrap.opened, Params.simulation, aside, serve_seq, serve_sample, serve_map, bind_map_left, bind_assoc,
    serve_via, serve_serve_pair, run, Functor.map_map]
  refine congrArg _ (funext fun sh => ?_)
  refine bind_swap _ _ ?_ _ _ _ fun r => ρ.wins k.1 B.corrupt r.2.1 r.1 (ρ.sigAt (k.2, key) (S.rep k.1 r.1.1))
  rintro (⟨⟨i, msg, A⟩, φ⟩ | x) u
  · by_cases ha : ρ.Answers B.corrupt ((i, msg, A), φ)
    · have hm : ρ.formed msg ∧ ρ.Names A := ⟨ha.2.1, ha.2.2.2⟩
      simp only [box, if_pos ha, serve_seq, serve_call, serve_pure, keeps_inr, keeps_inl, serve_map, bind_map_left,
        map_bind, map_pure, bind_pure_comp, if_pos hm, pure_bind, look_serve, Functor.map_map, Option.map_some]
      rfl
    · simp only [box, if_neg ha, serve_pure, map_pure, Prod.fst_swap, Prod.snd_swap]
  · simp only [box, serve_call, keeps_inl, serve_map, map_pure]; rfl

/-- The simulated run reads the shares of `D` alone. -/
theorem run_sim_congr (B : ρ.Forger E) {D : Finset (Fin ρ.N)} (hC : B.corrupt ⊆ D) (d : ρ.Public E) (sk : S.Γ.SK) (key : Key F)
    {sh sh' : Fin ρ.N → ρ.Shares E} (h : ∀ k ∈ D, sh k = sh' k) :
    run B (simVals D d (sk, key) sh) d sk key sh = run B (simVals D d (sk, key) sh') d sk key sh' := by
  have e₁ : ρ.held B.corrupt sh = ρ.held B.corrupt sh' := by
    funext i; simp only [Wrap.held]; split_ifs with hi; exacts [by rw [h i (hC hi)], rfl]
  have e₂ : simVals D d (sk, key) sh = simVals D d (sk, key) sh' := by
    funext φ msg A i ν
    simp only [simVals, Params.simulated]
    rw [Lagrange.interpolate_eq_of_values_eq_on _ _ fun k hk => by rw [h k hk]]
  simp only [run, e₁, e₂]

end LowerBounds.Generic.Dispersed.Dispersal
