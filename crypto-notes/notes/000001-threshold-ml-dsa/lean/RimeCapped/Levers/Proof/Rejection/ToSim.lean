import RimeCapped.Levers.Proof.Rejection.ToSimSteps
/-! # The simulator follows the ideal engine: reveals, flags, releases and the whole run -/
noncomputable section
namespace RimeCapped.Levers.Reject.Follow
open Classical Finset Function Common Levers.Row RimeCapped.Reject OfCore
open RimeCapped.Reject.Follow (merged)
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair} {p : PMF (Option Out)}

theorem follows_flag (j : ℕ) : Follows κ A g x p (.flag j : Core.Call ρ) := by
  intro u s b T F K L H _
  have stay : F (false, u.1, update u.2 j (u.2 j)) ≤ worth (late A x ρ) (K (false, s)) T b := H _ _ _ _ _ (.inr (by rwa [update_eq_self]))
  have m := L.each j
  simp only [touch, Sim.answer, pure_bind]
  generalize u.2 j = v at m stay ⊢
  generalize hs : s.attempts j = a at m ⊢
  generalize hb : b.entries j = n at m
  cases m with
  | aimed ℓ base keys l I k r y c v coin arm z hc =>
    have off (t : Shared ρ) (e : t = u.1 ∨ t = u.1.pay (κ.flagCost ρ.M (nu I c (real x)))) : F (false, t, update u.2 j none) ≤
        worth (late A x ρ) (K (false, s.stage j ⟨base, keys, k, arm, .aimed I y c coin⟩ .done)) T b := by
      rcases e with rfl | rfl <;>
      · refine H _ _ _ _ _ (.inr { L with each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
        simp only [Sim.State.stage, update_self]; exact .done ..
    simp only [step]
    by_cases ad : ρ.admits I c
    · simp only [if_pos ad, mean_map, early_flag]
      cases coin
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false, false_and]
        exact off _ (.inr rfl)
      · simp only [if_true, Option.isSome_some, ad, and_self]
        refine H _ _ _ _ _ (.inr { L with
          flagged := congrArg (y :: ·) L.flagged
          each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
        simp only [Sim.State.stage, update_self, hb, hc rfl]; exact .flagged ..
    · rw [if_neg ad, mean_pure, if_neg fun e => ad e.2]
      exact off _ (.inl rfl)
  | _ => simpa only [step, mean_pure] using stay

theorem follows_release (j : ℕ) : Follows κ A g x p (.release j : Core.Call ρ) := by
  intro u s b T F K L H _
  have stay : F (none, u.1, update u.2 j (u.2 j)) ≤ worth (late A x ρ) (K (none, s)) T b := H _ _ _ _ _ (.inr (by rwa [update_eq_self]))
  have m := L.each j
  simp only [touch, Sim.answer]
  generalize u.2 j = v at m stay ⊢
  generalize hs : s.attempts j = a at m ⊢
  generalize hb : b.entries j = n at m
  cases m with
  | flagged ℓ base keys l I k r c v coin z =>
    simp only [step, bind_map_left]
    rw [worth_box, late_release hb, L.books]
    split_ifs with may
    · simp only [mean_map, early_release]
      refine mean_mono _ fun w _ => H _ _ _ _ _ (.inr { L with
        books := rfl
        each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
      simp only [Option.isSome_some, if_true, Sim.State.stage, update_self]; exact .done ..
    · rw [mean_pure, mean_pure]; exact stay
  | _ => simpa only [step, mean_pure, pure_bind] using stay

theorem step_kept (j aim t ℓ base keys l o I k r arm) (φ : Option (ρ.Index × Option ρ.Fine × Fin ρ.k) × Shared ρ × Option (Rec ρ × Hid ρ) → ℝ≥0∞) :
    mean (step κ A g x (early A g x p) (.reveal j aim) t (some (⟨ℓ, base, keys, l, .kept o I⟩, (k, r), arm))) φ =
      mean (planting g ((scoreOf aim o I).map fun s => s k r) arm) fun v => let z := aimAt g x t ⟨ℓ, base, keys, l, .kept o I⟩ aim o I k r v.1
        φ (some (k, some (steps I r), v.1.2), z.1, z.2.map (·, (0, 0), if v.2 then some 0 else none)) := (mean_map ..).trans (mean_map ..)
/-- The merged table after the simulator has passed all inputs on, and written W' at some of them. -/
theorem merged_puts {n} {y : Fin n → Bytes} (hy : Injective y) {W W' T : Bytes → Option Out} {os os' : Fin n → Out}
    (h : ∀ z, (∀ i, y i ≠ z) → W' z = W z) (h' : ∀ i, (W' (y i)).getD (os i) = os' i) : puts n y os' (merged W T) = merged W' (puts n y os T) := by
  funext z
  by_cases e : ∃ i, y i = z
  · obtain ⟨i, rfl⟩ := e
    rw [merged, puts_self hy, puts_self hy, ← h' i]
    cases W' (y i) <;> rfl
  · have e' (i) : y i ≠ z := fun c => e ⟨i, c⟩
    rw [merged, puts_of_ne _ _ e', puts_of_ne _ _ e', h z e', merged]
theorem follows_reveal (fit : Fit ρ κ) (j : ℕ) (aim : Option (Core.Aim ρ)) : Follows κ A g x p (.reveal j aim : Core.Call ρ) := by
  intro u s b T F K L H Z
  have stay : F (none, u.1, update u.2 j (u.2 j)) ≤ worth (late A x ρ) (K (none, s)) T b := H _ _ _ _ _ (.inr (by rwa [update_eq_self]))
  have off (r) (a : Sim.Attempt ρ) : F (r, u.1, update u.2 j none) ≤ worth (late A x ρ) (K (r, s.stage j a .done)) T b := by
    refine H _ _ _ _ _ (.inr { L with each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
    simp only [Sim.State.stage, update_self]; exact .done ..
  have m := L.each j
  simp only [touch, Sim.answer]
  generalize u.2 j = v at m stay ⊢
  generalize hs : s.attempts j = a at m ⊢
  generalize hb : b.entries j = n at m
  cases m with
  | blind | drawn | dropped =>
    simp only [step, mean_map, early_shown, bind_map_left, worth_sample]
    exact mean_mono _ fun _ _ => off ..
  | kept ℓ base keys l o I k r arm z =>
    refine (step_kept ..).le.trans ?_
    simp only [aimAt, scoreOf, bind_assoc, worth_sample, planting, mean_bind, mean_map]
    rw [mean_unif_prod, mean_comm (unif (Fin ρ.G → Out))]
    refine mean_mono _ fun n _ => ?_
    generalize ha : aim.filter _ = aim'
    rcases aim' with _ | aim'
    · exact mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => off ..
    have len : aim'.mu.length = 64 := by simpa using (Option.filter_eq_some_iff.1 ha).2
    simp only [Option.elim_some, Option.map_some, place]
    obtain ⟨a, ea⟩ : ∃ a, position o I (k + aim'.up) (steps I r + aim'.fine) = a := ⟨_, rfl⟩
    simp only [ea]
    by_cases old : ∃ m, inputs aim'.mu I a m ∈ u.1.met
    · simp only [if_pos old]
      exact mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => (Z _ _ (.inl trivial)).trans zero_le
    have clean : RimeCapped.Reject.OfCore.Clean g T u.1.met := ⟨L.seeds, fun y hy => by
      by_contra c
      exact hy (L.fresh y (L.met ▸ fun e => c (.inr e)) fun e => c (.inl e)).1⟩
    have new (i) := L.fresh _ (L.met ▸ fun e => old ⟨i, e⟩) (length_inputs len I a i)
    have inj := inputs_injective fit aim'.mu I a
    rw [if_neg (show ¬ ∃ m, aim'.mu ++ w1Encode (candidate I a m) ∈ s.met from L.met ▸ old), challenges_own, bind_assoc, worth_own,
      mean_challenges fit len clean old]
    simp only [if_neg old, bind_assoc, worth_sample, pure_bind]
    refine mean_mono _ fun os _ => mean_mono _ fun i _ => mean_le _ fun c _ => ?_
    have fin (os' : Fin ρ.G → Out) (n' : Fin ρ.k) (c c' : Bool) (W : Bytes → Option Out) (h1 : ∀ z, (∀ i, inputs aim'.mu I a i ≠ z) → W z = s.written z)
        (h2 : ∀ i, (W (inputs aim'.mu I a i)).getD (os i) = os' i) (h3 : ∀ v, picked aim'.rate aim'.mu I a (chal g ∘ os') n' = some v →
          c = c' ∧ (c' → armed A x ρ (coined g arm) = some (v.2, scale v.2 (image A (whole x))))) :
        let t' : Shared ρ := { u.1 with
          table := puts _ (inputs aim'.mu I a) os' u.1.table, met := List.ofFn (inputs aim'.mu I a) ++ u.1.met, aimed := aim'.mu :: u.1.aimed }
        let z := (picked aim'.rate aim'.mu I a (chal g ∘ os') n').elim (t', none) fun z => if ρ.Over x (ρ.level ρ.Z) (I, z.2) then ({ t' with long := True }, none)
          else (t', some (⟨ℓ, base, keys, l, .aimed I (point k + modq r) z.1 z.2⟩ : Rec ρ))
        F (some (k, some (steps I r), n'), z.1, update u.2 j (z.2.map (·, (0, 0), if c then some 0 else none))) ≤
          worth (late A x ρ) (K (some (k, some (steps I r), n'), { s.stage j ⟨base, keys, k, coined g arm, .kept o I r⟩
            ((picked aim'.rate aim'.mu I a (chal g ∘ os') n').elim .done fun v => .aimed I v.1 v.2 c') with
              written := W, met := List.ofFn (inputs aim'.mu I a) ++ s.met, aimed := aim'.mu :: s.aimed })) (puts _ (inputs aim'.mu I a) os T) b := by
      intro t' z
      have link {v a'} (m : Match A g x v (some a') (b.entries j)) : Link A g x (t', update u.2 j v) { s with
          attempts := update s.attempts j (some a'), written := W, met := List.ofFn (inputs aim'.mu I a) ++ s.met, aimed := aim'.mu :: s.aimed } b
            (puts _ (inputs aim'.mu I a) os T) := { L with
        aimed := congrArg (aim'.mu :: ·) L.aimed
        met := congrArg (_ ++ ·) L.met
        table := (congrArg _ L.table).trans (merged_puts inj h1 h2)
        seeds := (clean_puts (length_inputs len I a) os clean).1
        fresh := fun y hy hy' => by
          have ne (i) : inputs aim'.mu I a i ≠ y := fun e => hy (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, e⟩))
          have := L.fresh y (fun e => hy (List.mem_append_right _ e)) hy'
          exact ⟨(puts_of_ne _ _ ne).trans this.1, (h1 y ne).trans this.2⟩
        each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) (by simpa only [update_self] using m) }
      simp only [z]
      generalize picked _ _ _ _ _ _ = w at h3
      rcases w with _ | w
      · exact H _ _ _ _ _ (.inr (link (.done ..)))
      obtain ⟨rfl, h3⟩ := h3 w rfl
      simp only [Option.elim_some]
      by_cases long : ρ.Over x (ρ.level ρ.Z) (I, w.2)
      · rw [if_pos long]; exact H _ _ _ _ _ (.inl (.inr trivial))
      · rw [if_neg long]; exact H _ _ _ _ _ (.inr (link (by rw [hb]; exact .aimed _ _ _ _ _ _ _ _ _ _ c _ _ h3)))
    have plain (i) : (s.written (inputs aim'.mu I a i)).getD (os i) = os i := by rw [(new i).2]; rfl
    obtain ⟨full, m, e⟩ | ⟨full, e⟩ := nth_cases (chal g) os i
    · rcases arm with _ | o'
      · simp only [planted, e, Sim.plant, show among _ _ _ = some m from e, coined, Option.elim_some, Option.elim_none, Option.map_none]
        exact fin os n false false s.written (fun _ _ => rfl) plain fun _ _ => ⟨rfl, nofun⟩
      · simp only [planted, e, Sim.plant, show among _ _ _ = some m from e, coined, Option.elim_some, Option.map_some, comp_update,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        have := fin (update os m o') ((Sim.ranked (chal g ∘ update os m o') (aim'.rate I a (chal g ∘ update os m o')) m).getD n) _ _
          (update s.written (inputs aim'.mu I a m) (some o')) (fun z hz => update_of_ne (hz m).symm ..) (fun i => ?_) fun v hv =>
            ⟨(rfl : (Sim.ranked (chal g ∘ update os m o') (aim'.rate I a (chal g ∘ update os m o')) m).isSome = _), fun hit => ?_⟩
        · simp only [comp_update, coined, Option.map_some] at this
          exact this
        · by_cases c : i = m
          · subst c; simp
          · rw [update_of_ne (inj.ne c), update_of_ne c, plain]
        · obtain ⟨n', hn⟩ := Option.isSome_iff_exists.1 hit
          rw [hn, Option.getD_some, picked, ranked_some.1 hn] at hv
          obtain rfl := Option.some.inj hv
          simp [armed, coined]
    · simp only [planted, e, Sim.plant, show among _ _ _ = none from e, Option.elim_none]
      exact fin os n c false s.written (fun _ _ => rfl) plain fun _ hv => by simp [picked, pick_eq, among_none full] at hv
  | _ => simpa only [step, mean_pure, pure_bind] using stay

theorem follows (fit : Fit ρ κ) : ∀ c : Core.Call ρ, Follows κ A g x (tries (seeking ρ g) (2 ^ 19)) c
  | .hash y => follows_hash y | .deal r => follows_deal r | .books => follows_books | .slot => follows_slot | .close ℓ => follows_close ℓ
  | .draw ℓ base => follows_draw fit ℓ base | .refine j e => follows_refine j e | .reveal j aim => follows_reveal fit j aim
  | .flag j => follows_flag j | .release j => follows_release j
/-- The last step of the simulator's game. -/
def ending (w : Win) (a : Rho × Mat) (r : Forgery × Sim.State ρ) : Box.Player ρ Prop :=
  r.2.key.elim (pure False) fun key => (¬ r.2.lost ∧ ·) <$> forged (Sim.read r.2) (.of a key.2) r.1 (RimeCapped.Core.New w r.2.aimed r.2.flagged)
theorem win_le {a : Rho × Mat} {u : Whole ρ} {s b T} (L : Link a.2 g x u s b T) (w : Win) (o : Forgery) :
    win w a o u.1 ≤ worth (late a.2 x ρ) (ending w a (o, s)) T b := by
  simp only [win, ending, L.key]
  rcases u.1.key with _ | key
  · exact zero_le
  · have e (new) : forged (Sim.read s) (.of a key) o new = (forged (call : Bytes → P Out) (.of a key) o new).via (Sim.read s) := by
      simp only [forged, via_bind, via_recompute', via_verify', via_call, via_pure]
    simp only [Option.map_some, Option.elim_some, L.lost, Bool.false_eq_true, not_false_eq_true, true_and, id_map', e, worth_via, L.table,
      L.aimed, L.flagged, le_refl]

attribute [local irreducible] tries in
theorem _root_.RimeCapped.Levers.Reject.toSim : ToSim := by
  intro ρ κ fit a g x w B
  suffices H : ∀ (u : Whole ρ) s b T, u.1.lost ∨ Link a.2 g x u s b T →
      mean (lawWith (host κ a.2 g x (early a.2 g x (tries (seeking ρ g) (2 ^ 19)))) B u) (fun r => if r.2.1.lost then 0 else win w a r.1 r.2.1) ≤
        worth (late a.2 x ρ) (B.serve (Sim.answer fun _ => image a.2 (whole x)) s >>= ending w a) T b from
    H _ _ _ _ (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun y _ hy => ⟨if_neg hy, rfl⟩, fun _ => .none _⟩)
  have dead (p : Core.Player ρ) (u : Whole ρ) (h : u.1.lost) :
      mean (lawWith (host κ a.2 g x (early a.2 g x (tries (seeking ρ g) (2 ^ 19)))) p u) (fun r => if r.2.1.lost then 0 else win w a r.1 r.2.1) ≤ 0 := by
    refine mean_le _ fun r hr => (if_pos ?_).le
    refine lawWith_inv (Inv := fun u => u.1.lost) (fun c u h r hr => ?_) p h r hr
    obtain ⟨v, hv, rfl⟩ := mem_atOne.1 hr
    exact step_lost _ c h _ v hv
  induction B with
  | ret o =>
    rintro u s b T (h | L)
    · exact (dead _ u h).trans zero_le
    · refine (mean_pure ..).le.trans (le_trans ?_ (win_le L w o))
      split_ifs
      exacts [zero_le, le_rfl]
  | draw l k ih => exact fun u s b T h => (mean_bind ..).le.trans ((mean_mono _ fun v _ => ih v u s b T h).trans (worth_draw ..).ge)
  | ask c k ih =>
    rintro u s b T (h | L)
    · exact (dead _ u h).trans zero_le
    · refine ((mean_bind ..).trans (mean_atOne ..)).le.trans ((follows fit c u s b T
        (fun r => mean (lawWith (host κ a.2 g x (early a.2 g x (tries (seeking ρ g) (2 ^ 19)))) (k r.1) r.2) fun r => if r.2.1.lost then 0 else win w a r.1 r.2.1)
        (fun r => (k r.1).serve (Sim.answer fun _ => image a.2 (whole x)) r.2 >>= ending w a) L
        (fun r u' s' b' T' h => ih r u' s' b' T' h) fun r u' h => dead _ u' h).trans_eq ?_)
      exact congrArg (worth _ · T b) (bind_assoc ..).symm
end RimeCapped.Levers.Reject.Follow
