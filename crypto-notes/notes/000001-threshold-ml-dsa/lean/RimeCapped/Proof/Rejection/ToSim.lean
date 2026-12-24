import RimeCapped.Proof.Rejection.ToSimSteps
/-! # The simulator follows the ideal engine: reveals, flags, releases and the whole run -/
noncomputable section
namespace RimeCapped.Reject.Follow
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair}

theorem follows_flag (j : ℕ) (fit : Fit ρ κ) : Follows κ A g x (.flag j : Core.Call ρ) := by
  intro u s b T F K L H
  have stay : F (false, u.1, update u.2 j (u.2 j)) ≤ worth (late A x ρ) (K (false, s)) T b := H _ _ _ _ _ (.inr (by rwa [update_eq_self]))
  have m := L.each j
  simp only [touch, Sim.answer, pure_bind]
  generalize u.2 j = v at m stay ⊢
  generalize hs : s.attempts j = a at m ⊢
  generalize hb : b.entries j = n at m
  cases m with
  | aimed ℓ base keys l I k r y c v o coin z ho hc =>
    have off (t : Shared ρ) (e : t = u.1 ∨ t = u.1.pay (κ.flagCost ρ.M (nu I c (real x)))) : F (false, t, update u.2 j none) ≤
        worth (late A x ρ) (K (false, s.stage j ⟨base, keys, k, coin, .aimed I y⟩ .done)) T b := by
      rcases e with rfl | rfl <;>
      · refine H _ _ _ _ _ (.inr { L with each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
        simp only [Sim.State.stage, update_self]; exact .done ..
    simp only [step]
    by_cases ad : ρ.admits I c
    · simp only [if_pos ad, mean_map, early_flag]
      rcases coin with _ | w
      · obtain rfl : o = none := by simpa using ho
        simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.not_mem_none, false_and, exists_false]
        exact off _ (.inr rfl)
      · obtain rfl : w.2 = c := hc w rfl
        rw [if_pos (show ∃ v ∈ some w, ρ.admits I v.2 from ⟨w, rfl, ad⟩), if_pos (show o.isSome = true from ho)]
        refine H _ _ _ _ _ (.inr { L with
          flagged := congrArg (y :: ·) L.flagged
          each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
        have : armed A x ρ (some w) = some (w.2, scale w.2 (image A (whole x))) := by simp [armed, Option.filter, (fit.admits _ _ ad).1]
        simp only [Sim.State.stage, update_self, hb, this]; exact .flagged ..
    · rw [if_neg ad, mean_pure, if_neg fun ⟨w, hw, e⟩ => ad (hc w hw ▸ e)]
      exact off _ (.inl rfl)
  | _ => simpa only [step, mean_pure] using stay

theorem follows_release (j : ℕ) : Follows κ A g x (.release j : Core.Call ρ) := by
  intro u s b T F K L H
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

theorem step_kept (j aim t ℓ base keys l e I k r o) (φ : Option (ρ.Index × Option ρ.Fine) × Shared ρ × Option (Rec ρ × Hid ρ) → ℝ≥0∞) :
    mean (step κ A g x (early A x) (.reveal j aim) t (some (⟨ℓ, base, keys, l, .kept e I⟩, (k, r), o))) φ =
      mean (o.elim (unif Out) .pure) fun v => let z := aimAt A g x t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I k r v
        φ (some (k, some (steps I r)), z.1, z.2.map (·, (0, 0), o.map fun _ => 0)) := (mean_map ..).trans (mean_map ..)
theorem follows_reveal (j : ℕ) (aim : Option (Core.Aim ρ)) : Follows κ A g x (.reveal j aim : Core.Call ρ) := by
  intro u s b T F K L H
  have stay : F (none, u.1, update u.2 j (u.2 j)) ≤ worth (late A x ρ) (K (none, s)) T b := H _ _ _ _ _ (.inr (by rwa [update_eq_self]))
  have off (r) (a : Sim.Attempt ρ) : F (r, u.1, update u.2 j none) ≤ worth (late A x ρ) (K (r, s.stage j a .done)) T b := by
    refine H _ _ _ _ _ (.inr { L with each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
    simp only [Sim.State.stage, update_self]; exact .done ..
  have m := L.each j
  simp only [touch, Sim.answer, pure_bind]
  generalize u.2 j = v at m stay ⊢
  generalize hs : s.attempts j = a at m ⊢
  generalize hb : b.entries j = n at m
  cases m with
  | blind | drawn | dropped => simp only [step, mean_map, early_shown]; exact off ..
  | kept ℓ base keys l e I k r o z =>
    refine (step_kept ..).le.trans ?_
    simp only [aimAt]
    rcases aim with _ | aim
    · exact mean_le _ fun _ _ => off ..
    by_cases len : aim.mu.length = 64
    swap
    · simp only [Option.filter, len, decide_false, Bool.false_eq_true, if_false, Option.elim_none]
      exact mean_le _ fun _ _ => off ..
    simp only [Option.filter, len, decide_true, if_true, Option.elim_some]
    generalize hy : aim.mu ++ w1Encode (highs A e I (k + aim.up) (steps I r + aim.fine)) = y
    have len' : y.length ≠ 48 := by rw [← hy, List.length_append, length_w1Encode]; omega
    by_cases old : y ∈ u.1.met
    · simp only [if_pos old]
      exact mean_le _ fun _ _ => H _ _ _ _ _ (.inl (.inl trivial))
    have new := L.fresh y (L.met ▸ old) len'
    simp only [if_neg old]
    rw [worth_coin _ new.1 o]
    refine mean_mono _ fun v hv => ?_
    split_ifs
    · exact H _ _ _ _ _ (.inl (.inr trivial))
    have hT (z) (hz : z ≠ y) : (o.elim (update T y (some v)) fun _ => T) z = T z := by
      cases o
      exacts [update_of_ne hz .., rfl]
    have hv (w) (hw : o = some w) : v = w := by subst hw; exact (PMF.mem_support_pure_iff ..).1 hv
    refine H _ _ _ _ _ (.inr { L with
      aimed := congrArg (aim.mu :: ·) L.aimed
      met := congrArg (y :: ·) L.met
      lost := by simp [L.lost, L.met, old]
      table := ?_
      seeds := fun z hz => (hT z fun e => len' (e ▸ hz)).trans (L.seeds z hz)
      fresh := fun z hz hz' => ?_
      each := each_update L.each (fun i hi => update_of_ne hi ..) (fun _ _ => rfl) ?_ })
    · show update u.1.table y (some v) = _
      rw [L.table]
      rcases o with _ | w
      · exact (merged_read new.2 ..).symm
      · rw [hv w rfl]; exact (merged_write ..).symm
    · replace hz : z ≠ y ∧ z ∉ s.met := by simpa using hz
      refine ⟨(hT z hz.1).trans (L.fresh z hz.2 hz').1, ?_⟩
      cases o
      exacts [(L.fresh z hz.2 hz').2, (update_of_ne hz.1 ..).trans (L.fresh z hz.2 hz').2]
    · simp only [Sim.State.stage, update_self, hb]
      refine .aimed _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp [coined]) fun w hw => ?_
      obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 hw
      rw [hv o' ho']
  | _ => simpa only [step, mean_pure] using stay

theorem follows (fit : Fit ρ κ) : ∀ c : Core.Call ρ, Follows κ A g x c
  | .hash y => follows_hash y | .deal r => follows_deal r | .books => follows_books | .slot => follows_slot | .close ℓ => follows_close ℓ
  | .draw ℓ base => follows_draw fit ℓ base | .refine j e => follows_refine j e | .reveal j aim => follows_reveal j aim
  | .flag j => follows_flag j fit | .release j => follows_release j
/-- A lost game stays lost. -/
theorem step_lost (E : Engine ρ) (c : Core.Call ρ) (t : Shared ρ) (u) (h : t.lost) : ∀ r ∈ (step κ A g x E c t u).support, r.2.1.lost := by
  have aim (v aim e I k r o) : (aimAt A g x t v aim e I k r o).1.lost := by
    unfold aimAt
    rcases aim.filter _ with _ | aim
    · exact h
    · simp only [Option.elim_some]; split_ifs
      exacts [.inl trivial, .inr trivial, h]
  have one {α : Type} {a : α × Shared ρ × Option (Rec ρ × E.H)} (l : a.2.1.lost) : ∀ r ∈ (PMF.pure a).support, r.2.1.lost :=
    fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ l
  have all {α β : Type} {p : PMF β} {f : β → α × Shared ρ × Option (Rec ρ × E.H)} (l : ∀ v, (f v).2.1.lost) :
      ∀ r ∈ (p.map f).support, r.2.1.lost := fun r hr => by obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact l v
  cases c <;> simp only [step]
  case refine =>
    split
    · cases places A _ _ _
      exacts [one h, all fun _ => h]
    · exact one h
  case draw =>
    split
    · exact fun r hr => by obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact all (fun _ => h) r hv
    · exact one h
  all_goals (repeat' split) <;> first | exact one h | exact all fun _ => h | exact all fun _ => aim ..
/-- The last step of the simulator's game. -/
def ending (w : Win) (a : Rho × Mat) (r : Forgery × Sim.State ρ) : Box.Player ρ Prop :=
  r.2.key.elim (pure False) fun key => (¬ r.2.lost ∧ ·) <$> forged (Sim.read r.2) (.of a key.2) r.1 (Core.New w r.2.aimed r.2.flagged)
theorem win_le {a : Rho × Mat} {u : Whole ρ} {s b T} (L : Link a.2 g x u s b T) (w : Win) (o : Forgery) :
    win w a o u.1 ≤ worth (late a.2 x ρ) (ending w a (o, s)) T b := by
  simp only [win, ending, L.key]
  rcases u.1.key with _ | key
  · exact zero_le
  · have e (new) : forged (Sim.read s) (.of a key) o new = (forged (call : Bytes → P Out) (.of a key) o new).via (Sim.read s) := by
      simp only [forged, via_bind, via_recompute', via_verify', via_call, via_pure]
    simp only [Option.map_some, Option.elim_some, L.lost, Bool.false_eq_true, not_false_eq_true, true_and, id_map', e, worth_via, L.table,
      L.aimed, L.flagged, le_refl]

theorem _root_.RimeCapped.Reject.toSim : ToSim := by
  intro ρ κ fit a g x w B
  suffices H : ∀ (u : Whole ρ) s b T, u.1.lost ∨ Link a.2 g x u s b T →
      mean (lawWith (host κ a.2 g x (early a.2 x)) B u) (fun r => if r.2.1.lost then 0 else win w a r.1 r.2.1) ≤
        worth (late a.2 x ρ) (B.serve (Sim.answer a.2 fun _ => image a.2 (whole x)) s >>= ending w a) T b from
    H _ _ _ _ (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun y _ hy => ⟨if_neg hy, rfl⟩, fun _ => .none _⟩)
  have dead (p : Core.Player ρ) (u : Whole ρ) (h : u.1.lost) :
      mean (lawWith (host κ a.2 g x (early a.2 x)) p u) (fun r => if r.2.1.lost then 0 else win w a r.1 r.2.1) ≤ 0 := by
    refine mean_le _ fun r hr => (if_pos ?_).le
    refine lawWith_inv (Inv := fun u => u.1.lost) (fun c u h r hr => ?_) p h r hr
    obtain ⟨v, hv, rfl⟩ := mem_atOne.1 hr
    exact step_lost _ c _ _ h v hv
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
        (fun r => mean (lawWith (host κ a.2 g x (early a.2 x)) (k r.1) r.2) fun r => if r.2.1.lost then 0 else win w a r.1 r.2.1)
        (fun r => (k r.1).serve (Sim.answer a.2 fun _ => image a.2 (whole x)) r.2 >>= ending w a) L
        fun r u' s' b' T' h => ih r u' s' b' T' h).trans_eq ?_)
      exact congrArg (worth _ · T b) (bind_assoc ..).symm
end RimeCapped.Reject.Follow
