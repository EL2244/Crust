import RimeCapped.Levers.Proof.Rejection.OldBlind
import RimeCapped.Levers.Proof.Rejection.OldCounts
/-! # The chance of an old challenge input -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
namespace Old
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair} {accept : ℝ → PMF Bool}

/-- What is known of the law that a record holds. -/
def Known (κ : Choice) (A : Mat) (x : Pair) (accept : ℝ → PMF Bool) : Option (Rec ρ × PMF (Held ρ)) → Prop
  | some (⟨_, _, _, l, .drawn⟩, h) => Fresh x accept A l h
  | some (⟨_, _, _, _, .kept _ I⟩, h) => Rare κ I h
  | _ => True
theorem step_known (S : Signer ρ κ A) (hL : Fit ρ κ) (c : Core.Call ρ) (t : Shared ρ)
    (u : Option (Rec ρ × (blind (exactReads A x accept)).H)) (hu : Known κ A x accept u) :
    ∀ r ∈ (step κ A g x (blind (exactReads A x accept)) c t u).support, Known κ A x accept r.2.2 := by
  intro r hr
  have same (h : r.2.2 = u) : Known κ A x accept r.2.2 := h ▸ hu
  rcases c with y | other | _ | _ | ⟨ℓ, base⟩ | ⟨j, e⟩ | ⟨j, aim⟩ | j | j | ℓ
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact hu
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    split_ifs <;> exact hu
  · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
  · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split_ifs at hr
    · obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨keys, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact fresh_draw x accept v hv
    · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split at hr
    · rename_i ℓ base keys l h
      rcases hp : offer base.offsets (l + base.low) keys e with _ | I <;> rw [hp] at hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        trivial
      · obtain ⟨⟨_ | _, h'⟩, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        · trivial
        · exact rare_refine x accept S hL hu I.2 _ hv rfl
    · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split at hr
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      trivial
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      trivial
    · rename_i ℓ base keys l e I h
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨-, -, a3, -⟩ := aimAt_cases (g := g) (x := x) t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I v.1 v.2.1 v.2.2.1
      rcases a3 with a3 | ⟨w, y, c, a3⟩ <;> simp only [a3] <;> trivial
    · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split at hr
    · split_ifs at hr
      · obtain ⟨_ | v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> trivial
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        trivial
    · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
  · simp only [step] at hr
    split at hr
    · split_ifs at hr
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        trivial
      · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
    · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
  · exact same (congrArg (·.2.2) ((PMF.mem_support_pure_iff ..).1 hr))
/-- Each attempt that meets its aim pays C for the chance that its input is old. -/
theorem step_mean (L : Reads ρ) {C : ℝ≥0∞} (c : Core.Call ρ) (t : Shared ρ) (u : Option (Rec ρ × PMF (Held ρ))) (hu : Known κ A x accept u)
    (hC : ρ.G * (t.met.length * topMass ρ κ) ≤ C) : mean (step κ A g x (blind L) c t u) (fun r => ind r.2.1.old + C * rest r.2.1 r.2.2) ≤
      ind t.old + C * rest t u := by
  by_cases a : Aims c u
  swap
  · refine mean_le _ fun r hr => ?_
    obtain ⟨h1, -, h2⟩ := step_counts (blind L) c t u r hr
    exact add_le_add (ind_mono (h2.resolve_left a)) (mul_le_mul_right (Nat.cast_le.2 h1) _)
  obtain ⟨j, aim, ℓ, base, keys, l, e, I, h, rfl, rfl⟩ := a
  let hit (v : Held ρ) := ∃ a ∈ aim, ∃ n, inputs a.mu I (place a e I v.1 v.2) n ∈ t.met
  have rare : mean h (fun v => ind (hit v)) ≤ C := by
    rcases aim with _ | a
    · exact ((mean_ind_eq_zero ..).2 fun v _ ⟨_, m, _⟩ => nomatch m).le.trans zero_le
    · exact (mean_ind_mono _ fun v _ ⟨a', m, e⟩ => Option.some.inj m ▸ e).trans ((Rare.met hu e a t.met).trans hC)
  refine (mean_map ..).le.trans ((mean_bind h _ _).le.trans ?_)
  refine (mean_mono (g' := fun v => ind t.old + C * (ρ.Qa - t.books.att : ℕ) + ind (hit v)) _ fun v _ => ?_).trans ?_
  · refine (mean_map ..).le.trans (mean_le _ fun o _ => ?_)
    obtain ⟨a1, -, a3, a4⟩ := aimAt_cases (g := g) (x := x) t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I v.1 v.2 o
    rw [add_right_comm]
    refine add_le_add ((ind_mono a4).trans (ind_or_le ..)) (le_of_eq ?_)
    simp only [rest, a1]
    rcases a3 with a3 | ⟨w, y, c, a3⟩ <;> simp only [a3, Option.map_none, Option.map_some, waits, add_zero]
  · rw [mean_add, mean_const, add_assoc, rest, waits, Nat.cast_add, mul_add, Nat.cast_one, mul_one]
    gcongr
/-- The attempts that are not yet drawn or that wait. -/
def left {H : Type} (s : Shared ρ × (ℕ → Option (Rec ρ × H))) : ℝ≥0∞ := (ρ.Qa - s.1.books.att : ℕ) + ∑' i, (waits (s.2 i) : ℝ≥0∞)
theorem left_update {H : Type} (t : Shared ρ) (a : ℕ → Option (Rec ρ × H)) (j : ℕ) (u : Option (Rec ρ × H)) :
    left (t, update a j u) = rest t u + others (fun u => waits u) a j := by
  rw [left, tsum_update (fun u => (waits u : ℝ≥0∞)), rest, Nat.cast_add, add_assoc]
theorem left_eq {H : Type} (s : Shared ρ × (ℕ → Option (Rec ρ × H))) (j : ℕ) : left s = rest s.1 (s.2 j) + others (fun u => waits u) s.2 j := by
  rw [← left_update, update_eq_self]
theorem blind_old (S : Signer ρ κ A) (hL : Fit ρ κ) (B : Core.Player ρ) (n : ℕ) (hB : Law.Calls Core.Call.isHash B n) :
    value κ A g x (blind (exactReads A x accept)) (fun _ t => ind t.old) B ≤ ρ.Qa * (ρ.G * ((n + ρ.G * ρ.Qa) * topMass ρ κ)) := by
  have := mean_lawWith_le_calls (h := host κ A g x (blind (exactReads A x accept))) (δ := 0)
    (Ψ := fun s => ind s.1.old + ρ.G * ((n + ρ.G * ρ.Qa) * topMass ρ κ) * left s)
    (Inv := fun m s => (∀ j, Known κ A x accept (s.2 j)) ∧ s.1.met.length + ρ.G * left s + m ≤ n + ρ.G * ρ.Qa)
    (fun c s m hm hs r hr => ⟨atOne_keeps (step_known S hL) c s hs.1 r hr, ?_⟩) (fun c s m _ hs => ?_) hB hB
    (s := (start g, fun _ => none)) ⟨fun _ => trivial, ?_⟩
  · refine (mean_mono _ fun r _ => le_self_add).trans (this.trans_eq ?_)
    simp [start, left, waits, Books.empty, ind, mul_comm]
  · obtain ⟨v, hv, rfl⟩ := mem_atOne.1 hr
    have := (step_counts _ c _ _ v hv).2.1
    refine le_trans ?_ hs.2
    rw [left_update, left_eq s (touch c s.1), mul_add, mul_add, ← add_assoc, ← add_assoc, add_right_comm, add_right_comm _ _ (m : ℝ≥0∞)]
    refine add_le_add_left ?_ _
    norm_cast
    dsimp only
    omega
  · rw [host, mean_atOne, left_eq s (touch c s.1), mul_zero, add_zero]
    simp only [left_update, mul_add, ← add_assoc, mean_add_const]
    exact add_le_add_left (step_mean _ c _ _ (hs.1 _) (mul_le_mul_right (mul_le_mul_left ((le_self_add.trans le_self_add).trans hs.2) _) _)) _
  · simp [start, left, waits, Books.empty, add_comm]
end Old
theorem oldBound_of (h : Readings) (h' : Hides) : OldBound := fun ρ κ F A G g x accept B n hB => by
  rw [h' ρ κ A g x _ _ _ _ (Old.refines _)]
  refine (Old.blind_old (signer_of h F G) F B n hB).trans_eq ?_
  rw [oldTerm, mul_comm (ρ.G : ℝ) ρ.Qa, mul_assoc, mul_assoc, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_comm (ρ.Qa : ℝ) ρ.G, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_add, ENNReal.ofReal_natCast, Old.topMass]
end RimeCapped.Levers.Reject
