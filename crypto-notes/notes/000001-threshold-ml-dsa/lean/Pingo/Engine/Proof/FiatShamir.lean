import Pingo.Engine.Proof.Fresh
/-! The check under the chain (Lemma C4 (b)). -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


/-- A run of counted calls leaves the table clean and safe, but for the sum of the chances of its calls. -/
theorem run_safe (ok : G.Ok) (hR : G.circ.Reads) {E I} {α : Type} (p : Prog G.Hash (Hash.Ans G) α) {m : ℕ}
    (hp : p.Calls (fun _ => true) m) {T : Tb G} (hc : Clean T) (hs : Safe T E I) :
    mean (lawWith (ro (Hash.law G)) p T) (fun r => ind ¬ (Clean r.2 ∧ Safe r.2 E I)) ≤
      14 * m / Fintype.card G.F + m * (2 * sz T + m) / Fintype.card G.Dg := by
  induction p generalizing m T with
  | ret a => exact (mean_pure _ _).le.trans ((ind_neg fun k => k ⟨hc, hs⟩).le.trans zero_le)
  | draw p k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) hc hs)
  | ask z k ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hp.1; simp at this; omega⟩
    refine (mean_bind _ _ _).le.trans ((mean_mono _ (g' := fun r => ind (¬ (Clean r.2 ∧ Safe r.2 E I)) +
      (14 * m / Fintype.card G.F + m * (2 * (sz T + 1) + m) / Fintype.card G.Dg)) fun r hr => ?_).trans ?_)
    · by_cases a : Clean r.2 ∧ Safe r.2 E I
      · refine ((ih r.1 (m := m) (hp.2 r.1) a.1 a.2).trans ?_).trans le_add_self
        have := sz_ro hr
        gcongr
      · rw [ind_pos a]; exact (mean_ind_le_one _ _).trans le_self_add
    · rw [mean_add_const]
      refine (add_le_add_left (fresh_call ok hR hc hs z) _).trans ?_
      calc _ = (14 + 14 * m) / Fintype.card G.F + (2 * sz T + m * (2 * (sz T + 1) + m)) / (Fintype.card G.Dg : ℝ≥0∞) := by
            simp only [ENNReal.add_div]; ring
        _ ≤ _ := by
            refine add_le_add (le_of_eq (by push_cast; ring_nf)) ?_
            gcongr ?_ / _
            exact le_self_add.trans (le_of_eq (show _ + 1 = _ by push_cast; ring))

theorem walk_chain {x : G.Name} {L : G.Lay} (es : List G.Str) {v v' : G.View} {T : Tb G} {r : Option G.View × Tb G}
    (hr : r ∈ (lawWith (ro (Hash.law G)) (walk L es v) T).support) (e : r.1 = some v') :
    v.len ≤ v'.len ∧ v'.pid = v.pid ∧ (Chain T x L v → v'.len ≤ last L → Chain r.2 x L v') := by
  induction es generalizing v T with
  | nil =>
    obtain rfl := mem_lawWith_pure.1 hr
    obtain rfl := Option.some.inj e
    exact ⟨le_rfl, rfl, fun c _ => c⟩
  | cons s es ih =>
    obtain ⟨⟨o, T'⟩, ho, hr⟩ := mem_lawWith_seq.1 hr
    cases o with
    | none => obtain rfl := mem_lawWith_pure.1 hr; cases e
    | some w =>
      obtain ⟨a, b, c⟩ := ih hr
      rcases mem_advance ho with ⟨-, k⟩ | ⟨m, y, hm, hy, k⟩
      · cases k
      simp only at k
      split_ifs at k
      obtain rfl := Option.some.inj k
      rw [snoc_len] at a
      exact ⟨by omega, b, fun c₀ le => c (.step (c₀.mono (ro_extends hy)) (by omega) hm (ro_holds hy)) le⟩

theorem fiatShamir : FiatShamir := fun G ok hR t A Q hQ => by
  have pos : ∀ (β : Type) [Fintype β] [Nonempty β], (0 : ℝ) < Fintype.card β := fun β _ _ => by exact_mod_cast Fintype.card_pos
  refine Env.pr_le_ofReal _ (by positivity) ?_
  have run := run_safe ok hR (E := fun _ => False) (I := fun L => values L t) (cheats t A) hQ (T := fun _ => none)
    (fun _ _ _ _ h => nomatch h) fun _ _ _ c => nomatch c.name
  rw [Env.law_true]
  refine (mean_pure _ _).le.trans (le_trans (mean_ind_mono _ fun r hr win good => ?_) (run.trans (le_of_eq ?_)))
  · obtain ⟨⟨y, T₁⟩, -, hr⟩ := mem_lawWith_seq.1 hr
    cases hp : G.parse y.1 with
    | none => simp only [hp] at hr; obtain rfl := mem_lawWith_pure.1 hr; exact win
    | some z =>
      obtain ⟨L, list⟩ := z
      simp only [hp] at hr
      obtain ⟨⟨pid, T₂⟩, h2, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨o, h3, hr⟩ := mem_lawWith_seq.1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      obtain ⟨v, e, len, f, z⟩ := win
      rw [lawWith_call] at h2
      obtain ⟨-, e', c⟩ := walk_chain (x := y.1) _ h3 e
      have := good.2 _ _ _ (c (.base hp (ro_holds h2)) len.le) id
      rw [e'] at this
      refine this (by rw [seen_length, len, last]; omega) f ?_
      rw [error, if_neg (by rw [seen_length, len]; exact lt_irrefl _)]
      exact z
  · rw [sz_empty, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (pos _),
      ENNReal.ofReal_div_of_pos (pos _)]
    simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 14 by norm_num), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_zero, zero_add, sq]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg Q), ENNReal.ofReal_natCast]

end Pingo.Engine.Proof
