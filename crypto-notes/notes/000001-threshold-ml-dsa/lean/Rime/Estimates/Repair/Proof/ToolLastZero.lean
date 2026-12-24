import Rime.Estimates.Repair.Proof.ToolLastBefore
import Rime.Estimates.Repair.Proof.ToolLastFirst
import Rime.Proof.Tools.PrimPairTop
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem avg_split (φ : Dig × Key × Key → ℝ≥0∞) :
    avg (unif (Dig × Key × Key)) φ = avg (unif Dig) fun x => avg (unif (Key × Key)) fun w => φ (x, w) := avg_prod φ
theorem zero {v j : ℕ} {β : Bool} (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    ∀ {s : Book K L D} {T : Tb L D} {f : Bool} {e : List (ℕ × ℕ)}, (∀ q ∈ s.made, q.1 ∈ s.keys) → s.keys.length ≤ v →
    Fresh s T →
    avg (unif (Dig × Key × Key)) (fun w => val (solving K a b v j (opener K w.1 w.2.1)) (finS K L D) p
      (s, T, inp K β w.1 w.2.1 w.2.2, false, f)) = val (world K a b (unifAt v j β) true) (finW K L D v j) p (s, T, f, e) := by
  induction p with
  | ret r =>
    intro s T f e hmk hlen hF
    have nd : ¬ Done v j s := fun ⟨l, hl, hi, _⟩ => by have := List.idxOf_lt_length_iff.mpr hl; omega
    simp [finS, finW, nd, indB, avg_const]
  | draw p k ih =>
    intro s T f e hmk hlen hF
    simp only [val_draw]; rw [avg_comm]; exact congrArg _ (funext fun c => ih c hmk hlen hF)
  | ask z k ih =>
    intro s T f e hmk hlen hF
    have lt (l : L) (h : l ∈ s.keys) : s.keys.idxOf l ≠ v := fun e => by
      have := List.idxOf_lt_length_iff.mpr h; omega
    rcases z with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [val_ask, solving, world]
    · by_cases g : l ∈ s.keys ∨ s.keys.length < a
      · simp only [if_pos g]
        have mk' : ∀ q ∈ (s.add l).made, q.1 ∈ (s.add l).keys := fun q hq => mem_add.mpr (.inl (hmk q hq))
        by_cases nv : l ∉ s.keys ∧ s.keys.length = v
        · have hv : (s.add l).keys.idxOf l = v := by rw [idx_new nv.1, nv.2]
          simp only [if_pos hv, avg_pure, inp_fst, tab_none _ (hF.1 l nv.1), avg_map, Lasting.law]
          rw [avg_split]
          refine congrArg _ (funext fun x => ?_)
          have c0 : (s.add l).count l = 0 := by
            unfold Book.count; rw [List.countP_eq_zero]; intro q hq h
            simp only [decide_eq_true_eq] at h; exact nv.1 (h ▸ hmk q hq)
          have := before (a := a) (b := b) (v := v) (j := j) (β := β) (x := x) (lv := l) (k (some (K.gen x).1))
            (s := s.add l) (f := f) (e := e) ⟨mem_add.mpr (.inr rfl), hv, by simp [c0]⟩ (upd_self T (.inl l) (some x))
            (agree_upd T (.inl l) (some x)) (fun l' d' h => upd_none (hF.2 l' d' h) (by simp) _)
          dsimp only [cup] at this ⊢
          exact this
        · have hv : (s.add l).keys.idxOf l ≠ v := by
            by_cases hk : l ∈ s.keys
            · rw [idxOf_add hk]; exact lt l hk
            · rw [idx_new hk]; exact fun e => nv ⟨hk, e⟩
          have hlen' : (s.add l).keys.length ≤ v := by
            unfold Book.add; split_ifs with hk
            · exact hlen
            · have : s.keys.length ≠ v := fun e => nv ⟨hk, e⟩
              simp; omega
          simp only [if_neg hv, avg_map]
          exact avg_tab_avg _ _ rfl _ _ (fun w _ => ih _ mk' hlen' (fresh_add hF l))
            (fun _ w => ih _ mk' hlen' (fresh_key hF l (some w)))
      · simp only [if_neg g, avg_pure]; exact ih _ hmk hlen hF
    · rcases ha : s.again l d with _ | q
      · by_cases g : l ∈ s.keys ∧ s.count l < b
        · simp only [if_pos g]
          have hi2 := lt l g.1
          have h1 : ¬(s.keys.idxOf l = v ∧ s.count l = j) := fun h => hi2 h.1
          have hlv : s.keys.idxOf l < v := lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr g.1) hlen
          have mk' (q : K.CT × Key) : ∀ q' ∈ ({ s with made := s.made ++ [(l, d, q)] } : Book K L D).made,
              q'.1 ∈ ({ s with made := s.made ++ [(l, d, q)] } : Book K L D).keys := fun q' hq' => by
            rcases List.mem_append.mp hq' with h | h
            · exact hmk q' h
            · rw [List.mem_singleton] at h; subst h; exact g.1
          simp only [if_neg h1, if_neg hi2, unifAt, hlv, true_or, decide_true, ↓reduceIte]
          simp only [avg_bind', avg_map]
          refine avg_tab_avg _ _ rfl _ _ (fun w1 _ => ?_) (fun _ w1 => ?_)
          · exact avg_tab_avg _ _ rfl _ _ (fun w2 _ => ih _ (mk' _) hlen (fresh_made hF g.1 _))
              (fun _ w2 => ih _ (mk' _) hlen (fresh_coins hF _ (some w2)))
          · exact avg_tab_avg _ _ rfl _ _ (fun w2 _ => ih _ (mk' _) hlen (fresh_made (fresh_inl hF g.1 (some w1)) g.1 _))
              (fun _ w2 => ih _ (mk' _) hlen (fresh_coins (fresh_inl hF g.1 (some w1)) _ (some w2)))
        · simp only [if_neg g, avg_pure]; exact ih _ hmk hlen hF
      · simp only [avg_pure]; exact ih _ hmk hlen hF
    · by_cases g : l ∈ s.keys
      · simp only [if_pos g, ↓reduceIte]
        have mks : ∀ q ∈ ({ s with seen := (l, ct) :: s.seen } : Book K L D).made,
            q.1 ∈ ({ s with seen := (l, ct) :: s.seen } : Book K L D).keys := hmk
        rcases hgv : s.given l ct with _ | q
        · simp only [if_neg (lt l g), avg_map]
          exact avg_tab_avg _ _ rfl _ _ (fun w _ => ih _ mks hlen (fresh_seen hF _))
            (fun _ w => ih _ mks hlen (fresh_seen (fresh_inl hF g (some w)) _))
        · simp only [avg_pure]; exact ih _ mks hlen (fresh_seen hF _)
      · simp only [if_neg g, avg_pure]; exact ih _ hmk hlen hF
end Rime.Estimates.Repair.Last
