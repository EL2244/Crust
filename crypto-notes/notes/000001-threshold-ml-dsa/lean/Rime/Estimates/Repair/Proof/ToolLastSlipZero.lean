import Rime.Estimates.Repair.Proof.ToolLastFirst
import Rime.Estimates.Repair.Proof.ToolLastSlipMid
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem slip_zero {v j : ℕ} (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    ∀ {s : Book K L D} {T : Tb L D} {f : Bool} {e : List (ℕ × ℕ)} {c : List K.CT}, (∀ q ∈ s.made, q.1 ∈ s.keys) →
    s.keys.length ≤ v → Fresh s T → (v, j) ∉ e →
    val (world K a b (fun _ _ => false) false) (fun _ t => indB (decide ((v, j) ∈ t.2.2.2))) p (s, T, f, e) ≤
      avg (unif Dig) (fun x => val (slipping K a b v j) (fun _ t => slipFin K x t.2.2.2) p (s, T, x, c)) := by
  induction p with
  | ret r => intro s T f e c hmk hlen hF he; simp [he, indB]
  | draw p k ih =>
    intro s T f e c hmk hlen hF he
    simp only [val_draw]; rw [avg_comm]; exact avg_mono _ fun w => ih w hmk hlen hF he
  | ask z k ih =>
    intro s T f e c hmk hlen hF he
    have lt (l : L) (h : l ∈ s.keys) : s.keys.idxOf l ≠ v := fun e => by
      have := List.idxOf_lt_length_iff.mpr h; omega
    rcases z with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [val_ask, slipping, world]
    · by_cases g : l ∈ s.keys ∨ s.keys.length < a
      · simp only [if_pos g]
        have mk' : ∀ q ∈ (s.add l).made, q.1 ∈ (s.add l).keys := fun q hq => mem_add.mpr (.inl (hmk q hq))
        by_cases nv : l ∉ s.keys ∧ s.keys.length = v
        · have hv : (s.add l).keys.idxOf l = v := by rw [idx_new nv.1, nv.2]
          simp only [if_pos hv, avg_pure, tab_none _ (hF.1 l nv.1), avg_map, Lasting.law]
          refine avg_mono _ fun x => ?_
          have c0 : (s.add l).count l = 0 := by
            unfold Book.count; rw [List.countP_eq_zero]; intro q hq h
            simp only [decide_eq_true_eq] at h; exact nv.1 (h ▸ hmk q hq)
          have := slip_mid (a := a) (b := b) (v := v) (j := j) (x := x) (lv := l) (k (some (K.gen x).1)) (s := s.add l)
            (f := f) (e := e) (c := c) ⟨mem_add.mpr (.inr rfl), hv, by simp [c0]⟩ (upd_self T (.inl l) (some x))
            (agree_upd T (.inl l) (some x)) (fun l' d' h => upd_none (hF.2 l' d' h) (by simp) _) he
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
          exact avg_tab_avg_le _ _ rfl _ _ (fun w _ => ih _ mk' hlen' (fresh_add hF l) he)
            (fun _ w => ih _ mk' hlen' (fresh_key hF l (some w)) he)
      · simp only [if_neg g, avg_pure]; exact ih _ hmk hlen hF he
    · rcases ha : s.again l d with _ | q
      · by_cases g : l ∈ s.keys ∧ s.count l < b
        · simp only [if_pos g]
          have hi2 := lt l g.1
          have np : ¬(s.keys.idxOf l = v ∧ s.count l = j) := fun h => hi2 h.1
          have ne : (s.keys.idxOf l, s.count l) ≠ (v, j) := fun h => np (Prod.mk.inj h)
          have mk' (q : K.CT × Key) : ∀ q' ∈ ({ s with made := s.made ++ [(l, d, q)] } : Book K L D).made,
              q'.1 ∈ ({ s with made := s.made ++ [(l, d, q)] } : Book K L D).keys := fun q' hq' => by
            rcases List.mem_append.mp hq' with h | h
            · exact hmk q' h
            · rw [List.mem_singleton] at h; subst h; exact g.1
          simp only [if_neg hi2, if_neg np, Bool.false_eq_true, ↓reduceIte]
          simp only [avg_bind', avg_map]
          refine avg_tab_avg_le _ _ rfl _ _ (fun w1 _ => ?_) (fun _ w1 => ?_)
          · exact avg_tab_avg_le _ _ rfl _ _ (fun w2 _ => ih _ (mk' _) hlen (fresh_made hF g.1 _) (nmem_if he ne))
              (fun _ w2 => ih _ (mk' _) hlen (fresh_coins hF _ (some w2)) (nmem_if he ne))
          · exact avg_tab_avg_le _ _ rfl _ _
              (fun w2 _ => ih _ (mk' _) hlen (fresh_made (fresh_inl hF g.1 (some w1)) g.1 _) (nmem_if he ne))
              (fun _ w2 => ih _ (mk' _) hlen (fresh_coins (fresh_inl hF g.1 (some w1)) _ (some w2)) (nmem_if he ne))
        · simp only [if_neg g, avg_pure]; exact ih _ hmk hlen hF he
      · simp only [avg_pure]; exact ih _ hmk hlen hF he
    · by_cases g : l ∈ s.keys
      · simp only [if_pos g, Bool.false_eq_true, ↓reduceIte, if_neg (lt l g), PMF.map_comp, avg_map]
        have mks : ∀ q ∈ ({ s with seen := (l, ct) :: s.seen } : Book K L D).made,
            q.1 ∈ ({ s with seen := (l, ct) :: s.seen } : Book K L D).keys := hmk
        exact avg_tab_avg_le _ _ rfl _ _ (fun w _ => ih _ mks hlen (fresh_seen hF _) he)
          (fun _ w => ih _ mks hlen (fresh_seen (fresh_inl hF g (some w)) _) he)
      · simp only [if_neg g, avg_pure]; exact ih _ hmk hlen hF he
theorem slipFin_le (x : Dig) (c : List K.CT) : slipFin K x c ≤ 1 := avg_le_one _ fun _ => ind_le _
theorem slip_bound (v j : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) :
    val (world K a b (fun _ _ => false) false) (fun _ t => indB (decide ((v, j) ∈ t.2.2.2))) (B ()) (init K) ≤
      ENNReal.ofReal (slip K ((toSlip K L D a b v j).run B)) := by
  rw [slip_toSlip, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => slipFin_le _ _) _ _))]
  exact slip_zero (B ()) (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    List.not_mem_nil
end Rime.Estimates.Repair.Last
