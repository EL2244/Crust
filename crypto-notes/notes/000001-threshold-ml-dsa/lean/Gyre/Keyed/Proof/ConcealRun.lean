import Gyre.Keyed.Proof.ConcealHost
/-! # Shifting hidden keys: whole runs, and counts of guesses -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β ι Ω : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem card_key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  simp only [Key, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
/-- If each shift of a secret carries a chance into the chance that a run names the old secret, the chance is small. -/
theorem per_index [Fintype Ω] [Nonempty Ω] (e : Key → Ω ≃ Ω) (s : Ω → Key) (hs : ∀ d w, s (e d w) = s w + d) (P : Ω → PMF β)
    (Ev : Key → β → Prop) (f : Ω → ℝ≥0∞) (h : ∀ d w, f w ≤ mean (P (e d w)) fun r => ind (Ev (s w) r)) :
    2 ^ 256 * mean (unif Ω) f ≤ mean (unif Ω) fun w => mean (P w) fun r => ∑ a, ind (Ev a r) := by
  calc _ = ∑ _d : Key, mean (unif Ω) f := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_key]
    _ ≤ ∑ d : Key, mean (unif Ω) fun w => mean (P w) fun r => ind (Ev (s w - d) r) := Finset.sum_le_sum fun d _ => by
        rw [← mean_unif_equiv (e d) fun w => mean (P w) fun r => ind (Ev (s w - d) r)]
        exact mean_mono _ fun w _ => by simpa [hs] using h d w
    _ = _ := by
        rw [← mean_sum]
        refine mean_congr _ fun w _ => ?_
        rw [← mean_sum]
        exact mean_congr _ fun r _ => (Equiv.subLeft (s w)).sum_comp fun a => ind (Ev a r)
/-- Each entry of a list names one place and one key at most. -/
theorem count_le (tag : β → Option (ι × Key)) (L : List β) : ∑' i, ∑ a, ind (∃ e ∈ L, tag e = some (i, a)) ≤ L.length := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have one : ∑' i, ∑ a, ind (tag e = some (i, a)) ≤ 1 := by
      rcases tag e with _ | ⟨j, b⟩
      · simp
      · rw [tsum_eq_single j fun i h => by simp [h.symm], Finset.sum_eq_single b (fun a _ h => by simp [h.symm]) (by simp)]
        exact ind_le_one _
    calc _ ≤ ∑' i, (∑ a, ind (tag e = some (i, a)) + ∑ a, ind (∃ e ∈ L, tag e = some (i, a))) := ENNReal.tsum_le_tsum fun i => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun a _ => by rw [List.exists_mem_cons_iff]; exact ind_or_le ..
      _ ≤ 1 + L.length := by rw [ENNReal.tsum_add]; gcongr
      _ = _ := by simp [add_comm]
theorem mean_tsum (P : PMF β) (g : ι → β → ℝ≥0∞) : mean P (fun r => ∑' i, g i r) = ∑' i, mean P (g i) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem ind_exists_le (A : ι → Prop) : ind (∃ i, A i) ≤ ∑' i, ind (A i) := by
  by_cases h : ∃ i, A i
  · obtain ⟨i, hi⟩ := h
    exact (ind_le_one _).trans (le_trans (by exact (ind_pos hi).symm.le) (ENNReal.le_tsum i))
  · simp [ind_neg h]

theorem logged_step {x} {u : Run p π} {r} (h : r ∈ (logged z keys ω enc Γ H E x u).support) :
    (r.1, r.2.1) ∈ (hostAt z keys ω enc Γ H E 1 x u.1).support ∧ r.2.2 = u.1.1.note x u.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨hy, rfl⟩
theorem note_sub (m : Mem p π) (x L) : ∀ e ∈ L, e ∈ m.note x L := fun e h => by
  rcases x with x | x
  · simp only [Mem.note]; split <;> simp [h]
  · exact h
theorem note_new {m : Mem p π} {x L e} (h : e ∈ m.note x L) : e ∈ L ∨ ¬ m.Opens e.1 ∧ e.2 = m.First e.1 := by
  rcases x with x | x
  · simp only [Mem.note] at h
    split at h
    · exact .inl h
    · rcases List.mem_cons.1 h with rfl | h; exacts [.inr ⟨‹_›, rfl⟩, .inl h]
  · exact .inl h
theorem logged_length (𝒜 : Player p π α) {Q} (hQ : 𝒜.Calls Sum.isLeft Q) (u : Mem p π × Tab₂ p π) :
    ∀ r ∈ (lawWith (logged z keys ω enc Γ H E) 𝒜 (u, [])).support, r.2.2.length ≤ Q := fun r hr => by
  have := lawWith_grows (μ := fun u : Run p π => u.2.length) (k := 1) (o := Sum.isLeft) (fun x s r hr => by
    rw [(logged_step hr).2]
    rcases x with x | x
    · simp only [Mem.note]; split <;> simp
    · simp [Mem.note]) hQ.law _ r hr
  simpa using this
theorem dead_stays {m m' : Mem p π} (l : m.state.Later m'.state) (o : ∀ n ∈ m.opened, n ∈ m'.opened) (h : δ.Live m') : δ.Live m := by
  refine ⟨fun n j ⟨x, a, b, c⟩ => ?_, fun sid i j ⟨y, a, c⟩ => ?_⟩
  · obtain ⟨y, d, -, -, -, -, e⟩ := l n x a
    exact h.1 n j ⟨y, d, (e b).1 ▸ b, c.imp_right (o n)⟩
  · obtain ⟨y', d, e, -⟩ := l.dealer a
    exact h.2 sid i j ⟨y', d, c.imp_right fun k => e ▸ o _ k⟩
/-- A guess that counts is logged while the shift is still hidden, so the run on shifted keys logs it too. -/
theorem shift_run (inj : Injective enc) (ok : δ.Ok) (A : In p π × Prop → Prop)
    (B N : State p π → In p π → Prop) (hN : ∀ s s' x, s.Later s' → N s x → N s' x) (hB : ∀ s x, N s x → ¬ B s x)
    (frozen : ∀ (m : Mem p π) x, ¬ δ.Live m → ¬ m.Opens x → A (x, m.First x) → N m.state x)
    (𝒜 : Player p π α) {m : Mem p π} {T : Tab₂ p π} (L) (s : Sound z keys enc (m, back δ z T)) (h : δ.Live m) :
    mean (lawWith (logged z keys ω enc Γ H E) 𝒜 ((m, back δ z T), L)) (fun r => ind (∃ e ∈ r.2.2, A e ∧ B r.2.1.1.state e.1)) ≤
      mean (lawWith (logged (δ.seeds z) (δ.drawn keys) ω enc Γ H E) 𝒜 ((δ.mem m, T), L)) fun r => ind (∃ e ∈ r.2.2, A e) := by
  induction 𝒜 generalizing m T L with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono fun ⟨e, a, b, _⟩ => ⟨e, a, b⟩
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b L s h
  | ask x k ih =>
    simp only [lawWith, mean_bind, logged, mean_map, note_shift]
    refine (coupled_on (move_shift inj ok x s h) _ _ (fun _ => mean_ind_le_one ..) ?_).trans (le_of_eq (by rw [one_mul, add_zero]))
    rintro r r' ⟨c, hr⟩
    have s' := (sound_step inj 1 x s hr).1
    by_cases lv : δ.Live r.2.1
    · obtain ⟨r1, m1, T1⟩ := r
      obtain ⟨r1', m1', T1'⟩ := r'
      obtain ⟨e1, e2, e3⟩ := c.resolve_left fun h => h lv
      dsimp only at e1 e2 e3
      subst e1 e2 e3
      exact ih r1 _ s' lv
    · by_cases hA : ∃ e ∈ m.note x L, A e
      · refine (mean_ind_le_one ..).trans (le_mean _ fun y hy => (ind_pos ?_).symm.le)
        obtain ⟨e, a, b⟩ := hA
        exact ⟨e, lawWith_inv (Inv := fun u : Run p π => e ∈ u.2) (fun x u h r hr => (logged_step hr).2 ▸ note_sub _ _ _ e h) _ a y hy, b⟩
      · refine le_trans (le_of_eq ((mean_ind_eq_zero ..).2 fun y hy ⟨e, a, b, c⟩ => ?_)) zero_le
        have := lawWith_inv (Inv := fun u : Run p π => Sound z keys enc u.1 ∧ ¬ δ.Live u.1.1 ∧ ∀ e ∈ u.2, A e → N u.1.1.state e.1)
          (fun x u ⟨a, b, c⟩ r hr => by
            obtain ⟨d, e⟩ := logged_step hr
            obtain ⟨f1, f2, f3, -⟩ := sound_step inj 1 x a d
            refine ⟨f1, mt (dead_stays f2 f3) b, fun y hy hA => hN _ _ _ f2 ?_⟩
            rcases note_new (e ▸ hy) with h | ⟨h, h'⟩
            · exact c y h hA
            · exact frozen _ _ b h (h' ▸ hA)) _ (s := (r.2, m.note x L)) ⟨s', lv, fun e h a => (hA ⟨e, h, a⟩).elim⟩ y hy
        exact hB _ _ (this.2.2 e a b) c

/-! ## Public entries at honest places are logged -/
def Harmless (z : Seeds p.N π) (keys : ℕ → Party p → Key) (T : Tab₂ p π) : In p π → Prop
  | .pad k sid _ _ _ i l => i ≠ l → ∀ a ∈ drawn keys sid i l, ∀ b ∈ drawn keys sid l i, ∃ u v : Key,
      T (.inr (.half a sid i l)) = some u ∧ T (.inr (.half b sid l i)) = some v ∧ k ≠ u + v
  | .tag k sid i l _ => ∀ a ∈ drawn keys sid i l, ∃ u : Key, T (.inr (.tagKey a sid i l)) = some u ∧ k ≠ u
  | x => ¬ Private z keys T x
def Within (z : Seeds p.N π) (keys : ℕ → Party p → Key) (L : Log p π) (T : Tab₂ p π) : Prop :=
  ∀ x, T (.inl x) ≠ none → (∃ b, (x, b) ∈ L) ∨ Harmless z keys T x
theorem Harmless.grow {T T' : Tab₂ p π} (g : ∀ w v, T w = some v → T' w = some v) {x} (h : Harmless z keys T x) : Harmless z keys T' x := by
  cases x <;> try exact h
  · exact fun a ha => let ⟨u, c, e⟩ := h a ha; ⟨u, g _ _ c, e⟩
  exact fun n a ha b hb => let ⟨u, v, c, d, e⟩ := h n a ha b hb; ⟨u, v, g _ _ c, g _ _ d, e⟩
theorem within_call {L T} (h : Within z keys L T) (y) (ok : ∀ x, y = .inl x → (∃ b, (x, b) ∈ L) ∨ Harmless z keys T x) :
    ∀ r ∈ (ro law₂ y T).support, Within z keys L r.2 := fun r hr x hx => by
  have g := fun w v => table_grows (call y) (T := T) (y := r) (by rwa [lawWith_call]) (w := w) (v := v)
  by_cases e : y = .inl x
  · exact (ok x e).imp_right (.grow g)
  · refine (h x ?_).imp_right (.grow g)
    rw [(mem_ro _ hr).1] at hx
    simpa [Ne.symm e] using hx
theorem within_look {L T} (h : Within z keys L T) (b : Prop) (m : Mem p π) (x) (hx : b ∨ m.Opens x ∨ ∃ c, (x, c) ∈ L) :
    ∀ r ∈ (lawWith (ro law₂) (look 1 z keys b m x) T).support, Within z keys L r.2 := by
  have pb {T} (h : Within z keys L T) (k : (∃ b, (x, b) ∈ L) ∨ Harmless z keys T x) :
      ∀ r ∈ (lawWith (ro law₂) (pub x) T).support, Within z keys L r.2 := by
    rw [pub, lawWith_call]; exact within_call h _ fun _ e => Sum.inl.inj e ▸ k
  have pv {T} (h : Within z keys L T) (x) : ∀ r ∈ (lawWith (ro law₂) (priv x) T).support, Within z keys L r.2 := by
    rw [priv, lawWith_call]; exact within_call h (.inr x) fun _ e => nomatch e
  cases x with
  | deal => exact pb h (.inr id)
  | coin => exact pb h (.inr id)
  | pad k sid V G v i l =>
    simp only [look]
    split
    · exact pb h (.inr fun n => (n ‹_›).elim)
    split
    · next a c ha hc =>
      split
      · intro r hr
        obtain ⟨y1, a1, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨y2, a2, hr⟩ := mem_lawWith_seq.1 hr
        have w2 := pv (pv h _ y1 a1) _ y2 a2
        split at hr
        · exact pv w2 _ r hr
        · refine pb w2 (.inr fun _ a' ha' c' hc' => ?_) r hr
          obtain rfl : a = a' := by simpa [ha] using ha'
          obtain rfl : c = c' := by simpa [hc] using hc'
          have e2 := (mem_ro _ (by rwa [priv, lawWith_call] at a2)).1
          exact ⟨y1.1, y2.1, table_grows _ a2 (by simp [(mem_ro _ (by rwa [priv, lawWith_call] at a1)).1]), by simp [e2], ‹_›⟩
      · next hn =>
        refine pb h (.inl ?_)
        simp only [Mem.Opens] at hx
        tauto
    · next hn => exact pb h (.inr fun _ a ha c hc => (hn a c ha hc).elim)
  | tag k sid i l y =>
    simp only [look]
    split
    · next a ha =>
      split
      · intro r hr
        obtain ⟨y1, a1, hr⟩ := mem_lawWith_seq.1 hr
        have w1 := pv h _ y1 a1
        split at hr
        · exact pv w1 (.tag 0 sid i l y) r hr
        · refine pb w1 (.inr fun a' ha' => ?_) r hr
          obtain rfl : a = a' := by simpa [ha] using ha'
          exact ⟨y1.1, by simp [(mem_ro _ (by rwa [priv, lawWith_call] at a1)).1], ‹_›⟩
      · next hn =>
        refine pb h (.inl ?_)
        simp only [Mem.Opens] at hx
        tauto
    · next hn => exact pb h (.inr fun a ha => by simp [hn] at ha)
  | mask | kappa | stream | half | tagKey =>
    simp only [look, show (1 : Stage) ≠ 3 by decide, show (1 : Stage) ≠ 0 by decide, if_false, id_map]
    split
    · exact pv h _
    · refine pb h ?_
      simp only [Harmless, Private, Mem.Opens] at *
      tauto
theorem within_inside {L T} (h : Within z keys L T) (m) (c : Code p π α) :
    ∀ r ∈ (lawWith (ro law₂) (inside 1 z keys m c) T).support, Within z keys L r.2 := by
  refine lawWith_serve_inv (Inv := fun _ T => Within z keys L T) (fun x b T h r hr => ?_) c h
  rcases x with x | x
  · dsimp only at hr
    rw [service_shut, lawWith_closed] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
    exact within_look h True m x (.inl trivial) w hw
theorem within_step (x) (u : Run p π) (h : Within z keys u.2 u.1.2) : ∀ r ∈ (logged z keys ω enc Γ H E x u).support,
    Within z keys r.2.2 r.2.1.2 := fun r hr => by
  obtain ⟨a, b⟩ := logged_step hr
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 a
  have h' : Within z keys r.2.2 u.1.2 := fun w hw => (h w hw).imp_left fun ⟨c, d⟩ => ⟨c, b ▸ note_sub _ _ _ _ d⟩
  rw [show r.2.1.2 = y.2 from (congrArg (·.2.2) e).symm]
  rcases x with x | mv
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    refine within_look h' False _ x (.inr ((Classical.em _).imp_right fun o => ⟨u.1.1.First x, ?_⟩)) w hw
    simp [b, Mem.note, o]
  rcases kind_cases mv u.1.1.state with hk | ⟨n, M, e, a, b, x, rfl, hx⟩
  · rw [host_plain 1 _ hk] at hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact within_inside h' _ _ w hw
  · simp only [host, Move.proc, hx, dealAt_eq] at hy
    obtain ⟨co, hc, hy⟩ := mem_lawWith_seq.1 hy
    rw [(mem_lawWith_sample.1 hc).2] at hy
    obtain ⟨⟨⟨o, bk⟩, T⟩, h1, hy⟩ := mem_lawWith_seq.1 hy
    have w1 := within_inside h' _ _ _ h1
    rcases o with _ | l
    · cases mem_lawWith_pure.1 hy; exact w1
    · obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
      cases mem_lawWith_pure.1 hy
      rw [(mem_lawWith_sample.1 hv).2] at hw
      exact within_inside w1 _ _ w hw
end Gyre.Keyed
