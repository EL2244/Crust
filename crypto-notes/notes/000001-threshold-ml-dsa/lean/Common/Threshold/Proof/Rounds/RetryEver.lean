import Common.Threshold.Proof.Rounds.RetryMeans
/-! # From a win in some session to a win in the last one -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {M : Model S} {B : Cheaters S}

theorem ever_sure {win : ℕ → Goal S (List (Record S))} {s l l' c} (h : l' <:+ l) (w : Sure g (win s l' c)) : Sure g (ever win s l c) := by
  intro b hb
  rw [ever, fixed_map, PMF.mem_support_map_iff] at hb
  obtain ⟨ok, hok, rfl⟩ := hb
  obtain ⟨v, hv, q⟩ := forall₂_left (support_mapM g _ _ _ hok) ((List.mem_tails _ _).2 h)
  exact ⟨v, hv, w v q⟩
theorem ever_true {win : ℕ → Goal S (List (Record S))} {s l c} (h : True ∈ (fixed g (ever win s l c)).support) :
    ∃ l', l' <:+ l ∧ True ∈ (fixed g (win s l' c)).support := by
  rw [ever, fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨ok, hok, e⟩ := h
  obtain ⟨v, hv, t⟩ := of_eq_true e
  obtain ⟨l', hl, q⟩ := forall₂_right (support_mapM g _ _ _ hok) hv
  exact ⟨l', (List.mem_tails _ _).1 hl, eq_true t ▸ q⟩
theorem chance_le {p : Prog O RO Prop} {e : ℝ≥0∞} (h : True ∈ (fixed g p).support → 1 ≤ e) : fixed g p True ≤ e := by
  by_cases q : True ∈ (fixed g p).support
  · exact (PMF.coe_le_one _ _).trans (h q)
  · rw [PMF.mem_support_iff, not_not] at q; rw [q]; exact zero_le
theorem leaves_served {Q σ : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (H : (x : Q) → σ → Prog O RO (R x × σ)) (z : σ) : ∀ y ∈ (fixed g (p.serve H z)).support, P y.1 := by
  induction p generalizing z with
  | ret a => intro y hy; simp [Prog.serve] at hy; subst hy; exact h
  | draw q k ih =>
    intro y hy
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact ih b (h b) z y hb
  | ask x k ih =>
    intro y hy
    rw [Prog.serve, fixed_bind', PMF.mem_support_bind_iff] at hy
    obtain ⟨a, -, hy⟩ := hy
    exact ih _ (h _) _ y hy

/-- The second log adds only steps that note no key. -/
def Later (w w' : Log S) : Prop := w'.pub = w.pub ∧ ∃ es, w'.events = es ++ w.events ∧
  ∀ e ∈ es, ∃ i run x o n, e = .step i run x o n ∧ ∀ k, .key k ∉ n
/-- No step of the log noted a key. -/
def Unkeyed (w : Log S) : Prop := ∀ i run k, ¬ w.Noted i run (.key k)
theorem Unkeyed.later {w w' : Log S} (h : Unkeyed w) (l : Later w w') : Unkeyed w' := by
  obtain ⟨-, es, e, q⟩ := l
  rintro i run k ⟨x, o, n, a, b⟩
  rcases List.mem_append.1 (e ▸ a) with a | a
  · obtain ⟨_, _, _, _, _, e', q⟩ := q _ a
    cases e'; exact q k b
  · exact h i run k ⟨x, o, n, a, b⟩
theorem Later.refl (w : Log S) : Later w w := ⟨rfl, [], rfl, nofun⟩
theorem Later.trans {a b c : Log S} (h : Later a b) (h' : Later b c) : Later a c := by
  obtain ⟨p, es, e, q⟩ := h
  obtain ⟨p', es', e', q'⟩ := h'
  exact ⟨p'.trans p, es' ++ es, by rw [e', e, List.append_assoc], fun x hx => (List.mem_append.1 hx).elim (q' x) (q x)⟩
theorem Plays.later {s a b} (dealt : S.Dealt) (static : ∀ w i, ¬ M.corruptible w i) (h : Plays g K s M a b) : Later a.2.log b.2.log := by
  refine Plays.keeps (I := fun b => Later a.2.log b.2.log) (fun b d i m => i.trans ?_) h (.refl _)
  cases m with
  | foreign _ _ st | carry _ _ _ st | replay _ _ _ st =>
    refine ⟨st.pub, [_], st.events, fun e he => ⟨_, _, _, _, _, List.mem_singleton.1 he, ?_⟩⟩
    obtain ⟨-, -, k, -, q, z, hz, -⟩ := st
    exact leaves_served (dealt ..) _ _ _ hz
  | corrupt q => exact absurd q (static _ _)
  | ideal | refused => exact .refl _

theorem rest_ever_le (dealt : S.Dealt) (static : ∀ w i, ¬ M.corruptible w i) {win : ℕ → Goal S (List (Record S))}
    (back : ∀ l (c c' : Config S), Unkeyed c.log → Later c.log c'.log → True ∈ (fixed g (win B.name l c')).support → Sure g (win B.name l c))
    (n : ℕ) (m b u l) (c : Config S) (hk : Unkeyed c.log) :
    rest g K M B (fun l c => fixed g (ever win B.name l c) True) n m b u l c ≤
      ind (∃ c' : Config S, Later c.log c'.log ∧ ∃ l', l' <:+ l ∧ True ∈ (fixed g (win B.name l' c')).support) +
      ∑ j ∈ range n, rest g K M B (fun l c => fixed g (win B.name l c) True) (j + 1) m b u l c := by
  induction n generalizing m b u l c with
  | zero => exact (rest_zero ..).le.trans (chance_le fun h => by rw [ind_pos ⟨c, .refl _, ever_true h⟩]; exact le_self_add)
  | succ n ih =>
    rw [sum_range_succ', rest_succ (n := n), rest_succ (n := 0), sum_congr rfl fun j _ => rest_succ (n := j + 1) ..]
    rw [← mean_sum, ← mean_add, add_comm, ← mean_add_const]
    refine mean_mono _ fun y hy => ?_
    have l₁ := (plays_of_guarded _ _ _ y hy).later dealt static
    unfold expect
    rw [← mean_sum, ← mean_add, ← mean_add_const]
    have keep : Leads g K B.name M y.1.1.1 l (K.lead y.2.log.pub B.name y.1.1.1 m) (y.1.2, [], y.2)
        fun _ z => Later c.log z.2.2.log :=
      leads_inv (I := fun z => Later c.log z.2.2.log) (fun z _ _ _ _ h p => h.trans (p.later dealt static)) (fun _ _ h _ _ _ => h) _ _ l₁
    refine mean_mono _ fun x hx => ?_
    have l₂ : Later c.log x.2.log := (((runs_true _ y.1.1.2 _).and_leads keep).support x hx).1.2
    refine (ih _ _ _ _ _ (hk.later l₂)).trans ?_
    rw [add_comm, add_assoc]
    refine add_le_add_right ?_ _
    beta_reduce
    rw [rest_zero]
    unfold ind
    split_ifs with p q
    · exact le_add_self
    · obtain ⟨c', a, l', e, w⟩ := p
      rcases List.suffix_cons_iff.1 e with rfl | e
      · rw [fixed_true_of_support g (back _ _ _ (hk.later l₂) a w), add_zero]
      · exact absurd ⟨c', l₂.trans a, l', e, w⟩ q
    all_goals exact zero_le
theorem adv_ever_le (dealt : S.Dealt) (static : ∀ w i, ¬ M.corruptible w i) {win : ℕ → Goal S (List (Record S))}
    (back : ∀ l (c c' : Config S), Unkeyed c.log → Later c.log c'.log → True ∈ (fixed g (win B.name l c')).support → Sure g (win B.name l c))
    (nil : ∀ c, True ∉ (fixed g (win B.name [] c)).support) (C : Finset τ.Id) (n : ℕ) :
    K.adv B M (.fixed g) C n (ever win) ≤ ∑ j ∈ Icc 1 n, K.adv B M (.fixed g) C j win := by
  have fin : ∀ j, mean (fixed g S.setup) (fun r => rest g K M B (fun l c => fixed g (win B.name l c) True) j K.fresh
      (B.first (r.1, fun i => if i ∈ C then some (r.2.1 i) else none)) (fun _ => none) [] (start C r)) ≠ ⊤ :=
    fun j => mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _
  simp only [adv_rest]
  rw [← ENNReal.toReal_sum fun j _ => fin j, ← mean_sum]
  refine ENNReal.toReal_mono (by rw [mean_sum]; exact ENNReal.sum_ne_top.2 fun j _ => fin j) (mean_mono _ fun r _ => ?_)
  refine (rest_ever_le dealt static back _ _ _ _ _ _ fun i run k ⟨x, o, n, a, _⟩ => by simp at a).trans ?_
  rw [ind_neg fun ⟨c', _, l', e, w⟩ => nil c' (List.suffix_nil.1 e ▸ w), zero_add, ← Finset.Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right, add_comm 1, le_refl]
end Common.Threshold.Rounds
