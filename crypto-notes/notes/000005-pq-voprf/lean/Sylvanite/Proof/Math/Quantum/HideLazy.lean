import Sylvanite.Proof.Math.Quantum.HideHop
/-! The ideal game does not depend on the entries that it has not revealed. -/
open ENNReal
namespace Sylvanite.Quantum.Hide
open Hidden (fill show_ Cons)
open Privacy (Pr_mono Pr_or)

section Kit
variable {B : Type} [Fintype B] {α β γ X σ : Type} {RX : X → Type}

omit [Fintype B] in
theorem ex_wp (p : PMF γ) (m : KProg B α) (f : γ → α → Vec B → ℝ≥0∞) (ψ) :
    (Ex p fun g => wp m (f g) ψ) = wp m (fun a φ => Ex p fun g => f g a φ) ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k ih =>
    simp only [wp, ← ih]
    simp only [Ex, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  | sample q k ih =>
    simp only [wp, ← ih]
    exact Hidden.ex_comm p q _

omit [Fintype B] in
theorem wp_cmul (c : ℝ≥0∞) (m : KProg B α) (f : α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => c * f a φ) ψ = c * wp m f ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k ih => simp only [wp, ih, Finset.mul_sum]
  | sample q k ih => simp only [wp, ih, ← ENNReal.tsum_mul_left, mul_left_comm]

omit [Fintype B] in
theorem always_all (m : KProg B α) {P : α → Vec B → Prop} (h : ∀ a φ, P a φ) (ψ) :
    Always m P ψ := by
  induction m generalizing ψ with
  | pure a => exact h _ _
  | query i k ih => exact fun j => ih j _
  | sample q k ih => exact fun b _ => ih b _

omit [Fintype B] in
theorem always_map' (m : KProg B α) (g : α → β) {P : β → Vec B → Prop} {ψ}
    (h : Always m (fun a => P (g a)) ψ) : Always (g <$> m) P ψ := by
  induction m generalizing ψ with
  | pure a => exact h
  | query i k ih => exact fun j => ih j (h j)
  | sample q k ih => exact fun b hb => ih b (h b hb)

omit [Fintype B] in
theorem always_imp {m : KProg B α} {P P' : α → Vec B → Prop} (h : ∀ a φ, P a φ → P' a φ) {ψ}
    (hm : Always m P ψ) : Always m P' ψ := by
  induction m generalizing ψ with
  | pure a => exact h _ _ hm
  | query i k ih => exact fun j => ih j (hm j)
  | sample q k ih => exact fun b hb => ih b (hm b hb)

omit [Fintype B] in
theorem wp_mono_all (m : KProg B α) {f g : α → Vec B → ℝ≥0∞} (h : ∀ a φ, f a φ ≤ g a φ) (ψ) :
    wp m f ψ ≤ wp m g ψ := wp_mono_always (always_all m h ψ)

theorem wp_cnsq_le {m : KProg B α} (h : Sub m) (c : ℝ≥0∞) (ψ) :
    wp m (fun _ φ => c * nsq φ) ψ ≤ c * nsq ψ := by
  rw [wp_cmul]; gcongr; exact wp_nsq_le h ψ

/-- A potential that each call `x` raises by at most `w x * a * nsq ψ` rises by at most `n * a * nsq ψ` at cost `n`. -/
theorem wp_pot_le {h : ∀ x, σ → KProg B (RX x × σ)} (hh : ∀ x s, Sub (h x s)) (w : X → ℕ)
    (a : ℝ≥0∞) (Φ : σ → Vec B → ℝ≥0∞)
    (step : ∀ x s ψ, wp (h x s) (fun o => Φ o.2) ψ ≤ Φ s ψ + w x * a * nsq ψ)
    {c : Comp X RX α} {n : ℕ} (hc : c.Cost w n) (s ψ) :
    wp (c.sim h s) (fun o => Φ o.2) ψ ≤ Φ s ψ + n * a * nsq ψ := by
  induction hc generalizing s ψ with
  | pure a n => exact le_self_add
  | query x k n _ ih =>
    rw [Comp.sim_query, wp_bind]
    refine (wp_mono_all _ (fun (o : RX x × σ) φ => ih o.1 o.2 φ) ψ).trans ?_
    rw [wp_add]
    refine (add_le_add (step x s ψ) (wp_cnsq_le (hh x s) _ ψ)).trans (le_of_eq ?_)
    push_cast; ring
  | sample p k n _ ih => exact ex_le_of_le p fun b _ => ih b s ψ

end Kit

variable {Q : Type} {R : Q → Type} {J : Type} {N : J → Type} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (N j)] [∀ j, Nonempty (N j)] {G : Hide R N}

theorem ex_reveal (ρ : Hidden.Part N) (A : Set J) (F : Hidden.Part N → (∀ j, N j) → ℝ≥0∞) :
    (Ex (PMF.uniformOfFintype _) fun ω => F (show_ ρ (fill ρ ω) A) (fill ρ ω)) =
      Ex (lazy ρ A) fun ρ' => Ex (PMF.uniformOfFintype _) fun ω => F ρ' (fill ρ' ω) := by
  classical
  have e1 : ∀ v ω : ∀ j, N j, fill ρ (fun j => if j ∈ A then v j else ω j)
      = fill (show_ ρ (fill ρ v) A) ω := fun v ω => by
    funext j; by_cases hj : j ∈ A <;> simp [fill, show_, hj]
  have e2 : ∀ v ω : ∀ j, N j, show_ ρ (fill (show_ ρ (fill ρ v) A) ω) A
      = show_ ρ (fill ρ v) A := fun v ω => by
    funext j; by_cases hj : j ∈ A <;> simp [fill, show_, hj]
  rw [lazy, ex_map, Hidden.ex_piecewise A]
  simp only [e1, e2]

@[simp] theorem St.bet_ρ (s : G.St) (φ) : (s.bet φ).ρ = s.ρ := by unfold St.bet; split <;> rfl
@[simp] theorem St.bet_ent (s : G.St) (φ) : (s.bet φ).ent = s.ent := by unfold St.bet; split <;> rfl

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {α : Type}

theorem step_lazy (x : Op R M ⊕ G.X) (s : G.St × Log Q R)
    (F : (∀ j, N j) → SumR OpR G.XR x × G.St × Log Q R → Vec (Bas R M) → ℝ≥0∞) (ψ) :
    (Ex (PMF.uniformOfFintype _) fun ω => wp (idealK (eager (fill s.1.ρ ω)) x s) (F (fill s.1.ρ ω)) ψ) =
      wp (idealK lazy x s) (fun o φ => Ex (PMF.uniformOfFintype _) fun ω => F (fill o.2.1.ρ ω) o φ) ψ := by
  rcases x with (I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)
  · exact ex_wp _ (idealK lazy (.inl (.act I)) s) (fun ω => F (fill s.1.ρ ω)) ψ
  · simp only [idealK, wp_map]; exact ex_wp _ _ _ ψ
  · simp only [idealK, wp_map]; exact ex_wp _ _ _ ψ
  · simp only [idealK, wp_map, wp_coin, eager, ex_pure]
    exact ex_reveal s.1.ρ A fun ρ ω => F ω (ρ, { s.1 with ρ := ρ }, s.2) ψ
  · by_cases h : (s.1.ent k).isSome
    · simp only [idealK, if_pos h]; rfl
    · simp only [idealK, if_neg h, wp_map]; exact ex_wp _ _ _ ψ
  · show (Ex _ fun ω => F _ _ ψ) = Ex _ fun ω => F (fill (s.1.bet φ).ρ ω) _ ψ
    rw [St.bet_ρ]

theorem wp_lazy (c : Prog R M G.X G.XR α) (s : G.St × Log Q R)
    (f : (∀ j, N j) → α × G.St × Log Q R → Vec (Bas R M) → ℝ≥0∞) (ψ) :
    (Ex (PMF.uniformOfFintype _) fun ω => wp (c.sim (idealK (eager (fill s.1.ρ ω))) s) (f (fill s.1.ρ ω)) ψ) =
      wp (c.sim (idealK lazy) s)
        (fun o φ => Ex (PMF.uniformOfFintype _) fun ω => f (fill o.2.1.ρ ω) o φ) ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | query x k ih =>
    simp only [Comp.sim_query, wp_bind, ← ih]
    exact step_lazy x s (fun ω o φ => wp ((k o.1).sim (idealK (eager ω)) o.2) (f ω) φ) ψ
  | sample p k ih =>
    simp only [Comp.sim_sample, wp, ← ih]
    exact Hidden.ex_comm _ p _

theorem tot_lazy (c : Prog R M G.X G.XR α) (s : G.St × Log Q R)
    (e : (∀ j, N j) → Op R M ⊕ G.X → G.St × Log Q R → Vec (Bas R M) → ℝ≥0∞) (ψ) :
    (Ex (PMF.uniformOfFintype _) fun ω => tot (idealK (eager (fill s.1.ρ ω))) (e (fill s.1.ρ ω)) c s ψ) =
      tot (idealK lazy)
        (fun x s φ => Ex (PMF.uniformOfFintype _) fun ω => e (fill s.1.ρ ω) x s φ) c s ψ := by
  induction c generalizing s ψ with
  | pure a => exact ex_const _ 0
  | query x k ih =>
    simp only [tot, ex_add, ← ih]
    congr 1
    exact step_lazy x s (fun ω o φ => tot (idealK (eager ω)) (e ω) (k o.1) o.2 φ) ψ
  | sample p k ih =>
    simp only [tot, ← ih]
    exact Hidden.ex_comm _ p _

theorem ok_step (x : Op R M ⊕ G.X) {s : G.St × Log Q R} (hs : G.Ok s.1.ρ) (ψ : Vec (Bas R M)) :
    Always (idealK lazy x s) (fun o _ => G.Ok o.2.1.ρ) ψ := by
  rcases x with (I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)
  · exact fun _ => hs
  · exact always_map' _ _ (always_all _ (fun _ _ => hs) _)
  · exact always_map' _ _ (always_all _ (fun _ _ => hs) _)
  · refine always_map' _ _ fun ρ hρ => ?_
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hρ
    exact hA _ _ hs
  · by_cases h : (s.1.ent k).isSome
    · simp only [idealK, if_pos h]; exact hs
    · simp only [idealK, if_neg h]; exact always_map' _ _ (always_all _ (fun _ _ => hs) _)
  · show G.Ok (s.1.bet φ).ρ
    rwa [St.bet_ρ]

theorem ex_proj {B γ : Type} [Fintype B] (p : PMF γ) {P : γ → B → Prop} {a : B → ℝ≥0∞}
    (h : ∀ b, Pr p (P · b) ≤ a b) (ψ : Vec B) :
    (Ex p fun g => nsq (proj (P g) ψ)) ≤ ∑ b, a b * ‖ψ b‖ₑ ^ 2 := by
  classical
  have e : ∀ g, nsq (proj (P g) ψ) = ∑ b, (if P g b then 1 else 0) * ‖ψ b‖ₑ ^ 2 := fun g =>
    Finset.sum_congr rfl fun b _ => by by_cases hb : P g b <;> simp [proj, hb]
  simp only [e, Ex, Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun b _ => ?_
  refine (ex_mul_const p (fun g => if P g b then 1 else 0) _).le.trans ?_
  gcongr
  exact le_of_eq_of_le (by rw [pr_eq_ex]) (h b)

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem pr_pending {s : G.St} (hs : G.Ok s.ρ) (q : Q) :
    Pr (PMF.uniformOfFintype _) (fun ω => s.Pending (fill s.ρ ω) q) ≤ if (G.key q).isSome then G.p else 0 := by
  by_cases h : ∃ ω, s.Pending (fill s.ρ ω) q
  · obtain ⟨ω₀, k, e, he, hk, hq⟩ := h
    have hk' : G.key q = some k := hq ▸ e.key _
    rw [hk', Option.isSome_some, if_pos rfl]
    refine le_trans (Pr_mono _ ?_) ((e.dich _ hs).resolve_left hk q)
    rintro ω - ⟨k', e', he', -, hq'⟩
    obtain rfl : k' = k := Option.some.inj ((e'.key _).symm.trans (hq' ▸ hk'))
    obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
    exact hq'
  · rw [pr_eq_zero fun ω _ hω => h ⟨ω, hω⟩]; exact zero_le

variable {c : Prog R M G.X G.XR α} {s : G.St} {L : Log Q R} {T b : ℕ}

theorem pend_le (hs : G.Ok s.ρ) (hT : c.Cost (weight 1 G.wAsk) T) (ψ) :
    (Ex (PMF.uniformOfFintype _) fun ω => tot (idealK (eager (fill s.ρ ω))) (pend (fill s.ρ ω)) c (s, L) ψ) ≤
      T * G.p * nsq ψ := by
  classical
  rw [tot_lazy c (s, L) pend]
  refine (tot_le (idealK_sub lazy) (fun s _ => G.Ok s.1.ρ) _ G.p _ (fun _ _ => 0)
    (fun x s ψ hs => ⟨ok_step x hs ψ, ?_⟩) hT hs).trans (by simp)
  have z := wp_cmul 0 (idealK lazy x s) (fun _ _ => 0) ψ
  simp only [zero_mul] at z
  rw [z, add_zero, zero_add]
  rcases x with (I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)
  any_goals exact (ex_const _ 0).le.trans zero_le
  · refine (ex_proj _ (a := fun _ => G.p) (fun b => ?_) ψ).trans
      (by simp [weight, nsq, Finset.mul_sum])
    cases h : q.at' b.1 with
    | none => rw [pr_eq_zero (by simp)]; exact zero_le
    | some c =>
      refine le_trans (Pr_mono _ ?_) ((pr_pending hs c).trans (by split <;> simp))
      rintro ω - ⟨c', e, h⟩; cases e; exact h
  · have e : ∀ ω, pend ω (.inr (.ask q) : Op R M ⊕ G.X) s ψ =
        (if s.1.Pending ω q then 1 else 0) * nsq ψ := fun ω => by simp [pend]
    simp only [e, ex_mul_const]
    gcongr
    refine le_of_eq_of_le (by rw [pr_eq_ex]) ((pr_pending hs q).trans ?_)
    simp only [weight, wAsk]; split <;> simp

section Size
omit [Fintype J] [DecidableEq J] [∀ j, Fintype (N j)] [∀ j, Nonempty (N j)]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem size_append {rel : Q → Prop} {T : Log Q R} (h : ∀ e ∈ T, ¬ rel e.1) (L) (db : Db R M) :
    size rel (T ++ L) db = size rel L db := by
  classical
  unfold size
  rw [List.filter_append, List.filter_eq_nil_iff.2 (by simpa using h),
    List.nil_append]
  congr 2
  refine Finset.filter_congr fun x _ => and_congr_right fun hx => ?_
  have : (T ++ L).get x.1 = L.get x.1 := by
    induction T with
    | nil => rfl
    | cons e T ih =>
      obtain ⟨q, r⟩ := e
      have hne : x.1 ≠ q := fun e' => h ⟨q, r⟩ (by simp) (e' ▸ hx)
      rw [List.cons_append, Log.get_cons_ne hne]
      exact ih fun e he => h e (by simp [he])
  rw [this]

theorem size_add_le {r r₁ r₂ : Q → Prop} (h₁ : ∀ q, r₁ q → r q) (h₂ : ∀ q, r₂ q → r q)
    (hd : ∀ q, r₁ q → ¬ r₂ q) (L : Log Q R) (db : Db R M) :
    size r₁ L db + size r₂ L db ≤ size r L db := by
  classical
  unfold size
  rw [add_add_add_comm]
  refine add_le_add ?_ ?_
  · induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.filter_cons]
      by_cases a : r₁ e.1
      · simp [a, hd _ a, h₁ _ a]; omega
      · by_cases b : r₂ e.1
        · simp [a, b, h₂ _ b]; omega
        · simp only [a, b, decide_false, Bool.false_eq_true, if_false]
          split
          · rw [List.length_cons]; omega
          · exact ih
  · rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ a b => hd _ a.1 b.1)]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.elim (fun a => ⟨h₁ _ a.1, a.2⟩) fun a => ⟨h₂ _ a.1, a.2⟩

/-- The known inputs in `rel`, listed. -/
theorem exists_known (rel : Q → Prop) (L : Log Q R) (db : Db R M) :
    ∃ l : List Q, l.length = size rel L db ∧ ∀ q, rel q → view L db q ≠ none → q ∈ l := by
  classical
  refine ⟨(L.filter fun e => rel e.1).map (·.1) ++ (Finset.univ.filter fun x : M.D =>
    rel x ∧ L.get x = none ∧ db x ≠ none).toList.map (·.1), ?_, fun q hq hv => ?_⟩
  · simp only [size, List.length_append, List.length_map, Finset.length_toList]
  · cases h : L.get q with
    | some r =>
      exact List.mem_append_left _ (List.mem_map.2 ⟨⟨q, r⟩,
        List.mem_filter.2 ⟨List.of_mem_dlookup h, by simpa⟩, rfl⟩)
    | none =>
      simp only [view, h, Option.none_or] at hv
      split at hv
      · rename_i hD
        exact List.mem_append_right _ (List.mem_map.2 ⟨⟨q, hD⟩, by simp [hq, h, hv], rfl⟩)
      · exact absurd rfl hv
end Size

omit [∀ q, Nonempty (R q)] in
theorem pot_append {rel : Q → Prop} {T : Log Q R} (h : ∀ e ∈ T, ¬ rel e.1) (L)
    (ψ : Vec (Bas R M)) : pot rel (T ++ L) ψ = pot rel L ψ := by
  simp only [pot, size_append h]

omit [∀ q, Nonempty (R q)] in
theorem pot_add_le {r r₁ r₂ : Q → Prop} (h₁ : ∀ q, r₁ q → r q) (h₂ : ∀ q, r₂ q → r q)
    (hd : ∀ q, r₁ q → ¬ r₂ q) (L : Log Q R) (ψ : Vec (Bas R M)) :
    pot r₁ L ψ + pot r₂ L ψ ≤ pot r L ψ := by
  simp only [pot, ← Finset.sum_add_distrib, ← add_mul, ← Nat.cast_add]
  exact Finset.sum_le_sum fun b _ => by gcongr; exact size_add_le h₁ h₂ hd L _

theorem cread_log (q : Q) (L : Log Q R) (ψ : Vec (Bas R M)) :
    Always (cread q L) (fun o _ => o.2 = L ∨ o.2 = [⟨q, o.1⟩] ++ L) ψ := by
  unfold cread
  split
  · exact .inl rfl
  · exact always_map' _ _ (always_all _ (fun _ _ => .inr rfl) _)

/-- Inputs whose key has no entry yet. -/
def St.free (s : G.St) (q : Q) : Prop := ∃ k, G.key q = some k ∧ s.ent k = none

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem shown_not_free (s : G.St) : ∀ e ∈ s.shown, ¬ s.free e.1 := by
  rintro e he ⟨k, hk, hn⟩
  obtain ⟨k', -, h⟩ := List.mem_filterMap.1 he
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
    obtain rfl : k' = k := Option.some.inj ((e'.key _).symm.trans hk)
    simp [hn] at he'
  · cases h

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem free_put (s : G.St) {k} (e : G.Ent k) :
    (s.put e).free = fun q => s.free q ∧ G.key q ≠ some k := by
  funext q
  refine propext ⟨fun ⟨k', a, b⟩ => ?_, fun ⟨⟨k', a, b⟩, c⟩ => ⟨k', a, ?_⟩⟩
  · by_cases h : k' = k
    · subst h; simp [St.put] at b
    · exact ⟨⟨k', a, by simpa [St.put, Function.update_of_ne h] using b⟩, by simp [a, h]⟩
  · have h : k' ≠ k := fun h => c (h ▸ a)
    simpa [St.put, Function.update_of_ne h] using b

theorem hit_step (x : Op R M ⊕ G.X) (s : G.St × Log Q R) (ψ : Vec (Bas R M)) :
    (Ex (PMF.uniformOfFintype _) fun ω => hit (fill s.1.ρ ω) x s ψ) +
      wp (idealK lazy x s) (fun o φ => G.p * pot o.2.1.free o.2.2 φ) ψ ≤
      G.p * pot s.1.free s.2 ψ + weight 1 G.wAsk x * G.p * nsq ψ := by
  classical
  rw [wp_cmul, mul_comm (_ : ℝ≥0∞) G.p, mul_assoc, ← mul_add]
  have z : ∀ {a b : ℝ≥0∞}, a ≤ b → (Ex (PMF.uniformOfFintype (∀ j, N j)) fun _ => 0) + G.p * a
      ≤ G.p * b := fun h => by rw [ex_const, zero_add]; gcongr
  rcases x with (I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)
  · exact z (co_pot s.1.free (.inl (.act I)) s.2 ψ)
  · refine z ?_
    have := co_pot s.1.free (.inl (.query q)) (s.1.shown ++ s.2) ψ
    simp only [co, wp_map, wp_apply, pot_append (shown_not_free s.1)] at this
    simp only [idealK, wp_map, wp_apply]
    exact this
  · refine z ?_
    simp only [idealK, wp_map, readT]
    split
    · exact le_self_add
    · refine (co_pot s.1.free (.inr (.ask q)) s.2 ψ).trans ?_
      gcongr
      simp only [wq, weight, wAsk]
      split
      · rename_i h; obtain ⟨k, h, -⟩ := h; simp [h]
      · exact zero_le
  · refine z ?_
    simp only [idealK, wp_map, wp_coin]
    exact (ex_const (lazy s.1.ρ A) (pot s.1.free s.2 ψ)).le.trans le_self_add
  · by_cases h : (s.1.ent k).isSome
    · have hn : s.1.ent k ≠ none := fun a => by simp [a] at h
      simp only [idealK, hit, if_pos h, hn, false_and, if_false]
      exact z le_self_add
    have hn : s.1.ent k = none := by simpa using h
    have hadd := pot_add_le (M := M) (r := s.1.free) (r₁ := fun q => G.key q = some k)
      (r₂ := fun q => s.1.free q ∧ G.key q ≠ some k) (fun q a => ⟨k, a, hn⟩) (fun _ a => a.1)
      (fun _ a b => b.2 a) s.2
    simp only [idealK, hit, if_neg h, wp_map, free_put]
    by_cases hp : G.Spread s.1.ρ x.pt
    · simp only [hn, hp, and_self, if_true, wp_coin, ex_const]
      refine le_trans ?_ (mul_le_mul_right ((hadd ψ).trans le_self_add) _)
      rw [mul_add]
      gcongr
      refine (ex_proj _ (a := fun b => size (fun q => G.key q = some k) s.2 b.2 * G.p)
        (fun b => ?_) ψ).trans (by simp only [pot, Finset.mul_sum]; exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring))
      obtain ⟨l, hl, hm⟩ := exists_known (fun q => G.key q = some k) s.2 b.2
      rw [← hl]
      exact le_trans (Pr_mono _ fun ω _ hω => ⟨_, hm _ (x.key _) hω, rfl⟩)
        (Hidden.Valid.list l fun q _ => hp q)
    · simp only [hp, and_false, if_false, wp_map]
      refine z ?_
      have := co_pot (fun q => s.1.free q ∧ G.key q ≠ some k)
        (.inr (.ask (x.pt (fill s.1.ρ (Classical.arbitrary _))))) s.2 ψ
      simp only [wq, weight, x.key, ne_eq, not_true, and_false, if_false, Nat.cast_zero, zero_mul,
        add_zero] at this
      refine le_trans (wp_mono_always ?_) (this.trans ((le_add_self.trans (hadd ψ)).trans le_self_add))
      refine always_imp (fun o φ ho => ?_) (cread_log _ _ ψ)
      rcases ho with ho | ho <;> rw [ho]
      rw [pot_append (by simp [x.key])]
  · refine z ?_
    show pot (s.1.bet φ).free s.2 ψ ≤ _
    have : (s.1.bet φ).free = s.1.free := by funext q; simp [St.free]
    rw [this]; exact le_self_add

theorem hit_le (hs : G.Ok s.ρ) (hL : ∀ e ∈ L, ∀ k, G.key e.1 = some k → (s.ent k).isSome)
    (hT : c.Cost (weight 1 G.wAsk) T) :
    (Ex (PMF.uniformOfFintype _) fun ω =>
      tot (idealK (eager (fill s.ρ ω))) (hit (fill s.ρ ω)) c (s, L) (start R M)) ≤ T * G.p := by
  classical
  rw [tot_lazy c (s, L) hit]
  refine (tot_le (idealK_sub lazy) (fun s _ => G.Ok s.1.ρ) _ G.p _
    (fun s φ => G.p * pot s.1.free s.2 φ)
    (fun x s ψ hs => ⟨ok_step x hs ψ, hit_step x s ψ⟩) hT hs).trans (le_of_eq ?_)
  have : pot s.free L (start R M) = 0 := by
    rw [← List.append_nil L, pot_append fun e he ⟨k, a, b⟩ => by simpa [b] using hL e he k a]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : b.2 = fun _ => none
    · simp [size, h]
    · simp [start, h]
  simp [this, nsq_start]

open Classical in
theorem bets_le (h0 : s.bets = []) (hb : c.Cost (weight 0 G.wBet) b) (ψ) :
    wp (c.sim (idealK lazy) (s, L))
      (out fun o => Ex (PMF.uniformOfFintype _) fun ω => if o.2.1.won (fill o.2.1.ρ ω) then 1 else 0) ψ ≤
      b * G.β * nsq ψ := by
  let P : G.St → ℝ≥0∞ := fun s => Ex (PMF.uniformOfFintype _) fun ω => if s.won (fill s.ρ ω) then 1 else 0
  refine (wp_pot_le (idealK_sub lazy) _ G.β (fun s φ => P s.1 * nsq φ) (fun x s ψ => ?_) hb
    (s, L) ψ).trans (le_of_eq (by simp [P, St.won, h0, ex_const]))
  have keep : Always (idealK lazy x s) (fun o _ => P o.2.1 = P s.1) ψ →
      wp (idealK lazy x s) (fun o φ => P o.2.1 * nsq φ) ψ ≤
        P s.1 * nsq ψ + weight 0 G.wBet x * G.β * nsq ψ := fun h => by
    refine le_trans (wp_mono_always ?_) ((wp_cnsq_le (idealK_sub lazy x s) _ ψ).trans le_self_add)
    exact always_imp (fun o φ ho => by rw [ho]) h
  rcases x with (I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)
  · exact keep fun _ => rfl
  · exact keep (always_map' _ _ (always_all _ (fun _ _ => rfl) _))
  · exact keep (always_map' _ _ (always_all _ (fun _ _ => rfl) _))
  · simp only [idealK, wp_map, wp_coin, ex_mul_const]
    refine le_trans (le_of_eq ?_) le_self_add
    congr 1
    exact (ex_reveal s.1.ρ A fun _ ω => if s.1.won ω then 1 else 0).symm
  · refine keep ?_
    by_cases h : (s.1.ent k).isSome
    · simp only [idealK, if_pos h]; exact rfl
    · simp only [idealK, if_neg h]; exact always_map' _ _ (always_all _ (fun _ _ => rfl) _)
  · show P (s.1.bet φ) * nsq ψ ≤ _
    rw [← add_mul]
    gcongr
    unfold St.bet
    split
    · rename_i hv
      simp only [P, ← pr_eq_ex, weight, wBet, Nat.cast_one, one_mul]
      refine le_trans (Pr_mono _ fun ω _ h => ?_) ((Pr_or _ _ _).trans (add_le_add le_rfl hv))
      obtain ⟨φ', h, h'⟩ := h
      rcases List.mem_cons.1 h with rfl | h
      exacts [.inr h', .inl ⟨φ', h, h'⟩]
    · exact le_self_add

end Sylvanite.Quantum.Hide
