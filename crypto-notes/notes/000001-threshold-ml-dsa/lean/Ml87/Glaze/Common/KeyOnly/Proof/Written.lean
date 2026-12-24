import Ml87.Glaze.Common.KeyOnly.Proof.Fixed
import Ml87.Glaze.Common.KeyOnly.Proof.HalvesSpec
-- A copy of `Common.KeyOnly.Proof.Written` at the constants of ML-DSA-87.
/-! # Written points carry no forgery on a new message -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal
variable {α β σ τ : Type} (g : Bytes → Out) (pk : PK)

theorem put_ne {T : Table} {mu : Bytes} {o : Opened} {x : Bytes} (h : put T mu o x ≠ none) :
    T x ≠ none ∨ ∃ w, x = mu ++ w1Encode w := by
  unfold put at h
  induction o generalizing T with
  | nil => exact .inl h
  | cons e o ih =>
    rcases ih h with h | h
    · by_cases e' : x = mu ++ w1Encode e.1
      · exact .inr ⟨_, e'⟩
      · exact .inl (by rwa [← update_of_ne e' (some e.2) T])
    · exact .inr h
theorem length_muOf (f : Bytes → Out) (msg : Bytes) : (muOf f pk msg).length = 64 := length_take (by norm_num) _
theorem laid_none {T : Table} {x : Bytes} (h : T x = none) : laid g T x = g x := by simp [laid, h]
def tr : Bytes := take 64 (g pk.encode)
theorem length_tr : (tr g pk).length = 64 := length_take (by norm_num) _
/-- Some logged message has `μ = tr`. -/
def Loop (l : List Bytes) : Prop := ∃ m ∈ l, muOf g pk m = tr g pk
/-- Written points have 1088 bytes, and begin with the `μ` of a logged message. -/
def Tidy (s : List Bytes × Table) : Prop := ∀ x, s.2 x ≠ none →
  x.length = 1088 ∧ (¬ Loop g pk s.1 → ∃ m ∈ s.1, x.take 64 = muOf g pk m)
variable {g pk}
theorem Tidy.off {s} (h : Tidy g pk s) {x : Bytes} (hx : x.length ≠ 1088) : laid g s.2 x = g x :=
  laid_none g (by_contra fun e => hx (h x e).1)
theorem Tidy.mu {s} (h : Tidy g pk s) (n : ¬ Loop g pk s.1) (m : Bytes) : muOf (laid g s.2) pk m = muOf g pk m := by
  unfold muOf
  rw [h.off (x := pk.encode) (by rw [PK.length_encode]; norm_num)]
  refine congrArg _ (laid_none g (by_contra fun e => n ?_))
  obtain ⟨m', hm, e⟩ := (h _ e).2 n
  exact ⟨m', hm, by rw [← e]; exact List.take_left' (length_tr g pk)⟩
theorem Tidy.recorded {s} (h : Tidy g pk s) (l : Writes) : Tidy g pk (recorded g pk l s) := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih =>
    refine ih fun x hx => ?_
    have down (n : ¬ Loop g pk (e.1 :: s.1)) : ¬ Loop g pk s.1 := fun ⟨m, hm, e⟩ => n ⟨m, List.mem_cons_of_mem _ hm, e⟩
    rcases put_ne hx with hx | ⟨w, rfl⟩
    · exact ⟨(h x hx).1, fun n => let ⟨m, hm, e⟩ := (h x hx).2 (down n); ⟨m, List.mem_cons_of_mem _ hm, e⟩⟩
    · refine ⟨by rw [List.length_append, length_muOf, length_w1Encode], fun n => ⟨e.1, List.mem_cons_self, ?_⟩⟩
      rw [List.take_left' (length_muOf ..), h.mu (down n)]
theorem tidy_start : Tidy g pk ([], fun _ => none) := fun _ h => absurd rfl h
variable (g pk)
/-- The inputs whose values give `tr` and the `μ` of each message of the list. -/
def points (t : Bytes) (l : List Bytes) : List Bytes := pk.encode :: l.map (t ++ ·)
/-- Two of them have values that agree in 64 bytes. -/
def Clash (l : List Bytes) : Prop := ∃ x ∈ points pk (tr g pk) l, ∃ y ∈ points pk (tr g pk) l, take 64 (g x) = take 64 (g y) ∧ x ≠ y
/-- The public key begins with its own hash. -/
def Self : Prop := tr g pk = pk.encode.take 64
variable {g pk}
theorem forward {a : Bytes × Sig} {s} (h : Tidy g pk s) (w : wins g pk a s) :
    acc g pk a.1 a.2 ∨ Clash g pk (a.1 :: s.1) ∨ Self g pk := by
  have mem {m} (hm : m ∈ a.1 :: s.1) : tr g pk ++ m ∈ points pk (tr g pk) (a.1 :: s.1) :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem hm)
  by_cases n : Loop g pk s.1
  · obtain ⟨m, hm, e⟩ := n
    by_cases same : tr g pk ++ m = pk.encode
    · exact .inr (.inr (by rw [Self, ← same, List.take_left' (length_tr g pk)]))
    · exact .inr (.inl ⟨_, mem (List.mem_cons_of_mem _ hm), _, List.mem_cons_self, e, same⟩)
  obtain ⟨⟨⟨hz, hc⟩, hw⟩, new⟩ := w
  have len : a.2.ct.length ≠ 1088 := by rw [hc, length_take (by norm_num)]; norm_num
  rw [h.mu n, h.off len] at hc
  generalize hx : muOf g pk a.1 ++ w1Encode _ = x at hc
  by_cases free : s.2 x = none
  · exact .inl ⟨⟨hz, by rw [hx, ← laid_none g free]; exact hc⟩, hw⟩
  · obtain ⟨m, hm, e⟩ := (h x free).2 n
    rw [← hx, List.take_left' (length_muOf ..)] at e
    exact .inr (.inl ⟨_, mem List.mem_cons_self, _, mem (List.mem_cons_of_mem _ hm), e,
      fun same => new (List.append_cancel_left same ▸ hm)⟩)

/-! ## The game with fresh values written at each attempt -/
variable (F : Signer) (C : Caps)

theorem length_recorded (l : Writes) (s) : (recorded g pk l s).1.length = s.1.length + l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => rw [recorded, ih]; simp only [List.length_cons]; omega
theorem lawWith_keeps {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (J : σ → Prop)
    (hJ : ∀ x s, J s → ∀ r ∈ (h x s).support, J r.2) (p : Prog Q R α) (s : σ) (hs : J s) :
    ∀ r ∈ (lawWith h p s).support, J r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [lawWith, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
  | draw p k ih =>
    intro r hr; rw [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr; exact ih b s hs r hr
  | ask x k ih =>
    intro r hr; rw [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr; exact ih b.1 b.2 (hJ x s hs b hb) r hr
variable {S : Type} (ball : Dig → Out)
theorem detach_count (n : ℕ) (y : Ask S) (s : ℕ × Writes) (hs : s.1 = n + s.2.length) :
    ∀ r ∈ (detach C ball y s).support, r.2.1 = n + r.2.2.length := by
  intro r hr
  rcases y with ct | ⟨msg, p⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
  · rw [detach] at hr; split_ifs at hr
    · obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      simp only [List.length_append, List.length_singleton]; omega
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
theorem fixed_writes {s₀} (h : Tidy g pk s₀) (p : Prog (Ask S) Ask.Ans β) (n : ℕ) (l : Writes) (hn : n = s₀.1.length + l.length) :
    fixed (V := fun _ => Out) g (p.serve (writes C pk) (recorded g pk l s₀)) =
      (lawWith (detach C fun ct => g (List.ofFn ct)) p (n, l)).map fun r => (r.1, recorded g pk r.2.2 s₀) := by
  induction p generalizing n l with
  | ret a => simp only [Prog.serve, fixed, lawWith, PMF.pure_map]
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, PMF.map_bind, ih _ n l hn]
  | ask y k ih =>
    rw [Prog.serve, ← bind_eq, fixed_bind, lawWith, PMF.map_bind]
    rcases y with ct | ⟨msg, p⟩
    · rw [writes, fixed_map, fixed_read, (h.recorded l).off (by simp), PMF.pure_map, PMF.pure_bind, ih _ n l hn]
      exact Eq.symm (by rw [detach]; exact PMF.pure_bind ..)
    · rw [writes, detach, length_recorded, ← hn]
      split_ifs
      · simp only [fixed_bind, fixed_digest (fixed_read g _), fixed_sample, fixed_pure, PMF.pure_bind, PMF.bind_bind]
        show _ = PMF.bind (PMF.bind p fun z => PMF.bind _ fun y => PMF.pure _) _
        simp only [PMF.bind_bind, PMF.pure_bind]
        refine congrArg _ (funext fun z => congrArg _ (funext fun y => ?_))
        rw [← ih _ (n + 1) _ (by rw [List.length_append, List.length_singleton]; omega), recorded_append]; rfl
      · rw [fixed_pure, PMF.pure_bind, ih _ n l hn]
        exact Eq.symm (PMF.pure_bind ..)
/-- The run beside the signer on fresh values. -/
theorem fixed_writing (k : Key) (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) :
    fixed (V := fun _ => Out) g (A.serve (writing F C k) (F.start, [], fun _ => none)) =
      (lawWith (detached F C (fun ct => g (List.ofFn ct)) k)
        (A.serve (inner g F k.pub.pk) ([], fun _ => none)) (F.start, 0)).map fun r => (r.1.1, r.2.1, r.1.2) := by
  refine fixed_serve g F k.pub.pk _ (writing F C k) (fun t s => (t.1, s)) (fun t s => t.2 = s.1.length ∧ Tidy g k.pub.pk s)
    (fun x t s => ?_) (fun c t s ⟨hn, h⟩ => ⟨?_, fun r hr => ⟨?_, h.recorded _⟩⟩) A (F.start, 0) _ ⟨rfl, tidy_start⟩
  · rw [writing, fixed_map, fixed_read, PMF.pure_map]
  · rw [writing, fixed_map, detached, PMF.map_comp]
    exact (congrArg _ (fixed_writes C h (F.step k c t.1) t.2 [] hn)).trans (PMF.map_comp ..)
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [length_recorded]
    exact lawWith_keeps _ (fun s' => s'.1 = s.1.length + s'.2.length) (detach_count C _ _) _ _ hn r' hr'
end Common.KeyOnly
