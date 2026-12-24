import LowerBounds.Aggregate.Sets.Statement
import LowerBounds.Aggregate.Proof.Tools
/-! # Runs: what the forger reproduces, and digests that come too early -/
noncomputable section
namespace LowerBounds.Aggregate.Sets
open Classical Function Finset

namespace Run
variable {A D W C O : Type} {H H' : D × W → C} {μ μ' : A → D}
/-- The points of the calls. -/
def pts (H : D × W → C) (μ : A → D) (P : Run A D W C O) : List (D × W ⊕ A) := (P.calls H μ).map Prod.snd
theorem pts_hash (b x) (k : C → Run A D W C O) : (hash b x k).pts H μ = .inl x :: (k (H x)).pts H μ := rfl
theorem pts_digest (b a) (k : D → Run A D W C O) : (digest b a k).pts H μ = .inr a :: (k (μ a)).pts H μ := rfl

theorem congr (P : Run A D W C O) (h1 : ∀ x, .inl x ∈ P.pts H μ → H' x = H x) (h2 : ∀ a, .inr a ∈ P.pts H μ → μ' a = μ a) :
    P.eval H' μ' = P.eval H μ ∧ P.calls H' μ' = P.calls H μ := by
  induction P with
  | ret o => exact ⟨rfl, rfl⟩
  | hash b x k ih =>
    have := ih (H x) (fun y hy => h1 y (by simp [pts_hash, hy])) fun a ha => h2 a (by simp [pts_hash, ha])
    simp only [eval, calls, h1 x (by simp [pts_hash]), this, and_self]
  | digest b a k ih =>
    have := ih (μ a) (fun y hy => h1 y (by simp [pts_digest, hy])) fun a ha => h2 a (by simp [pts_digest, ha])
    simp only [eval, calls, h2 a (by simp [pts_digest]), this, and_self]

theorem length_pts (P : Run A D W C O) : ∀ {n}, P.Within n → (P.pts H μ).length ≤ n := by
  induction P with
  | ret o => exact fun _ => Nat.zero_le _
  | hash b x k ih => exact fun h => by have := ih _ (h.2 (H x)); have := h.1; simp only [pts_hash, List.length_cons]; omega
  | digest b a k ih =>
    exact fun h => by have := ih _ (h.2 (μ a)); have := h.1; simp only [pts_digest, List.length_cons]; omega

theorem pinned_eq {x : D × W} (P : Run A D W C O) (h1 : ∀ y, .inl y ∈ P.pts H μ → y ≠ x → H' y = H y)
    (h2 : (true, .inl x) ∉ P.calls H μ) : P.pinned H' μ x (H x) = P.eval H μ := by
  induction P with
  | ret o => rfl
  | hash b y k ih =>
    have e : (if b = false ∧ y = x then H x else H' y) = H y := by
      split_ifs with c
      · rw [c.2]
      · refine h1 y (by simp [pts_hash]) fun e => c ⟨?_, e⟩
        cases b
        · rfl
        · exact (h2 (by simp [calls, e])).elim
    rw [pinned, e, eval]
    exact ih _ (fun y hy => h1 y (by simp [pts_hash, hy])) fun c => h2 (by simp [calls, c])
  | digest b a k ih => exact ih _ (fun y hy => h1 y (by simp [pts_digest, hy])) fun c => h2 (by simp [calls, c])

/-- The digests that begin a called point. -/
def heads (H : D × W → C) (μ : A → D) (P : Run A D W C O) : List D :=
  (P.pts H μ).filterMap fun c => c.getLeft?.map Prod.fst
theorem mem_heads {P : Run A D W C O} {x : D × W} (h : .inl x ∈ P.pts H μ) : x.1 ∈ P.heads H μ :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩
/-- The inputs of the digest calls. -/
def inputs (H : D × W → C) (μ : A → D) (P : Run A D W C O) : List A := (P.pts H μ).filterMap Sum.getRight?
theorem mem_inputs {P : Run A D W C O} {a : A} (h : .inr a ∈ P.pts H μ) : a ∈ P.inputs H μ :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩
end Run

variable {S M D W C O : Type} {H : D × W → C} {μ : S × M → D} {m m' : M}
open Run

/-- The first call at a digest input of the message `m` returns a digest that was seen before. -/
def Clash (H : D × W → C) (μ : S × M → D) (m : M) : Run (S × M) D W C O → List S → List D → Prop
  | .ret _, _, _ => False
  | .hash _ x k, read, seen => Clash H μ m (k (H x)) read (x.1 :: seen)
  | .digest _ a k, read, seen => if a.2 = m ∧ a.1 ∉ read then
      μ a ∈ seen ∨ Clash H μ m (k (μ a)) (a.1 :: read) (μ a :: seen) else Clash H μ m (k (μ a)) read seen

theorem not_seen (P : Run (S × M) D W C O) {s : S} : ∀ {read seen}, ¬ Clash H μ m P read seen → s ∉ read →
    .inr (s, m) ∈ P.pts H μ → μ (s, m) ∉ seen := by
  induction P with
  | ret o => exact fun _ _ h => (List.not_mem_nil h).elim
  | hash b x k ih => exact fun h hs hp e => ih _ h hs (by simpa [pts_hash] using hp) (List.mem_cons_of_mem _ e)
  | digest b a k ih =>
    intro read seen h hs hp
    rw [Clash] at h
    by_cases e : a = (s, m)
    · subst e; rw [if_pos ⟨rfl, hs⟩] at h; exact fun c => h (.inl c)
    · have hp' : .inr (s, m) ∈ (k (μ a)).pts H μ := by simpa [pts_digest, Ne.symm e] using hp
      split_ifs at h with c
      · exact fun d => ih _ (fun x => h (.inr x)) (by
          simp only [List.mem_cons, hs, or_false]; exact fun x => e (Prod.ext x.symm c.1)) hp' (List.mem_cons_of_mem _ d)
      · exact ih _ h hs hp'

theorem distinct (P : Run (S × M) D W C O) {s s' : S} (e : μ (s, m) = μ (s', m)) : ∀ {read seen},
    ¬ Clash H μ m P read seen → s ∉ read → s' ∉ read → .inr (s, m) ∈ P.pts H μ → .inr (s', m) ∈ P.pts H μ → s = s' := by
  induction P with
  | ret o => exact fun _ _ _ h => (List.not_mem_nil h).elim
  | hash b x k ih => exact fun h hs hs' hp hp' => ih _ h hs hs' (by simpa [pts_hash] using hp) (by simpa [pts_hash] using hp')
  | digest b a k ih =>
    intro read seen h hs hs' hp hp'
    by_contra ne
    rw [Clash] at h
    have one : ∀ {s s' : S}, μ (s, m) = μ (s', m) → s ≠ s' → s ∉ read → s' ∉ read → a = (s, m) →
        .inr (s', m) ∈ (digest b a k).pts H μ → False := fun {s s'} e ne hs hs' ea hp' => by
      subst ea
      rw [if_pos ⟨rfl, hs⟩] at h
      exact not_seen (s := s') _ (fun x => h (.inr x)) (by simp [hs', ne.symm]) (by simpa [pts_digest, ne.symm] using hp') (by simp [e])
    have n1 : a ≠ (s, m) := fun ea => one e ne hs hs' ea hp'
    have n2 : a ≠ (s', m) := fun ea => one e.symm (Ne.symm ne) hs' hs ea hp
    have p1 : .inr (s, m) ∈ (k (μ a)).pts H μ := by simpa [pts_digest, n1.symm] using hp
    have p2 : .inr (s', m) ∈ (k (μ a)).pts H μ := by simpa [pts_digest, n2.symm] using hp'
    split_ifs at h with c
    · refine ne (ih _ (fun x => h (.inr x)) ?_ ?_ p1 p2)
      · simp only [List.mem_cons, hs, or_false]; exact fun x => n1 (Prod.ext x.symm c.1)
      · simp only [List.mem_cons, hs', or_false]; exact fun x => n2 (Prod.ext x.symm c.1)
    · exact ne (ih _ h hs hs' p1 p2)

/-- If the honest side calls neither the point nor the digest of `s`, some guess makes the forger's run on the exchanged
oracle equal to the true run. -/
theorem redirect_eq (P : Run (S × M) D W C O) {s : S} {w : W} : ∀ {log : List S} {q : ℕ},
    (P.calls H μ).countP (fun c => !c.1 && c.2.isLeft) ≤ q → (true, .inl (μ (s, m), w)) ∉ P.calls H μ →
    (true, .inr (s, m)) ∉ P.calls H μ → .inl (μ (s, m), w) ∈ P.pts H μ →
    (∀ s', s' ∈ log ∨ .inr (s', m) ∈ P.pts H μ → μ (s', m) = μ (s, m) → s' = s) →
    (s ∈ log ∨ ∃ read seen, s ∉ read ∧ ¬ Clash H μ m P read seen ∧ .inr (s, m) ∈ P.pts H μ) →
    ∃ t < q, ∀ H', (∀ y, .inl y ∈ P.pts H μ → y ≠ (μ (s, m), w) → H' y = H y) → H' (μ (s, m'), w) = H (μ (s, m), w) →
      redirect H' μ m m' P log t = (P.eval H μ, some (s, w)) := by
  induction P with
  | ret o => exact fun _ _ _ h => (List.not_mem_nil h).elim
  | digest b a k ih =>
    intro log q hq h1 h2 h3 inj inv
    obtain ⟨t, ht, h⟩ := ih (μ a) (log := if b = false ∧ a.2 = m then a.1 :: log else log) (q := q)
      (by simpa [calls] using hq) (fun c => h1 (by simp [calls, c])) (fun c => h2 (by simp [calls, c]))
      (by simpa [pts_digest] using h3) (fun s' hs' => inj s' (by
        rcases hs' with hs' | hs'
        · split_ifs at hs' with c
          · rcases List.mem_cons.1 hs' with rfl | hs'
            · exact .inr (by rw [← c.2]; simp [pts_digest])
            · exact .inl hs'
          · exact .inl hs'
        · exact .inr (by simp [pts_digest, hs']))) (by
        rcases inv with hs | ⟨read, seen, hr, hc, hp⟩
        · left; split_ifs <;> simp [hs]
        · by_cases e : a = (s, m)
          · subst e
            cases b
            · left; simp
            · exact (h2 (by simp [calls])).elim
          · have hp' : .inr (s, m) ∈ (k (μ a)).pts H μ := by simpa [pts_digest, Ne.symm e] using hp
            rw [Clash] at hc
            split_ifs at hc with c
            · exact .inr ⟨_, _, by simp only [List.mem_cons, hr, or_false]; exact fun x => e (Prod.ext x.symm c.1),
                fun x => hc (.inr x), hp'⟩
            · exact .inr ⟨_, _, hr, hc, hp'⟩)
    exact ⟨t, ht, fun H' e1 e2 => h H' (fun y hy => e1 y (by simp [pts_digest, hy])) e2⟩
  | hash b x k ih =>
    intro log q hq h1 h2 h3 inj inv
    by_cases hx : x = (μ (s, m), w)
    · subst hx
      cases b
      swap
      · exact (h1 (by simp [calls])).elim
      have hs : s ∈ log := inv.resolve_right fun ⟨read, seen, hr, hc, hp⟩ =>
        not_seen (k _) hc hr (by simpa [pts_hash] using hp) List.mem_cons_self
      refine ⟨0, by simp [calls] at hq; omega, fun H' e1 e2 => ?_⟩
      rw [redirect]
      cases f : log.find? fun s' => μ (s', m) = μ (s, m) with
      | none => exact absurd (List.find?_eq_none.1 f s hs) (by simp)
      | some s' =>
        obtain rfl := inj s' (.inl (List.mem_of_find?_eq_some f)) (by simpa using List.find?_some f)
        simp only [e2, Run.eval]
        rw [pinned_eq _ (fun y hy => e1 y (by simp [pts_hash, hy])) fun c => h1 (by simp [calls, c])]
    · have step := fun q hq => ih (H x) (log := log) (q := q) hq (fun c => h1 (by simp [calls, c]))
        (fun c => h2 (by simp [calls, c])) (by simpa [pts_hash, Ne.symm hx] using h3)
        (fun s' hs' => inj s' (hs'.imp_right fun c => by simp [pts_hash, c]))
        (inv.imp_right fun ⟨read, seen, hr, hc, hp⟩ => ⟨read, _, hr, hc, by simpa [pts_hash] using hp⟩)
      cases b
      · obtain ⟨t, ht, h⟩ := step (q - 1) (by simp [calls] at hq; omega)
        refine ⟨t + 1, by omega, fun H' e1 e2 => ?_⟩
        rw [redirect, e1 x (by simp [pts_hash]) hx]
        exact h H' (fun y hy => e1 y (by simp [pts_hash, hy])) e2
      · obtain ⟨t, ht, h⟩ := step q (by simpa [calls] using hq)
        refine ⟨t, ht, fun H' e1 e2 => ?_⟩
        rw [redirect, e1 x (by simp [pts_hash]) hx]
        exact h H' (fun y hy => e1 y (by simp [pts_hash, hy])) e2

/-- The table `μ` with fresh values `b` at the unread inputs of the message `m`. -/
def mix (μ : S × M → D) (m : M) (read : List S) (b : S → D) (a : S × M) : D := if a.2 = m ∧ a.1 ∉ read then b a.1 else μ a

theorem Pr_clash [Fintype S] [Fintype D] [Nonempty D] (P : Run (S × M) D W C O) : ∀ {n : ℕ} (μ read seen), P.Within n →
    (Pr fun b => Clash H (mix μ m read b) m P read seen) ≤ n * (seen.length + n) / Fintype.card D := by
  have grow : ∀ (n l : ℕ), 0 < n → (((n - 1 : ℕ) : ℝ) * ((l + 1 : ℕ) + (n - 1 : ℕ)) + l) / Fintype.card D ≤
      n * (l + n) / Fintype.card D := fun n l hn => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simp only [Nat.add_sub_cancel]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  induction P with
  | ret o => exact fun _ _ _ _ => by simp only [Clash, Pr_false]; positivity
  | hash b x k ih =>
    intro n μ read seen h
    refine (ih (H x) μ read (x.1 :: seen) (h.2 _)).trans (le_trans ?_ (grow _ _ h.1))
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  | digest b a k ih =>
    intro n μ read seen h
    by_cases c : a.2 = m ∧ a.1 ∉ read
    · have e : ∀ β d, mix μ m read (update β a.1 d) = mix (update μ a d) m (a.1 :: read) β := fun β d => funext fun y => by
        by_cases hy : y = a
        · subst hy; simp [mix, c]
        · have : y.2 = m → y.1 ≠ a.1 := fun e1 e2 => hy (Prod.ext e2 (e1.trans c.1.symm))
          by_cases h2 : y.2 = m <;> simp_all [mix, update_of_ne]
      have v : ∀ β d, mix (update μ a d) m (a.1 :: read) β a = d := fun β d => by simp [mix]
      rw [(Lens.at a.1).Pr_set]
      simp only [Lens.at, Clash, if_pos c, e, v]
      refine (Ex_mono fun β => Pr_or _ _).trans ?_
      rw [Ex_add, Ex_const]
      have a1 : (Pr fun d => d ∈ seen) ≤ seen.length / Fintype.card D :=
        (Pr_mono fun d hd => List.mem_toFinset.2 hd).trans ((⟨id, fun _ d => d, by simp, by simp, by simp⟩ : Lens D D).Pr_hit
          (fun _ => seen.toFinset) (fun _ _ => rfl) fun _ => by exact_mod_cast List.toFinset_card_le _)
      have a2 : (Ex fun β : S → D => Pr fun d => Clash H (mix (update μ a d) m (a.1 :: read) β) m (k d) (a.1 :: read) (d :: seen)) ≤
          (n - 1 : ℕ) * ((seen.length + 1 : ℕ) + (n - 1 : ℕ)) / Fintype.card D := by
        simp only [Pr_eq_Ex]
        rw [Ex_comm]
        exact Ex_le_of_le fun d => (Pr_eq_Ex _).symm.trans_le (ih d _ _ (d :: seen) (h.2 d))
      refine le_trans ?_ (grow n _ h.1)
      rw [add_div]; linarith
    · have v : ∀ β, mix μ m read β a = μ a := fun β => if_neg c
      simp only [Clash, if_neg c, v]
      refine (ih _ μ read seen (h.2 _)).trans (le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (grow n _ h.1))
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (n - 1), Nat.cast_nonneg (α := ℝ) seen.length]
end LowerBounds.Aggregate.Sets
