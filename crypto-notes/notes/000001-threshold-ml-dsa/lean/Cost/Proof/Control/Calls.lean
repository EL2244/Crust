import Cost.Statement.Terms
/-! # Control: calls cost steps

Each call of a run is paid by a step. So code that decides whether an oracle on N points is true somewhere takes N
steps, with or without draws. No rule of the machine decides a quantifier or searches all keys for less. -/
noncomputable section
namespace Cost
open Classical Common Val
variable {Q α β : Type} {R : Q → Type}

theorem Tally.bind {P : α → ℕ → Prop} {P' : β → ℕ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {k}
    (h : Tally P p k) (h' : ∀ a j, P a j → Tally P' (f a) j) : Tally P' (p.bind f) k := by
  induction p generalizing k with
  | ret a => exact h' a k h
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem Tally.mono {P P' : α → ℕ → Prop} {p : Prog Q R α} {k} (h : Tally P p k) (h' : ∀ a j, P a j → P' a j) :
    Tally P' p k := by
  induction p generalizing k with
  | ret a => exact h' a k h
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]
theorem tally_box (p : Prog Val (fun _ => Val) α) (m k : ℕ) (h : p.Calls (fun _ => true) m) :
    Tally (fun _ j => j ≤ k + m) (p.via fun x => (call (Sum.inl x) : Run Val)) k := by
  induction p generalizing m k with
  | ret a => exact Nat.le_add_right k m
  | draw l g ih => exact fun b => ih b m k (h b)
  | ask x g ih =>
    intro r
    have h1 : 1 ≤ m := h.1
    exact (ih r (m - 1) (k + 1) (h.2 r)).mono fun _ j hj => by omega
theorem tally_again (f : Val → Run (Val × ℕ)) (hf : ∀ v k, Tally (fun r j => j ≤ k + r.2) (f v) k) (n : ℕ) (s : Val)
    (k : ℕ) : Tally (fun r j => j ≤ k + r.2) (again f n s) k := by
  induction n generalizing s k with
  | zero => exact Nat.le_add_right k 1
  | succ n ih =>
    refine (hf s k).bind fun r j hj => ?_
    refine Tally.bind (P := fun r i => i ≤ j + r.2) ?_ fun w i hi => ?_
    · split
      · exact Nat.le_add_right j 0
      · exact ih _ j
    · show i ≤ k + (r.2 + w.2 + _); omega
theorem tally_serve (g : Val → Run (Val × ℕ)) (hg : ∀ v k, Tally (fun r j => j ≤ k + r.2) (g v) k)
    {P : α → ℕ → Prop} (p : Run α) (s : Val × ℕ) (i k : ℕ) (h : Tally P p i) :
    Tally (fun r j => ∃ i', P r.1 i' ∧ j + s.2 + i ≤ k + r.2.2 + i') (p.serve (R' := fun _ : Val ⊕ ℕ × Val => Val) (fun
      | .inl x, s => (fun r => (r.1.fst, r.1.snd, s.2 + r.2 + 1)) <$> g (pair x s.1)
      | .inr z, s => (·, s) <$> call (Sum.inr z)) s) k := by
  induction p generalizing s i k with
  | ret a => exact ⟨i, h, le_rfl⟩
  | draw l f ih => exact fun b => ih b s i k (h b)
  | ask x f ih =>
    rcases x with x | z
    · refine Tally.bind (P := fun r j => j + s.2 ≤ k + r.2.2) ((hg _ k).bind fun r j hj => ?_) fun r j hj => ?_
      · show j + s.2 ≤ k + (s.2 + r.2 + 1); omega
      · exact (ih r.1 r.2 (i + 1) j (h r.1)).mono fun a j' ⟨i', h1, h2⟩ => ⟨i', h1, by omega⟩
    · intro r
      exact (ih r s (i + 1) (k + 1) (h r)).mono fun a j' ⟨i', h1, h2⟩ => ⟨i', h1, by omega⟩
/-- On each path the calls are at most the steps. -/
theorem calls_le_steps (E : Library) (hE : E.Fair) (c : Code) (v : Val) (k : ℕ) :
    Tally (fun r j => j ≤ k + r.2) (run E c v) k := by
  induction c generalizing v k with
  | id | fst | snd | num n | op o => exact Nat.le_add_right k _
  | pair f g ihf ihg =>
    refine (ihf v k).bind fun a i hi => (ihg v i).bind fun b j hj => ?_
    show j ≤ k + (a.2 + b.2 + 1); omega
  | comp f g ihf ihg =>
    refine (ihg v k).bind fun a i hi => (ihf a.1 i).bind fun b j hj => ?_
    show j ≤ k + (a.2 + b.2 + 1); omega
  | ite c t e ihc iht ihe =>
    refine (ihc v k).bind fun a i hi => Tally.bind (P := fun r j => j ≤ i + r.2) ?_ fun b j hj => ?_
    · split
      · exact ihe v i
      · exact iht v i
    · show j ≤ k + (a.2 + b.2 + 1); omega
  | loop b ih => exact tally_again _ ih _ _ k
  | ask => intro r; have := v.size_pos; show k + 1 ≤ k + v.size; omega
  | draw j => intro b; exact Nat.le_add_right k _
  | keep j => intro r; have := v.size_pos; show k + 1 ≤ k + (E.fee j v + 2 * v.size); omega
  | box j =>
    refine (tally_box _ _ k (hE j v)).bind fun a i hi => ?_
    show i ≤ k + (E.fee j v + 1); omega
  | serve e h ihe ihh =>
    refine (tally_serve _ ihh _ (v.snd, 0) 0 k (ihe v.fst 0)).bind fun r j ⟨i', h1, h2⟩ => ?_
    show j ≤ k + (r.1.2 + r.2.2 + 1)
    simp only at h1 h2; omega

/-- A result that can occur reads the oracle at the points of one path alone. -/
theorem path_of_mem {P : α → ℕ → Prop} (g : (x : Q) → R x) (p : Prog Q R α) (k : ℕ) (h : Tally P p k) (a : α)
    (ha : a ∈ (fixed g p).support) : ∃ l : List Q, P a (k + l.length) ∧
      ∀ g' : (x : Q) → R x, (∀ x ∈ l, g' x = g x) → a ∈ (fixed g' p).support := by
  induction p generalizing k with
  | ret b =>
    have : a = b := by simpa [fixed] using ha
    exact ⟨[], this ▸ h, fun _ _ => ha⟩
  | draw l f ih =>
    obtain ⟨b, hb, hab⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    obtain ⟨L, h1, h2⟩ := ih b k (h b) hab
    exact ⟨L, h1, fun g' e => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h2 g' e⟩⟩
  | ask x f ih =>
    obtain ⟨L, h1, h2⟩ := ih (g x) (k + 1) (h _) ha
    refine ⟨x :: L, by simpa [Nat.add_assoc, Nat.add_comm 1] using h1, fun g' e => ?_⟩
    show a ∈ (fixed g' (f (g' x))).support
    rw [e x List.mem_cons_self]; exact h2 g' fun y hy => e y (List.mem_cons_of_mem _ hy)
/-- Code that always says whether g is true at some point takes N steps on some path where g is false everywhere. -/
theorem search_costs (E : Library) (hE : E.Fair) (c : Code) (v : Val) (N : ℕ) (t : ℕ × Val → Val)
    (h : ∀ g : Fin N → Bool, ∀ r ∈ (fixed (answers g t) (run E c v)).support, r.1 = num 1 ↔ ∃ i, g i) :
    ∀ r ∈ (fixed (answers (fun _ : Fin N => false) t) (run E c v)).support, N ≤ r.2 := by
  intro r hr
  obtain ⟨l, h1, h2⟩ := path_of_mem _ _ 0 (calls_le_steps E hE c v 0) r hr
  by_contra hN
  have : ∃ i : Fin N, Sum.inl (num i) ∉ l := by
    by_contra hall
    push Not at hall
    have inj : Function.Injective fun i : Fin N => (Sum.inl (num i) : Val ⊕ ℕ × Val) := fun a b e => by
      simpa [Fin.ext_iff] using e
    have := (List.nodup_ofFn.2 inj).subperm (l₂ := l) fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hall i
    have := this.length_le; simp at this; omega
  obtain ⟨i, hi⟩ := this
  have one := (h (fun j => j = i) r (h2 _ fun x hx => ?_)).2 ⟨i, by simp⟩
  · simpa using (h _ r hr).1 one
  · rcases x with x | z
    · have : ¬ ∃ j : Fin N, x = num j ∧ j = i := fun ⟨j, e, e'⟩ => hi (e' ▸ e ▸ hx)
      simp only [answers, decide_eq_true_eq, if_neg this]; simp
    · rfl
end Cost
