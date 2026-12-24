import Cost.Proof.Paths
import Cost.Proof.Control.Size
/-! # Control: a loop pays for each round, and a run for each draw

A loop that does not stop costs its count, however short its text. So a search over all secrets of a box pays for each
of them, also inside a reduction. Calls and draws together are at most the steps. -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ : ℕ}

theorem again_costs {f : Val → Run (Val × ℕ)} (Inv : ℕ → Val → Prop)
    (hf : ∀ n s m, Inv (n + 1) s → Ends R' E ρ (fun r _ => r.1.fst ≠ num 0 ∧ Inv n r.1.snd) (f s) m) :
    ∀ n s m, Inv n s → Ends R' E ρ (fun r _ => n < r.2) (again f n s) m
  | 0, _, _, _ => one_pos
  | n + 1, s, m, h => ends_bind.2 (ends_mono (fun r k hr => ends_bind.2 (by
      show Ends R' E ρ _ (if r.1.fst = num 0 then _ else _) k
      rw [if_neg hr.1]
      refine ends_mono (fun w _ hw => ?_) (again_costs Inv hf n _ k hr.2)
      have : 0 < (n + 1).size := Nat.size_pos.2 n.succ_pos
      show n + 1 < r.2 + w.2 + (n + 1).size; omega)) (hf n s m h))
/-- A loop whose body never stops it takes more steps than its count. -/
theorem loop_costs {b : Code} (hb : ∀ s, Gives R' E ρ b s (·.fst ≠ num 0)) (v : Val) (m : ℕ) :
    Ends R' E ρ (fun r _ => v.fst.rounds < r.2) (run E (.loop b) v) m :=
  again_costs (fun _ _ => True) (fun _ s m _ => ends_mono (fun _ _ h => ⟨h, trivial⟩) ((gives_at m).2 (hb s))) _ _ _ trivial
/-- When no number under K passes the test, the search takes more than K steps. -/
theorem exhaust_costs {test : Code} {K : ℕ} {x : Val} (h : ∀ i < K, Gives R' E ρ test (pair x (num i)) (· = num 0)) (m : ℕ) :
    Ends R' E ρ (fun r _ => K < r.2) (run E (exhaust K test) x) m := by
  show Ends R' E ρ _ (Prog.bind (again (run E (tryNext test)) K (pair x (num 0))) _) m
  refine ends_bind.2 (ends_mono (fun r _ hr => ?_)
    (again_costs (fun n s => ∃ i, i + n = K ∧ s = pair x (num i)) ?_ K (pair x (num 0)) m ⟨0, by omega, rfl⟩))
  · show K < _ + r.2 + 1; omega
  · rintro n _ k ⟨i, hi, rfl⟩
    refine (gives_at (P := fun w => w.fst ≠ num 0 ∧ ∃ i, i + n = K ∧ w.snd = pair x (num i)) k).2
      (gives_ite.2 ((h i (by omega)).mono fun u e => ?_))
    rw [if_pos e]
    exact ⟨by simp [fst], i + 1, by omega, rfl⟩
/-- The number of vectors of n ring elements with coefficients from -b to b. ML-DSA-65 has n = 5 and b = 4 for s₁. -/
theorem card_box (n b : ℕ) : Fintype.card (Vec n (Fin (2 * b + 1))) = (2 * b + 1) ^ (n * 256) := by simp
variable [Data I] [Nonempty I] [Data Q] [∀ x, Nonempty (R x)] [∀ x, Data (R x)] [Data α] [Data I'] [Data α']
/-- A reduction whose first step begins with a search over all such vectors, none of which passes, costs their number. -/
theorem exhaust_secrets (n b : ℕ) (test rest : Code) (M : Reduction) (hM : M.first = .comp rest (exhaust ((2 * b + 1) ^ (n * 256)) test))
    (o : Q → Bool) (A : I → Prog Q R α) (d ι T : ℕ) (ok : Val → Prop) (h : M.Costs I' α' R' E o ρ d A ι T ok) (i : I')
    (hi : (code i).size ≤ ι) (hρ : ∀ x, ∃ r : R' x, (code r).size ≤ ρ)
    (none : ∀ j, Gives R' E ρ test (pair (code i) (num j)) (· = num 0)) : Fintype.card (Vec n (Fin (2 * b + 1))) < T := by
  have := h i hi
  rw [Pays, hM] at this
  obtain ⟨r, _, -, h1, h2⟩ := Ends.some E hρ _ (ends_and (exhaust_costs (fun j _ => none j) _) (ends_bind.1 this))
  obtain ⟨w, k, -, h3, -⟩ := Ends.some E hρ _ (ends_bind.1 h2)
  rw [card_box]
  have : r.2 + w.2 + 1 + k ≤ T := h3
  omega

/-! ## Sharing and tolls -/
theorem toll_step {mark : Val ⊕ ℕ × Val → Bool} {ζ m j : ℕ} (h : ∀ x, mark x → ζ ≤ E.toll x) (x) (e : ζ * j ≤ m) :
    ζ * (j + (mark x).toNat) ≤ m + E.toll x := by
  have := h x
  cases hm : mark x
  · exact le_add_right e
  · exact (mul_add_one ζ j).le.trans (add_le_add e (this hm))
omit [Data I] [Nonempty I] [Data Q] [∀ x, Nonempty (R x)] [∀ x, Data (R x)] [Data α] [Data I'] [Data α'] in
/-- Each marked call pays its toll ζ, so a run within n makes n/ζ such calls at most. -/
theorem tolls_paid {mark : Val ⊕ ℕ × Val → Bool} {ζ : ℕ} (h : ∀ x, mark x → ζ ≤ E.toll x) {P : α → ℕ → Prop} :
    ∀ {p : Run α} {m j : ℕ}, Ends R' E ρ P p m → ζ * j ≤ m →
      Ends R' { E with toll := fun x => (mark x).toNat } ρ (fun r i => ∃ k, P r k ∧ ζ * i ≤ k) p j
  | .ret _, m, _, hp, e => ⟨m, hp, e⟩
  | .draw _ _, _, _, hp, e => fun b hb => tolls_paid h (hp b hb) e
  | .ask (.inl _) _, _, _, hp, e => ⟨hp.1, fun x ex r hr => tolls_paid h (hp.2 x ex r hr) (toll_step h _ e)⟩
  | .ask (.inr _) _, _, _, hp, e => fun r hr => tolls_paid h (hp r hr) (toll_step h _ e)
theorem run_doubled (E : Library) (v : Val) : ∀ k, ∃ w, run E (doubled k) v = pure (w, 4 * k + 1) ∧ 2 ^ k ≤ w.size
  | 0 => ⟨v, rfl, by cases v <;> simp [Val.size]⟩
  | k + 1 => let ⟨w, e, h⟩ := run_doubled E v k
    ⟨pair w w, by rw [doubled, run, e]; exact congrArg Prog.ret (Prod.ext rfl (by show 4 * k + 1 + 3 + 1 = _; omega)),
      by simp only [Val.size, pow_succ]; omega⟩
/-- The tree is made in 4 k + 1 steps, and a call, a key or a comparison pays for its 2^k cells. -/
theorem shared_costs (E : Library) (v t : Val) (k j : ℕ) : ∃ w, run E (doubled k) v = pure (w, 4 * k + 1) ∧
    (∃ m, 2 ^ k ≤ m ∧ run E .ask w = .ask (.inl w) fun r => .ret (r, m)) ∧
    (∃ m, 2 ^ k ≤ m ∧ run E (.keep j) w = .ask (.inr (j, w)) fun r => .ret (r, m)) ∧
    2 ^ k ≤ (Op.run .eq w t).2 ∧ 2 ^ k ≤ (Op.run .get t w).2 ∧ 2 ^ k ≤ (Op.run .put t (pair w t)).2 :=
  let ⟨w, e, h⟩ := run_doubled E v k
  ⟨w, e, ⟨_, h, rfl⟩, ⟨E.fee j w + 2 * w.size, by omega, rfl⟩, le_add_right h, by show _ ≤ 2 * w.size; omega,
    by show _ ≤ 2 * w.size; omega⟩

/-! ## Calls and draws -/
omit [Data Q'] [∀ x, Data (R' x)] [Data I] [Nonempty I] [Data Q] [∀ x, Nonempty (R x)] [∀ x, Data (R x)] [Data α] [Data I'] [Data α']
/-- Each path ends in P, with the count of calls and draws from k on. -/
def Nodes (P : α → ℕ → Prop) : Prog Q R α → ℕ → Prop
  | .ret a, k => P a k
  | .draw _ f, k => ∀ b, Nodes P (f b) (k + 1)
  | .ask _ f, k => ∀ r, Nodes P (f r) (k + 1)
theorem Nodes.bind {P : α → ℕ → Prop} {P' : β → ℕ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {k}
    (h : Nodes P p k) (h' : ∀ a j, P a j → Nodes P' (f a) j) : Nodes P' (p.bind f) k := by
  induction p generalizing k with
  | ret a => exact h' a k h
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem Nodes.mono {P P' : α → ℕ → Prop} {p : Prog Q R α} {k} (h : Nodes P p k) (h' : ∀ a j, P a j → P' a j) :
    Nodes P' p k := by
  induction p generalizing k with
  | ret a => exact h' a k h
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem nodes_box (p : Prog Val (fun _ => Val) α) (m i k : ℕ) (h : Nodes (fun _ j => j ≤ m) p i) :
    Nodes (fun _ j => j + i ≤ k + m) (p.via fun x => (call (Sum.inl x) : Run Val)) k := by
  induction p generalizing i k with
  | ret a => exact Nat.add_le_add_left h k
  | draw l g ih => exact fun b => (ih b _ (k + 1) (h b)).mono fun _ j hj => by omega
  | ask x g ih => exact fun r => (ih r _ (k + 1) (h r)).mono fun _ j hj => by omega
theorem nodes_again (f : Val → Run (Val × ℕ)) (hf : ∀ v k, Nodes (fun r j => j ≤ k + r.2) (f v) k) (n : ℕ) (s : Val)
    (k : ℕ) : Nodes (fun r j => j ≤ k + r.2) (again f n s) k := by
  induction n generalizing s k with
  | zero => exact Nat.le_add_right k 1
  | succ n ih =>
    refine (hf s k).bind fun r j hj => Nodes.bind (P := fun r i => i ≤ j + r.2) ?_ fun w i hi => ?_
    · split
      exacts [Nat.le_add_right j 0, ih _ j]
    · show i ≤ k + (r.2 + w.2 + _); omega
theorem nodes_serve (g : Val → Run (Val × ℕ)) (hg : ∀ v k, Nodes (fun r j => j ≤ k + r.2) (g v) k)
    {P : α → ℕ → Prop} (p : Run α) (s : Val × ℕ) (i k : ℕ) (h : Nodes P p i) :
    Nodes (fun r j => ∃ i', P r.1 i' ∧ j + s.2 + i ≤ k + r.2.2 + i') (p.serve (R' := fun _ : Val ⊕ ℕ × Val => Val) (fun
      | .inl x, s => (fun r => (r.1.fst, r.1.snd, s.2 + r.2 + 1)) <$> g (pair x s.1)
      | .inr z, s => (·, s) <$> call (Sum.inr z)) s) k := by
  induction p generalizing s i k with
  | ret a => exact ⟨i, h, le_rfl⟩
  | draw l f ih => exact fun b => (ih b s (i + 1) (k + 1) (h b)).mono fun a j' ⟨i', h1, h2⟩ => ⟨i', h1, by omega⟩
  | ask x f ih =>
    rcases x with x | z
    · refine Nodes.bind (P := fun r j => j + s.2 ≤ k + r.2.2) ((hg _ k).bind fun r j hj => ?_) fun r j hj => ?_
      · show j + s.2 ≤ k + (s.2 + r.2 + 1); omega
      · exact (ih r.1 r.2 (i + 1) j (h r.1)).mono fun a j' ⟨i', h1, h2⟩ => ⟨i', h1, by omega⟩
    · exact fun r => (ih r s (i + 1) (k + 1) (h r)).mono fun a j' ⟨i', h1, h2⟩ => ⟨i', h1, by omega⟩
/-- When a box's fee covers its calls and draws, each path has no more calls and draws than steps. -/
theorem nodes_le_steps (E : Library) (hE : ∀ j v, Nodes (fun _ n => n ≤ E.fee j v) (E.box j v) 0) (c : Code) (v : Val) (k : ℕ) :
    Nodes (fun r j => j ≤ k + r.2) (run E c v) k := by
  have pos : 0 < v.size := by cases v <;> simp [Val.size]
  induction c generalizing v k with
  | id | fst | snd | num n | op o => exact Nat.le_add_right k _
  | pair f g ihf ihg =>
    refine (ihf v k pos).bind fun a i hi => (ihg v i pos).bind fun b j hj => ?_
    show j ≤ k + (a.2 + b.2 + 1); omega
  | comp f g ihf ihg =>
    refine (ihg v k pos).bind fun a i hi => (ihf a.1 i (by cases a.1 <;> simp [Val.size])).bind fun b j hj => ?_
    show j ≤ k + (a.2 + b.2 + 1); omega
  | ite c t e ihc iht ihe =>
    refine (ihc v k pos).bind fun a i hi => Nodes.bind (P := fun r j => j ≤ i + r.2) ?_ fun b j hj => ?_
    · split
      exacts [ihe v i pos, iht v i pos]
    · show j ≤ k + (a.2 + b.2 + 1); omega
  | loop b ih => exact nodes_again _ (fun v k => ih v k (by cases v <;> simp [Val.size])) _ _ k
  | ask => intro r; show k + 1 ≤ k + v.size; omega
  | draw j => intro b; show k + 1 ≤ k + (E.fee j v + 1); omega
  | keep j => intro r; show k + 1 ≤ k + (E.fee j v + 2 * v.size); omega
  | box j =>
    refine (nodes_box _ _ 0 k (hE j v)).bind fun a i hi => ?_
    show i ≤ k + (E.fee j v + 1); omega
  | serve e h ihe ihh =>
    refine (nodes_serve _ (fun v k => ihh v k (by cases v <;> simp [Val.size])) _ (v.snd, 0) 0 k
      (ihe v.fst 0 (by cases v.fst <;> simp [Val.size]))).bind fun r j ⟨i', h1, h2⟩ => ?_
    show j ≤ k + (r.1.2 + r.2.2 + 1)
    simp only at h1 h2; omega
end Cost
