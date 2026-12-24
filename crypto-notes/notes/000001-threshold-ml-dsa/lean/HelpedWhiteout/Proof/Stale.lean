import HelpedWhiteout.Proof.LastingReach
/-! # A new nonce meets an earlier value by a small chance alone -/
noncomputable section
namespace HelpedWhiteout.Plan
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {α τ : Type} {s s' : Mem G}

/-- The nonces of party `i` that an event names. -/
def named (i : Party G) : Book.Event G.N Dig (Fin 128) (Bytes × Pad G.b) Bytes → Option Dig
  | .hello _ x => some x
  | .dealt _ b _ _ => some (b.nonce i)
  | _ => none
theorem fresh_cons {e} (l : s'.log = e :: s.log) (h : Fresh s) (n : ∀ i x, e = .hello i x → x ∉ s.log.filterMap (named i)) : Fresh s' := by
  intro l₁ l₂ i x c
  rw [l] at c
  rcases l₁ with _ | ⟨e', l₁⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj c
    exact ⟨fun m => n i x rfl (List.mem_filterMap.2 ⟨_, m, rfl⟩),
      fun j b sv o m c => n i x rfl (List.mem_filterMap.2 ⟨_, m, congrArg some c⟩)⟩
  · exact h l₁ l₂ i x (List.cons.inj c).2
/-- The log grows by at most one event, and a move other than Hello keeps the nonces new. -/
def Mild (s s' : Mem G) : Prop := s'.log.length ≤ s.log.length + 1 ∧ (Fresh s → Fresh s')
theorem Mild.same : Mild s s := ⟨Nat.le_succ _, id⟩
theorem length_next (x : Step G) : (next s x).log.length ≤ s.log.length + 1 :=
  (Book.grown (B := G.board) x).log.elim (fun h => (congrArg _ h).le.trans (Nat.le_succ _)) fun ⟨_, h, _⟩ => (congrArg _ h).le
theorem fresh_next (x : Step G) (h : Fresh s)
    (n : ∀ p y, x = .hello p y → ∀ a ∈ s.procs p, y ∉ s.log.filterMap (named a.i)) : Fresh (next s x) := by
  rcases (Book.grown (B := G.board) (s := s) x).log with c | ⟨e, c, k⟩
  · exact fun l₁ l₂ i y e => h l₁ l₂ i y (c.symm.trans e)
  · refine fresh_cons c h fun i y e => ?_
    obtain ⟨p, rfl, a, ha, rfl⟩ := k i y e
    exact n p y rfl a ha
theorem mild_next (x : Step G) (n : ∀ p y, x ≠ .hello p y := by simp) : Mild s (next s x) :=
  ⟨length_next x, fun h => fresh_next x h fun p y e => (n p y e).elim⟩
theorem mild_step (tr : Bytes) (x : Move G) (n : ∀ p, x ≠ .hello p) : Leaves (fun r => Mild s r.2) (step tr s x) := by
  have seq {β γ : Type} {P : γ → Prop} (p : Code G β) {f : β → Code G γ} (k : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
    leaves_bind (leaves_true p) fun a _ => k a
  have opt {γ : Type} {o : Option γ} {f : γ → Code G (Option (Reply G) × Mem G)} (k : ∀ a, Leaves (fun r => Mild s r.2) (f a)) :
      Leaves (fun r => Mild s r.2) (o.elim (pure (none, s)) f) := by
    cases o
    exacts [Mild.same, k _]
  have inside {p y f} (k : ∀ a, Leaves (fun r => Mild s r.2) (f a)) : Leaves (fun r => Mild s r.2) (within s p y f) := by
    unfold within; split_ifs
    exacts [opt k, Mild.same]
  cases x with
  | ask y => exact fun _ => Mild.same
  | peek => exact Mild.same
  | start p i => show Mild s (ite ..); split_ifs; exacts [mild_next _, .same]
  | restore i sv => show Mild s (ite ..); split_ifs; exacts [mild_next _, .same]
  | hello p => exact (n p rfl).elim
  | deal p r keep =>
    refine fun d => inside fun a => ?_
    split_ifs
    exacts [seq _ fun _ => seq _ fun _ => mild_next _, mild_next _]
  | admit p rid every tag =>
    refine inside fun a => opt fun b => seq _ fun r => ?_
    split_ifs
    exacts [mild_next _, Mild.same]
  | reveal p msg rid k L sum => exact fun _ => inside fun a => opt fun b _ => mild_next _
  | answer p rid k sd => exact inside fun a => opt fun b => opt fun rq _ => mild_next _
  | close p rid => exact inside fun a => opt fun b => seq _ fun _ => mild_next _
  | settle p t R tag =>
    refine inside fun a => seq _ fun r => ?_
    split_ifs
    exacts [mild_next _, Mild.same]

/-- The potential with `n` moves to come. -/
def risk (n : ℕ) (s : Mem G) : ℝ≥0∞ := ind (¬ Fresh s) + (n * (s.log.length + n) : ℕ) / 2 ^ 512
theorem risk_le {n : ℕ} {B : Prop} (l : s'.log.length ≤ s.log.length + 1) (f : Fresh s → ¬ B → Fresh s') :
    risk n s' ≤ ind B + (ind (¬ Fresh s) + (n * (s.log.length + (n + 1)) : ℕ) / 2 ^ 512) := by
  rw [← add_assoc]
  refine add_le_add ((ind_mono fun c => by tauto).trans (ind_or_le ..)) ?_
  exact ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.mul_le_mul_left _ (by omega))) _
theorem risk_step (h : (x : Hook G) → τ → PMF (x.Ans × τ)) (tr : Bytes) (x : Move G) (n : ℕ) (t : τ) :
    mean (lawWith h (step tr s x) t) (fun r => risk n r.1.2) ≤ risk (n + 1) s := by
  have top (c : ℝ≥0∞) (l : c ≤ (s.log.length : ℕ) / 2 ^ 512) :
      c + (ind (¬ Fresh s) + (n * (s.log.length + (n + 1)) : ℕ) / 2 ^ 512) ≤ risk (n + 1) s := by
    rw [add_left_comm]
    refine add_le_add le_rfl ((add_le_add l le_rfl).trans ?_)
    rw [← ENNReal.add_div, ← Nat.cast_add]
    gcongr; nlinarith
  by_cases c : ∃ p, x = .hello p
  swap
  · refine mean_le _ fun r hr => ?_
    obtain ⟨a, b⟩ := lawWith_leaves (mild_step tr x (not_exists.1 c)) _ r hr
    exact (risk_le (B := False) a fun f _ => b f).trans (top _ (by simp))
  obtain ⟨p, rfl⟩ := c
  let S : Set Dig := {y | ∃ a ∈ s.procs p, y ∈ s.log.filterMap (named a.i)}
  have few : S.encard ≤ s.log.length := by
    rcases ha : s.procs p with _ | a
    · simp [S, ha]
    · have : S = (s.log.filterMap (named a.i)).toFinset := by ext; simp [S, ha]
      rw [this, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (List.toFinset_card_le _).trans (List.length_filterMap_le ..)
  refine (mean_lawWith_sample_seq ..).trans_le ((mean_mono _ fun y _ => mean_le _ fun r hr => risk_le (B := y ∈ S) ?_ ?_).trans
    ((mean_add_const ..).trans_le (top _ (card_Dig ▸ mean_unif_set S _ few))))
  all_goals
    have : r.1.2 = s ∨ r.1.2 = next s (.hello p y) := lawWith_leaves (P := fun r => r.2 = s ∨ r.2 = next s (.hello p y)) (by
      unfold within; split_ifs
      · cases s.procs p
        exacts [.inl rfl, .inr rfl]
      · exact .inl rfl) _ r hr
  · exact this.elim (fun e => e ▸ Nat.le_succ _) fun e => e ▸ length_next _
  · refine fun f b => this.elim (fun e => e ▸ f) fun e => e ▸ fresh_next _ f fun q z c a ha m => ?_
    cases c; exact b ⟨a, ha, m⟩
theorem risk_run (h : (x : Hook G) → τ → PMF (x.Ans × τ)) (tr : Bytes) (p : Prog (Move G) Move.Reply α) : ∀ n s t,
    Law.Calls (!Move.isAsk ·) p n → mean (lawWith h (p.serve (fun x s => step tr s x) s) t) (fun r => ind (¬ Fresh r.1.2)) ≤ risk n s := by
  induction p using Prog.induction_do with
  | hp a => exact fun n s t _ => (mean_lawWith_pure ..).trans_le le_self_add
  | hs β l k ih => exact fun n s t c => (mean_lawWith_sample_seq ..).trans_le (mean_le _ fun b hb => ih b n s t (c b hb))
  | hc x k ih =>
    intro n s t c
    rw [serve_seq, serve_call, mean_lawWith_seq]
    refine (mean_mono _ fun r _ => ih r.1.1 _ r.1.2 r.2 (c.2 _)).trans ?_
    by_cases a : x.isAsk
    · obtain ⟨y, rfl⟩ : ∃ y, x = .ask y := by cases x <;> simp [Move.isAsk] at a ⊢
      refine mean_le _ fun r hr => ?_
      obtain rfl : r.1.2 = s := lawWith_leaves (P := fun r : _ × Mem G => r.2 = s) (by exact fun _ => rfl) _ r hr
      rfl
    · have l := c.1
      simp only [a, Bool.not_false, Bool.toNat_true] at l ⊢
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
      exact risk_step ..
theorem stales : Stales := fun G w qS 𝒜 E c => by
  refine (chance_le_add _ _ _ (e := (qS : ℝ≥0∞) ^ 2 / 2 ^ 512) (by finiteness) fun i τ h t => ?_).trans_eq (congrArg₂ _ rfl (by simp))
  simp only [desk_run, verdict_seq, judge, verdict_map]
  rw [← mean_add_const]
  refine mean_mono _ fun o _ => (mean_le_add_bad _ (B := fun r => ¬ Fresh r.1.2) (fun _ => mean_ind_le_one ..) fun r _ f =>
    mean_mono _ fun v _ => ind_mono fun e => ⟨e, not_not.1 f⟩).trans (add_le_add le_rfl ((risk_run h _ _ qS _ _ (c i)).trans_eq ?_))
  have : Fresh (Book.State.start : Mem G) := fun l₁ _ _ _ e => by cases l₁ <;> cases e
  rw [risk, ind_neg (not_not.2 this)]
  simp [Book.State.start, sq]
end HelpedWhiteout.Plan
