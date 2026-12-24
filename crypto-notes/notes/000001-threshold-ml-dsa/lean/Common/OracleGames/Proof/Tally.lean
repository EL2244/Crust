import Common.OracleGames.Statement.Tally
import Common.Laws
/-! # The counts of calls count the calls of runs: proofs -/
noncomputable section
namespace Common.Tally
open Classical Function
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

/-- Some path ends in a with c marked calls. -/
def Ends (o : Q → Bool) : Prog Q R α → α → ℕ → Prop
  | .ret b, a, c => a = b ∧ c = 0
  | .draw p k, a, c => ∃ b ∈ p.support, Ends o (k b) a c
  | .ask x k, a, c => ∃ r c', Ends o (k r) a c' ∧ c = c' + (o x).toNat
theorem step (x : Q) (c : ℕ) : (if o x then c + 1 else c) = c + (o x).toNat := by cases o x <;> simp
theorem ends_of_run (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (c : ℕ) :
    ∀ r ∈ (lawWith (tally o h) p (s, c)).support, ∃ d, Ends o p r.1 d ∧ r.2.2 = c + d := by
  induction p generalizing s c with
  | ret a => intro r hr; obtain rfl : r = (a, s, c) := by simpa [lawWith] using hr
             exact ⟨0, ⟨rfl, rfl⟩, rfl⟩
  | draw l k ih =>
    intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨d, e, f⟩ := ih b s c r hb; exact ⟨d, ⟨b, hl, e⟩, f⟩
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    obtain ⟨d, e, f⟩ := ih z.1 z.2 _ r hb
    exact ⟨_, ⟨z.1, d, e, rfl⟩, by rw [f, step]; omega⟩
/-- The host that reads its answers from a list. -/
def reads (ne : ∀ x, Nonempty (R x)) (x : Q) : List ((y : Q) × R y) → PMF (R x × List ((y : Q) × R y))
  | [] => .pure ((ne x).some, [])
  | y :: l => .pure (if e : y.1 = x then e ▸ y.2 else (ne x).some, l)
theorem run_of_ends (ne : ∀ x, Nonempty (R x)) (p : Prog Q R α) (a : α) (d : ℕ) (e : Ends o p a d) :
    ∃ l, ∀ c, (a, [], c + d) ∈ (lawWith (tally o (reads ne)) p (l, c)).support := by
  induction p generalizing d with
  | ret b => obtain ⟨rfl, rfl⟩ := e; exact ⟨[], fun c => by simp [lawWith]⟩
  | draw q k ih =>
    obtain ⟨b, hb, e⟩ := e; obtain ⟨l, h⟩ := ih b d e
    exact ⟨l, fun c => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h c⟩⟩
  | ask x k ih =>
    obtain ⟨r, d, e, rfl⟩ := e; obtain ⟨l, h⟩ := ih r d e
    refine ⟨⟨x, r⟩ :: l, fun c => (PMF.mem_support_bind_iff _ _ _).2 ⟨(r, l, c + (o x).toNat), ?_, ?_⟩⟩
    · simp [tally, reads, step, PMF.pure_map]
    · have := h (c + (o x).toNat); rwa [add_assoc, add_comm (o x).toNat] at this
theorem runs_iff (ne : ∀ x, Nonempty (R x)) (p : Prog Q R α) (P : α → ℕ → Prop) :
    Runs o p P ↔ ∀ a d, Ends o p a d → P a d := by
  refine ⟨fun h a d e => ?_, fun h σ g s r hr => ?_⟩
  · obtain ⟨l, m⟩ := run_of_ends ne p a d e; simpa using h _ _ l _ (m 0)
  · obtain ⟨d, e, f⟩ := ends_of_run g p s 0 r hr; rw [f, zero_add]; exact h _ _ e
theorem ends (ne : ∀ x, Nonempty (R x)) (p : Prog Q R α) : ∃ a d, Ends o p a d := by
  induction p with
  | ret b => exact ⟨b, 0, rfl, rfl⟩
  | draw q k ih => obtain ⟨b, hb⟩ := q.support_nonempty; obtain ⟨a, d, e⟩ := ih b; exact ⟨a, d, b, hb, e⟩
  | ask x k ih => obtain ⟨a, d, e⟩ := ih (ne x).some; exact ⟨a, _, _, d, e, rfl⟩
theorem spends_iff (ne : ∀ x, Nonempty (R x)) (p : Prog Q R α) (n : ℕ) (P : α → ℕ → Prop) :
    Law.Spends o p n P ↔ ∀ a d, Ends o p a d → d ≤ n ∧ P a (n - d) := by
  induction p generalizing n with
  | ret b => simp [Law.Spends, Ends]
  | draw q k ih =>
    simp only [Law.Spends, Ends, ih]
    exact ⟨fun h a d ⟨b, hb, e⟩ => h b hb a d e, fun h b hb a d e => h a d ⟨b, hb, e⟩⟩
  | ask x k ih =>
    simp only [Law.Spends, Ends, ih]
    refine ⟨fun h a d ⟨r, d', e, f⟩ => ?_, fun h => ⟨?_, fun r a d e => ?_⟩⟩
    · have := h.2 r a d' e; have := h.1; subst f
      exact ⟨by omega, by rw [add_comm, ← Nat.sub_sub]; tauto⟩
    · obtain ⟨a, d, e⟩ := ends (o := o) ne (k (ne x).some); have := (h a _ ⟨_, d, e, rfl⟩).1; omega
    · have := h a _ ⟨r, d, e, rfl⟩; exact ⟨by omega, by rw [Nat.sub_sub, add_comm]; exact this.2⟩
theorem calls_spends (p : Prog Q R α) (n : ℕ) : Law.Calls o p n ↔ Law.Spends o p n fun _ _ => True := by
  induction p generalizing n <;> simp only [Law.Calls, Law.Spends, *]
theorem Redrawn.refl (p : Prog Q R α) : Redrawn p p := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact .draw q q ih
  | ask x k ih => exact .ask x ih
theorem redrawn_at {γ : Type} (k : γ → Prog Q R α) (b : γ) {p' : Prog Q R α} (h : Redrawn (k b) p') (c : γ) :
    Redrawn (k c) (update k b p' c) := by
  by_cases e : c = b
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact .refl _
theorem calls_iff (p : Prog Q R α) (n : ℕ) : p.Calls o n ↔ ∀ p', Redrawn p p' → Law.Calls o p' n := by
  constructor
  · intro h p' r
    induction r generalizing n with
    | ret a => trivial
    | draw _ _ _ ih => exact fun b _ => ih b n (h b)
    | ask x _ ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
  · intro h
    induction p generalizing n with
    | ret a => trivial
    | draw q k ih =>
      refine fun b => ih b n fun p' r => ?_
      simpa using h _ (.draw q (.pure b) (redrawn_at k b r)) b (by simp)
    | ask x k ih =>
      refine ⟨(h _ (.refl _)).1, fun b => ih b _ fun p' r => ?_⟩
      simpa using (h _ (.ask x (redrawn_at k b r))).2 b
theorem leaves_iff (p : Prog Q R α) (P : α → Prop) :
    Leaves P p ↔ ∀ p', Redrawn p p' → ∀ a d, Ends o p' a d → P a := by
  constructor
  · intro h p' r
    induction r with
    | ret a => rintro _ _ ⟨rfl, -⟩; exact h
    | draw _ _ _ ih => rintro a d ⟨b, -, e⟩; exact ih b (h b) a d e
    | ask x _ ih => rintro a d ⟨b, d', e, -⟩; exact ih b (h b) a d' e
  · intro h
    induction p with
    | ret a => exact h _ (.refl _) a 0 ⟨rfl, rfl⟩
    | draw q k ih =>
      exact fun b => ih b fun p' r a d e => h _ (.draw q (.pure b) (redrawn_at k b r)) a d ⟨b, by simp, by simpa using e⟩
    | ask x k ih =>
      exact fun b => ih b fun p' r a d e => h _ (.ask x (redrawn_at k b r)) a _ ⟨b, d, by simpa using e, rfl⟩
theorem counters : Counters := fun _ _ _ o p n =>
  ⟨fun ne => ⟨by simp only [calls_spends, spends_iff ne, runs_iff ne, and_true], fun P => by rw [spends_iff ne, runs_iff ne],
    fun P => by simp only [leaves_iff (o := o), runs_iff ne]⟩, calls_iff p n⟩

theorem plain_iff (p : Prog Q R α) (k : ℕ) :
    Law.Plain o p k ↔ NoDraw p ∧ p.Calls (fun _ => true) k ∧ p.Calls (!o ·) 0 := by
  induction p generalizing k with
  | ret a => simp [Law.Plain, NoDraw, Prog.Calls]
  | draw q f ih => simp [Law.Plain, NoDraw]
  | ask x f ih =>
    simp only [Law.Plain, NoDraw, Prog.Calls, ih, forall_and, Nat.zero_sub, Bool.toNat_true, Nat.succ_le_iff]
    cases o x <;> simp; tauto
theorem plain_map (f : α → β) (p : Prog Q R α) (k : ℕ) : Law.Plain o (f <$> p) k ↔ Law.Plain o p k := by
  induction p generalizing k with
  | ret a => rfl
  | draw q g ih => rfl
  | ask x g ih => exact and_congr_right' (and_congr_right' (forall_congr' fun r => ih r _))
theorem leaves_pair (s : σ) (p : Prog Q R α) : Leaves (·.2 = s) ((·, s) <$> p) := by
  induction p with
  | ret a => rfl
  | draw q g ih => exact ih
  | ask x g ih => exact ih
theorem pair_fst {s : σ} {p : Prog Q R (α × σ)} (h : Leaves (·.2 = s) p) : p = (·, s) <$> Prod.fst <$> p := by
  induction p with
  | ret a => cases h; rfl
  | draw q g ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x g ih => exact congrArg _ (funext fun b => ih b (h b))
theorem pointwise_iff (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (k : ℕ) :
    Law.Pointwise o o' k h ↔ ∀ x s, o x → Law.Plain o' (h x s) k ∧ Leaves (·.2 = s) (h x s) := by
  refine forall₃_congr fun x s _ => ⟨fun ⟨f, pl, e⟩ => ?_, fun ⟨pl, l⟩ => ⟨_, (plain_map _ _ _).2 pl, pair_fst l⟩⟩
  rw [e]; exact ⟨(plain_map _ _ _).2 pl, leaves_pair s f⟩
theorem calls_left (p : Prog Q' R' α) (f : α → Prog (Q' ⊕ Q) (Two R' R) β) (c : Q → Bool) (n : ℕ) :
    Law.Calls (Sum.elim o' c) ((left p).bind f) n ↔ Law.Spends o' p n fun a m => Law.Calls (Sum.elim o' c) (f a) m := by
  induction p generalizing n with
  | ret a => rfl
  | draw q g ih => exact forall₂_congr fun b _ => ih b n
  | ask x g ih => exact and_congr_right' (forall_congr' fun r => ih r _)
theorem own_iff (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (k : ℕ) :
    Law.Own o o' h p s k ↔ Law.Calls (Sum.elim o' fun _ => false) (p.serve (opened o h) s) k := by
  induction p generalizing s k with
  | ret a => rfl
  | draw q g ih => exact forall₂_congr fun b _ => ih b s k
  | ask x g ih =>
    rw [Law.Own, Prog.serve, opened]; split_ifs
    · exact (forall_congr' fun r => ih r s k).trans (and_iff_right (Nat.zero_le _)).symm
    · simp only [calls_left, ih]
theorem hosts : Hosts := fun _ _ _ _ _ _ _ _ h p k => ⟨plain_iff p k, pointwise_iff h k, fun s => own_iff h p s k⟩

theorem coin_plain (p : Coin.Prog Q R α) (k : ℕ) : Plain o p k ↔ Law.Plain o (ofCoins p) k := by
  induction p generalizing k <;> simp only [Plain, Law.Plain, ofCoins, *]
theorem coin_spends (p : Coin.Prog Q R α) (k : ℕ) (P) : Spends o p k P ↔ Law.Spends o (ofCoins p) k P := by
  induction p generalizing k <;> simp [Spends, Law.Spends, ofCoins, *]
theorem of_map (f : α → β) (p : Coin.Prog Q R α) : ofCoins (f <$> p) = f <$> ofCoins p := by
  induction p with
  | ret a => rfl
  | coin n g ih => exact congrArg _ (funext ih)
  | ask x g ih => exact congrArg _ (funext ih)
theorem coin_fst {s : σ} {p : Coin.Prog Q R (α × σ)} (h : Leaves (·.2 = s) (ofCoins p)) : p = (·, s) <$> Prod.fst <$> p := by
  induction p with
  | ret a => cases h; rfl
  | coin q g ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x g ih => exact congrArg _ (funext fun b => ih b (h b))
theorem coins : Coins := fun _ _ _ _ _ _ o o' h p k => by
  refine ⟨?_, coin_plain p k, coin_spends p k, ?_, fun s => ?_⟩
  · induction p generalizing k <;> simp only [Coin.Prog.Calls, Prog.Calls, ofCoins, *]
  · rw [pointwise_iff]
    refine forall₃_congr fun x s _ => ⟨fun ⟨f, pl, e⟩ => ?_, fun ⟨pl, l⟩ => ⟨_, ?_, coin_fst l⟩⟩
    · rw [e, of_map]; exact ⟨(plain_map _ _ _).2 ((coin_plain _ _).1 pl), leaves_pair s _⟩
    · rwa [coin_plain, of_map, plain_map]
  · induction p generalizing s k <;> simp [Own, Law.Own, ofCoins, coin_spends, *]

theorem small : Small := by
  refine ⟨by simp [mixed, Prog.Calls], by simp [mixed, Law.Calls], by simp [ghost, Prog.Calls, Law.Calls],
    by simp [NoDraw], by simp [NoDraw, sample], fun _ _ _ p h g => ?_⟩
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw q k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
end Common.Tally
