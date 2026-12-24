import OutsideTables.Statement.Sampled
import MoulinTables.Proof.Sampled.Figures

/-! # What a call beside Commit leaves as it is, and draws that move out of a loop -/
noncomputable section
namespace OutsideTables.Sampled
open Common Common.KeyOnly Function Classical
open MoulinCores.Joined (Below)
open MoulinTables (Name Split)
open Finset hiding image
open scoped ENNReal

abbrev Ends {Q α : Type} {R : Q → Type} (P : α → Prop) (c : Prog Q R α) : Prop := MoulinCores.Joined.Leaves P c
theorem ends_pure {Z β : Type} {Y : Z → Type} {P : β → Prop} {b : β} (h : P b) : Ends P (pure b : Prog Z Y β) := h
theorem mono {Z β : Type} {Y : Z → Type} {P P' : β → Prop} {c : Prog Z Y β} (h : Ends P c) (i : ∀ b, P b → P' b) : Ends P' c := by
  have := h.bind (P' := P') (f := pure) i
  rwa [bind_pure] at this

section Loops
variable {Q α β γ : Type} {Y : Q → Type} {k k' : ℝ≥0∞}
theorem below_refl (c : Prog Q Y α) : Below 1 c c := fun _ _ _ _ => (one_mul _).ge
theorem below_le {c c' : Prog Q Y α} (h : Below k c c') (e : k ≤ k') : Below k' c c' := fun τ g t φ => (h τ g t φ).trans (mul_le_mul_left e _)
theorem below_after (c : Prog Q Y α) {f f' : α → Prog Q Y β} (h : ∀ a, Below k (f a) (f' a)) : Below k (c >>= f) (c >>= f') := fun τ g t φ => by
  rw [mean_lawWith_seq, mean_lawWith_seq, ← mean_mul]
  exact mean_mono _ fun r _ => h r.1 τ g r.2 φ
theorem below_swap (c : Prog Q Y α) (d : PMF β) (f : α → β → Prog Q Y γ) :
    Below 1 (c >>= fun a => sample d >>= f a) (sample d >>= fun b => c >>= fun a => f a b) := fun τ g t φ => by
  simp only [one_mul, mean_lawWith_seq, mean_lawWith_sample]
  exact (mean_comm _ _ _).le
theorem mean_draw {τ : Type} (d : PMF β) (f : β → Prog Q Y α) (g : (x : Q) → τ → PMF (Y x × τ)) (t : τ) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith g (sample d >>= f) t) φ = mean d fun δ => mean (lawWith g (f δ) t) φ := by rw [lawWith_sample_seq, mean_bind]
theorem below_each (μ : PMF β) (n : ℕ) (k : Fin n → ℝ≥0∞) (c : Fin n → Prog Q Y α) (c' : Fin n → β → Prog Q Y α)
    (h : ∀ i, Below (k i) (c i) (sample μ >>= c' i)) :
    Below (∏ i, k i) (each n c) (sample (each n fun _ => μ) >>= fun δ => each n fun i => c' i (δ i)) := by
  induction n with
  | zero =>
    intro τ g t φ
    simp only [univ_eq_empty, prod_empty, one_mul, each, mean_lawWith_seq, mean_lawWith_sample, mean_const, le_refl]
  | succ n ih =>
    have ih := ih (fun i => k i.succ) (fun i => c i.succ) (fun i => c' i.succ) fun i => h i.succ
    rw [Fin.prod_univ_succ, each_succ]
    refine ((h 0).left _).trans (fun τ g t φ => ?_)
    let join (a : α) (v : Fin n → α) : Prog Q Y (Fin (n + 1) → α) := pure (Fin.cons (α := fun _ => α) a v)
    have one (a : α) : Below (∏ i : Fin n, k i.succ) (each n (fun i => c i.succ) >>= join a)
        (sample (each n fun _ => μ) >>= fun δ => each n (fun i => c' i.succ (δ i)) >>= join a) := by
      have := ih.left (join a)
      rwa [LawfulMonad.bind_assoc] at this
    have step (b : β) := (below_after (c' 0 b) one).trans (below_swap (c' 0 b) (each n fun _ => μ) fun a δ => each n (fun i => c' i.succ (δ i)) >>= join a)
    rw [LawfulMonad.bind_assoc, mean_draw μ, mean_draw (each (n + 1) fun _ => μ), Ladder.each_succ', mean_bind, ← mean_mul]
    refine mean_mono _ fun b _ => (step b τ g t φ).trans (le_of_eq ?_)
    rw [mul_one, mean_draw, mean_map]
    simp only [each_succ, Fin.cons_zero, Fin.cons_succ, join]
/-- One column of a table of independent draws may be drawn again. -/
theorem mean_column {n m : ℕ} (μ : PMF β) (a : Fin m) (ψ : (Fin n → Fin m → β) → ℝ≥0∞) : mean (each n fun _ => each m fun _ => μ) ψ =
    mean (each n fun _ => each m fun _ => μ) fun δ => mean (each n fun _ => μ) fun v => ψ fun i => update (δ i) a (v i) := by
  have e : (each m fun _ => μ) = (each m fun _ => μ).bind fun w => μ.map (update w a) := ext_mean fun g => by
    rw [mean_each_update _ a, mean_bind, mean_comm]; simp only [mean_map]
  conv_lhs => rw [e]
  rw [Ladder.each_bind (fun _ => each m fun _ => μ) fun _ w => μ.map (update w a), mean_bind]
  refine mean_congr _ fun δ _ => ?_
  rw [Ladder.each_map n (fun _ => μ) fun i => update (δ i) a, mean_map]
theorem prod_le_pow {F : ℝ≥0∞} (one : 1 ≤ F) (n A : ℕ) : ∏ i : Fin n, (if i.val < A then F else 1) ≤ F ^ A := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  refine pow_le_pow_right₀ one ((card_le_card_of_injOn (t := range A) (·.val) (fun i hi => ?_) fun _ _ _ _ e => Fin.ext e).trans (card_range A).le)
  simpa using hi
end Loops

variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}
/-- The commits stay, and so do the filed requests. -/
def Calm (B B' : Book p) : Prop := B'.committed = B.committed ∧ B'.tries = B.tries ∧ ∀ b x, B.orders b = some x → B'.orders b = some x
theorem Calm.refl (B : Book p) : Calm B B := ⟨rfl, rfl, fun _ _ h => h⟩
theorem calm {B B' : Book p} (a : B'.committed = B.committed) (b : B'.tries = B.tries) (c : B'.orders = B.orders) : Calm B B' := ⟨a, b, fun _ _ h => c ▸ h⟩
theorem calm_onList (B : Book p) (j n) {f : Open p → Option (Book p)} (h : ∀ o B', f o = some B' → Calm B B') : Calm B (B.onList j n f).2 := by
  unfold Book.onList
  cases B.lists j n with
  | none => exact .refl B
  | some o =>
    simp only [Option.elim_some]
    cases e : f o with
    | none => exact calm rfl rfl rfl
    | some B' => exact h o B' e
theorem leaves_act (gate) (k : Public) (B : Book p) {x : Call p} (hx : ∀ a s, x ≠ .commit a s) : Ends (fun o => Calm B o.2) (B.act C Cs cap gate k x) := by
  have pick {t : Prop} {_ : Decidable t} {A B' : Book p} (e : (if t then some A else none) = some B') (h : Calm B A) : Calm B B' := by
    split_ifs at e
    exact Option.some.inj e ▸ h
  cases x with
  | commit a s => exact (hx a s rfl).elim
  | key | drop | close | restart => exact (calm rfl rfl rfl)
  | nonce | kit => simp only [Book.act]; split_ifs; exacts [(calm rfl rfl rfl), .map (.all _ fun _ => by exact calm rfl rfl rfl)]
  | plus => exact .map (.all _ fun _ => by exact calm rfl rfl rfl)
  | order b x =>
    show Calm B (if _ then _ else _ : Prop × Book p).2
    split_ifs with g
    · refine ⟨rfl, rfl, fun b' y e => ?_⟩
      have : b' ≠ b := fun c => by simp [c, g] at e
      simpa [this] using e
    · exact (calm rfl rfl rfl)
  | draw | join | take => simp only [Book.act]; split_ifs <;> exact calm rfl rfl rfl
  | list j n msg pairs named =>
    simp only [Book.act]
    split_ifs
    exacts [.map (.all _ fun _ => by exact calm rfl rfl rfl), (calm rfl rfl rfl), (calm rfl rfl rfl)]
  | seeds | «open» | respond => exact calm_onList B _ _ fun o B' e => pick e (calm rfl rfl rfl)
  | mask j n i =>
    have shut : Calm B (B.close j n) := calm rfl rfl rfl
    simp only [Book.act]
    cases B.lists j n with
    | none => exact ends_pure (.refl B)
    | some o =>
      simp only [Option.elim_some]
      split
      · split_ifs
        swap
        · exact ends_pure shut
        generalize OutsideTables.pick k o.list _ i = c
        refine .after c fun π => ?_
        cases π with
        | none => exact ends_pure shut
        | some π =>
          show Ends _ (Option.elim (B.records n) _ _)
          cases B.records n with
          | none => exact ends_pure (calm rfl rfl rfl)
          | some r =>
            simp only [Option.elim_some]
            split_ifs
            · exact .map (.all _ fun _ => by exact calm rfl rfl rfl)
            · exact ends_pure (calm rfl rfl rfl)
      · exact ends_pure shut
  | answer j n i =>
    refine calm_onList B _ _ fun o B' e => ?_
    split at e
    · exact pick e (calm rfl rfl rfl)
    · cases e
  | «show» j n i b => exact calm_onList B _ _ fun o B' e => pick e (by cases b <;> exact calm rfl rfl rfl)
  | ask n i =>
    simp only [Book.act]
    cases B.records n with
    | none => exact (calm rfl rfl rfl)
    | some r =>
      simp only [Option.elim_some]
      cases r.masks i with
      | none => exact (calm rfl rfl rfl)
      | some y => exact .ite (fun _ => .map (.all _ fun _ => by exact calm rfl rfl rfl)) (by exact calm rfl rfl rfl)
  | spend j y => show Calm B _; split <;> exact (calm rfl rfl rfl)
theorem leaves_step (gate) (B : Book p) {x : Call p} (hx : ∀ a s, x ≠ .commit a s) : Ends (fun o => Calm B o.2) (Book.step C Cs cap gate x B) := by
  unfold Book.step
  split
  · exact leaves_act _ _ B hx
  · split
    · split_ifs; exacts [Calm.refl B, .map (.all _ fun _ => by exact calm rfl rfl rfl)]
    · exact Calm.refl B

variable (C cap) in
/-- The book after a commit. -/
def counted (B : Book p) (n : Name) (s : Split p.helpers) : Book p :=
  if B.key ≠ none ∧ .attempt n ∈ B.made ∧ n ∉ B.committed ∧ B.tries < cap ∧ s.Sums C n then
    { B with committed := insert n B.committed, tries := B.tries + 1 } else B
/-- Committed attempts are counted, up to the cap. -/
def Few (cap : ℕ) (B : Book p) : Prop := B.committed.Finite ∧ B.committed.ncard ≤ B.tries ∧ B.tries ≤ cap
theorem counted_keeps (s : ℕ → Split p.helpers) (g : ℕ → Name) : ∀ (l : List ℕ) (B : Book p), Few cap B →
    let B' := l.foldl (fun B i => counted C cap B (g i) (s i)) B
    Few cap B' ∧ B.committed ⊆ B'.committed ∧ B'.orders = B.orders
  | [], _, h => ⟨h, le_rfl, rfl⟩
  | i :: l, B, h => by
    have one : Few cap (counted C cap B (g i) (s i)) ∧ B.committed ⊆ (counted C cap B (g i) (s i)).committed ∧
        (counted C cap B (g i) (s i)).orders = B.orders := by
      unfold counted
      split_ifs with c
      · exact ⟨⟨h.1.insert _, (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ h.2.1), c.2.2.2.1⟩, Set.subset_insert _ _, rfl⟩
      · exact ⟨h, le_rfl, rfl⟩
    obtain ⟨a, b, c⟩ := counted_keeps s g l _ one.1
    exact ⟨a, one.2.1.trans b, c.trans one.2.2⟩

end OutsideTables.Sampled
