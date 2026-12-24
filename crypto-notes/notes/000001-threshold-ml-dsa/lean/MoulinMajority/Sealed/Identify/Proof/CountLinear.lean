import MoulinMajority.Sealed.Identify.Proof.Count
/-! # A batch has at most 32 phases that use attempts, so the counts of the coordinator are linear in the batches -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Few
open Classical Finset Function Common Common.Threshold
variable {G : Setup} {V S O Q α β γ : Type} {R : Q → Type} {D : Form G V}

/-- Each result of the program meets P. -/
def Yields (P : β → Prop) : Program S β → Prop | .done b => P b | .fail => True | .step _ k => ∀ r, Yields P (k r)
theorem Yields.bind {P : α → Prop} {P' : β → Prop} {p : Program S α} {f : α → Program S β} (h : Yields P p) (u : ∀ a, P a → Yields P' (f a)) : Yields P' (p >>= f) := by
  show Yields P' (p.bind f)
  induction p with
  | done a => exact u a h
  | fail => trivial
  | step c k ih => exact fun r => ih r (h r)
theorem Yields.any (p : Program S α) : Yields (fun _ => True) p := by
  induction p with
  | done a => trivial
  | fail => trivial
  | step c k ih => exact ih
theorem Yields.last {P : β → Prop} {p : Program S α} {f : α → Program S β} (u : ∀ a, Yields P (f a)) : Yields P (p >>= f) := (Yields.any p).bind fun a _ => u a
theorem Yields.par {P : β → Prop} (p : Program S α) : ∀ {q : Program S β}, Yields P q → Yields (fun z => P z.2) (p.par q) := by
  induction p with
  | done a => intro q h; rw [Program.par]; exact h.bind fun _ v => v
  | fail => intro q _; cases q <;> trivial
  | step c k ih =>
    intro q h
    cases q with
    | done b => rw [Program.par]; exact Yields.last fun _ => h
    | fail => trivial
    | step c' k' => exact fun r => ih _ (h _)
theorem yields_batch [AddCommGroup S] [Module Moulin.Fp S] [One S] (r : Moulin.Proof.Row) (kept e : ℕ → S) (K live) :
    Yields (fun out => ∀ τ, out.revealed τ ≠ none → τ < K) (batchProgram r kept e K live) := by
  refine (Yields.par (P := fun coin : ℕ → Option (ℕ → S) => ∀ τ, coin τ ≠ none → τ < K) _ (.last fun _ => .last fun _ => .last fun _ τ h => ?_)).bind fun z h τ u => h τ fun v => u ?_
  · by_contra c; exact h (if_neg c)
  · show Option.map _ (z.2 τ) = none; rw [v]; rfl
/-- Each result of the steps meets P. -/
def Gives (P : β → Prop) : PartySteps G O Q R β → Prop
  | .done b => P b | .fail => True | .send _ k => ∀ r l, Gives P (k r l) | .ask _ k => ∀ y, Gives P (k y)
theorem Gives.bind {P : α → Prop} {P' : β → Prop} {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : Gives P p) (u : ∀ a, P a → Gives P' (f a)) :
    Gives P' (p >>= f) := by
  show Gives P' (p.bind f)
  induction p with
  | done a => exact u a h
  | fail => trivial
  | send c k ih => exact fun r l => ih r l (h r l)
  | ask c k ih => exact fun r => ih r (h r)
theorem Gives.any (p : PartySteps G O Q R α) : Gives (fun _ => True) p := by
  induction p with
  | done a => trivial
  | fail => trivial
  | send c k ih => exact ih
  | ask c k ih => exact ih
theorem Gives.last {P : β → Prop} {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (u : ∀ a, Gives P (f a)) : Gives P (p >>= f) :=
  (Gives.any p).bind fun a _ => u a
theorem gives_openings {P : β → Prop} (Pl : Plan) (t : Task G) (i) (p : Program Affine β) : ∀ c seen m x, Yields P p → Gives (fun y => P y.1) (Pl.openings t i p c seen m x) := by
  induction p with
  | done b => exact fun _ _ _ _ => id
  | fail => exact fun _ _ _ _ _ => trivial
  | step c k ih => exact fun _ _ _ _ h _ _ => ih _ _ _ _ _ (h _)
attribute [local irreducible] Yields in
theorem gives_party (S' : Finset (Party G)) (key K i) : let t : Task G := .batch S' key K
    Gives (fun κ => ∀ τ, κ.revealed τ ≠ none → τ < K.attempts) (t.plan.party t i) := by
  refine .last fun _ => ?_
  split
  · refine .last fun _ => .last fun _ => .last fun _ => .last fun _ => .last fun _ => .last fun _ => .last fun _ τ h => ?_
    by_contra c; exact h (by show Option.map _ (ite _ _ _) = none; rw [if_neg (by exact c)]; rfl)
  · refine .last fun _ => ?_
    split
    · refine .last fun _ => .last fun _ => Gives.bind (P := fun y : Outputs Affine × List OpenedRelation × ℕ => ∀ τ, y.1.revealed τ ≠ none → τ < K.attempts) ?_ fun _ h => .last fun _ => .last fun _ => h
      refine gives_openings (P := fun out : Outputs Affine => ∀ τ, out.revealed τ ≠ none → τ < K.attempts) _ _ _ _ _ _ _ _ ?_
      exact yields_batch _ _ _ K.attempts _
    · exact .last fun _ _ h => (h rfl).elim

/-- Each result of the coordinator's code meets P. -/
structure Closes (p : Coordinator D α) (P : α → Prop) : Prop where out : ∀ h, Leaves (fun r => P r.1) (p h)
variable {P : α → Prop} {T : β → Prop}
theorem leaves_last {p : Prog Q R α} {f : α → Prog Q R β} (u : ∀ a, Leaves T (f a)) : Leaves T (p >>= f) := by
  induction p with
  | ret a => exact u a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem Closes.last {p : Coordinator D α} {f : α → Coordinator D β} (u : ∀ x, Closes (f x) T) : Closes (p >>= f) T :=
  ⟨fun z => leaves_last (p := p z) fun r => (u r.1).out r.2⟩
theorem Closes.ret {x : α} (h : P x) : Closes (pure x : Coordinator D α) P := ⟨fun _ => h⟩
theorem Closes.map {p : Coordinator D α} {f : α → β} (h : ∀ x, T (f x)) : Closes (f <$> p) T := ⟨fun z => leaves_last (p := p z) fun r => h r.1⟩
theorem Closes.ite {u : Prop} {_ : Decidable u} {p q : Coordinator D α} (h : Closes p P) (h' : Closes q P) : Closes (if u then p else q) P := by
  split_ifs; exacts [h, h']
theorem pay_with {w : Q → ℕ} {p : Prog Q R α} : ∀ {n}, Pay w p n (fun _ => True) → Leaves P p → Pay w p n P := by
  induction p with
  | ret a => exact fun _ => id
  | draw q k ih => exact fun h u b m => ih b (h b m) (u b)
  | ask x k ih => exact fun h u => ⟨h.1, fun r => ih r (h.2 r) (u r)⟩
variable {o s a n m : ℕ}
theorem _root_.MoulinMajority.Sealed.Identify.Cost.on {p : Coordinator D α} {f : α → Coordinator D β} (h : Cost o s a p n) (u : Closes p P) (h' : ∀ x, P x → Cost o s a (f x) m) :
    Cost o s a (p >>= f) (n + m) := ⟨fun z => Pay.bind (p := p z) (pay_with (h.out z) (u.out z)) fun r v => (h' r.1 v).out r.2⟩
variable (dec : Reader G) (t : Task G)
theorem closes_early {F : PrepResult G → Prop} (key c) (p : PreCommit G (PrepResult G)) : ∀ h x, Gives F p →
    Closes (early (D := D) dec t key c p h x) fun y => ∀ z, y = .inr z → F z.1 := by
  induction p with
  | done κ => exact fun _ _ u => .ret fun _ e => by cases e; exact u
  | fail => exact fun _ _ _ => .map fun _ => nofun
  | ask z => exact z.elim
  | send u f ih =>
    intro h x e
    rw [early]
    extract_lets j₁
    have u₁ (y) : Closes (j₁ y) fun y => ∀ z, y = .inr z → F z.1 := by
      rcases y with y | ⟨h', m⟩
      · exact .ret nofun
      simp -zeta only [j₁]
      extract_lets b j₂
      have u₂ (r) : Closes (j₂ r) fun y => ∀ z, y = .inr z → F z.1 := by
        simp -zeta only [j₂]
        extract_lets v v' j₃
        have u₃ (names) : Closes (j₃ names) fun y => ∀ z, y = .inr z → F z.1 :=
          .ite (.ret nofun) (.last fun y => .ite (.map fun _ => nofun) (ih _ _ _ _ (e _ _)))
        exact .ite (.last u₃) (.last u₃)
      refine .ite (.last u₂) (.ite (.last u₂) ?_)
      clear_value j₂
      split <;> exact .last u₂
    exact .last fun w => .ite (.last u₁) (.last u₁)
theorem closes_late {F : β → Prop} (i c phase) (p : PostCommit G β) : ∀ h x opens due, Gives F p →
    Closes (late (D := D) dec t i c phase p h x opens due) fun y => ∀ b h, y = .inr (some b, h) → F b := by
  induction p with
  | done b => exact fun _ _ _ _ u => .last fun _ => .ret fun _ _ e => by split_ifs at e; cases e; exact u
  | fail => exact fun _ _ _ _ u => .last fun _ => .ret fun _ _ e => by split_ifs at e; cases e
  | ask z g ih => exact fun _ _ _ _ u => .last fun y => ih y _ _ _ _ (u y)
  | send u g ih =>
    intro h x opens due e
    rw [late]
    extract_lets j₁
    have u₁ (y) : Closes (j₁ y) fun y => ∀ b h, y = .inr (some b, h) → F b := by
      rcases y with y | m
      · exact .ret nofun
      simp only [j₁]
      refine .ite (.ret nofun) ?_
      split
      swap; · exact .ret nofun
      exact .ite (.ret nofun) (.last fun _ => ih _ _ _ _ _ _ (e _ _))
    exact .last fun w => .ite (.last u₁) (.last u₁)
/-- At most k attempts are left. -/
def Left (p : ReadyBatch) (k : ℕ) : Prop := ∃ u : Finset ℕ, #u ≤ k ∧ ∀ τ, p.image τ ≠ none → τ ∈ u
theorem few_phases (h : Record G) (pub i c) (n : ℕ) : ∀ p signed k, Left p k →
    Cost o s a (phases (D := D) dec t pub i c h n p signed) (k * (8 * unit G o s a) + unit G o s a) := by
  have small := small_le (G := G) (o := o) (s := s) (a := a)
  induction n with
  | zero => exact fun _ _ _ _ => .ret _
  | succ n ih =>
    intro p signed k ⟨u, few, mem⟩
    rw [phases]
    refine ((cost_ask _).bind (m := k * (8 * unit G o s a) + unit G o s a - a) fun _ => ?_).up (by omega)
    split
    swap; · exact .ret _
    rename_i ts m e
    obtain ⟨ne, -, all⟩ := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
    obtain ⟨τ, mτ⟩ := List.exists_mem_of_ne_nil _ ne
    have one := card_erase_add_one (mem τ (all τ mτ))
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ((cost_late dec t i c _ 6 _ 0 1024 _ _ _ _ (within_signing _ _ _) (calm_signing _ _ _ _ _)).bind
      (m := a + (k * (8 * unit G o s a) + unit G o s a)) fun y => ?_).up (by rw [Nat.add_mul, Nat.one_mul]; omega)
    split
    · exact .ret _
    refine (cost_ask _).bind fun _ => ih _ _ _ ⟨u.erase τ, by omega, fun x v => ?_⟩
    dsimp only at v
    split_ifs at v with w
    · exact (v rfl).elim
    · exact mem_erase.2 ⟨fun q => w (q ▸ mτ), mem x v⟩
theorem few_batch (pub S i key) {K : Size} (hK : 4 ≤ K.attempts) (hK' : K.attempts ≤ 32) (n) :
    Cost o s a (batch (D := D) dec pub S i key K n) (281 * unit G o s a) := by
  have first : Within 18 1 (match (Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i with | .send _ k => k {} 0 | p => p) fun _ _ => True :=
    (within_party (t := .batch S.toFinset key K) rfl hK i).2 {} 0
  have shows : Gives (fun κ => ∀ τ, κ.revealed τ ≠ none → τ < K.attempts)
      (match (Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i with | .send _ k => k {} 0 | p => p) := gives_party S.toFinset key K i {} 0
  unfold batch; dsimp only
  refine ((cost_ask _).bind fun _ => (cost_modify _).free fun _ => (cost_gather ..).bind fun _ => .ite (.ret _) ((cost_point _).bind fun _ =>
    (cost_point _).bind fun _ => (cost_point _).bind fun _ => (cost_early dec _ key _ _ 1 _ _ first).on (closes_early dec _ key _ _ _ _ shows)
      (m := 1024 * o + ((2 - 0) * unit G o s a + unit G o s a) + (32 * (8 * unit G o s a) + unit G o s a)) fun y hy => ?_)).up ?_
  · split
    swap; · exact .ret _
    refine (cost_late dec _ i _ _ 2 _ 0 1024 _ _ _ _ (within_load _ _ _) (calm_loading _ _ _ _ _)).on
      (closes_late (F := (Left · 32)) dec _ i _ _ _ _ _ _ _ (.last fun _ => .last fun _ => ⟨range 32, by simp, fun τ v => mem_range.2 ((hy _ rfl τ fun q => v ?_).trans_le hK')⟩))
      fun y v => ?_
    · show Option.map _ _ = none; rw [q]; rfl
    split
    exacts [few_phases dec _ _ _ _ _ _ _ _ _ (v _ _ rfl), .ret _]
  · have := small_le (G := G) (o := o) (s := s) (a := a); have := give_le (G := G) (o := o) (s := s) (a := a)
    omega
theorem few_lifetime (pub key) {K} (hK : 4 ≤ K) (hK' : K ≤ 32) (n : ℕ) : ∀ p, Cost o s a (lifetime (D := D) dec pub key K n p) (n * (282 * unit G o s a)) := by
  induction n with
  | zero => exact fun _ => .ret _
  | succ n ih =>
    intro p
    rw [lifetime]
    refine ((cost_ask _).bind (m := 281 * unit G o s a + n * (282 * unit G o s a)) fun _ => ?_).up ?_
    · split
      swap; · exact .ret _
      exact (few_batch dec pub _ _ key (by dsimp only; split_ifs <;> omega) (by dsimp only; split_ifs <;> omega) n).bind fun _ => (ih _).last
    · have := small_le (G := G) (o := o) (s := s) (a := a)
      rw [Nat.add_mul, Nat.one_mul]; omega
end MoulinMajority.Sealed.Identify.Few
