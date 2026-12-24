import LargeTables.Statement.Sampled
import MoulinTables.Proof.Sampled.Games

/-! # The sampler and the start, over the ideal steps -/
noncomputable section
namespace LargeTables.Signer.Sampling
open Common Common.KeyOnly Function Classical
open MoulinTables (Shares Shift)
open MoulinCores (Costs costs_iff)
open MoulinCores.Joined (Below below_serve)
open Finset hiding image
open scoped ENNReal

theorem Under.one_le {σ ν μ F} (h : Under σ ν μ F) : 1 ≤ ENNReal.ofReal F := (h (fun _ => none, fun _ => none)).one_le
/-- All parties at once. -/
theorem Under.all {σ ν μ F} (h : Under σ ν μ F) {N : ℕ} (C : Finset (Fin N)) (a : Fin N → Shares) :
    RatioLe (.ofReal F ^ N) (each N fun j => if j ∈ C then pure 0 else ν (a j))
      ((each N fun _ => μ).bind fun δ => each N fun j => if j ∈ C then pure 0 else exactNoise σ (a j) (δ j)) := by
  rw [← Ladder.each_bind (fun _ => μ) fun j δ => if j ∈ C then pure 0 else exactNoise σ (a j) δ]
  refine ratioLe_each_pow _ fun j => ?_
  split_ifs
  · exact .of_eq (PMF.bind_const _ _).symm (Under.one_le h)
  · exact h _

variable {p : Profile} {α : Type} (C : Finset p.Party) (Q : ℕ) (key : Key)
abbrev Ans : Bytes ⊕ Call p → Type := Two (fun _ => Out) Call.Reply
def hostOf (g : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)) : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (g x V)
/-- The preparers and the vault as one host. -/
def whole (g : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)) : (x : Bytes ⊕ Call p) → Book p × Vault p → P (Ans x × Book p × Vault p)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step C Q x s.1).serve (hostOf g) s.2
def shifted (s : Split p) (δ : p.Party → Shift) : Split p := { s with move₁ := fun j => (δ j).1, move₂ := fun j => (δ j).2 }
def relay (μ : PMF Shift) : (x : Bytes ⊕ Call p) → Adversary p (Ans x)
  | .inr (.commit a s) => do call (R := Ans) (.inr (.commit a (shifted s (← sample (each p.N fun _ => μ)))))
  | x => call (R := Ans) x
def ending (r : (Bytes × Sig) × Book p × Vault p) : P Prop :=
  accepts call 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ r.2.1.key ≠ none ∧ r.1.1 ∉ r.2.1.signed)
theorem moving_eq (μ) (A : Adversary p α) : LargeTables.moving μ A = A.via (relay μ) := by
  unfold LargeTables.moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | x
  · rfl
  · cases x <;> rfl
theorem around_serve (g) (A : Adversary p α) : (LargeTables.around C Q A).serve (hostOf g) {} =
    (fun r => ((r.1, r.2.1), r.2.2)) <$> A.serve (whole C Q g) ({}, {}) := by
  rw [LargeTables.around, serve_serve_pair]
  refine congrArg _ (congrArg (fun h => Prog.serve h A _) (funext₂ ?_))
  rintro (x | x) s
  · simp only [LargeTables.hash, serve_map, serve_call, hostOf, whole, Functor.map_map]
  · rfl
theorem game_eq (A : Adversary p (Bytes × Sig)) : LargeTables.game C Q A =
    sample (ideal Stock.key) >>= fun key => A.serve (whole C Q (Vault.answer key)) ({}, {}) >>= ending key := by
  rw [LargeTables.game]
  refine congrArg _ (funext fun key => ?_)
  have e : LargeTables.keeper (p := p) key = hostOf (Vault.answer key) := funext₂ fun x _ => by cases x <;> rfl
  rw [e, around_serve, bind_map_left]; rfl
theorem shown_eq {W : Type} (ν) (start : PMF (Key × W)) (A : W → Adversary p (Bytes × Sig)) : LargeTables.gameShown ν C Q start A =
    sample start >>= fun x => (A x.2).serve (whole C Q (Vault.sampled ν x.1)) ({}, {}) >>= ending x.1 := by
  rw [LargeTables.gameShown]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨key, w⟩ := x
  have e := around_serve C Q (Vault.sampled ν key) (A w)
  refine (congrArg₂ _ ((congrArg (fun h => Prog.serve h _ _) (funext₂ ?_)).trans e) rfl).trans (by
    show (_ >>= _ : P Prop) = _
    rw [bind_map_left]; rfl)
  rintro (x | x) s <;> rfl

def Commits : Ask p → Prop | .commit .. => True | _ => False
/-- The program makes no commit, and keeps the count of attempts. -/
def Quiet (n : ℕ) {β : Type} : Code p (β × Book p) → Prop
  | .ret r => r.2.tries = n
  | .draw _ k => ∀ b, Quiet n (k b)
  | .ask (.inl _) k => ∀ r, Quiet n (k r)
  | .ask (.inr x) k => ¬ Commits x ∧ ∀ r, Quiet n (k r)
/-- The program makes no commit. -/
def Idle {β : Type} : Code p β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Idle (k b)
  | .ask (.inl _) k => ∀ r, Idle (k r)
  | .ask (.inr x) k => ¬ Commits x ∧ ∀ r, Idle (k r)
variable {C Q}
theorem Idle.bind {β γ : Type} {c : Code p β} {f : β → Code p γ} (h : Idle c) (hf : ∀ b, Idle (f b)) : Idle (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x; exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Idle.mapped {β γ : Type} {c : Code p β} {f : β → γ} (h : Idle c) : Idle (f <$> c) := h.bind (f := fun b => pure (f b)) fun _ => trivial
theorem Idle.then {β γ : Type} {n} {c : Code p β} {f : β → Code p (γ × Book p)} (h : Idle c) (hf : ∀ b, Quiet n (f b)) : Quiet n (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x; exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Idle.map {β γ : Type} {n} {c : Code p β} {f : β → γ × Book p} (h : Idle c) (hf : ∀ b, (f b).2.tries = n) : Quiet n (f <$> c) :=
  h.then (f := fun b => pure (f b)) hf
theorem idle_vault {x : Ask p} (h : ¬ Commits x) : Idle (LargeTables.vault x) := ⟨h, fun _ => trivial⟩
theorem idle_pure {β : Type} (b : β) : Idle (pure b : Code p β) := trivial
theorem idle_hash (x) : Idle (LargeTables.hash (p := p) x) := fun _ => trivial
theorem idle_each {β : Type} {n : ℕ} {f : Fin n → Code p β} (h : ∀ i, Idle (f i)) : Idle (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem idle_mapM {β γ : Type} {f : γ → Code p β} (h : ∀ i, Idle (f i)) (l : List γ) : Idle (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => trivial
attribute [local irreducible] each Idle in
theorem idle_pick (k l κ i) : Idle (LargeTables.pick (p := p) k l κ i) := by
  unfold LargeTables.pick
  split
  · exact idle_pure _
  · refine (idle_vault id).bind fun y => Idle.bind ?_ fun mu => Idle.mapped (idle_each fun _ => Idle.mapped ?_)
    · exact (idle_hash _).bind fun _ => (idle_hash _).bind fun _ => idle_pure _
    · exact (idle_hash _).bind fun _ => (idle_hash _).bind fun _ => idle_pure _
theorem quiet_ite {β : Type} {n} {g : Prop} {_ : Decidable g} {x y : Code p (β × Book p)} (hx : Quiet n x) (hy : Quiet n y) :
    Quiet n (if g then x else y) := by split <;> assumption
theorem quiet_elim {β γ : Type} {n} {o : Option γ} {x : Code p (β × Book p)} {f} (hx : Quiet n x) (hf : ∀ a, Quiet n (f a)) : Quiet n (o.elim x f) := by
  cases o; exacts [hx, hf _]
theorem quiet_step {x : Call p} (h : ∀ a s, x ≠ .commit a s) (B : Book p) : Quiet B.tries (Book.step C Q x B) := by
  unfold Book.step
  split
  · cases x with
    | commit a s => exact (h a s rfl).elim
    | key | close | restart => rfl
    | nonce | kit | coin => exact quiet_ite rfl ((idle_vault id).map fun _ => rfl)
    | plus => exact (idle_vault id).map fun _ => rfl
    | hold | take => show Book.tries (if _ then _ else _) = _; split_ifs <;> rfl
    | list => exact quiet_ite (quiet_ite ((idle_vault id).map fun _ => rfl) rfl) rfl
    | number =>
      refine quiet_elim rfl fun o => quiet_ite ((idle_mapM (idle_pick _ _ _) _).then fun picks => quiet_ite rfl ?_) rfl
      refine quiet_elim rfl fun r => quiet_ite (Idle.then (idle_mapM (fun _ => ?_) _) fun _ => ?_) rfl
      exacts [idle_vault id, rfl]
    | release j n numbers count =>
      show Book.tries (Prod.snd (Option.elim _ _ _)) = _
      cases B.next j n numbers count with
      | none => rfl
      | some o =>
        simp only [Option.elim_some]
        cases (B.send j n o).records n <;> simp only [Option.elim] <;> split_ifs <;> rfl
    | ask =>
      refine quiet_elim rfl fun r => ?_
      split
      · exact quiet_ite ((idle_vault id).map fun _ => rfl) rfl
      · rfl
    | reclaim => show Book.tries (if _ then _ else _) = _; split_ifs <;> rfl
    | spend => show Book.tries _ = _; split <;> rfl
  · split
    · exact quiet_ite rfl ((idle_vault id).map fun _ => rfl)
    · rfl
theorem Quiet.serve {β : Type} {n} {c : Code p (β × Book p)} (h : Quiet n c) (ν) (V : Vault p) :
    c.serve (hostOf (Vault.sampled ν key)) V = c.serve (hostOf (Vault.answer key)) V ∧
      MoulinCores.Joined.Leaves (fun r => r.1.2.tries = n) (c.serve (hostOf (Vault.sampled ν key)) V) := by
  induction c generalizing V with
  | ret a => exact ⟨rfl, h⟩
  | draw l k ih => exact ⟨congrArg _ (funext fun b => (ih b (h b) V).1), fun b => (ih b (h b) V).2⟩
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨congrArg _ (funext fun r => (ih r (h r) V).1), fun r => (ih r (h r) V).2⟩
    · have e : Vault.sampled ν key x = Vault.answer key x := by cases x <;> first | rfl | exact (h.1 trivial).elim
      refine ⟨?_, fun r => (ih r.1 (h.2 r.1) r.2).2⟩
      show (sample (Vault.sampled ν key x V) >>= fun r => (k r.1).serve _ r.2) = sample (Vault.answer key x V) >>= fun r => (k r.1).serve _ r.2
      rw [e]
      exact congrArg _ (funext fun r => (ih r.1 (h.2 r.1) r.2).1)
theorem whole_commit (g) (a s) (B : Book p) (V : Vault p) : whole C Q g (.inr (.commit a s)) (B, V) =
    if B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q then
      (fun r => (some r.1, { B with committed := insert a B.committed, tries := B.tries + 1 }, r.2)) <$> sample (g (.commit a C (s.fixed C a)) V)
    else pure (none, B, V) := by
  simp only [whole, Book.step]
  split
  · next k hk =>
    simp only [Book.act, hk, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    split_ifs
    · simp only [serve_map, LargeTables.vault, serve_call, hostOf, Functor.map_map]
    · rfl
  · next hk => simp only [hk, ne_eq, not_true_eq_false, false_and, if_false]; rfl
theorem fx (s : Split p) (δ a) : (shifted s δ).fixed C a = shifted (s.fixed C a) δ := rfl
theorem noise_eq (s : Split p) (δ a x j) : (shifted s δ).noise a x j = exactNoise p.dev (s.shares a x j) (δ j) := by
  simp only [Split.noise, exactNoise, Split.shares, shifted]
  congr 1 <;> funext i <;> split_ifs <;> simp

theorem off_panels {σ a δ} {y : Pair} (h : y ∈ (exactNoise σ a δ).support) : (∀ i, a.1 i = none → y.1 i = 0) ∧ ∀ i, a.2 i = none → y.2 i = 0 := by
  simp only [exactNoise, indep₂, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  refine ⟨fun i e => ?_, fun i e => ?_⟩
  · have := Ladder.each_support hu i; rw [e] at this; exact (PMF.mem_support_pure_iff ..).1 this
  · have := Ladder.each_support hv i; rw [e] at this; exact (PMF.mem_support_pure_iff ..).1 this
/-- Exact noise is zero off the panels, so the sums over panels are the whole sums. -/
theorem on_panels {β : Type} (s : Split p) (a X) (δ : p.Party → Shift) (g : Vec 5 ℤ → Vec 6 ℤ → PMF β) :
    ((each p.N fun j => if j ∈ C then pure 0 else exactNoise p.dev (s.shares a X j) (δ j)).bind fun y =>
      g (fun i => ∑ j ∈ p.wide a i, (y j).1 i) fun i => ∑ j ∈ p.narrow a i, (y j).2 i) =
    (each p.N fun j => if j ∈ C then pure 0 else exactNoise p.dev (s.shares a X j) (δ j)).bind fun y => g (∑ j, y j).1 (∑ j, y j).2 := by
  refine bind_congr_support _ fun y hy => ?_
  have z (j) : (∀ i, j ∉ p.wide a i → (y j).1 i = 0) ∧ ∀ i, j ∉ p.narrow a i → (y j).2 i = 0 := by
    have := Ladder.each_support hy j
    split_ifs at this
    · rw [(PMF.mem_support_pure_iff ..).1 this]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · exact ⟨fun i e => (off_panels this).1 i (if_neg e), fun i e => (off_panels this).2 i (if_neg e)⟩
  congr 1 <;> funext i <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  exacts [sum_subset (subset_univ _) fun j _ e => (z j).1 i e, sum_subset (subset_univ _) fun j _ e => (z j).2 i e]

variable {ν : Shares → PMF Pair} {μ : PMF Shift} {F : ℝ}
theorem below (h : Under p.dev ν μ F) (A : Adversary p α) : Below (.ofReal F ^ (Q * p.N))
    (A.serve (whole C Q (Vault.sampled ν key)) ({}, {})) ((A.via (relay μ)).serve (whole C Q (Vault.answer key)) ({}, {})) := by
  rw [serve_via, mul_comm Q, pow_mul]
  refine below_serve (one_le_pow₀ (Under.one_le h)) (fun _ => True) (fun s : Book p × Vault p => Q - s.1.tries) (fun x s _ => ?_) A ({}, {}) trivial
  obtain ⟨B, V⟩ := s
  rcases x with x | x
  · exact .inl ⟨(serve_call _ _ _).symm, .map (.all _ fun _ => ⟨trivial, le_rfl⟩)⟩
  by_cases e : ∃ a s, x = .commit a s
  · obtain ⟨a, s, rfl⟩ := e
    have r : (relay μ (.inr (.commit a s))).serve (whole C Q (Vault.answer key)) (B, V) =
        sample (each p.N fun _ => μ) >>= fun δ => whole C Q (Vault.answer key) (.inr (.commit a (shifted s δ))) (B, V) := by
      simp only [relay, serve_seq, serve_sample, serve_call, bind_map_left]
    rw [r]
    simp only [whole_commit]
    simp only [fx]
    generalize s.fixed C a = s
    by_cases g : B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q
    · simp only [if_pos g]
      refine .inr (.inl ⟨?_, .map (.all _ fun _ => ⟨trivial, by have := g.2.2.2; show Q - (B.tries + 1) < Q - B.tries; omega⟩)⟩)
      have t : RatioLe (.ofReal F ^ p.N) (Vault.sampled ν key (.commit a C s) V)
          ((each p.N fun _ => μ).bind fun δ => Vault.answer key (.commit a C (shifted s δ)) V) := by
        simp only [Vault.sampled, Vault.answer, bind, noise_eq]
        refine ((Under.all h C _).bind_left _).trans (.of_eq ((PMF.bind_bind ..).trans (congrArg _ (funext fun δ => ?_))) le_rfl) |>.mono (mul_one _).le
        exact on_panels s a V.nonces δ fun u v => pure ((modq u - V.masks a, modq v + key.1.2.app (V.masks a)), V)
      refine ((Below.sample t).map _).same ?_
      simp only [← bind_pure_comp]
      exact Prog.Same.sample_bind _ _ _
    · simp only [if_neg g]
      exact .inr (.inr ⟨(Prog.Same.sample_const _ _).symm, trivial, le_rfl⟩)
  · have q := (quiet_step (C := C) (Q := Q) (fun a s e' => e ⟨a, s, e'⟩) B).serve key ν V
    have r : relay μ (.inr x) = call (R := Ans) (.inr x) := by cases x <;> first | rfl | exact (e ⟨_, _, rfl⟩).elim
    rw [r, serve_call]
    exact .inl ⟨by simp only [whole, q.1], .map (q.2.mono fun r e => ⟨trivial, by show Q - r.1.2.tries ≤ _; rw [e]⟩)⟩
theorem calls_moving (μ) (A : Adversary p α) {o : Bytes ⊕ Call p → Bool} (ho : ∀ a s s', o (.inr (.commit a s)) = o (.inr (.commit a s'))) {n}
    (h : Law.Calls o A n) : Law.Calls o (A.via (relay μ)) n := by
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | x
  · exact Costs.call le_rfl
  · cases x with
    | commit a s => exact fun _ _ => Costs.call (by rw [ho])
    | _ => exact Costs.call le_rfl
theorem same_beside {W β : Type} (fake : PMF W) (f : Key × W → P β) :
    (sample (beside fake) >>= f).Same (sample (ideal Stock.key) >>= fun key => sample fake >>= fun w => f (key, w)) := fun τ h t => by
  simp only [lawWith_sample_seq]
  simp only [beside, bind, pure, PMF.bind_bind, PMF.pure_bind]
theorem shown_le {W : Type} {F₀ : ℝ} {start : PMF (Key × W)} {fake : PMF W} (h : Under p.dev ν μ F) (h₀ : RatioLe (.ofReal F₀) start (beside fake))
    (A : W → Adversary p (Bytes × Sig)) :
    Pr (LargeTables.gameShown ν C Q start A) ≤ F₀ * F ^ (Q * p.N) * Pr (LargeTables.game C Q (LargeTables.moving μ (sample fake >>= A))) ∧
    ∀ h m g, (∀ w, (A w).Calls h m g) → (LargeTables.moving μ (sample fake >>= A)).Calls h m g := by
  have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (Under.one_le h))
  have F1 : 0 ≤ F₀ := zero_le_one.trans (ENNReal.one_le_ofReal.1 h₀.one_le)
  rw [moving_eq]
  refine ⟨Below.pr (by positivity) ?_, fun _ _ _ c => ⟨calls_moving μ _ (fun _ _ _ => rfl) fun w _ => (c w).1,
    calls_moving μ _ (fun _ _ _ => rfl) fun w _ => (c w).2.1, calls_moving μ _ (fun _ _ _ => rfl) fun w _ => (c w).2.2⟩⟩
  rw [shown_eq, game_eq, ENNReal.ofReal_mul F1, ENNReal.ofReal_pow F0]
  simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, bind_assoc]
  refine ((Below.sample h₀).left _).trans ?_
  rw [← one_mul (ENNReal.ofReal F ^ _)]
  exact (Below.of_same (same_beside fake _)).trans (.right _ fun key _ => .right _ fun w _ => (below key h (A w)).left _)
theorem exact (A : Adversary p α) : (A.serve (whole C Q (Vault.sampled (exactNoise p.dev · 0) key)) ({}, {})).Same
    ((A.via (relay (pure 0))).serve (whole C Q (Vault.answer key)) ({}, {})) := by
  rw [serve_via]
  refine Prog.Same.serve_host _ (fun x s => ?_) _
  obtain ⟨B, V⟩ := s
  rcases x with x | x
  · exact .of_eq (serve_call _ _ _).symm
  by_cases e : ∃ a s, x = .commit a s
  · obtain ⟨a, s, rfl⟩ := e
    have z : (each p.N fun _ => (pure 0 : PMF Shift)) = pure 0 := by
      generalize p.N = n
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih => rw [each_cons, ih]; simp only [pure, PMF.pure_bind, PMF.pure_map]; exact congrArg PMF.pure (funext fun i => by cases i using Fin.cases <;> rfl)
    simp only [relay, serve_seq, serve_sample, serve_call, bind_map_left, z]
    refine .trans (.of_eq ?_) (MoulinCores.Joined.same_pure (β := Ans (.inr (.commit a s)) × Book p × Vault p) (0 : p.Party → Shift) fun δ =>
      whole C Q (Vault.answer key) (.inr (.commit a (shifted s δ))) (B, V)).symm
    simp only [whole_commit, fx]
    generalize s.fixed C a = s
    simp only [Vault.sampled, Vault.answer, noise_eq, bind]
    rw [on_panels s a V.nonces (fun _ => 0) fun u v => pure ((modq u - V.masks a, modq v + key.1.2.app (V.masks a)), V)]
    rfl
  · have q := (quiet_step (C := C) (Q := Q) (fun a s e' => e ⟨a, s, e'⟩) B).serve key (exactNoise p.dev · 0) V
    have r : relay (pure 0) (.inr x) = call (R := Ans) (.inr x) := by cases x <;> first | rfl | exact (e ⟨_, _, rfl⟩).elim
    rw [r, serve_call]
    exact .of_eq (by simp only [whole, q.1])

theorem _root_.LargeTables.Signer.shown : Shown := fun p W C Q => ⟨fun _ _ _ _ _ _ A h h₀ => shown_le h h₀ A,
  fun fake A => MoulinCores.Hash.pr_same <| by
    rw [shown_eq, game_eq, moving_eq]
    exact (same_beside fake _).trans (Prog.Same.right _ fun key => (Prog.Same.sample_const fake _).trans ((exact key A).left (ending key)))⟩

end LargeTables.Signer.Sampling
