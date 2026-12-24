import MoulinTables.Proof.Sampled.Figures

/-! # The sampler and the masked values, over the ideal steps -/
noncomputable section
namespace MoulinTables.Sampled
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff)
open MoulinCores.Joined (Below below_serve)
open Finset hiding image
open scoped ENNReal

theorem _root_.MoulinCores.Joined.Leaves.mono {Q α : Type} {R : Q → Type} {P P' : α → Prop} {c : Prog Q R α} (h : MoulinCores.Joined.Leaves P c)
    (i : ∀ a, P a → P' a) : MoulinCores.Joined.Leaves P' c := by
  induction c with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)

namespace InThree
variable {p : Profile} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key)
abbrev Ans : Bytes ⊕ Call p → Type := Two (fun _ => Out) Call.Reply
def hostOf (g : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)) : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (g x V)
/-- The preparers and the vault as one host. -/
def whole (g : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)) : (x : Bytes ⊕ Call p) → Book p × Vault p → P (Ans x × Book p × Vault p)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step C C' Q x s.1).serve (hostOf g) s.2
def shifted (s : Split p) (δ : p.Party → Shift) : Split p := { s with move₁ := fun j => (δ j).1, move₂ := fun j => (δ j).2 }
def relay (μ : PMF Shift) : (x : Bytes ⊕ Call p) → Adversary p (Ans x)
  | .inr (.commit a s) => do call (R := Ans) (.inr (.commit a (shifted s (← sample (each p.N fun _ => μ)))))
  | x => call (R := Ans) x
def ending (r : (Bytes × Sig) × Book p × Vault p) : P Prop :=
  accepts call 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ r.2.1.key ≠ none ∧ r.1.1 ∉ r.2.1.signed)
theorem moving_eq (μ) (A : Adversary p α) : MoulinTables.moving μ A = A.via (relay μ) := by
  unfold MoulinTables.moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | x
  · rfl
  · cases x <;> rfl
theorem around_serve (g) (A : Adversary p α) : (MoulinTables.around C C' Q A).serve (hostOf g) {} =
    (fun r => ((r.1, r.2.1), r.2.2)) <$> A.serve (whole C C' Q g) ({}, {}) := by
  rw [MoulinTables.around, serve_serve_pair]
  refine congrArg _ (congrArg (fun h => Prog.serve h A _) (funext₂ ?_))
  rintro (x | x) s
  · simp only [MoulinTables.hash, serve_map, serve_call, hostOf, whole, Functor.map_map]
  · rfl
theorem game_eq (A : Adversary p (Bytes × Sig)) : MoulinTables.game C C' Q A =
    sample (ideal Stock.key) >>= fun key => A.serve (whole C C' Q (Vault.answer key)) ({}, {}) >>= ending key := by
  rw [MoulinTables.game]
  refine congrArg _ (funext fun key => ?_)
  have e : MoulinTables.keeper (p := p) key = hostOf (Vault.answer key) := funext₂ fun x _ => by cases x <;> rfl
  rw [e, around_serve, bind_map_left]; rfl
theorem shown_eq (ν) (A : KeyShown → Adversary p (Bytes × Sig)) : MoulinTables.gameShown ν C C' Q A =
    sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w =>
      (A w).serve (whole C C' Q (Vault.sampled ν key)) ({}, {}) >>= ending key := by
  rw [MoulinTables.gameShown]
  refine congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))
  have e := around_serve C C' Q (Vault.sampled ν key) (A w)
  refine (congrArg₂ _ ((congrArg (fun h => Prog.serve h _ _) (funext₂ ?_)).trans e) rfl).trans (by rw [bind_map_left]; rfl)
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
variable {C C' Q}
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
theorem idle_vault {x : Ask p} (h : ¬ Commits x) : Idle (MoulinTables.vault x) := ⟨h, fun _ => trivial⟩
theorem idle_pure {β : Type} (b : β) : Idle (pure b : Code p β) := trivial
theorem idle_hash (x) : Idle (MoulinTables.hash (p := p) x) := fun _ => trivial
theorem idle_each {β : Type} {n : ℕ} {f : Fin n → Code p β} (h : ∀ i, Idle (f i)) : Idle (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem idle_mapM {β γ : Type} {f : γ → Code p β} (h : ∀ i, Idle (f i)) (l : List γ) : Idle (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => trivial
attribute [local irreducible] each Idle in
theorem idle_pick (k l κ i) : Idle (MoulinTables.pick (p := p) k l κ i) := by
  unfold MoulinTables.pick
  split
  · exact idle_pure _
  · refine (idle_vault id).bind fun y => Idle.bind ?_ fun mu => Idle.mapped (idle_each fun _ => Idle.mapped ?_)
    · exact (idle_hash _).bind fun _ => (idle_hash _).bind fun _ => idle_pure _
    · exact (idle_hash _).bind fun _ => (idle_hash _).bind fun _ => idle_pure _
theorem quiet_ite {β : Type} {n} {g : Prop} {_ : Decidable g} {x y : Code p (β × Book p)} (hx : Quiet n x) (hy : Quiet n y) :
    Quiet n (if g then x else y) := by split <;> assumption
theorem quiet_elim {β γ : Type} {n} {o : Option γ} {x : Code p (β × Book p)} {f} (hx : Quiet n x) (hf : ∀ a, Quiet n (f a)) : Quiet n (o.elim x f) := by
  cases o; exacts [hx, hf _]
theorem quiet_step {x : Call p} (h : ∀ a s, x ≠ .commit a s) (B : Book p) : Quiet B.tries (Book.step C C' Q x B) := by
  unfold Book.step
  split
  · cases x with
    | commit a s => exact (h a s rfl).elim
    | key | close | restart => rfl
    | nonce | kit | coin => exact quiet_ite rfl ((idle_vault id).map fun _ => rfl)
    | plus => exact (idle_vault id).map fun _ => rfl
    | hold | take => show Book.tries (if _ then _ else _) = _; split_ifs <;> rfl
    | list => exact quiet_ite (quiet_ite ((idle_vault id).map fun _ => rfl) rfl) rfl
    | step =>
      refine quiet_elim rfl fun o => quiet_ite ((idle_mapM (idle_pick _ _ _) _).then fun picks => quiet_ite rfl ?_) rfl
      refine quiet_elim rfl fun r => quiet_ite (Idle.then (idle_mapM (fun _ => ?_) _) fun _ => ?_) rfl
      exacts [idle_vault id, rfl]
    | ask =>
      refine quiet_elim rfl fun r => ?_
      split
      · exact quiet_ite ((idle_vault id).map fun _ => rfl) rfl
      · rfl
    | reclaim =>
      show Book.tries _ = _
      split
      · split_ifs <;> rfl
      · rfl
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
theorem whole_commit (g) (a s) (B : Book p) (V : Vault p) : whole C C' Q g (.inr (.commit a s)) (B, V) =
    if B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ s.Sums C a then
      (fun r => (some r.1, { B with committed := insert a B.committed, tries := B.tries + 1 }, r.2)) <$> sample (g (.commit a C s) V)
    else pure (none, B, V) := by
  simp only [whole, Book.step]
  split
  · next k hk =>
    simp only [Book.act, hk, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    split_ifs
    · simp only [serve_map, MoulinTables.vault, serve_call, hostOf, Functor.map_map]
    · rfl
  · next hk => simp only [hk, ne_eq, not_true_eq_false, false_and, if_false]; rfl
theorem noise_eq (s : Split p) (δ a x j) : (shifted s δ).noise a x j = exactNoise 17 p.dev (s.shares a x j) (δ j) := by
  simp only [Split.noise, exactNoise, Split.shares, shifted]
  congr 1 <;> funext i <;> split_ifs <;> simp

variable {ν : Shares → PMF Pair} {μ : PMF Shift} {F : ℝ}
theorem below (h : Under 17 p.dev ν μ F) (A : Adversary p α) : Below (.ofReal F ^ (Q * p.N))
    (A.serve (whole C C' Q (Vault.sampled ν key)) ({}, {})) ((A.via (relay μ)).serve (whole C C' Q (Vault.answer key)) ({}, {})) := by
  rw [serve_via, mul_comm Q, pow_mul]
  refine below_serve (one_le_pow₀ (Under.one_le h)) (fun _ => True) (fun s : Book p × Vault p => Q - s.1.tries) (fun x s _ => ?_) A ({}, {}) trivial
  obtain ⟨B, V⟩ := s
  rcases x with x | x
  · exact .inl ⟨(serve_call _ _ _).symm, .map (.all _ fun _ => ⟨trivial, le_rfl⟩)⟩
  by_cases e : ∃ a s, x = .commit a s
  · obtain ⟨a, s, rfl⟩ := e
    have r : (relay μ (.inr (.commit a s))).serve (whole C C' Q (Vault.answer key)) (B, V) =
        sample (each p.N fun _ => μ) >>= fun δ => whole C C' Q (Vault.answer key) (.inr (.commit a (shifted s δ))) (B, V) := by
      simp only [relay, serve_seq, serve_sample, serve_call, bind_map_left]
    rw [r]
    simp only [whole_commit]
    by_cases g : B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ s.Sums C a
    · have g' (δ) : B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ (shifted s δ).Sums C a := g
      simp only [if_pos g, if_pos (g' _)]
      refine .inr (.inl ⟨?_, .map (.all _ fun _ => ⟨trivial, by have := g.2.2.2.1; show Q - (B.tries + 1) < Q - B.tries; omega⟩)⟩)
      have t : RatioLe (.ofReal F ^ p.N) (Vault.sampled ν key (.commit a C s) V)
          ((each p.N fun _ => μ).bind fun δ => Vault.answer key (.commit a C (shifted s δ)) V) := by
        simp only [Vault.sampled, Vault.answer, bind, noise_eq]
        exact ((Under.all h C _).bind_left _).trans (.of_eq (PMF.bind_bind ..) le_rfl) |>.mono (mul_one _).le
      refine ((Below.sample t).map _).same ?_
      simp only [← bind_pure_comp]
      exact Prog.Same.sample_bind _ _ _
    · have g' (δ) : ¬ (B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ (shifted s δ).Sums C a) := g
      simp only [if_neg g, if_neg (g' _)]
      exact .inr (.inr ⟨(Prog.Same.sample_const _ _).symm, trivial, le_rfl⟩)
  · have q := (quiet_step (C := C) (C' := C') (Q := Q) (fun a s e' => e ⟨a, s, e'⟩) B).serve key ν V
    have r : relay μ (.inr x) = call (R := Ans) (.inr x) := by cases x <;> first | rfl | exact (e ⟨_, _, rfl⟩).elim
    rw [r, serve_call]
    exact .inl ⟨by simp only [whole, q.1], .map (q.2.mono fun r e => ⟨trivial, by show Q - r.1.2.tries ≤ _; rw [e]⟩)⟩
theorem calls_moving (μ) (A : Adversary p α) {o : Bytes ⊕ Call p → Bool} (ho : ∀ x y, o (.inr x) = o (.inr y)) {n}
    (h : Law.Calls o A n) : Law.Calls o (A.via (relay μ)) n := by
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | x
  · exact Costs.call le_rfl
  · cases x with
    | commit a s => exact fun _ _ => Costs.call (by rw [ho])
    | _ => exact Costs.call le_rfl
theorem shown (hr : KeyRatio) (h : Under 17 p.dev ν μ F) (A : KeyShown → Adversary p (Bytes × Sig)) :
    Pr (MoulinTables.gameShown ν C C' Q A) ≤ 1.0018 * F ^ (Q * p.N) * Pr (MoulinTables.game C C' Q (MoulinTables.moving μ (feigning A))) ∧
    ∀ h m, (∀ w, (A w).Calls h m) → (MoulinTables.moving μ (feigning A)).Calls h m := by
  have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (Under.one_le h))
  rw [moving_eq]
  refine ⟨Below.pr (by positivity) ?_, fun _ _ c => ⟨calls_moving μ _ (fun _ _ => rfl) (calls_feigning fun w => (c w).1),
    calls_moving μ _ (fun _ _ => rfl) (calls_feigning fun w => (c w).2)⟩⟩
  rw [shown_eq, game_eq, ← factor_eq F0, via_feigning]
  simp only [serve_feigning, bind_assoc]
  exact below_shown hr fun key w => (below key h (A w)).left _
theorem exact (A : Adversary p α) : (A.serve (whole C C' Q (Vault.sampled (exactNoise 17 p.dev · 0) key)) ({}, {})).Same
    ((A.via (relay (pure 0))).serve (whole C C' Q (Vault.answer key)) ({}, {})) := by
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
      whole C C' Q (Vault.answer key) (.inr (.commit a (shifted s δ))) (B, V)).symm
    simp only [whole_commit, Vault.sampled, Vault.answer, noise_eq]
    rfl
  · have q := (quiet_step (C := C) (C' := C') (Q := Q) (fun a s e' => e ⟨a, s, e'⟩) B).serve key (exactNoise 17 p.dev · 0) V
    have r : relay (pure 0) (.inr x) = call (R := Ans) (.inr x) := by cases x <;> first | rfl | exact (e ⟨_, _, rfl⟩).elim
    rw [r, serve_call]
    exact .of_eq (by simp only [whole, q.1])
end InThree

namespace InTwo
variable {p : Two.Profile} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key)
abbrev Ans : Bytes ⊕ Two.Call p → Type := Two (fun _ => Out) Two.Call.Reply
def hostOf (g : (x : Two.Ask p) → Two.Vault p → PMF (x.Reply × Two.Vault p)) : (x : Bytes ⊕ Two.Ask p) → Two.Vault p → P (Two (fun _ => Out) Two.Ask.Reply x × Two.Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (g x V)
/-- The preparers and the vault as one host. -/
def whole (g : (x : Two.Ask p) → Two.Vault p → PMF (x.Reply × Two.Vault p)) : (x : Bytes ⊕ Two.Call p) → Two.Book p × Two.Vault p → P (Ans x × Two.Book p × Two.Vault p)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (Two.Book.step C C' Q x s.1).serve (hostOf g) s.2
def shifted (s : Two.Split p) (δ : p.Party → Shift) : Two.Split p := { s with move₁ := fun j => (δ j).1, move₂ := fun j => (δ j).2 }
def relay (μ : PMF Shift) : (x : Bytes ⊕ Two.Call p) → Two.Adversary p (Ans x)
  | .inr (.commit a s) => do call (R := Ans) (.inr (.commit a (shifted s (← sample (each p.N fun _ => μ)))))
  | x => call (R := Ans) x
def ending (r : (Bytes × Sig) × Two.Book p × Two.Vault p) : P Prop :=
  accepts call 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ r.2.1.key ≠ none ∧ r.1.1 ∉ r.2.1.signed)
theorem moving_eq (μ) (A : Two.Adversary p α) : Two.moving μ A = A.via (relay μ) := by
  unfold Two.moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | x
  · rfl
  · cases x <;> rfl
theorem around_serve (g) (A : Two.Adversary p α) : (Two.around C C' Q A).serve (hostOf g) {} =
    (fun r => ((r.1, r.2.1), r.2.2)) <$> A.serve (whole C C' Q g) ({}, {}) := by
  rw [Two.around, serve_serve_pair]
  refine congrArg _ (congrArg (fun h => Prog.serve h A _) (funext₂ ?_))
  rintro (x | x) s
  · simp only [Two.hash, serve_map, serve_call, hostOf, whole, Functor.map_map]
  · rfl
theorem game_eq (A : Two.Adversary p (Bytes × Sig)) : Two.game C C' Q A =
    sample (ideal Stock.key) >>= fun key => A.serve (whole C C' Q (Two.Vault.answer key)) ({}, {}) >>= ending key := by
  rw [Two.game]
  refine congrArg _ (funext fun key => ?_)
  have e : Two.keeper (p := p) key = hostOf (Two.Vault.answer key) := funext₂ fun x _ => by cases x <;> rfl
  rw [e, around_serve, bind_map_left]; rfl
theorem shown_eq (ν) (A : KeyShown → Two.Adversary p (Bytes × Sig)) : Two.gameShown ν C C' Q A =
    sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w =>
      (A w).serve (whole C C' Q (Two.Vault.sampled ν key)) ({}, {}) >>= ending key := by
  rw [Two.gameShown]
  refine congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))
  have e := around_serve C C' Q (Two.Vault.sampled ν key) (A w)
  refine (congrArg₂ _ ((congrArg (fun h => Prog.serve h _ _) (funext₂ ?_)).trans e) rfl).trans (by rw [bind_map_left]; rfl)
  rintro (x | x) s <;> rfl

def Commits : Two.Ask p → Prop | .commit .. => True | _ => False
/-- The program makes no commit, and keeps the count of attempts. -/
def Quiet (n : ℕ) {β : Type} : Two.Code p (β × Two.Book p) → Prop
  | .ret r => r.2.tries = n
  | .draw _ k => ∀ b, Quiet n (k b)
  | .ask (.inl _) k => ∀ r, Quiet n (k r)
  | .ask (.inr x) k => ¬ Commits x ∧ ∀ r, Quiet n (k r)
/-- The program makes no commit. -/
def Idle {β : Type} : Two.Code p β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Idle (k b)
  | .ask (.inl _) k => ∀ r, Idle (k r)
  | .ask (.inr x) k => ¬ Commits x ∧ ∀ r, Idle (k r)
variable {C C' Q}
theorem Idle.bind {β γ : Type} {c : Two.Code p β} {f : β → Two.Code p γ} (h : Idle c) (hf : ∀ b, Idle (f b)) : Idle (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x; exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Idle.mapped {β γ : Type} {c : Two.Code p β} {f : β → γ} (h : Idle c) : Idle (f <$> c) := h.bind (f := fun b => pure (f b)) fun _ => trivial
theorem Idle.then {β γ : Type} {n} {c : Two.Code p β} {f : β → Two.Code p (γ × Two.Book p)} (h : Idle c) (hf : ∀ b, Quiet n (f b)) : Quiet n (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x; exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Idle.map {β γ : Type} {n} {c : Two.Code p β} {f : β → γ × Two.Book p} (h : Idle c) (hf : ∀ b, (f b).2.tries = n) : Quiet n (f <$> c) :=
  h.then (f := fun b => pure (f b)) hf
theorem idle_vault {x : Two.Ask p} (h : ¬ Commits x) : Idle (Two.vault x) := ⟨h, fun _ => trivial⟩
theorem idle_pure {β : Type} (b : β) : Idle (pure b : Two.Code p β) := trivial
theorem idle_hash (x) : Idle (Two.hash (p := p) x) := fun _ => trivial
theorem idle_each {β : Type} {n : ℕ} {f : Fin n → Two.Code p β} (h : ∀ i, Idle (f i)) : Idle (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem idle_mapM {β γ : Type} {f : γ → Two.Code p β} (h : ∀ i, Idle (f i)) (l : List γ) : Idle (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => trivial
attribute [local irreducible] each Idle in
theorem idle_pick (k l κ i) : Idle (Two.pick (p := p) k l κ i) := by
  unfold Two.pick
  split
  · exact idle_pure _
  · refine (idle_vault id).bind fun y => Idle.bind ?_ fun mu => Idle.mapped (idle_each fun _ => Idle.mapped ?_)
    · exact (idle_hash _).bind fun _ => (idle_hash _).bind fun _ => idle_pure _
    · exact (idle_hash _).bind fun _ => (idle_hash _).bind fun _ => idle_pure _
theorem quiet_ite {β : Type} {n} {g : Prop} {_ : Decidable g} {x y : Two.Code p (β × Two.Book p)} (hx : Quiet n x) (hy : Quiet n y) :
    Quiet n (if g then x else y) := by split <;> assumption
theorem quiet_elim {β γ : Type} {n} {o : Option γ} {x : Two.Code p (β × Two.Book p)} {f} (hx : Quiet n x) (hf : ∀ a, Quiet n (f a)) : Quiet n (o.elim x f) := by
  cases o; exacts [hx, hf _]
theorem quiet_step {x : Two.Call p} (h : ∀ a s, x ≠ .commit a s) (B : Two.Book p) : Quiet B.tries (Two.Book.step C C' Q x B) := by
  unfold Two.Book.step
  split
  · cases x with
    | commit a s => exact (h a s rfl).elim
    | key | close | restart => rfl
    | attempt | coin => exact quiet_ite rfl ((idle_vault id).map fun _ => rfl)
    | plus => exact (idle_vault id).map fun _ => rfl
    | hold | take => show Two.Book.tries (if _ then _ else _) = _; split_ifs <;> rfl
    | list => exact quiet_ite (quiet_ite ((idle_vault id).map fun _ => rfl) rfl) rfl
    | step =>
      refine quiet_elim rfl fun o => quiet_ite ((idle_mapM (idle_pick _ _ _) _).then fun picks => quiet_ite rfl ?_) rfl
      show Two.Book.tries (Option.elim _ _ _) = _
      cases Two.Book.records _ _
      · rfl
      · show Two.Book.tries (if _ then _ else _) = _; split_ifs <;> rfl
    | ask =>
      refine quiet_elim rfl fun r => ?_
      split
      · exact quiet_ite rfl ((idle_vault id).map fun _ => rfl)
      · rfl
    | reclaim =>
      show Two.Book.tries _ = _
      split
      · split_ifs <;> rfl
      · rfl
    | spend => show Two.Book.tries _ = _; split <;> rfl
  · split
    · exact quiet_ite rfl ((idle_vault id).map fun _ => rfl)
    · rfl
theorem Quiet.serve {β : Type} {n} {c : Two.Code p (β × Two.Book p)} (h : Quiet n c) (ν) (V : Two.Vault p) :
    c.serve (hostOf (Two.Vault.sampled ν key)) V = c.serve (hostOf (Two.Vault.answer key)) V ∧
      MoulinCores.Joined.Leaves (fun r => r.1.2.tries = n) (c.serve (hostOf (Two.Vault.sampled ν key)) V) := by
  induction c generalizing V with
  | ret a => exact ⟨rfl, h⟩
  | draw l k ih => exact ⟨congrArg _ (funext fun b => (ih b (h b) V).1), fun b => (ih b (h b) V).2⟩
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨congrArg _ (funext fun r => (ih r (h r) V).1), fun r => (ih r (h r) V).2⟩
    · have e : Two.Vault.sampled ν key x = Two.Vault.answer key x := by cases x <;> first | rfl | exact (h.1 trivial).elim
      refine ⟨?_, fun r => (ih r.1 (h.2 r.1) r.2).2⟩
      show (sample (Two.Vault.sampled ν key x V) >>= fun r => (k r.1).serve _ r.2) = sample (Two.Vault.answer key x V) >>= fun r => (k r.1).serve _ r.2
      rw [e]
      exact congrArg _ (funext fun r => (ih r.1 (h.2 r.1) r.2).1)
theorem whole_commit (g) (a s) (B : Two.Book p) (V : Two.Vault p) : whole C C' Q g (.inr (.commit a s)) (B, V) =
    if B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ s.Sums C a then
      (fun r => (some r.1, { B with committed := insert a B.committed, tries := B.tries + 1 }, r.2)) <$> sample (g (.commit a C s) V)
    else pure (none, B, V) := by
  simp only [whole, Two.Book.step]
  split
  · next k hk =>
    simp only [Two.Book.act, hk, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    split_ifs
    · simp only [serve_map, Two.vault, serve_call, hostOf, Functor.map_map]
    · rfl
  · next hk => simp only [hk, ne_eq, not_true_eq_false, false_and, if_false]; rfl
theorem noise_eq (s : Two.Split p) (δ a x j) : (shifted s δ).noise a x j = exactNoise p.row.n p.dev (s.shares a x j) (δ j) := by
  simp only [Two.Split.noise, exactNoise, Two.Split.shares, shifted]
  congr 1 <;> funext i <;> split_ifs <;> simp

variable {ν : Shares → PMF Pair} {μ : PMF Shift} {F : ℝ}
theorem below (h : Under p.row.n p.dev ν μ F) (A : Two.Adversary p α) : Below (.ofReal F ^ (Q * p.N))
    (A.serve (whole C C' Q (Two.Vault.sampled ν key)) ({}, {})) ((A.via (relay μ)).serve (whole C C' Q (Two.Vault.answer key)) ({}, {})) := by
  rw [serve_via, mul_comm Q, pow_mul]
  refine below_serve (one_le_pow₀ (Under.one_le h)) (fun _ => True) (fun s : Two.Book p × Two.Vault p => Q - s.1.tries) (fun x s _ => ?_) A ({}, {}) trivial
  obtain ⟨B, V⟩ := s
  rcases x with x | x
  · exact .inl ⟨(serve_call _ _ _).symm, .map (.all _ fun _ => ⟨trivial, le_rfl⟩)⟩
  by_cases e : ∃ a s, x = .commit a s
  · obtain ⟨a, s, rfl⟩ := e
    have r : (relay μ (.inr (.commit a s))).serve (whole C C' Q (Two.Vault.answer key)) (B, V) =
        sample (each p.N fun _ => μ) >>= fun δ => whole C C' Q (Two.Vault.answer key) (.inr (.commit a (shifted s δ))) (B, V) := by
      simp only [relay, serve_seq, serve_sample, serve_call, bind_map_left]
    rw [r]
    simp only [whole_commit]
    by_cases g : B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ s.Sums C a
    · have g' (δ) : B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ (shifted s δ).Sums C a := g
      simp only [if_pos g, if_pos (g' _)]
      refine .inr (.inl ⟨?_, .map (.all _ fun _ => ⟨trivial, by have := g.2.2.2.1; show Q - (B.tries + 1) < Q - B.tries; omega⟩)⟩)
      have t : RatioLe (.ofReal F ^ p.N) (Two.Vault.sampled ν key (.commit a C s) V)
          ((each p.N fun _ => μ).bind fun δ => Two.Vault.answer key (.commit a C (shifted s δ)) V) := by
        simp only [Two.Vault.sampled, Two.Vault.answer, bind, noise_eq]
        exact ((Under.all h C _).bind_left _).trans (.of_eq (PMF.bind_bind ..) le_rfl) |>.mono (mul_one _).le
      refine ((Below.sample t).map _).same ?_
      simp only [← bind_pure_comp]
      exact Prog.Same.sample_bind _ _ _
    · have g' (δ) : ¬ (B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ (shifted s δ).Sums C a) := g
      simp only [if_neg g, if_neg (g' _)]
      exact .inr (.inr ⟨(Prog.Same.sample_const _ _).symm, trivial, le_rfl⟩)
  · have q := (quiet_step (C := C) (C' := C') (Q := Q) (fun a s e' => e ⟨a, s, e'⟩) B).serve key ν V
    have r : relay μ (.inr x) = call (R := Ans) (.inr x) := by cases x <;> first | rfl | exact (e ⟨_, _, rfl⟩).elim
    rw [r, serve_call]
    exact .inl ⟨by simp only [whole, q.1], .map (q.2.mono fun r e => ⟨trivial, by show Q - r.1.2.tries ≤ _; rw [e]⟩)⟩
theorem calls_moving (μ) (A : Two.Adversary p α) {o : Bytes ⊕ Two.Call p → Bool} (ho : ∀ x y, o (.inr x) = o (.inr y)) {n}
    (h : Law.Calls o A n) : Law.Calls o (A.via (relay μ)) n := by
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | x
  · exact Costs.call le_rfl
  · cases x with
    | commit a s => exact fun _ _ => Costs.call (by rw [ho])
    | _ => exact Costs.call le_rfl
theorem shown (hr : KeyRatio) (h : Under p.row.n p.dev ν μ F) (A : KeyShown → Two.Adversary p (Bytes × Sig)) :
    Pr (Two.gameShown ν C C' Q A) ≤ 1.0018 * F ^ (Q * p.N) * Pr (Two.game C C' Q (Two.moving μ (feigning A))) ∧
    ∀ h m, (∀ w, (A w).Calls h m) → (Two.moving μ (feigning A)).Calls h m := by
  have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (Under.one_le h))
  rw [moving_eq]
  refine ⟨Below.pr (by positivity) ?_, fun _ _ c => ⟨calls_moving μ _ (fun _ _ => rfl) (calls_feigning fun w => (c w).1),
    calls_moving μ _ (fun _ _ => rfl) (calls_feigning fun w => (c w).2)⟩⟩
  rw [shown_eq, game_eq, ← factor_eq F0, via_feigning]
  simp only [serve_feigning, bind_assoc]
  exact below_shown hr fun key w => (below key h (A w)).left _
theorem exact (A : Two.Adversary p α) : (A.serve (whole C C' Q (Two.Vault.sampled (exactNoise p.row.n p.dev · 0) key)) ({}, {})).Same
    ((A.via (relay (pure 0))).serve (whole C C' Q (Two.Vault.answer key)) ({}, {})) := by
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
    refine .trans (.of_eq ?_) (MoulinCores.Joined.same_pure (β := Ans (.inr (.commit a s)) × Two.Book p × Two.Vault p) (0 : p.Party → Shift) fun δ =>
      whole C C' Q (Two.Vault.answer key) (.inr (.commit a (shifted s δ))) (B, V)).symm
    simp only [whole_commit, Two.Vault.sampled, Two.Vault.answer, noise_eq]
    rfl
  · have q := (quiet_step (C := C) (C' := C') (Q := Q) (fun a s e' => e ⟨a, s, e'⟩) B).serve key (exactNoise p.row.n p.dev · 0) V
    have r : relay (pure 0) (.inr x) = call (R := Ans) (.inr x) := by cases x <;> first | rfl | exact (e ⟨_, _, rfl⟩).elim
    rw [r, serve_call]
    exact .of_eq (by simp only [whole, q.1])
end InTwo

theorem _root_.MoulinTables.shown (hr : KeyRatio) : Shown := fun _ _ _ _ _ _ _ A h => InThree.shown hr h A
theorem _root_.MoulinTables.exactly : Exactly := fun p C C' Q A => MoulinCores.Hash.pr_same <| by
  rw [InThree.shown_eq, InThree.game_eq, InThree.moving_eq]
  exact Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans ((InThree.exact key A).left _)
theorem _root_.MoulinTables.joinedNumbers (h₁ : Shown) (h₂ : Noise) (h₃ : InNumbers) : JoinedNumbers := by
  intro p d C C' Q A h m a ok fit dev hC hf hQ calls
  have w := devs_ge ok
  obtain ⟨e, c⟩ := h₁ p C C' Q _ _ _ A (dev ▸ h₂ .three d fit (dev ▸ w.1) (dev ▸ w.2))
  exact join_le hQ e ENNReal.toReal_nonneg (h₃ p C C' Q _ h m a ok hC hf hQ (c h m calls))
theorem _root_.MoulinTables.Two.shown (hr : KeyRatio) : Two.Shown := fun p C C' Q => ⟨fun _ _ _ A h => (InTwo.shown hr h A).1,
  fun A => MoulinCores.Hash.pr_same <| by
    rw [InTwo.shown_eq, InTwo.game_eq, InTwo.moving_eq]
    exact Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans ((InTwo.exact key A).left _)⟩
theorem _root_.MoulinTables.Two.joinedNumbers (h₁ : KeyRatio) (h₂ : Noise) (h₃ : Two.InNumbers) : Two.JoinedNumbers := by
  intro p d C C' Q A h m a ok fit dev hC hf hQ calls
  have w := devs_ge_two ok
  obtain ⟨e, c⟩ := InTwo.shown (C := C) (C' := C') (Q := Q) h₁ (dev ▸ h₂ p.row d fit (dev ▸ w.1) (dev ▸ w.2)) A
  exact ⟨c h m calls, join_le hQ e ENNReal.toReal_nonneg (h₃ p C C' Q _ h m a ok hC hf hQ (c h m calls))⟩

end MoulinTables.Sampled
