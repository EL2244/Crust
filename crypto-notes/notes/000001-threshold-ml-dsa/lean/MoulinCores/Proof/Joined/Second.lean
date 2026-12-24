import MoulinCores.Proof.Joined.Games

/-! # The second kind on messages, with the sampler and the opened values -/
noncomputable section
namespace MoulinCores.Joined.Second
open Common Common.KeyOnly Function Classical Wire
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (N : Counts) (key : Key)

abbrev Ans : Bytes ⊕ Wire.Move R → Type := Two (fun _ => Out) Wire.Move.Reply
abbrev hashing (z : Bytes) : With (R := R) Bytes (fun _ => Out) Out := call (R := Two (fun _ => Out) Table.Val) (.inl z)
def hostOf (g : (x : Wire.Move R) → State (R := R) → With (R := R) Bytes (fun _ => Out) (x.Reply × State (R := R))) :
    (x : Bytes ⊕ Wire.Move R) → State (R := R) → With (R := R) Bytes (fun _ => Out) (Ans x × State (R := R))
  | .inl z, s => (·, s) <$> hashing z
  | .inr x, s => g x s
def relay (μ : PMF (Vec 5 ℝ)) : (x : Bytes ⊕ Wire.Move R) → Player R (Ans x)
  | .inr (.call (.act n (.enter i j E _)) x y) => do call (R := Ans) (.inr (.call (.act n (.enter i j E (← sample μ))) x y))
  | x => call (R := Ans) x
def Entry : Bytes ⊕ Wire.Move R → Prop | .inr (.call (.act _ (.enter ..)) ..) => True | _ => False
def ending (r : (Bytes × Sig) × State (R := R)) : P Prop :=
  accepts call 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ r.2.1.book.key ≠ none ∧ r.1.1 ∉ r.2.1.book.signed)

theorem moving_eq (μ) (A : Player R α) : Wire.moving μ A = A.via (relay μ) := by
  unfold Wire.moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | _ | ⟨_ | _ | ⟨n, x⟩ | _ | _, _, _⟩ <;> try rfl
theorem game_eq (A : Player R (Bytes × Sig)) : Wire.game C C' N A = sample (ideal Stock.key) >>= fun key =>
    aside Table.law (A.serve (hostOf (Wire.move C C' N key)) ({}, {}, 0)) >>= ending key := by
  rw [Wire.game]
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g A _)) (funext₂ ?_)) rfl)
  rintro (x | x) s <;> rfl
theorem shown_eq (ν) (A : Opened → Player R (Bytes × Sig)) : Wire.gameShown ν C C' N A = sample (ideal Stock.key) >>= fun key =>
    sample (opened key.2.1) >>= fun w => aside Table.law ((A w).serve (hostOf (moveWith ν C C' N key)) ({}, {}, 0)) >>= ending key := by
  rw [Wire.gameShown]
  refine congrArg _ (funext fun key => congrArg _ (funext fun w =>
    congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g (A w) _)) (funext₂ ?_)) rfl))
  rintro (x | x) s <;> rfl
theorem plain (ν μ) {x : Bytes ⊕ Wire.Move R} (h : ¬ Entry x) (s) : hostOf (moveWith ν C C' N key) x s = hostOf (Wire.move C C' N key) x s ∧
    relay μ x = call (R := Ans) x := by
  rcases x with x | _ | ⟨_ | _ | ⟨n, x⟩ | _ | _, _, _⟩ <;> try exact ⟨rfl, rfl⟩
  cases x <;> first | exact ⟨rfl, rfl⟩ | exact (h trivial).elim
/-- The host of the vault in `move`. -/
def early : (x : Bytes ⊕ Ask p) → Vault p → With (R := R) Bytes (fun _ => Out) (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl z, V => (·, V) <$> hashing z
  | .inr z, V => if Ask.Ahead z then sample (Vault.answer key z V) else pure (z.refuse, V)
theorem move_enter (n i j E δ named marks W V y) : Wire.move (R := R) C C' N key (.call (.act n (.enter i j E δ)) named marks) (W, V, y) =
    (fun o => ((o.1.1, none), { W with book := o.1.2 }, o.2, noted y (n, i) j V o.2)) <$>
      (Book.step C N (.act n (.enter i j E δ)) W.book).serve (early key) V := by
  rw [Wire.move, if_pos (by trivial), ← bind_pure_comp]
  refine congrArg₂ _ (congrArg (fun g => Prog.serve g _ V) (funext₂ ?_)) (funext fun o => ?_)
  · rintro (x | x) s <;> rfl
  · obtain ⟨⟨r, B⟩, V'⟩ := o; cases r <;> rfl
theorem note_book (W : Desk R) (named marks B x r) : (W.note named marks B x r).1.book = B := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
  cases x <;> cases r <;> rfl
theorem leaves_move (ok : p.Ok) (x : Bytes ⊕ Wire.Move R) (s : State (R := R)) (t : Tidy s.1.book) :
    Leaves (fun r => Next N s.1.book r.2.1.book) (hostOf (Wire.move C C' N key) x s) := by
  obtain ⟨W, V, y⟩ := s
  have same : Next N W.book W.book := ⟨t, le_rfl⟩
  rcases x with z | z | ⟨x, named, marks⟩
  · exact .map (.all _ fun _ => same)
  · exact .ite (fun _ => .map (.all _ fun _ => same)) same
  · refine .ite (fun _ => ((leaves_step ok t x).serve _ _).bind fun o h => ?_) same
    obtain ⟨⟨r, B⟩, V'⟩ := o
    have e : Next N W.book (W.note named marks B x r).1.book := by rw [note_book]; exact h
    dsimp only
    split
    · exact .after _ fun _ => e
    · exact e

variable {ν : Vec 5 Short → PMF Pair} {μ : PMF (Vec 5 ℝ)} {F : ℝ≥0∞}
theorem relayed (n i j E δ named marks W V y) :
    (relay (R := R) μ (.inr (.call (.act n (.enter i j E δ)) named marks))).serve (hostOf (Wire.move C C' N key)) (W, V, y) =
    (fun o : (Option (Vec 6 Fq) × Book p) × Vault p => ((o.1.1, none), { W with book := o.1.2 }, o.2, noted y (n, i) j V o.2)) <$>
      (sample μ >>= fun u => (Book.step C N (.act n (.enter i j E u)) W.book).serve (early key) V) := by
  simp only [relay, serve_seq, serve_sample, serve_call, bind_map_left, hostOf, move_enter, _root_.map_bind]
theorem below (ok : p.Ok) (h : ∀ a, RatioLe F (ν a) (μ.bind (p.noise a))) (A : Player R α) : Below (F ^ (N.tries * p.T))
    (A.serve (hostOf (moveWith ν C C' N key)) ({}, {}, 0)) ((Wire.moving μ A).serve (hostOf (Wire.move C C' N key)) ({}, {}, 0)) := by
  rw [moving_eq, serve_via, ← left_first]
  refine below_serve (h 0).one_le (fun s : State (R := R) => Tidy s.1.book) (fun s => left N s.1.book) (fun x s t => ?_) A ({}, {}, 0) Tidy.first
  by_cases en : Entry x
  · obtain ⟨W, V, y⟩ := s
    rcases x with x | _ | ⟨_ | _ | ⟨n, x⟩ | _ | _, named, marks⟩ <;> try exact en.elim
    cases x with
    | enter i j E δ =>
      rw [relayed]
      rcases entry_cases (C := C) (N := N) (hash := hashing) (g := early (R := R) key) h n i j E δ t V (fun _ => rfl) with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inr (.inl ⟨a.map _, .map b⟩)
      · exact .inr (.inr ⟨a.map _, .map b⟩)
    | _ => exact en.elim
  · obtain ⟨a, b⟩ := plain C C' N key ν μ en s
    rw [a, b, serve_call]
    exact .inl ⟨rfl, leaves_move C C' N key ok x s t⟩
theorem exact (A : Player R α) : (A.serve (hostOf (moveWith (p.noise · 0) C C' N key)) ({}, {}, 0)).Same
    ((Wire.moving (pure 0) A).serve (hostOf (Wire.move C C' N key)) ({}, {}, 0)) := by
  rw [moving_eq, serve_via]
  refine Prog.Same.serve_host _ (fun x s => ?_) _
  by_cases en : Entry x
  · obtain ⟨W, V, y⟩ := s
    rcases x with x | _ | ⟨_ | _ | ⟨n, x⟩ | _ | _, named, marks⟩ <;> try exact en.elim
    cases x with
    | enter i j E δ =>
      rw [relayed]
      exact Prog.Same.map (.trans (.of_eq (entry_same (hash := hashing) (g := early (R := R) key) n i j E δ _ V rfl)) 
        (same_pure (β := (Option (Vec 6 Fq) × Book p) × Vault p) (0 : Vec 5 ℝ) fun u => (Book.step C N (.act n (.enter i j E u)) W.book).serve (early key) V).symm) _
    | _ => exact en.elim
  · obtain ⟨a, b⟩ := plain C C' N key (p.noise · 0) (pure 0) en s
    rw [a, b, serve_call]
theorem calls_moving (μ) {A : Player R α} {o : Bytes ⊕ Wire.Move R → Bool} (ho : ∀ x y a b, o (.inr (.call x a b)) = o (.inr (.call y a b))) {n}
    (h : Law.Calls o A n) : Law.Calls o (Wire.moving μ A) n := by
  rw [moving_eq]
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | _ | ⟨_ | _ | ⟨n, x⟩ | _ | _, _, _⟩ <;> try exact Costs.call le_rfl
  cases x with
  | enter i j E δ => exact fun _ _ => Costs.call (by rw [ho])
  | _ => exact Costs.call le_rfl

theorem _root_.MoulinCores.Wire.joinedBound_holds (h₁ : KeyRatio) (h₂ : Noise) (h₃ : Translates) (h₄ : TranslatorCalls) (h₅ : InNumbers) :
    Wire.Joined := by
  intro p R C C' N
  refine ⟨fun A => Hash.pr_same ?_, fun d A h h' m ε a s hR hC hf calls => ?_⟩
  · rw [shown_eq, game_eq]
    exact Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans (((exact C C' N key A).serve _ _).map _ |>.left _)
  have c : (Wire.moving roundings (feigning A)).Calls h h' m :=
    ⟨calls_moving _ (fun _ _ _ _ => rfl) (calls_feigning fun w => (calls w).1), calls_moving _ (fun _ _ _ _ => rfl) (calls_feigning fun w => (calls w).2.1),
      calls_moving _ (fun _ _ _ _ => rfl) (calls_feigning fun w => (calls w).2.2)⟩
  have e₂ := h₃ p R C C' N _ h h' m ε s.1 hR hC hf c
  have e₃ := h₅ p C N _ _ _ a s.1 (hf ▸ card_le_card hC) s.2.2.2.1 s.2.2.2.2 (h₄ p R C C' N _ _ h h' m c)
  rw [joinedBound, add_assoc, add_assoc, ← add_assoc (bits 217)]
  refine join_le s.2.2.2.1 (Below.pr (by positivity) ?_) ENNReal.toReal_nonneg e₂ e₃
  rw [shown_eq, game_eq, ← factor_eq, moving_eq, via_feigning]
  simp only [serve_feigning, aside_sample, bind_assoc, ← moving_eq]
  exact below_opened h₁ fun key w => (((below C C' N key s.1 (h₂ p d s.1 s.2.1 s.2.2.1) (A w)).serve _ _).map _).left _

end MoulinCores.Joined.Second
