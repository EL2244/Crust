import RobustTables.Proof.Chain.Over.Plan

/-! # Rules for code beside the oracles and tools of the run -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ α β γ δ : Type}
open MoulinCores (coupled_binds coupled_seq)

/-- A coupling may read the supports. -/
theorem coupled_support {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (h : Coupled Rel 1 0 μ μ') :
    Coupled (fun a b => Rel a b ∧ a ∈ μ.support ∧ b ∈ μ'.support) 1 0 μ μ' := fun φ φ' one le => by
  have := h (fun a => if a ∈ μ.support then φ a else 0) (fun b => if b ∈ μ'.support then φ' b else 1) (fun a => by split_ifs; exacts [one a, zero_le]) fun a b r => by
    split_ifs with u v
    exacts [le a b ⟨r, u, v⟩, one a, zero_le, zero_le]
  rwa [mean_congr μ (fun a m => if_pos m), mean_congr μ' (fun b m => if_pos m)] at this

section Hosts
variable {Q Q' ρ : Type} {A : Q → Type} {A' : Q' → Type} (H : (x : Q) → ρ → PMF (A x × ρ)) (o : (x : Q') → A' x) (sd : Side R C σ)
theorem law_first {Q Z σ α : Type} {A : Q → Type} {V : Z → Type} (h : (x : Q ⊕ Z) → σ → PMF (Two A V x × σ)) (x : Prog Q A α) (s : σ) :
    lawWith h (lift x) s = lawWith (fun z => h (.inl z)) x s := by
  rw [lift, lawWith_via]; congr 1; funext z t; exact lawWith_call ..
theorem beside_lift (x : Prog Q A α) (e : ρ) (u : σ) :
    lawWith (beside H sd) (lift (lift x)) (e, u) = (lawWith H x e).map fun r => (r.1, r.2, u) := by
  rw [law_first, law_first]
  exact (lawWith_abs (h := H) (fun e => (e, u)) (fun z e => rfl) x e).symm
theorem sided_lift (x : Prog Q' A' α) (u : σ) : lawWith (sided o sd) (lift (lift x)) u = (fixed o x).map (·, u) := by
  rw [law_first, lift]
  exact lawWith_fixed (fun z => lawWith_call ..) x
/-- Two pieces of code make the same draws and the same calls of the oracles and tools of the run, and no other call. -/
inductive Alike (Rel : α → β → Prop) : R.Over C Q A α → R.Over C Q' A' β → Prop
  | ret {a b} : Rel a b → Alike Rel (.ret a) (.ret b)
  | draw {ι : Type} (l : PMF ι) {k k'} : (∀ c, Alike Rel (k c) (k' c)) → Alike Rel (.draw l k) (.draw l k')
  | extra (z : R.Extra C) {k k'} : (∀ r : z.Val, Alike Rel (k r) (k' r)) → Alike Rel (.ask (.inl (.inr z)) k) (.ask (.inl (.inr z)) k')
  | tool (z : R.Tool C) {k k'} : (∀ r : z.Reply, Alike Rel (k r) (k' r)) → Alike Rel (.ask (.inr z) k) (.ask (.inr z) k')
namespace Alike
variable {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {x : R.Over C Q A α} {y : R.Over C Q' A' β}
theorem pure {a b} (h : Rel a b) : Alike Rel (Pure.pure a : R.Over C Q A α) (Pure.pure b : R.Over C Q' A' β) := .ret h
theorem bind (h : Alike Rel x y) {f : α → R.Over C Q A γ} {f' : β → R.Over C Q' A' δ} (hf : ∀ a b, Rel a b → Alike Rel' (f a) (f' b)) :
    Alike Rel' (x >>= f) (y >>= f') := by
  induction h with
  | ret r => exact hf _ _ r
  | draw l _ ih => exact .draw l ih
  | extra z _ ih => exact .extra z ih
  | tool z _ ih => exact .tool z ih
theorem map (h : Alike Rel x y) {f : α → γ} {f' : β → δ} (hf : ∀ a b, Rel a b → Rel' (f a) (f' b)) : Alike Rel' (f <$> x) (f' <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun a b r => pure (hf a b r)
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {x' : R.Over C Q A α} {y' : R.Over C Q' A' β} (e : c ↔ c') (h : c → Alike Rel x y)
    (h' : ¬ c → Alike Rel x' y') : Alike Rel (if c then x else x') (if c' then y else y') := by
  by_cases a : c
  · rw [if_pos a, if_pos (e.1 a)]; exact h a
  · rw [if_neg a, if_neg (mt e.2 a)]; exact h' a
theorem onExtra (z : R.Extra C) : Alike Eq (Course.extra z : R.Over C Q A _) (Course.extra z : R.Over C Q' A' _) := .extra z fun _ => .ret rfl
theorem onTool (z : R.Tool C) : Alike Eq (Course.tool z : R.Over C Q A _) (Course.tool z : R.Over C Q' A' _) := .tool z fun _ => .ret rfl
theorem sample (l : PMF α) : Alike Eq (Common.sample l : R.Over C Q A _) (Common.sample l : R.Over C Q' A' _) := .draw l fun _ => .ret rfl
/-- Such code gives related results, keeps the further state and leaves the tools in one state. -/
theorem run (h : Alike Rel x y) (e : ρ) (u : σ) :
    Coupled (fun a b => Rel a.1 b.1 ∧ a.2 = (e, b.2)) 1 0 (lawWith (beside H sd) x (e, u)) (lawWith (sided o sd) y u) := by
  induction h generalizing u with
  | ret r => exact Coupled.pure ⟨r, rfl⟩
  | draw l _ ih => exact coupled_binds l fun c _ => ih c u
  | extra z _ ih =>
    show Coupled _ 1 0 (((sd (.inl z) u).map _).bind _) ((sd (.inl z) u).bind _)
    rw [PMF.bind_map]; exact coupled_binds _ fun r _ => ih r.1 r.2
  | tool z _ ih =>
    show Coupled _ 1 0 (((sd (.inr z) u).map _).bind _) ((sd (.inr z) u).bind _)
    rw [PMF.bind_map]; exact coupled_binds _ fun r _ => ih r.1 r.2
end Alike
end Hosts

variable {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key}
theorem runL_pieces (s : Home Y) (b : Name) (e : Eng E) : runL X g (pieces C' s b) e = .pure (piecesOf C' g.hidden s b, e) := by
  have fold (l : List Name) (r : Name → Sets p.Party p.f → Fin 256 → Short) : runL X g (l.foldlM (fun r a =>
      (fun h => update r a (update ((s.fixed.getD 0).1 a) C' h)) <$> own (V := Inner.Val) (.inr a)) r) e =
      .pure (fun a => if a ∈ l then update ((s.fixed.getD 0).1 a) C' (g.hidden a) else r a, e) := by
    induction l generalizing r with
    | nil => simp only [List.foldlM_nil, runL_pure, List.not_mem_nil, if_false]
    | cons a l ih =>
      rw [List.foldlM_cons, runL_bind, runL_map, runL_hidden, PMF.pure_map, PMF.pure_bind, ih]
      refine congrArg (fun z => PMF.pure (z, e)) (funext fun a' => ?_)
      dsimp only
      by_cases h : a' ∈ l
      · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
      · by_cases d : a' = a
        · subst d; rw [if_neg h, update_self, if_pos List.mem_cons_self]
        · rw [if_neg h, update_of_ne d, if_neg fun m => (List.mem_cons.1 m).elim d h]
  exact fold _ 0
theorem beside_below (x : Code Y E.Call (Extra.Call.Ans E) α) (e : Eng E) (u : σ) :
    lawWith (beside (hostL X g) sd) (below (R := R) x) (e, u) = (runL X g x e).map fun r => (r.1, r.2, u) := beside_lift ..
/-- A step of a party on the left side reads the ground of its own points. -/
theorem beside_onOwn (s : Home Y) (T : R.Track) (j b) (no : α) (f : R.Ground → Chain.Over R C E.Call (Extra.Call.Ans E) α) (e : Eng E) (u : σ) :
    lawWith (beside (hostL X g) sd) (onOwn (C' := C') key s T j b no f) (e, u) = match T.known, T.offers b with
      | some k, some o => if Runs s j b then lawWith (beside (hostL X g) sd) (f (ground C' key k o (readPieces s j (piecesOf C' g.hidden s b)) (readPoints s j) j)) (e, u)
        else .pure (no, e, u)
      | _, _ => .pure (no, e, u) := by
  unfold onOwn
  split
  · rename_i k o a c
    simp only [a, c]
    split_ifs
    · rw [lawWith_seq, beside_below, runL_pieces, PMF.pure_map, PMF.pure_bind]
    · rfl
  · rename_i h
    split
    · rename_i k o a c; exact (h k o a c).elim
    · rfl

end RobustTables.Chain.Onto
