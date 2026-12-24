import MoulinHelped.Adaptive.Counted.Proof.TopChain
/-! # The chain has the distribution of the reduction, and it answers a query by one call -/
noncomputable section
namespace MoulinHelped.Counted.Join
open Classical Function Common Cost Moulin.Proof MoulinHelped.Counted.Programs
open MoulinMajority.Reduction (keyFree oneKey reads_one reads_core)
open MoulinMajority.IdealSigner (Call Caller)
open MoulinHelped.Counted.Forgery (Piece oraWay pieceAt pieceOf)
open MoulinHelped.Counted.Forgery.Laws (oraVal worth_ora)
open MoulinHelped.Counted.Programs.Flat (step_comp pieces_limit)
open Quantum (Same)
open Common.Hop (tools)
variable {Q α J I' γ : Type} {R : Q → Type} {C : Box.Caps} {κ N n : ℕ} {T : Layer Unit R α Unit Call.Reply Box.Output}
  {first : J → Prog (MoulinMajority.Reduction.Ask ⊕ Box.Ora) (Two MoulinMajority.Reduction.Ask.Reply Box.Ora.Ans) (Unit × (keyFree C).σ)} {out : Chain.Claim → Chain.State → γ}
  {first' : I' → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) (J × Chain.State)}
attribute [local irreducible] Common.Sends

theorem chain_same {D : Caller} {A} (h : Common.Sends Call.isOra D n) (hn : n + 4 ≤ N) (e : ∀ i, Same (D i) (T.run A i))
    (quiet : ∀ i, Law.Spends (onBelow (!MoulinMajority.Reduction.Ask.isOra ·)) (first i) 1 fun _ _ => True) (i) :
    Same ((endAt C out first').run ((coreAt C first).run ((oneKey C κ).run D)) i) ((chain C κ N T first out first').run A i) := by
  have b := (MoulinMajority.Reduction.profiles C).2.2.2.1
  have s₁ := Shared.Gauss.Top.sends_on tools (reads_one C κ) ((MoulinMajority.Reduction.profiles C).1 κ).2.2 h
  have s : (coreAt C first).Steps Call.isOra (onBelow (!MoulinMajority.Reduction.Ask.isOra ·)) (fun _ => True) 1 := ⟨quiet, b.host, b.last⟩
  have s₂ := Shared.Gauss.Top.sends_on tools (L := coreAt C first) ⟨(reads_core C).host, (reads_core C).weigh⟩ s s₁
  have a := step_comp (L₁ := limited' (oneKey C κ) Call.isOra N noBox) e (limit_same (sends_more h (by omega)))
  have c := step_comp (L₁ := coreL C N first) a (pieces_limit (L := coreAt C first) Forgery.Laws.pieces_ora (sends_more s₁ (by omega)))
  exact step_comp (L := endAt C out first') (L₁ := limited' _ MoulinMajority.Reduction.Ask.isOra N noAsk) c (limit_same (sends_more s₂ (by omega))) i
variable {x : Q} {s : (chain C κ N T first out first').σ}
theorem chain_h {y} {g : Out → R x} (h : T.host x s.1.1.1 = .ask (.inl (.ora (.h y))) fun r => .ret (g r, s.1.1.1)) :
    (chain C κ N T first out first').host x s = 
      Prog.bind (α := Out) ((s.2.2.set y).elim (call (R := Two _ _) (.inl y)) pure) fun r => .ret (g r, s) := by
  change _ <$> (_ <$> (_ <$> (T.host x s.1.1.1).serve _ _).serve _ _).serve _ _ = _
  rw [h]
  change _ <$> Prog.bind (right (_ <$> Chain.upper (_ <$> (s.2.2.set y).elim _ _))) _ = _
  cases s.2.2.set y <;> rfl
theorem chain_ora {A F} {z : Box.Ora} {g : z.Ans → R x} (h : T.host x s.1.1.1 = .ask (.inl (.ora z)) fun r => .ret (g r, s.1.1.1)) {v}
    (e : Yields (coreL C N first) s.1.2 (Yields _ s.2 A fun z => F (.inr z)) (fun z => F (.inl (.inr z))) (.ora z) v) :
    Yields (chain C κ N T first out first') s A F x (g v) := by
  refine .comp (.comp (.comp ?_))
  change Returns _ _ (T.host x s.1.1.1) _
  rw [h]
  refine .down (r := v) ?_ .ret
  exact .limited rfl (Returns.down (x := Call.ora z) e .ret)
theorem core_tie {s A F} (rid ω) : Yields (coreL C N first) s A F (.ora (.tie rid ω)) (oraVal F (.tie rid ω)) :=
  .limited rfl (.split (worth_ora F) (Returns.own .ret))
theorem core_a {s A F} (rho) : Yields (coreL C N first) s A F (.ora (.a rho)) (if rho = rhoOf s.2.2.1 then s.2.1 else F (.a rho)) := by
  refine .limited rfl (.split (worth_ora F) ?_)
  change Returns _ _ (if rho = rhoOf s.2.2.1 then _ else _) _
  exact Returns.ite (·, s.2) .ret (.own .ret)

/-! ## The places of the private oracles -/
variable {Z : Type} [IsEmpty Z] {V : Z → Type}
theorem spots_inj (e : Z → ℕ × Val) : Injective (spots e) := At.left_inj <| by
  rintro ((z | z) | z) ((z' | z') | z') h
  all_goals first | exact isEmptyElim z | exact isEmptyElim z' | exact congrArg _ (Forgery.Laws.pieceAt_inj h)
theorem piece_law (E : Library) [Flips E] (mat : ∀ u, E.law 2 u = (unif Mat).map Data.code) :
    ∀ z, (E.law (pieceAt z).1 (pieceAt z).2).map (pieceOf z) = z.law
  | .h _ => Forgery.Laws.law_at E (n := 256) rfl _
  | .tie .. => Forgery.Laws.part_law E _ .low
  | .a rho => by
    change (E.law 2 _).map Cost.decode = unif Mat
    rw [mat, PMF.map_comp, show (Cost.decode ∘ Data.code : Mat → Mat) = id from funext decode_code, PMF.map_id]
end MoulinHelped.Counted.Join
