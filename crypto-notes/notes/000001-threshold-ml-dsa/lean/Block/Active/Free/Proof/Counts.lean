import Block.Active.Free.Statement
import Block.Active.Proof.Orderly
import MoulinUnaided.Refused.Keyed.Proof.Run
/-! # The reduction keeps the order, the cap and the counts -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets)
open MoulinUnaided.Active.Keyed (Fine any)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few)
open IdealSigner (Oracle)
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin Z.n}

/-- What the reduction does with a move: nothing, one move with the same marks, or the command and then perhaps the start. -/
inductive Does (z : ℕ × ℕ) : (y : Moved Q T L n κ σ X) → Prog (Moved Q T L n κ σ X) Moved.Ans (y.Ans × ℕ × ℕ) → Prop
  | refuses {y} (r) : Does z y (pure (r, z))
  | passes {y : Moved Q T L n κ σ X} (f : y.Ans → ℕ) : (∀ r, z.2 ≤ f r) → (onWire y = .other ∨ ∃ c < z.2, onWire y = .reply c) → Does z y (.ask y fun r => .ret (r, z.1, f r))
  | stamps (e c v t) : Does z (.inl (.ideal e (.inl (.engine (.inl (.pass c v t))))))
      (.ask (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) fun y => .ret (y, z))
  | joins (e j t i old) (c : _ → Prop) [∀ r, Decidable (c r)] : z.1 < Q.blocks → Does z (.inl (.ideal e (.inl (.engine (.inl (.start j t))))))
      (.ask (.inl (.step i (2 ^ 80 + z.1) (.inl (.other (.coin z.2 old))))) fun r => if c r then
        .ask (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) fun r => .ret (r, z.1 + 1, if r = some (some true) then z.2 + 1 else z.2)
        else pure (some (some false), z.1 + 1, z.2))
theorem does (y : Moved Q T L n κ σ X) (z) : Does z y (taking y z) := by
  have pass {y : Moved Q T L n κ σ X} (h : onWire y = .other) : Does z y (.ask y fun r => .ret (r, z)) := .passes (fun _ => z.2) (fun _ => le_rfl) (.inl h)
  rcases y with (_ | ⟨i, k, x⟩ | _ | ⟨e, (_ | _ | _ | ((_ | ⟨j, t⟩ | _ | ⟨c, r, h, x, t⟩ | ⟨c, v, t⟩ | _ | _) | _) | _) | _⟩) | y
  any_goals exact pass rfl
  · rw [taking]; split_ifs with b
    · exact .refuses _
    · refine pass ?_
      rcases x with (_ | _ | _ | _ | (_ | _ | _ | _ | _)) | _ <;> first | rfl | exact absurd trivial b
  · simp only [taking]
    split
    · exact .passes _ (fun _ => by split_ifs <;> omega) (.inl rfl)
    · split_ifs with b
      exacts [.joins _ _ _ _ _ _ b, .refuses _]
  · rw [taking]; split_ifs with b
    exacts [.passes (fun _ => z.2) (fun _ => le_rfl) (.inr ⟨c, b, rfl⟩), .refuses _]
  · exact .stamps ..
theorem ask_serve {γ : Type} (y : Moved Q T L n κ σ X) (k : y.Ans → Prog _ _ γ) (z) :
    (Prog.ask y k).serve taking z = (taking y z).bind fun r => (k r.1).serve taking r.2 := rfl
theorem taking_orderly (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (z) : Orderly onWire (p.serve taking z) {c | c < z.2} := by
  induction p generalizing z with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b z
  | ask y k ih =>
    rw [ask_serve]
    have := does y z
    generalize taking y z = q at this
    cases this with
    | refuses r => exact ih r z
    | passes f hf m =>
      refine ⟨by rcases m with m | ⟨_, _, m⟩ <;> rw [m] <;> nofun, fun _ _ => by rcases m with m | ⟨_, _, m⟩ <;> rw [m] <;> nofun, fun r => (ih r _).mono ?_⟩
      rintro c (h | h)
      · exact lt_of_lt_of_le h (hf r)
      · rcases m with m | ⟨_, l, m⟩ <;> cases m.symm.trans h
        exact l.trans_le (hf r)
    | stamps e c v t =>
      have m : onWire (Q := Q) (T := T) (L := L) (n := n) (κ := κ) (σ := σ) (X := X) (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) = .other := if_pos rfl
      refine ⟨by rw [m]; nofun, fun _ _ => by rw [m]; nofun, fun r => (ih r _).mono ?_⟩
      rintro c (h | h)
      exacts [h, nomatch m.symm.trans h]
    | joins e j t i old c b =>
      refine ⟨nofun, fun d h q => by cases q; exact lt_irrefl z.2 h, fun r => ?_⟩
      dsimp only
      split_ifs
      · refine ⟨nofun, fun _ _ => nofun, fun r => (ih r _).mono ?_⟩
        rintro c ((h | h) | h)
        · show c < ite _ _ _; have : c < z.2 := h; split_ifs <;> omega
        all_goals cases h
      · refine (ih _ _).mono ?_
        rintro c (h | h); exacts [h, nomatch h]
theorem taking_calls {o o' : Moved Q T L n κ σ X → Bool} {b : ℕ} (hj : ∀ i k c old, (o (.inl (.step i k (.inl (.other (.coin c old)))))).toNat ≤ b)
    (ho : ∀ y, (onWire y).isJoin = false → (o y).toNat ≤ (o' y).toNat)
    (hs : ∀ e c v t, o' (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) = o' (.inl (.ideal e (.inl (.engine (.inl (.pass c v t)))))))
    (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) {m} (h : p.Calls o' m) (z) : (p.serve taking z).Calls o (m + b * (Q.blocks - z.1)) := by
  induction p generalizing z m with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (h b) z
  | ask y k ih =>
    rw [ask_serve]
    have := does y z
    generalize taking y z = q at this
    have h₁ := h.1
    cases this with
    | refuses r => exact (ih r (h.2 r) z).mono (by omega)
    | passes f hf e =>
      have := ho y (by rcases e with e | ⟨_, _, e⟩ <;> rw [e] <;> rfl)
      exact ⟨by omega, fun r => (ih r (h.2 r) (z.1, f r)).mono (by dsimp only; omega)⟩
    | stamps e c v t =>
      have := ho (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) (congrArg Mark.isJoin (if_pos rfl))
      rw [hs] at this
      exact ⟨by omega, fun r => (ih r (h.2 r) z).mono (by omega)⟩
    | joins e j t i old c l =>
      have a := hj i (2 ^ 80 + z.1) z.2 old
      have a' := ho (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) rfl
      have s : b * (Q.blocks - z.1) = b * (Q.blocks - (z.1 + 1)) + b := by rw [← Nat.mul_succ]; congr 1; omega
      refine ⟨by omega, fun r => ?_⟩
      dsimp only
      split_ifs
      · exact ⟨by omega, fun r => (ih r (h.2 r) (z.1 + 1, _)).mono (by dsimp only; omega)⟩
      · exact (ih _ (h.2 _) (z.1 + 1, z.2)).mono (by dsimp only; omega)
omit [Params] in
theorem counts : Counts := fun Q Z C R T L n α K₀ X κ σ A k s h m w p d f => by
  have c {o m} (h : ∀ x, (A x).Calls o m) (hj) (hs) (x) : (taken A x).Calls o m :=
    ((taking_calls (b := 0) hj (fun _ _ => le_rfl) hs _ (h x) (0, 0)).mono (by omega)).map
  exact ⟨c f.oracles (fun _ _ _ _ => le_rfl) fun _ _ _ _ => rfl,
    fun x => ((taking_calls (b := 1) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ _ _ => rfl) _ (f.steps x) (0, 0)).mono (by omega)).map,
    c f.hashes (fun _ _ _ _ => le_rfl) fun _ _ _ _ => rfl, c f.messages (fun _ _ _ _ => le_rfl) fun e _ _ _ => by cases e <;> rfl,
    c f.whole (fun _ _ _ _ => le_rfl) fun e _ _ _ => by cases e <;> rfl, c f.parts (fun _ _ _ _ => le_rfl) fun e _ _ _ => by cases e <;> rfl,
    fun j => c (f.opens j) (fun _ _ _ _ => le_rfl) fun _ _ _ _ => rfl,
    fun x => ((taking_calls (o' := fun _ => false) (b := 1) (fun _ _ _ _ => le_rfl) (fun _ e => by rw [e]) (fun _ _ _ _ => rfl) _ (.none _ 0) (0, 0)).mono
      (by omega)).map,
    fun x => ((taking_orderly (A x) (0, 0)).mono (Set.empty_subset _)).map, f.cap⟩
end MoulinBlock.Active.Free
