import RangeKeys.Proof.FullRoot
import RangeKeys.Proof.Compose
import NilasRoot.Proof.Quantum
/-! # The layers above the game with seeds pass calls on

The reduction of a certificate under a root to the game with seeds is the run of two layers, `toLeaf` of `NilasRoot` and
`translate`. Each answers a call of a hash by the one call that it names, in any state, and makes a bounded number of calls
and moves for each move of the adversary. So a reduction below them stays a reduction (`Compose.Relays.comp`). -/
noncomputable section
namespace RangeKeys.FullRoot
open Common Common.Hop NilasRoot RangeKeys.Root Classical Finset Function
variable {G : Setting} {X : Full.Dealing G}

/-! ## The translation -/
/-- The routine of `translate`. -/
def tAns (_ : Unit) (x : (Open G X).Z ⊕ (leaf G X).Q) : Prog (Full.Move G X ⊕ Empty) (Two Full.Move.Reply Nothing)
    (Two (Open G X).V (leaf G X).R x) := .ask (.inl (moveOf x)) fun r => .ret (replyOf x r)
theorem translate_relays : Compose.Relays (translate G X) Sum.isLeft Full.Move.isHash (fun _ => ()) tAns [] (fun _ => True) 0 1 where
  reads := ⟨fun _ _ _ => rfl, fun _ x k hx => ⟨(congrFun hash_moveOf x).trans hx, le_max_left .., fun _ => trivial⟩⟩
  calls := ⟨fun _ => trivial, fun x _ hx _ => ⟨by
      have : (moveOf x).isHash = false := (congrFun hash_moveOf x).trans (by simpa using hx)
      show Bool.toNat (Full.Move.isHash (moveOf x)) ≤ 0
      rw [this]; rfl, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  sends := ⟨fun _ => trivial, fun x _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  uniform := ⟨fun e => e.elim, fun e => e.elim⟩
  passing := by
    rintro _ ((x | z | z) | x) hx
    iterate 3 exact .inr ⟨.inl _, rfl, rfl, rfl⟩
    exact nomatch hx
  covers := by
    rintro (y | ⟨e, σ⟩ | _ | _ | _) hy
    · cases y with
      | hash x => exact ⟨.inl (.inl x), rfl, rfl⟩
      | commit e op => exact ⟨.inl (.inr (.inl (e, op))), rfl, rfl⟩
      | _ => exact absurd hy (by simp [Full.Move.isHash, RangeKeys.Move.isHash])
    · exact ⟨.inl (.inr (.inr (e, σ))), rfl, rfl⟩
    all_goals exact absurd hy (by simp [Full.Move.isHash])

/-! ## The reduction of `NilasRoot` -/
section Tools
variable {Q α : Type} {R : Q → Type} {all : Bool}
theorem ends_quiet {c : Q → Bool} {p : Prog Q R α} {n : ℕ} {P : α → Prop} (h : NilasRoot.Ends all c p n P) :
    NilasRoot.Ends all (fun _ => false) p 0 P := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨by simp, fun r => ih r (h.2 r)⟩
theorem ends_with {c c' : Q → Bool} {p : Prog Q R α} {n n' : ℕ} {P : α → Prop} (h : NilasRoot.Ends all c p n fun _ => True)
    (h' : NilasRoot.Ends all c' p n' P) : NilasRoot.Ends all c p n P := by
  induction p generalizing n n' with
  | ret a => exact h'
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem ends_marks {c c' : Q → Bool} (hc : ∀ x, c' x = true → c x = true) {p : Prog Q R α} {n : ℕ} {P : α → Prop}
    (h : NilasRoot.Ends all c p n P) : NilasRoot.Ends all c' p n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have l : (c' x).toNat ≤ (c x).toNat := by
      cases e : c' x
      · simp
      · rw [hc x e]
    exact ⟨l.trans h.1, fun r => (ih r (h.2 r)).mono (by omega)⟩
end Tools
section Leaf
variable {Y : Join} (pick : Output Y × Y.leaf.Cert → Desk Y × Y.root.σ → Y.leaf.Cert)
/-- The routine of `toLeaf`: the call that its host makes, read in any state. -/
def lAns (s : (toLeaf Y Prod.fst pick).σ) (x : Y.all.Z ⊕ Y.game.Q) :=
  Prod.fst <$> (toLeaf Y Prod.fst pick).host x s
theorem toLeaf_relays {w₀ w : ℕ} {kinds : List Type} (u : Uniform Y.Z₀.ν kinds)
    (ha : ∀ i x c m, Ends false (fun _ => true) (approves (Y := Y) i x c m) w fun _ => True) {J : Y.root.σ → Prop}
    (f : Ends false (true || ·.isLeft) Y.root.first w₀ (J ·.2))
    (h : ∀ x s, J s → Ends false (true || ·.isLeft) (Y.root.host x s) w₀ (J ·.2)) :
    Compose.Relays (toLeaf Y Prod.fst pick) Sum.isLeft Sum.isLeft id (lAns pick) kinds (J ·.2) (w₀ + w) 1 where
  reads := by
    refine ⟨fun s x hx => ?_, fun s x k hx => ?_⟩
    · rcases x with ((z | z | z) | x)
      iterate 3 rfl
      exact nomatch hx
    · rcases x with ((z | z | z) | x)
      · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
      · exact ⟨le_max_right .., fun _ => trivial⟩
      · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
      · exact nomatch hx
  calls := by simpa using steps_leaf Prod.fst pick (own := true) ha f h
  sends := by
    refine ⟨fun _ => spends ?_, fun x s hx _ => spends ?_, fun _ _ _ => trivial⟩
    · exact Ends.mono (Ends.map (ends_above (c := onBelow fun y => !Sum.isLeft y) (fun _ => by simp) (fun _ => by simp)
        (ends_quiet f)) fun _ h => h) (Nat.zero_le _)
    · rcases x with ((z | z | z) | x)
      iterate 3 exact nomatch hx
      have m := ends_marks (c' := onBelow fun y => !Sum.isLeft y) (by rintro ((y | y) | z) h <;> first | rfl | exact h)
        (Ends.mono (leaf_moves (all := false) Prod.fst pick (fun _ => true) x s) (show _ ≤ 1 by cases x <;> simp [Move.toLeaf]))
      exact ends_with m (leaf_calls Prod.fst pick (own := true) ha h x s ‹_›)
  uniform := u
  passing := by
    rintro s ((z | z | z) | x) hx
    · exact .inr ⟨.inl (.inl (.inl z)), rfl, rfl, rfl⟩
    · exact .inr ⟨.inr z, rfl, rfl, rfl⟩
    · exact .inr ⟨.inl (.inl (.inr z)), rfl, rfl, rfl⟩
    · exact nomatch hx
  covers := by
    rintro ((z | z) | x) hy
    · exact ⟨Sum.inl (Sum.inl z), rfl, rfl⟩
    · exact ⟨Sum.inl (Sum.inr (Sum.inr z)), rfl, rfl⟩
    · exact nomatch hy
end Leaf
end RangeKeys.FullRoot
