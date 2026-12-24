import LargeFew.Proof.Wire.Rules.Wp

/-! # The cells that each board reads, and the posts of one move -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {α : Type}
attribute [local irreducible] each

/-- A call of a cell that meets P. -/
def On (P : Table R → Prop) : Empty ⊕ Table R → Prop | .inl _ => True | .inr z => P z
theorem on_look {P : Table R → Prop} {z : Table R} (h : P z) : Only (On P) (fun _ => True) (look (X := Empty) (Y := fun _ => Unit) z) := ⟨h, fun _ => trivial⟩
theorem on_cells {P : Table R → Prop} {Φ : α → Prop} {q : Bare R α} (h : Only (On P) Φ q) : Only P Φ (onCells q) :=
  h.via fun | .inr _, e => ⟨e, fun _ => trivial⟩
/-- The posts of the caller to the board for sums, as far as cells go. -/
def Sum.Clean : Sum.Post R → Prop | .other _ => False | .hash z => ¬ Toss.Mine (.hash z) | _ => True
theorem real_cells {x : Sum.Post R} (h : Sum.Clean x) (M) : Only (¬ Toss.Mine ·) (fun _ => True) (Sum.real C C' Cs x M) := by
  cases x with
  | other => exact h.elim
  | hash z => exact on_cells (.map (on_look h) fun _ => trivial)
  | hand => refine on_cells ?_; unfold hand eachAttempt; dsimp only; repeat' first | exact on_look id | exact trivial | apply Only.seq | apply Only.map | apply Only.ite | apply Only.each | apply Only.mapM | intro _
  | step => refine on_cells ?_; unfold send shares keys bodies chain; dsimp only; repeat' first | exact on_look id | exact trivial | apply Only.seq | apply Only.map | apply Only.ite | apply Only.each | apply Only.mapM | intro _
  | respond => refine on_cells ?_; unfold respond shares; dsimp only; repeat' first | exact on_look id | exact trivial | apply Only.seq | apply Only.map | apply Only.ite | apply Only.each | apply Only.mapM | intro _
  | «show» => exact on_cells (.map (on_look id) fun _ => trivial)
/-- The replies of the lean board for coins. -/
def Toss.Lean (Cs : Finset p.Signer) : (x : Toss.Post R) → x.Reply → Prop
  | .take _ _ _ ok, r | .test _ _ _ _ ok, r => r → ok
  | .list j l last, r => ∀ b ∈ r.1, last ∧ (b ∈ l.signers \ Cs ∨ b = j)
  | _, _ => True
theorem read_cells (M : Coins p) (j n i e) : Only (On (R := R) Toss.Mine) (fun _ => True) (M.read j n i e : Bare R _) := by
  unfold Coins.read; cases M.set (j, n, i, e); exacts [on_look trivial, trivial]
def Toss.Own : Toss.Post R → Prop | .other _ => False | _ => True
theorem lean_cells {x : Toss.Post R} (h : Toss.Own x) (M) : Only Toss.Mine (fun r => Toss.Lean Cs x r.1) (Toss.lean C Cs x M) := by
  cases x with
  | other => exact h.elim
  | hash => exact on_cells (.map (read_cells ..) fun _ => trivial)
  | draw => refine on_cells ?_; repeat' first | exact on_look trivial | exact trivial | apply Only.seq | apply Only.map | apply Only.ite | apply Only.each | apply Only.mapM | intro _
  | macs => refine on_cells ?_; unfold macs; repeat' first | exact on_look trivial | exact trivial | apply Only.seq | apply Only.map | apply Only.ite | apply Only.each | apply Only.mapM | intro _
  | take => refine on_cells (.map ?_ fun _ => And.right); unfold macsHold; repeat' first | exact on_look trivial | exact trivial | apply Only.seq | apply Only.map | apply Only.ite | apply Only.each | apply Only.mapM | intro _
  | test => exact on_cells (.map (.map (.each fun _ => .ite (fun _ => read_cells ..) fun _ => trivial) fun _ => trivial) fun _ => And.right)
  | list j l last =>
    have rest {b : Option p.Signer} (hb : ∀ c ∈ b, last ∧ (c ∈ l.signers \ Cs ∨ c = j)) (e : Word) : Only (On (R := R) Toss.Mine)
        (fun r => Toss.Lean Cs (R := R) (.list j l last) r.1) ((fun S => ((b, fun i => (M.found l i).getD 0, e), S)) <$> (M.tie j (l.coin.1.salt j) l.coin.2 e : Bare R _)) :=
      .map (.map (on_look trivial) fun _ => trivial) fun _ => hb
    refine on_cells (.ite (fun t => .bind (.seq (.each fun _ => .ite (fun _ => on_look trivial) fun _ => trivial) fun c => rest fun b e => ⟨t, ?_⟩)) fun _ => rest nofun)
    rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
    · exact .inl (mem_filter.1 (mem_of_min e)).1
    · split_ifs at e; cases e; exact .inr rfl

end LargeFew.Wire
