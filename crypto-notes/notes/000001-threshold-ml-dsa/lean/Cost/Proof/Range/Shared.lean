import Cost.Proof.Range.Queries
/-! # Facts that all solvers share -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
variable {F : Form}

instance : Faithful (Keys F.G) := inferInstanceAs (Faithful (Fin F.N → Instance))
instance : ∀ x : Ask F.G, Faithful x.Value := fun x => by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
instance : ∀ x : Move F.G, Faithful x.Reply
  | .hash _ => inferInstanceAs (Faithful Out) | .commit .. => inferInstanceAs (Faithful (Dig × Cover F.G))
  | .ask _ _ x => inferInstanceAs (Faithful (Option x.Value)) | .sign .. => inferInstanceAs (Faithful (Option Sig))
instance : ∀ z : Side F.G, Nonempty z.Ans := fun z => by cases z <;> infer_instance
/-- The marker of moves that the caps rule out. -/
def bad (x : Caps) (y : Move F.G) : Bool := !y.isHash && (x.w < (code y).size ∨ ¬ Neat y)
theorem fits {x : Caps} {y : Move F.G} (h : ¬ y.isHash) (e : bad x y = false) : (code y).size ≤ x.w ∧ Neat y := by simpa [bad, h] using e
theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} : ∀ {p : Prog Q R α}, Leaves P p → Leaves P' p → Leaves (fun a => P a ∧ P' a) p
  | .ret _, h, h' => ⟨h, h'⟩ | .draw _ _, h, h' => fun b => leaves_and (h b) (h' b) | .ask _ _, h, h' => fun b => leaves_and (h b) (h' b)
theorem some_leaf {Q α : Type} {R : Q → Type} [∀ x, Nonempty (R x)] : Prog Q R α → Nonempty α
  | .ret a => ⟨a⟩ | .draw l k => some_leaf (k l.support_nonempty.some) | .ask _ k => some_leaf (k (Classical.arbitrary _))
theorem same_of_close' {β : Type} [Fine F] {p p' : Prog _ (Plain F.G) β} (h : Close (2 ^ 17) 0 p p') : Ladder.Same p p' :=
  same_of_close (O := { Z := Side F.G, V := Side.Ans, query_inj := Faithful.inj, answer_inj := fun _ => Faithful.inj, ρ := 2 ^ 17, g := 0, hash_fits := by decide, fits := fun
    | .cm .., r => (Nilas.dig_size r).trans (by decide) | .pad .., r => (cover_size r).trans (by decide)
    | .g .., r => by have := Nilas.dig_size r.1; have := cover_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega }) h
theorem pointwise_marked {Q' I' α' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] [Data I'] [Data α'] [Nonempty α'] (E : Library) (M : Reduction) {k : ℕ} {m}
    (h : Cost.Plain m M.ans k) (hs : M.ans.simple) {below : Q' → Bool} (hm : ∀ y : Q', m (code y) → below y) :
    Law.Pointwise Move.isHash (Sum.elim below fun _ => false) k (around (F := F) R' E M I' α').host := fun x s hx => by
  refine ⟨(fun r => decode r.1) <$> link E M.ans (pair (code x) s), plain_map _ ?_, ?_⟩
  · rw [link_eq]
    refine plain_via (fun u hu => ?_) (Nilas.plain_marked (h.out _ _) (below_run _ _ hs _))
    rcases u with u | u
    · rw [down]; split_ifs with e
      exacts [⟨hm _ (e.choose_spec.symm ▸ hu), Nat.one_pos, fun _ => trivial⟩, trivial]
    · cases hu
  · exact (if_pos hx).trans (bind_bind (link _ M.ans (pair (code x) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)).symm
end Cost.Range
