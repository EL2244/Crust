import Ogive.Proof.Three.HideFrame
import Ogive.Proof.Three.BaseLaw
/-! # Three signers on the box of terms: the verdict -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {α : Type} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s : St Γ} {a : Rho × Mat}
namespace End
theorem eval_open (A : Mat) (p : Three.Code Γ α) : (Hop.eval G.pub ((open' p).serve (serveSec .plain A) fun _ => none)).1 = Hop.eval (outer G) p := by
  have : seenPub G.pub (fun _ => none) = outer G := funext fun z => by rcases z with y | x | x <;> rfl
  refine (congrArg (fun q => (Hop.eval G.pub q).1) (under_open .plain A _ p)).trans ?_
  rw [eval_map, eval_viaPub, this]
/-- If μ is that of an opened list, the message is that of this list. -/
theorem opened (b : Base G s) (n : ¬ s.hit) (t : Tidy late β e) (w : WiredLists G β e s a) {k} (hk : β.key = some k) {msg : Bytes}
    (m : atY (Common.take 64 (G.pub (atY (PK.of a k.2).encode)) ++ msg) ∈ s.asked)
    (h : Signed β (Common.take 64 (G.pub (atY (Common.take 64 (G.pub (atY (PK.of a k.2).encode)) ++ msg))))) : ¬ Unopened' β msg := by
  obtain ⟨i, d, l, x, live, mu⟩ := h
  obtain ⟨-, o, y, z⟩ := w.lists (i, d) l k x hk
  have := Has.apart b n y ⟨m, rfl⟩ (d := .inr l.mu) (congrArg (some ∘ Sum.inr) z) (congrArg (some ∘ Sum.inr) mu.symm)
  obtain ⟨i', l', x', all⟩ := (t.lists.live d).1 live
  obtain rfl := t.lists.same i i' d l l' x x'
  refine fun c => c ⟨i, d, l, x, List.append_cancel_left (Sum.inl.inj (Cell.ora.inj this)), fun q u => ?_⟩
  obtain ⟨l', r⟩ := Option.isSome_iff_exists.1 (all q u)
  exact ⟨l', r, by rw [t.lists.same _ _ d l l' x r]⟩
end End
theorem ends : Ends := fun Γ G a x₀ o β e s f t v => by
  simp only [last, verdict, if_neg f.1, if_neg f.2]
  cases hk : β.key with
  | none => exact run_pure fun _ _ => id
  | some k =>
    simp only [Option.elim_some]
    have fy (y) : MayPub (Γ := Γ) (.inl y) := ⟨trivial, nofun⟩
    refine (run_open v.guard (blocks_of t.blocks) (only_bind (only_accepts fy _ _ _ _) fun _ => only_bind (only_digest fy _ _) fun _ => only_pure _)).mono ?_
    rintro _ s' b n ⟨rfl, -, mild, asked⟩
    have m : atY (Common.take 64 (G.pub (atY (PK.of a k.2).encode)) ++ o.1) ∈ s'.asked :=
      asked (.inl _) (by rw [asked_bind, asked_bind]; exact List.mem_append_left _ (List.mem_append_right _ (by simp [digest, fips, outer])))
    intro c
    replace c := (End.eval_open ..).symm.trans c
    simp only [eval_bind, eval_pure, decide_eq_true_eq, plain, late, if_true, reduceCtorEq, if_false] at c ⊢
    exact ⟨c.1, c.2.1, fun h => End.opened b n t (v.lists.later mild.later) hk m h c.2.2⟩
end Ogive.Three.Proof.Hide
