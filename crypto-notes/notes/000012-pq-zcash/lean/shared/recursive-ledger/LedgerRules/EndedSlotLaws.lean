import LedgerRules.QuadSlotGames
import LedgerRules.EndedSlotOrder
/-! Laws of the ended slot. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
theorem val_oE : val (oE o) = (val o).ended := rfl
theorem oE_lt (t : StrictTotal o.lt) : (oE o).lt = ended o.lt (zero o) (oneQuad (val o)) := by
  have ne : ∀ x y, (o.lt x y || o.lt y x) = (x != y) := fun x y => by
    have := t.1 x; have := t.2.2 x y; grind
  funext x y
  show ((o.lt x y || o.lt y x) && ((!(o.lt x (zero o) || o.lt (zero o) x) || !(o.lt y (oneQuad (val o)) || o.lt (oneQuad (val o)) y)) ||
    ((o.lt y (zero o) || o.lt (zero o) y) && (o.lt x (oneQuad (val o)) || o.lt (oneQuad (val o)) x) && o.lt x y))) = _
  simp only [ne, ended, bne, Bool.not_not]
theorem oE_ok (t : StrictTotal o.lt) (n : zero o ≠ oneQuad (val o)) : StrictTotal (oE o).lt ∧ Ends (oE o) := by
  show _ ∧ ∀ x, (x ≠ zero o → (oE o).lt (zero o) x = true) ∧ (x ≠ oneQuad (val o) → (oE o).lt x (oneQuad (val o)) = true)
  rw [oE_lt t]
  generalize zero o = z at *; generalize oneQuad (val o) = u at *
  obtain ⟨t1, t2, t3⟩ := t
  refine ⟨⟨fun a => by simp [ended], fun a b c => ?_, fun a b => ?_⟩, fun x => ⟨fun h => by simp [ended, h.symm], fun h => by simp [ended, h]⟩⟩
  · have := t2 a b c; have := t1 c; simp only [ended]; grind
  · have := t3 a b; simp only [ended]; grind
/-- on an order with ends the slot's two arguments are unchanged -/
theorem ended_same (t : StrictTotal o.lt) (e : Ends o) : oE o = o ∧ (val o).ended = val o := by
  have h : oE o = o := by
    suffices (oE o).lt = o.lt from congrArg (fun l => ({ o with lt := l } : Ops W)) this
    rw [oE_lt t]; funext x y
    have := e x; have := e y; have := t.1 x; have := t.2.1 x y x
    simp only [ended]; grind
  exact ⟨h, val_oE.symm.trans (congrArg val h)⟩
theorem Run.dn {vs s} (r : Run o P Hs.ended vs s) : Run (oE o) P Hs vs s := by
  induction r with | nil => exact .nil | snoc _ f e i => exact .snoc i f e
def Sound.ended (N : Sound (oE o) P Hs) : Sound o P Hs.ended :=
  ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, fun r c f z => (N.once r.dn c f z).imp
    fun k mk b n sn ps rows a1 a2 a3 a4 a5 a6 => k mk b n sn ps rows a1 a2 a3 a4 a5 a6.dn⟩
def Law.ended (L : Law (oE o) P Hs) : Law o P Hs.ended :=
  ⟨L.toSound.ended, L.back, L.size, L.cap, L.wide, fun r => L.live r.dn, fun r => L.build_ok r.dn, fun r => L.build_some r.dn,
    fun r => L.undo r.dn, fun r => L.small r.dn⟩
theorem Decl.ended {L : Law (oE o) P Hs} {ok} (d : Decl L ok) : Decl L.ended ok := ⟨d.early, d.kept, d.cap, d.wide⟩
theorem DeclP.ended {L : Law (oE o) P Hs} (d : DeclP L) : DeclP L.ended := ⟨d.kept, d.size, d.store⟩
theorem PubLaw.ended (l : PubLaw (oE o) P Hs) : PubLaw o P Hs.ended :=
  have c : ∀ {Q}, Closed o Q → Closed (oE o) Q := fun c => ⟨c.H, c.num⟩
  ⟨fun q => l.nf (c q), fun q => l.root (c q), fun q _ _ r => l.state (c q) r.dn, l.same, fun q => l.build (c q), fun q => l.store (c q), fun q => l.pub (c q)⟩
instance [f : Flo P Hs] : Flo P Hs.ended := ⟨f.n, f.v, f.life⟩
end LedgerRules.ChainCircuits
