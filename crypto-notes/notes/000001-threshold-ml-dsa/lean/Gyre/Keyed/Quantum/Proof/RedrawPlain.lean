import Gyre.Keyed.Quantum.Proof.RedrawSame
/-! # Honest code that reads no stream runs alike in games 2 and 3 -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- A call that reads no stream and no tag. -/
def NoStream : Service p.N π ⊕ In p π → Prop
  | .inr (.stream ..) | .inr (.tag ..) => False
  | _ => True
abbrev PathN {β : Type} (c : Code p π β) : Prop := Path (NoStream (p := p) (π := π)) (fun _ _ => True) (fun _ => True) c
theorem pn_ask {y : In p π} (h : NoStream (.inr y)) : PathN (ask y) := ⟨h, fun _ _ => trivial⟩
theorem pn_use (y : Service p.N π) : PathN (use y) := ⟨trivial, fun _ _ => trivial⟩
theorem pn_hash (x : Node p π) : PathN (hash x) := pn_ask trivial
variable (z : Seeds p.N π) (ν : ℕ → Digest)
/-- One call that reads no stream, in games 2 and 3, on matched tables. -/
theorem hostL_plain {m m' : Mem p π} (hs : m.state = m'.state) (ho : m.opened = m'.opened) {D : Digest → Party p → Prop}
    (x : Service p.N π ⊕ In p π) (ok : NoStream x) {b : Book p.N π} {l : Log p π} {U U' : Part p π} (h : Match D m'.streams U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ True ∧ r.2.1 = r'.2.1 ∧ Match D m'.streams r.2.2 r'.2.2) 1 0
      (under (ro law₂) (hostL z ν False m) x ((b, l), U)) (under (ro law₂) (hostL z ν True m') x ((b, l), U')) := by
  rcases x with y | y
  · unfold under hostL
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((Path.couples (ok := fun _ => False) (Rel := fun V V' => V = U ∧ V' = U')
      (fun _ _ _ f _ => f.elim) (path_service z y b) ⟨rfl, rfl⟩).mono ?_ le_rfl le_rfl)
    rintro ⟨r, V⟩ ⟨r', V'⟩ ⟨e1, -, rfl, rfl⟩
    dsimp only at e1 ⊢
    subst e1
    exact ⟨rfl, trivial, rfl, h⟩
  · have hy : ∀ k sid i l, y ≠ .stream k sid i l := fun k sid i l e => by subst e; exact ok
    unfold under hostL
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp, look_same z ν hs ho True False True hy]
    refine Coupled.map ((match_runs (open_look z ν True True m' hy) h).mono ?_ le_rfl le_rfl)
    rintro ⟨v, V⟩ ⟨v', V'⟩ ⟨e1, hV⟩
    dsimp only at e1 hV ⊢
    subst e1
    exact ⟨rfl, trivial, rfl, hV⟩
/-- A run of honest code that reads no stream, in games 2 and 3, on matched tables. -/
theorem inside_plain {m m' : Mem p π} (hs : m.state = m'.state) (ho : m.opened = m'.opened) (hb : m.book = m'.book)
    {D : Digest → Party p → Prop} {post : α → Prop} {c : Code p π α} (hc : Path (NoStream (p := p) (π := π)) (fun _ _ => True) post c)
    (l : Log p π) {U U' : Part p π} (h : Match D m'.streams U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ post r.1.1.1 ∧ Match D m'.streams r.2 r'.2) 1 0
      (lawWith (ro law₂) (inside z ν False m (logged c l)) U) (lawWith (ro law₂) (inside z ν True m' (logged c l)) U') := by
  rw [lawWith_inside, lawWith_inside, ← hb]
  refine Coupled.map ((Path.couples (Rel := fun u u' => u.1 = u'.1 ∧ Match D m'.streams u.2 u'.2)
    (fun x u u' ok hu => ?_) hc (s := ((m.book, l), U)) (t := ((m.book, l), U')) ⟨rfl, h⟩).mono ?_ le_rfl le_rfl)
  · obtain ⟨⟨b, l'⟩, V⟩ := u; obtain ⟨⟨b', l''⟩, V'⟩ := u'
    obtain ⟨e, hV⟩ := hu
    dsimp only at e hV
    cases e
    exact (hostL_plain z ν hs ho x ok hV).mono (fun r r' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) le_rfl le_rfl
  · rintro ⟨a, ⟨b, l'⟩, V⟩ ⟨a', ⟨b', l''⟩, V'⟩ ⟨e, hp, e2, hV⟩
    dsimp only at e e2 hV hp ⊢
    cases e; cases e2
    exact ⟨rfl, hp, hV⟩

section
variable (enc : Use × Digest → Bytes)
theorem pn_signedBy (i : Party p) (u : Use) (x : Node p π) (sg : Option π.sig.Sig) : PathN (signedBy enc i u x sg) := by
  refine (pn_hash x).bind fun d _ => ?_
  cases sg with
  | none => trivial
  | some sg => exact pn_use _
theorem pn_signOn (i : Party p) (u : Use) (x : Node p π) : PathN (signOn enc i u x) := (pn_hash x).bind fun _ _ => pn_use _
theorem pn_gamma (sid : Digest) (i : Party p) (d : List Digest) : PathN (gamma (π := π) sid i d) :=
  (pn_hash _).bind fun _ _ => pn_ask (by trivial)
theorem pn_masked (b : Bool) (c : π.kem.CT × Key) (sid : Digest) (i l : Party p) (κ : Digest) (k : Key) :
    PathN (masked b c sid i l κ k) := (pn_ask (by trivial)).map fun _ _ => trivial
theorem pn_vetted (c : Record p π) (task : Digest) (M : Hellos p π) (hellos : Sigs p π) (o : Party p → Sigs p π) :
    PathN (vetted enc c task M hellos o) := by
  unfold vetted
  refine (Path.each' fun i => ?_).bind fun _ _ => (Path.each' fun l => Path.each' fun i => ?_).bind fun _ _ => trivial
  · cases M i with
    | none => trivial
    | some m => exact pn_signedBy ..
  · cases o l i with
    | none => trivial
    | some s => exact (pn_signedBy ..).map fun _ _ => trivial
theorem pn_checkList (c : Record p π) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) :
    PathN (checkList enc c x M a o) := by
  unfold checkList
  refine (pn_vetted ..).bind fun _ _ => ?_
  split
  · trivial
  · exact Path.bind (mid := fun _ => True) (pn_hash _) fun _ _ => Path.bind (mid := fun _ => True) (Path.each' fun _ => pn_use _) fun _ _ => trivial
theorem pn_parcels (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (k : (Party p → Key) × (Party p → Key))
    (u : Party p → Rows p Fq) : PathN (parcels x sid M o k u) := by
  unfold parcels
  refine (Path.each' fun l => ?_).bind fun _ _ => (Path.mapM _ fun _ _ => pn_hash _).map fun _ _ => trivial
  cases (M l).filter fun _ => l ≠ x.party with
  | none => trivial
  | some mm =>
    refine Path.bind (mid := fun _ => True) ?_ fun e _ => ?_
    · split
      · trivial
      · exact pn_use _
    · split
      · exact (pn_ask (by trivial)).bind fun _ _ => (pn_masked ..).bind fun _ _ => trivial
      · trivial
end
end Gyre.Keyed.Typed.Lifted
