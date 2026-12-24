import Model.AR.BxLf
import Model.AR.BxJ
set_option linter.unusedSimpArgs false
/-! One program on both stores, with what it gives on the left. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {α β : Type} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT

def Twice (c : Cx) (σ : Sh K) (T : BP K α) (x : SB K) (Q : α → SB K → Prop) : Prop := ∀ z D, Same x z →
  Tri c D T (loc c.cd c.nk c.cm σ T) x z fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.priv = x.1.priv ∧ Q a y
namespace Twice
variable {T : BP K α} {P Q : α → SB K → Prop}
theorem ret {a : α} (so : Sound x) (h : Q a x) : Twice c σ (.ret a) x Q := fun _ _ hs => Tri.ret ⟨rfl, .refl hs so, rfl, rfl, h⟩
theorem fail : Twice c σ (Prog.fail : BP K α) x Q := fun _ _ _ => Tri.fail
theorem of (so : Sound x) (hT : AllQ (fun q => Plain q ∧ Dry q) T) (h : Post c T x Q) : Twice c σ T x Q := fun _ _ hs =>
  (((tri_loc (hT.mono fun _ q => q.1) hs so).post (Post.dry (hT.mono fun _ q => q.2))).post h).mono
    (fun _ _ _ _ q => ⟨q.1.1.1, q.1.1.2.1, q.1.1.2.2, q.1.2, q.2⟩) fun _ _ q => q
theorem bind {k : α → BP K β} {S : β → SB K → Prop} (h : Twice c σ T x P) (H : ∀ a y, P a y → Grow x y → Sound y → Twice c σ (k a) y S) :
    Twice c σ (T.bind k) x S := fun z D hs => by
  rw [loc_bind]
  refine Tri.bind (h z _ hs) fun a y b v ⟨e, B, e1, e2, p⟩ => ?_
  subst e
  exact (H b y p B.grow B.sound v D B.same).mono (fun _ _ _ _ q => ⟨q.1, B.trans q.2.1, q.2.2.1.trans e1, q.2.2.2.1.trans e2, q.2.2.2.2⟩) fun _ _ q => q
theorem map {g : α → β} {S : β → SB K → Prop} (h : Twice c σ T x P) (H : ∀ a y, P a y → Grow x y → S (g a) y) : Twice c σ (T.map g) x S :=
  h.bind fun a y p u s => ret s (H a y p u)
theorem each {f : α → BP K β} {I : α → β → SB K → Prop} (hI : ∀ a b y y', I a b y → Grow y y' → I a b y')
    (J : SB K → Prop) (hJ : ∀ y y', J y → Grow y y' → J y') (l : List α) (so : Sound x) (hx : J x)
    (h : ∀ a ∈ l, ∀ y, Sound y → J y → Twice c σ (f a) y (I a)) :
    Twice c σ (each f l) x fun bs y => bs.length = l.length ∧ ∀ e ∈ l.zip bs, I e.1 e.2 y := by
  induction l generalizing x with
  | nil => exact ret so ⟨rfl, fun _ h => by cases h⟩
  | cons a l ih =>
    refine bind (h a List.mem_cons_self x so hx) fun b y p g s => ?_
    refine (ih s (hJ _ _ hx g) fun a' ha => h a' (List.mem_cons_of_mem _ ha)).map fun bs y' q g' => ⟨by simp [q.1], fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact hI _ _ _ _ p g'
    · exact q.2 e he
theorem key {q : BQ K} {k : BA K → BP K α} (h : KeyQ q) {R : BA K → SB K → Prop}
    (H : ∀ r, (c.st K x q).Supp r → (∃ n, KeyOut x r.2 n) ∧ R r.1 r.2) (hk : ∀ a y, R a y → Sound y → Twice c σ (k a) y Q) :
    Twice c σ (.ask q k) x Q := fun z D hs => by
  refine Tri.bind (T := .ask q .ret) (k := k) (k' := fun a => loc c.cd c.nk c.cm σ (k a)) (tri_key (σ := σ) h hs H) fun a y b v ⟨e, B, e1, e2, p⟩ => ?_
  subst e
  exact (hk b y p B.sound v D B.same).mono (fun _ _ _ _ q => ⟨q.1, B.trans q.2.1, q.2.2.1.trans e1, q.2.2.2.1.trans e2, q.2.2.2.2⟩) fun _ _ q => q
theorem ct {q : BQ K} {k} (h : KeyQ q) (H : ∀ r, (c.st K x q).Supp r → CtOut x k r) : Twice c σ (getCt q) x fun u y =>
    u.2 < y.1.names.length ∧ look y.1.encs k = some (u.1, y.1.name u.2) ∧ look y.2.L.mk' u.2 = some (y.1.name u.2) :=
  key h (R := fun a y => CtOut x k (a, y)) (fun r hr => ⟨let ⟨n, _, o, _⟩ := H r hr; ⟨n, o⟩, H r hr⟩) fun a y ⟨n, t, o, e, p1, p2⟩ s => by
    cases e; exact ret s ⟨o.lt, by rw [name_last o.names]; exact p1, by rw [name_last o.names]; exact p2⟩
theorem dec (so : Sound x) (p ct) : Twice c σ (getH (.dec p ct)) x fun b y =>
    b < y.1.names.length ∧ DecAt y p ct (y.1.name b) ∧ look y.2.L.mk' b = some (y.1.name b) ∧ Leaf y (y.1.name b) :=
  key (R := fun a y => ∃ n, KeyOut x y n ∧ a = .h x.1.names.length ∧ DecAt y p ct n ∧ look y.2.L.mk' x.1.names.length = some n ∧ Leaf x n)
    trivial (fun r hr => ⟨let ⟨n, o, _⟩ := key_dec so hr; ⟨n, o⟩, key_dec so hr⟩) fun a y ⟨n, o, e, p1, p2, p3⟩ s => by
    cases e; exact ret s ⟨o.lt, by rw [name_last o.names]; exact ⟨p1, p2, p3.up o.grow⟩⟩
theorem pair {a b i j cx lo hi} (so : Sound x) (ne : i ≠ j) (ha : look x.2.L.mk' a = some (x.1.name a) ∧ Leaf x (x.1.name a))
    (hb : look x.2.L.mk' b = some (x.1.name b) ∧ Leaf x (x.1.name b)) : Twice c σ (getH (.pair a b i j cx lo hi)) x fun k y =>
      k < y.1.names.length ∧ PairM y (x.1.name a) (x.1.name b) i j cx lo hi (y.1.name k) :=
  key (R := fun u y => ∃ n, KeyOut x y n ∧ u = .h x.1.names.length ∧ PairM y (x.1.name a) (x.1.name b) i j cx lo hi n) trivial
    (fun r hr => ⟨let ⟨n, o, _⟩ := key_pair so ne ha hb hr; ⟨n, o⟩, key_pair so ne ha hb hr⟩)
    fun a y ⟨n, o, e, p⟩ s => by cases e; exact ret s ⟨o.lt, by rw [name_last o.names]; exact p⟩
end Twice
theorem tri_enc {D} {sv : Nat} {tk : Tk} {i j : Id} {tg : Party ⊕ K.EK} (hs : Same x z) (so : Sound x)
    (hv : sv < x.1.names.length ∧ SB.isTree (x.1.name sv)) (ht : ∀ p, tg = .inl p → p = partyAt tk.1 j) :
    let q : BQ K := match tg with | .inl p => .enc sv tk i j p | .inr e => .encTo sv tk i j e
    Tri c D (getCt q) (loc c.cd c.nk c.cm σ (getCt q)) x z fun u y b z' => b = u ∧ Both x z y z' ∧ z'.known = z.known ∧
      y.1.priv = x.1.priv ∧ u.2 < y.1.names.length ∧ look y.1.encs ((x.1.name sv, tk), i, j, tg) = some (u.1, y.1.name u.2) ∧
      look y.2.L.mk' u.2 = some (y.1.name u.2) := by
  cases tg with
  | inl p => cases ht p rfl; exact Twice.ct (q := .enc sv tk i j _) trivial (fun _ h => key_enc so hv h) z D hs
  | inr e => exact Twice.ct (q := .encTo sv tk i j e) trivial (fun _ h => key_encTo so hv h) z D hs

end E2E.AR
