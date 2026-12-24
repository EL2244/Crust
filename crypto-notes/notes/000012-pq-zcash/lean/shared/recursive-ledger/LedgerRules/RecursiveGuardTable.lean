import LedgerRules.StaticEquivalence
import LedgerRules.RecursiveNode
/-! The guard table of the recursive design. Every word that honest code can show has a name; names are faithful (val_inj);
    a word is opaque when its guard is hidden (closed_opq); two views with matched names are equivalent (se_of_match). -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv
open LedgerRules.ChainCircuits

def n2 (x y : U) : Term := .num (limbs x y 0 0)
theorem n2_inj {x y x' y' : U} : n2 x y = n2 x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h : limbs x y 0 0 = limbs x' y' 0 0 := by simpa [n2, Int.natCast_inj] using h
  have := x.toNat_lt; have := x'.toNat_lt; have := y.toNat_lt; have := y'.toNat_lt
  simp [limbs] at h
  exact ⟨UInt64.toNat_inj.1 (by omega), UInt64.toNat_inj.1 (by omega)⟩

/-- What the runs of Build have fixed. A run r is one party's part of a plan. The term fields are arbitrary, except that pre is injective in the run and arg in the index. -/
structure Wd where
  pre : Nat → List Term                      -- coin key hk, fresh coin, view
  arg : Nat → U → List Term                  -- what names a coin under the coin key
  act : Nat → U → Bool × Term                -- by the index of th: spend, cm
  (rho gr au : Nat → Term)
  cell : Nat → U → Term × List Term × Term   -- by the index of z: range, handles, rest
  fee : Nat → U → Term × Term                -- by the index of rcm: pk, (w, cap)
  inj : ∀ r s, pre r = pre s → r = s
  ainj : ∀ r i j, arg r i = arg r j → i = j

inductive Ix
  | atom (a b : Nat) | seed (p : Nat) | au (p : Nat) | key (p k j : Nat) | o (p j : Nat) | pk (p j : Nat) | ck (r : Nat) | tau (r : Nat) (i : U)
  | co (r : Nat) (i : U) | a (r : Nat) (i : U) | pad (r : Nat) (i : U) | rho (r : Nat) (i : U) | oo (r : Nat) (i : U)
  | rk (r : Nat) (i : U) | A (r : Nat) (i : U) | aF (r : Nat) (i : U)
  | rcm (sd psi : Term) | cm (rcm pk psi : Term) (v : U) | nf (p j : Nat) (rcm psi : Term) (e : U)

/-! The design's own words as terms (suffix T). -/
def auT (p : Nat) : Term := H 0 [H DomainTagNumber.key [.seed p]]
def vrT (p : Nat) : Term := H DomainTagNumber.key [.seed p, .num 4, .num 0]
def keyT (p k j : Nat) : Term := H DomainTagNumber.key [vrT p, .num k, .num j]
def oT (p j : Nat) : Term := H DomainTagNumber.ow [auT p, keyT p 1 j]
def qT (p j : Nat) : Term := H DomainTagNumber.nk [keyT p 2 j]
def pkT (p j : Nat) : Term := H DomainTagNumber.pk [oT p j, qT p j]
def kT (rcm pk : Term) : Term := H DomainTagNumber.k [rcm, pk]
def cmT (rcm pk psi : Term) (v : U) : Term := H DomainTagNumber.cm [kT rcm pk, psi, n2 v 0]
def mkT (p j : Nat) (rcm psi : Term) : Term := H DomainTagNumber.mk [keyT p 2 j, oT p j, rcm, psi]
variable (W : Wd)
def Wd.ck (r : Nat) : Term := H DomainTagNumber.ck (W.pre r)
def Wd.co (r : Nat) (i : U) : Term := H DomainTagNumber.co (W.ck r :: W.arg r i)
def Wd.al (r : Nat) (i : U) : Term := H DomainTagNumber.al [W.co r i, (W.cell r i).1]
def Wd.rk (r : Nat) (i : U) : Term := H DomainTagNumber.rk (W.al r i :: (W.cell r i).2.1)
def Wd.val : Ix → Term
  | .atom a b => .coin a b | .seed p => .seed p | .au p => auT p | .key p k j => keyT p k j
  | .o p j => oT p j | .pk p j => pkT p j | .co r i => W.co r i | .ck r => W.ck r | .tau r i => H 0 [H DomainTagNumber.key [W.co r i]]
  | .a r i => if (W.act r i).1 then H DomainTagNumber.as [W.co r i, (W.act r i).2] else H DomainTagNumber.ao [W.co r i, (W.act r i).2]
  | .pad r i => H DomainTagNumber.pad [W.rho r, W.co r i]
  | .rho r i => H DomainTagNumber.r [W.co r i, W.gr r]
  | .oo r i => H DomainTagNumber.ow [W.au r, W.co r i]
  | .rk r i => W.rk r i
  | .A r i => H DomainTagNumber.A [W.rk r i, (W.cell r i).2.2]
  | .aF r i => H DomainTagNumber.f [kT (W.co r i) (W.fee r i).1, (W.fee r i).2]
  | .rcm sd psi => H DomainTagNumber.rcm [sd, psi]
  | .cm rcm pk psi v => cmT rcm pk psi v
  | .nf p j rcm psi e => H DomainTagNumber.nf [mkT p j rcm psi, n2 0 0, n2 e 0]

theorem co_inj {r s : Nat} {i j : U} : W.co r i = W.co s j ↔ r = s ∧ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  simp only [Wd.co, Wd.ck, H_inj, true_and, List.cons.injEq] at h
  obtain rfl := W.inj _ _ h.1
  exact ⟨rfl, W.ainj _ _ _ h.2⟩
theorem ck_inj {r s : Nat} : W.ck r = W.ck s ↔ r = s := ⟨fun h => W.inj _ _ (by simpa [Wd.ck] using h), fun h => by rw [h]⟩

def tag : Term → Nat | .h g _ => g | .seed _ => 100 | .coin .. => 101 | _ => 200
@[simp] theorem tag_H {g xs} : tag (H g xs) = g := rfl
def Ix.cls : Ix → Nat
  | .atom .. => 101 | .seed _ => 100 | .au _ | .tau .. => 0 | .ck _ => DomainTagNumber.ck | .key .. => DomainTagNumber.key | .o .. | .oo .. => DomainTagNumber.ow | .pk .. => DomainTagNumber.pk | .co .. => DomainTagNumber.co
  | .a .. => DomainTagNumber.as | .pad .. => DomainTagNumber.pad | .rho .. => DomainTagNumber.r | .rk .. => DomainTagNumber.rk | .A .. => DomainTagNumber.A | .aF .. => DomainTagNumber.f
  | .rcm .. => DomainTagNumber.rcm | .cm .. => DomainTagNumber.cm | .nf .. => DomainTagNumber.nf
def fold (g : Nat) : Nat := if g = DomainTagNumber.ao then DomainTagNumber.as else g
theorem tag_val (x : Ix) : fold (tag (W.val x)) = x.cls := by
  cases x <;> try rfl
  simp only [Wd.val]; split <;> rfl

/-- Names are faithful: two words are equal iff their names are. -/
theorem val_inj {x y : Ix} (h : W.val x = W.val y) : x = y := by
  have c : x.cls = y.cls := by rw [← tag_val W, ← tag_val W, h]
  have ck : ∀ r i p k j, W.co r i ≠ keyT p k j := by intro r i p k j; simp [Wd.co, keyT]
  cases x <;> cases y <;> simp only [Ix.cls] at c <;> (try exact absurd c (by decide)) <;>
    simp only [Wd.val, Wd.rk, Wd.al] at h <;> (try split at h) <;> (try split at h) <;>
    simp [auT, keyT, vrT, oT, qT, pkT, kT, cmT, mkT, n2_inj, co_inj, ck_inj, DomainTagNumber.as, DomainTagNumber.ao, Int.natCast_inj] at h <;> simp_all [Wd.co, DomainTagNumber.co, DomainTagNumber.key, H]

variable {ι : Type} (nm : ι → Ix)
abbrev Wd.fr : ι → Term := fun x => W.val (nm x)
def Hid (y : Ix) : Prop := ∀ x, nm x ≠ y
theorem words : Words (W.fr nm) := by
  intro x a b h; have := tag_val W (nm x); simp only [Wd.fr] at h; rw [h] at this
  cases hx : nm x <;> simp [hx, Ix.cls, tag, fold, DomainTagNumber.ow, DomainTagNumber.nk, DomainTagNumber.pk, DomainTagNumber.k, DomainTagNumber.cm, DomainTagNumber.mk, DomainTagNumber.nf, DomainTagNumber.pad, DomainTagNumber.as, DomainTagNumber.ao, DomainTagNumber.f, DomainTagNumber.rk, DomainTagNumber.A, DomainTagNumber.al, DomainTagNumber.key, DomainTagNumber.co, DomainTagNumber.r, DomainTagNumber.rcm, DomainTagNumber.ck] at this
variable {W nm}
theorem hid_sec {y : Ix} (o : Opq (W.fr nm) (W.val y)) (h : Hid nm y) : Sec (W.fr nm) (W.val y) :=
  o.sec fun x e => h x (val_inj W e)
/-- inner words (k, mk, al, H(nk), dig) are never shown: one with a secret argument is secret -/
theorem inner_sec {g : Nat} {xs : List Term} (hg : g ∈ [DomainTagNumber.k, DomainTagNumber.mk, DomainTagNumber.al, DomainTagNumber.nk, DomainTagNumber.dig]) {t : Term}
    (s : Sec (W.fr nm) t) (m : t ∈ xs) : Sec (W.fr nm) (H g xs) := by
  refine (opq_H (words W nm) s m).sec fun x e => ?_
  have := tag_val W (nm x); simp only [Wd.fr] at e; rw [e] at this
  simp at hg
  cases hx : nm x <;> rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [hx, Ix.cls, fold, DomainTagNumber.dig, DomainTagNumber.ow, DomainTagNumber.nk, DomainTagNumber.pk, DomainTagNumber.k, DomainTagNumber.cm, DomainTagNumber.mk, DomainTagNumber.nf, DomainTagNumber.pad, DomainTagNumber.as, DomainTagNumber.ao, DomainTagNumber.f, DomainTagNumber.rk, DomainTagNumber.A, DomainTagNumber.al, DomainTagNumber.key, DomainTagNumber.co, DomainTagNumber.r, DomainTagNumber.rcm, DomainTagNumber.ck] at this

variable (W nm)
/-- Every run has a secret among coin key hk, fresh coin and view. -/
def Fresh : Prop := ∀ r, ∃ t ∈ W.pre r, Sec (W.fr nm) t
/-- a coin and the coin key of its run are hidden -/
def HC (r : Nat) (i : U) : Prop := Hid nm (.co r i) ∧ Hid nm (.ck r)
/-- The table. -/
def Closed : Ix → Prop
  | .atom .. | .seed _ | .ck _ => True
  | .co r _ => Hid nm (.ck r)
  | .au p | .key p .. => Hid nm (.seed p)
  | .o p j => Hid nm (.seed p) ∧ (Hid nm (.au p) ∨ Hid nm (.key p 1 j))
  | .pk p j => Hid nm (.seed p) ∧ Hid nm (.key p 2 j)
  | .a r i | .pad r i | .rho r i | .rk r i | .tau r i => HC nm r i
  | .oo r i => HC nm r i ∨ Sec (W.fr nm) (W.au r)
  | .A r i => HC nm r i ∧ Hid nm (.rk r i)
  | .aF r i => HC nm r i
  | .rcm sd _ => Sec (W.fr nm) sd
  | .cm rcm pk .. => Sec (W.fr nm) rcm ∨ Sec (W.fr nm) pk
  | .nf p j rcm .. => (Hid nm (.seed p) ∧ Hid nm (.key p 2 j)) ∨ Sec (W.fr nm) rcm

variable {W nm}
theorem closed_opq (F : Fresh W nm) {y : Ix} (c : Closed W nm y) : Opq (W.fr nm) (W.val y) := by
  have w := words W nm
  have ck : ∀ r, Opq (W.fr nm) (W.ck r) := fun r => by obtain ⟨t, m, s⟩ := F r; exact opq_H w s m
  have co : ∀ {r i}, Hid nm (.ck r) → Opq (W.fr nm) (W.co r i) := fun h => opq_H w (hid_sec (y := .ck _) (ck _) h) (by simp [Wd.val])
  have sco : ∀ {r i}, HC nm r i → Sec (W.fr nm) (W.co r i) := fun h => hid_sec (y := .co _ _) (co h.2) h.1
  have sd : ∀ {p}, Hid nm (.seed p) → Sec (W.fr nm) (.seed p) := fun h => hid_sec (y := .seed _) opq_seed h
  have au0 : ∀ {t}, Sec (W.fr nm) t → Opq (W.fr nm) (H 0 [H DomainTagNumber.key [t]]) := fun {t} h =>
    opq_H w (t := H DomainTagNumber.key [t]) ((opq_H w h (by simp)).sec fun x e => by
      have := tag_val W (nm x); simp only [Wd.fr] at e; rw [e] at this
      cases hx : nm x <;> simp [hx, Ix.cls, fold, DomainTagNumber.ow, DomainTagNumber.pk, DomainTagNumber.cm, DomainTagNumber.nf, DomainTagNumber.pad, DomainTagNumber.as, DomainTagNumber.ao, DomainTagNumber.f, DomainTagNumber.rk, DomainTagNumber.A, DomainTagNumber.key, DomainTagNumber.co, DomainTagNumber.r, DomainTagNumber.rcm, DomainTagNumber.ck] at this
      simp [hx, Wd.val, keyT] at e) (by simp)
  have au : ∀ {p}, Hid nm (.seed p) → Opq (W.fr nm) (auT p) := fun h => au0 (sd h)
  have vr : ∀ {p}, Hid nm (.seed p) → Sec (W.fr nm) (vrT p) := fun {p} h => (opq_H w (sd h) (by simp)).sec fun x e => by
    have := tag_val W (nm x); simp only [Wd.fr] at e; rw [e] at this
    cases hx : nm x <;> simp [hx, Ix.cls, fold, DomainTagNumber.ow, DomainTagNumber.pk, DomainTagNumber.cm, DomainTagNumber.nf, DomainTagNumber.pad, DomainTagNumber.as, DomainTagNumber.ao, DomainTagNumber.f, DomainTagNumber.rk, DomainTagNumber.A, DomainTagNumber.key, DomainTagNumber.co, DomainTagNumber.r, DomainTagNumber.rcm, DomainTagNumber.ck] at this
    simp [hx, Wd.val, keyT, vrT] at e; cases e.1
  have ky : ∀ {p k j}, Hid nm (.seed p) → Hid nm (.key p k j) → Sec (W.fr nm) (keyT p k j) :=
    fun h h' => hid_sec (y := .key _ _ _) (opq_H w (vr h) (by simp)) h'
  have rk : ∀ {r i}, HC nm r i → Opq (W.fr nm) (W.rk r i) :=
    fun {r i} h => opq_H w (t := W.al r i) (inner_sec (by simp) (sco h) (by simp)) (by simp)
  cases y with
  | atom => exact opq_coin
  | seed => exact opq_seed
  | ck r => exact ck r
  | co r i => exact co c
  | tau r i => exact au0 (sco c)
  | au p => exact au c
  | key p k j => exact opq_H w (vr c) (by simp)
  | o p j =>
    rcases c with ⟨s, h | h⟩
    · exact opq_H w (hid_sec (y := .au p) (au s) h) (by simp [Wd.val])
    · exact opq_H w (ky s h) (by simp)
  | pk p j => exact opq_H w (t := qT p j) (inner_sec (by simp) (ky c.1 c.2) (by simp)) (by simp)
  | a r i =>
    simp only [Wd.val]; split
    · exact opq_H w (sco c) (by simp)
    · exact opq_H w (sco c) (by simp)
  | pad r i => exact opq_H w (sco c) (by simp)
  | rho r i => exact opq_H w (sco c) (by simp)
  | oo r i => rcases c with h | h
              · exact opq_H w (sco h) (by simp)
              · exact opq_H w h (by simp)
  | rk r i => exact rk c
  | A r i => exact opq_H w (hid_sec (y := .rk r i) (rk c.1) c.2) (by simp [Wd.val])
  | aF r i => exact opq_H w (t := kT (W.co r i) (W.fee r i).1) (inner_sec (by simp) (sco c) (by simp)) (by simp)
  | rcm s psi => exact opq_H w c (by simp)
  | cm rcm pk psi v =>
    rcases c with h | h <;> exact opq_H w (t := kT rcm pk) (inner_sec (by simp) h (by simp)) (by simp)
  | nf p j rcm psi e =>
    rcases c with h | h
    · exact opq_H w (t := mkT p j rcm psi) (inner_sec (by simp) (ky h.1 h.2) (by simp)) (by simp)
    · exact opq_H w (t := mkT p j rcm psi) (inner_sec (by simp) h (by simp)) (by simp)
theorem closed_sec (F : Fresh W nm) {y : Ix} (c : Closed W nm y) (h : Hid nm y) : Sec (W.fr nm) (W.val y) :=
  hid_sec (closed_opq F c) h

/-- Matched names: each shown word is closed in both worlds or rebuilt by one recipe, and names repeat alike. -/
theorem se_of_match {W W' : Wd} {nm nm' : ι → Ix} (F : Fresh W nm) (F' : Fresh W' nm')
    (st : ∀ x, Blt (W.fr nm) (W'.fr nm') (W.val (nm x)) (W'.val (nm' x)) ∨ (Closed W nm (nm x) ∧ Closed W' nm' (nm' x)))
    (eq : ∀ x y, Closed W nm (nm x) → Closed W' nm' (nm' x) → Closed W nm (nm y) → Closed W' nm' (nm' y) →
      (nm x = nm y ↔ nm' x = nm' y)) : SE (W.fr nm) (W'.fr nm') := by
  have nb : ∀ {x}, Opq (W.fr nm) (W.val (nm x)) ∨ Opq (W'.fr nm') (W'.val (nm' x)) → Closed W nm (nm x) ∧ Closed W' nm' (nm' x) :=
    fun {x} h => (st x).resolve_left fun ⟨r, n, a, b⟩ => h.elim (fun o => o r n a) (fun o => o r n b)
  refine se_of_pres (fun x => (st x).imp id fun c => ⟨closed_opq F c.1, closed_opq F' c.2⟩) (fun x y o e => ?_) (fun x y o e => ?_)
  · have cx := nb (.inl o); have cy := nb (x := y) (.inl (by have := o; simp only [Wd.fr] at e this; rwa [e] at this))
    simp only [Wd.fr]; rw [(eq x y cx.1 cx.2 cy.1 cy.2).1 (val_inj W e)]
  · have cx := nb (.inr o); have cy := nb (x := y) (.inr (by have := o; simp only [Wd.fr] at e this; rwa [e] at this))
    simp only [Wd.fr]; rw [(eq x y cx.1 cx.2 cy.1 cy.2).2 (val_inj W' e)]
end LedgerRules.Priv
