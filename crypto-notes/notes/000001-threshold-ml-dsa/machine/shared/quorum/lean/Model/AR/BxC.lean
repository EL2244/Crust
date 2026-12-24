import Model.AR.BxB
set_option linter.unusedSimpArgs false
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {x y : SB K}
attribute [local irreducible] unifT

def Easy : BQ K → Prop
  | .eval _ (.vtag ..) => False | .vkey .. => False | .seal .. => False | .enc .. => False | .encTo .. => False | .dec .. => False
  | .pair .. => False | .tell _ => False | _ => True
theorem Easy.pass {q : BQ K} (h : Easy q) : Pass q := by cases q <;> first | trivial | exact h.elim
def Keep (x y : SB K) : Prop := y.1.τ = x.1.τ ∧ y.1.pend = x.1.pend ∧ y.1.opened = x.1.opened ∧ y.1.link = x.1.link
def Gives (x y : SB K) (n : KN K) : Prop := Keep x y ∧ y.1.names = x.1.names ++ [n]
def NewO (x y : SB K) (n : KN K) (c : KCall K) : Prop :=
  NewP x y (fun u => u = gkey x.1 n c ∧ (isVal n = true → Sound x → Owned x.1 u)) ∧ (isVal n = true → noOwn c = true → y.1.priv = x.1.priv)
def Out (x : SB K) (q : BQ K) (a : BA K) (y : SB K) : Prop := Ev x y ∧
  match q with
  | .hash b => ∃ v, a = .y v ∧ (lazy (univ Y) x.1.τ b).Supp (v, y.1.τ) ∧ y = ({ x.1 with τ := y.1.τ }, x.2)
  | .ro c => Keep x y ∧ y.1.names = x.1.names ∧ ∃ z, a = .big z ∧ match c with
      | .pub _ => look y.1.ro c = some z ∧ y.1.priv = x.1.priv
      | .key v u => ans y.1 (.val v) u = some z ∧ NewO x y (.val v) u
  | .ek p => y.1 = x.1 ∧ ∃ k, y.2.keys p = some k ∧ a = .ek k.1
  | .mention v => Keep x y ∧ y.1.names = x.1.names ∧ v ∈ y.1.seen ∧ y.1.priv = x.1.priv
  | .hedge p => Gives x y (.hedge p) ∧ a = .h x.1.names.length ∧ y.1.priv = x.1.priv
  | .derive h c => ∃ n, Gives x y n ∧ a = .h x.1.names.length ∧ (isVal n = true ∨ n = .der (x.1.name h) c) ∧ NewO x y (x.1.name h) c ∧
      (noOwn c = true → y.1.priv = x.1.priv ∧ ((∀ i j th w, c ≠ .vtag i j th w) → DerN y (x.1.name h) c n))
  | .eval h c => Keep x y ∧ y.1.names = x.1.names ∧ ∃ z, a = .big z ∧ ans y.1 (x.1.name h) c = some z ∧ NewO x y (x.1.name h) c
  | .check h c n tag => Keep x y ∧ y.1.names = x.1.names ∧ NewO x y (x.1.name h) c ∧ (isVal (x.1.name h) = false → y.1.priv = x.1.priv) ∧
      ∃ t, a = .bit t ∧ (t = true → ∃ z, tag = z.take n ∧ ans y.1 (x.1.name h) c = some z)
  | .sum sk b => y = x ∧ ∃ t, a = .bit t ∧ (t = true ↔ x.1.bytes (x.1.name sk) = some b)
  | _ => True

theorem Cl.keep {b : ISt K} (g : Cl x b) : Keep x (b, x.2) ∧ b.names = x.1.names := by rw [g.eq]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
theorem Cl.gives {b : ISt K} (g : Cl x b) {n : KN K} (hn : isLow n = true) (hp : isPair n = false := by rfl) :
    Ev x (b.push n, x.2) ∧ Gives x (b.push n, x.2) n :=
  ⟨g.ev.trans (ev_push' (b, x.2) hn hp), g.keep.1, by simp only [ISt.push, g.keep.2]⟩
theorem Ro.keep {b : ISt K} (g : Ro x b) : Keep x (b, x.2) ∧ b.names = x.1.names := g.cl.keep
theorem Ro.priv {b : ISt K} (g : Ro x b) : b.priv = x.1.priv := by rw [g.1]
theorem AllK.ret {st} {α : Type} {p : α → KS K → Prop} {a : α} {k : KS K} (h : p a k) : AllK st p (.ret a : KP K α) k := h
theorem supp_withKey {α : Type} {nk : Nat} {s : RO.KSt K.toKem} {p : Party} {f : RO.KSt K.toKem → K.EK × K.DK → Dist α} {r : α}
    (h : (withKey K.toKem nk s p f).Supp r) : ∃ s' k, s'.keys p = some k ∧ (∀ q u, s.keys q = some u → s'.keys q = some u) ∧
      s'.made = s.made ∧ (f s' k).Supp r := by
  unfold withKey at h; split at h
  · rename_i k e; exact ⟨s, k, e, fun _ _ h => h, rfl, h⟩
  · rename_i e; split at h
    · obtain ⟨_, h, _⟩ := h; cases h
    · obtain ⟨k, _, h⟩ := supp_bind h
      refine ⟨{ s with keys := upd s.keys p (some k), nk := s.nk + 1 }, k, by simp [upd], fun q u hq => ?_, rfl, h⟩
      have : q ≠ p := fun c => by rw [c, e] at hq; cases hq
      simp [upd, this, hq]
theorem ev_keys {b : ISt K} {k : KS K} {k' : RO.KSt K.toKem} (h : ∀ q u, k.keys q = some u → k'.keys q = some u) (hm : k'.made = k.made) :
    Ev (b, k) (b, { k with toKSt := k' }) :=
  Ev0.up ⟨{ Grow.refl (b, k) with
      keys := h
      dec := fun p ct n d => ⟨d.1, by
        have := d.2; unfold decN at this ⊢; dsimp only at this ⊢; split at this
        · exact this
        · cases e : k.keys p with
          | none => rw [e] at this; cases this
          | some u => rw [h p u e]; rwa [e] at this⟩ },
   fun s => { s with kem := fun e he => s.kem e (hm ▸ he) }⟩
end E2E.AR
