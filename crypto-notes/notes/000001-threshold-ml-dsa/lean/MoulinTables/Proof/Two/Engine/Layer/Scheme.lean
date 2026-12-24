import MoulinTables.Proof.Engine.Layer.Tools
import MoulinTables.Statement.Two.Engine.Layered
import MoulinCores.Proof.Cells

/-! # The oracles of the steps after a pass, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V)

/-- Two distinct honest parties. -/
def Both (C : Finset p.Party) (j i : p.Party) : Prop := j ∉ C ∧ i ∉ C ∧ j ≠ i
/-- A pair of them. -/
def Mates (C : Finset p.Party) (a : Sym2 p.Party) : Prop := (∀ j ∈ a, j ∉ C) ∧ ¬ a.IsDiag
theorem Both.mates {j i : p.Party} (h : Both C j i) : Mates C s(j, i) :=
  ⟨fun l e => by rcases Sym2.mem_iff.1 e with rfl | rfl; exacts [h.1, h.2.1], fun e => h.2.2 (Sym2.mk_isDiag_iff.1 e)⟩
theorem Both.symm {j i : p.Party} (h : Both C j i) : Both C i j := ⟨h.2.1, h.1, h.2.2.symm⟩
instance msgFin (l : Label p) : Fintype (l.Msg F.R) := match l with | .commit _ | .list _ | .step _ => inferInstance
theorem even_eq (l : Label p) : Layers.even (F := F) l = unif (l.Msg F.R) := by cases l <;> rfl

abbrev A := (L.Ask ⊕ Bytes) ⊕ Wire.Table F.R
abbrev AV : A L → Type := Two (Two Layers.Ask.Ans fun _ => Out) Table.Val
def law : (z : A L) → PMF (AV L z) := both (both L.law fun _ => unif Out) Table.law
variable (C) in
abbrev Co : Label p ⊕ Name → Type | .inl _ => {a : Sym2 p.Party // Mates C a} | .inr _ => {y : p.Party × p.Party × Bool // Both C y.1 y.2.1}
abbrev Cj (p : Profile) : Label p ⊕ Name → Type | .inl _ => Empty | .inr _ => p.Party
variable (F) in
abbrev Msg : (Σ t, Co C t) → Type | ⟨.inl l, _⟩ => l.Msg F.R | ⟨.inr _, _⟩ => F.R.K
/-- The scheme, for the sampler `ν`. -/
@[reducible] def scheme (ν : Shares → PMF Pair) : Scheme where
  A := A L
  V := AV L
  ν := law L
  I := (F.setting C C').KeyName
  K := L.Secret
  Fresh := L.Fresh
  Short := L.Seed
  Use := Shares
  Out := Pair
  Spare := Wire.Own F.R
  T := Label p ⊕ Name
  Co := Co C
  Cj := Cj p
  co | .inl _ | .inr _ => inferInstance
  cj | .inl _ | .inr _ => inferInstance
  Msg := Msg F
  msg | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => inferInstance
  msg' | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => ⟨0⟩
  ix | ⟨.inl _, a⟩ => .inr (.inl a.1) | ⟨.inr _, y⟩ => Layers.pair y.1.1 y.1.2.1
  weight | ⟨.inl _, _⟩ => 1 | ⟨.inr _, _⟩ => 0
  cell k | ⟨.inl l, a⟩ => .inl (.inl (.pad k l a.1)) | ⟨.inr a, y⟩ => .inl (.inl (.part k a y.1.1 y.1.2.1 y.1.2.2))
  read _ | ⟨.inl l, _⟩ => L.pad l | ⟨.inr _, _⟩ => id
  seed x | ⟨.inr a, j⟩ => .inl (.inl (.seed x j a))
  first _ | ⟨.inr _, _⟩ => fun v => (L.short v, L.draws v)
  stream s := .inl (.inl (.stream s))
  out _ := L.noise
  noise := ν
  table | .inl l => .inr (.pads l) | .inr a => .inr (.keys a)
  pick | .inl _ => fun v a => v a.1 | .inr _ => fun v y => (v y.1.1).2.2.1 y.1.2.1 y.1.2.2
  spare | .inl _ => fun _ => Empty.elim | .inr _ => fun v j => (v j).2.2.2

/-- A map that is the first part of a bijection keeps the uniform distribution. -/
theorem unif_first {α β γ : Type} {_ : Fintype α} {_ : Nonempty α} {_ : Fintype β} {_ : Nonempty β} [Finite γ] [Nonempty γ] (e : α ≃ β × γ) (f : α → β)
    (h : ∀ a, f a = (e a).1) : (unif α).map f = unif β := ext_mean fun φ => by
  have := Fintype.ofFinite γ
  rw [mean_map, show (fun a => φ (f a)) = fun a => (fun y : β × γ => φ y.1) (e a) from funext fun a => by rw [h], mean_unif_congr e fun y => φ y.1, mean_unif_prod]
  simp only [mean_const]

theorem pads_even (l : Label p) {i n} : (Table.law (R := F.R) (.pads l)).map (fun v : Sym2 p.Party → l.Msg F.R =>
    ((fun a : {a // Mates C a} => v a.1, Empty.elim) : _ × (Empty → Wire.Own F.R))) = @unif _ i n := by
  have e : Table.law (R := F.R) (.pads l) = unif (Sym2 p.Party → l.Msg F.R) := by cases l <;> rfl
  rw [e]
  exact unif_first (γ := {a // ¬ Mates C a} → l.Msg F.R) ((Equiv.piEquivPiSubtypeProd (Mates C) fun _ => l.Msg F.R).trans
    (.prodCongr (Equiv.prodUnique _ (Empty → Wire.Own F.R)).symm (.refl _))) _ fun v => Prod.ext rfl (Subsingleton.elim ..)
/-- The entries of a table of keys, in two parts. -/
def keysSplit : Keys F.R ≃ (({y : p.Party × p.Party × Bool // Both C y.1 y.2.1} → F.R.K) × (p.Party → Wire.Own F.R)) ×
    (p.Party → (F.R.K × F.R.K) × Labels F.R) × ({y : p.Party × p.Party × Bool // ¬ Both C y.1 y.2.1} → F.R.K) where
  toFun v := ((fun y => (v y.1.1).2.2.1 y.1.2.1 y.1.2.2, fun j => (v j).2.2.2), fun j => ((v j).1, (v j).2.1), fun y => (v y.1.1).2.2.1 y.1.2.1 y.1.2.2)
  invFun w j := ((w.2.1 j).1, (w.2.1 j).2, fun l b => if h : Both C j l then w.1.1 ⟨(j, l, b), h⟩ else w.2.2 ⟨(j, l, b), h⟩, w.1.2 j)
  left_inv v := by funext j; simp only [dite_eq_ite, ite_self]
  right_inv w := Prod.ext (Prod.ext (funext fun y => dif_pos y.2) rfl) (Prod.ext rfl (funext fun y => dif_neg y.2))
theorem keys_even {i n i' n'} : (@unif (Keys F.R) i n).map (fun v => ((fun y : {y : p.Party × p.Party × Bool // Both C y.1 y.2.1} =>
    (v y.1.1).2.2.1 y.1.2.1 y.1.2.2, fun j => (v j).2.2.2) : _ × (p.Party → Wire.Own F.R))) = @unif _ i' n' :=
  unif_first keysSplit _ fun _ => rfl

theorem scheme_ok {ν δ} (h : L.Near ν δ) : (scheme L ν).Ok δ where
  pos := (statDist_nonneg _ _).trans (h.1 (.commit 0))
  apart := by
    rintro (⟨k, ⟨l | a, c⟩⟩ | ⟨x, ⟨l | a, j⟩⟩ | s | l | a) (⟨k', ⟨l' | a', c'⟩⟩ | ⟨x', ⟨l' | a', j'⟩⟩ | s' | l' | a') e <;>
      first | exact j.elim | exact j'.elim | cases e | skip
    all_goals first | rfl | skip
    · obtain ⟨c, _⟩ := c; obtain ⟨c', _⟩ := c'; cases e; rfl
    · obtain ⟨⟨_, _, _⟩, _⟩ := c; obtain ⟨⟨_, _, _⟩, _⟩ := c'; cases e; rfl
  reads := by
    rintro k ⟨l | a, c⟩
    · have := h.1 l
      rw [even_eq] at this
      exact this.trans_eq (by simp)
    · show statDist ((unif F.R.K).map id) (unif F.R.K) ≤ (0 : ℕ) * δ
      rw [PMF.map_id, statDist_self]; simp
  firsts := by
    rintro x ⟨l | a, j⟩
    · exact j.elim
    · exact h.2.1
  outs _ := h.2.2
  tables := by
    rintro (l | a)
    exacts [pads_even l, keys_even (n := inferInstance)]

end MoulinTables.Two.Run.Keying
