import Refine.RimeStamped.Statement.Bound
import Refine.RimeStamped.Proof.Outer.Top
import Refine.Rime87.Proof.Wire
/-! # The bound of the outer game passes to the code -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Common
set_option maxRecDepth 20000 in
theorem wired (φ : Fns) {ρ : Row} (κ : Caps ρ.n) : Model.Wired (wire φ κ) :=
  have _ : Rime.Tie.Form := { mode := .plain }
  have i {n : ℕ} : Function.Injective (B.bytes (n := n)) := fun _ _ => MaskedForm.Tie.inj_B.1
  have l (n : ℕ) (x : B n) : x.bytes.length = n := List.length_ofFn
  ⟨⟨i (n := 2592), i (n := 1568), i (n := 1568), l 2592, l 1568⟩, l 1568, rfl, rfl⟩
theorem bounded_of (h : Carries) (l : Lifts) : Bounded := by
  intro φ ρ hρ κ code hc Cn _ _ U i y f ok k u pair N A v g n b gr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hρ
  have c := fun least => h φ _ hρ κ code hc k least pair A
  obtain ⟨fine, km, -⟩ := Num.holds (e.upTo (2 ^ 64)) ⟨e, he, _, rfl⟩
  have b' : Model.Gained Sum.isLeft (toModel A) v g := by
    obtain ⟨a, b, d, x, z⟩ | ⟨q, a, b, d⟩ | ⟨F, q, d, j, a, b, rfl, x⟩ := b
    · exact .inl ⟨a, b, ((l φ κ).1 _ A).1 v d, (((l φ κ).1 _ A).2 g).1 x, (((l φ κ).1 _ A).2 g).2 z⟩
    · exact .inr (.inl ⟨q, a, b, (c True).2.2.1 q d⟩)
    · exact .inr (.inr ⟨Foe.lifted F, q, d, j, a, b, ((l φ κ).2.2.2 F q d j).1.symm, ((l φ κ).2.2.2 F q d j).2.1 x⟩)
  have := Model.bounded _ _ Cn U i y fine km f ok (Joined.lines e he).1 _ true (wired φ κ) k pair _ v g N u b' ((c True).2.2.2 N n) gr
  exact ⟨(c False).1.trans this.1, (c True).1.trans this.2⟩
theorem small_of (h : Carries) (l : Lifts) : Small := by
  intro φ e₀ he e κ code hc U i Cn _ _ O v k pair F q d j N f cap u cl pr ins caps n
  have c := fun least => h φ e.row (List.mem_map.2 ⟨e₀, he, rfl⟩) κ code hc k least pair F.shadow
  obtain ⟨sh, caps', -⟩ := (l φ κ).2.2.2 F q d j
  have := Model.small e ⟨e₀, he, _, rfl⟩ _ (wire φ κ) true U i Cn O v k pair F.lifted q d j N (wired φ κ) f cap u cl pr ins (caps' caps)
    (sh ▸ (c True).2.2.2 N n)
  rw [sh] at this
  exact ⟨fun a => (c False).1.trans (this.1 a), fun a => (c True).1.trans (this.2 a)⟩
end Rime.Mldsa87.StampedTie
