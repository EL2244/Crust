import Faest.Spec.PRP
import Faest.Proof.CtxOK
import Faest.Proof.ProbSim
import Faest.Proof.AvgReg
import Faest.Proof.TreeLeaves
/-! Shared definitions for the hybrid arguments A2* ← A2 ← PRP. -/
namespace Faest
open Prog hiding pure bind

theorem Prog.noOracle_eq {S : Sig} {α : Type} (p : Prog Sig.empty α) :
    (p.noOracle : Prog S α) = p.embed := rfl

theorem lift_vec' {S S' : Sig} {α : Type} (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) (m : Nat) :
    (vec p m).lift g = vec (p.lift g) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [vec, ih]

namespace Ctx
variable (C : Ctx)

abbrev FreshT := Vector C.Key (2 * C.P.L - 1) × BitVec (10 * C.P.w) × Vector C.Key C.P.tau ×
  Vector C.Com C.P.tau × Vector C.Stream C.P.tau

def Fresh.ofT (t : C.FreshT) : Fresh C := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

instance : Enum (Fresh C) :=
  Enum.ofBij (Fresh.ofT C) (fun a b h => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := a; obtain ⟨b1, b2, b3, b4, b5⟩ := b
    simp only [Fresh.ofT, Fresh.mk.injEq] at h; simp [h])
    fun f => ⟨(f.keys, f.uhi, f.sds, f.coms, f.hid), rfl⟩

instance : Nonempty (Fresh C) :=
  ⟨⟨Vector.replicate _ 0, 0, Vector.replicate _ 0, Vector.replicate _ 0, Vector.replicate _ 0⟩⟩

/-- An average over `Fresh` is an iterated average over its fields. -/
theorem avg_fresh (g : Fresh C → Rat) : avg g =
    avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g ⟨a, b, c, d, e⟩ := by
  rw [← avg_bij (Fresh.ofT C) (fun a b h => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := a; obtain ⟨b1, b2, b3, b4, b5⟩ := b
    simp only [Fresh.ofT, Fresh.mk.injEq] at h; simp [h])
    (fun f => ⟨(f.keys, f.uhi, f.sds, f.coms, f.hid), rfl⟩) g]
  simp only [avg_prod, Fresh.ofT]

theorem lift_fresh {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) : (C.fresh).lift g = C.fresh := by
  simp only [fresh, Bind.bind, Pure.pure, lift_bind, lift_vec', lift_bits, lift_pure]

theorem isUnif_fresh : IsUnif (C.fresh) := fun g => by
  rw [avg_fresh]
  show (Prog.bind _ _).expect g = _
  rw [expect_bind, (isUnif_bits _).vec]
  refine avg_congr fun a => ?_
  show (Prog.bind _ _).expect g = _
  rw [expect_bind, expect_bits]
  refine avg_congr fun a => ?_
  show (Prog.bind _ _).expect g = _
  rw [expect_bind, (isUnif_bits _).vec]
  refine avg_congr fun a => ?_
  show (Prog.bind _ _).expect g = _
  rw [expect_bind, (isUnif_bits _).vec]
  refine avg_congr fun a => ?_
  show (Prog.bind _ _).expect g = _
  rw [expect_bind, (isUnif_bits _).vec]
  rfl

theorem wp_fresh {m : Nat} (c : Cache m) (g) : wp (C.fresh) c g = avg fun f => g (f, c) := by
  rw [← C.lift_fresh (S := Sig.empty) (S' := RO m) fun (e : Empty) => nomatch e]
  exact (wp_embed _ c g).trans (C.isUnif_fresh _)

theorem lift_unifSet {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (s) :
    (unifSet s).lift g = unifSet s := by simp [unifSet, lift_mapList]

/-- Hybrid `h` of the tree oracle. -/
def hybHandler (h : Nat) : (q : TreeQ C) → Prog C.O (C.TreeSig.R q)
  | .ro q => ask (S := C.O) q
  | .tree mu δ => (bits 128).bind fun ivpre => (C.hash .H4 (C.zH4 ivpre mu) 128).bind fun iv =>
      (C.uhash iv).bind fun uh => C.fresh.bind fun f => .pure (C.hybOut h δ ivpre iv uh f)

/-- Hybrid `J` of the A2 oracle, over a simulated random oracle and a call counter. -/
def keyHyb (J : Nat) :
    (q : MuQ C) → Cache C.P.M × Nat → Prog Sig.empty (C.MuSig.R q × (Cache C.P.M × Nat))
  | .ro q, (c, n) => (lazyRO q c).bind fun r => .pure (r.1, (r.2, n))
  | .new mu sets, (c, n) => (bits 128).bind fun ivpre =>
      ((C.hash .H4 (C.zH4 ivpre mu) 128).simulate lazyRO c).bind fun r =>
        (mapList (fun (sc : List (Nat × Nat) × Nat) =>
          if n * C.P.tau + sc.2 < J then unifSet sc.1 else C.encSet r.1 sc.1) sets.zipIdx).bind
            fun blocks => .pure ((ivpre, blocks), (r.2, n + 1))

/-- Acceptance probability in key hybrid `J`. -/
noncomputable def keyProb (B : Prog C.MuSig Bool) (J : Nat) : Rat :=
  (B.simulate (C.keyHyb J) ([], 0)).expect fun r => ind (r.1 = true)

end Ctx
end Faest
