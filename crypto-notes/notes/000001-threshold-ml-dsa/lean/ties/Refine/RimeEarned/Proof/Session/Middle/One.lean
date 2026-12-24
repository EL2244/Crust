import Refine.RimeEarned.Proof.Session.Middle.Tools
import Refine.RimeEarned.Proof.Session.Middle.Padded
import Refine.RimeEarned.Proof.Nonce
import Refine.RimeEarned.Proof.Places
import Refine.RimeEarned.Proof.File
/-! # Refine, for one attempt -/
noncomputable section
namespace Refine.RimeEarned.Middle
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}

/-- What Refine keeps and sends for attempt j under the offset e, where mine holds its part of the sums less the pads. -/
def refineOne (φ : Fns) (g : Group) (F : File) (o : Opened) (seeds : Bytes) (mine : List ℕ) (j e : ℕ) : Option (Kept × Bytes) := do
  let I ← g.places φ o.vw seeds j mine (F.off g e mine).2
  let (r, n) ← finer φ g.ρ o.tk j (o.nonces j) I
  pure (⟨(F.off g e mine).2, I, [], (o.nonces j).y, n⟩,
    g.ρ.encB ((List.range (g.ρ.nR)).map fun i => ((r i + nth o.fine (g.ρ.nR * j + i)) % g.ρ.L'').toNat))
/-- u' is u but for its nonces. -/
def Alike (u' u : session.Opened) : Prop := u'.list = u.list ∧ u'.vw = u.vw ∧ u'.d.name = u.d.name ∧ u'.d.tk = u.d.tk ∧
  u'.d.seeds = u.d.seeds ∧ u'.d.fine = u.d.fine ∧ (u'.set, u'.mirror) = (u.set, u.mirror) ∧ u'.formed = u.formed

theorem refine_one_spec (C : Laws φ) (hg : IsGroup gx g) {f F} (hF : IsFile f F) (hk : F.k = g.ρ.k) (u : session.Opened) (o : Opened) (seeds : Slice U8)
    (base : Slice U16) (j : Usize) (e : U16) (out : alloc.vec.Vec U8) (hw : bytes u.vw.val = o.vw) (ht : bytes u.d.tk.val = o.tk)
    (hf : nats u.d.fine.val = o.fine ∧ o.fine.length = g.ρ.nR * g.ρ.K) (hj : j.val < g.ρ.K) (hl : j.val < u.d.nonces.val.length)
    (hn : IsNonce g.ρ u.d.nonces.val[j.val] (o.nonces j.val)) (hb : base.length = g.ρ.nP) (hs : seeds.length ≤ 2 ^ 20)
    (ho : out.length ≤ 2 ^ 31) : session.refine_one gx f u seeds base j e out ⦃ k u' out' =>
      let z := refineOne φ g F o (bytes seeds.val) (nats base.val) j.val e.val
      Alike u' u ∧ out'.val.length ≤ out.val.length + 256 ∧ bytes out'.val = bytes out.val ++ z.elim [] (·.2) ∧
      ∃ v, u'.d.nonces.val = u.d.nonces.val.set j.val v ∧ Option.Rel (IsKept g.ρ False · v ·) k (z.map (·.1)) ⦄ := by
  have := @usize_big
  have zK := hg.row.sizes.K
  have zR := hg.row.sizes.nR
  have zP := hg.row.sizes.nP
  have zl := hg.row.sizes.len
  have ec : (UScalar.cast .U16 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)
  unfold session.refine_one refineOne
  refine spec_bind (off_spec hg hF hk e base (by omega)) fun image hi => ?_
  replace hi := hi.o
  generalize (F.off g e.val (nats base.val)).2 = O at hi
  refine spec_bind (row_refined_spec hg.row) fun count fc => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (places_spec (g := g) (O := O) C hg.row u.vw seeds (UScalar.cast .U16 j) base _ hs hb (by simpa using hi))
    fun r hr => ?_
  rw [hw, ec] at hr
  generalize g.places φ o.vw (bytes seeds.val) j.val (nats base.val) O = z at hr
  cases hr with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact (spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, by simp, _, (List.set_getElem_self hl).symm, .none⟩
  | @some p I hp =>
  simp only [branch_some, bind_tc_ok]
  step as ⟨n, back, en, eb⟩
  have fi := finer_spec C hg u.d.tk (UScalar.cast .U16 j) (en ▸ hn) hp
  step with fi as ⟨r, keep, n1, y1, l1, h1⟩
  clear fi
  rw [ht, ec] at h1
  simp only [Option.bind_eq_bind, Option.bind_some]
  generalize finer φ g.ρ o.tk j.val (o.nonces j.val) I = w at h1
  cases w with
  | none =>
    obtain rfl : keep = false := h1
    simp only [Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, by simp, n1, by simp [eb], .none⟩
  | some w =>
  obtain ⟨Z, N⟩ := w
  obtain ⟨k1, k2, k3, k4, k5⟩ := h1
  obtain rfl : keep = true := k1
  simp only [if_true]
  have lf : u.d.fine.val.length = g.ρ.nR * g.ρ.K := by rw [← hf.2, ← hf.1]; simp
  have b1 : g.ρ.nR * (j.val + 1) ≤ g.ρ.nR * g.ρ.K := Nat.mul_le_mul_left _ hj
  have b2 : g.ρ.nR * g.ρ.K ≤ 287 * 129 := Nat.mul_le_mul zR.2 zK.2
  have b3 : g.ρ.nR * (j.val + 1) = g.ρ.nR * j.val + g.ρ.nR := Nat.mul_succ _ _
  have : count.val * j.val ≤ Usize.max := by rw [fc]; omega
  step as ⟨i7, f7⟩
  step as ⟨i8, f8⟩
  have : count.val * i8.val ≤ Usize.max := by rw [fc, f8]; omega
  step as ⟨i9, f9⟩
  rw [fc] at f7; rw [fc, f8] at f9
  step as ⟨s3, e3, l3⟩
  refine spec_bind (put_refined_spec hg.row _ s3 out (Z := Z) (P := fun i => nth o.fine (g.ρ.nR * j.val + i))
    ⟨by simpa using k2, k3⟩ ⟨by omega, fun i hi => ?_⟩ ho) fun out' ho' => ?_
  · have hi' : i < g.ρ.nR := by scalar_tac
    have hq : g.ρ.nR * j.val + i < u.d.fine.val.length := by omega
    have : s3.val[i] = u.d.fine.val[g.ρ.nR * j.val + i] := by simp [e3, List.slice, f7]
    rw [this, nth, ← hf.1, getElem!_pos _ _ (by simpa using hq)]; simp [nats]
  refine (spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ho', n1, by simp [eb], .some ⟨hi, hp, ⟨rfl, False.elim⟩, ⟨?_, hn.2.2.2.y⟩, k4, k5⟩⟩
  · have := congrArg List.length ho'
    simp only [bytes_length, List.length_append] at this
    rw [encB_length hg.row.1 (by simp)] at this
    omega
  · rw [y1, en]; exact hn.1
end Refine.RimeEarned.Middle
