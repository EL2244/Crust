import Rep3.Circuit.Aff
import Rep3.Spec.Programs
import Faest.Spec.Laws.Poly
/-! The parts of `PreSign` that are linear over `F₂`. -/
namespace Faest.Rep3.Linear
variable {X V W ι : Type} [Space V] [Space W] {R : Quads X} {n m : Nat} {C : Ctx}

theorem flatten {l : X → List (List V)} (h : Aff R l) : Aff R fun s => (l s).flatten := by
  refine Aff.comp ⟨fun {a b c d} (q : BalList ..) => ?_⟩ h
  induction q with
  | nil => exact .nil
  | cons p _ ih =>
    exact (Aff.append (R := Bal (V := List V × List V)) Aff.id.fst Aff.id.snd).bal
      (a := (_, _)) (b := (_, _)) (c := (_, _)) (d := (_, _)) ⟨p, ih⟩

theorem flatMap {l : X → List V} {f : V → List W} (h : Aff R l) (hf : Aff Bal f) : Aff R fun s => (l s).flatMap f := flatten (h.map hf)

theorem take {l : X → List V} (h : Aff R l) (k) : Aff R fun s => (l s).take k := by
  refine Aff.comp ⟨fun {a b c d} (q : BalList ..) => ?_⟩ h
  induction q generalizing k with
  | nil => exact Space.refl _
  | cons p _ ih => cases k; exact .nil; exact .cons p (ih _)

theorem mapIdx {l : X → List V} (f : V × Nat → W) (h : Aff R l) (hf : ∀ i, Aff Bal fun v => f (v, i)) (k := 0) :
    Aff R fun s => ((l s).zipIdx k).map f := by
  refine Aff.comp (f := fun l : List V => (l.zipIdx k).map f) ⟨fun {a b c d} (q : BalList ..) => ?_⟩ h
  induction q generalizing k with
  | nil => exact .nil
  | cons p _ ih => exact .cons ((hf _).bal p) (ih _)

theorem bitsL {l : X → List (BitVec n)} (h : Aff R l) : Aff R fun s => bitsL (l s) := flatMap h Aff.id.toBits
theorem bitsK {l : X → List (GF n)} (h : Aff R l) : Aff R fun s => bitsK (l s) := flatMap h Aff.id.val.toBits

theorem sumOver {f : X → Fin m → GF n} (h : ∀ i, Aff R fun s => f s i) : Aff R fun s => GF.sumOver (f s) := by
  unfold GF.sumOver
  induction List.finRange m with
  | nil => exact .const _
  | cons i _ ih => exact (h i).add ih

theorem horner {l : X → List (GF n)} (h : Aff R l) (z) : Aff R fun s => Ctx.horner z (l s) := by
  refine Aff.comp ⟨fun {a b c d} (q : BalList ..) => ?_⟩ h
  suffices ∀ u v w x : GF n, x = u + v + w → Bal (a.foldl (fun acc a => acc * z + a) u) (b.foldl (fun acc a => acc * z + a) v)
    (c.foldl (fun acc a => acc * z + a) w) (d.foldl (fun acc a => acc * z + a) x) from this 0 0 0 0 (by grind)
  induction q with
  | nil => exact fun _ _ _ _ e => e
  | cons p _ ih => exact fun _ _ _ _ e => ih _ _ _ _ (by clear ih; rw [e, show _ = _ from p]; grind)

/-! Polynomials over `F₂` -/
theorem nat {x : X → Nat} (h : Aff R x) {a b c d} (q : R a b c d) : x d = x a ^^^ x b ^^^ x c := h.bal q
theorem natMap {x : X → Nat} (f : Nat → Nat) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (h : Aff R x) : Aff R fun s => f (x s) :=
  ⟨fun q => show _ = _ by rw [nat h q, hf, hf]⟩
theorem toNat {x : X → BitVec n} (h : Aff R x) : Aff R fun s => (x s).toNat := ⟨fun q => show _ = _ by simp only [h.bv q, BitVec.toNat_xor]⟩
theorem testBit {x : X → Nat} (h : Aff R x) (i) : Aff R fun s => (x s).testBit i := ⟨fun q => show _ = _ by simp only [nat h q, Nat.testBit_xor]⟩
theorem ofNat {x : X → Nat} (h : Aff R x) : Aff R fun s => BitVec.ofNat n (x s) :=
  .of_bits fun i _ => ((testBit h i).cand _).congr fun _ => BitVec.getLsbD_ofNat ..
theorem xorNat {f : X → Nat → Nat} (h : ∀ i, Aff R fun s => f s i) : Aff R fun s => xorNat n (f s) :=
  ⟨fun q => show _ = _ by rw [← xorNat_xor, ← xorNat_xor]; exact xorNat_congr fun i _ => nat (h i) q⟩
theorem pmod {x : X → Nat} (h : Aff R x) (M) : Aff R fun s => pmod (x s) M := by
  refine natMap (Faest.pmod · M) (fun a b => ?_) h
  by_cases e : M = 0
  · have this (f a) : pmodAux f a 0 = a := by induction f <;> simp [pmodAux, *]
    simp only [e, Faest.pmod, this]
  · exact pmod_xor e a b

theorem matVec {x : X → BitVec n} (h : Aff R x) (A : Vector (BitVec m) n) : Aff R fun s => matVec A (x s) :=
  ⟨fun q => show _ = _ by simp only [h.bv q, matVec_xor]⟩
theorem vecMat {A : X → Vector (BitVec m) n} (h : Aff R A) (z) : Aff R fun s => Faest.matVec (A s) z := by
  suffices ∀ k : Nat, Aff R fun s => (Nat.rec 0 (fun j acc => if z.getLsbD j then acc ^^^ (A s).getD j 0 else acc) k : BitVec m) from this n
  intro k
  induction k with
  | zero => exact .const _
  | succ k ih => exact .ite (fun _ => ih.bvXor (h.vgetD k 0)) fun _ => ih

theorem halve : Aff Bal (Ctx.halve (n := n)) := ⟨fun {a} => by
  have x {a b c d a' b' c' d' : BitVec n} (p : Bal a b c d) (q : Bal a' b' c' d') : Bal (a ^^^ a') (b ^^^ b') (c ^^^ c') (d ^^^ d') :=
    (Aff.bvXor (R := Bal (V := BitVec n × BitVec n)) Aff.id.fst Aff.id.snd).bal (a := (_, _)) (b := (_, _)) (c := (_, _)) (d := (_, _)) ⟨p, q⟩
  induction a using Ctx.halve.induct with
  | case1 u v r ih => rintro b c d (_ | ⟨p, _ | ⟨p', q⟩⟩); exact ⟨.cons (x p p') (ih q).1, x p' (ih q).2⟩
  | case2 l no =>
    rintro b c d (_ | ⟨p, _ | ⟨p', q⟩⟩)
    · exact Space.refl _
    · exact Space.refl (([], 0) : List (BitVec n) × BitVec n)
    · exact (no _ _ _ rfl).elim⟩

theorem convert : ∀ d, Aff Bal (Ctx.convert (n := n) d)
  | 0 => (((Aff.id (V := List (BitVec n))).getD 0 0).pair (.const [])).congr fun l => by cases l <;> rfl
  | d + 1 => have c := (convert d).comp halve.fst; c.fst.pair (halve.snd.cons c.snd)

theorem arrayD {l : X → List V} (h : Aff R l) (i z) : Aff R fun s => (l s).toArray.getD i z := (h.getD i z).congr (by simp)
theorem concatBlocks {f : X → Nat → Nat} (h : ∀ i, Aff R fun s => f s i) : Aff R fun s => C.concatBlocks (f s) :=
  .bvOfFn fun _ _ => testBit (h _) _

theorem signerPre {L : X → List (List C.Stream)} {u : X → BitVec (10 * C.P.w)} (hL : Aff R L) (hu : Aff R u) :
    (Aff R fun s => (C.signerPre (L s) (u s)).u) ∧ (Aff R fun s => (C.signerPre (L s) (u s)).c) ∧
    (Aff R fun s => (C.signerPre (L s) (u s)).ubar) ∧ Aff R fun s => (C.signerPre (L s) (u s)).Y := by
  have cv := mapIdx (fun (l, i) => Ctx.convert (C.P.d i) l) hL fun i => convert _
  have us (i) := (cv.map Aff.id.fst).getD i 0
  exact ⟨(us 0).setWidth _, .ofFn fun i => ((us 0).setWidth _).bvXor ((us _).setWidth _),
    .ofFn fun m => ((matVec (concatBlocks fun i => toNat ((us i).extractLsb' _ _)) _).bvXor
      (ofNat (natMap (clmul C.T.Mtree) (clmul_xor_right _) (toNat (hu.extractLsb' _ _))))).toField,
    .ofFn fun j => arrayD (flatMap cv Aff.id.snd) _ _⟩

section
variable {Y : X → C.Cols} (h : Aff R Y)
include h
theorem row (r) : Aff R fun s => C.row (Y s) r := .bvOfFn fun _ _ => (h.vgetD _ _).getLsbD _
theorem liftRows : Aff R fun s => C.liftRows (Y s) := .ofFn fun _ => (matVec (row h _) _).toField
theorem labels : Aff R fun s => C.labels (Y s) := .mapOver fun z _ => vecMat (A := fun s => (Y s).map (·.setWidth C.P.lam))
  ⟨((h.toList.map (Aff.id.setWidth C.P.lam)).congr (y := fun s => ((Y s).map (·.setWidth C.P.lam)).toList) fun _ => Vector.toList_map).bal⟩ z
theorem treeShare (m) : Aff R fun s => C.treeShare (Y s) m := by
  simp only [Ctx.treeShare]
  refine concatBlocks fun _ => .getD (.mapOver fun i _ => pmod (xorNat fun t => ?_) _) _ _
  exact natMap (· <<< t) (fun _ _ => Nat.shiftLeft_xor_distrib) (toNat ((row h _).extractLsb' (C.P.lo i) (C.P.d i)))
theorem maskShares {g : X → Nat → BitVec C.P.nmult} (hg : ∀ m, Aff R fun s => g s m) : Aff R fun s => C.maskShares (Y s) (g s) :=
  .ofFn fun _ => ((matVec (treeShare h _) _).bvXor (matVec (hg _) _)).toField
end

theorem gateRow {l : X → List (BitVec 10)} (h : Aff R l) (m) : Aff R fun s => C.gateRow (l s) m := .bvOfFn fun _ _ => (arrayD h _ _).getLsbD _
theorem cmultOf {u : X → Vector C.K 10} {l l' : X → List (BitVec 10)} (hu : Aff R u) (h : Aff R l) (h' : Aff R l') :
    Aff R fun s => C.cmultOf (u s) (l s) (l' s) :=
  .ofFn fun m => ((gateRow h _).bvXor (gateRow h' _)).bvXor (.bvOfFn fun _ _ => (hu.vget m m.2).val.cdot _)
theorem bitsToField {u : X → BitVec C.P.ell} (h : Aff R u) : Aff R fun s => C.bitsToField (u s) := .ofFn fun _ => (h.getLsbD _).ofBool
theorem voleHash {x : X → Vector C.K C.P.ell} {u : X → Vector C.K 10} (hx : Aff R x) (hu : Aff R u) (ch) :
    Aff R fun s => C.voleHash ch (x s) (u s) :=
  have l := hx.toList.append (take hu.toList 6)
  .ofFn fun _ => (((horner l _).smul _).add (horner l _)).add (hu.vgetD _ _)
theorem zkHash {l : X → List C.K} {x : X → C.K} (hl : Aff R l) (hx : Aff R x) (ch) : Aff R fun s => C.zkHash ch (l s) (x s) :=
  (((horner hl _).smul _).add ((horner hl _).smul _)).add hx

theorem plus {G : Group} {x y : X → Vector G.K m} (hx : Aff R x) (hy : Aff R y) : Aff R fun s => G.plus (x s) (y s) :=
  (Aff.ofFn fun i : Fin m => (hx.vget i i.2).add (hy.vget i i.2)).congr fun s => Vector.ext (by simp [Group.plus])

theorem encode {v : X → (trio C).Nodes} (h : Aff R v) (b : Batch) : Aff R fun s => (b.code C).encode (v s) := by
  unfold Batch.code; split
  · have sy (k e j) : Aff R fun s => Static.Sketch.syndrome (trio C) (v s) k e j := by
      unfold Static.Sketch.syndrome
      induction Static.Sketch.layer (trio C).C.P k with
      | nil => exact .const _
      | cons a _ ih => exact (h.vgetD _ _).add (ih.muls _)
    simp only [Static.Code.sketch, Static.Sketch.layout]
    aff <;> apply sy
  · exact h

end Faest.Rep3.Linear
