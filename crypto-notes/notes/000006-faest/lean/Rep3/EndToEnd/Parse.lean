import Rep3.EndToEnd.Defs
import Faest.Proof.Bits
/-! Reading what presigning opens, and what it reads from a signer's input. -/
namespace Faest.Rep3.E2E.Parse
open Prog hiding pure bind
open List (range)
variable {α β : Type} {C : Ctx}

/-- `x` stands in `l` from position `n` on. -/
def At (l : List α) (n : Nat) (x : List α) : Prop := ∃ p r, l = p ++ (x ++ r) ∧ p.length = n

theorem length_flatMap {xs : List β} {f : β → List α} {k} (h : ∀ a, (f a).length = k) : (xs.flatMap f).length = k * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ, Nat.add_comm]

namespace At
variable {l x y : List α} {n : Nat}
theorem refl (l : List α) : At l 0 l := ⟨[], [], by simp, rfl⟩
theorem cast {m} (h : At l n x) (e : n = m) : At l m x := e ▸ h
theorem left : At l n (x ++ y) → At l n x := fun ⟨p, r, e, h⟩ => ⟨p, y ++ r, by simp [e], h⟩
theorem right {k} : At l n (x ++ y) → x.length = k → At l (n + k) y := fun ⟨p, r, e, h⟩ hk => ⟨p ++ x, r, by simp [e], by simp [h, hk]⟩
theorem drop : At l n x → At (l.drop n) 0 x := fun ⟨p, r, e, h⟩ => ⟨[], r, by rw [e, List.drop_left' h]; rfl, rfl⟩
theorem nth {xs : List β} {f : β → List α} (h : At l n (xs.flatMap f)) (i) (hi : i < xs.length) :
    At l (n + ((xs.take i).flatMap f).length) (f xs[i]) := by
  rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons] at h
  exact (h.right rfl).left
theorem flatMap {xs : List β} {f : β → List α} {k} (h : At l n (xs.flatMap f)) (hk : ∀ a, (f a).length = k) (i) (hi : i < xs.length) :
    At l (n + k * i) (f xs[i]) :=
  (h.nth i hi).cast (by rw [length_flatMap hk, List.length_take, Nat.min_eq_left (by omega)])
theorem each {m} {f : Nat → List α} {k} (h : At l n ((range m).flatMap f)) (hk : ∀ a, (f a).length = k) {i} (hi : i < m) :
    At l (n + k * i) (f i) := by
  have := h.flatMap hk i (by simpa using hi); simpa using this
theorem getD {c} (z : α) : At l n x → c < x.length → l.getD (n + c) z = x.getD c z := by
  rintro ⟨p, r, rfl, rfl⟩ h
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left h]
theorem slice {l : Bits} {k} {x : BitVec k} : At l n (toBits x) → slice l n k = x := fun ⟨p, r, e, h⟩ => by
  rw [E2E.slice, e, List.drop_left' h, ofBits_toBits_append]
theorem sliceL {l : Bits} {k} {xs : List (BitVec k)} (h : At l n (bitsL xs)) (i) (hi : i < xs.length) : E2E.slice l (n + k * i) k = xs[i] :=
  (h.flatMap toBits_length i hi).slice
theorem sliceK {l : Bits} {k} {xs : List (GF k)} (h : At l n (bitsK xs)) (i) (hi : i < xs.length) : ⟨E2E.slice l (n + k * i) k⟩ = xs[i] :=
  congrArg GF.mk (At.flatMap (f := fun a : GF k => toBits a.val) h (fun _ => toBits_length _) i hi).slice
end At

/-! ## The opened bits -/

structure Shaped (H : Query → C.Ans) (pk : PK C.P) (ivpre : BitVec 128) (p : C.Pub) : Prop where
  iv : p.ivpre = ivpre
  coms : ∃ g : Nat → Nat → C.Com, p.coms = (range C.P.tau).map fun i => (range (C.P.N i)).map (g i)
  ch2 : p.ch2 = withHash H do
    let ch1 ← C.hash .H21 (C.z1 (← C.label pk) (← C.hashComs p.coms) p.c p.cmult p.ivpre) _
    C.hash .H22 (C.z2 ch1 p.ut p.vt p.d) _

theorem shaped (H k pk r ivpre) : Shaped H pk ivpre (withHash H (C.preSign k pk r ivpre)).pub := by
  constructor <;> simp only [withHash_eq, Ctx.preSign, bind_eq, pure_eq, Thr.val_bind, Thr.val_pure]
  simp only [Ctx.leaves, List.map_map, Function.comp_def]
  exact ⟨_, rfl⟩

def comAt (C : Ctx) (i : Nat) : Nat := C.P.ncom * ((range i).map C.P.N).sum
def comLength (C : Ctx) : Nat := comAt C C.P.tau + C.P.ell * (C.P.tau - 1) + C.P.nmult * 10 + C.P.ell

theorem coms_bits (f : Nat → List C.Com) (l : List Nat) : bitsL (l.map f).flatten = l.flatMap fun i => bitsL (f i) := by
  rw [← List.flatMap_def, bitsL, List.flatMap_assoc]; rfl

theorem coms_length (g : Nat → Nat → C.Com) (i) : ((range i).flatMap fun i => bitsL ((range (C.P.N i)).map (g i))).length = comAt C i := by
  rw [← coms_bits, bitsL_length, Nat.mul_comm]; simp [comAt, Function.comp_def]

theorem vec_length {n m} (v : Vector (BitVec n) m) : (bitsL v.toList).length = n * m := by rw [bitsL_length, Nat.mul_comm]; simp

theorem Shaped.length {H pk iv} {p : C.Pub} (h : Shaped H pk iv p) : (commitmentBits p).length = comLength C := by
  obtain ⟨g, e⟩ := h.coms
  simp only [commitmentBits, List.length_append, e, coms_bits, coms_length, vec_length, toBits_length, comLength]

theorem voleHash_length (p : C.Pub) : (voleHashBits p).length = C.P.lam * 8 := by
  simp only [voleHashBits, List.length_append, bitsK_length, Vector.length_toList]; omega

theorem readPub_of {H pk iv size opened j} {p : C.Pub} (h : Shaped H pk iv p) (h0 : slice opened (128 * size) C.P.lam = 0)
    (h1 : At opened (128 * j) (toBits iv)) (hx : At opened (128 * size + C.P.lam + comLength C * j) (commitmentBits p))
    (hy : At opened (128 * size + C.P.lam + comLength C * size + C.P.lam * 8 * j) (voleHashBits p)) :
    readPub C H pk size opened j = some p := by
  replace hx := hx.drop
  replace hy := hy.drop
  obtain ⟨g, e⟩ := h.coms
  simp only [readPub, ite_eq_right (not_not_intro h0), ← comAt.eq_1, ← comLength.eq_1]
  generalize opened.drop (128 * size + C.P.lam + comLength C * j) = x at hx ⊢
  generalize opened.drop _ = y at hy ⊢
  simp only [commitmentBits, List.append_assoc, e, coms_bits] at hx
  have x1 := (hx.right (coms_length g _)).cast (Nat.zero_add _)
  have x2 := x1.right (vec_length _)
  have e1 : ((range C.P.tau).map fun i => (range (C.P.N i)).map fun l => slice x (comAt C i + C.P.ncom * l) C.P.ncom) = p.coms := by
    refine Eq.trans (List.map_congr_left fun i hi => List.map_congr_left fun l hl => ?_) e.symm
    rw [List.mem_range] at hi hl
    have := hx.left.nth i (by simpa using hi)
    rw [List.take_range, Nat.min_eq_left (by omega), coms_length, Nat.zero_add, List.getElem_range] at this
    have := this.sliceL l (by simpa using hl); simpa using this
  have v {n m k} {v : Vector (BitVec n) m} (h : At x k (bitsL v.toList)) : (Vector.ofFn fun i : Fin m => slice x (k + n * i) n) = v :=
    Vector.ext fun i hi => by have := h.sliceL i (by simpa using hi); simpa using this
  have e2 : (Vector.ofFn fun i : Fin 4 => (⟨slice y (C.P.lam * i) _⟩ : C.K)) = p.ut :=
    Vector.ext fun i hi => by have := hy.left.sliceK i (by simpa using hi); simpa using this
  have e3 : (Vector.ofFn fun i : Fin 4 => (⟨slice y (C.P.lam * (4 + i)) _⟩ : C.K)) = p.vt :=
    Vector.ext fun i hi => by have := (hy.right (bitsK_length _)).sliceK i (by simpa using hi); simpa [Nat.mul_add, Nat.mul_comm 4] using this
  rw [e1, e2, e3, v x1.left, v x2.left, (x2.right (vec_length _)).slice, h1.slice, ← h.iv, ← h.ch2]

variable (R : Presigning C)

theorem presig_shaped (j) : Shaped R.H R.pk (R.ivpre j) (R.presig j).pub := shaped ..

theorem each_length {m k} {f : Nat → List α} (h : ∀ a, (f a).length = k) : ((range m).flatMap f).length = k * m := by
  rw [length_flatMap h, List.length_range]

theorem at_check : At R.opened (128 * R.batch.size) (toBits R.keyCheck.val) :=
  ((At.right (At.refl R.opened) (each_length fun _ => toBits_length _)).cast (Nat.zero_add _)).left

/-- Where the later stages stand, if the key check passes. -/
theorem at_stages (h : R.keyCheck = 0) :
    At R.opened (128 * R.batch.size + C.P.lam) ((range R.batch.size).flatMap fun j => commitmentBits (R.presig j).pub) ∧
    At R.opened (128 * R.batch.size + C.P.lam + comLength C * R.batch.size) ((range R.batch.size).flatMap fun j => voleHashBits (R.presig j).pub) ∧
    At R.opened (128 * R.batch.size + C.P.lam + comLength C * R.batch.size + C.P.lam * 8 * R.batch.size +
      if R.batch.early then 7 * C.P.lam * R.batch.size else 0) ((range R.batch.size).flatMap fun j => bitsK (R.maskedShares j)) := by
  have a := ((At.right (At.refl R.opened) (each_length fun _ => toBits_length _)).cast (Nat.zero_add _)).right (toBits_length _)
  rw [ite_eq_right (not_not_intro h)] at a
  have b := a.right (each_length fun j => (presig_shaped R j).length)
  refine ⟨a.left, b.left, (b.right (each_length fun _ => voleHash_length _)).right ?_⟩
  split
  · exact each_length fun _ => by rw [bitsK_length, Vector.length_toList]
  · rfl

theorem readPub_opened {j} (hj : j < R.batch.size) :
    readPub C R.H R.pk R.batch.size R.opened j = if R.keyCheck = 0 then some (R.presig j).pub else none := by
  split
  next h =>
    have ⟨a, b, _⟩ := at_stages R h
    exact readPub_of (presig_shaped R j) ((at_check R).slice.trans (congrArg GF.val h))
      ((At.each (f := fun j => toBits (R.ivpre j)) (At.refl R.opened).left (fun _ => toBits_length _) hj).cast (Nat.zero_add _))
      (a.each (fun j => (presig_shaped R j).length) hj) (b.each (fun _ => voleHash_length _) hj)
  next h => exact ite_eq_left fun e => h (GF.ext ((at_check R).slice.symm.trans e))

/-! ## The inputs -/

/-- The compact form is no longer than the table. -/
def Fits (C : Ctx) : Prop := Static.Sketch.width C.P ≤ 2 * C.P.L - 2

theorem standard {D : Scenario} (h : D.Standard) : D.C.P.lam = 128 ∧ Fits D.C := by
  obtain ⟨s, T, b, e, h⟩ := h
  rw [e]
  exact ⟨h, (fun s => by cases s <;> decide +kernel : ∀ s : ParamSet, Static.Sketch.width s.params ≤ 2 * s.params.L - 2) s⟩

theorem Fits.le (h : Fits C) (b : Batch) : b.treeWidth C ≤ 2 * C.P.L - 2 := by
  unfold Batch.treeWidth; split; exact h; exact Nat.le_refl _

theorem entries_length (b : Batch) : (ticketEntries b).length = 7 + 3 * b.signers.length := by
  rw [ticketEntries, List.length_append, length_flatMap (k := 3) fun _ => rfl]; rfl
theorem ticketPart_length (b : Batch) (s : (trio C).Ticket) : (ticketPart b s).length = 7 + 3 * b.signers.length := by
  rw [ticketPart, List.length_map, entries_length]
theorem treePart_length (h : Fits C) (b : Batch) (v : (trio C).Nodes) : (treePart b v).length = b.treeWidth C := by
  rw [treePart, List.length_take, Vector.length_toList]; exact Nat.min_eq_left (h.le b)
theorem parts_length (h : Fits C) (b : Batch) (s : (trio C).Ticket) (v) : (ticketPart b s ++ treePart b v).length = b.width C := by
  rw [List.length_append, ticketPart_length, treePart_length h]; rfl

theorem element_bitsK {n} (l : List C.K) (hn : n = C.P.lam * l.length) (j) : element C (ofBits n (bitsK l)) j = l.getD j 0 := by
  have len : (bitsK l).length = n := by rw [bitsK_length, hn, Nat.mul_comm]
  have e : element C (ofBits n (bitsK l)) j = ⟨slice (bitsK l) (C.P.lam * j) _⟩ := congrArg GF.mk <| bv_ext fun i hi => by
    simp only [slice, BitVec.getLsbD_extractLsb', getLsbD_ofBits, List.getD_eq_getElem?_getD, List.getElem?_drop]
    by_cases h : C.P.lam * j + i < n
    · simp [h]
    · rw [List.getElem?_eq_none (by omega)]; simp
  rw [e, List.getD_eq_getElem?_getD]
  by_cases h : j < l.length
  · simpa [h] using (At.refl (bitsK l)).sliceK j h
  · rw [List.getElem?_eq_none (by omega), slice, List.drop_eq_nil_of_le (by rw [len, hn]; exact Nat.mul_le_mul_left _ (by omega))]
    exact congrArg GF.mk (bv_ext fun i _ => by simp)

/-- In session `j`, signer `i` has input the parts of `c` that the batch uses. -/
structure Holds (j : Nat) (i : Party) (c : (trio C).Coins) : Prop where
  δ : ∀ n (h : n < 9), R.δ j i n = c.δ[n]
  β : R.β j i = c.β
  pad : ∀ n, n < R.batch.width C → R.pad j i n = (ticketPart R.batch c.s ++ treePart R.batch c.pad).getD n 0

theorem signerInput_read (hf : Fits C) {i share} {c : Nat → (trio C).Coins} (hi : i ∈ R.batch.signers)
    (h : R.input i = element C (ofBits ((presignProgram C R.H R.pk R.batch).inputs i) (signerInput R.batch i share ((range R.batch.size).map c)))) :
    (i ∈ R.batch.first.toList → ∀ n (h : n < 3), R.input i n = share[n]) ∧ ∀ j, j < R.batch.size → Holds R j i (c j) := by
  have l1 : (if i ∈ R.batch.first.toList then share.toList else []).length = if i ∈ R.batch.first.toList then 3 else 0 := by split <;> simp
  have l2 (j) : ((c j).δ.toList ++ (c j).β :: (ticketPart R.batch (c j).s ++ treePart R.batch (c j).pad)).length = 10 + R.batch.width C := by
    rw [List.length_append, List.length_cons, parts_length hf, Vector.length_toList]; omega
  rw [signerInput, List.flatMap_map] at h
  replace h := fun n => (congrFun h n).trans (element_bitsK _ (by rw [List.length_append, l1, each_length l2]; exact ite_eq_left hi) n)
  refine ⟨fun f n hn => ?_, fun j hj => ?_⟩
  · rw [h, ite_eq_left f, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hn)]; simp [hn]
  have a : At _ (R.batch.inputAt C i j) _ := (((At.refl _).right l1).cast (Nat.zero_add _)).each l2 hj
  have b := a.right Vector.length_toList
  refine ⟨fun n hn => (h _).trans ((a.left.getD 0 (by simpa using hn)).trans (by simp [hn])),
    (h _).trans (b.getD (c := 0) 0 (Nat.succ_pos _)), fun n hn => (h _).trans ?_⟩
  rw [← Nat.add_assoc]
  exact (At.right (x := [_]) (k := 1) b rfl).getD 0 (Nat.lt_of_lt_of_eq hn (parts_length hf R.batch (c j).s (c j).pad).symm)

end Faest.Rep3.E2E.Parse
