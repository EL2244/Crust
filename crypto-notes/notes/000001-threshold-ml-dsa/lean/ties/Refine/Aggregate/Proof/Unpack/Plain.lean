import Aggregate.Kernel.Proof.Bytes
import Refine.Aggregate.Proof.Unpack.Runs
/-! # The plain list, read into tables -/

namespace Refine.Aggregate.Unpack

open Packed Packed.Dec Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Kernel.Files

variable (T : Tabs) (A : Aux)

def termAt (p : Nat) : Term :=
  let w := T.term p
  ⟨f16 w 0, f16 w 16, f16 w 32, f16 w 48, f16 w 64, f16 w 80, f16 w 96, f16 w 112⟩

noncomputable def placedK (ty tp r0 sr c0 sc len coef : Nat) : Bool :=
  Nat.blt ty 16 && (Nat.blt tp A.T && (Nat.blt coef A.V && lit (A.rb tp) fun rb => Nat.beq rb (A.dims.getD ty (0, 0, 0)).2.2 &&
    (Nat.blt (r0 + sr * (len - 1)) (2 ^ ((A.dims.getD ty (0, 0, 0)).2.1 - rb)) &&
      Nat.blt (c0 + sc * (len - 1)) (2 ^ ((A.dims.getD ty (0, 0, 0)).1 - 6)))))

noncomputable def tmStep : Step
  | i, z, ty :: tp :: r0 :: sr :: c0 :: sc :: len :: coef :: l => lit (T.term i) fun w =>
    cond (eqL [ty, tp, r0, sr, c0, sc, len, coef] [f16 w 0, f16 w 16, f16 w 32, f16 w 48, f16 w 64, f16 w 80, f16 w 96, f16 w 112] &&
      placedK A ty tp r0 sr c0 sc len coef) (lit (i + 1) fun j => some ((j, z), l)) none
  | _, _, _ => none

noncomputable def headK (S : Src) (mu m : Nat) : Bool :=
  numsK S.head = some ([mu, m, 4] ++ A.dims.flatMap (fun d => [d.1, d.2.1, d.2.2]) ++ [A.V - 1]) &&
  numsK S.nt = some [A.T] && numsK S.nm = some [T.M] && A.dims.length = 16 && 1 ≤ A.V && A.val 0 = 1 &&
  A.dims.all fun d => 6 ≤ d.1 && d.1 ≤ mu && d.2.2 ≤ d.2.1 && d.2.1 ≤ m

/-- The list that the tables give. -/
noncomputable def listOf (mu m : Nat) : RList :=
  ⟨mu, m, 4, A.dims, (List.range A.T).map fun k =>
      (A.rb k, (A.ents k).map fun e => ⟨e.1 / 4096, e.1 / 64 % 64, e.1 % 64, unp (A.val e.2)⟩),
    (List.range T.M).map fun p => termOf (keyAt T A p)⟩

variable {T A}

theorem tm_sound : Sound (tmStep T A) encM fun s t u => u.1 = s.1 + 1 ∧
    (t = termAt T s.1 ∧ placedK A t.ty t.tpl t.r0 t.sr t.c0 t.sc t.len t.coef = true) := by
  intro i z l s l' h
  rcases l with _ | ⟨ty, _ | ⟨tp, _ | ⟨r0, _ | ⟨sr, _ | ⟨c0, _ | ⟨sc, _ | ⟨len, _ | ⟨coef, l⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
  simp only [tmStep, lit_eq, Bool.cond_eq_ite] at h
  split_ifs at h with c
  cases h
  rw [Bool.and_eq_true] at c
  have e := eqL_eq c.1
  simp only [List.cons.injEq, and_true] at e
  exact ⟨⟨ty, tp, r0, sr, c0, sc, len, coef⟩, rfl, rfl, by simp only [termAt, Term.mk.injEq]; exact e, c.2⟩

theorem eq_range {α : Type} {xs : List α} {f : Nat → α} (h : ∀ k x, xs[k]? = some x → x = f k) : xs = (List.range xs.length).map f :=
  List.ext_getElem (by simp) fun i h₁ _ => by simpa using h i _ (List.getElem?_eq_getElem h₁)

theorem read_tabs {S : Src} {mu m : Nat} (hd : headK T A S mu m = true)
    (hv : Run (valStep A) S.vals (1, 0) (A.V, 0)) (ht : Run (tplStep A) S.tpls (0, 0) (A.T, 0))
    (hm : Run (tmStep T A) S.segs.flatten (0, 0) (T.M, 0)) :
    (∃ L, Tie.read S.bytes = some L ∧ ofPlain L = listOf T A mu m) ∧ ∀ k < A.T, ∀ e ∈ A.ents k, e.1 < 2 ^ 14 := by
  simp only [headK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, dl⟩, v1⟩, v0⟩, dm⟩ := hd
  obtain ⟨vs, r1, c1⟩ := hv.sound val_sound
  obtain ⟨ps, r2, c2⟩ := ht.sound tpl_sound
  obtain ⟨ts, r3, c3⟩ := hm.sound tm_sound
  obtain ⟨e1, V⟩ := Chain.index (P := ValAt A) (fun _ _ _ h => h) c1
  obtain ⟨e2, P⟩ := Chain.index (P := TplAt A) (fun _ _ _ h => h) c2
  obtain ⟨e3, R⟩ := Chain.index (P := fun i t => t = termAt T i ∧ placedK A t.ty t.tpl t.r0 t.sr t.c0 t.sc t.len t.coef = true)
    (fun _ _ _ h => h) c3
  simp only [Nat.zero_add] at e1 e2 e3 V P R
  have val : ∀ i < A.V, ((1, 0, 0, 0) :: vs).toArray.getD i (0, 0, 0, 0) = unp (A.val i) := fun i hi => by
    cases i with
    | zero => rw [v0]; exact (by decide +kernel : (1, 0, 0, 0) = unp 1)
    | succ i =>
      have hi' : i < vs.length := by omega
      have := V i _ (List.getElem?_eq_getElem hi')
      rw [Nat.add_comm] at this
      rw [← this.2, unp_of this.1]
      simp [hi']
  have tpl : ∀ i < A.T, ps[i]? = some (A.rb i, A.ents i) ∧ TplAt A i (A.rb i, A.ents i) := fun i hi => by
    have := P i _ (List.getElem?_eq_getElem (e2 ▸ hi))
    exact ⟨by rw [← this.1]; simp, this.1 ▸ this⟩
  let L : Terms := ⟨(mu, m, 4), A.dims.toArray, ((1, 0, 0, 0) :: vs).toArray, ps.toArray, ts⟩
  have fm : L.formed = true := by
    simp only [Terms.formed, L, List.all_toArray]
    simp only [Bool.and_eq_true, List.size_toArray, List.all_eq_true, decide_eq_true_eq, List.length_cons]
    refine ⟨⟨⟨List.forall_mem_cons.2 ⟨by norm_num, fun v hv => ?_⟩, dm⟩, fun p hp e he => ?_⟩, fun t h => ?_⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
      have := (V i v hi).1; tauto
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
      have := (P i p hi).2 e he
      exact ⟨⟨this.1, this.2.1⟩, by omega⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem h
      have ok := (R i t hi).2
      simp only [placedK, lit_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at ok
      obtain ⟨lt, tp, cf, rb, a, b⟩ := ok
      have e : ps.toArray[t.tpl]? = _ := (List.getElem?_toArray ..).trans (tpl _ tp).1
      have d : A.dims.toArray[t.ty]? = some (A.dims.getD t.ty (0, 0, 0)) := by simp [dl, lt]
      rw [e, d]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨rb, by omega⟩, rb ▸ a⟩, b⟩
  refine ⟨⟨L, ?_, ?_⟩, fun k hk e he => ((tpl k hk).2.2 e he).1⟩
  · have W := ((numsK_reads n1).append (r1.append ((numsK_reads n2).append (r2.append
      ((numsK_reads n3).append r3))))).varints
    have B : bytesOf (S.head :: (S.vals ++ S.nt :: (S.tpls ++ S.nm :: S.segs.flatten))) = lowBytes S.head.1 S.head.2 ++
        (bytesOf S.vals ++ (lowBytes S.nt.1 S.nt.2 ++ (bytesOf S.tpls ++ (lowBytes S.nm.1 S.nm.2 ++
          bytesOf S.segs.flatten)))) := by simp only [bytesOf, List.flatMap_cons, List.flatMap_append]
    have m0 := many_enc (rd := rdTriple) (enc := fun d => [d.1, d.2.1, d.2.2]) (fun _ _ => rfl) A.dims #[]
    have m1 := many_enc (rd := rdLimbs) (enc := encV) (fun _ _ => rfl) vs #[(1, 0, 0, 0)]
    have m2 := many_enc rd_tpl ps #[]
    have m3 := many_enc (rd := rdTerm) (enc := encM) (fun _ _ => rfl) ts #[] []
    rw [dl, show 16 = 2 ^ 4 from rfl] at m0
    rw [List.append_nil] at m3
    have fm' := fm
    rw [show A.V - 1 = vs.length by omega, e2, e3] at W
    simp only [L] at fm' ⊢
    simp only [Src.bytes, Tie.read, B, W, List.cons_append, List.nil_append, List.append_assoc, Option.bind_eq_bind,
      Option.bind_some, rdTriple, show ¬ 16 < 4 by omega, if_false, m0, Tie.counted, m1, m2, m3]
    simp [fm']
  · simp only [ofPlain, listOf, L, RList.mk.injEq, true_and]
    constructor
    · rw [eq_range (xs := ps) (f := fun k => (A.rb k, A.ents k)) fun k x h => (P k x h).1, ← e2, List.map_map]
      refine List.map_congr_left fun k hk => congrArg _ (List.map_congr_left fun e he => ?_)
      rw [val _ ((tpl k (List.mem_range.1 hk)).2.2 e he).2.2]
    · have ok : ∀ p < T.M, (termAt T p).coef < A.V := fun p hp => by
        obtain ⟨e, ok⟩ := R p _ (List.getElem?_eq_getElem (e3 ▸ hp))
        simp only [placedK, Bool.and_eq_true, Nat.blt_eq] at ok
        exact e ▸ ok.2.2.1
      rw [eq_range (xs := ts) (f := termAt T) fun k x h => (R k x h).1, ← e3, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      have lt : ∀ w s, f16 w s % 2 ^ 32 = f16 w s := fun w s => Nat.mod_eq_of_lt ((f16_lt w s).trans (by norm_num))
      simp only [Function.comp, val _ (ok p (List.mem_range.1 hp)), keyAt, lit_eq, termOf, List.getD_cons_zero, List.getD_cons_succ, lt]
      rfl

end Refine.Aggregate.Unpack
