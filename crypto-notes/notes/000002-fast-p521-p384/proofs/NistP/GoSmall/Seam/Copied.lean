import NistP.GoSmall.Seam.Division
/-! # Objects on their way to the processor and back -/
namespace NistP.GoSmall.Seam
open Isa Words Edge Edge.Sym

theorem held_has {m b o ew v} (h : Has m b o ew v) {j} (hj : j < ew) : held m (b, o + j) = some (.ofNat (v >>> (8 * j))) := by simp [held, h.2 j hj]

theorem words_set {m p ew} {l : List W} (w : Words m p ew l) (z : 0 < ew) {o} (ho : o < ew * l.length) : held m (p.blk, p.off + o) = some (.ofNat ((l.getD (o / ew) 0).toNat >>> (8 * (o % ew)))) := by
  have lt : o / ew < l.length := Nat.div_lt_of_lt_mul ho
  have := held_has (w _ _ (List.getElem?_eq_getElem lt)) (Nat.mod_lt o z)
  rwa [Nat.add_assoc, Nat.div_add_mod, ← List.getD_eq_getElem _ 0 lt] at this

theorem seen_byte {M : Isa.Core.Mem} {a : ℕ} {v : ℕ} (h : seen M (0, a) = some (.ofNat v)) : M (.ofNat 64 a) = .ofNat 8 v := by
  unfold seen at h
  split at h
  · exact congrArg UInt8.toBitVec (Option.some.inj h)
  · cases h

theorem word_copy {M : Isa.Core.Mem} {A i : ℕ} {w : W} (h : ∀ j < 8, seen M (0, A + (8 * i + j)) = some (.ofNat (w.toNat >>> (8 * j)))) : Asm.word M (.ofNat 64 A) i = w :=
  Abi.eq_of_bytes _ _ fun j hj => by
    rw [Asm.byte_word _ _ _ _ hj, ← BitVec.ofNat_add, seen_byte (h j hj), Isa.Core.byteOf, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]; rfl

theorem cell_back {m : Edge.Mem} {p n al M A} (ok : m.ok p n al) (b o) :
    (m.write p (back M A n)).cell b o = if b = p.blk ∧ p.off ≤ o ∧ o < p.off + n then .byte ⟨M (.ofNat 64 (A + (o - p.off)))⟩ else m.cell b o := by
  have room : p.off + n ≤ m.extent p.blk := ((Mem.ok_iff ..).1 ok).2.2.1.trans ((Mem.ok_iff ..).1 ok).2.2.2.1
  rw [Mem.cell_write]
  by_cases c : b = p.blk ∧ p.off ≤ o ∧ o < p.off + n
  · obtain ⟨rfl, x, y⟩ := c
    rw [if_pos ⟨rfl, x, by simp [back]; omega, by omega⟩, if_pos ⟨rfl, x, y⟩, List.getD_eq_getElem _ _ (by simp [back]; omega)]; simp [back]
  · rw [if_neg c, if_neg fun d => c ⟨d.1, d.2.1, by have := d.2.2.1; simp [back] at this; omega⟩]

theorem words_back {m m' : Edge.Mem} {p n M A} {y : List W} (len : y.length = n) (c : ∀ o < 8 * n, m'.cell p.blk (p.off + o) = .byte ⟨M (.ofNat 64 (A + o))⟩)
    (h : ∀ i < n, Asm.word M (.ofNat 64 A) i = y.getD i 0) : Words m' p 8 y := fun i w hw => by
  have lt := (List.getElem?_eq_some_iff.1 hw).1
  refine ⟨w.isLt, fun j hj => ?_⟩
  have := Asm.byte_word M (.ofNat 64 A) i j hj
  rw [h i (by omega), List.getD_eq_getElem?_getD, hw, ← BitVec.ofNat_add] at this
  rw [Nat.add_assoc, c _ (by omega), ← this, Isa.Core.byteOf, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]; rfl

theorem outside_ran {P : Program} {X f args m v m'} (far : P.funcs.lookup f = none) (h : X f args m = some (v, m')) : Ran P X f args m v m' :=
  ⟨[.call f args], by
    rw [Runs, means.call, far]
    show Option.map _ (Option.map _ (X f args m)) = _
    rw [h]; rfl⟩

theorem objects_ints : ∀ {ts : List T} {l : List ℕ} (k), ((ts.zip (l.map Val.int)).zipIdx k).filterMap object = []
  | [], _, _ | _ :: _, [], _ => by simp
  | t :: _, _ :: _, _ => by
    simp only [List.map_cons, List.zip_cons_cons, List.zipIdx_cons]
    rw [List.filterMap_cons_none (by cases t <;> rfl), objects_ints]

theorem words_ints (a : ℕ → ℕ) : ∀ {l : List ℕ} (k), ((l.map Val.int).zipIdx k).map (slot a) = l.map (.ofNat 64)
  | [], _ => rfl
  | _ :: _, _ => by simp only [List.map_cons, List.zipIdx_cons, words_ints, slot]

theorem one_object {P : Program} {X name n e env code} {nums : List ℕ} {tys : List T} {ψ : List W → List W} (far : P.funcs.lookup name = none) (se : size e = 8 * n ∧ e.unit = 8)
    (ints : ∀ m, List.Forall₂ (Fits m) tys (nums.map .int)) (H : Serves false env code X name (.ptr e :: tys)) (len : ∀ x, (ψ x).length = n)
    (M : ∀ σ u A kept changed, Enter false env code name (.ofNat 64 A :: nums.map (.ofNat 64)) kept changed σ → changed (0, A) (8 * n) → ∀ own : At → Prop, (∀ o < 8 * n, own (0, A + o)) →
      ∀ stored loaded : At → ℕ → Prop, stored (0, A) (8 * n) → ∃ σ', Returns false env u own (Touch false env code (nums.length + 1) stored loaded σ) σ σ' ∧ ∀ i < n, Asm.word σ'.mem (.ofNat 64 A) i = (ψ ((List.range n).map (Asm.word σ.mem (.ofNat 64 A)))).getD i 0) :
    ActsWith P X (Modulus.outsideCall name n nums) fun x y => y = ψ x := fun m args x _ I _ => by
  obtain _ | ⟨v, vs⟩ := args; · exact I.elim
  obtain ⟨_, p, l, r, ⟨⟩, rfl, ok, op, -, ll, w, rfl, I'⟩ := I
  obtain ⟨rfl, rfl, wr⟩ := Modulus.numbers_in I'
  have ll : l.length = n := by simpa [width] using ll
  replace ok : m.ok p (8 * n) 8 := ok
  have ob : objects (.ptr e :: tys) (.ptr p :: nums.map .int) = [(0, p, 8 * n)] := by
    simp only [objects, List.zip_cons_cons, List.zipIdx_cons, List.filterMap_cons, object, objects_ints, se.1]
  obtain ⟨u, σ, a, last, -, E, -, cp, R⟩ := H (.ptr e :: tys) none (.ptr p :: nums.map .int) m (by simp)
    (.cons ⟨by rw [se.1, se.2]; exact ok, fun o ho => by rw [words_set w (show 0 < 8 by decide) (by rw [ll, ← se.1]; exact ho)]; rfl⟩ (ints m)) (by simp [ob])
  simp only [ob, List.zipIdx_cons, List.map_cons, words_ints, slot, Option.toList, List.map_nil, List.append_nil, List.foldl, op rfl, if_true, List.forall_mem_singleton] at E cp R
  obtain ⟨σ', ret, res⟩ := M σ u (a 0) _ _ E ⟨_, .head _, rfl, rfl⟩ (fun y => ∃ x ∈ [(0, p, 8 * n)], m.opened x.2.1.blk ∧ ∃ j < x.2.2, y = (0, a x.1 + j)) (fun o ho => ⟨_, .head _, op rfl, o, ho, rfl⟩)
    (fun y k => ∃ x ∈ [(0, p, 8 * n)], m.opened x.2.1.blk ∧ y = (0, a x.1) ∧ k = x.2.2) (fun y k => ∃ x ∈ [(0, p, 8 * n)], y = (0, a x.1) ∧ k = x.2.2) ⟨_, .head _, op rfl, rfl, rfl⟩
  have same : (List.range n).map (Asm.word σ.mem (.ofNat 64 (a 0))) = l := List.ext_getElem (by simp [ll]) fun i h1 h2 => by
    rw [List.getElem_map, List.getElem_range]
    refine word_copy fun j hj => ?_
    rw [cp _ (by omega), ← Nat.add_assoc]; exact held_has (w i _ (List.getElem?_eq_getElem h2)) hj
  rw [same] at res
  have R := R σ' (by rw [List.length_cons, (ints m).length_eq, List.length_map]; exact ret)
  refine ⟨.unset, _, outside_ran (f := name) far (by simpa [key] using R), by simp, fun b _ => ⟨Mem.shape_write .., fun o ho => ?_⟩, rfl, ψ l, by simp, ?_⟩
  · rw [cell_back ok, if_neg fun c => ho ⟨0, true, p, _, .head _, rfl, c⟩]
  · simp only [Modulus.outsideCall, writtenVals, wr]
    exact ⟨_, p, ψ l, [], rfl, rfl, by simpa [Mem.ok_iff] using ok, by simpa using op, fun _ => rfl, by simp [width, len],
      words_back (m := m) (len l) (fun o ho => by rw [cell_back ok, if_pos ⟨rfl, by omega, by omega⟩, Nat.add_sub_cancel_left]) res, by simp, rfl⟩

end NistP.GoSmall.Seam
