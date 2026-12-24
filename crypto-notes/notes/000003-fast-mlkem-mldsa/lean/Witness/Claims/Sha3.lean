import Proof.Twin.Sha3
import Witness.Claims.Calls
import Witness.Claims.Hash
import Proof.Routine.Extract
import NistP.Edge.Include
/-! # The contracts of SHA-3 have valid calls and refuse functions that do nothing -/
namespace PQ.Sha3
open NistP.Edge Spec Spec.Keccak PQ.Top

variable {Is : Object} {t : String} {P : Program} {X : Outside} {Λ : Leak}

/-- An object with the state `a` and the counters `b`. -/
def held (a b : Bytes) : List Cell := cells a ++ blank 4 ++ cells b

theorem held_ok {a b : Bytes} (ha : a.length = 200) (hb : b.length = 16) :
    (0 < 8 ∧ (held a b).length = 220 ∧ ∀ y ∈ held a b, plainCell y) ∧ view (held a b) (0, 200) = cells a ∧ view (held a b) (204, 220) = cells b := by
  refine ⟨⟨by decide, by simp [held, cells, blank, ha, hb], fun y h => ?_⟩, ?_, ?_⟩
  · simp only [held, List.mem_append] at h
    exact h.elim (·.elim (plain_cells _ y) (plain_blank _ y)) (plain_cells _ y)
  · refine List.ext_getElem (by simp [view, cells, ha]) fun i _ h => ?_
    simp [view, held, List.getElem?_append_left h, h]
  · refine List.ext_getElem (by simp [view, cells, hb]) fun i _ h => ?_
    have : (cells a ++ blank 4).length = 204 := by simp [cells, blank, ha]
    simp [view, held, -List.append_assoc, List.getElem?_append_right, this, h]

def absorbs (n : Nat) : Sig := { a64 := false, params := [object, .input n, .word true] }

theorem like_absorbs (n : Nat) : Like (absorbing Is).sig (absorbs n) :=
  ⟨rfl, rfl, by simpa [absorbing, absorbs, object, isFree, Param.free] using ⟨n, rfl⟩⟩

theorem like_squeezes (n : Nat) : Like (squeezing Is n).sig (squeezing Is n).sig := like_self (by simp [squeezing, object, isFree, Param.output])

theorem absorb_call {a b : Bytes} (ha : a.length = 200) (hb : b.length = 16) (M : Bytes) :
    let c := [held a b, cells M, cells (word M.length)]
    Ready (absorbs M.length).params c ∧ given (absorbs M.length).params c = [a, b, M, word M.length].map cells :=
  have l : (cells M).length = M.length := by simp [cells]
  ⟨⟨(held_ok ha hb).1, ⟨by decide, l, plain_cells M⟩, ⟨_, rfl, rfl⟩, trivial⟩, by
    simp [absorbs, object, Param.input, given, held_ok ha hb, view_whole l]⟩

theorem squeeze_call {a b : Bytes} (ha : a.length = 200) (hb : b.length = 16) (n : Nat) :
    let c := [held a b, blank n, []]
    Ready (squeezing Is n).sig.params c ∧ given (squeezing Is n).sig.params c = [a, b].map cells :=
  ⟨⟨(held_ok ha hb).1, ⟨by decide, List.length_replicate, plain_blank n⟩, trivial⟩, by
    simp [squeezing, object, Param.output, given, held_ok ha hb]⟩

theorem first : (136, 0x06) ∈ kinds := by decide

theorem valid (h : Proper Is) {f μ} (a : api Is t f μ) (P : Program) : μ.Valid P := by
  have new := h.1 _ first
  rcases a with ⟨-, rfl⟩ | ⟨-, n, -, rfl⟩
  · have c := absorb_call (a := List.replicate 200 0) (b := (fresh (136, 6))[1]!) rfl rfl [0]
    exact .of P (like_absorbs _) c.1 c.2 ⟨⟨_, first, _, new⟩, by decide⟩
  · have c := squeeze_call (Is := Is) (a := List.replicate 200 0) (b := (fresh (136, 6))[1]!) rfl rfl n
    exact .of P (like_squeezes n) c.1 c.2 ⟨_, first, _, _, new⟩

/-- The results of a call on an object: its new state and counters. -/
theorem object_out {c : List (List Cell)} {r} {outs : List Bytes} (e : results (object :: r) c = outs.map cells) (ok : Ready (object :: r) c) :
    ∃ x c' a b o, c = x :: c' ∧ outs = a :: b :: o ∧ a.length = 200 ∧ b.length = 16 ∧ view x (0, 200) = cells a ∧ view x (204, 220) = cells b ∧
      results r c' = o.map cells := by
  match c, outs, e, ok with
  | _ :: _, [_], e, _ => simp [object, results] at e
  | x :: c', a :: b :: o, e, _ =>
    simp only [object, results, List.map, List.cons_append, List.nil_append, List.cons.injEq] at e
    exact ⟨x, c', a, b, o, rfl, rfl, by simpa [view, cells] using (congrArg List.length e.1).symm,
      by simpa [view, cells] using (congrArg List.length e.2.1).symm, e⟩

/-- Absorbing extends the message; if memory does not change, the same object represents both messages. -/
theorem absorbed (s : Served (api Is t) P X Λ) {k} (hk : k ∈ kinds) {M a b} (h : Is k M none [a, b]) (ha : a.length = 200) (hb : b.length = 16)
    (N : Bytes) (lt : N.length < 2 ^ 64) : ∃ a' b', a'.length = 200 ∧ b'.length = 16 ∧ Is k (M ++ N) none [a', b'] ∧
      (Silent P X Λ ("fastpq_sha3_absorb_" ++ t) → a' = a ∧ b' = b) := by
  have c := absorb_call ha hb N
  obtain ⟨_, c', -, same, ok, r⟩ := (s _ _ (.inl ⟨rfl, rfl⟩) _ (like_absorbs _)).run c.1 c.2 ⟨⟨k, hk, M, h⟩, little_word lt⟩
  obtain ⟨outs, e, post⟩ := r.resolve_right (·.2)
  obtain ⟨x, c'', a', b', o, rfl, rfl, la, lb, va, vb, e⟩ := object_out e ok
  obtain rfl : o = [] := by
    match c'', ok.2, e with
    | [_, _], _, e => exact List.map_eq_nil_iff.1 e.symm
  refine ⟨a', b', la, lb, post k hk M h, fun q => ?_⟩
  cases (List.cons.inj (same q)).1
  exact ⟨cells_inj (va.symm.trans (held_ok ha hb).2.1), cells_inj (vb.symm.trans (held_ok ha hb).2.2)⟩

/-- Every message is represented by some object. -/
theorem reached (h : Proper Is) (s : Served (api Is t) P X Λ) {k} (hk : k ∈ kinds) (M : Bytes) (lt : M.length < 2 ^ 64) :
    ∃ a b, a.length = 200 ∧ b.length = 16 ∧ Is k M none [a, b] :=
  let ⟨a, b, x, y, z, _⟩ := absorbed s hk (h.1 k hk) List.length_replicate rfl M lt; ⟨a, b, x, y, z⟩

/-- An object determines the bytes that are squeezed from it, and squeezing changes memory. -/
theorem determined (s : Served (api Is t) P X Λ) {a b : Bytes} (ha : a.length = 200) (hb : b.length = 16) {n} (lt : n < 2 ^ 64)
    (h : ∃ k ∈ kinds, ∃ M g, Is k M g [a, b]) :
    (∃ out, ∀ k ∈ kinds, ∀ M g, Is k M g [a, b] → out = (List.range' (g.getD 0) n).map (sponge k.1 (BitVec.ofNat 8 k.2) M)) ∧
      (0 < n → ¬Silent P X Λ ("fastpq_sha3_squeeze_" ++ t)) := by
  have c := squeeze_call (Is := Is) ha hb n
  obtain ⟨_, c', -, same, ok, r⟩ := (s _ _ (.inr ⟨rfl, n, lt, rfl⟩) _ (like_squeezes n)).run c.1 c.2 h
  obtain ⟨outs, e, post⟩ := r.resolve_right (·.2)
  refine ⟨⟨_, fun k hk M g i => (post k hk M g i).2.trans (output_drop hk ..)⟩, fun pos q => ?_⟩
  obtain ⟨x, c'', a', b', o, e1, rfl, -, -, -, -, e⟩ := object_out e ok
  cases (same q).symm.trans e1
  obtain ⟨y, _, -, e, -⟩ := List.map_eq_cons_iff.1 e.symm
  exact blank_ne pos y e.symm

theorem differ : sponge 136 6 [] 0 ≠ sponge 136 6 [0] 0 := fun e => by
  have : (Fast.hashed 136 6 [] 1 fun a => Fast.hashed 136 6 [0] 1 fun b => a != b) = true := by decide +kernel
  rw [Fast.hashed_eq (by decide), Fast.hashed_eq (by decide)] at this
  exact bne_iff_ne.1 this (congrArg ([·]) e)

theorem demanding (h : Proper Is) (t : String) : Demanding (api Is t) := fun f μ a => by
  have new := h.1 _ first
  rcases a with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> refine ⟨unreserved (by decide +kernel) t, fun P X Λ s => .inl fun q => ?_⟩
  · obtain ⟨_, _, -, -, more, same⟩ := absorbed s first new rfl rfl [0] (by decide)
    obtain ⟨rfl, rfl⟩ := same q
    obtain ⟨out, e⟩ := (determined s (n := 1) rfl rfl (by decide) ⟨_, first, _, _, new⟩).1
    exact differ (List.cons.inj ((e _ first _ _ new).symm.trans (e _ first _ _ more))).1
  · exact (determined s (n := 1) rfl rfl (by decide) ⟨_, first, _, _, new⟩).2 (by decide) q

theorem empty_build (h : Proper Is) (a64 t) : ¬Build.Proved ⟨a64, [], ⟨[], []⟩⟩ fun _ : Perm => api Is t :=
  (demanding h t).build (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, nofun⟩)

theorem empty_port (h : Proper Is) (t) : ¬Port.Proved ⟨[], []⟩ fun _ : Perm => api Is t :=
  (demanding h t).port (.inl ⟨rfl, rfl⟩) (.inr rfl)

c_program idle "" "idle_sha3.c"

theorem idle_build (h : Proper Is) (a64 asm) : ¬Build.Proved ⟨a64, asm, idle⟩ fun _ : Perm => api Is "avx2" :=
  (demanding h _).build (.inl ⟨rfl, rfl⟩) (.inl ⟨idle.fastpq_sha3_absorb_avx2, show idle.funcs.lookup _ = _ by decide +kernel, .inl rfl⟩)

theorem idle_port (h : Proper Is) : ¬Port.Proved idle fun _ : Perm => api Is "avx2" :=
  (demanding h _).port (.inr ⟨rfl, 1, by decide, rfl⟩) (.inl ⟨idle.fastpq_sha3_squeeze_avx2, by decide +kernel, .inl rfl⟩)

c_program zeros "" "zero_sha3.c"

/-- A squeeze that writes zeros. -/
theorem wrong (h : Proper Is) : ¬Served (api Is "avx2") zeros X Λ := fun s => by
  let m (x : Cell) : Mem := #[⟨(held (List.replicate 200 0) (fresh (136, 6))[1]!).toArray, true, 8, none, 0⟩, ⟨#[x], true, 1, none, 0⟩]
  let args : List Val := [.ptr ⟨0, 0, 220, 0⟩, .ptr ⟨1, 0, 1, 0⟩, .int 1]
  have plain : ∀ c : Cell, (c matches .part ..) = false → plainCell c := fun c => by cases c <;> simp [plainCell]
  obtain ⟨v, m', l, ev, -, r, -⟩ := s _ _ (.inr ⟨rfl, 1, by decide, rfl⟩) _ (like_squeezes 1) (m .unset) args (fresh (136, 6)) nofun
    ⟨rfl, _, rfl, by decide +kernel, by decide +kernel⟩ (fun n a i o j pub p hp k hk => plain _ (by
      simp only [squeezing, object, Param.output, args, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, Param.buffer.injEq, Val.ptr.injEq] at hp
      rcases hp with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨⟩, -⟩ | ⟨⟨⟩⟩ <;> revert k <;> decide +kernel))
    (show Sig.inCells ⟨false, [object, .output 1, .const 1], 0, false, true⟩ _ _ = _ by decide +kernel) ⟨_, first, _, _, h.1 _ first⟩
  obtain ⟨_, run, -⟩ := Ev.of_interpreter (P := zeros) (X := X) (Λ := Λ) (f := "fastpq_sha3_squeeze_" ++ "avx2") (a := args) (m := m .unset)
    (v := .unset) (m' := m (.byte 0)) (seen := [.touch 1 0 1, .call "fastpq_sha3_squeeze_avx2" []]) ⟨1, by kernel_rfl⟩
  obtain ⟨-, -, rfl, -⟩ := ev.det run
  obtain ⟨outs, post, e, -⟩ := r.resolve_right (·.2.1)
  have z : outs[2]! = [0] := by
    have : (outs.map cells)[2]? = some (cells [0]) := e ▸ rfl
    obtain ⟨y, a, b⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ this)
    rw [List.getElem!_eq_getElem?_getD, a]; exact cells_inj b
  have : (Fast.hashed 136 6 [] 1 fun a => a != [0]) = true := by decide +kernel
  rw [Fast.hashed_eq (by decide)] at this
  exact bne_iff_ne.1 this (((post _ first _ _ (h.1 _ first)).2.trans (output_drop first ..)).symm.trans z)

/-! ## Choices of the representation -/

/-- Counters that hold a byte of the message are refused. -/
theorem telling {x y} (a : Is (136, 6) [0] none [x, [0]]) (b : Is (136, 6) [1] none [y, [1]]) : ¬Proper Is := fun ⟨_, c, h⟩ => by
  cases (h _ first _ _ _ a).trans (h _ first _ _ _ b).symm

/-- A representation that ignores the message is proper, and no program serves it. -/
def forgetting : Object := fun k _ _ i => i[1]! = (fresh k)[1]!

theorem forgetting_proper : Proper forgetting := ⟨fun _ _ => rfl, fun k _ _ => (fresh k)[1]!, fun _ _ _ _ _ h => h⟩

theorem forgetting_unserved : ¬Served (api forgetting t) P X Λ := fun s => by
  obtain ⟨out, e⟩ := (determined s (a := List.replicate 200 0) (b := (fresh (136, 6))[1]!) (n := 1) rfl rfl (by decide)
    ⟨_, first, [], none, rfl⟩).1
  exact differ (List.cons.inj ((e _ first [] none rfl).symm.trans (e _ first [0] none rfl))).1

end PQ.Sha3
