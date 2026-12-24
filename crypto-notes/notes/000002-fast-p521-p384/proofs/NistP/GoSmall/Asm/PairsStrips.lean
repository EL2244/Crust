import NistP.GoSmall.Asm.Strips
import NistP.GoSmall.Asm.Avx2Code
import NistP.GoSmall.Check.VectorPairs
/-! # Products, sums and copies in avx2_amd64.s, from checked runs and facts on lanes -/
namespace NistP.GoSmall.Asm.Pairs
open Isa Isa.Core Isa.X86 Trace Trace.Pairs

/-- f takes elements of the classes i and j to one of class o, and computes op. -/
def Lane (V : Vector) (p i j o : ℕ) (f : List W → List W) (op : ZMod p → ZMod p → ZMod p) : Prop :=
  ∀ a b x y, V.Holds p i a x → V.Holds p j b y → V.Holds p o (f (a ++ b)) (op x y)

variable {U : Strip} {g : Span} {big : Bool} {m : ℕ}

theorem el_cells (x : Mem) (w : W) (i c) : (el U.planes i c).cells.map (word x w) = U.elem x w i := by simp [el, inPlanes, Strip.elem, Function.comp_def]

theorem serves {unit t junk} {f : (ℕ → ℕ) → ℕ → ℕ → ℕ → Trace.Src × Elem} (S : U.Shape) (L : (pairs big).planes = U.planes) (sp : U.spill.1 + U.spill.2 ≤ 12 * 1032 ∧ ∀ i, U.Spilt i → i ∈ junk)
    (kind : U.kind ≠ 0 → g.period = if U.single then 1 else 1032) (wide : U.width = 8 → 0 < g.n ∧ g.n % 8 = 0)
    (task : ∀ known, (pairs big).task unit known (U.args g) = Planes.blocks U.planes U.width g.d g.a g.b g.n g.period (f known) junk) (ht : (pairs big).task unit (fun _ => 0) (U.args g) = some t)
    (dst : ∀ k d a b, (f k d a b).1.cells = (el U.planes d 0).cells)
    (lane : ∀ k d a b (ν : Trace.Src → ZMod m) x w, (∀ s ∈ (f k d a b).2.srcs, (pairs big).Holds m s.cls (s.cells.map (word x w)) (ν s)) →
      (pairs big).Holds m (f k d a b).1.cls (U.lane.eval (total U.lane) (U.elem x w a ++ U.elem x w b)) ((f k d a b).2.value ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => []) ν)) :
    U.Serves g (pairs big) m unit t := by
  rw [task, Planes.blocks, Option.ite_none_right_eq_some, Option.some.injEq] at ht
  obtain ⟨c, rfl⟩ := ht
  simp only [Planes.room, Planes.apart, decide_eq_true_eq, Bool.or_eq_true] at c
  refine ⟨fun R a b e => ⟨by omega, by omega, kind, by omega, by omega, wide, by rw [a]; exact ⟨sp.1, by simp [pairs]⟩, b, e⟩, fun i h => ?_, fun i h => ?_, fun x y w h known t ht ν src _ e he => ?_⟩
  · rcases h with ⟨k, hk, j, hj, rfl⟩ | h
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, by rw [dst]; exact List.mem_map.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩)
    · exact List.mem_append_left _ (sp.2 i h)
  · rcases h with h | ⟨k, hk, x, hx, h⟩
    · exact .inl (List.mem_append_left _ (sp.2 i h))
    · refine .inr (.inr ⟨(1032 * k + x.1, x.2 + 4), ?_, h⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [Planes.run, List.mem_append, List.mem_map, List.mem_range]
      rcases hx with rfl | rfl | rfl
      exacts [.inl (.inl ⟨k, hk, rfl⟩), .inl (.inr ⟨k, hk, rfl⟩), .inr ⟨k, hk, rfl⟩]
  · rw [task, Planes.blocks, Option.ite_none_right_eq_some, Option.some.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    rw [dst, el_cells, h i (List.mem_range.1 hi)]
    exact lane _ _ _ _ ν x w fun s hs => src s (List.mem_flatMap.2 ⟨_, he, hs⟩)

structure Formed (U : Strip) (label : String) (planes width kind flag : Nat) (single guard : Bool) (spill : Nat × Nat) (lane : Fn) : Prop where
  label : avx2.labels.lookup label = some U.entry
  form : U.planes = planes ∧ U.width = width ∧ U.kind = kind ∧ U.flag = flag ∧ U.single = single ∧ U.spill = spill ∧ U.lane = lane
  abi : U.abi = { a64 := false, guard, below := if guard then 24 else 0 }
  ok : U.ok avx2 = true
  shape : U.Shape

theorem Formed.of {label L w k f s d sp lane} (h : (U.formed avx2 label L w k f s d sp lane && U.ok avx2) = true) : Formed U label L w k f s d sp lane := by
  simp only [Strip.formed, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨⟨⟨⟨a, ⟨b1, b2, b3, b4⟩, c1, c2, c3⟩, d⟩, e⟩, o⟩ := h
  refine ⟨a, ⟨b1, b2, b3, b4, c1, d, e⟩, by rw [Strip.abi, Strip.below, c2, c3]; split <;> rfl, o, Strip.shape ?_⟩
  simp only [Strip.ok, Bool.and_eq_true] at o; exact o.1.1.1

variable {env : Env} (hl : Loaded env avx2)
include hl

theorem product {label lane} (h0 : ∃ U : Strip, (U.formed avx2 label (pairs big).planes 4 1 0 true true (10 * 1032, 272) lane && U.ok avx2) = true)
    (h1 : ∃ U : Strip, (U.formed avx2 label (pairs big).planes 4 1 1 false true (10 * 1032, 272) lane && U.ok avx2) = true)
    (k : ∀ F, Lane (pairs big) m 16 16 17 (lane.eval F) (· * ·)) : Performs env avx2 label { a64 := false, guard := true, below := 24 } (pairs big) m "mul" := by
  obtain ⟨U0, h0⟩ := h0; obtain ⟨U1, h1⟩ := h1
  have A := Formed.of h0; have B := Formed.of h1
  refine Strip.performs hl (l := [U0, U1]) A.label (by simp [A.ok, B.ok, A.abi, B.abi, Option.some.inj (B.label.symm.trans A.label)]) fun args t ht => ?_
  have ht' : task (pairs big).planes "mul" (fun _ => 0) args = some t := ht
  unfold task at ht'
  split at ht' <;> try (simp at ht'; done)
  rename_i d a b n last
  have one {U} (F : Formed U label (pairs big).planes 4 1 last (last == 0) true (10 * 1032, 272) lane) (c : last ≤ 1) : ∃ g, [d, a, b, n, last] = U.args g ∧ U.Serves g (pairs big) m "mul" t := by
    obtain ⟨-, ⟨f1, f2, f3, f4, f5, f6, rfl⟩, -, -, S⟩ := F
    have ar : U.args ⟨d, a, b, n, if last = 0 then 1 else 1032, 0⟩ = [d, a, b, n, last] := by simp [Strip.args, f3, f4]
    refine ⟨_, ar.symm, serves (f := fun _ d a b => (el U.planes d 17, .mul (el U.planes a 16) (el U.planes b 16))) (junk := scratch) S f1.symm ⟨by simp [f6], fun i h => ?_⟩ (by simp [f5]) (by simp [f2])
      (fun known => ?_) (ar ▸ ht) (fun _ _ _ _ => rfl) fun _ d a b ν x w h => k _ _ _ _ _ (el_cells x w a 16 ▸ h _ (.head _)) (el_cells x w b 16 ▸ h _ (.tail _ (.head _)))⟩
    · simp only [Strip.Spilt, f6] at h; simp only [scratch, List.mem_range'_1]; omega
    · rw [ar, f1, f2]; rw [show (pairs big).task = task (pairs big).planes from rfl]
      simp only [task, c, and_self, if_true, String.reduceEq, false_and, if_false]
  have : last ≤ 1 := by by_contra z; simp [z] at ht'
  obtain rfl | rfl : last = 0 ∨ last = 1 := by omega
  exacts [⟨U0, .head _, one A this⟩, ⟨U1, .tail _ (.head _), one B this⟩]

theorem sums {label add sub} (h0 : ∃ U : Strip, (U.formed avx2 label (pairs big).planes 4 1 0 false false (10 * 1032, 0) add && U.ok avx2) = true)
    (h1 : ∃ U : Strip, (U.formed avx2 label (pairs big).planes 4 1 (2 ^ 64 - 1) false false (10 * 1032, 0) sub && U.ok avx2) = true)
    (k0 : ∀ F, Lane (pairs big) m 19 19 16 (add.eval F) (· + ·)) (k1 : ∀ F, Lane (pairs big) m 19 19 16 (sub.eval F) (· - ·)) :
    Performs env avx2 label { a64 := false } (pairs big) m "sum" := by
  obtain ⟨U0, h0⟩ := h0; obtain ⟨U1, h1⟩ := h1
  have A := Formed.of h0; have B := Formed.of h1
  refine Strip.performs hl (l := [U0, U1]) A.label (by simp [A.ok, B.ok, A.abi, B.abi, Option.some.inj (B.label.symm.trans A.label)]) fun args t ht => ?_
  have ht' : task (pairs big).planes "sum" (fun _ => 0) args = some t := ht
  unfold task at ht'
  split at ht' <;> try (simp at ht'; done)
  rename_i d a b n last
  have one {U lane} (F : Formed U label (pairs big).planes 4 1 last false false (10 * 1032, 0) lane) (c : last = 0 ∨ last = 2 ^ 64 - 1)
      (k : ∀ F, Lane (pairs big) m 19 19 16 (lane.eval F) (if last = 0 then (· + ·) else (· - ·))) : ∃ g, [d, a, b, n, last] = U.args g ∧ U.Serves g (pairs big) m "sum" t := by
    obtain ⟨-, ⟨f1, f2, f3, f4, f5, f6, rfl⟩, -, -, S⟩ := F
    have ar : U.args ⟨d, a, b, n, 1032, 0⟩ = [d, a, b, n, last] := by simp [Strip.args, f3, f4]
    refine ⟨_, ar.symm, serves (f := fun _ d a b => (el U.planes d 16, (if last = 0 then Elem.add else .sub) (el U.planes a 19) (el U.planes b 19))) (junk := []) S f1.symm
      ⟨by simp [f6], fun i h => by simp only [Strip.Spilt, f6] at h; omega⟩ (by simp [f5]) (by simp [f2]) (fun known => ?_) (ar ▸ ht) (fun _ _ _ _ => rfl) fun _ d a b ν x w h => ?_⟩
    · rw [ar, f1, f2]; rw [show (pairs big).task = task (pairs big).planes from rfl]
      simp only [task, c, and_self, if_true, String.reduceEq, false_and, if_false]
    · have := k (total U.lane)
      split at this <;> rename_i z <;> simp only [z, if_true, if_false] at h ⊢ <;> exact this _ _ _ _ (el_cells x w a 19 ▸ h _ (.head _)) (el_cells x w b 19 ▸ h _ (.tail _ (.head _)))
  have : last = 0 ∨ last = 2 ^ 64 - 1 := by by_contra z; simp only [z, and_false, if_false] at ht'; simp at ht'
  rcases this with rfl | rfl
  exacts [⟨U0, .head _, one A (.inl rfl) k0⟩, ⟨U1, .tail _ (.head _), one B (.inr rfl) k1⟩]

omit hl in
theorem latter_eval (F : Calls) {n} {a b : List W} (ha : a.length = n) (hb : b.length = n) : (Strip.latter n).eval F (a ++ b) = b := by
  refine List.ext_getElem (by simp [Fn.eval, Strip.latter, hb]) fun k _ hk => ?_
  have := (Strip.latter n).nodes_in F (a ++ b) (n + k) (by simp only [Strip.latter]; omega)
  simp only [Fn.eval, Strip.latter, List.map_map, List.getElem_map, List.getElem_range, Function.comp, Atom.eval] at this ⊢
  rw [this]; simp [← ha, List.getD_eq_getElem?_getD, List.getElem?_append_right, hk]

theorem moves {label} (h0 : ∃ U : Strip, (U.formed avx2 label (pairs big).planes 4 2 0 true false (10 * 1032, 0) (Strip.latter (pairs big).planes) && U.ok avx2) = true)
    (h1 : ∃ U : Strip, (U.formed avx2 label (pairs big).planes 4 2 1 false false (10 * 1032, 0) (Strip.latter (pairs big).planes) && U.ok avx2) = true) :
    Performs env avx2 label { a64 := false } (pairs big) m "move" := by
  obtain ⟨U0, h0⟩ := h0; obtain ⟨U1, h1⟩ := h1
  have A := Formed.of h0; have B := Formed.of h1
  refine Strip.performs hl (l := [U0, U1]) A.label (by simp [A.ok, B.ok, A.abi, B.abi, Option.some.inj (B.label.symm.trans A.label)]) fun args t ht => ?_
  have ht' : task (pairs big).planes "move" (fun _ => 0) args = some t := ht
  unfold task at ht'
  split at ht' <;> try (simp at ht'; done)
  rename_i d b n step
  have one {U} (F : Formed U label (pairs big).planes 4 2 step (step == 0) false (10 * 1032, 0) (Strip.latter (pairs big).planes)) (c : step ≤ 1) :
      ∃ g, [d, b, n, step] = U.args g ∧ U.Serves g (pairs big) m "move" t := by
    obtain ⟨-, ⟨f1, f2, f3, f4, f5, f6, f7⟩, -, -, S⟩ := F
    have ar : U.args ⟨d, d, b, n, if step = 0 then 1 else 1032, 0⟩ = [d, b, n, step] := by simp [Strip.args, f3, f4]
    refine ⟨_, ar.symm, serves (f := fun k d _ b => (el U.planes d (k b), .lin [el U.planes b (k b)] [])) (junk := []) S f1.symm
      ⟨by simp [f6], fun i h => by simp only [Strip.Spilt, f6] at h; omega⟩ (by simp [f5]) (by simp [f2]) (fun known => ?_) (ar ▸ ht) (fun _ _ _ _ => rfl) fun _ d a b ν x w h => ?_⟩
    · rw [ar, f1, f2]; rw [show (pairs big).task = task (pairs big).planes from rfl]
      simp only [task, c, and_self, if_true, String.reduceEq, false_and, if_false]
    · rw [f7, ← f1, latter_eval _ (by simp [Strip.elem]) (by simp [Strip.elem])]
      have := h _ (.head _); rw [el_cells] at this; simpa [Elem.value, el, inPlanes] using this
  have : step ≤ 1 := by by_contra z; simp [z] at ht'
  obtain rfl | rfl : step = 0 ∨ step = 1 := by omega
  exacts [⟨U0, .head _, one A this⟩, ⟨U1, .tail _ (.head _), one B this⟩]

end NistP.GoSmall.Asm.Pairs
