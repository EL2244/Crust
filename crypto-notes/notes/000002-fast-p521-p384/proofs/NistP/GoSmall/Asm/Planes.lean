import NistP.GoSmall.Asm.Strips
import NistP.GoSmall.Asm.PlanesLanes
import NistP.GoSmall.Asm.Runs.Mul384
import NistP.GoSmall.Asm.Runs.Mul521
import NistP.GoSmall.Asm.Runs.Wide384
import NistP.GoSmall.Asm.Runs.Wide521
import NistP.GoSmall.Asm.Runs.Sums384
import NistP.GoSmall.Asm.Runs.Sums521
/-! # Products, sums and copies in ifma_amd64.s -/
namespace NistP.GoSmall.Asm
open Isa Trace Planes
open Isa.Core (Env Loaded Mem)

variable {U : Strip} {g : Span} {big : Bool} {m : ℕ}

theorem el_cells (x : Mem) (w : W) (i c) : (el U.planes i c).cells.map (word x w) = U.elem x w i := by simp [el, inPlanes, Strip.elem, Function.comp_def]

theorem serves {unit t junk} {f : (ℕ → ℕ) → ℕ → ℕ → ℕ → Src × Elem} (S : U.Shape) (L : (planes big).planes = U.planes) (sp : U.spill.1 + U.spill.2 ≤ 12 * 1032 ∧ ∀ i, U.Spilt i → i ∈ junk)
    (kind : U.kind ≠ 0 → g.period = if U.single then 1 else 1032) (wide : U.width = 8 → 0 < g.n ∧ g.n % 8 = 0)
    (task : ∀ known, (planes big).task unit known (U.args g) = blocks U.planes U.width g.d g.a g.b g.n g.period (f known) junk) (ht : (planes big).task unit (fun _ => 0) (U.args g) = some t)
    (dst : ∀ k d a b, (f k d a b).1.cells = (el U.planes d 0).cells)
    (lane : ∀ k d a b (ν : Src → ZMod m) x w, (∀ s ∈ (f k d a b).2.srcs, (planes big).Holds m s.cls (s.cells.map (word x w)) (ν s)) →
      (planes big).Holds m (f k d a b).1.cls (U.lane.eval (total U.lane) (U.elem x w a ++ U.elem x w b)) ((f k d a b).2.value ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => []) ν)) :
    U.Serves g (planes big) m unit t := by
  rw [task, blocks, Option.ite_none_right_eq_some, Option.some.injEq] at ht
  obtain ⟨c, rfl⟩ := ht
  simp only [room, Planes.apart, decide_eq_true_eq, Bool.or_eq_true] at c
  refine ⟨fun R a b e => ⟨by omega, c.2.2.2.2.1.imp_right (.imp (·.2) (·.2)), kind, c.2.2.2.2.2.1, c.2.2.2.2.2.2.imp_right or_assoc.1, wide, by rw [a]; exact ⟨sp.1, by simp [planes]⟩, b, e⟩, fun i h => ?_, fun i h => ?_, fun x y w h known t ht ν src _ e he => ?_⟩
  · rcases h with ⟨k, hk, j, hj, rfl⟩ | h
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, by rw [dst]; exact List.mem_map.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩)
    · exact List.mem_append_left _ (sp.2 i h)
  · rcases h with h | ⟨k, hk, x, hx, h⟩
    · exact .inl (List.mem_append_left _ (sp.2 i h))
    · refine .inr (.inr ⟨(1032 * k + x.1, x.2 + 4), ?_, h⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [run, List.mem_append, List.mem_map, List.mem_range]
      rcases hx with rfl | rfl | rfl
      exacts [.inl (.inl ⟨k, hk, rfl⟩), .inl (.inr ⟨k, hk, rfl⟩), .inr ⟨k, hk, rfl⟩]
  · rw [task, blocks, Option.ite_none_right_eq_some, Option.some.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    rw [dst, el_cells, h i (List.mem_range.1 hi)]
    exact lane _ _ _ _ ν x w fun s hs => src s (List.mem_flatMap.2 ⟨_, he, hs⟩)

structure Formed (U : Strip) (label : String) (planes width kind flag : Nat) (single guard : Bool) (spill : Nat × Nat) (lane : Fn) : Prop where
  label : ifma.labels.lookup label = some U.entry
  form : U.planes = planes ∧ U.width = width ∧ U.kind = kind ∧ U.flag = flag ∧ U.single = single ∧ U.spill = spill ∧ U.lane = lane
  abi : U.abi = { a64 := false, guard, below := if guard then 24 else 0 }
  ok : U.ok ifma = true
  shape : U.Shape

theorem Formed.of {label L w k f s d sp lane} (h : (U.formed ifma label L w k f s d sp lane && U.ok ifma) = true) : Formed U label L w k f s d sp lane := by
  simp only [Strip.formed, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨⟨⟨⟨a, ⟨b1, b2, b3, b4⟩, c1, c2, c3⟩, d⟩, e⟩, o⟩ := h
  refine ⟨a, ⟨b1, b2, b3, b4, c1, d, e⟩, by rw [Strip.abi, Strip.below, c2, c3]; split <;> rfl, o, Strip.shape ?_⟩
  simp only [Strip.ok, Bool.and_eq_true] at o; exact o.1.1.1

variable {env : Env} (hl : Loaded env ifma)
include hl

theorem product {label unit w lane} (hu : unit = "mul" ∧ w = 4 ∨ unit = "wide" ∧ w = 8) (h : ∃ U : Strip, (U.formed ifma label (planes big).planes w 0 0 false true (11 * 1032, 200) lane && U.ok ifma) = true)
    (k : ∀ F, Cuts.Lane (planes big) m 16 16 17 (lane.eval F) (· * ·)) : Performs env ifma label { a64 := false, guard := true, below := 24 } (planes big) m unit := by
  obtain ⟨U, h⟩ := h
  obtain ⟨e, ⟨f1, f2, f3, -, -, f6, rfl⟩, abi, ok, S⟩ := Formed.of h
  refine Strip.performs hl (l := [U]) e (by simp [ok, abi]) fun args t ht => ⟨U, .head _, ?_⟩
  have ht' : task (planes big).planes unit (fun _ => 0) args = some t := ht
  unfold task at ht'
  split at ht' <;> try (rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at ht'; done)
  rename_i d a b n period pace
  have ar : U.args ⟨d, a, b, n, period, pace⟩ = [d, a, b, n, period, pace] := by simp [Strip.args, f3]
  have c : pace < 2 ^ 64 ∧ (w = 8 → 0 < n ∧ n % 8 = 0) := by rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ht' <;> simp [ht'.1]
  refine ⟨_, ar.symm, serves (f := fun _ d a b => (el U.planes d 17, .mul (el U.planes a 16) (el U.planes b 16))) (junk := spills) S f1.symm ⟨by simp [f6], fun i h => ?_⟩ (by simp [f3]) (f2 ▸ c.2)
    (fun known => ?_) (ar ▸ ht) (fun _ _ _ _ => rfl) fun _ d a b ν x w h => k _ _ _ _ _ (el_cells x w a 16 ▸ h _ (.head _)) (el_cells x w b 16 ▸ h _ (.tail _ (.head _)))⟩
  · simp only [Strip.Spilt, f6] at h; simp only [spills, List.mem_range'_1]; omega
  · rw [ar, f1, f2, show (planes big).task = task (planes big).planes from rfl]
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [if_pos ⟨c.1, rfl⟩, (if_neg (by simp)).trans (if_pos ⟨c.1, rfl, c.2 rfl⟩)]

theorem summed {label add sub} (h0 : ∃ U : Strip, (U.formed ifma label (planes big).planes 4 1 0 false false (11 * 1032, 0) add && U.ok ifma) = true)
    (h1 : ∃ U : Strip, (U.formed ifma label (planes big).planes 4 1 (2 ^ 64 - 1) false false (11 * 1032, 0) sub && U.ok ifma) = true)
    (k0 : ∀ F, Cuts.Lane (planes big) m 18 16 17 (add.eval F) (· + ·)) (k1 : ∀ F, Cuts.Lane (planes big) m 18 16 17 (sub.eval F) (· - ·)) :
    Performs env ifma label { a64 := false } (planes big) m "sum" := by
  obtain ⟨U0, h0⟩ := h0; obtain ⟨U1, h1⟩ := h1
  have A := Formed.of h0; have B := Formed.of h1
  refine Strip.performs hl (l := [U0, U1]) A.label (by simp [A.ok, B.ok, A.abi, B.abi, Option.some.inj (B.label.symm.trans A.label)]) fun args t ht => ?_
  have ht' : task (planes big).planes "sum" (fun _ => 0) args = some t := ht
  unfold task at ht'
  split at ht' <;> try (simp at ht'; done)
  rename_i d a b n last
  have one {U lane} (F : Formed U label (planes big).planes 4 1 last false false (11 * 1032, 0) lane) (c : last = 0 ∨ last = 2 ^ 64 - 1)
      (k : ∀ F, Cuts.Lane (planes big) m 18 16 17 (lane.eval F) (if last = 0 then (· + ·) else (· - ·))) : ∃ g, [d, a, b, n, last] = U.args g ∧ U.Serves g (planes big) m "sum" t := by
    obtain ⟨-, ⟨f1, f2, f3, f4, f5, f6, rfl⟩, -, -, S⟩ := F
    have ar : U.args ⟨d, a, b, n, 1032, 0⟩ = [d, a, b, n, last] := by simp [Strip.args, f3, f4]
    refine ⟨_, ar.symm, serves (f := fun _ d a b => (el U.planes d 17, (if last = 0 then Elem.add else .sub) (el U.planes a 18) (el U.planes b 16))) (junk := []) S f1.symm
      ⟨by simp [f6], fun i h => by simp only [Strip.Spilt, f6] at h; omega⟩ (by simp [f5]) (by simp [f2]) (fun known => ?_) (ar ▸ ht) (fun _ _ _ _ => rfl) fun _ d a b ν x w h => ?_⟩
    · rw [ar, f1, f2, show (planes big).task = task (planes big).planes from rfl]
      simp only [task, c, and_self, if_true]
    · have := k (total U.lane)
      split at this <;> rename_i z <;> simp only [z, if_true, if_false] at h ⊢ <;> exact this _ _ _ _ (el_cells x w a 18 ▸ h _ (.head _)) (el_cells x w b 16 ▸ h _ (.tail _ (.head _)))
  have : last = 0 ∨ last = 2 ^ 64 - 1 := by by_contra z; simp only [z, and_false, if_false] at ht'; simp at ht'
  rcases this with rfl | rfl
  exacts [⟨U0, .head _, one A (.inl rfl) k0⟩, ⟨U1, .tail _ (.head _), one B (.inr rfl) k1⟩]

omit hl in
theorem latter_eval (F : Calls) {n} {a b : List W} (ha : a.length = n) (hb : b.length = n) : (Strip.latter n).eval F (a ++ b) = b := by
  refine List.ext_getElem (by simp [Fn.eval, Strip.latter, hb]) fun k _ hk => ?_
  have := (Strip.latter n).nodes_in F (a ++ b) (n + k) (by simp only [Strip.latter]; omega)
  simp only [Fn.eval, Strip.latter, List.map_map, List.getElem_map, List.getElem_range, Function.comp, Atom.eval] at this ⊢
  rw [this]; simp [← ha, List.getD_eq_getElem?_getD, List.getElem?_append_right, hk]

theorem moves {label} (h0 : ∃ U : Strip, (U.formed ifma label (planes big).planes 4 2 0 true false (11 * 1032, 0) (Strip.latter (planes big).planes) && U.ok ifma) = true)
    (h1 : ∃ U : Strip, (U.formed ifma label (planes big).planes 4 2 1 false false (11 * 1032, 0) (Strip.latter (planes big).planes) && U.ok ifma) = true) :
    Performs env ifma label { a64 := false } (planes big) m "move" := by
  obtain ⟨U0, h0⟩ := h0; obtain ⟨U1, h1⟩ := h1
  have A := Formed.of h0; have B := Formed.of h1
  refine Strip.performs hl (l := [U0, U1]) A.label (by simp [A.ok, B.ok, A.abi, B.abi, Option.some.inj (B.label.symm.trans A.label)]) fun args t ht => ?_
  have ht' : task (planes big).planes "move" (fun _ => 0) args = some t := ht
  unfold task at ht'
  split at ht' <;> try (simp at ht'; done)
  rename_i d b n step
  have one {U} (F : Formed U label (planes big).planes 4 2 step (step == 0) false (11 * 1032, 0) (Strip.latter (planes big).planes)) (c : step ≤ 1) :
      ∃ g, [d, b, n, step] = U.args g ∧ U.Serves g (planes big) m "move" t := by
    obtain ⟨-, ⟨f1, f2, f3, f4, f5, f6, f7⟩, -, -, S⟩ := F
    have ar : U.args ⟨d, d, b, n, if step = 0 then 1 else 1032, 0⟩ = [d, b, n, step] := by simp [Strip.args, f3, f4]
    refine ⟨_, ar.symm, serves (f := fun k d _ b => (el U.planes d (if k b / 16 = 1 then k b else 21), .lin [el U.planes b (if k b / 16 = 1 then k b else 21)] [])) (junk := []) S f1.symm
      ⟨by simp [f6], fun i h => by simp only [Strip.Spilt, f6] at h; omega⟩ (by simp [f5]) (by simp [f2]) (fun known => ?_) (ar ▸ ht) (fun _ _ _ _ => rfl) fun _ d a b ν x w h => ?_⟩
    · rw [ar, f1, f2, show (planes big).task = task (planes big).planes from rfl]
      simp only [task, c, and_self, if_true]
    · rw [f7, ← f1, latter_eval _ (by simp [Strip.elem]) (by simp [Strip.elem])]
      have := h _ (.head _)
      rw [el_cells] at this
      simpa [Elem.value, el, inPlanes] using this
  have : step ≤ 1 := by by_contra z; simp [z] at ht'
  obtain rfl | rfl : step = 0 ∨ step = 1 := by omega
  exacts [⟨U0, .head _, one A this⟩, ⟨U1, .tail _ (.head _), one B this⟩]

omit hl in
/-- The task does not depend on the pace. -/
theorem paced {u k l x} (hu : u ∈ (planes big).paced) (hx : x < 2 ^ 64) : (planes big).task u k (l ++ [x]) = (planes big).task u k (l ++ [0]) := by
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
  replace hx : x < 18446744073709551616 := hx
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => rcases hu with rfl | rfl | rfl | rfl <;> simp [task, hx, hx.not_ge]
  | _ :: _ :: _ :: _ :: _ :: _ :: l => cases l <;> rfl

/-- STATUS: mul384, as Go linked it, does its task in constant time. -/
theorem mul384_ok : Performs env ifma "Lgo_mul384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "mul" := product hl (.inl ⟨rfl, rfl⟩) Runs.mul384 Cuts.lane_mul384
/-- STATUS: wide384, as Go linked it, does its task in constant time. -/
theorem wide384_ok : Performs env ifma "Lgo_wide384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "wide" := product hl (.inr ⟨rfl, rfl⟩) Runs.wide384 Cuts.lane_wide384
/-- STATUS: sum384, as Go linked it, does its task in constant time. -/
theorem sum384_ok : Performs env ifma "Lgo_sum384" { a64 := false } (planes false) params384.p "sum" := summed hl Runs.add384 Runs.sub384 Cuts.lane_add384 Cuts.lane_sub384
/-- STATUS: move384, as Go linked it, does its task in constant time. -/
theorem move384_ok : Performs env ifma "Lgo_move384" { a64 := false } (planes false) params384.p "move" := moves hl Runs.spread384 Runs.move384
/-- STATUS: mul521, as Go linked it, does its task in constant time. -/
theorem mul521_ok : Performs env ifma "Lgo_mul521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "mul" := product hl (.inl ⟨rfl, rfl⟩) Runs.mul521 Cuts.lane_mul521
/-- STATUS: wide521, as Go linked it, does its task in constant time. -/
theorem wide521_ok : Performs env ifma "Lgo_wide521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "wide" := product hl (.inr ⟨rfl, rfl⟩) Runs.wide521 Cuts.lane_wide521
/-- STATUS: sum521, as Go linked it, does its task in constant time. -/
theorem sum521_ok : Performs env ifma "Lgo_sum521" { a64 := false } (planes true) params521.p "sum" := summed hl Runs.add521 Runs.sub521 Cuts.lane_add521 Cuts.lane_sub521
/-- STATUS: move521, as Go linked it, does its task in constant time. -/
theorem move521_ok : Performs env ifma "Lgo_move521" { a64 := false } (planes true) params521.p "move" := moves hl Runs.spread521 Runs.move521

end NistP.GoSmall.Asm
