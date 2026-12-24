import NistP.GoSmall.Seam.Units.Core
import NistP.GoSmall.Seam.Met
import NistP.GoSmall.Trace.Link.Sizes
import NistP.GoSmall.Asm.Space
/-! # scanThree runs on memory -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link

theorem cell_word (β rs m b k) : CellIs β rs m b k (Asm.word m (β b) k) := fun _ _ j hj _ => by
  have := Abi.word_byte m (β b + .ofNat 64 (8 * k)) 8 0 j hj (by omega)
  rw [Asm.word, ← this, addr, BitVec.add_assoc, ← BitVec.ofNat_add]; simp
theorem word_cell {β rs m b k w r} (h : CellIs β rs m b k w) (hr : r ∈ rs) (e : r.base = b) (lo : r.lo ≤ 8 * k) (hi : 8 * k + 8 ≤ r.hi) : Asm.word m (β b) k = w := by
  have a := fun j hj => (h r hr j hj ⟨e, by omega, by omega⟩).symm.trans (cell_word β rs m b k r hr j hj ⟨e, by omega, by omega⟩)
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := congrArg (·.toNat.testBit (i % 8)) (a (i / 8) (by omega))
  simp only [Abi.byteOf_one _ _ (show i / 8 < 8 by omega), show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show i % 8 < 8 by omega, show 8 * (i / 8) + i % 8 = i by omega] at this
  simpa [BitVec.getLsbD] using this.symm

def zs (l : ℕ) : List ℕ := (List.range 4).flatMap fun j => List.range' (j * l) 3
def ts (l g : ℕ) : List ℕ := (List.range g).flatMap fun j => List.range' (j * 4 * l) 12
theorem mem_zs {l i} : i ∈ zs l ↔ ∃ j < 4, j * l ≤ i ∧ i < j * l + 3 := by simp [zs]

/-- The contract, for addresses. -/
theorem three_run {e p entry g l R} {σ : Isa.Core.State} (u) (M : Asm.Meets e p (Asm.threeCall p.data.length entry g l) R) {w τ δ : ℕ} (rip : σ.rip = e.sym (.code entry))
    (given : (List.range 5).map (fun i => Asm.word σ.mem (σ.reg A64.spLoc) (i + 1)) = [.ofNat 64 w, .ofNat 64 τ, .ofNat 64 l, .ofNat 64 g, .ofNat 64 δ])
    (sp : (σ.reg A64.spLoc).toNat % 16 = 0 ∧ (σ.reg A64.spLoc).toNat + 48 ≤ 2 ^ 64) (c : Asm.Constants e p σ.mem [(.ofNat 64 w, 8 * (3 * l + 3))])
    (bw : w + 8 * (3 * l + 3) < 2 ^ 64) (bt : ∀ j < g, τ + 8 * (j * 4 * l + 12) < 2 ^ 64) (t0 : τ < 2 ^ 64) (bd : δ + 8 < 2 ^ 64)
    (as : w + 8 * (3 * l + 3) ≤ (σ.reg A64.spLoc).toNat ∨ (σ.reg A64.spLoc).toNat + 48 ≤ w)
    (at' : ∀ i < 4, ∀ j < g, w + 8 * (i * l + 3) ≤ τ + 8 * (j * 4 * l) ∨ τ + 8 * (j * 4 * l + 12) ≤ w + 8 * (i * l)) (ad : ∀ i < 4, w + 8 * (i * l + 3) ≤ δ ∨ δ + 8 ≤ w + 8 * (i * l)) :
    ∃ n σ' ev y, Isa.Core.run e n u σ = some (σ', ev) ∧
      (∀ x ∈ ev, x.size = 0 ∨ Asm.ReadsConstants e p x ∨ Asm.Within (.ofNat 64 w) (8 * (3 * l + 3)) x ∨ x.isStore = false ∧
        (Asm.Within (σ.reg A64.spLoc) 48 x ∨ (∃ j < g, Asm.Within (.ofNat 64 τ) (8 * (j * 4 * l + 12)) x) ∨ Asm.Within (.ofNat 64 δ) 8 x)) ∧ (σ'.rip = σ.reg (A64.xLoc 30) ∧ ∀ l ∈ [A64.spLoc, A64.xLoc 18, A64.xLoc 28, A64.xLoc 29, A64.fpcrLoc, A64.ditLoc], σ'.reg l = σ.reg l) ∧
      R ((zs l).map (Asm.word σ.mem (.ofNat 64 w)) ++ (ts l g).map (Asm.word σ.mem (.ofNat 64 τ)) ++ [Asm.word σ.mem (.ofNat 64 δ) 0] ++ [σ.reg (A64.xLoc 30)]) y ∧
      (∀ i c, (zs l)[i]? = some c → Asm.word σ'.mem (.ofNat 64 w) c = y.getD i 0) ∧ ∀ x, σ'.mem x = σ.mem x ∨ ∃ c ∈ zs l, Asm.Among (.ofNat 64 (w + 8 * c)) 8 x := by
  obtain ⟨f, ⟨T, V⟩, r⟩ := M
  generalize hn : p.data.length = nD at V
  let β (b : ℕ) : W := if b < nD then e.sym (.data b) else if b = nD then σ.reg A64.spLoc else if b = nD + 1 then .ofNat 64 w else if b = nD + 2 then .ofNat 64 τ else .ofNat 64 δ
  have β0 : β nD = σ.reg A64.spLoc := by simp [β]
  have β1 : β (nD + 1) = .ofNat 64 w := by simp [β]
  have β2 : β (nD + 2) = .ofNat 64 τ := by simp [β]
  have β5 : β (nD + 5) = .ofNat 64 δ := by simp [β]
  let ins : List Place := (zs l).map (.cell (nD + 1)) ++ (ts l g).map (.cell (nD + 2)) ++ [.cell (nD + 5) 0] ++ [.reg (A64.xLoc 30)]
  let val : Place → W := fun | .cell b k => Asm.word σ.mem (β b) k | .reg l => σ.reg l
  have regions : (Asm.threeCall nD entry g l).regions = ⟨nD, 0, 48, false⟩ :: ((List.range 4).map (fun j => ⟨nD + 1, 8 * (j * l), 8 * (j * l + 3), true⟩) ++
      (List.range g).map (fun j => ⟨nD + 2, 8 * (j * 4 * l), 8 * (j * 4 * l + 12), false⟩) ++ [⟨nD + 5, 0, 8, false⟩]) := by
    simp [Asm.threeCall, Asm.leaf, List.zipIdx, Function.comp_def, Nat.add_assoc]
  have pre : (Asm.threeCall nD entry g l).pre = [(.reg A64.spLoc, .ptr nD 0), (.cell nD 1, .ptr (nD + 1) 0), (.cell nD 2, .ptr (nD + 2) 0), (.cell nD 3, .c (.ofNat 64 l)), (.cell nD 4, .c (.ofNat 64 g)),
      (.cell nD 5, .ptr (nD + 5) 0)] ++ ins.zipIdx.map fun x => (x.1, .inp x.2) := by
    simp [Asm.threeCall, Asm.leaf, List.zipIdx, ins, zs, ts, List.map_flatMap, List.flatMap_map, Nat.add_assoc]
  have post : ∃ rest : List (Place × Val), ((∀ x ∈ rest, ∃ l, x.1 = .reg l) ∧ (.reg A64.spLoc, .ptr nD 0) ∈ rest ∧ ∀ l ∈ [A64.xLoc 18, A64.xLoc 28, A64.xLoc 29, A64.fpcrLoc, A64.ditLoc], Place.reg l ∉ rest.map (·.1)) ∧ (Asm.threeCall nD entry g l).post = ((zs l).map (Place.cell (nD + 1))).zipIdx.map (fun x => (x.1, Val.out x.2)) ++ rest := by
    let others := (List.range Isa.Core.Loc.count).filter (! [A64.spLoc, A64.xLoc 18, A64.xLoc 28, A64.xLoc 29, A64.xLoc 30, A64.fpcrLoc, A64.ditLoc].contains ·)
    refine ⟨(.reg A64.spLoc, .ptr nD 0) :: (.reg (A64.xLoc 30), .inp (ins.length - 1)) :: others.map fun l => (.reg l, .any), ⟨?_, .head _, ?_⟩, ?_⟩
    · simp only [List.forall_mem_cons, List.forall_mem_map]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩
    · simp only [List.map_cons, List.map_map, Function.comp_def, others]; decide +kernel
    · simp [Asm.threeCall, Asm.leaf, Asm.regs, List.zipIdx, ins, zs, ts, others, List.map_flatMap, List.flatMap_map, Nat.add_assoc]
  have exit : (Asm.threeCall nD entry g l).exit = .inp (ins.length - 1) := by
    simp [Asm.threeCall, Asm.leaf, List.zipIdx, ins, zs, ts, List.map_flatMap, List.flatMap_map, Nat.add_assoc]
  have data : ∀ (ds : List Isa.Core.Data) (j : ℕ), ∀ r ∈ dataRegions j ds, ∃ d, j ≤ r.base ∧ ds[r.base - j]? = some d ∧ r = ⟨r.base, 0, d.size, false⟩ := fun ds => by
    induction ds with
    | nil => exact fun _ _ h => nomatch h
    | cons d ds ih =>
      intro j r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨d, le_rfl, by simp, rfl⟩
      · obtain ⟨d', a, b, c⟩ := ih _ r hr
        exact ⟨d', by omega, by rw [show r.base - j = r.base - (j + 1) + 1 by omega]; exact b, c⟩
  have βd {j d} (h : p.data[j]? = some d) : β j = e.sym (.data j) := if_pos (hn ▸ (List.getElem?_eq_some_iff.1 h).1)
  have wn : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have τn : (BitVec.ofNat 64 τ).toNat = τ := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have δn : (BitVec.ofNat 64 δ).toNat = δ := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have each : ∀ r ∈ (Asm.threeCall nD entry g l).all p, (∃ j d, p.data[j]? = some d ∧ r = ⟨j, 0, d.size, false⟩) ∨ r = ⟨nD, 0, 48, false⟩ ∨ (∃ j < 4, r = ⟨nD + 1, 8 * (j * l), 8 * (j * l + 3), true⟩) ∨
      (∃ j < g, r = ⟨nD + 2, 8 * (j * 4 * l), 8 * (j * 4 * l + 12), false⟩) ∨ r = ⟨nD + 5, 0, 8, false⟩ := fun r hr => by
    rw [Contract.all, regions] at hr
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
    rcases hr with hr | rfl | (⟨j, a, rfl⟩ | ⟨j, a, rfl⟩) | rfl
    · obtain ⟨d, -, a, b⟩ := data _ _ r hr; exact .inl ⟨_, d, a, b⟩
    exacts [.inr (.inl rfl), .inr (.inr (.inl ⟨j, a, rfl⟩)), .inr (.inr (.inr (.inl ⟨j, a, rfl⟩))), .inr (.inr (.inr (.inr rfl)))]
  have up {j} (hj : j < 4) : j * l ≤ 3 * l := Nat.mul_le_mul_right _ (by omega)
  have lay : Layout e p (Asm.threeCall nD entry g l) β := by
    refine ⟨fun j d h => ⟨βd h, βd h ▸ (c j d h).1⟩, fun r hr => ?_, fun a ha => ?_, fun r hr r' hr' wr ne => ?_⟩
    · rcases each r hr with ⟨j, d, h, rfl⟩ | rfl | ⟨j, a, rfl⟩ | ⟨j, a, rfl⟩ | rfl <;> simp only [β0, β1, β2, β5, wn, τn, δn]
      · rw [βd h]; exact (c j d h).2.1
      · omega
      · have := up a; omega
      · have := bt j a; omega
      · omega
    · cases List.mem_singleton.1 ha; exact β0 ▸ sp.1
    · rcases each r hr with ⟨j, d, h, rfl⟩ | rfl | ⟨i, a, rfl⟩ | ⟨j, a, rfl⟩ | rfl <;> try cases wr
      have := up a
      rcases each r' hr' with ⟨j, d, h, rfl⟩ | rfl | ⟨j, b, rfl⟩ | ⟨j, b, rfl⟩ | rfl <;> simp only [β0, β1, β2, β5, wn, τn, δn]
      · have := (c j d h).2.2.2 _ (.head _); rw [βd h]; simp only [Asm.Apart, wn] at this; omega
      · omega
      · exact absurd rfl ne
      · have := at' i a j b; omega
      · have := ad i a; omega
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.cons.injEq, and_true, Nat.reduceAdd] at given
  obtain ⟨n, σ', run, P, safe⟩ := V β (ins.map val) σ u lay ⟨rip, fun j d h o ho => by rw [addr, βd h]; exact (c j d h).2.2.1 o ho, fun x hx => by
    rw [pre, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by simp [β0] : σ.reg A64.spLoc = β nD + 0)
      all_goals refine ⟨_, ?_, cell_word _ _ _ _ _⟩; simp [Val.Is, β0, β1, β2, β5, given]
    · obtain ⟨⟨q, i⟩, hq, rfl⟩ := List.mem_map.1 hx
      have v : (ins.map val).getD i 0 = val q := by simp [List.getD_eq_getElem?_getD, List.mem_zipIdx_iff_getElem?.1 hq]
      cases q
      exacts [v.symm, ⟨_, v.symm, cell_word _ _ _ _ _⟩]⟩ trivial
  obtain ⟨rest, ⟨regs, hs, kept⟩, post⟩ := post
  refine ⟨n, σ', _, f (ins.map val), run, fun x hx => ?_, ⟨?_, List.forall_mem_cons.2 ⟨?_, fun l hl => P.regs l fun v m => ?_⟩⟩, ?_, fun i c hc => ?_, fun x => (P.mem x).imp_right ?_⟩
  · rcases safe x hx with z | ⟨r, hr, o, -, hi, ad, st⟩
    · exact .inl z
    have ld (w : r.w = false) : x.isStore = false := by cases q : x.isStore; rfl; rw [st q] at w; cases w
    rcases each r hr with ⟨j, d, h, rfl⟩ | rfl | ⟨j, a, rfl⟩ | ⟨j, a, rfl⟩ | rfl <;> simp only [addr, β0, β1, β2, β5] at ad
    · exact .inr (.inl ⟨ld rfl, j, d, h, o, hi, βd h ▸ ad⟩)
    · exact .inr (.inr (.inr ⟨ld rfl, .inl ⟨o, hi, ad⟩⟩))
    · exact .inr (.inr (.inl ⟨o, by have := up a; dsimp only at hi; omega, ad⟩))
    · exact .inr (.inr (.inr ⟨ld rfl, .inr (.inl ⟨j, a, o, hi, ad⟩)⟩))
    · exact .inr (.inr (.inr ⟨ld rfl, .inr (.inr ⟨o, hi, ad⟩)⟩))
  · have := P.rip
    rw [exit] at this
    refine this.trans ?_
    simp [ins, List.getD_eq_getElem?_getD, val]
  · have : σ'.reg A64.spLoc = β nD + 0 := P.places (.reg A64.spLoc, .ptr nD 0) (post ▸ List.mem_append_right _ hs)
    simpa [β0] using this
  · rw [post, List.mem_append] at m
    rcases m with m | m
    · obtain ⟨⟨y, i⟩, hy, ey⟩ := List.mem_map.1 m
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hy)
      cases ey
    · exact kept l hl (List.mem_map.2 ⟨_, m, rfl⟩)
  · have := r (ins.map val)
    simpa [ins, val, β1, β2, β5, Function.comp_def] using this
  · obtain ⟨v, a, b⟩ := P.places (.cell (nD + 1) c, .out i) (post ▸ List.mem_append_left _ (List.mem_map.2 ⟨(_, i), List.mem_zipIdx_iff_getElem?.2 (by simp [hc]), rfl⟩))
    obtain ⟨j, hj, x, y⟩ := mem_zs.1 (List.mem_of_getElem? hc)
    rw [← β1, word_cell b (r := ⟨nD + 1, 8 * (j * l), 8 * (j * l + 3), true⟩) (List.mem_append_right _ (by rw [regions]; exact .tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))) rfl (by dsimp only; omega) (by dsimp only; omega)]
    exact a
  · rintro ⟨q, -, -, o, -, rfl, v, m⟩
    rw [post, List.mem_append] at m
    rcases m with m | m
    · obtain ⟨⟨y, i⟩, hy, ey⟩ := List.mem_map.1 m
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hy)
      simp only [Prod.mk.injEq, Place.cell.injEq] at ey
      refine ⟨c, hc, o % 8, by omega, ?_⟩
      rw [addr, ← ey.1.1, β1, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
    · obtain ⟨_, x⟩ := regs _ m; cases x

variable {F : Forms} {C : Curve} {h : Pair C F}

theorem three_form {lanes k P g} (e : plan C.toParams F lanes sizes k = some P) (r : P.rel = .three g) : ∃ z t off len l a b c d f, lanes = false ∧
    k = ⟨"scanThree", [.cell z, .tab t off len, .int (.ofNat l), .int (.ofNat g), .items 4, a, b, c, d], f, 0⟩ ∧ g ∈ [1, 2, 4, 8, 16, 32, 64] ∧ [a, b, c, d].all Link.small ∧
    P = ⟨.three g, .cells ((List.range 4).map fun j => Link.span (z + l * j) 3).flatten :: (List.range g).map (fun j => .table t (off + 4 * l * j) 12) ++ [.halves [a, b, c, d]],
      (List.range 4).map fun j => Link.span (z + l * j) 3, 0, []⟩ := by
  obtain ⟨name, args, f, n⟩ := k
  unfold plan at e
  dsimp only at e
  split at e
  · simp only [vector] at e
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases r) | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases r)
  · repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases r; done) | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases r) | skip
    rename_i c
    obtain ⟨rfl, rfl, c, d, x⟩ := c
    cases e; cases r
    exact ⟨_, _, _, _, _, _, _, _, _, _, by simpa using x, rfl, c, d, rfl⟩

theorem three_facts {R Q sh known x ι ν} {s : St (impl h false)} {z t off len l g a b c d f}
    (e : F.act known ⟨"scanThree", [.cell z, .tab t off len, .int (.ofNat l), .int (.ofNat g), .items 4, a, b, c, d], f, 0⟩ = some x)
    (B : Before (impl h false) (ideal C R Q sh) ⟨"scanThree", [.cell z, .tab t off len, .int (.ofNat l), .int (.ofNat g), .items 4, a, b, c, d], f, 0⟩ x ι ν s) :
    l ∈ [6, 9] ∧ (s.env t).asTable.length = 2 * (4 * l * g) ∧ ∀ j < g, off + 4 * l * j + 12 ≤ 2 * (4 * l * g) := by
  obtain ⟨k, hk⟩ : ∃ k, off % (4 * l * g) / 4 = k := ⟨_, rfl⟩
  obtain ⟨nm, hn⟩ : ∃ y, (if off < 4 * l * g then "three.x" else "three.y") = y := ⟨_, rfl⟩
  let lane (x : Trace.Arg × ℕ) : Src × Elem := if k + 3 < l then (⟨[z - k + l * x.2 + k, z - k + l * x.2 + k + 1, z - k + l * x.2 + k + 2], 48 + k⟩, .cast nm [.tab t 0 0, x.1])
    else (F.flat (z - k + l * x.2) 33, .join ((List.range (k / 3)).map fun j => ⟨[z - k + l * x.2 + 3 * j, z - k + l * x.2 + 3 * j + 1, z - k + l * x.2 + 3 * j + 2], 48 + 3 * j⟩) nm [.tab t 0 0, x.1])
  have : (l = F.words ∧ g ≤ 64 ∧ off < 2 * (4 * l * g) ∧ off % (4 * l * g) = 4 * k ∧ k % 3 = 0 ∧ k + 3 ≤ l ∧ k ≤ z) ∧
      x = { lanes := [a, b, c, d].zipIdx.map lane, needs := [("length", [.tab t 0 0, .int (2 * (4 * l * g) : ℕ)])] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> rw [hk, hn] at e <;> exact ⟨⟨e.1.1, e.1.2.2⟩, e.2.symm⟩
  obtain ⟨⟨w, -, o2, o4, -, kl, -⟩, rfl⟩ := this
  have hl : (ι t)[1]? = some (2 * (4 * l * g)) := B.needs _ List.mem_cons_self
  have mj : lane (a, 0) ∈ [a, b, c, d].zipIdx.map lane := .head _
  have p : asks C Q sh nm [ι t, a.ideal ι] := by
    by_cases c : k + 3 < l
    · rw [show lane (a, 0) = _ from if_pos c] at mj; exact B.lanes _ _ _ (.inl mj)
    · rw [show lane (a, 0) = _ from if_neg c] at mj; exact B.lanes _ _ _ (.inr (.inr ⟨_, mj⟩))
  obtain ⟨n, e⟩ := look_known (by split at hn <;> simp [← hn]) p
  rw [e] at p
  have p : (ι t).head? = some 1 ∧ 3 + 2 * (n % 2 ^ 15 / 2) < (ι t).length := by split at hn <;> subst hn <;> exact p
  refine ⟨by rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> simp [w, forms384, forms521], (is_table (j := 0) (B.data t (.inr ⟨off, len, by simp⟩)) p.1 le_rfl (by omega) hl).1, fun j hj => ?_⟩
  have : 4 * l * (j + 1) ≤ 4 * l * g := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at this
  by_cases y : off < 4 * l * g
  · rw [Nat.mod_eq_of_lt y] at o4; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at o4; omega

def threeGiven (z t off l g : ℕ) (ds : List Trace.Arg) : List Given :=
  [{ content := .cells [(0, z, 3 * l + 3)], size := some (8 * (3 * l + 3)) }, { content := .table t, off := 8 * off }, { content := .word 64 (.int l) }, { content := .word 64 (.int g) },
    { content := .items ds, unit := 2, size := some 8 }]

theorem three_bind {z t off len l g a b c d f} (sm : [a, b, c, d].all Link.small) : bind F.name A64.package A64.«scanThree» none { written := [], result := "" }
    ⟨"scanThree", [.cell z, .tab t off len, .int (.ofNat l), .int (.ofNat g), .items 4, a, b, c, d], f, 0⟩ = some (threeGiven z t off l g [a, b, c, d], none) := by
  refine bind_unit rfl rfl rfl rfl rfl rfl rfl rfl (Eq.trans (b := some ({ content := .cells [(0, min z z, max 0 (z + (3 * l + 3)) - min z z)], size := some (8 * (max 0 (z + (3 * l + 3)) - min z z)), off := 8 * (z - min z z) } ::
    (threeGiven z t off l g [a, b, c, d]).tail)) ?_ (by simp [threeGiven]))
  have ok (x) (hx : Link.small x) : (∃ i, x = .int i) ∨ (∃ i, x = .const i) ∨ ∃ i, x = .dat i := by cases x <;> simp_all [Link.small]
  simp only [List.all_cons, Bool.and_eq_true] at sm
  rcases ok _ sm.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases ok _ sm.2.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases ok _ sm.2.2.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases ok _ sm.2.2.2.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem three_prim (h : Pair C F) : F.prims.lookup "scanThree" = some { written := [], result := "" } := by
  rcases h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> rfl

theorem readNat_add (m : Isa.Core.Mem) : ∀ (i j a : ℕ), m.readNat (.ofNat 64 a) (i + j) = m.readNat (.ofNat 64 a) i + 256 ^ i * m.readNat (.ofNat 64 (a + i)) j
  | 0, j, a => by simp [Isa.Core.Mem.readNat]
  | i + 1, j, a => by
    have := readNat_add m i j (a + 1)
    rw [BitVec.ofNat_add] at this
    rw [Nat.add_right_comm, Isa.Core.Mem.readNat, Isa.Core.Mem.readNat, show (1 : W) = .ofNat 64 1 from rfl, this, show a + 1 + i = a + (i + 1) by omega]; ring

theorem word_pack {m : Isa.Core.Mem} {δ : At} {a b c d} (L : Lies (seen m) δ 2 [a, b, c, d]) : [Asm.word m (.ofNat 64 δ.2) 0] = pack [a, b, c, d] := by
  have x0 := (L.read (i := 0) rfl (by omega)).2.2; have x1 := (L.read (i := 1) rfl (by omega)).2.2
  have x2 := (L.read (i := 2) rfl (by omega)).2.2; have x3 := (L.read (i := 3) rfl (by omega)).2.2
  rw [word_nat, readNat_add m 2 6, readNat_add m 2 4, readNat_add m 2 2]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *
  rw [x0, x1, x2, x3]; rfl

theorem holds_cut {g x r y y'} (l : x.length = 12 + 12 * g + 1) (H : (Asm.threeLook g).Holds (x ++ [r]) y) (e : ∀ i < 12, y'.getD i 0 = y.getD i 0) : (Asm.threeLook g).Holds x y' := fun j hj => by
  have cut {i} (hi : i < x.length) : (x ++ [r]).getD i 0 = x.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have := H j hj
  simp only [Asm.Look.digit, Asm.threeLook] at this hj ⊢
  rw [cut (by omega)] at this
  intro lt k hk
  rw [e _ (by omega), this lt k hk, cut (by omega)]

theorem crosses_three {lanes} {h : Pair C F} {b k P g} (e : plan C.toParams F lanes sizes k = some P) (r : P.rel = .three g) (tk : tidy true k) : Crosses h lanes (arm64 b) k P := by
  obtain ⟨z, t, off, len, l, d0, d1, d2, d3, f, rfl, rfl, gs, sm, rfl⟩ := three_form e r
  have bd := three_bind (F := F) (z := z) (t := t) (off := off) (len := len) (l := l) (g := g) (f := f) sm
  refine ⟨fun _ => ⟨A64.package, A64.«scanThree», none, [], [], Asm.armv8⟩, fun s => executes_met fun _ _ p gs' r' hp hb sz => ?_, fun R Q sh known x ι ν s Φ act B X _ => ?_⟩
  · cases (three_prim h).symm.trans hp; cases bd.symm.trans hb
    have v := tidy_small tk
    simp only [vast, List.any_cons, Bool.or_eq_true, Nat.ble_eq, not_or, not_le] at v
    obtain ⟨base, pl⟩ := placed_flat (gs := threeGiven z t off l g [d0, d1, d2, d3]) (N := z + (3 * l + 3)) (by simp [threeGiven])
      (by simp only [threeGiven, List.forall_mem_cons]; exact ⟨fun _ _ => ⟨z, Given.flat_one rfl rfl le_rfl⟩, by simp [Given.data, Given.pointer]⟩)
    by_cases room : ∀ q ∈ threeGiven z t off l g [d0, d1, d2, d3], q.pointer → q.bytes s.env ≤ 2 ^ 40
    · obtain ⟨o, ho⟩ := code_met (T := arm64 b) (k := ⟨"scanThree", [.cell z, .tab t off len, .int (.ofNat l), .int (.ofNat g), .items 4, d0, d1, d2, d3], f, 0⟩) (s := s)
        (e := ⟨A64.package, A64.«scanThree», none, [], [], Asm.armv8⟩) pl ⟨by omega, by simp [threeGiven]⟩ (texts_sane true b _ (.head _)) (by decide +kernel) sz room (fun _ _ c => by cases c)
      exact ⟨o, fun Φ q => (if_pos rfl).mpr fun _ _ => ho Φ q⟩
    · exact ⟨none, fun Φ q => (if_pos rfl).mpr fun _ c => absurd c room⟩
  obtain ⟨l69, tl, fit⟩ := three_facts act B
  have g64 : g ≤ 64 ∧ 0 < g := by simp only [List.mem_cons, List.not_mem_nil, or_false] at gs; omega
  have l9 : l ≤ 9 ∧ 6 ≤ l := by simp only [List.mem_cons, List.not_mem_nil, or_false] at l69; omega
  have big : 4 * l * g ≤ 36 * 64 := Nat.mul_le_mul (by omega) g64.1
  have tb : Given.bytes s.env { content := .table t, off := 8 * off } = 8 * (2 * (4 * l * g)) := by simp [Given.bytes, Given.elements, tl]
  obtain ⟨env, u, σ, L, pace, A, E, -, -, out⟩ := (if_pos rfl).mp (X (.tail _ (.head _)) (show A64.«scanThree» ∈ A64.package.funcs by simp [A64.package]) _ _ _ (three_prim h) bd
    (by simp [threeGiven, Given.bytes, Given.elements, Given.data, Given.pointer, Given.length])) (.head _) (by
      simp only [threeGiven, List.forall_mem_cons]
      exact ⟨fun _ => by simp [Given.bytes]; omega, fun _ => tb ▸ by omega, nofun, nofun, fun _ => by simp [Given.bytes], nofun⟩)
  obtain ⟨entry, at', M⟩ := Tie.scanThree E.loaded C.toParams F
  obtain ⟨n, h1, rip⟩ := E.rip
  cases at'.symm.trans ((congrArg (Asm.armv8.labels.lookup ·) (show "Lgo_scanthree" = "Lgo_" ++ "scanThree".toLower by decide +kernel)).trans h1)
  obtain ⟨r1, r2, r3, r4, -, r6⟩ := E.stack
  have ow := r4 (L.object 0) _ (.inr ⟨0, _, rfl, by simp [Given.runs], rfl, rfl⟩)
  have ot := r4 (L.object 1) _ (.inl (.inr ⟨1, _, rfl, rfl, rfl, rfl⟩))
  have od := r4 (L.object 4) _ (.inl (.inr ⟨4, _, rfl, rfl, rfl, rfl⟩))
  have cw := r6 (L.object 0) _ ⟨0, _, rfl, by simp [Given.runs], rfl, rfl⟩
  have ⟨top, run⟩ := A.runs 0 _ rfl (0, z, 3 * l + 3) (.head _)
  have rt := A.read 1 _ rfl rfl _ (.head _) (0, z, 3 * l + 3) (.head _)
  have rd := A.read 4 _ rfl rfl _ (.head _) (0, z, 3 * l + 3) (.head _)
  have R1 := r1
  have TB := tb
  have len5 : (stacked (Function.update s.env 999 (.num pace)) (threeGiven z t off l g [d0, d1, d2, d3]) L).length = 5 := rfl
  have given := E.given
  have dt := A.data 1 _ rfl
  have dd := word_pack (A.data 4 _ rfl)
  rw [tb] at ot rt
  simp only [arm64, if_true, len5, Apart, room, Given.bytes, Option.getD_some] at r1 r2 r3 ow ot od cw rt rd given top run
  have cell {c} (hc : c < 3 * l + 3) : (L.cell (z + c)).1 = 0 ∧ (L.cell (z + c)).2 = (L.object 0).2 + 8 * c := by rw [run c hc]; exact ⟨ow.1, by simp [At.plus]⟩
  have up {i} (hi : i < 4) : i * l ≤ 3 * l := Nat.mul_le_mul_right _ (by omega)
  have same (j) : j * 4 * l = 4 * l * j := by ring
  obtain ⟨n, σ', ev, y, ran, tc, back, H, outs, frame⟩ := three_run u (M g gs l l69) (w := (L.object 0).2) (τ := (L.object 1).2 + 8 * off) (δ := (L.object 4).2) rip
    (given.trans (by simp [stacked, threeGiven, Given.pointer, Given.length, Given.word, List.zipIdx]; constructor <;> (refine BitVec.eq_of_toNat_eq ?_; simp only [BitVec.toNat_ofNat]; omega))) ⟨r3, r2⟩ cw (by omega) (fun j hj => by have := fit j hj; have := same j; omega)
    (by have := fit 0 g64.2; omega) (by omega) (by omega)
    (fun i hi j hj => by
      have := fit j hj; have := same j; have := up hi
      have a := rt (i * l) (by omega); have b := rt (i * l + 1) (by omega); have c := rt (i * l + 2) (by omega)
      rw [(cell (by omega)).1, (cell (by omega)).2] at a b c; omega)
    (fun i hi => by
      have := up hi
      have a := rd (i * l) (by omega); have b := rd (i * l + 1) (by omega); have c := rd (i * l + 2) (by omega)
      rw [(cell (by omega)).1, (cell (by omega)).2] at a b c; omega)
  have low {c} (hc : c ∈ zs l) : c < 3 * l + 3 := by obtain ⟨j, hj, -, y⟩ := mem_zs.1 hc; have := up hj; omega
  have flat : ((List.range 4).map fun j => Link.span (z + l * j) 3).flatten = (zs l).map (z + ·) := by
    simp [zs, Link.span, List.range_succ, List.range', Nat.add_assoc, Nat.mul_comm l]
  refine ⟨_, [], out σ' ⟨⟨n, ev, ran, fun x hx => ?_⟩, back, fun x => (frame x).imp_right fun q => .inl ?_⟩, ?_, fun a _ ha => ?_, rfl, nofun, fun i _ => congrFun (after_env (by simp [threeGiven]) _) i⟩
  · rcases tc x hx with y | y | y | ⟨ld, y | ⟨j, hj, y⟩ | y⟩
    · exact .inl y
    · exact .inr (.inl y)
    · exact .inr (.inr (.inr ⟨_, _, .inl ⟨0, _, rfl, by simp [Given.runs], rfl, rfl⟩, y⟩))
    · exact .inr (.inr (.inl (by rw [ld, len5]; exact within_low (b := 0) (by omega) R1 (by simpa [arm64] using y) (by simp))))
    · exact .inr (.inr (.inr ⟨_, _, .inr ⟨ld, 1, _, rfl, rfl, rfl, rfl⟩, within_mono (BitVec.ofNat_add .. ▸ y) (by have := fit j hj; have := same j; rw [TB]; omega)⟩))
    · exact .inr (.inr (.inr ⟨_, _, .inr ⟨ld, 4, _, rfl, rfl, rfl, rfl⟩, within_mono (i := 0) (by simpa using y) (by simp [Given.bytes])⟩))
  · obtain ⟨c, hc, m⟩ := q
    have := low hc
    have := among_nat (by omega) m
    exact ⟨0, _, rfl, .inl ⟨(0, z, 3 * l + 3), .head _, x.toNat - (L.object 0).2, by dsimp only; omega, Prod.ext ow.1.symm (by simp only [At.plus]; omega)⟩⟩
  · show (Asm.threeLook g).Holds (List.flatten _) (List.flatten _)
    have tab : (ts l g).map (Asm.word σ.mem (.ofNat 64 ((L.object 1).2 + 8 * off))) = (((List.range g).map fun j => In.table t (off + 4 * l * j) 12).map (·.read s.mem s.env)).flatten := by
      rw [ts, List.map_flatMap, List.map_map, List.flatMap_def]
      refine congrArg _ (List.map_congr_left fun j hj => ?_)
      have := fit j (List.mem_range.1 hj); have := same j
      refine List.ext_getElem (by simp [In.read, tl]; omega) fun i h1 h2 => ?_
      have lt : off + 4 * l * j + i < (s.env t).asTable.length := by simp at h1; omega
      have := dt.word (i := off + 4 * l * j + i) (x := ((s.env t).asTable[off + 4 * l * j + i]).toNat) (by simp [Given.elements, lt])
      simp only [word_nat] at this
      simp only [List.getElem_map, List.getElem_range', word_nat, Function.comp, In.read, List.getElem_take, List.getElem_drop]
      rw [show (L.object 1).2 + 8 * off + 8 * (j * 4 * l + 1 * i) = (L.object 1).2 + 8 * (off + 4 * l * j + i) by omega, this]; simp
    have zin : (zs l).map (Asm.word σ.mem (.ofNat 64 (L.object 0).2)) = ((zs l).map (z + ·)).map s.mem := by
      rw [List.map_map]; exact List.map_congr_left fun c hc => (A.both (m' := σ.mem) (by have := low hc; omega) (cell (low hc)).2 []).1
    rw [zin, tab, dd] at H
    rw [List.append_nil, ← List.map_flatten, flat, List.cons_append, List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ← List.append_assoc]
    refine holds_cut ?_ (by rw [List.map_singleton, List.flatten_singleton]; exact H) fun i hi => ?_
    · rw [← tab]; simp [zs, ts, In.read, pack, List.length_flatMap]; omega
    · have : i < (zs l).length := by simpa [zs] using hi
      rw [← outs i _ (List.getElem?_eq_getElem this), (A.both (by have := low (List.getElem_mem this); omega) (cell (low (List.getElem_mem this))).2 []).2]
      simp [List.getD_eq_getElem?_getD, this]
  · refine A.stays (low := 0) (n := 0) (S := (· ∈ (zs l).map (z + ·))) (by omega) (fun c _ => .inr (.inr (Nat.zero_le _))) (fun x => (frame x).imp_right fun q => .inr ?_) _ a (flat ▸ ha)
    obtain ⟨c, hc, m⟩ := q
    exact ⟨z + c, by have := low hc; omega, List.mem_map_of_mem hc, (cell (low hc)).2 ▸ m⟩

theorem part_three {lanes} (h : Pair C F) (b) : Part h lanes (arm64 b) fun r => ∃ g, r = .three g := fun _ _ e _ tk ⟨_, r⟩ => crosses_three e r tk
theorem part_three_amd64 {lanes} (h : Pair C F) (b) : Part h lanes (amd64 b) fun r => ∃ g, r = .three g := fun _ _ e _ tk ⟨_, r⟩ => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, rfl, -⟩ := three_form e r
  cases tidy_armed tk

end NistP.GoSmall.Seam
