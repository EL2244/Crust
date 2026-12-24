import NistP.GoSmall.Asm.Divide30Pass
import NistP.GoSmall.Asm.Serves
import NistP.Word.Wrapper
/-! # The units of the inversion for AVX2: what the checks of Check/Divide30.lean give -/
namespace NistP.GoSmall.Asm.Divide30
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.Inversion NistP.Cert.Inv
open Neon (pad pad_getD nodes)
open Divide (Serves serves label)
set_option exponentiation.threshold 600
set_option maxRecDepth 100000
variable {F : Calls} {env : Env} {p : Program}

def Gives (F : Calls) : Prop := ∀ i g, table[i]? = some (some g) → ∀ x, F.fn i x = g.eval F x

theorem meaning : ∃ F, Gives F ∧ (∀ i x, F.pre i x) ∧ InlinesPre F inlined :=
  have I := close_implements ⟨fun _ _ => [], fun _ _ => True⟩ table (by decide +kernel)
  ⟨_, fun i g e x => (I i g e x).1, I.pre_all (by decide +kernel) (by decide +kernel) fun i hi x => by rw [(close_open _ _ i hi).2]; trivial, fun i g e =>
    have := I i g (by obtain ⟨-, h⟩ := pickTable_get _ _ _ _ e; simpa using h)
    ⟨fun x => (this x).1, fun x => (this x).2.1⟩⟩

theorem Gives.parts (G : Gives F) : Parts F :=
  ⟨⟨G 10 _ rfl, G 11 _ rfl, G 12 _ rfl⟩, ⟨fun j hj => by interval_cases j <;> exact G _ _ rfl, G 3 _ rfl, G 5 _ rfl, G 6 _ rfl, G 7 _ rfl⟩,
    G 14 _ rfl, G 8 _ rfl, G 9 _ rfl, G 13 _ rfl, G 4 _ rfl⟩

theorem At.congr {M c X i} {y z : ℕ → W} (h : At M c X i y) (k : ∀ j < 92, z j = y j) : At M c X i z := by
  obtain ⟨f, g, d, e, P, n, w, a, b, hd, rows, r⟩ := h
  refine ⟨f, g, d, e, P, n, w, a, b, hd.congr fun j hj => k j (by omega), (List.map_congr_left fun j hj => ?_).trans rows, ?_⟩
  · rw [k _ (by have := List.mem_range.1 hj; omega)]
  · rwa [k 88 (by omega), k 89 (by omega), k 90 (by omega), k 91 (by omega)]

/-- What a pass is given. -/
def given (y c : List W) : List W := (List.range 92).map (y.getD · 0) ++ (List.range 80).map (c.getD · 0)

theorem divide_spec (G : Gives F) {N n : ℕ} (hN : N ≤ 100) {x : List W} (h : 0 < n ∧ n ≤ N ∧ (n = N ∨ loop.exits F (loop.state F x n))) : Divides N x (loop.result F x n) := by
  intro M c X odd big h0 hX hc md hd rows
  have len (t) : (loop.state F x t).length = 93 := by cases t <;> simp [Passes.state, Function.iterate_succ_apply', Passes.next, pad, loop]
  have next (t) (k) (hk : k < 93) : (loop.state F x (t + 1)).getD k 0 = (pass.eval F (given (loop.state F x t) (loop.given x))).getD k 0 := by
    have e (z : List W) : turn.eval F z = pad 93 (F.fn 17 ((List.range 92).map (z.getD · 0) ++ (List.range 80).map fun i => z.getD (93 + i) 0)) := by kernel_rfl
    rw [Passes.state, Function.iterate_succ_apply', Passes.next, pad_getD (k := loop.w) _ hk, show F.fn loop.pass _ = _ from G 19 turn rfl _, e, pad_getD _ hk, G 17 pass rfl]
    congr 3 <;> refine List.map_congr_left fun i hi => ?_
    · exact List.getD_append _ _ _ _ (by have := List.mem_range.1 hi; erw [len]; omega)
    · rw [List.getD_append_right _ _ _ _ (by erw [len]; omega)]; erw [len]; rw [Nat.add_sub_cancel_left]
  have left (y c : List W) (k) (hk : k < 92) : (given y c).getD k 0 = y.getD k 0 := by rw [given, List.getD_append _ _ _ _ (by simpa)]; simp [hk]
  have right (y : List W) (k) (hk : k < 80) : (given y (loop.given x)).getD (92 + k) 0 = x.getD (if k < 76 then 80 + k else 88 + k) 0 := by
    rw [given, List.getD_append_right _ _ _ _ (by simp)]; simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]; interval_cases k <;> kernel_rfl
  have step (t) (ht : t < N) (a : At M c X t ((loop.state F x t).getD · 0)) := G.parts.pass odd big h0 hX (show t < 100 by omega)
    (md.move (fun k hk => by rw [right _ _ (by omega), if_pos hk]) fun k hk => by rw [show 168 + k = 92 + (76 + k) by omega, right _ _ (by omega), if_neg (by omega)]; congr 1; omega)
    (a.congr (left _ _))
  have all : ∀ t ≤ N, At M c X t ((loop.state F x t).getD · 0) := fun t ht => by
    induction t with
    | zero =>
      have low (k) (hk : k < 169) : (pad 169 x).getD k 0 = x.getD k 0 := pad_getD _ hk
      refine (start_at (F := F) ⟨h0, hX⟩ hc (x := pad 169 x) (hd.congr fun k hk => low k (by omega)) ((List.map_congr_left fun j hj => ?_).trans rows)).congr fun k hk => ?_
      · exact congrArg (W.sval · 32) (low _ (by have := List.mem_range.1 hj; omega))
      · rw [← G 18 start rfl]; exact pad_getD (k := 93) _ (by omega)
    | succ t ih => exact (step t ht (ih (by omega))).1.congr fun k hk => next t k (by omega)
  have out (k) (hk : k < 88) : (loop.result F x n).getD k 0 = (loop.state F x n).getD k 0 := by
    have e (z : List W) : Fn.eval F ⟨173, [], nodes 0 88⟩ z = pad 88 z := by kernel_rfl
    rw [Passes.result, pad_getD (k := loop.nOut) _ hk, show F.fn loop.finish _ = _ from G 15 _ rfl _, e, pad_getD _ hk, List.getD_append _ _ _ _ (by rw [len]; omega)]
  obtain ⟨f, g, d, e, P, _, _, a, b, hd', rows', -⟩ := all n h.2.1
  refine ⟨n, h.2.1, f, g, d, e, P, a, b, hd'.congr fun k hk => out k (by omega), (List.map_congr_left fun j hj => ?_).trans rows', h.2.2.imp id fun z => ?_⟩
  · exact congrArg (W.sval · 32) (out _ (by have := List.mem_range.1 hj; omega))
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    refine (step t h.2.1 (all t (by omega))).2 ((next t 92 (by omega)).symm.trans ?_)
    have e (y : List W) : test.eval F y = [Op.eval .eqz (y.getD 92 0) 0 0] := by kernel_rfl
    replace z : (F.fn loop.test _).getD 0 0 ≠ 0 := z
    rw [show F.fn loop.test _ = _ from G 16 test rfl _, e, List.getD_cons_zero] at z
    by_contra k; exact z (by simp only [Op.eval, decide_eq_false k]; rfl)

theorem serves_fn (hl : Loaded env p) (total : ∀ i x, F.pre i x) (inl : InlinesPre F inlined) {c r i k ks} {g : Fn} (e : ∀ x, F.fn i x = g.eval F x) (n : g.nIn = 168 ∧ g.outs.length = 80)
    (a : along p inlined r [] [] ⟨169, [.app i (nodes 0 168) 80], nodes 169 80⟩ k = true) (h : headOk p c r 169 80 ks = true) : Serves env p c 168 (g.eval F) := by
  have len (x) : (g.eval F x).length = 80 := by rw [Fn.eval, List.length_map, n.2]
  have ins (x) : g.eval F (pad 168 x) = g.eval F x := by rw [← n.1]; exact eval_inputs F g x
  have w (x) : Fn.eval F ⟨169, [.app i (nodes 0 168) 80], nodes 169 80⟩ x = pad 80 (F.fn i (pad 168 x)) := by kernel_rfl
  refine serves (k := 168) hl h ((along_sound hl a inl nofun).mono (fun x _ s hs => by cases List.mem_singleton.1 hs; exact total ..) fun x _ => ?_) (fun x y e => ?_) len
  · rw [w, e, ins, ← len x]
    exact List.ext_getElem (by simp [pad]) fun i h _ => by simp [pad, h]
  · rw [← ins x, ← ins y]; exact congrArg _ (List.map_congr_left fun i hi => e i (List.mem_range.1 hi))

theorem update_serves (hl : Loaded env p) {least k ks} (h : updateOk p least k ks = true) (hl' : least = 0 ∨ least = 2 ^ 29) :
    ∃ φ, Serves env p (update30Call p.data.length (label p "update30") · least) 168 φ ∧ ∀ x, Updates least x (φ x) := by
  obtain ⟨F, G, total, inlines⟩ := meaning
  rw [updateOk, Bool.and_eq_true] at h
  have n : (update least).nIn = 168 ∧ (update least).outs.length = 80 ∧ table[if least = 0 then 20 else 21]? = some (some (update least)) := by
    rcases hl' with rfl | rfl <;> decide +kernel
  exact ⟨_, serves_fn hl total inlines (G _ _ n.2.2) ⟨n.1, n.2.1⟩ h.1 h.2, G.parts.toLong.updates (by simpa using hl')⟩

theorem pass_valid (hl : Loaded env p) (G : Gives F) (inl : InlinesPre F inlined) {c k} (h : passOk p c k = true) : ∀ u ∈ [Use.mk 17 c 172 93], u.Valid env p F := by
  rw [passOk, Option.any_eq_true] at h
  obtain ⟨⟨_, f⟩, e, q⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨⟨⟨rfl, a⟩, n⟩, q⟩ := q
  refine List.forall_mem_singleton.2 ((check_sound (F := F) hl e nofun).mono (fun x _ => noAsserts_pre a _ _) fun x _ => ?_)
  rw [G 17 pass rfl, ← sameFn_sound (fun i g e => (inl i g e).1) q, ← n, Fn.eval, nodes_take, Fn.eval]

theorem same (G : Gives F) (x y : List W) (e : ∀ i < 168, x.getD i 0 = y.getD i 0) : loop.given x = loop.given y ∧ loop.state F x 0 = loop.state F y 0 := by
  have n : start.nIn = 168 := by decide +kernel
  have m : loop.more.all (· < 168) = true := by decide +kernel
  have k : F.fn 18 (pad 169 x) = F.fn 18 (pad 169 y) := by
    rw [G 18 start rfl, G 18 start rfl, ← eval_inputs F start, ← eval_inputs F start (pad 169 y), n]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have := List.mem_range.1 hi
    rw [pad_getD _ (by omega), pad_getD _ (by omega), e i this]
  exact ⟨List.map_congr_left fun i hi => e i (by simpa using List.all_eq_true.1 m i hi), congrArg (pad 93) k⟩

theorem divide_serves (hl : Loaded env p) {c k N shown ks hs} (pass : passOk p c k = true) (h : divideOk p c N shown ks hs = true) (hN : 0 < N ∧ N ≤ 100) :
    ∃ φ, Serves env p (divide30Call p.data.length (label p "divide30") · N shown) 168 φ ∧ ∀ x, Divides N x (φ x) := by
  obtain ⟨F, G, total, inlines⟩ := meaning
  have u := pass_valid hl G inlines pass
  have len (x n) : (loop.result F x n).length = 88 := by simp [Passes.result, pad, loop]
  rw [divideOk, Bool.and_eq_true] at h
  obtain ⟨h, head⟩ := h
  cases shown
  · rw [if_neg nofun] at h
    exact ⟨_, serves (k := 168) hl head (Passes.whole_sound hl h total inlines u) (fun x y e => Passes.result_congr (same G x y e).1 (same G x y e).2 _) (len · _),
      fun x => divide_spec G hN.2 ⟨hN.1, le_rfl, .inl rfl⟩⟩
  · rw [if_pos rfl] at h
    obtain ⟨n, v, b⟩ := Passes.early_sound hl h total inlines u
    exact ⟨_, serves (k := 168) hl head v (fun x y e => by rw [Passes.result_congr (same G x y e).1 (same G x y e).2, (same G x y e).1, (same G x y e).2]) (fun x => len ..),
      fun x => divide_spec G hN.2 (b x)⟩

theorem allWith_of {α β : Type} {q : α → β → Bool} : ∀ {l : List α}, (∀ a ∈ l, ∃ k, q a k = true) → ∃ ks, allWith q l ks = true
  | [], _ => ⟨[], rfl⟩
  | a :: _, h => let ⟨k, e⟩ := h a (.head _); let ⟨ks, r⟩ := allWith_of fun b m => h b (.tail _ m); ⟨k :: ks, by rw [allWith, e, r]; rfl⟩

/-- The paths from number a on. -/
def From (p : Program) (c : Contract) (N a : ℕ) : Prop :=
  ∀ x ∈ (loop.paths N).drop a, ∃ k, along p inlined (divideRest p N true) [⟨17, c, 172, 93⟩] (jumps true x) (loop.fn x) k = true
theorem From.part {c c' N a m ks} (h : partOk p c' N a m ks = true) (e : c' = c) (r : From p c N (a + m)) : From p c N a := fun x hx => by
  rw [← List.take_append_drop m (List.drop a _), List.drop_drop, List.mem_append] at hx
  exact hx.elim (e ▸ allWith_spec h x) (r x)
theorem From.none {c N} : From p c N (N + 1) := fun x hx => by rw [List.drop_of_length_le (by simp [Passes.paths, loop])] at hx; cases hx
theorem From.ok {c N hs} (h : From p c N 0) (hN : 0 < N) (k : headOk p (divide30Call p.data.length (label p "divide30") · N true) (divideRest p N true) 169 88 hs = true) :
    ∃ ks, divideOk p c N true ks hs = true :=
  (allWith_of h).imp fun ks e => by
    rw [divideOk, if_pos rfl, Passes.early, k, show allWith _ (loop.paths N) ks = true from e, decide_eq_true hN, show (divideRest p N true).pub = List.range loop.nIn from rfl]; simp; decide

end NistP.GoSmall.Asm.Divide30
