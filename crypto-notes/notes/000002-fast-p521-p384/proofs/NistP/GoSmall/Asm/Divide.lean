import NistP.GoSmall.Asm.DividePass
import NistP.GoSmall.Asm.Serves
import NistP.Word.Wrapper
/-! # The units of the inversion with IFMA: what the checks of Check/Divide.lean give -/
namespace NistP.GoSmall.Asm.Divide
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word NistP.Inversion NistP.Cert.Inv NistP.Cert.Inv.Neon
set_option exponentiation.threshold 600
set_option maxRecDepth 100000
variable {F : Calls} {env : Env} {p : Program}

theorem meaning : ∃ F, Gives F ∧ (∀ i x, F.pre i x) ∧ InlinesPre F inlined :=
  have I := close_implements ⟨fun _ _ => [], fun _ _ => True⟩ table (by decide +kernel)
  ⟨_, fun i g e x => (I i g e x).1, I.pre_all (by decide +kernel) (by decide +kernel) fun i hi x => by rw [(close_open _ _ i hi).2]; trivial, fun i g e =>
    have := I i g (by obtain ⟨-, h⟩ := pickTable_get _ _ _ _ e; simpa using h)
    ⟨fun x => (this x).1, fun x => (this x).2.1⟩⟩

/-- The modulus M, with −1/M, lies in the division x. -/
def Has (x : List W) (M : Int) : Prop := Modulus x 48 M ∧ (2 : Int) ^ 48 ∣ M * (x.getD 104 0).toNat + 1

/-- From the start for X, y holds the state after N passes, or after fewer that end in g = 0. -/
def Divides (N : Nat) (x y : List W) : Prop := ∀ M c X : Int, M % 2 = 1 ∧ M ≤ 2 ^ 521 → 0 ≤ X ∧ X ≤ M → |c| ≤ 2 * M → Has x M →
  Lane x 0 0 M → Lane x 0 1 X → Lane x 0 2 0 → Lane x 0 3 c → Rows x 96 ⟨2 ^ 48, 0, 0, 2 ^ 48⟩ → ∃ i ≤ N, Holds M c X i y ∧ (i = N ∨ (after periodThree M X 48 i).g = 0)

/-- The lanes after an update. -/
def Updates (least : Int) (x y : List W) : Prop := ∀ (M f g d e : Int) (P : Mat), 0 ≤ M ∧ M ≤ 2 ^ 521 → Has x M → Lane x 0 0 f → Lane x 0 1 g → Lane x 0 2 d → Lane x 0 3 e → Rows x 96 P →
  P.RowsLe (2 ^ 48) → |f| ≤ 2 ^ 526 → |g| ≤ 2 ^ 526 → |d| ≤ 2 ^ 526 → |e| ≤ 2 ^ 526 →
  (∀ f', 2 ^ 48 * f' = P.u * f + P.v * g → Lane y 0 0 f') ∧ (∀ g', 2 ^ 48 * g' = P.q * f + P.r * g → Lane y 0 1 g') ∧
  (∃ j d', (least ≤ j ∧ j < least + 2 ^ 48) ∧ 2 ^ 48 * d' = P.u * d + P.v * e + j * M ∧ Lane y 0 2 d') ∧
  ∃ j e', (least ≤ j ∧ j < least + 2 ^ 48) ∧ 2 ^ 48 * e' = P.q * d + P.r * e + j * M ∧ Lane y 0 3 e'

theorem update_spec (G : Gives F) {least : Nat} (hl : least = 0 ∨ least = 2 ^ 47) (x : List W) : Updates least x ((update least).eval F x) := by
  intro M f g d e P hM ⟨hm, inv⟩ lf lg ld le rows ⟨r, r'⟩ bf bg bd be
  obtain ⟨h, e1, hh⟩ : ∃ h : W → W, (update least).eval F x = (List.range 48).map (fun i => (upd F x 96 48 (x.getD 104 0) h (i % 4)).getD (i / 4) 0) ∧
      ∀ z : Int, h (Inversion.word (z % 2 ^ 48)) = Inversion.word (least + (z - least) % 2 ^ 48) := by
    rcases hl with rfl | rfl
    · exact ⟨(c1 · 0 48), by kernel_rfl, fun z => by dsimp only; rw [md_eq (Md.word (by omega) _) (by omega)]; simp⟩
    · refine ⟨fun j => c1 (j - Inversion.word (2 ^ 47)) 0 48 + Inversion.word (2 ^ 47), by kernel_rfl, fun z => ?_⟩
      dsimp only
      rw [word_sub, md_eq (Md.word (by omega) _) (by omega), word_add]; congr 1; omega
  have lane {l n} (hl : l < 4) (k : upd F x 96 48 (x.getD 104 0) h l = (List.range 12).map (limbOf n)) : Lane ((update least).eval F x) 0 l n := fun j hj => by
    rw [e1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, show (0 + 4 * j + l) % 4 = l by omega, show (0 + 4 * j + l) / 4 = j by omega, k]
    simp [hj]
  obtain ⟨_, -, -, y0⟩ := upd_spec G (r := 96) (i := x.getD 104 0) lf lg hm.1 (rows 0 (by omega)) (rows 4 (by omega)) r bf bg (by omega) (by omega) hh
  obtain ⟨j, bj, dj, y2⟩ := upd_spec G (r := 96) (i := x.getD 104 0) ld le hm.2.2.1 (rows 2 (by omega)) (rows 6 (by omega)) r bd be hM (by omega) hh
  obtain ⟨_, -, -, y1⟩ := upd_spec G (r := 96) (i := x.getD 104 0) lg lf hm.2.1 (rows 1 (by omega)) (rows 5 (by omega)) (add_comm |P.q| _ ▸ r') bg bf (by omega) (by omega) hh
  obtain ⟨k, bk, dk, y3⟩ := upd_spec G (r := 96) (i := x.getD 104 0) le ld hm.2.2.2 (rows 3 (by omega)) (rows 7 (by omega)) (add_comm |P.q| _ ▸ r') be bd hM (by omega) hh
  obtain ⟨d', hd⟩ := dj inv
  obtain ⟨e', he⟩ := dk inv
  exact ⟨fun f' hf => lane (by omega) (y0 f' (by rw [hf]; simp)), fun g' hg => lane (by omega) (y1 g' (by rw [hg]; simp; ring)), ⟨j, d', bj, hd.symm, lane (by omega) (y2 d' hd.symm)⟩,
    k, e', bk, by rw [← he]; simp; ring, lane (by omega) (y3 e' he.symm)⟩

theorem zero_of_test (G : Gives F) {y : List W} {g : Int} (h : loop.exits F y) (l : Lane y 0 1 g) (b : |g| ≤ 2 ^ 521) : g = 0 := by
  have e : test.eval F y = [Op.eval .eqz ((List.range 10).foldl (fun z k => z ||| y.getD (4 * k + 5) 0) (y.getD 1 0)) 0 0] := by kernel_rfl
  have h : (F.fn 19 y).getD 0 0 ≠ 0 := h
  replace h : (test.eval F y).getD 0 0 ≠ 0 := G 19 test rfl y ▸ h
  rw [e, List.getD_cons_zero] at h
  have z : (List.range 10).foldl (fun z k => z ||| y.getD (4 * k + 5) 0) (y.getD 1 0) = 0 := by
    by_contra c; exact h (by simp only [Op.eval, decide_eq_false c]; rfl)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl, Nat.reduceMul, Nat.reduceAdd, show (0 : W) = 0#64 from rfl, BitVec.or_eq_zero_iff] at z
  have d (k) (hk : k < 11) (h : y.getD (0 + 4 * k + 1) 0#64 = 0#64) : digit g k = 0 := by
    have := low_limb (a := g) (by omega) (show k < 12 by omega)
    rw [← l k (by omega), Low] at this; erw [h] at this; simp at this; omega
  have m : ∀ k ≤ 11, g % 2 ^ (48 * k) = 0 := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih => rw [mod_succ, ih (by omega), d k (by omega) (by replace hk : k < 11 := hk; interval_cases k <;> simp only [Nat.reduceMul, Nat.reduceAdd, z])]; simp
  have := m 11 le_rfl
  rw [abs_le] at b; omega

theorem at_pad {M c X i y} (h : At M c X i y) : At M c X i (pad 60 y) := by
  obtain ⟨⟨f, g, d, e, P, a, b, c, d', r, k⟩, h⟩ := h
  refine ⟨⟨f, g, d, e, P, (lane_pad (by omega) (by omega)).2 a, (lane_pad (by omega) (by omega)).2 b, (lane_pad (by omega) (by omega)).2 c, (lane_pad (by omega) (by omega)).2 d',
    fun l hl => by rw [pad_getD _ (by omega), r l hl], k⟩, ?_⟩
  simpa only [pad_getD y (show 56 < 60 by omega), pad_getD y (show 57 < 60 by omega), pad_getD y (show 58 < 60 by omega), pad_getD y (show 59 < 60 by omega)] using h

theorem holds_of {M c X i} {y z : List W} (h : Holds M c X i y) (e : ∀ k < 56, z.getD k 0 = y.getD k 0) : Holds M c X i z := by
  obtain ⟨f, g, d, e', P, a, b, c, d', r, k⟩ := h
  exact ⟨f, g, d, e', P, fun k hk => (e _ (by omega)).trans (a k hk), fun k hk => (e _ (by omega)).trans (b k hk), fun k hk => (e _ (by omega)).trans (c k hk),
    fun k hk => (e _ (by omega)).trans (d' k hk), fun l hl => (e _ (by omega)).trans (r l hl), k⟩

theorem start_eval (z : List W) : start.eval F z = (List.range 48).map (z.getD · 0) ++ (List.range 8).map (fun i => z.getD (96 + i) 0) ++
    [c2 0 0 2 (z.getD 0 0) 0 28, c2 (upW (z.getD 1 0) 3 29) 0 31 (2 ^ 31) 0 32, 128, 0] := by kernel_rfl

theorem divide_spec (G : Gives F) {N n : Nat} (hN : N ≤ 30) {x : List W} (h : n ≤ N ∧ (n = N ∨ loop.exits F (loop.state F x n))) : Divides N x (loop.result F x n) := by
  intro M c X hM hX hc ⟨hm, inv⟩ lf lg ld le rows
  have len (t) : (loop.state F x t).length = 60 := by cases t <;> simp [Passes.state, Function.iterate_succ_apply', Passes.next, pad, loop]
  have left (t) (k) (hk : k < 60) : (loop.state F x t ++ loop.given x).getD k 0 = (loop.state F x t).getD k 0 := List.getD_append _ _ _ _ (by rw [len]; exact hk)
  have right (t) (k) (hk : k < 52) : (loop.state F x t ++ loop.given x).getD (60 + k) 0 = x.getD (if k < 48 then 48 + k else 104) 0 := by
    rw [List.getD_append_right _ _ _ _ (by rw [len]; omega), len, Nat.add_sub_cancel_left]; interval_cases k <;> kernel_rfl
  have all : ∀ t ≤ N, At M c X t (loop.state F x t) := fun t ht => by
    induction t with
    | zero =>
      have e := start_eval (F := F)
      refine at_pad (show At M c X 0 (F.fn 18 (pad 106 x)) from ?_)
      have get (k) (hk : k < 56) : (start.eval F (pad 106 x)).getD k 0 = x.getD (if k < 48 then k else 48 + k) 0 := by
        rw [e, ← pad_getD x (k := 106) (by split <;> omega)]; generalize pad 106 x = z; interval_cases k <;> rfl
      have a0 := lf 0 (by omega); have a1 := lg 0 (by omega)
      have low {z : Int} {w : W} (h : w = limbOf z 0) : ((w.toNat : Int)) = 16 * (z % 2 ^ 48) := by
        have := word_toNat (16 * (z / 2 ^ (48 * 0) % 2 ^ 48)); rw [h]; change ((Inversion.word (16 * (z / 2 ^ (48 * 0) % 2 ^ 48))).toNat : Int) = _; omega
      rw [G 18 start rfl]
      refine ⟨⟨M, X, 0, c, _, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun l hl => ?_, Waits.start hc, by simp only [abs_le]; omega, id⟩, ?_, ?_, 0, 0, ?_, ?_, by simp, .inl ⟨rfl, rfl⟩⟩
      iterate 4 rw [get _ (by omega), if_pos (by omega)]; first | exact lf k hk | exact lg k hk | exact ld k hk | exact le k hk
      · rw [get _ (by omega), if_neg (by omega), ← Nat.add_assoc]; exact rows l hl
      all_goals rw [e]
      · show c2 0 0 2 ((pad 106 x).getD 0 0) 0 28 = wordF M
        have := low a0; have := word_toNat (64 * (M % 2 ^ 24))
        apply BitVec.eq_of_toNat_eq
        rw [c2_toNat _ _ _ _ (by omega), pad_getD _ (by omega), wordF, show (0 : W).toNat = 0 from rfl]
        simp only [Nat.mul_zero, Nat.add_zero] at *; omega
      · show c2 (upW ((pad 106 x).getD 1 0) 3 29) 0 31 (2 ^ 31) 0 32 = wordG X
        have := low a1
        refine marked_eq ?_
        rw [Md, upW, c2_toNat _ _ _ _ (by omega), pad_getD _ (by omega), show (0 : W).toNat = 0 from rfl]
        simp only [Nat.mul_zero, Nat.zero_add] at *; omega
      · rfl
      · rfl
    | succ t ih =>
      rw [Passes.state, Function.iterate_succ_apply']
      refine at_pad (show At M c X (t + 1) (F.fn 17 (loop.state F x t ++ loop.given x)) from ?_)
      obtain ⟨a, b⟩ := ih (by omega)
      have ln {l z} (hl : l < 4) (h : Lane x 48 l z) : Lane (loop.state F x t ++ loop.given x) 60 l z := fun k hk => by
        rw [Nat.add_assoc, right _ _ (by omega), if_pos (by omega), ← Nat.add_assoc, h k hk]
      rw [G 17 pass rfl]
      exact pass_spec G hM hX (by omega) ⟨holds_of a fun k hk => left t k (by omega), by rwa [left _ 56 (by omega), left _ 57 (by omega), left _ 58 (by omega), left _ 59 (by omega)]⟩
        ⟨ln (by omega) hm.1, ln (by omega) hm.2.1, ln (by omega) hm.2.2.1, ln (by omega) hm.2.2.2⟩ fun l hl => by
          rwa [show 108 + l = 60 + (48 + l) by omega, right _ _ (by omega), if_neg (by omega)]
  refine ⟨n, h.1, holds_of (all n h.1).1 fun k hk => ?_, h.2.imp id fun e => ?_⟩
  · have e (z : List W) : Fn.eval F ⟨112, [], nodes 0 56⟩ z = pad 56 z := by kernel_rfl
    rw [Passes.result, pad_getD (k := loop.nOut) _ hk, show F.fn loop.finish _ = _ from G 20 _ rfl _, e, pad_getD _ hk, left _ _ (by omega)]
  · obtain ⟨f, g, _, _, _, -, l, -, -, -, -, b, z⟩ := (all n h.1).1
    exact z (zero_of_test G e l (by omega))

theorem serves_fn (hl : Loaded env p) (total : ∀ i x, F.pre i x) (inl : InlinesPre F inlined) {c r i k ks} {g : Fn} (e : ∀ x, F.fn i x = g.eval F x) (n : g.nIn = 105 ∧ g.outs.length = 48)
    (a : along p inlined r [] [] ⟨106, [.app i (nodes 0 105) 48], nodes 106 48⟩ k = true) (h : headOk p c r 106 48 ks = true) : Serves env p c 105 (g.eval F) := by
  have len (x) : (g.eval F x).length = 48 := by rw [Fn.eval, List.length_map, n.2]
  have ins (x) : g.eval F (pad 105 x) = g.eval F x := by rw [← n.1]; exact eval_inputs F g x
  have w (x) : Fn.eval F ⟨106, [.app i (nodes 0 105) 48], nodes 106 48⟩ x = pad 48 (F.fn i (pad 105 x)) := by kernel_rfl
  refine serves (k := 105) hl h ((along_sound hl a inl nofun).mono (fun x _ s hs => by cases List.mem_singleton.1 hs; exact total ..) fun x _ => ?_) (fun x y e => ?_) len
  · rw [w, e, ins, ← len x]
    exact List.ext_getElem (by simp [pad]) fun i h _ => by simp [pad, h]
  · rw [← ins x, ← ins y]; exact congrArg _ (List.map_congr_left fun i hi => e i (List.mem_range.1 hi))

theorem update_serves (hl : Loaded env p) {least k ks} (h : updateOk p least k ks = true) (hl' : least = 0 ∨ least = 2 ^ 47) :
    ∃ φ, Serves env p (updateCall p.data.length (label p "update") · least) 105 φ ∧ ∀ x, Updates least x (φ x) := by
  obtain ⟨F, gives, total, inlines⟩ := meaning
  rw [updateOk, Bool.and_eq_true] at h
  have n : (update least).nIn = 105 ∧ (update least).outs.length = 48 ∧ table[if least = 0 then 21 else 22]? = some (some (update least)) := by
    rcases hl' with rfl | rfl <;> decide +kernel
  exact ⟨_, serves_fn hl total inlines (gives _ _ n.2.2) ⟨n.1, n.2.1⟩ h.1 h.2, update_spec gives hl'⟩

theorem pass_valid (hl : Loaded env p) (G : Gives F) (inl : InlinesPre F inlined) {c k} (h : passOk p c k = true) : ∀ u ∈ [Use.mk 17 c 112 60], u.Valid env p F := by
  rw [passOk, Option.any_eq_true] at h
  obtain ⟨⟨_, f⟩, e, q⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨⟨⟨rfl, a⟩, n⟩, q⟩ := q
  refine List.forall_mem_singleton.2 ((check_sound (F := F) hl e nofun).mono (fun x _ => noAsserts_pre a _ _) fun x _ => ?_)
  rw [G 17 pass rfl, ← sameFn_sound (fun i g e => (inl i g e).1) q, ← n, Fn.eval, nodes_take, Fn.eval]

theorem same (G : Gives F) (x y : List W) (e : ∀ i < 105, x.getD i 0 = y.getD i 0) : loop.given x = loop.given y ∧ loop.state F x 0 = loop.state F y 0 := by
  have g (i) (hi : i < 105) : (pad 106 x).getD i 0 = (pad 106 y).getD i 0 := by rw [pad_getD _ (by omega), pad_getD _ (by omega), e i hi]
  refine ⟨List.map_congr_left fun i hi => e i (of_decide_eq_true (List.all_eq_true.1 (by decide : loop.more.all (· < 105) = true) i hi)), congrArg (pad 60) ?_⟩
  show F.fn 18 (pad 106 x) = F.fn 18 (pad 106 y)
  rw [G 18 start rfl, G 18 start rfl, start_eval, start_eval, g 0 (by omega), g 1 (by omega), List.map_congr_left fun i hi => g i (by have := List.mem_range.1 hi; omega),
    List.map_congr_left (f := fun i => (pad 106 x).getD (96 + i) 0) fun i hi => g _ (by have := List.mem_range.1 hi; omega)]

theorem divide_serves (hl : Loaded env p) {c k N shown ks hs} (pass : passOk p c k = true) (h : divideOk p c N shown ks hs = true) (hN : N ≤ 30) :
    ∃ φ, Serves env p (divideCall p.data.length (label p "divide") · N shown) 105 φ ∧ ∀ x, Divides N x (φ x) := by
  obtain ⟨F, G, total, inlines⟩ := meaning
  have u := pass_valid hl G inlines pass
  have len (x n) : (loop.result F x n).length = 56 := by simp [Passes.result, pad, loop]
  rw [divideOk, Bool.and_eq_true] at h
  obtain ⟨h, head⟩ := h
  cases shown
  · rw [if_neg nofun] at h
    exact ⟨_, serves (k := 105) hl head (Passes.whole_sound hl h total inlines u) (fun x y e => Passes.result_congr (same G x y e).1 (same G x y e).2 _) (len · _),
      fun x => divide_spec G hN ⟨le_rfl, .inl rfl⟩⟩
  · rw [if_pos rfl] at h
    obtain ⟨n, v, b⟩ := Passes.early_sound hl h total inlines u
    exact ⟨_, serves (k := 105) hl head v (fun x y e => by rw [Passes.result_congr (same G x y e).1 (same G x y e).2, (same G x y e).1, (same G x y e).2]) (fun x => len ..),
      fun x => divide_spec G hN (b x).2⟩

end NistP.GoSmall.Asm.Divide
