import NistP.Small.Seam.Lanes
import NistP.Small.Check.ExtraRoom
/-! # The lanes of tables in the room -/
namespace NistP.Small.Seam
variable [rt : Routines]
open Isa Isa.Sym NistP.Word Isa.Word NistP.Small.Inv
open NistP.SmallBase.Words.Modulus (Gives)
variable {F : Calls} {C : Curve} {R : C.S} {X : Format C.p}

omit rt in
theorem block_at {α β n} {f : α × ℕ → List β} (len : ∀ x, (f x).length = n) {i} (hi : i < n) : ∀ {l : List α} {k g}, g ∈ l.zipIdx k →
    k ≤ g.2 ∧ ((l.zipIdx k).flatMap f)[n * (g.2 - k) + i]? = (f g)[i]?
  | x :: l, k, g, h => by
    rw [List.zipIdx_cons] at h ⊢
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨le_rfl, by simp [List.getElem?_append_left (len _ ▸ hi)]⟩
    · obtain ⟨a, b⟩ := block_at len hi h
      obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le a
      refine ⟨by omega, ?_⟩
      rw [show g.2 - k = d + 1 by omega, List.getElem?_append_right (by rw [len, Nat.mul_succ]; omega), len, ← b, show g.2 - (k + 1) = d by omega, Nat.mul_succ]
      congr 1; omega

theorem spread_holds {L cls g h a} (hh : h < 2) (len : ∀ y, (F.fn a y).length = L) (fit : ∀ e v, e.length = L → X.rep cls e v → X.rep 0 (F.fn a e) v) (x : List W) :
    (spreadLane L cls g h).Holds (flat X L) (ideal C R) x ((List.range (2 * L * 2 ^ g)).map (((spreadFn L g a).eval F x).getD · 0)) := by
  have ev : (spreadFn L g a).eval F x = (List.range (2 * 2 ^ g)).flatMap fun r => F.fn a (Small.words x (List.range' (L * r) L)) := by
    rw [spreadFn, wrap_eval (by
      simp only [List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq, List.mem_range, List.mem_range'_1]
      intro r hr j hj
      have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hr); rw [Nat.mul_succ] at this
      rw [show 2 * L * 2 ^ g = L * (2 * 2 ^ g) by ring]; omega), List.flatMap_map]
    exact List.flatMap_congr fun r _ => Cert.Inv.range_map_getD (len _)
  have at' : ∀ n r, r < n → Small.words ((List.range n).flatMap fun r => F.fn a (Small.words x (List.range' (L * r) L))) (List.range' (L * r) L) = F.fn a (Small.words x (List.range' (L * r) L)) := by
    intro n
    induction n with
    | zero => nofun
    | succ n ih =>
      intro r hr
      have l : ((List.range n).flatMap fun r => F.fn a (Small.words x (List.range' (L * r) L))).length = L * n := by simp [len, mul_comm]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with lt | rfl
      · rw [← ih r lt]
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range'_1.1 hj; have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt lt); rw [Nat.mul_succ] at this
        simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
      · generalize List.flatMap _ (List.range r) = pre at l ⊢
        have lz := len (Small.words x (List.range' (L * r) L))
        generalize F.fn a _ = z at lz ⊢
        refine List.ext_getElem (by simp [Small.words, lz]) fun j h1 h2 => ?_
        simp only [Small.words, List.getElem_map, List.getElem_range', List.getD_eq_getElem?_getD, one_mul]
        rw [List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left, List.getElem?_eq_getElem h2]; rfl
  have ly : ((spreadFn L g a).eval F x).length = 2 * L * 2 ^ g := by rw [ev]; simp [len]; ring
  rw [Cert.Inv.range_map_getD ly, ev]
  refine Lane.named (by simp [spreadLane]) ?_
  rintro vs hs - _ (_ | ⟨_, ⟨⟩⟩)
  have lv : vs.length = 2 ^ g := by simpa [spreadLane] using hs.length_eq.symm
  have arg (i) (hi : i < vs.length) : Arg.Holds (flat X L) x (.elem cls (List.range' (L * (2 * i + h)) L)) vs[i] := by
    simpa [spreadLane] using hs.get (i := i) (by simpa [spreadLane, lv] using hi) hi
  have fl : (vs.map (·.2)).flatten = vs.map (·.1.val) := by
    rw [show vs.map (·.2) = vs.map fun v => [v.1.val] from List.map_congr_left fun v hv => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact (arg i hi).2]
    clear arg hs lv; induction vs <;> simp_all
  simp only [Out.Holds, Format.has, show 1000 + 2 ^ g ≠ 0 by positivity, if_false, flat, Nat.le_add_right, if_true, Nat.add_sub_cancel_left, spreadLane, ideal, gives, List.getD_cons_zero, fl, List.length_map]
  refine ⟨lv.le, fun e he => ?_⟩
  rw [halfAt, chunk_words _ _ _ _ _ (lv ▸ he), show 2 * L * e + h * L = L * (2 * e + h) by ring, at' _ _ (by omega)]
  simpa [he] using fit _ _ (by simp [Small.words]) (arg e he).1

/-- STATUS: if canon, flip and neg are the functions from a on and fit the format, the functions from b on mean their lanes. -/
theorem room_sound {L cls a b gs} {parts : List Fn} (c1 : parts.all plain = true) (c2 : flipOk (parts.map some) L = true) (c3 : ∀ g ∈ gs, g ≤ 14) (le : X.le 0 1)
    (fit : ∀ G, Gives G (parts.map some) → Fit X L cls G) (A : Text.Part F a parts) (B : Text.Part F b (roomAids L a b gs)) :
    ∀ e ∈ roomLanes L cls b gs, Means (flat X L) (ideal C R) (F.fn e.1) e.2.1 e.2.2 := by
  let S : Calls := ⟨fun i => F.fn (a + i), fun _ _ => True⟩
  have GS : Gives S (parts.map some) := fun i f e x => by
    have e : parts[i]? = some f := by rw [List.getElem?_map] at e; cases h : parts[i]? <;> simp_all
    exact (A i f e x).trans (eval_noApp (List.all_eq_true.1 c1 f (List.mem_of_getElem? e)) x)
  have ft := fit S GS
  intro e he
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
  have g9 := c3 g.1 (List.fst_mem_of_mem_zipIdx hg)
  have at' (i : ℕ) (f : Fn) (hi : i < 16) (e : (spreadFn L g.1 a :: ((refs L (b + 16 * g.2 + 1) g.1).take 11 ++ (List.range 4).map fun q => signedFn L g.1 (16 * q) (b + 16 * g.2 + 1 + 7 + q) (a + 1)))[i]? = some f) (y) :
      F.fn (b + 16 * g.2 + i) y = f.eval F y := by
    rw [Nat.add_assoc]
    exact B _ f (by rw [← e]; exact (block_at (n := 16) (fun _ => rfl) hi hg).2) y
  rcases List.mem_cons.1 he with rfl | he
  · intro x M hM
    have e : F.fn (b + 16 * g.2) x = _ := at' 0 _ (by decide) rfl x
    rcases hM with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> (dsimp only; rw [e]; exact spread_holds (F := F) (a := a) (by omega) (fun y => (ft.1 y).1) (fun e v l => (ft.2 e v l).1) x)
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨h, hh, q, hq, rfl⟩ := he
  intro x M hM
  cases List.mem_singleton.1 hM
  have fx (h u) (y) : ((fetchFn L g.1 h u).eval F y).length = L := by simp [Fn.eval, fetchFn, nodes]
  obtain rfl | rfl : h = 0 ∨ h = 1 := by simpa using hh
  · have e := at' (4 + q) (fetchFn L g.1 0 (16 * q)) (by omega) (by interval_cases q <;> rfl) x
    rw [show b + 16 * g.2 + 4 + 8 * 0 + q = b + 16 * g.2 + (4 + q) by omega, e]
    exact scan_holds (by decide) g9 (fx ..) fun v r => by simpa using r
  · have e := at' (12 + q) (signedFn L g.1 (16 * q) (b + 16 * g.2 + 1 + 7 + q) (a + 1)) (by omega) (by interval_cases q <;> rfl) x
    have f1 := fun y => at' (8 + q) (fetchFn L g.1 1 (16 * q)) (by omega) (by interval_cases q <;> rfl) y
    have fl := fun d => flip_sound c2 GS (fun y => (ft.1 y).2) (fx 1 (16 * q) x) d
    have n : b + 16 * g.2 + 1 + 7 + q = b + 16 * g.2 + (8 + q) := by omega
    rw [show b + 16 * g.2 + 4 + 8 * 1 + q = b + 16 * g.2 + (12 + q) by omega, e,
      signed_eval' (F := F) (flip := a + 1) x (fun y => by rw [n, f1]; exact fx ..) (fl 0).1, n, f1,
      show 2 * L * 2 ^ g.1 + 1 = (fetchFn L g.1 1 (16 * q)).nIn from rfl, ← eval_cut]
    refine scan_holds (F := F) (by decide) g9 ((fl 0).1 _) fun v r => ?_
    erw [(fl _).2]
    generalize (x.getD _ 0).toNat / _ % 2 ^ 16 = d
    have : (BitVec.ofNat 64 d).toNat % 2 = d % 2 := by rw [BitVec.toNat_ofNat]; omega
    simp only [this, true_and]
    split
    · exact (ft.2 _ v (fx ..)).2 r
    · exact X.rep_mono le r

omit rt in
theorem number_word : ∀ (l : List W) (i : ℕ), number l / 2 ^ (64 * i) % 2 ^ 64 = (l.getD i 0).toNat
  | [], _ => by simp [number]
  | a :: l, 0 => by rw [number, Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]; rfl
  | a :: l, i + 1 => by
    rw [number, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (64 * i)), ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a.isLt, Nat.zero_add, number_word l i]; rfl

theorem apart_lane (x : List W) : apartLane.Holds X (ideal C R) x ((List.range 1).map ((apartFn.eval F x).getD · 0)) := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ⟨⟩⟩⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number _] := h1
  have h2 : _ = [number _] := h2
  have h3 : _ = [number _] := h3
  have h4 : _ = [number _] := h4
  have e : apartFn.eval F x = [(List.range 9).foldl (fun s i => s ||| ((x.getD i 0 ^^^ x.getD (9 + i) 0) ||| (x.getD (18 + i) 0 ^^^ x.getD (27 + i) 0))) 0] := by
    have S := apartFn.nodes_sat F x (by decide)
    have I (i) (h : i < 36) := Fn.nodes_in F apartFn x i h
    rw [Fn.eval]
    generalize apartFn.nodes F.fn x = σ at S I
    simp only [apartFn, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, Atom.eval, Op.eval, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
      reduceIte, OfNat.ofNat_ne_zero, one_ne_zero] at S
    simp only [apartFn, List.map, Atom.eval, List.range, List.range.loop, List.foldl, Nat.reduceAdd, ← I, Nat.reduceLT, S]
  rw [e]
  simp only [Out.Holds, Format.has, if_true, apartLane, List.map, h1, h2, h3, h4, ideal, gives, List.getD_cons_zero, apartWord, number_word]
  simp [number, List.range, List.range.loop, Small.words, List.range']

end NistP.Small.Seam
