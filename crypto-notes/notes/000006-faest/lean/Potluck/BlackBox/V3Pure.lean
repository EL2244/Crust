import Potluck.BlackBox.V3Model
/-! FAEST v3 under a fixed hash function, in the terms of FAEST′; the search for a counter. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Single.Detach (Det det_pure det_mapList)
open Ctx
variable {C : Ctx} {α : Type} {H H' : Hash C.P.M}

def search (C : Ctx) (pt : BitVec 32 → Query) : Nat → Nat → Prog C.O (Option (C.Key × BitVec 32))
  | 0, _ => .pure none
  | n + 1, c => .query (pt (.ofNat 32 c)) fun a =>
    if C.admissible (a.setWidth _) then .pure (some (a.setWidth _, .ofNat 32 c)) else search C pt n (c + 1)

theorem grind'_eq (ch2 a mu n c) : C.grind' ch2 (Vector.toList a) mu n c = search C (point C ch2 a mu) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [grind', ih]; rfl

def narrow (st : Bits) (c : BitVec 32) : Query := ⟨.H23, st ++ toBits c⟩

theorem grind_eq (ch2 a n c) : C.grind ch2 a n c = search C (narrow (toBits ch2 ++ bitsK a)) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [grind, ih]; rfl

theorem any_search (pt n c) : Any (search C pt n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih => refine ⟨trivial, fun _ => ?_⟩; dsimp only; split; trivial; exact ih _

theorem search_some {pt pt' n c x} (h : ev H (search C pt n c) = some x) (e : ∀ c, H' (pt' c) = H (pt c)) {n'} (hn : n ≤ n') :
    ev H' (search C pt' n' c) = some x ∧ C.admissible x.1 = true ∧ (H (pt x.2)).setWidth _ = x.1 ∧ x.2.toNat < c + n := by
  induction n generalizing c n' with
  | zero => cases h
  | succ n ih =>
    obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    simp only [search, ev, e] at h ⊢
    split at h <;> rename_i ha
    · cases h; rw [ite_eq_left ha]; exact ⟨rfl, ha, rfl, by simp only [BitVec.toNat_ofNat]; omega⟩
    · rw [ite_eq_right ha, show c + (n + 1) = c + 1 + n by omega]; exact ih h (by omega)

theorem search_fails {pt : BitVec 32 → Query} (inj : ∀ a b, pt a = pt b → a = b) (n ctr : Nat) (hf : ctr + n ≤ 2 ^ 32)
    (c : Cache C.P.M) (hc : ∀ j, ctr ≤ j → j < 2 ^ 32 → c.lookup (pt (.ofNat 32 j)) = none) :
    wp (search C pt n ctr) c (fun r => ind (r.1 = none)) = (1 - C.padm) ^ n := by
  induction n generalizing ctr c with
  | zero => simp [search, ind_true]
  | succ n ih =>
    have hreg := Reg.setWidth (m := C.P.M) (n := C.P.lam) (by unfold Params.M; omega)
    have e (q) (k : C.Ans → Prog C.O (Option (C.Key × BitVec 32))) : Prog.query (S := C.O) q k = (ask (S := C.O) q).bind k := rfl
    rw [search, e, wp_bind, wp_ask_miss (hc ctr (Nat.le_refl _) (by omega))]
    clear e
    rw [avg_congr (g := fun x : C.Ans => (1 - C.padm) ^ n * (1 + (-1) * ind (C.admissible (x.setWidth _) = true)))]
    · rw [hreg fun y => (1 - C.padm) ^ n * (1 + (-1) * ind (C.admissible y = true)), avg_mul_left, avg_add,
        avg_mul_left, avg_const, Rat.pow_succ]
      unfold padm; clear hc ih inj; grind
    · intro x
      dsimp only
      split
      · next h => rw [wp_pure, ind_false (by simp), ind_true h]; clear hc ih inj; grind
      · next h =>
        rw [ih (ctr + 1) (by omega), ind_false h]; · clear hc ih inj; grind
        intro j h1 h2
        rw [lookup_cons_ne, hc j (by omega) h2]
        intro e
        have := ofNat32_inj h2 (by omega) (inj _ _ e)
        omega

/-- The search in the lower half of the 32-bit counters. -/
@[irreducible] def short (C : Ctx) (pt : BitVec 32 → Query) := search C pt (2 ^ 31) 0

theorem any_short (pt) : Any (short C pt) := by rw [short]; exact any_search ..

theorem short_some {pt pt' x} (h : ev H (short C pt) = some x) (e : ∀ c, H' (pt' c) = H (pt c)) :
    ev H' (search C pt' (2 ^ 32) 0) = some x ∧ C.admissible x.1 = true ∧ (H (pt x.2)).setWidth _ = x.1 ∧ x.2.toNat < 2 ^ 31 := by
  rw [short] at h
  have := search_some h e (n' := 2 ^ 32) (by decide)
  rwa [Nat.zero_add] at this

abbrev Start (C : Ctx) := C.Key × C.Mu × Seeds C

@[irreducible] noncomputable def epsFail (C : Ctx) : Rat := card (Start C) * (1 - C.padm) ^ 2 ^ 31

/-- One may assume that the short search succeeds for every key, digest and choice of coins. -/
theorem assume_found {pt : Start C → BitVec 32 → Query} (inj : ∀ i a b, pt i a = pt i b → a = b) {F G : Hash C.P.M → Rat} {x y}
    (hF : Mean F x) (hG : Mean G y) (F1 : ∀ H, F H ≤ 1) (G0 : ∀ H, 0 ≤ G H)
    (h : ∀ H, (∀ i, ∃ x, ev H (short C (pt i)) = some x) → F H ≤ G H) : x ≤ y + epsFail C := by
  have m := Mean.lsum (fun i => mean_ex (short C (pt i)) fun r => ind (r = none)) Enum.elems
  have e i : ex (short C (pt i)) (fun r => ind (r = none)) = (1 - C.padm) ^ 2 ^ 31 := by
    rw [ex, short]; exact search_fails (inj i) (2 ^ 31) 0 (by decide) [] fun _ _ _ => rfl
  rw [epsFail]
  generalize (1 - C.padm) ^ 2 ^ 31 = δ at e
  simp only [e, lsum_const, val_det _ (any_short _)] at m
  refine hF.le (hG.add m) fun H => Rat.le_trans ?_ (Rat.add_le_add_left.2 (ind_exists_le _ _))
  by_cases b : ∃ i ∈ Enum.elems, ev H (short C (pt i)) = none
  · rw [ind_true b]; exact Rat.le_trans (by rw [Rat.zero_add]; exact F1 H) (Rat.add_le_add_right.2 (G0 H))
  · rw [ind_false b, Rat.add_zero]; exact h H fun i => Option.ne_none_iff_exists'.1 fun e => b ⟨i, Enum.complete i, e⟩

/-! ### The part of the scheme that the two versions share -/

/-- The two functions agree on the fixed hashes. -/
def Like (H H' : Hash C.P.M) : Prop := ∀ q : Query, isRandom q.tag = false → q.tag ≠ .Hlbl → H q = H' q

theorem Like.hash (h : Like H H') (t) (h1 : isRandom t = false := by decide) (h2 : t ≠ .Hlbl := by decide) :
    ∀ x n, ev H (C.hash t x n) = ev H' (C.hash t x n) := fun x n => congrArg (BitVec.setWidth n) (h ⟨t, x⟩ h1 h2)
theorem Like.uhash (h : Like H H') (iv) : ev H (C.uhash iv) = ev H' (C.uhash iv) := by
  unfold Ctx.uhash; split; rfl; exact h.hash .H0 rfl nofun _ _
theorem Like.h5 (h : Like H H') (iv e l) : ev H (C.h5 iv e l) = ev H' (C.h5 iv e l) := h.hash .H5 rfl nofun _ _
theorem Like.coms (h : Like H H') (l) : ev H (C.hashComs l) = ev H' (C.hashComs l) := by
  have := h.hash .H1
  simp only [hashComs, ev_bind, ev_mapList, this]
theorem Like.recon (h : Like H H') (iv uh δ a b c d) : ev H (C.reconstruct iv uh δ a b c d) = ev H' (C.reconstruct iv uh δ a b c d) := by
  simp only [reconstruct, bind_eq, pure_eq, ev_bind, ev_pure, ev_mapList, h.coms, h.h5]

theorem Like.presig (h : Like H H') {pk} (hl : ev H (C.label pk) = ev H' (C.label pk)) (k) : presigOf H k pk = presigOf H' k pk := by
  have a := h.hash .H4; have b := h.hash .H21; have c := h.hash .H22
  funext x
  simp only [presigOf, preSign, bind_eq, pure_eq, ev_bind, ev_pure, ev_mapList, h.coms, h.h5, h.uhash, hl, a, b, c]

theorem like_withLabel (lbl) : Like H (withLabel C H lbl) := fun _ _ h => (ite_eq_right h).symm

theorem ev_withLabel (lbl pk) : ev (withLabel C H lbl) (C.label pk) = lbl := by
  show (lbl.setWidth C.P.M).setWidth _ = lbl
  rw [BitVec.setWidth_setWidth_of_le _ (by unfold Params.M; omega), BitVec.setWidth_eq]

def seedsOf (a : C.Ans) : Seeds C := ((a.setWidth (C.P.lam + 128)).extractLsb' 0 _, (a.setWidth (C.P.lam + 128)).extractLsb' C.P.lam _)

def signWith (G : Bits → Prog C.O (Option (C.Key × BitVec 32))) (H H' : Hash C.P.M) (k : C.Key) (pk : PK C.P) (x : Seeds C) :=
  (ev H (G (stem C (presigOf H' k pk x)))).map (bare (presigOf H' k pk x))

theorem val_sign (h : Like H H') {pk msg} (hl : dig H pk msg = ev H' (C.label pk)) (k rho f) :
    val H (C.sign k pk msg rho) f =
      f (signWith (fun st => search C (narrow st) (2 ^ 32) 0) H H' k pk (seedsOf (H ⟨.H3, C.zH3 pk.x k (dig H pk msg) rho⟩))) := by
  have a := h.hash .H4; have b := h.hash .H21; have c := h.hash .H22
  have d : ev H (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = ev H' (C.label pk) := hl
  have e x n : ev H (C.hash .H3 x n) = (H ⟨.H3, x⟩).setWidth n := rfl
  unfold Ctx.sign
  generalize 2 ^ 32 = fuel
  simp only [bind_eq, pure_eq, val_bind, val_det H (any_hash ..), val_det H (fixed_uhash _), val_det H (fixed_hashComs _),
    grind_eq, val_det H (any_search ..)]
  rw [val_det H (det_mapList (fun _ => (fixed_h5 _ _ _).bind fun _ => (fixed_h5 _ _ _).bind fun _ => det_pure _) _)]
  simp only [signWith, stem, seedsOf, presigOf, preSign, bind_eq, pure_eq, ev_bind, ev_pure, ev_mapList, h.coms, h.h5, h.uhash, hl, a, b, c, d, e]
  generalize ev H (search C _ fuel 0) = r
  rcases r with _ | ⟨ch3, ctr⟩
  · rfl
  · simp only [val_pure, Option.map_some, bare, assemble, getD_coms, tail6]

/-- The stem that the verifier computes. -/
def stemAt (H : Hash C.P.M) (pk : PK C.P) (σ : Signature C.P) : Bits :=
  toBits (ev H (rebuild C pk σ)).1.ch2 ++ bitsK (ev H (rebuild C pk σ)).2.toList

theorem val_verify (h : Like H H') {pk msg} (hl : dig H pk msg = ev H' (C.label pk)) {σ} (hs : Shaped σ) (f) :
    val H (C.verifyBits pk msg σ.toBits) f = f ((H (narrow (stemAt H' pk σ) σ.ctr)).setWidth _ == σ.ch3) := by
  have a := h.hash .H4; have b := h.hash .H21; have c := h.hash .H22
  have d : ev H (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = ev H' (C.label pk) := hl
  have e x n : ev H (C.hash .H23 x n) = (H ⟨.H23, x⟩).setWidth n := rfl
  simp only [verifyBits, Signature.parse_toBits, Ctx.verify, hs.1, hs.2, Bool.not_true, Bool.false_eq_true, ite_false, bind_eq, pure_eq,
    val_bind, val_pure, val_det H (any_hash ..), val_det H (fixed_uhash _), val_det H (fixed_reconstruct ..), h.uhash, h.recon, a, b, c, d, e,
    stemAt, rebuild, ev_bind, ev_pure, narrow, z3, Vector.toList_append, Vector.toList_mk, List.cons_append, List.nil_append]

end Faest.BlackBox.V3
