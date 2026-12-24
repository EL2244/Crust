import MoulinProg.OForm5
import MoulinProg.OFormD
/-! The shares of b. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {U : Setup} {P : SP} {V I : List Nat} {pub hd sx ks : Vec} {e d x : Nat}

theorem Does.args' {q : Lang.Proc} {xs : List Nat} {bs : List Vec} {R : Nat → (Nat → Vec) → Prop} (h : q.Does O xs bs R) :
    ∀ xs', xs' = xs → q.Does O xs' bs R := fun _ a => a ▸ h
theorem side_facts' (c : HCtx U P hd sx) : (U.par P.hd).S.length ≤ (U.par P.hd).places.length ∧ (U.par P.hd).places.length ≤ 256 ∧
    (U.par P.hd).places.Nodup ∧ Distinct (ptZ Fields.P) (U.par P.hd).S := by
  have nd : (U.par P.hd).places.Nodup := c.sorted.imp fun h => Fin.ne_of_lt h
  refine ⟨by simp [Par.places], ?_, nd, distinct_pt Md.P (c.ok.S_sorted.imp fun h => Fin.ne_of_lt h) (.inl c.ok.S_old)⟩
  simpa using nd.length_le_of_subset (l₂ := List.finRange 256) fun x _ => List.mem_finRange x
set_option maxRecDepth 8000 in
theorem cellsum_spec {u s : Nat} {v : FP} {y : Nat} (bs : Bnd sx 256 ∧ sx.size < 2 ^ 40) (h : NonceKit U P u sx 0) (hs : s < 2)
    (hy : y = kitAt (U.par P.hd) + 1968 * u + 984 * s + 8) :
    j_cellsum.Does O [v.val, y] [sx] fun r _ => r = (bShare P.out (2 * u + s, v)).val := by
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have mp : Md 16291530649 := Md.P
  have w1 := (w8_iff.1 h).sub (k := 123 * s + 1) (m := 122) (by omega)
  rw [show 0 + kitAt (U.par P.hd) + 1968 * u + 8 * (123 * s + 1) = y by omega] at w1
  have w2 := w1.1
  have es : side (2 * u + s) = base u + 3464 + 123 * s := by
    rw [side, show (2 * u + s) / 2 = u by omega, show (2 * u + s) % 2 = s by omega]
  obtain ⟨z, hz⟩ : ∃ z, z = side (2 * u + s) := ⟨_, rfl⟩
  have w5 : Wd 8 sx y 122 fun n => P.out.p (z + 1 + n) := w1.congr fun n _ => by congr 1; omega
  obtain ⟨vv, rfl⟩ : ∃ vv, vv = v := ⟨_, rfl⟩
  have ba := valP_lt vv
  obtain ⟨b1, b2⟩ := bs
  rw [bShare, ← hz]
  clear w1 es hz hy hs h
  vc_start
  vc
  vc_for s < 16291530649 ∧ (nat s : FP) = Sig.sumTo j fun n => if rowL.Admits vv.val (2 ^ 27 * n : Nat) then P.out.p (z + 1 + n) else 0
  · exact ⟨by omega, rfl⟩
  · obtain ⟨i1, i2⟩ := inv
    have w3 := word_at w5 hi_j
    have w4 := valP_lt (P.out.p (z + 1 + j))
    vc
    vc_split
    · vc
      refine ⟨h_j_add.1, ?_⟩
      rw [h_j_add.2, i2, h_load64.1, w3, nat_val, Sig.sumTo_succ, if_pos (by rwa [h_j_admits, bit_eq_one] at hc)]
    · vc
      refine ⟨i1, ?_⟩
      rw [i2, Sig.sumTo_succ, if_neg (by rwa [h_j_admits, bit_eq_one] at hc), Lean.Grind.Semiring.add_zero]
  · vc
    rw [← inv.2, val_nat inv.1]
theorem lsum_succ (n : Nat) (f : Nat → FP) : lsum (List.range (n + 1)) f = lsum (List.range n) f + f n := by
  rw [List.range_succ, lsum_append]; simp only [lsum]; grind
theorem sides_len (ts : List Nat) : (sides ts).length = 2 * ts.length := length_rows _ 2 (fun _ => rfl) ts
theorem sides_get : ∀ (ts : List Nat) (k s : Nat), k < ts.length → s < 2 → (sides ts)[2 * k + s]? = some (2 * ts.getD k 0 + s)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | t :: ts, 0, s, _, hs => by
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  | t :: ts, k + 1, s, h, hs => by
    have := sides_get ts k s (by simpa using h) hs
    rw [show 2 * (k + 1) + s = 2 * k + s + 1 + 1 by omega, List.getD_cons_succ, ← this]; rfl
theorem side_get {ts : List Nat} {vs : List FP} {k s : Nat} (hk : k < ts.length) (hs : s < 2) (hv : vs.length = 2 * ts.length) :
    (((sides ts).zip vs).map (bShare P.out)).getD (2 * k + s) 0 = bShare P.out (2 * ts.getD k 0 + s, vs.getD (2 * k + s) 0) := by
  have l : 2 * k + s < vs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.zip, List.getElem?_zipWith, sides_get ts k s hk hs, List.getD_eq_getElem?_getD (l := vs),
    List.getElem?_eq_getElem l]
  rfl
theorem share_spec {a : Vec} {vs : List FP} {k : Nat} (c : HCtx U P hd sx) (h : Ent U P V I pub e) (ht : ∀ u ∈ kitsOf V I, NonceKit U P u sx 0)
    (ha : a.size = 10 ∧ vs.length = 2 * (nonces I).length ∧ ∀ n, n < vs.length → rd a n = (vs.getD n 0).val) (hk : k < (nonces I).length) :
    j_share.Does O [e, k] [sx, pub, hd, a] fun r _ => r = (bOf ((opensOf V I vs).map (bShare P.out)) k).val := by
  obtain ⟨r0, r3, bs⟩ := c.room
  obtain ⟨h0, h1, sp, bp⟩ := h.at'
  obtain ⟨h2, -, -, -, s28⟩ := h.set
  obtain ⟨-, n1, n4, nt, -⟩ := h.shape
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨hK, eT, eU, -⟩ := batch_places c.ok c.batch.1
  have sh := c.par.size
  have bh := c.par.bnd
  obtain ⟨B, hB⟩ : ∃ B, B = ((sides (kitsOf V I)).zip vs).map (bShare P.out) := ⟨_, rfl⟩
  rw [opensOf, ← hB]
  have lk : k < (kitsOf V I).length := by omega
  have p6 : rd pub (e + 28 + k) = (kitsOf V I)[k] := has_at s28 lk
  have p7 : (kitsOf V I).getD k 0 = rd pub (e + 28 + k) := by rw [p6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lk]; rfl
  have uk : rd pub (e + 28 + k) < (U.par P.hd).T := p6 ▸ h.small.2.1 _ (List.getElem_mem _)
  have tk := ht _ (p6 ▸ List.getElem_mem _ : rd pub (e + 28 + k) ∈ kitsOf V I)
  have g0 := side_get (P := P) (vs := vs) lk (show 0 < 2 by decide) (by omega)
  have g1 := side_get (P := P) (vs := vs) lk (show 1 < 2 by decide) (by omega)
  rw [← hB, p7] at g0 g1
  vc_start
  vc_call kitat_spec O c
  vc_step 1
  vc_call Does.args' O (cellsum_spec O (s := 0) (v := vs.getD (2 * k + 0) 0) ⟨bs, r3⟩ tk (by decide) rfl) _ (by rw [a3 (2 * k) (by omega), hy, h_j_kitat]; rfl)
  have c0 := h_j_cellsum
  vc_call Does.args' O (cellsum_spec O (s := 1) (v := vs.getD (2 * k + 1) 0) ⟨bs, r3⟩ tk (by decide) rfl) _ (by rw [a3 (2 * k + 1) (by omega), hy, h_j_kitat])
  have c1 := h_j_cellsum
  rw [← g0] at c0
  rw [← g1] at c1
  vc_call j_sub.spec O (p := Fields.P) _ _ Md.P (c0 ▸ valP_lt _) (c1 ▸ valP_lt _)
  vc
  rw [← val_nat h_j_sub.1, h_j_sub.2, c0, c1, nat_val, nat_val]; rfl
end Threshold.JPf
