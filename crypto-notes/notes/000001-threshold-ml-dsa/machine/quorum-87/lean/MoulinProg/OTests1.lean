import MoulinProg.OTests0
import MoulinProg.OKeep
import MoulinProg.OForm0
/-! Names of tags, late shifts and picks. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {k : Key} {w : Nat → Fq} {pub hd : Vec}

theorem PCtx.small (c : PCtx U P k w pub hd) : P.hd.K ≤ 32 := by
  have := (c.ok.K_ok c.batch.1).1
  change P.hd.K = 32 at this
  omega
theorem name_spec {nm : Vec} {r m d : Nat} {L : List (Sig.NP Int)} (hn : nm.size = 1538) (bp : Bnd pub 256) (hs : pub.size < 2 ^ 41)
    (h : r = 2 → m = L.length ∧ m ≤ 6 ∧ Has pub d (L.flatMap encChal) ∧ ∀ c ∈ L, Tern c.coeff) :
    j_name.Does O [r, m, d] [nm, pub] fun c out => (out 0).size = 1538 ∧ c ≤ 1538 ∧
      (slice (out 0) 0 c).toList = encTn (if r = 2 then .gv L else .wListed) ∧ TnOk (if r = 2 then .gv L else .wListed) := by
  have one : ∀ v, (slice (wr nm 0 v) 0 1).toList = [v] := fun v => by
    rw [toList_slice_map (by simp; omega)]; simp [rd_wr, hn]
  by_cases r2 : r = 2
  · obtain ⟨hm, hL, h, ht⟩ := h r2
    have e := h.slice
    have s := h.1
    rw [length_chals, ← hm] at e s
    rw [if_pos r2]
    vc_start
    vc
    · try subst hl
      refine ⟨by simp [hn], by omega, ?_, ?_⟩
      · rw [toList_slice_add, slice_splice_same (size_slice s) (by simp; omega), e, slice_splice_out (by omega),
          toList_slice_map (by simp; omega)]
        simp [encTn, rd_wr, hn, hm, List.range_succ]
      · exact ⟨by omega, fun c hc n hn => by have := ht c hc n hn; omega⟩
    · omega
  · rw [if_neg r2]
    vc_start
    vc
    · omega
    · exact ⟨by simp [hn], by omega, by rw [one]; rfl, trivial⟩
theorem six_eq {v : List FP} (hv : v.length = 10) : six v = tab 50 fun n => (v.getD (n / 5) 0).val / 256 ^ (n % 5) % 256 :=
  match v, hv with
  | [_, _, _, _, _, _, _, _, _, _], _ => by simp [six, tab, List.range_succ]
theorem six_spec {b x : Vec} {c : Nat} {v : List FP} (hb : b.size = 52 ∧ Bnd b 256) (hc : c < 256) (hv : v.length = 10) (hx : IsV x 10 (v.getD · 0)) :
    j_six.Does O [c] [b, x] fun _ out => (out 0).size = 52 ∧ Bnd (out 0) 256 ∧ ∀ n, n < 256 → (wr (out 0) 51 n).toList = c :: six v ++ [n] := by
  have sx := hx.size
  have sb := hb.1
  vc_start
  vc_step 1
  vc_for Bnd b 256 ∧ rd b 0 = c ∧ ∀ n, n < 5 * k → rd b (1 + n) = (v.getD (n / 5) 0).val / 256 ^ (n % 5) % 256
  · exact ⟨hb.2.wr hc, rd_wr_same (by omega), fun n hn => by omega⟩
  · have xk := hx.get (i := k) (by omega)
    vc_for Bnd b 256 ∧ rd b 0 = c ∧ ∀ n, n < 5 * k + i → rd b (1 + n) = (v.getD (n / 5) 0).val / 256 ^ (n % 5) % 256
    · exact inv
    · vc
      refine ⟨inv.1.wr (Nat.mod_lt _ (by decide)), (rd_wr_ne (by omega)).trans inv.2.1, fun n hn => ?_⟩
      by_cases e : n = 5 * k + i
      · rw [show 1 + n = 1 + 5 * k + i by omega, rd_wr_same (by omega), e, show (5 * k + i) / 5 = k by omega,
          show (5 * k + i) % 5 = i by omega, xk, Nat.pow_mul]
      · rw [rd_wr_ne (by omega)]; exact inv.2.2 n (by omega)
    · vc
      exact ⟨inv.1, inv.2.1, fun n hn => inv.2.2 n (by omega)⟩
  · vc
    refine ⟨by omega, inv.1, fun n hn => ?_⟩
    rw [six_eq hv]
    refine toList_of_rd (by simp [tab]; omega) fun z hz => ?_
    rw [size_wr] at hz
    by_cases e : z = 51
    · rw [e, rd_wr_same (by omega)]; simp [tab]
    rw [rd_wr_ne e]
    obtain rfl | ⟨z, rfl⟩ : z = 0 ∨ ∃ y, z = y + 1 := by cases z <;> simp
    · exact inv.2.1
    · have z48 : z < 50 := by omega
      rw [Nat.add_comm, inv.2.2 z (by omega), Nat.add_comm, List.cons_append, List.getD_cons_succ]
      simp [tab, List.getElem?_append_left, z48]
theorem off_bit {d : Vec} {y : Y} {n : Nat} (hd : d.toList = bytesOf y) (hn : n < 512) :
    rd d (n / 2 ^ 3) / 2 ^ (n % 2 ^ 3) % 2 ^ 1 = ((offs y (512 + n) : Int) : Fq).val := by
  rw [offs, show (512 + n - 512) / 8 = n / 2 ^ 3 by omega, show (512 + n) % 8 = n % 2 ^ 3 by omega, ← hd, getD_toList, Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : rd d (n / 2 ^ 3) / 2 ^ (n % 2 ^ 3) % 2 = 1
  · rw [if_pos ⟨by omega, by omega, decide_eq_true e⟩]; exact e
  · rw [if_neg fun g => e (of_decide_eq_true g.2.2)]
    show _ = 0
    omega
/-- The late shift, and then the commitment. -/
def shiftV (u : Nat → Fq) (y : Y) (z : Nat) : Fq := if z < 1792 then ((offs y z : Int) : Fq) else u (z - 1792)
set_option maxRecDepth 8000 in
theorem shift_eq {M : Mat} {u : Nat → Fq} {y : Y} {i j : Nat} (hi : i < 8) (hj : j < 256) :
    Sig.Pack.rd ((E2E.abar M (polyQ (shiftV u y) 0) i).coeff j).val = wShift M u y i j := by
  have e1 : Sig.Assemble.matVec M (polyQ (shiftV u y) 0) i = Sig.Assemble.matVec M (polysQ (offs y)) i :=
    Sig.sumTo_congr fun l hl => congrArg _ (Sig.NP.ext_coeff fun n hn => by
      rw [polyQ, polysQ, Sig.Assemble.ofInts, Sig.NP.coeff_ofCoeffs _ hn, Sig.NP.coeff_ofCoeffs _ hn, shiftV, if_pos (by omega), Nat.zero_add])
  have e2 : (polyQ (shiftV u y) 0 (7 + i)).coeff j = u (256 * i + j) := by
    rw [polyQ, Sig.NP.coeff_ofCoeffs _ hj, shiftV, if_neg (by rw [Nat.mul_add]; omega), show 0 + 256 * (7 + i) + j - 1792 = 256 * i + j by rw [Nat.mul_add]; omega]
  rw [wShift, E2E.abar, e1, ← e2, Lean.Grind.Semiring.add_comm (_ : Fq)]
  rfl
set_option maxRecDepth 8000 in
theorem shifted_spec {a A s d : Vec} {M : Mat} {f : Nat → Fq} {g : Y} (ha : a.size = 2048) (hA : IsA A M) (hs : s.size = 8192 ∧ Bnd s 256 ∧ Wd 4 s 0 2048 f)
    (hd : d.toList = bytesOf g) : j_shifted.Does O [] [a, A, s, d] fun _ out => IsWt (out 0) (wShift M f g) := by
  have sd : d.size = 64 := by rw [size_of_toList hd]; simp [bytesOf]
  have bd : Bnd d 256 := Pf.bnd_of_bytes hd (Pf.bytesOf_lt _)
  have sA : A.size = 14336 := Hats.size hA
  have ss := hs.1
  vc_start
  vc_for ∀ z, z < 1792 → rd y z = if z < 512 + n then ((offs g z : Int) : Fq).val else 0
  · intro z _
    rw [rd_zeros]; split
    · rw [offs, if_neg (by omega)]; rfl
    · rfl
  · vc
    intro z hz
    by_cases e : z = 512 + n
    · rw [e, rd_wr_same (by omega), if_pos (by omega), off_bit hd (by omega)]
    · rw [rd_wr_ne e, inv z hz]; split <;> split <;> first | rfl | omega
  · vc_call fun x h => ldq_spec O (y := x) (n := 2048) h hs.2.2 hs.2.1 (by omega)
    have hy : IsV (splice y 1792 y') (256 * 15) fun z => shiftV f g (0 + z) := ⟨by rw [size_splice]; omega, fun z hz => by
      beta_goal
      rw [Nat.zero_add, shiftV]; split
      · rw [rd_splice_out (by omega), inv z (by omega)]; split
        · rfl
        · rw [offs, if_neg (by omega)]; rfl
      · rw [rd_splice_in (by omega) (by omega) (by omega), h_j_ldq.get (by omega)]⟩
    vc_call fun x h => abarq O (w := x) h hA (coefs_of hy)
    have hv := isV_of h_abar
    vc_for Fill w w₀ (fun z => (wShift M f g (z / 256) (z % 256)).toNat + 512) n
    · exact Fill.start
    · have v1 := hv.get (i := n) (by omega)
      have b1 : rd u n < 8380417 := v1 ▸ val_lt (p := Fields.q) _
      vc
      refine inv.wr (by omega) ?_
      rw [h_rd14.1, v1, shift_eq (by omega) (Nat.mod_lt _ (by decide))]
    · vc
      exact ⟨inv.is (by omega), fun _ _ _ _ => Sig.Pack.rd_range _⟩
theorem evalH_bind {α β : Type} [Inhabited α] [Inhabited β] (H : Bytes → Y) (T : Skel.Prog Bytes Y α) (f : α → Skel.Prog Bytes Y β) (h : NoCoin T) :
    evalH H (T.bind f) = evalH H (f (evalH H T)) := by
  induction T with
  | ret x => rfl
  | ask x g ih => exact ih _ (h _)
  | coin d g ih => exact h.elim
theorem ask_all (H : Bytes → Y) (l : List Bytes) : NoCoin (askAll l) ∧ evalH H (askAll l) = l.map H := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons x l ih =>
    refine ⟨fun _ => ih.1.bind fun _ => trivial, ?_⟩
    rw [askAll, evalH_bind _ _ _ (show NoCoin (askH _) from fun _ => trivial), Skel.Prog.map, evalH_bind _ _ _ ih.1, ih.2]
    rfl
theorem seed_noCoin (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) : NoCoin (pickSeed E A μ ψ l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact fun _ => (ask_all (fun _ => μ) _).1.bind fun _ => ih.bind fun _ => trivial
theorem pickSeed_eq (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) : evalH o.H (pickSeed o.E A μ ψ l) =
    l.map fun x => selH o (pickPts A μ (wShift A x.1 (o.H (gPt ψ x.2)))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [pickSeed, evalH_bind _ _ _ (show NoCoin (askH _) from fun _ => trivial), evalH_bind _ _ _ (ask_all o.H _).1, Skel.Prog.map,
      evalH_bind _ _ _ (seed_noCoin _ _ _ _ _), ih, (ask_all o.H _).2]
    rfl
theorem mapM_eq {α : Type} : ∀ {l : List (Option α)} {r : List α}, l.mapM id = some r ↔ l = r.map some
  | [], r => by cases r <;> simp
  | none :: l, r => by cases r <;> simp
  | some a :: l, r => by
    have ih := fun r => @mapM_eq α l r
    cases e : l.mapM id with
    | none => cases r with
      | nil => simp [e]
      | cons b r => simp [e, ← ih]
    | some s => cases r with
      | nil => simp [e]
      | cons b r => simp [e, ← ih]
theorem mapM_some {α : Type} : ∀ {l : List (Option α)}, (l.mapM id).isSome ↔ ∀ x ∈ l, x ≠ none
  | [] => by simp
  | none :: l => by simp
  | some a :: l => by
    have ih := @mapM_some α l
    cases e : l.mapM id <;> simp_all
theorem has_chals {a : Vec} : ∀ (L : List (Sig.NP Int)) (d : Nat), d ≤ a.size → (∀ j (hj : j < L.length), Has a (d + 256 * j) (encChal L[j])) →
    Has a d (L.flatMap encChal)
  | [], _, h, _ => has_iff.2 ⟨h, nofun⟩
  | c :: L, d, _, g => by
    have g0 : Has a d (encChal c) := g 0 (by simp)
    have s := g0.1
    rw [List.flatMap_cons, has_append, length_encChal] at *
    exact ⟨g0, has_chals L _ s fun j hj => by have := g (j + 1) (by simpa using hj); rwa [show d + 256 * (j + 1) = d + 256 + 256 * j by omega] at this⟩
theorem length_flatP {α : Type} (l : List (α × α)) : (flatP l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [flatP, List.flatMap_cons, List.length_append, ← flatP, ih, List.length_cons (as := l)]; simp; omega
theorem has_pairs {a : Vec} : ∀ (L : List (Sig.NP Int × Sig.NP Int)) (d : Nat), d ≤ a.size →
    (∀ j (hj : j < L.length), Has a (d + 512 * j) (encChal L[j].1 ++ encChal L[j].2)) → Has a d ((flatP L).flatMap encChal)
  | [], _, h, _ => has_iff.2 ⟨h, nofun⟩
  | c :: L, d, _, g => by
    have g0 : Has a d (encChal c.1 ++ encChal c.2) := g 0 (by simp)
    have s := g0.1
    have l2 : (encChal c.1 ++ encChal c.2).length = 512 := by rw [List.length_append, length_encChal, length_encChal]
    have e : (flatP (c :: L)).flatMap encChal = (encChal c.1 ++ encChal c.2) ++ (flatP L).flatMap encChal := by simp [flatP]
    rw [e, has_append, l2]
    rw [l2] at s
    exact ⟨g0, has_pairs L _ s fun j hj => by have := g (j + 1) (by simpa using hj); rwa [show d + 512 * (j + 1) = d + 512 + 512 * j by omega] at this⟩
theorem picks_spec (T : Tied O o) {a : Vec} {e d : Nat} {μ : Y} {ψ : List FP} (c : PCtx U P k w pub hd) (h : Ent U P V I pub e)
    (hm : Has pub (e + 72) (bytesOf μ)) (hd : 26880 ≤ d ∧ d + 2048 ≤ 108800) (hψ : ψ.length = 10) (ha : IsV a 10 (ψ.getD · 0)) :
    j_picks.Does O [e, d] [pub, a] fun r out => r = bit (picksW o k w μ ψ I).isSome ∧ Picked d (picksW o k w μ ψ I) pub (out 0) ∧
      ∀ l, picksW o k w μ ψ I = some l → l.length = 2 * (nonces I).length := by
  have hK := c.small
  have sz := c.size
  have bp := c.bnd
  have hu := c.wpub
  have he := h.at'
  have hn := h.shape.2.2.1
  have eρ : (slice pub 1 32).toList = rhoBytes k.ρ := by have := c.rho.slice; rwa [show (rhoBytes k.ρ).length = 32 by simp [rhoBytes, tab]] at this
  have eμ : (slice pub (e + 72) 64).toList = bytesOf μ := by have := hm.slice; rwa [show (bytesOf μ).length = 64 by simp [bytesOf]] at this
  have e2 := h.set.1
  have rI : ∀ j (hj : j < (nonces I).length), rd pub (e + 24 + j) = (nonces I)[j] ∧ (nonces I)[j] < P.hd.K := fun j hj =>
    ⟨has_at h.set.2.2.2.1 hj, h.small.1 _ (List.getElem_mem _)⟩
  rw [picksW, pickSeed_eq]
  generalize hos : List.map _ (List.zipIdx _) = os
  have lo : os.length = (nonces I).length := by rw [← hos]; simp
  have ro : ∀ j (hj : j < (nonces I).length), os[j]? = some (selH o (pickPts (o.E.xa k.ρ) μ
      (wShift (o.E.xa k.ρ) (fun m => w (2048 * (nonces I)[j] + m)) (o.H (gPt ψ j))))) := fun j hj => by
    rw [← hos]; simp [hj]
  clear hos c h
  generalize nonces I = N at *
  vc_start
  vc_step 1
  rw [eρ, T.xa] at h_expandA
  vc_call fun x h => offsets.spec O x _ _ h h_expandA
  vc_step 1
  vc_call six_spec O (b := zeros 52) ⟨size_zeros, Bnd.zeros (by decide)⟩ (show 255 < 256 by decide) hψ ha
  vc_step 1
  vc_for Bnd pub 256 ∧ (∀ z, z < d ∨ d + 512 * k ≤ z → rd pub z = rd pub₀ z) ∧
    (∀ j y, j < k → os[j]? = some (some y) → Has pub (d + 512 * j) (encChal y.1 ++ encChal y.2) ∧ Tern y.1.coeff ∧ Tern y.2.coeff) ∧
    ok = bit (∀ j, j < k → os[j]? ≠ some none) ∧ (Bnd b 256 ∧ ∀ n, n < 256 → (wr b 51 n).toList = 255 :: six ψ ++ [n]) ∧
    Bnd c 256
  · exact ⟨bp, fun _ _ => rfl, fun _ _ h => by omega, (bit_pos fun _ h => by omega).symm, h_j_six.2, Bnd.zeros (by decide)⟩
  · obtain ⟨bq, kp, hs, eo, hb, bc⟩ := inv
    have e2' : rd pub (e + 2) = N.length := (kp _ (by omega)).trans e2
    vc_split
    · have hk : k < N.length := by omega
      have e8 : rd pub (e + 24 + k) = N[k] := (kp _ (by omega)).trans (rI k hk).1
      have lt := (rI k hk).2
      have r1 := ro k hk
      generalize N[k] = x at e8 lt r1
      have ml : 2048 * (x + 1) ≤ 2048 * P.hd.K := Nat.mul_le_mul_left _ lt
      vc_step 2
      have ey : y.toList = bytesOf (o.H (gPt ψ k)) := by
        rw [xof_y, hb.2 k (by omega), Pf.stream_64, T.H _ (by rw [six_eq hψ]; simp [tab])]; rfl
      have hw : Wd 4 (slice pub (139552 + 8192 * x) 8192) 0 2048 fun m => w_0 (2048 * x + m) := by
        have a1 := (((w4_iff.1 hu).sub (k := 2048 * x) (m := 2048) (by omega)).keep (b := pub) (by omega) fun z _ _ => kp z (by omega)).slice
          (u := 139552 + 8192 * x) (l := 8192) (by omega) (by omega) (by omega)
        rwa [show 108800 + 30752 + 4 * (2048 * x) - (139552 + 8192 * x) = 0 by omega] at a1
      vc_call fun z h => shifted_spec O (a := z) h h_expandA ⟨size_slice (by omega), bq.slice, hw⟩ ey
      vc_call pick_spec O T sz_c bc h_offsets h_j_shifted eμ
      obtain ⟨s1, s2, hp⟩ := h_j_pick
      generalize selH o _ = ev at r1 hp
      have fin : ∀ ok', ok' = bit ((∀ j, j < k → os[j]? ≠ some none) ∧ ev ≠ none) →
          Bnd (splice pub (d + 512 * k) c) 256 ∧ (∀ z, z < d ∨ d + 512 * (k + 1) ≤ z → rd (splice pub (d + 512 * k) c) z = rd pub_0 z) ∧
          (∀ j y, j < k + 1 → os[j]? = some (some y) → Has (splice pub (d + 512 * k) c) (d + 512 * j) (encChal y.1 ++ encChal y.2) ∧ Tern y.1.coeff ∧ Tern y.2.coeff) ∧
          ok' = bit (∀ j, j < k + 1 → os[j]? ≠ some none) ∧ (Bnd (wr b 51 k) 256 ∧ ∀ n, n < 256 → (wr (wr b 51 k) 51 n).toList = 255 :: six ψ ++ [n]) ∧
          Bnd c 256 := fun ok' e' => by
        refine ⟨bq.splice s2, fun z hz => (rd_splice_out (by omega)).trans (kp z (by omega)), fun j y hj g => ?_, e'.trans (bit_congr ?_),
          ⟨hb.1.wr (by omega), fun n hn => by rw [wr_wr]; exact hb.2 n hn⟩, s2⟩
        · by_cases ej : j = k
          · subst ej
            rw [r1] at g
            cases Option.some.inj g
            exact ⟨hp.2.1 ▸ Has.splice (by omega), hp.2.2⟩
          · have := hs j y (by omega) g
            exact ⟨this.1.keep size_splice fun z _ h2 => rd_splice_out (by rw [List.length_append, length_encChal, length_encChal] at h2; omega), this.2⟩
        · refine ⟨fun g j hj => ?_, fun g => ⟨fun j hj => g j (by omega), fun z => g k (by omega) (z ▸ r1)⟩⟩
          by_cases ej : j = k
          · rw [ej, r1]; exact fun z => g.2 (Option.some.inj z)
          · exact g.1 j (by omega)
      cases ev with
      | none =>
        have hp : got = 0 := hp
        vc_split
        · vc
          exact fin _ (bit_neg fun g => g.2 rfl).symm
        · omega
      | some z =>
        have g0 : got = 1 := hp.1
        vc_split
        · omega
        · vc
          exact fin _ (eo.trans (bit_congr ⟨fun g => ⟨g, nofun⟩, And.left⟩))
    · vc
      have no : os[k]? = none := List.getElem?_eq_none (by omega)
      refine ⟨bq, fun z hz => kp z (by omega), fun j y hj g => hs j y ?_ g, eo.trans (bit_congr ⟨fun g j hj => ?_, fun g j hj => g j (by omega)⟩), hb, bc⟩
      · by_cases ej : j = k
        · rw [ej, no] at g; cases g
        · omega
      · by_cases ej : j = k
        · rw [ej, no]; nofun
        · exact g j (by omega)
  · obtain ⟨bq, kp, hs, eo, -⟩ := inv
    vc
    refine ⟨eo.trans (bit_congr ?_), ⟨⟨by omega, bq⟩, fun l hl => ?_, fun z hz => kp z (by omega)⟩, fun l hl => ?_⟩
    · rw [Option.isSome_map, mapM_some]
      exact ⟨fun g x hx z => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact g j (by omega) (by rw [List.getElem?_eq_getElem hj, z]), fun g j _ z => g _ (List.mem_of_getElem? z) rfl⟩
    · obtain ⟨ys, h1, rfl⟩ := Option.map_eq_some_iff.1 hl
      rw [mapM_eq] at h1
      have at' : ∀ j (hj : j < ys.length), Has pub (d + 512 * j) (encChal ys[j].1 ++ encChal ys[j].2) ∧ Tern ys[j].1.coeff ∧ Tern ys[j].2.coeff :=
        fun j hj => hs j _ (by rw [h1, List.length_map] at lo; omega) (by rw [h1]; simp [hj])
      refine ⟨has_pairs _ _ (by omega) fun j hj => (at' j hj).1, fun x hx => ?_⟩
      obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (at' j hj).2.1
      · rw [List.mem_singleton.1 hx]; exact (at' j hj).2.2
    · obtain ⟨ys, h1, rfl⟩ := Option.map_eq_some_iff.1 hl
      rw [mapM_eq] at h1
      rw [h1, List.length_map] at lo
      rw [length_flatP, lo]
end Threshold.JPf
