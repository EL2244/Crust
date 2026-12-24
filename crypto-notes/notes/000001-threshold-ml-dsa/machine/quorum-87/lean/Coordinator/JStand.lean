import Coordinator.JSheet
import Coordinator.JRun
import Coordinator.JStandA
import Honest.BEnd
/-! The outcome on the values of the stores. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit}
  {O : Oracle} {o : Ops} {c : Docket} {w : World Store} {G : Nat → Option SP} {s : Sheet} {k : Key} {X : List Nat}

noncomputable def spotOf (o : Ops) (c : Docket) (w : World Store) (X : List Nat) (k : Key) (j : Nat) : Docket.Spot :=
  let s := sheetOf c k; let A := o.E.xa k.ρ; let y := o.H (gPt (c.seed w X) j); let wt := wShift A (s.w j) y
  ⟨y, wt, pickPts A (s.mu o) wt, (pickPts A (s.mu o) wt).map fun u => o.E.chal (o.H u)⟩
theorem spot_gives (hO : Tied O o) (j : Nat) : Gives O (c.spot w X (o.E.xa k.ρ) ((sheetOf c k).mu o) j) (spotOf o c w X k j) := by
  have l : (gPt (c.seed w X) j).length ≠ 64 := by
    have e : (six (c.seed w X)).length = 50 := by
      rw [six, length_flat (n := 5) fun _ _ => PB.Alg.tab_len .., Docket.seed, PB.Alg.tab_len]
    simp only [gPt, List.length_cons, List.length_append, List.length_nil, e]; decide
  unfold Docket.spot
  rw [Gives, hO.H _ l]
  refine Gives.map (Orc.gives_mapM (g := fun u => o.E.chal (o.H u)) _ fun u hu => ?_) _
  obtain ⟨κ, -, rfl⟩ := List.mem_map.1 hu
  rw [Gives, hO.H _ (by rw [List.length_append, length_bytesOf, Orc.length_w1]; omega), Env.chal, ← Hon.asm_cut, ← hO.sib]
  exact Prog.gives_challenge ..
theorem spot_budget (A : Mat) (μ : Y) (j : Nat) : (c.spot w X A μ j).Budget (fun _ => 1) 256 := by
  refine ⟨by dsimp only; decide, fun y => Orc.budget_map (Skel.Prog.Budget.mono (Orc.budget_mapM (k := 7) (fun u => ?_) _) ?_) _⟩
  · exact ⟨by dsimp only; decide, fun _ => Orc.budget_map (Orc.sampleInBall_budget _) _⟩
  · rw [pickPts, List.length_map, best32, List.length_take]; dsimp only; omega
theorem spot_noCoin (A : Mat) (μ : Y) (j : Nat) : NoCoin (c.spot w X A μ j) := fun _ => by
  refine NoCoin.bind (Orc.noCoin_mapM (fun u => ?_) _) fun _ => trivial
  exact fun _ => NoCoin.bind (Orc.sampleInBall_noCoin _) fun _ => trivial
theorem at0_eq {p : Nat} [FermatPrime p] (hp : 256 < p) (hs : c.Has (sheetOf c k)) (nd : X.Nodup) {f : Nat} (hf : f < X.length) {H : List Place}
    {fam : Place → Zp p} {v : Zp p} (fit : Fit placePt f H fam v) {m y : Nat} (h : ∀ n ∈ X, n < (sheetOf c k).S.length ∧
      (sheetOf c k).at n ∈ H ∧ ∃ z, c.partySlots w n = some z ∧ num (cut z.2 y m) = (fam ((sheetOf c k).at n)).val) : c.at0 w X p m y = v := by
  obtain ⟨-, -, -, lt, -, -, -, a, -⟩ := has_facts hs
  generalize sheetOf c k = s at *
  have b : ∀ n ∈ X, (c.who n).2 < 128 := fun n hn => (a n (h n hn).1).1 ▸ lt _ (a n (h n hn).1).2.1
  obtain ⟨g, g1, g2, g3⟩ := fit
  refine (Fit.eq_interp (d := f) (Distinct.of_inj nd fun i hi j hj e => ?_) hf ⟨g, g1, fun n hn => ?_, g3⟩).symm
  · have := nat_inj (by have := b i hi; omega) (by have := b j hj; omega) e
    have e' : s.at i = s.at j := Fin.ext (by rw [← (a i (h i hi).1).1, ← (a j (h j hj).1).1]; omega)
    rw [← (a i (h i hi).1).2.2, e', (a j (h j hj).1).2.2]
  · obtain ⟨l, m1, z, e1, e2⟩ := h n hn
    have := b n hn
    rw [e1, Option.getD_some, cut_is, e2, JPf.nat_val, g2 _ m1, placePt, ← (a n l).1, Nat.mod_eq_of_lt this]
/-- The store at position n holds the values b and the items. -/
def Has0 (o : Ops) (U : Setup) (c : Docket) (w : World Store) (s : Sheet) (b : Bat) (n : Nat) : Prop := n < s.S.length ∧ ∃ Q z rid cs k',
  c.partySlots w n = some z ∧ Lay o U Q z rid cs k' ∧ HasSlot o U s b (s.at n) Q ∧ (∀ u ∈ c.I, u ∈ Q.unused) ∧
    (U.par Q.hd).valid cs = (List.range 80).filter b.live ∧ 3 * phNo c.I + 3 ≤ ((List.range 80).filter b.live).length
theorem cut_in {b v : Bytes} {y a n : Nat} (h : cut b y v.length = v) (l : a + n ≤ v.length) : cut b (y + a) n = (v.drop a).take n := by
  rw [← h, cut, cut, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
section
variable {U : Setup} {b : Bat} (hs : c.Has (sheetOf c k)) (nd : X.Nodup) (hf : (U.par b.hd).f < X.length)
  (tr : Truth (U.par b.hd) b.x b.d b.live b.a b.ka b.fam b.kf) (h : ∀ n ∈ X, Has0 o U c w (sheetOf c k) b n)
include hs nd hf tr h
theorem at0_out {y m : Nat} (hm : m < pv) (e : ∀ Q z rid cs k', Lay o U Q z rid cs k' → (∀ u ∈ c.I, u ∈ Q.unused) →
    (U.par Q.hd).valid cs = (List.range 80).filter b.live → num (cut z.2 y 8) = (Q.out.p m).val) : c.at0 w X P 8 y = b.a.p m :=
  at0_eq (by decide) hs nd hf (tr.out.1.1 m) fun n hn =>
    let ⟨l, Q, z, _, _, _, e1, e2, e3, e4, e5, _⟩ := h n hn
    ⟨l, e3.me.2.2.2.2, z, e1, (e Q z _ _ _ e2 e4 e5).trans (congrArg Sig.ZP.val (e3.out.1 m hm))⟩
theorem seed_eq : c.seed w X = b.seed (sheetOf c k) := PB.Alg.tab_congr fun e he => by
  have p : phNo c.I < 24 := hs.req.2.2.2.1
  have lt : xb + 8192 * phNo c.I + e < pv := by unfold xb pv; omega
  have ix : (U.par b.hd).inX (xb + 8192 * phNo c.I + e) = true := by
    unfold Par.inX nPh; refine decide_eq_true ⟨by omega, by omega, by omega⟩
  rw [at0_out hs nd hf tr h lt fun Q z _ _ _ l u _ => (l.seed (phNo c.I) (u _ (shape_small hs.req.2.2.1).2.1)).1 e he, tr.out.2 _ lt]
  show (if xb + 8192 * phNo c.I + e < 3840 then _ else if xb ≤ xb + 8192 * phNo c.I + e then
    (if (U.par b.hd).inX (xb + 8192 * phNo c.I + e) = true then (b.d.ex (xb + 8192 * phNo c.I + e - xb) : FP) else 0) else _) = _
  rw [if_neg (by unfold xb; omega), if_pos (by omega), if_pos ix, show xb + 8192 * phNo c.I + e - xb = 8192 * phNo c.I + e by omega]
  rfl
omit nd tr in
theorem kits_eq : c.kits w X = b.kits (sheetOf c k) := by
  have m : X.headD 0 ∈ X := by
    cases X with
    | nil => cases hf
    | cons => exact List.mem_cons_self
  obtain ⟨-, Q, z, _, _, _, e1, e2, -, -, e5, e6⟩ := h _ m
  have v := e2.valid
  have n3 : (nonces c.I).length ≤ 3 := (shape_small hs.req.2.2.1).2.2.2
  rw [e5] at v
  rw [Docket.kits, e1, Option.getD_some, cut_is, cut_in v (by omega)]
  rfl
omit nd hf tr h in
theorem nonce_code {a : Nat} (ha : a ∈ nonces c.I) : ∃ u ∈ c.I, u < 1024 ∧ a = u % 32 :=
  let ⟨u, m, e⟩ := List.mem_map.1 ha; ⟨u, List.dropLast_subset _ m, hs.req.2.2.1.2.2.2.2.2.1 u m, e.symm⟩
theorem shares_of (ti : b.ka = keySec b.x) : c.Shares w X b.x b.d := by
  refine ⟨tr.key.1, tr.key.2.1, fun n hn => ?_, fun n hn => ?_, fun a ha n hn => ?_, fun t ht sd hd => ?_⟩
  · rw [← tr.key.2.2.2]
    exact at0_eq (by decide) hs nd hf (tr.key.2.2.1.1 n) fun i hi =>
      let ⟨l, _, z, _, _, _, e1, e2, e3, _⟩ := h i hi
      ⟨l, e3.me.2.2.2.2, z, e1, e3.out.2.2.1 ▸ e2.key.1 n hn⟩
  · rw [show (b.x n : Fq) = b.ka.q n by rw [ti]; exact (if_pos hn).symm]
    exact at0_eq (by decide) hs nd hf (tr.key.2.2.1.2 n) fun i hi =>
      let ⟨l, _, z, _, _, _, e1, e2, e3, _⟩ := h i hi
      ⟨l, e3.me.2.2.2.2, z, e1, e3.out.2.2.1 ▸ e2.key.2 n hn⟩
  · obtain ⟨u, m, lt, rfl⟩ := nonce_code hs ha
    have lo : ∀ j, j < 4488 → base (u % 32) + j < pv := fun j hj => by unfold base pv; omega
    have e : ∀ (x : Nat → Int) i, polyP (fun m => (x m : FP)) 0 i = toL (polys x i) := fun x i => PB.Alg.polyP_eq fun j _ => by rw [Nat.zero_add]
    simp only [e]
    rw [← Hon.val_u (x := b.x) tr.out.2 (Nat.mod_lt u (by decide)), u_congr (o' := b.a) _ _ fun j hj => if_pos (lo j hj)]
    refine at0_eq (by decide) hs nd hf (u_fit tr.out.1 _ _ n) fun i hi => ?_
    obtain ⟨l, Q, z, _, _, _, e1, e2, e3, e4, -⟩ := h i hi
    refine ⟨l, e3.me.2.2.2.2, z, e1, ((e2.nonce u (e4 u m) lt).1 n hn).trans ?_⟩
    rw [e3.out.2.2.2, u_congr _ _ fun j hj => e3.out.1 _ (lo j hj)]
  · rw [kits_eq hs hf h] at ht
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
    have n3 : (sheetOf c k).n ≤ 3 := (shape_small hs.req.2.2.1).2.2.2
    rw [Bat.kits, List.getElem?_take] at hj
    split at hj
    case isFalse => cases hj
    rw [List.getElem?_drop] at hj
    have mt := List.mem_filter.1 (List.mem_of_getElem? hj)
    have t80 := List.mem_range.1 mt.1
    have v : ∀ m, m < 123 → c.at0 w X P 8 (1765032 + 1968 * t + 8 * (123 * sd + m)) =
        if m = 0 then (((b.d.nonceKit t).kept sd : Int) : FP) else Sig.iv ((b.d.nonceKit t).cell sd (m - 1)) := fun m hm => by
      have lo : base t + 4488 + (123 * sd + m) < pv := by unfold base pv; omega
      have z := Hon.val_t tr.out.2 (t := 2 * t + sd) (by omega) (by rw [show (2 * t + sd) / 2 = t by omega]; exact mt.2) hm
      rw [E2E.side, show (2 * t + sd) / 2 = t by omega, show (2 * t + sd) % 2 = sd by omega, Nat.add_assoc _ _ m, Hon.lowOf_p lo] at z
      rw [← z]
      exact at0_out hs nd hf tr h lo fun Q z _ _ _ l u e =>
        (l.seed _ (u _ (shape_small hs.req.2.2.1).2.1)).2 j t (by omega) (e ▸ hj) _ (by omega)
    refine ⟨tr.mask t sd, ?_, fun m hm => ?_⟩
    · rw [show 984 * sd = 8 * (123 * sd + 0) by omega]; exact v 0 (by decide)
    · rw [show 1765040 + 1968 * t + 984 * sd + 8 * m = 1765032 + 1968 * t + 8 * (123 * sd + (m + 1)) by omega]; exact v (m + 1) (by omega)
theorem resp_of {a n : Nat} (ha : a ∈ nonces c.I) (hn : n < 1792) : c.at0 w X q 4 (1273512 + 15360 * a + 4 * n) = b.a.q (3840 * a + n) := by
  obtain ⟨u, m, lt, rfl⟩ := nonce_code hs ha
  refine at0_eq (by decide) hs nd hf (tr.out.1.2 _) fun i hi => ?_
  obtain ⟨l, Q, z, _, _, _, e1, e2, e3, e4, -⟩ := h i hi
  exact ⟨l, e3.me.2.2.2.2, z, e1, e3.out.2.1 ▸ (e2.nonce u (e4 u m) lt).2 n hn⟩
end
theorem key_poly (x : Nat → Int) {i : Nat} (hi : i < 7) : polysQ x i = polyQ (keySec x).q 0 i :=
  (PB.Alg.polyQ_eq fun j hj => by rw [Nat.zero_add]; exact if_pos (by omega)).symm
theorem stands_of (hL : Laid code Rep) (hs : c.Has (sheetOf c k)) (h : Cast c (Rep W (setup W hW) o) o (setup W hW) w G) {b : Bat}
    (hb : Base o (setup W hW) (sheetOf c k) (c.hon W) (atPlace (sheetOf c k) G) b) (nd : X.Nodup) (hf : (sheetOf c k).f < X.length)
    (hX : ∀ n ∈ X, Honest W (c.who n) ∧ ∃ Q, G n = some Q ∧ ∀ u ∈ c.I, u ∈ Q.unused)
    (ti : b.ka = keySec b.x ∧ k.t = tOf (o.E.xa k.ρ) b.x) {told : Bytes} (t : StandsS o (sheetOf c k) b told) :
    c.Stands w X (o.E.xa k.ρ) ((List.range (min (nonces c.I).length 3)).map (spotOf o c w X k)) told := by
  obtain ⟨-, -, -, -, pk, -, n3, a1, a2, -⟩ := has_facts hs
  have all : ∀ n ∈ X, Has0 o (setup W hW) c w (sheetOf c k) b n ∧ (sheetOf c k).f = ((setup W hW).par b.hd).f ∧
      Truth ((setup W hW).par b.hd) b.x b.d b.live b.a b.ka b.fam b.kf := fun n hn => by
    obtain ⟨ho, Q, g, un⟩ := hX n hn
    obtain ⟨u1, -, -, u4, -⟩ := h.up n Q g
    have l : n < (sheetOf c k).S.length := Nat.lt_of_not_le fun z => by have := (a2 n z).2; omega
    have st := h.sat n
    rw [g] at st
    obtain ⟨-, z, e1, e2, e3⟩ := st
    obtain ⟨rid, cs, k', y⟩ := hL.lay _ _ _ _ _ e2 (e3 u1) u1
    obtain ⟨p1, -, -, p4, -, -, p7⟩ := hb.par _ (a1 n l).2.1 Q (by rw [Docket.hon, ← (a1 n l).1]; exact ho)
      (by rw [atPlace, (a1 n l).2.2, g]) ⟨u1, y.up.1, cs, y.up.2.1, y.up.2.2.1⟩
    have v : ((setup W hW).par Q.hd).valid cs = (List.range 80).filter b.live := by
      rw [p1.me.1]; exact List.filter_congr fun t _ => (p1.cs cs y.up.2.1).1 t
    have r := y.codes.2 _ (un _ (shape_small hs.req.2.2.1).2.1) (Nat.le_add_right ..)
    rw [Par.nph, v, show (sheetOf c k).I = c.I from rfl] at r
    exact ⟨⟨l, Q, z, rid, cs, k', e1, y, p1, un, v, by omega⟩, p4, p7⟩
  obtain ⟨n0, m0⟩ := List.exists_mem_of_length_pos (show 0 < X.length by omega)
  obtain ⟨-, ef, tr⟩ := all n0 m0
  rw [ef] at hf
  replace all := fun n hn => (all n hn).1
  have es := seed_eq hs nd hf tr all
  have en : min (nonces c.I).length 3 = (sheetOf c k).n := Nat.min_eq_left n3
  have ep : ((List.range (sheetOf c k).n).map (spotOf o c w X k)).mapM Docket.Spot.pair = b.picks o (sheetOf c k) := by
    rw [Bat.picks, (Hon.lb_seed ..).2, zip_tab, mapM_eq, List.map_map, List.map_map, ← es]
    refine congrArg (List.mapM id) (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp, selOf, List.map_map]
    rfl
  refine ⟨b.x, b.d, k, shares_of hs nd hf tr all ti.1, pk.symm, ti.2, ?_⟩
  rw [en, ep, kits_eq hs hf all, selected_is, tests_is]
  unfold StandsS at t
  rw [← es] at t
  unfold Bat.chalIx at t
  cases e : b.picks o (sheetOf c k) with
  | none => rw [e] at t; exact ⟨t.1, fun _ _ _ g => absurd g (by dsimp only; decide)⟩
  | some L =>
    rw [e] at t ep
    rw [show (sheetOf c k).I = c.I from rfl] at t
    dsimp only at t ⊢
    generalize (Hon.selected b.x b.d (withKits c.I (b.kits (sheetOf c k)) (flatP L))).getD 6 = g at t ⊢
    refine ⟨t.1, fun z u κ g6 hz hu hκ ts => t.2 L g6 rfl ?_⟩
    have lg : g / 2 < (nonces c.I).length := by
      have := (List.getElem?_eq_some_iff.1 hz).1
      rwa [List.length_map, List.length_range] at this
    rw [mapM_eq] at ep
    have eL := congrArg (·[g / 2]?) (Hon.lb_mapM ep)
    rw [List.getElem?_map, hz, List.getElem?_map, Option.map_some, hu] at eL
    obtain ⟨u', e1, e2⟩ := Option.map_eq_some_iff.1 eL.symm
    cases e2
    rw [List.getElem?_map, List.getElem?_range (show g / 2 < (sheetOf c k).n from lg)] at hz
    cases hz
    rw [flat_at 0 L g e1]
    generalize (if g % 2 = 0 then u.1 else u.2) = ch at hκ ts ⊢
    have ec : (spotOf o c w X k (g / 2)).cs = (best32 (o.E.xa k.ρ) (spotOf o c w X k (g / 2)).wt).map
        (Hon.chalAt o k c.M.nat (spotOf o c w X k (g / 2)).wt) := List.map_map
    rw [ec] at hκ
    have eo : Hon.offsetOf o k c.M.nat (spotOf o c w X k (g / 2)).wt ch = κ := by
      rw [Hon.offsetOf, find_idx _ ch (fun _ => decide_eq_true_iff) _ hκ]; rfl
    have ma : (nonces c.I).getD (g / 2) 0 ∈ nonces c.I := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lg]; exact List.getElem_mem lg
    rw [← eo] at ts
    exact tests_congr rfl (fun n hn => by rw [resp_of hs nd hf tr all ma hn, key_poly b.x (show n / 256 < 7 by omega), ← ti.1]; rfl) ts
end Threshold.Moulin.Out
