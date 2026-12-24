import MoulinProg.CKD
/-! What all replies of the check of a key generation share. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
set_option maxRecDepth 4000
structure PreK (R : Par) (i : Place) (f : OffK) (hd px sx d : Vec) : Prop where
  sd : d.size = 11
  dv : rd d 7 = f.oc ∧ rd d 8 = f.pc ∧ rd d 10 = R.M2
  pw : True ∧ True ∧ True ∧ True ∧ 1 ≤ R.M2 ∧ R.M2 ≤ 6655
  k : rd hd 3 ≤ 63 ∧ 9 ≤ R.k ∧ R.k ≤ 15
  kk : 17 = R.k + 2
  room : f.a + 8 * R.nsm + 96 * (1944 + 2 * R.M2 + 4) ≤ f.oc ∧ f.oc + 96 * (1944 + 6 * R.M2 + 8) ≤ word hd 288 ∧
    word hd 288 ≤ sx.size ∧ sx.size < 2 ^ 40 ∧ f.pc + 320 ≤ px.size ∧ px.size < 2 ^ 40
  deal : (bit (rd hd 10 ≤ 2 * rd hd 3) = 0 ∨ ¬ rd hd 10 ≤ 2 * rd hd 3 → i ∉ R.D) ∧ (bit (rd hd 10 ≤ 2 * rd hd 3) ≠ 0 ∨ rd hd 10 ≤ 2 * rd hd 3 → i ∈ R.D)
def PostK (R : Par) (i : Place) (f : OffK) (v : View) (ts : List Reply) (x : Reply) (mx : Nat) (hd px sx res : Vec) (r : Nat) (px' sx' res' : Vec) : Prop :=
  Leaves f.oc f.pc px sx px' sx' ∧ res'.size = 4 ∧ (r = 1 ∨ r = 2) ∧ (r = 2 ↔ R.testKB (ts.map (·.com)) x.com) ∧
    (r = 2 → CkK R i f (R.shP v i ts) ((ts ++ [x]).map (·.com)) px' sx' ∧ Wrote (R.sendKB v i (ts ++ [x])) [] (rd res 0) mx hd sx' res')
theorem PostK.go {R i f v ts x mx hd px sx res r px' sx' res'} (L : Leaves f.oc f.pc px sx px' sx') (e : r = 2) (t : R.testKB (ts.map (·.com)) x.com)
    (C : CkK R i f (R.shP v i ts) ((ts ++ [x]).map (·.com)) px' sx') (W : Wrote (R.sendKB v i (ts ++ [x])) [] (rd res 0) mx hd sx' res') :
    PostK R i f v ts x mx hd px sx res r px' sx' res' := ⟨L, W.res.1, .inr e, ⟨fun _ => t, fun _ => e⟩, fun _ => ⟨C, W⟩⟩
theorem PostK.stop {R i f v ts x mx hd px sx res r px'} (L : Leaves f.oc f.pc px sx px' sx) (hr : res.size = 4) (e : r = 1) (t : ¬ R.testKB (ts.map (·.com)) x.com) :
    PostK R i f v ts x mx hd px sx res r px' sx res := ⟨L, hr, .inl e, ⟨fun _ => by omega, fun c => absurd c t⟩, fun _ => by omega⟩
theorem leaves_sx {oc pc px sx sx'} (b : Bnd px 256) (B : But (Out oc) sx sx') : Leaves oc pc px sx px sx' := leaves ⟨rfl, b, fun _ _ => rfl⟩ B
theorem of_bit {p : Prop} {_ : Decidable p} {b : Nat} (h : b = bit p) : b ≤ 1 ∧ (b = 1 → p) ∧ (b ≠ 1 → ¬ p) :=
  ⟨h ▸ bit_le, fun e => Classical.byContradiction fun c => by rw [bit_neg c] at h; omega, fun e c => e (h.trans (bit_pos c))⟩
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d : Vec} {f : OffK} {v : View} {ts : List Reply}
  (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : f.In R d)
  (G : LogK R i f (R.shP v i ts) (R.shQ v i ts) (R.log ((ts.map (·.com)).take R.k)) hd px sx)
include hk hp H hd' G in
theorem preK : PreK R i f hd px sx d := by
  obtain ⟨sd, ⟨-, -, -, -, -, -, -, d7, d8, d9, d10⟩, ⟨w0, w1, w2, w3, w4, w5, w6⟩, c1, kd, f3, -, f2, -⟩ := numK hk hp H.ok H.toParams hd'
  have kk := kd.1
  clear kd
  have dl := (dealer_iff H.toParams H.ok hk).1
  have g := G.high.1; have e := H.eng; have o := H.out; have r := G.room.2.2
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  unfold chkPub at r
  refine ⟨sd, ⟨d7, d8, d10⟩, ⟨w0, w1, w2, w3, w5, w6⟩, by omega, by omega, ⟨by omega, G.room.1, by omega, e.2.2.2, by omega, o.2.2⟩,
    fun c m => ?_, fun c => dl.1 (c.elim (fun c => Classical.byContradiction fun n => c (bit_neg n)) id)⟩
  rw [bit_pos (dl.2 m)] at c; have := dl.2 m; omega
include H hr h0 G in
theorem nilK : j_list.Does O [] [sx, res, hd, #[], #[]] fun _ out => But (Out f.oc) sx (out 0) ∧ Wrote {} [] (rd res 0) mx hd (out 0) (out 1) :=
  (list_spec O H hr h0 (v := .nil) ⟨rfl, nofun⟩ ⟨rfl, nofun⟩ (by decide)).mono fun _ _ h => ⟨h.1.mono fun k h => by
    have := G.room.1; unfold Out; omega, h.2⟩
variable {x : Reply} (k9 : 9 ≤ R.k)
include k9
theorem coinsK (C : CkK R i f (R.shP v i ts) (ts.map (·.com)) px sx) (h : R.k < ts.length) :
    WE px f.pc 1 (fun _ => R.coinAt ((ts ++ [x]).map (·.com)) R.k) ∧ W4 px (f.pc + 96) 32 (MM.XQ.coord (R.coinQ ((ts ++ [x]).map (·.com)))) := by
  obtain ⟨l0, -, -, -, -, -, -, cA, cQ, -⟩ := more v i x (Nat.le_of_lt h) k9
  rw [cA _ h, cQ h]; exact C.coin (by omega)
theorem coinNow {y : Vec} {e r} (h : R.k ≤ ts.length) (hr : r = ts.length) (hx : x.com.ents = e) (hy : IsV y 12 (valAt ptP R.D fun j => (e j).p)) :
    IsE XP y (R.coinAt ((ts ++ [x]).map (·.com)) r) := by
  obtain ⟨-, -, -, -, -, -, gB, -⟩ := more ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, fun _ _ _ => 0⟩ default x h k9
  unfold Par.coinAt; rw [hr, gB, hx]; exact coinE (by rw [dimP]; exact hy)
theorem quietK (h : R.k ≤ ts.length) (c : i ∉ R.D ∨ ts.length = R.k + 5) (n : ts.length ≠ R.k + 4) : R.sendKB v i (ts ++ [x]) = {} := by
  have l2 : (ts ++ [x]).length = ts.length + 1 := List.length_append
  unfold Par.sendKB; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases e : i ∉ R.D
  · rw [if_pos e]
  · have := c.resolve_left e
    rw [if_neg e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem testAt {e} (hx : x.com.ents = e) {t : Nat} (h : ts.length = R.k + t) : let eP := fun j => (e j).p; let eQ := fun j => (e j).q
    (t = 0 → (R.testKB (ts.map (·.com)) x.com ↔ FitAll ptP R.f R.D eP 0 12 ∧ FitAll ptQ R.f R.D eQ 0 32)) ∧
    (t = 1 ∨ t = 3 → R.testKB (ts.map (·.com)) x.com) ∧ (t = 2 → (R.testKB (ts.map (·.com)) x.com ↔ FitAll ptP R.f R.D eP 0 12)) ∧
    (t = 4 → (R.testKB (ts.map (·.com)) x.com ↔ FitAll ptP R.f R.D eP 0 12 ∧ ∀ j, 1 ≤ j → j ≤ R.M2 → eltAt XP (valAt ptP R.D eP) 0 ≠ natE j)) ∧
    (t = 5 → (R.testKB (ts.map (·.com)) x.com ↔ FitAll ptP R.f R.S eP 0 12 ∧ FitAll ptQ R.f R.S eQ 0 32 ∧ FitAll ptP R.f R.D eP 12 60 ∧
      eltAt XP (valAt ptP R.D eP) 12 * eltAt XP (valAt ptP R.D eP) 24 = eltAt XP (valAt ptP R.D eP) 36)) := by
  subst hx
  have l : (ts.map (·.com)).length = R.k + t := by rw [List.length_map, h]
  rw [testK k9 (by omega), l]
  exact ⟨fun _ => ⟨fun c => c.1 (by omega), fun c => ⟨fun _ => c, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩⟩,
    fun _ => ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩,
    fun _ => ⟨fun c => c.2.1 (by omega), fun c => ⟨fun _ => by omega, fun _ => c, fun _ => by omega, fun _ => by omega⟩⟩,
    fun _ => ⟨fun c => c.2.2.1 (by omega), fun c => ⟨fun _ => by omega, fun _ => by omega, fun _ => c, fun _ => by omega⟩⟩,
    fun _ => ⟨fun c => c.2.2.2 (by omega), fun c => ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => c⟩⟩⟩
theorem sendAt (hi : i ∈ R.D) {t : Nat} (h : ts.length = R.k + t) : let cs := (ts ++ [x]).map (·.com); let s := R.shP v i ts; let L := R.layout
    let lg := R.log ((ts.map (·.com)).take R.k); let c := XP.emb (R.wt ptP i)
    (t = 0 → R.sendKB v i (ts ++ [x]) = { sum := ⟨addPad v.s.p (.show (ts.length + 1 + 2)) R.D i
      (R.pts1.flatMap fun e => coords XP (c * L.term1 lg (R.coinAt cs R.k) e s)), []⟩ }) ∧
    (t = 1 → R.sendKB v i (ts ++ [x]) = { ent := ⟨coords XP (L.elt 1 s), []⟩ }) ∧
    (t = 2 → R.sendKB v i (ts ++ [x]) = { sum := ⟨addPad v.s.p (.show (ts.length + 1 + 2)) R.D i
      (R.pts2.flatMap fun ε => coords XP (c * L.term2 lg (R.coinAt cs R.k) (R.coinAt cs (R.k + 2)) ε s)), []⟩ }) ∧
    (t = 3 → R.sendKB v i (ts ++ [x]) = { ent := ⟨coords XP (L.elt 2 s), []⟩ }) := by
  obtain ⟨-, -, l2, eP, -, eL, -⟩ := more v i x (by omega : R.k ≤ ts.length) k9
  have n := not_not_intro hi
  unfold Par.sendKB; dsimp only
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg n, if_neg (by omega), if_pos (by omega), l2, eP, eL]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg n, if_neg (by omega), if_neg (by omega), if_pos (by omega), eP]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg n, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), l2, eP, eL]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg n, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), eP]
theorem gateAt (h : ts.length = R.k + 4) : R.sendKB v i (ts ++ [x]) = { ent := R.gate i ((ts ++ [x]).map (·.com)) (R.shP v i ts) (R.shQ v i ts) } := by
  obtain ⟨-, -, l2, eP, eQ, -⟩ := more v i x (by omega : R.k ≤ ts.length) k9
  unfold Par.sendKB; dsimp only
  rw [if_neg (by omega), if_pos (by omega), eP, eQ]
end
end Threshold.JPf
