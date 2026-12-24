import LedgerRules.DeviceGiveStep
/-! Recovery on the same device: a note is swept from the seed alone, or from a roster and t seeds (t <= r). -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe TransparentLane LedgerRules.ChainCircuits.SingleDevice Safe.Fam
open PS hiding gd
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
  {nt : Prim} {c : Cf W4 Bytes} {KL : Nat → W4 → W4 × W4} {occ : W4 → Card W4 → SReq W4 → Bool} {T : Table W4} {B : Branch W4} {Y : Vs W4}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
variable (net chid pk Kp ad ch T B Y) in
/-- the next block's row, any file but E, and its dials -/
structure RowAt : Prop where
  row : T.at? (QQ).branch = some B ∧ B.par = QQ ∧ B.d = ad ∧ B.r = (v ch.length).r ∧ (B.cc || B.au == .e) = false
  ver : (Y, true) ∈ B.memo ∧ (∀ Z ∈ B.memo, Z.1.s.par oK = Y.s.par oK → Z = (Y, true)) ∧ Y.s.Law oK ∧ Y.Sized ∧ 3 + Y.s.wide ≤ 32768
  dial : (QQ).Wide ∧ (QQ).C ≤ (v ch.length).m ∧ (QQ).own = false ∧ (2 ≤ (QQ).C ∧ (QQ).C ≤ (QQ).maxN) ∧ (QQ).win.toNat < 2 ^ 63 ∧ ad < 64 ∧ B.r < 2 ^ 32
  room : (∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) ∧ ch.length + 1 < 2 ^ P.dH
variable (net chid pk Kp ad ch nt c KL occ T B Y) in
/-- Note m at index j of (Q, vr) is swept. Build answers; off collisions in meanC every holder's step signs; the plan lives on the signatures of any places l (plain form: chain from bytes),
    or s (spread form: any WitClean on the boxed family). Lives is as in whole_live: lane and back end willing. -/
def Swept (Q : Quo W4) (vr : W4) (j : Nat) (m : Note W4) (cap chg : U) (tl : Nat) (low : W4 → U) (z : W4) {Lb : LaneB W4} (st : St W4 (Win W4 × Ch W4) × Lb.S) : Prop :=
  let au := Q.au oK ad; let x := (ch.length - 1) / P.E; let live := (now FF ch).live oK P H0; let ks := fun a : Acct => pakV oK au vr a.2; let nk := fun j => (pakV oK au vr j).nk
  let r : PS.Ask W4 := ⟨[((0, j), m)], [], 0, cap, chg, { till := tl }, zero oK, z⟩; let key i := (Q.ks.getD i (zero oK, zero oK)).1
  let M := sweepM oK QQ au x tl cap m.v
  ∃ p ys q c0 j0, Y.req oK QQ au vr x r = some (c0, j0, ys, q) ∧ DefaultFormat.build oK QQ ((FF).Au ch.length) Y low live au vr x r [] = some (p, ys) ∧
    let q' := { q with memo := p.q.hd.memo }; let ck := buildCk oK QQ live ks x z (zero oK) q; let g := p.q.msg oK QQ
    (NC (oK).H (zero oK) (meanC oK QQ Y ys au vr chg p.q) → ∀ seed i w cd en, Holds nt KL seed oK T B Q vr i w cd en →
      give nt oK T KL c occ seed w (.pay M none (names oK 0 [m]).head?) (QQ).branch (.press cd en ys p.q none) = some (.sigs [(key i, g)] [])) ∧ ∀ fee ≤ cap.toNat,
    (∀ l : List Nat, l ≠ [] → (∀ i ∈ l, i < Q.ks.length) → Q.t.toNat ≤ l.length → l.length ≤ B.r → l.Pairwise (· < ·) → let sig := Q.rows oK B.r ad l
      (∀ y ∈ ports (val oK) g sig, ∃ i ∈ l, y = (key i, g)) ∧ ∀ Ver X D L Check xs, Safe.AllTrue FF Ver X → Tg D → AcceptedN oK P H0 (FF).sch L Lb Check xs ch st →
        LivesOr net chid pk Kp ad k ch X D L Lb Check xs st ks nk q' ck p sig fee ch.length) ∧
    ∀ s : Nat → Nat, (∀ i, s i < Q.ks.length) → (∀ i, i + 1 < Q.t.toNat → s i < s (i + 1)) → ∀ Sg D D2, WitClean (FF).boxed Sg ch D D2 → (∀ a ∈ D, (oK).H a.1 a.2 ≠ oneQuad (val oK)) →
      ancsC oK P (now FF ch).ancs ++ versC ((FF).N ch.length).sc.core ks nk q' ck p (now FF ch) [] fee ch.length ⊆ D → versS ((FF).N ch.length).sc nk p (now FF ch) [] fee ch.length ⊆ D2 →
      LivesS net chid pk Kp ad k ch Lb st nk p (p.rowsS oK QQ B.r ad Q s (tight B.r s)) (fun y => ∃ i, y = key (s i)) fee ch.length
variable (a : RowAt net chid pk Kp ad k ch T B Y) {Lb : LaneB W4} {st : St W4 (Win W4 × Ch W4) × Lb.S} (cs : ChainS (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp ad k).sch (ch.map (mb (opsQuadK net chid pk Kp))) st.1)
include a cs
/-- any account with t <= r -/
theorem note_give {Q : Quo W4} {vr j m} {cap chg : U} {tl} (low z) (t : Q.t.toNat ≤ B.r) (n : Q.ks.length ≤ 2 ^ ad) (acc : accept oK P H0 (now FF ch) (pakV oK (Q.au oK ad) vr j) m = true)
    (tt : (tl ≠ 0 ∨ (QQ).win ≠ 0) ∧ (tl = 0 ∨ ch.length ≤ tl) ∧ tl < 2 ^ 32) (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat)
    (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) : Swept net chid pk Kp ad k ch nt c KL occ T B Y Q vr j m cap chg tl low z st := by
  obtain ⟨⟨tb, eP, rfl, er, cc⟩, ⟨my, u, law, ct, sz⟩, ⟨wi, hm, ow, cn, wn, dl, rl⟩, wd, room⟩ := a
  unfold Swept; intro au x live ks nk r key M
  have hQ := (famQ net chid pk Kp B.d k).ok ch.length
  obtain ⟨-, r0, -, cp, -⟩ := at_ok tb
  have ac := acc
  simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] at ac
  have : x ≤ ch.length - 1 := Nat.div_le_self ..
  have := Nat.pow_le_pow_right (n := 2) (by omega) k.base.1.d.2
  have c1 : Vs.cells (Fam.at' (famQ net chid pk Kp B.d k) ch.length) 1 0 = 1 := by simp only [Vs.cells, Par.cells, Nat.zero_max]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  obtain ⟨⟨p, ys⟩, b⟩ := Option.isSome_iff_exists.1 (sweep_till (tl := tl) (Au := (famQ net chid pk Kp B.d k).Au ch.length) (low := low) (live := live)
    (x := x) (z := z) (lane := zero oK) (a := (0, j)) hQ ow law ct (by erw [c1, Nat.mul_one]; exact cn.2) (by erw [c1, Nat.mul_one]; exact sz) ac.1.1 val'.1 val'.2 ac.2 tt.2.2 (by change _ + (Fam.at' (famQ net chid pk Kp B.d k) ch.length).win.toNat + 1 < _; omega))
  have hi : ∀ y ∈ r.ins, y.2.pk = (pakV oK au vr y.1.2).pk oK (Fam.at' (famQ net chid pk Kp B.d k) ch.length) := fun y g => by cases mem_singleton.1 g; exact ac.1.1
  obtain ⟨c0, j0, q, all, _, a, Bt, _, tb2, _⟩ := Vs.build_built (rg := True) hQ b hi fun _ y g => by cases mem_singleton.1 g; exact val'.1
  obtain ⟨e5, e2, e3, e4, -, -, l0, vs, -, eo, lv, -⟩ := Vs.req_inv a
  have pa : p.au = au := (Bt.au.resolve_right fun g => cons_ne_nil _ _ (e5.symm.trans g.1)).2.2
  have ln := congrArg length cs.arch.2.2
  have u' := P.x_hi ch.length; have := k.base.1.lag
  have wx : P.x ch.length ≤ x := Nat.div_le_div_right (Nat.sub_le ..)
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show B.d ≤ 63 by omega)
  have sw (seed i w cd en) := sweep_give (nt := nt) (c := c) (KL := KL) (occ := occ) (seed := seed) (i := i) (w := w) (cd := cd) (en := en) hQ (opsQuad_num net chid pk Kp) tb eP cc my u law ow c1 t (by omega) (hi _ (.head _)) tt.1 b
  have ins : ∀ y ∈ r.ins, accept oK P H0 (now (famQ net chid pk Kp B.d k) ch) (pakV oK au vr y.1.2) y.2 = true ∧ (∃ l ∈ (now (famQ net chid pk Kp B.d k) ch).leaves.take ch.length, y.2.cm oK ∈ l) ∧
      min (Fam.at' (famQ net chid pk Kp B.d k) ch.length).C r.ins.length * (P.x ch.length - (now (famQ net chid pk Kp B.d k) ch).born P (y.2.cm oK)) ≤ (v ch.length).R := fun y g => by
    cases mem_singleton.1 g
    exact ⟨acc, by rw [take_of_length_le (by simpa [leavesM] using Nat.le_of_eq ln)]; exact ac.1.2, Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) age)⟩
  have ag : ch.length < (P.x ch.length + 2) * P.E := by rw [Nat.add_mul] at u' ⊢; omega
  refine ⟨p, ys, q, c0, j0, a, (sw 0 0 .new ⟨true, z, 0, 0, 0, z, z, z, z⟩ z).1, fun nc seed i w cd en => (sw seed i w cd en).2 nc, fun fee hf => ⟨fun l ne li t1 t2 up => ?_, fun s sl up Sg D D2 w one cD vD => ?_⟩⟩
  · obtain ⟨q1, q2, q3⟩ := quorum_full (o := oK) (alg := 1) Q l (p.q.msg oK (Fam.at' (famQ net chid pk Kp B.d k) ch.length)) (show B.r < _ by omega) (Nat.le_of_lt dl) n ne li t1 t2 up
    refine ⟨q3, fun Ver X D L Check xs tr hB h => ?_⟩
    have := whole_payC (r := r) (sig := Q.rows oK B.r B.d l) k tr hB h wi hm wd a b (Nat.le_refl _) ins (.inl rfl) tt.2.1 ag (.inr (Nat.le_add_right_of_le wx)) hf room
      (by rw [pa]; rw [er] at q1 q2 ⊢; exact ⟨q1, all_eq_true.2 fun c g => by rw [q2 c g, Bool.or_true]⟩)
    dsimp only [r, ks, nk] at this ⊢; exact this
  · have f := fitS Bt.ok hQ rl r0.1 (Nat.le_of_lt dl) n sl up pa (Nat.le_trans t (Nat.le_mul_of_pos_left _ (Bt.ok.cells_pos hQ).1)) p.q.hd.memo
    rw [Plan.forS, if_neg (Nat.not_lt.2 t)] at f
    rw [← show q.ins = r.ins from e5] at ins; rw [er] at f ⊢; dsimp only [r, ks, nk, key] at Bt cD vD ⊢
    exact lives_box k w cs one (append_subset.1 cD).1 wi hm wd Bt (Nat.le_refl _) ins (.inl (congrArg Ext.coin e4)) ⟨(e4 ▸ tt.2.1 : q.ext.till = 0 ∨ ch.length ≤ q.ext.till), tb2⟩ ag
      (.inr (Nat.le_add_right_of_le wx)) (e3 ▸ hf :) room (append_subset.1 cD).2 vD f
/-- Seed alone, on the same device: a note of the table's wallet; the give step gives the card, and the note is swept under it -/
theorem seed_give {seed i m bs ms} (w : (i, m) ∈ T.wallet oK H0 KL (acctSeed nt seed) P bs ms (now FF ch)) {cap chg : U} {tl} (low z)
    (tt : (tl ≠ 0 ∨ (QQ).win ≠ 0) ∧ (tl = 0 ∨ ch.length ≤ tl) ∧ tl < 2 ^ 32) (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat)
    (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) :
    let s := sub oK (acctSeed nt seed) 0 [(oK).num i]; let vr := ChainCircuits.key oK s 4 0; let Q : Quo W4 := ⟨1, [KL B.alg s], (oK).H ChainCircuits.DomainTagNumber.hv [vr]⟩
    (∃ cd en, give nt oK T KL c occ seed .new (.see 8 [(oK).num i]) (QQ).branch (.one i) = some (.card (cd, en)) ∧ Holds nt KL seed oK T B Q vr 0 (.idx i) cd en) ∧
    ∃ g ∈ DefaultFormat.found oK P T.tab bs ms (Q.au oK ad) vr, g.nt = m ∧ Swept net chid pk Kp ad k ch nt c KL occ T B Y Q vr g.j m cap chg tl low z st := by
  obtain ⟨l, g, gm, e, acc⟩ := wallet_one a.row.1 k.base.1.on w
  rw [a.row.2.2.1] at gm acc
  exact ⟨give_one a.row.1 l, g, gm, e, note_give k a cs low z (at_ok a.row.1).2.1.1 Nat.one_le_two_pow acc tt val' age⟩
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.note_give
#print axioms LedgerRules.ChainCircuits.DevicePress.seed_give
