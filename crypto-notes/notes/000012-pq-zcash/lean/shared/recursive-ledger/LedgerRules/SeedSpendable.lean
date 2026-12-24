import LedgerRules.StaticMemoLiveness
import LedgerRules.StaticMemoCredit
/-! Spendable from seed and public data: a single account, the static memo, the device, the node. -/
namespace LedgerRules.ChainCircuits
open Safe List
open Safe.Fam
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
local notation "GG" => upH H0 (Fam.h FF (length ch))
omit k in
/-- what the wallet credits passes Scan at its index -/
theorem credit_scan {W} [DecidableEq W] {o : Ops W} {P Hs Xs au vr} {a : Arch W (Hist.S Hs W)} {c ms n} (h : n ∈ credit o P Hs Xs au vr a c ms) :
    ∃ g ∈ found o P Xs au vr c ms, g.nt = n ∧ accept o P Hs a (pakV o au vr g.j) n = true :=
  let ⟨g, m, e⟩ := mem_map.1 (mem_eraseDups.1 h); ⟨g, (mem_filter.1 m).1, e, e ▸ (mem_filter.1 m).2⟩
omit k in
theorem single_rows {W} [DecidableEq W] {o : Ops W} {P KL d sd i LZ c en r} (e : enrol1 o P KL d sd i LZ = some (c, en)) (r0 : 0 < r) (rl : r < 2 ^ 64)
    (dl : d ≤ 64) (msg) : let sig := (⟨1, [KL (c.seed o sd)], o.H DomainTagNumber.hv [c.view o sd]⟩ : Quo W).rows o r d [0]
    en = c.tag o d sd ∧ (sig.map Row.shape = (quorum r d).shape ∧ P.ok ((quorum r d).met (val o) (c.avk o d sd) msg sig) = true) ∧
    ports (val o) msg sig ⊆ [(c.key, msg)] := by
  cases (Option.ite_none_right_eq_some.1 e).2
  obtain ⟨q1, q2, q3⟩ := quorum_full (o := o) (alg := 1) ⟨1, [KL _], _⟩ [0] msg rl dl Nat.one_le_two_pow nofun (by simp) (Nat.le_refl 1) r0 (by simp)
  exact ⟨rfl, ⟨q1, all_eq_true.2 fun c g => by rw [q2 c g, Bool.or_true]⟩, fun y g => by
    obtain ⟨_, u, rfl⟩ := q3 y g; cases mem_singleton.1 u; exact .head _⟩
omit k in
/-- shared accounts: the rows of any t members, for the premise hs of whole_live and whole_payS -/
theorem shared_rows {W} [DecidableEq W] {o : Ops W} {P KL d sd R c en r} (hP : P.Ok) (e : enrol o P KL r d sd R = some (c, en)) (rl : r < 2 ^ 64)
    (dl : d ≤ 64) (msg) {s : List Nat} (a : ∀ i ∈ s, i < R.ks.length) (t : s.length = R.t.toNat) (up : s.Pairwise (· < ·)) :
    let sig := (R.quo o).rows o r d s
    (sig.map Row.shape = (quorum r d).shape ∧ P.ok ((quorum r d).met (val o) (c.avk o d sd) msg sig) = true) ∧
    ∀ y ∈ ports (val o) msg sig, ∃ i ∈ s, y = ((R.ks.getD i (zero o, zero o)).1, msg) := by
  simp only [enrol, Roster.cks, hP.on, all_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Option.ite_none_right_eq_some] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨t0, _⟩, t1⟩, _⟩, n⟩, _⟩, _⟩, e⟩ := e
  cases e
  obtain ⟨q1, q2, q3⟩ := quorum_full (o := o) (alg := 1) (R.quo o) s msg rl dl n
    (fun z => by subst z; exact absurd (UInt64.lt_iff_toNat_lt.1 t0) (t ▸ by decide)) a (Nat.le_of_eq t.symm) (t ▸ t1) up
  exact ⟨⟨q1, all_eq_true.2 fun c g => by rw [q2 c g, Bool.or_true]⟩, q3⟩
omit k in
theorem no_section {W} [DecidableEq W] {o : Ops W} {P} (R : ChainCircuits.Reads W) {h : Hd W} (a : h.lane = zero o) (b : h.coin = 0) (c : toInt h.vbal = 0) :
    R.surplus o P h none = some 0 := by
  have : h.vbal = 0 := UInt64.toNat_inj.1 (by have := h.vbal.toNat_lt; unfold toInt at c; split at c <;> simp <;> omega)
  simp [Reads.surplus, *]
/-- Card from the seed; a note m that passes Scan at index j, at most R epochs old; coins z. Build answers, the device signs once
    under the card's key, that signature meets the policy, and at every fee up to the cap the plan lives, or a hash breaks. -/
theorem whole_seed {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) (dl : (QQ).own = false ∧ 2 ≤ (QQ).maxN ∧ (QQ).win.toNat < 2 ^ 63 ∧
      0 < (v ch.length).r ∧ ad ≤ 64) (room : ch.length + 1 < 2 ^ P.dH) {Y : PS W4} (law : Y.Law oK) (ct : Y.Sized)
    {KL sd i LZ c en} (e : enrol1 oK QQ KL ad sd i LZ = some (c, en)) {j m} {cap chg : U} (full low z) (R : ChainCircuits.Reads W4)
    (acc : accept oK P H0 (now FF ch) (pakV oK (c.avk oK ad sd) (c.view oK sd) j) m = true) (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat)
    (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) :
    let au := c.avk oK ad sd; let vr := c.view oK sd; let x := (ch.length - 1) / P.E; let live := (now FF ch).live oK P H0
    let r : PS.Ask W4 := ⟨[((0, j), m)], [], 0, cap, chg, {}, zero oK, z⟩
    let sig := (⟨1, [KL (c.seed oK sd)], (oK).H DomainTagNumber.hv [vr]⟩ : Quo W4).rows oK (v ch.length).r ad [0]
    ∃ p ys c0 j0 q t, Y.build oK QQ ((FF).Au ch.length) full low live au vr x r = some (p, ys) ∧ Y.req oK QQ full au vr x r = some (c0, j0, ys, q) ∧
      pressL oK QQ ad sd R (Y.chk oK QQ ys) c en none false p.q none = some t ∧
      ((FF).Au ch.length).ports (val oK) p.au (p.q.msg oK QQ) sig ⊆ t.1.1.2.2 ∧ ∀ fee ≤ cap.toNat,
      LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo }
        (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) p sig fee ch.length := by
  intro au vr x live r sig
  have hQ : (QQ).Ok := (FF).ok ch.length
  have ac := acc
  simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] at ac
  have : x ≤ ch.length - 1 := Nat.div_le_self ..
  have := Nat.pow_le_pow_right (n := 2) (by omega) k.base.1.d.2
  obtain ⟨⟨p, ys⟩, b⟩ := Option.isSome_iff_exists.1 (PS.sweep_answers (Au := (FF).Au ch.length) (full := full) (low := low) (live := live)
    (x := x) (z := z) (lane := zero oK) (a := (0, j)) hQ dl.1 law ct dl.2.1 ac.1.1 val'.1 val'.2 ac.2 (by have := dl.2.2.1; omega))
  have hi : ∀ y ∈ r.ins, y.2.pk = (pakV oK au vr y.1.2).pk oK QQ := fun y g => by cases mem_singleton.1 g; exact ac.1.1
  obtain ⟨c0, j0, q, _, _, a, Bt, _⟩ := PS.build_built (rg := False) hQ b hi nofun
  obtain ⟨e1, e2, _, e4, _⟩ := PS.req_inv a
  obtain ⟨rfl, hs, po⟩ := single_rows e dl.2.2.2.1 (k.each ch.length).2 dl.2.2.2.2 (p.q.msg oK QQ)
  obtain ⟨t, pr, sg⟩ := PS.build_press (ln := none) (own := false) hQ b hi
    (no_section R (PS.build_lane b) (Bt.hd.2.2.1.trans (congrArg Ext.coin e4)) (Bt.hd.1.trans e2)) nofun
  have pa : p.au = au := (Bt.au.resolve_right fun g => cons_ne_nil _ _ (e1.symm.trans g.1)).2.2
  have ln := congrArg length h.split.1.toNode.split.1.arch.2.2
  have u := P.x_hi ch.length; have := k.base.1.lag
  have wx : P.x ch.length ≤ x := Nat.div_le_div_right (Nat.sub_le ..)
  rw [← show p.au = c.avk oK ad sd from pa] at hs
  refine ⟨p, ys, c0, j0, q, t, b, a, pr, by rw [sg, if_neg (cons_ne_nil _ _)]; exact po, fun fee hf => ?_⟩
  refine whole_payS (r := r) (sig := sig) k tr hB h wi hm wd a b (Nat.le_refl _) (fun y g => ?_) (.inl rfl) (.inl rfl)
    (by rw [Nat.add_mul] at u ⊢; omega) (.inr (Nat.le_add_right_of_le wx)) hf room hs
  cases mem_singleton.1 g
  refine ⟨acc, by rw [take_of_length_le (by simpa [leavesM] using Nat.le_of_eq ln)]; exact ac.1.2, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) age)
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.whole_seed
