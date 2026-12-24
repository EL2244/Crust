import LedgerRules.CellPayComplete
import LedgerRules.GiftMemo
/-! Words after the entries: device and readers strip nothing. -/
namespace LedgerRules.ChainCircuits
open List Safe PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {V : Vs W} {t : List W} {au vr : W}
def Hd.tl (h : Hd W) (t : List W) : Hd W := { h with memo := h.memo ++ t }
/-- relay's test of a one-version bundle, with the dial -/
def Vs.shapeT (P : Par) (V : Vs W) (cc : Bool) (h : Hd W) : Bool := h.n.toNat == P.C * h.As.length && h.memo.length == 3 + (V.s.wide + cc.toNat) * h.As.length
omit [DecidableEq W] in
theorem chunks_tail {k} : ∀ {n n'} {r : List W}, n * k ≤ r.length → n ≤ n' → chunks k n r <+: chunks k n' (r ++ t)
  | 0, _, _, _, _ => nil_prefix
  | n + 1, n' + 1, r, a, b => by
    rw [Nat.succ_mul] at a
    rw [chunks, chunks, take_append_of_le_length (by omega), drop_append_of_le_length (by omega)]
    exact (prefix_cons_inj _).2 (chunks_tail (by rw [length_drop]; omega) (by omega))
theorem parse_tail {X : PS W} {l m} (h : X.parse o l = some m) : ∃ es, X.parse o (l ++ t) = some (m.1, m.2 ++ es) := by
  unfold PS.parse at h; split at h
  · next r =>
    obtain ⟨e, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
    obtain ⟨es, u⟩ := chunks_tail (t := t) (n' := (r ++ t).length / X.wide) (Nat.div_mul_le_self r.length X.wide) (Nat.div_le_div_right (by simp))
    exact ⟨es, by simp only [cons_append, PS.parse, e, ite_true, u]⟩
  · cases h
theorem mine_tail {X : PS W} {h : Hd W} {m} (p : X.parse o h.memo = some m) : X.mine o P au vr (h.tl t) = X.mine o P au vr h := by
  obtain ⟨_, u⟩ := parse_tail (t := t) p
  simp only [mine, Hd.tl, u, p, Option.bind_eq_bind, Option.bind_some]
variable (on : ∀ c, P.off c = false)
include on
theorem Vs.chk_tail {ys ls} {q : SReq W} (h : V.chk o P ys au vr q = some ls) : V.chk o P ys au vr { q with hd := q.hd.tl t } = some ls := by
  obtain ⟨m, l, a, b, c, d, e, f⟩ := (Vs.chk_iff on).1 h
  obtain ⟨es, u⟩ := parse_tail (t := t) a
  refine (Vs.chk_iff on).2 ⟨_, l, u, b, fun n g => mine_tail a ▸ c n g, d, fun x g => ?_, f⟩
  have := e x g
  simp only [isMine, mine_tail a] at this ⊢
  split; · simpa [*] using this
  split; · simpa [*] using this
  simp only [*, ite_false, Bool.false_eq_true] at this
  obtain X | X := V
  · obtain ⟨y, i, j, k⟩ := (PS.line_iff on).1 this; exact (PS.line_iff on).2 ⟨y, i, { j with mem := mem_append_left _ j.mem }, k⟩
  · obtain ⟨y, i, j, k⟩ := (PD.line_iff on).1 this; exact (PD.line_iff on).2 ⟨y, i, { j with mem := mem_append_left _ j.mem }, k⟩
theorem Vs.chkF_tail {ys gs ls} {F : FReq W} (h : V.chkF o P ys gs au vr F = some ls) : V.chkF o P ys gs au vr { F with q.hd := F.q.hd.tl t } = some ls := by
  simp only [Vs.chkF, Option.bind_eq_bind, Option.bind_eq_some_iff, mapM_zip] at h ⊢
  obtain ⟨m, a, l, b, l', ⟨c, d⟩, r⟩ := h
  obtain ⟨es, u⟩ := parse_tail (t := t) a
  refine ⟨_, u, l, Vs.chk_tail on b, l', ⟨c, fun x g => ?_⟩, r⟩
  have := d x g
  simp only [Vs.gift, on, Option.bind_eq_bind, Option.bind_eq_some_iff, PS.gd, Bool.false_or, Bool.and_eq_true, contains_iff_mem, map_append] at this ⊢
  obtain ⟨y, i, _, j, k⟩ := this
  cases V <;> exact ⟨y, i, (), ⟨j.1, mem_append_left _ j.2⟩, k⟩
omit on
theorem Vs.build_tail (hP : P.Ok) {Au low live x r p ys} (h : V.build o P Au low live au vr x r = some (p, ys)) {cc : Bool} (l : t.length = cc.toNat * p.q.hd.As.length)
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P) {rg : Prop} (hv : rg → ∀ y ∈ r.ins, y.2.v ≤ P.MAX) : let p' := p.withMemo (p.q.hd.memo ++ t)
    V.shapeT P cc p'.q.hd = true ∧ ∃ ck j q all f, V.req o P au vr x r = some (ck, j, ys, q) ∧
      Built o P Au (fun a => pakV o au vr a.2) (fun j => (pakV o au vr j).nk) x { q with memo := p'.q.hd.memo }
        (buildCk o P live (fun a => pakV o au vr a.2) x r.z r.lane q) p' all f rg ∧ p'.q.hd.till.toNat < 2 ^ 32 ∧ (V.chk o P ys au vr p'.q).isSome = true := by
  obtain ⟨ck, j, q, all, f, a, B, z, u, k⟩ := Vs.build_built hP h hi hv
  have s : V.shape P p.q.hd = true := by
    simp only [Vs.build, Option.bind_eq_bind, Option.bind_eq_some_iff, PS.gd, Bool.and_eq_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, g, rfl, _⟩ := h; exact g.1.2
  simp only [Vs.shape, Bool.and_eq_true, beq_iff_eq] at s
  have : cc.toNat * p.q.hd.As.length ≤ V.s.wide * p.q.hd.As.length := Nat.mul_le_mul_right _ (by have := cc.toNat_le; unfold PS.wide; omega)
  obtain ⟨ls, k⟩ := Option.isSome_iff_exists.1 k
  exact ⟨by simp [Vs.shapeT, Plan.withMemo, s, l, Nat.add_mul, Nat.add_assoc], ck, j, q, all, f, a, B.withMemo _ _ (by show (_ ++ t).length < _; rw [length_append]; omega), u,
    Option.isSome_iff_exists.2 ⟨ls, Vs.chk_tail hP.on k⟩⟩
theorem Vs.press_tail (hP : P.Ok) {Au low live x r p ys d sd} {c : Card W} (h : V.build o P Au low live (c.avk o d sd) (c.view o sd) x r = some (p, ys))
    {cc : Bool} (l : t.length = cc.toNat * p.q.hd.As.length) (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (c.avk o d sd) (c.view o sd) y.1.2).pk o P) {R : ChainCircuits.Reads W} {y s ln own} :
    let p' := p.withMemo (p.q.hd.memo ++ t); R.surplus o P p'.q.hd y = some s → (∀ u ∈ y, R.dig u ≠ zero o) → ∃ z,
    pressL o P d sd R (V.chk o P ys) c (c.tag o d sd) ln own p'.q y = some z ∧ z.1.1.2.2 = if r.ins = [] then [] else [(c.key, p'.q.msg o P)] := by
  intro p' e nz
  obtain ⟨_, _, _, q, _, _, a, B, _, k⟩ := Vs.build_tail (rg := False) hP h l hi nofun
  have e1 := (Vs.req_inv a).1
  obtain ⟨ls, k⟩ := Option.isSome_iff_exists.1 k
  have z : y.all (R.dig · != zero o) = true := (Option.all_eq_true ..).2 fun u m => bne_iff_ne.2 (nz u m)
  split
  · obtain ⟨t, a, b⟩ := press_deposit (ln := ln) hP B (e1.trans ‹_›) k (Vs.chk_len hP.on k) e
    exact ⟨_, by rw [pressL, a, z, Bool.or_true]; rfl, b⟩
  · obtain ⟨t, a, b⟩ := pressN_ok (ln := ln) hP B rfl (fun g => ‹¬ _› (e1.symm.trans g)) k (Vs.chk_len hP.on k) e
    exact ⟨_, by rw [pressL, a, z, Bool.or_true]; rfl, b⟩
end
open Safe.Fam
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
theorem whole_payT {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) {Y : Vs W4} {Au' low live au vr x r p ys sig fee n c j q}
    (a : Y.req oK QQ au vr x r = some (c, j, ys, q))
    (b : Y.build oK QQ Au' low live au vr x r = some (p, ys)) {w} {cc : Bool} (lw : w.length = cc.toNat * p.q.hd.As.length) (le : n ≤ ch.length)
    (ins : ∀ y ∈ r.ins, accept oK P H0 (now FF ch) (pakV oK au vr y.1.2) y.2 = true ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧
      min (QQ).C r.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : r.ext.coin = 0 ∨ ∀ y ∈ Safe.bodies (ch.map (·.1)), y.coin ≠ r.ext.coin) (till : r.ext.till = 0 ∨ ch.length ≤ r.ext.till)
    (age : ch.length < (P.x n + 2) * P.E) (win : (QQ).win = 0 ∨ P.x n ≤ x + (QQ).win.toNat) (hfee : fee ≤ r.cap.toNat)
    (room : ch.length + 1 < 2 ^ P.dH)
    (hs : sig.map Row.shape = ((FF).Au ch.length).shape ∧ (QQ).ok (((FF).Au ch.length).met (val oK) p.au ((p.withMemo (p.q.hd.memo ++ w)).q.msg oK QQ) sig) = true) :
    LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo ++ w }
      (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) (p.withMemo (p.q.hd.memo ++ w)) sig fee n := by
  obtain ⟨_, _, _, _, _, _, a', Bt, t, _⟩ := Vs.build_tail (rg := ∀ y ∈ r.ins, y.2.v ≤ P.MAX) ((FF).ok _) b lw (fun y m => by
    have := (ins y m).1
    simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1) id
  cases a.symm.trans a'
  obtain ⟨e1, _, e3, e4, _⟩ := Vs.req_inv a
  rw [← e1] at ins Bt; rw [← e4] at coin till; rw [← e3] at hfee
  exact whole_live k tr hB h wi hm wd (q := { q with memo := p.q.hd.memo ++ w }) Bt.range le ins coin ⟨till, t⟩ age win hfee room hs
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.Vs.chkF_tail
#print axioms LedgerRules.ChainCircuits.Vs.build_tail
#print axioms LedgerRules.ChainCircuits.Vs.press_tail
#print axioms LedgerRules.ChainCircuits.whole_payT
