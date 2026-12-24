import Refine.MoulinMajorityFull.Proof.AuditRows
import MoulinMajority.Proof.BytePack
open Common _root_.Rust MoulinMajority
open moulin_majority_full.dist moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

def Upto {α β : Type} (R : α → β → Prop) (l : List α) (n p : ℕ) (f : ℕ → β) : Prop :=
  l.length = n ∧ ∀ i < p, ∀ h : i < l.length, R l[i] (f i)
omit X in
theorem Upto.set {α β : Type} {R : α → β → Prop} {l n p f} (h : Upto R l n p f) {x : α} (hx : R x (f p)) :
    Upto R (l.set p x) n (p + 1) f := by
  refine ⟨by simp [h.1], fun i hi hl => ?_⟩
  rw [List.getElem_set]
  split_ifs with c
  · exact c ▸ hx
  · exact h.2 i (by omega) _
omit X in
theorem Upto.tab {α β : Type} {R : α → β → Prop} {l n} {f : ℕ → β} (h : Upto R l n n f) : Tab R l n f :=
  ⟨h.1, fun i hi => h.2 i (h.1 ▸ hi) hi⟩
omit X in
theorem coordinates : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
omit X in
theorem rounded_spec {c k} (hc : ClassIs c k) (x : Slice field.Fp) (d : Slice I64) {f e} (hx : Tab IsP x.val 2816 f)
    (hd : Tab IsZ d.val 2816 e) (he : ∀ g < 2816, |e g| < 2 ^ 62) :
    audit.rounded c x d ⦃ y => Tab IsQ (show alloc.vec.Vec field.Fq from y).val 2816 (roundedAt k.row f e) ⦄ := by
  unfold audit.rounded
  have co := coordinates
  have l1 := hx.len; have l2 := hd.len
  step
  step
  have cl : field.Fq.Insts.CoreCloneClone.clone field.Fq.ZERO = ok field.Fq.ZERO := rfl
  step as ⟨v, hv, hl⟩
  simp only [secret.Secret.new, bind_tc_ok]
  unfold audit.rounded_loop
  refine Scan.span_loop _ (fun p (r : alloc.vec.Vec field.Fq) => Upto IsQ r.val 2816 p (roundedAt k.row f e)) _ _ _ _ (by simp)
    ⟨hl.trans co, by simp⟩ ?_ ?_
  · intro p it it' r _ hp en I
    rw [co] at hp
    simp only [audit.rounded_loop.body, en, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with tab_slice x p hx hp as ⟨a, ha⟩
    step with hc.2 p as ⟨i, hi⟩
    step as ⟨b, hb, eb⟩
    step with fp_mul_spec a b ha.1 hb as ⟨m, hm, em⟩
    step with tab_slice d p hd hp as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    have ez : z'.val = e p.val := by rw [hz', ← hz]; scalar_tac
    step with spreadLaw m z' hm (ez ▸ he _ hp) as ⟨y, hy⟩
    have := I.1
    step as ⟨w, back, hw, hb'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb', alloc.vec.Vec.set_val_eq]
    refine I.set ?_
    rwa [em, eb, hi, show fpOf a = f p.val from ha.2, ez] at hy
  · intro it it' r en I
    simp only [audit.rounded_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (co ▸ I).tab⟩
structure Rounds (l : link.Link) (n : ℕ) (w : Twin) (pad : Vals) : Prop where
  weight : quorum.Quorum.weight field.Fp.Insts.Moulin_majority_fullFieldScalar l.quorum.val .Rounders l.place ⦃ x => IsP x w.1 ⦄
  weight_q : quorum.Quorum.weight field.Fq.Insts.Moulin_majority_fullFieldScalar l.quorum.val .Rounders l.place ⦃ x => IsQ x w.2 ⦄
  pad_p : ∀ word, Spells word "round pad" → ∀ (s : Slice field.Fp) f, Tab IsP s.val n f →
    l.pad_run field.Fp.Insts.Moulin_majority_fullFieldScalar word 0#usize .Rounders s ⦃ r => Tab IsP r.val n fun j => f j + (pad j).1 ⦄
  pad_q : ∀ word, Spells word "field pad" → ∀ (s : Slice field.Fq) f, Tab IsQ s.val n f →
    l.pad_run field.Fq.Insts.Moulin_majority_fullFieldScalar word 0#usize .Rounders s ⦃ r => Tab IsQ r.val n fun j => f j + (pad j).2 ⦄
def fieldAt (r : Row) (x : Vals) (w : Twin) (pad : Vals) (d : ℕ → Pair) (n : ℕ) : Fq :=
  roundedAt r (after (2816 * (n / 2816)) fun j => w.1 * (x j).1 + (pad j).1) (flat (d (n / 2816))) (n % 2816) - w.2 * (x n).2 + (pad n).2
omit X in
theorem fieldAt_field {G : Setup} (P : Plan) (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (hi : i ∈ t.rounders) :
    MoulinMajority.pack [(true, 2816 * t.candidates)] (ofQ (fieldAt t.row (P.nonceMask t i o) (weightIn t.rounders i)
      (padOver i t.rounders o.streams .rounding) o.dither)) = MoulinMajority.pack [(true, 2816 * t.candidates)] (P.roundingMessage t i o) := by
  refine Byte.pack_congr _ _ _ (fun n hn => absurd hn (by simp [Form.span, span])) fun n hn => ?_
  have hn : n < 2816 * t.candidates := by simpa [Form.span, span] using hn
  have e : (fun j => (weightIn t.rounders i).1 * (P.nonceMask t i o j).1 + (padOver i t.rounders o.streams .rounding j).1) = P.additiveShare t i o := by
    funext j; simp [Plan.additiveShare, Plan.weightedMask]
  simp only [ofQ, fieldAt, e, ← rounded_flat t _ _ (Nat.mod_lt n (by decide : 0 < 2816))]
  simp [Plan.roundingMessage, hi, cut, ofQ, hn, Plan.roundedShare, Plan.weightedMask]
omit X in
theorem less_spec (v : alloc.vec.Vec field.Fq) (y : Slice field.Fq) (w : field.Fq) (mq : Slice field.Fq) {n g fy fm u} (hn : n ≤ 2 ^ 20)
    (hv : Tab IsQ v.val n g) (hy : Tab IsQ y.val 2816 fy) (hw : IsQ w u) (hm : Tab IsQ mq.val 2816 fm)
    (e : ∀ j < 2816, g (n + j) = fy j - u * fm j) :
    audit.less v y w mq ⦃ r => Tab IsQ (show alloc.vec.Vec field.Fq from r).val (n + 2816) g ⦄ := by
  unfold audit.less audit.less_loop
  have l : (Slice.len y).val = 2816 := by simpa using hy.len
  refine Scan.span_loop _ (fun p (r : alloc.vec.Vec field.Fq) => Tab IsQ r.val (n + p) g) _ _ _ _ (by simp) hv ?_ ?_
  · intro p it it' r _ hp en I
    rw [l] at hp
    simp only [audit.less_loop.body, en, bind_tc_ok, secret.SecretVec.push, secret.SecretVec.room]
    step with tab_slice y p hy hp as ⟨a, ha⟩
    step with tab_slice mq p hm hp as ⟨b, hb⟩
    step with fq_mul_spec w b hw.1 hb.1 as ⟨m, hm', em⟩
    step with fq_sub_spec a m ha.1 hm' as ⟨z, hz, ez⟩
    have := I.len
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [er]
    refine I.push ⟨hz, ?_⟩
    show fqOf z = _
    rw [e _ hp, ez, em, show fqOf a = _ from ha.2, show fqOf w = _ from hw.2, show fqOf b = _ from hb.2]
  · intro it it' r en I
    simp only [audit.less_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l ▸ I⟩
omit X in
theorem weigh_spec (cx : Slice field.Fp) (w : field.Fp) (v : alloc.vec.Vec field.Fp) {n f u} (hx : Tab IsP cx.val n f) (hw : IsP w u)
    (hv : v.val.length = n) : audit.Rounding.field_loop0 ⟨0#usize, cx.len⟩ cx w v ⦃ r =>
      Tab IsP (show alloc.vec.Vec field.Fp from r).val n fun j => u * f j ⦄ := by
  unfold audit.Rounding.field_loop0
  have l : (Slice.len cx).val = n := by simpa using hx.len
  refine Scan.span_loop _ (fun p (r : alloc.vec.Vec field.Fp) => Upto IsP r.val n p fun j => u * f j) _ _ _ _ (by simp)
    ⟨hv, by simp⟩ ?_ ?_
  · intro p it it' r _ hp en I
    rw [l] at hp
    simp only [audit.Rounding.field_loop0.body, en, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with tab_slice cx p hx hp as ⟨a, ha⟩
    step with fp_mul_spec w a hw.1 ha.1 as ⟨m, hm, em⟩
    have := I.1
    step as ⟨z, back, hz, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine I.set ⟨hm, ?_⟩
    show fpOf m = _
    rw [em, show fpOf a = _ from ha.2, show fpOf w = _ from hw.2]
  · intro it it' r en I
    simp only [audit.Rounding.field_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (l ▸ I).tab⟩
theorem round_spec (on : audit.Rounding) {k} (hc : ClassIs on.params k) {φ} (hf : Thins on φ) (l : link.Link) {R no}
    (hr : Rounders l.quorum.val R no) (hp : l.place.val < R) {C : ℕ} (hK : C ≤ 64) {seeds} (hl : Seeds l C seeds) (count : Usize)
    (hn : count.val = C) (mq : Slice field.Fq) (w : field.Fq) (x : alloc.vec.Vec field.Fp) (v : alloc.vec.Vec field.Fq) {f g u}
    (hx : Tab IsP x.val (2816 * C) f) (hq : Tab IsQ mq.val (2816 * C) g) (hw : IsQ w u) (hv : v.val = []) :
    audit.Rounding.field_loop1 l ⟨0#usize, count⟩ on l.line l.quorum l.place l.keys l.rid l.digest l.round l.run_keys l.seeds l.mode
      l.passed l.deals mq l.quorum.val w x v ⦃ r => Tab IsQ (show alloc.vec.Vec field.Fq from r).val (2816 * C) fun n =>
        roundedAt k.row (after (2816 * (n / 2816)) f) (flat (dithersOf X.toTables (Draw.thin φ) (bytes on.rid.val) (bytes on.first_salt.val) (seeds (n / 2816))
          (no l.place.val) (n / 2816))) (n % 2816) - u * g n ⦄ := by
  unfold audit.Rounding.field_loop1
  refine Scan.span_loop _ (fun p (r : alloc.vec.Vec field.Fq) => Tab IsQ r.val (2816 * p) fun n =>
        roundedAt k.row (after (2816 * (n / 2816)) f) (flat (dithersOf X.toTables (Draw.thin φ) (bytes on.rid.val) (bytes on.first_salt.val) (seeds (n / 2816))
          (no l.place.val) (n / 2816))) (n % 2816) - u * g n) _ _ _ _ (by simp) (hv ▸ Tab.nil _) ?_ ?_
  · intro c it it' r _ hc' en I
    rw [hn] at hc'
    simp only [audit.Rounding.field_loop1.body, en, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step with hl c hc' as ⟨s, es, _⟩
    step with hr.number l.place hp as ⟨i, ei⟩
    step with dithers_spec on hf s i c (by omega) as ⟨d, hd⟩
    step with candidate_spec _ c hx.deref (by omega) as ⟨a, ha⟩
    step with rounded_spec hc a _ ha hd.deref (fun _ hg => dithers_lt _ hf.2 _ _ _ _ _ hg) as ⟨y, hy⟩
    step with candidate_spec mq c hq (by omega) as ⟨b, hb⟩
    refine spec_bind (less_spec r _ w b (by omega) I hy.deref hw hb fun j hj => ?_) fun r' hr' => (spec_ok _).2 ⟨_, rfl, hr'⟩
    rw [show (2816 * c.val + j) / 2816 = c.val by omega, show (2816 * c.val + j) % 2816 = j by omega, es, ei]
    rfl
  · intro it it' r en I
    simp only [audit.Rounding.field_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [hn] at I
theorem field_spec (on : audit.Rounding) {k} (hc : ClassIs on.params k) {φ} (hf : Thins on φ) (hw : Writes) (l : link.Link) {R no}
    (hr : Rounders l.quorum.val R no) {C : ℕ} (hK : C ≤ 64) {seeds w pad} (hl : l.place.val < R → Seeds l C seeds ∧ Rounds l (2816 * C) w pad)
    (cx : Slice field.Fp) (mq : Slice field.Fq) {x : Vals} (hp : Tab IsP cx.val (2816 * C) fun j => (x j).1)
    (hq : Tab IsQ mq.val (2816 * C) fun j => (x j).2) :
    on.field l cx mq ⦃ v => bytes v.val = if l.place.val < R then MoulinMajority.pack [(true, 2816 * C)] (ofQ (fieldAt k.row x w pad fun c =>
      dithersOf X.toTables (Draw.thin φ) (bytes on.rid.val) (bytes on.first_salt.val) (seeds c) (no l.place.val) c)) else [] ⦄ := by
  unfold audit.Rounding.field
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with rounds_spec hr l.place as ⟨b, hb⟩
  subst hb
  by_cases c : l.place.val < R
  · obtain ⟨h1, h2⟩ := hl c
    rw [if_pos (decide_eq_true c), if_pos c]
    refine spec_bind h2.weight fun a ha => ?_
    refine spec_bind h2.weight_q fun a' ha' => ?_
    have cl : field.Fp.Insts.CoreCloneClone.clone field.Fp.ZERO = ok field.Fp.ZERO := rfl
    step as ⟨v, _, hv⟩
    simp only [secret.Secret.new, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
      secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift, alloc.vec.Vec.deref_mut]
    step with weigh_spec cx a v hp ha (hv.trans (by simpa using hp.len)) as ⟨x1, hx1⟩
    step with h2.pad_p _ (spells_toStr _ (by decide +kernel)) x1.slice _ hx1 as ⟨s1, hs1⟩
    have co := coordinates
    step as ⟨n, hn⟩
    have := hq.len
    step with round_spec on hc hf l hr c hK h1 n (by scalar_tac) mq a' ⟨s1⟩ (alloc.vec.Vec.with_capacity _ mq.len) hs1 hq ha' rfl as ⟨y, hy⟩
    step with h2.pad_q _ (spells_toStr _ (by decide +kernel)) y.slice _ hy as ⟨s3, hs3⟩
    exact hw.2 _ _ _ (by omega) (Tab.deref (v := ⟨s3⟩) hs3)
  · rw [if_neg (by simpa using c), if_neg c]
    exact (spec_ok _).2 rfl
end Refine.MoulinMajorityFull.Audit
