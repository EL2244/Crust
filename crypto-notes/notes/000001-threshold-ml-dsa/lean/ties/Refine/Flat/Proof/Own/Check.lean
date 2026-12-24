import Refine.Flat.Proof.Own.Ends
import Refine.Flat.Proof.Own.Pins
import Refine.Flat.Proof.Same.Joined
import Refine.Flat.Proof.Same.Leaves
import Refine.Flat.Proof.Same.Linked
import Refine.Flat.Proof.Same.Sides
import Refine.Flat.Proof.Steps
import Rust.FlatVerify.Funs.HeldLevel1
/-! # The check at category 1 runs as its listing -/
noncomputable section
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Refine.Aggregate Refine.Flat Refine.Flat.Tape
open aggregate_flat_verify
open Aggregate.Iop.Fields (lam)
open Aggregate.Flat (Digested cat)
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

omit X in
/-- The code accepts exactly if the step gives a value with no failed nonce. -/
def Decides {σ A : Type} (r : core.result.Result A Refusal) (m : Prop) (o : Option (Unit × σ × Prop)) : Prop :=
  match r with
  | .Ok _ => ∃ s' m', o = some ((), s', m') ∧ ¬ (m ∨ m')
  | .Err _ => ¬ ∃ s' m', o = some ((), s', m') ∧ ¬ (m ∨ m')
omit X in
theorem ends_bind {σ A : Type} {p : Soft σ A} {q : A → Soft σ Unit} {s s' : σ} {y : A} {m m' : Prop} (e : p s = some (y, s', m')) :
    (∃ t n, (p >>= q) s = some ((), t, n) ∧ ¬ (m ∨ n)) ↔ ∃ t n, q y s' = some ((), t, n) ∧ ¬ ((m ∨ m') ∨ n) := by
  rw [Soft.bind_some e]
  rcases q y s' with _ | ⟨u, t, n⟩
  · simp
  · exact ⟨fun ⟨_, _, e, h⟩ => by cases e; exact ⟨_, _, rfl, by rwa [or_assoc]⟩, fun ⟨_, _, e, h⟩ => by cases e; exact ⟨_, _, rfl, by rwa [← or_assoc]⟩⟩
omit X in
theorem Decides.after {σ A B : Type} {r : core.result.Result B Refusal} {p : Soft σ A} {q : A → Soft σ Unit} {s s' : σ}
    {y : A} {m' : Prop} (e : p s = some (y, s', m')) (h : Decides r (m ∨ m') (q y s')) : Decides r m ((p >>= q) s) := by
  cases r
  · exact (ends_bind e).2 h
  · exact fun x => h ((ends_bind e).1 x)
omit X in
theorem Decides.stop {σ A B : Type} {e : Refusal} {p : Soft σ A} {q : A → Soft σ Unit} {s : σ} (h : p s = none) :
    Decides (.Err e : core.result.Result B Refusal) m ((p >>= q) s) := by
  rw [Soft.bind_none h]; simp [Decides]
omit X in
theorem decides_some {σ A : Type} {r : core.result.Result A Refusal} {s : σ} {m' : Prop} :
    Decides r m (some ((), s, m')) ↔ ((∃ x, r = .Ok x) ↔ ¬ (m ∨ m')) := by
  have : (∃ s' n, some ((), s, m') = some ((), s', n) ∧ ¬ (m ∨ n)) ↔ ¬ (m ∨ m') :=
    ⟨fun ⟨_, _, e, h⟩ => by cases e; exact h, fun h => ⟨_, _, rfl, h⟩⟩
  cases r <;> simp only [Decides, this] <;> simp
omit X in
theorem decides_none {σ A : Type} {r : core.result.Result A Refusal} :
    Decides r m (none : Option (Unit × σ × Prop)) ↔ ¬ ∃ x, r = .Ok x := by
  cases r <;> simp [Decides]
omit X in
/-- The counter word and the first reads. -/
def opened (g : Cell Srt → Val) := (tapeOne g).words 1 >>= fun _ => lifted g firstOne
omit X in
theorem checkOne_eq (g dig S lvs cols bits) : checkOne g dig S lvs cols bits =
    opened g >>= fun f =>
      (tapeOne g).primes A B dig S.n 4 8 6 (shownAt B S) >>= fun x =>
      (tapeOne g).link (A.d + if dig then B.d else 0) S.r S.wide 18 dig >>= fun l =>
      restOne g S lvs cols bits f (l.planes S.r S.high) >>= fun _ => Soft.need (WholeTests A B dig S x l) := by
  simp only [checkOne, heldFront, opened, bind_assoc, pure_bind]

variable {dig : Bool} {S : Digested} {st : statement.held.Statement} {lvs : List Lv} {cols : ℕ}
/-- What the opening needs of the class. -/
structure Opens (p : pins.Pin) (S : Digested) (lvs : List Lv) (cols : ℕ) : Prop where
  low : p.opening.row_slot_bits.val = S.n - 6
  shapes : pins.level1.Pin.shapes p ⦃ v => ShapesAre v.val lvs ⦄
  columns : cols = (S.slots + 2 ^ (S.n - 6) - 1) / 2 ^ (S.n - 6)
  range : InRange cols (S.n + 13) lvs

theorem open_claim_spec (h : Rep c a k tr s m) {p : pins.Pin} (ho : Opens p S lvs cols) (hn : 6 ≤ S.n ∧ S.n ≤ 10) (slots : Usize)
    (hs : slots.val = S.slots) {x f} (hf : IsFirst x f) {cl : claims.Claim} {o} (hc : ClaimIs cl S.n o) :
    held.level1.open tr p slots x cl ⦃ r tr' => Agrees (Done c) m (fun _ _ => True) r tr' (lifted c.g (openOne (S.n + 13) cols lvs f
      (fun k => lam 0 (cat (S.n - 6) o.1 (cat 13 o.2.1 (drop (S.n - 6) o.1)) k)) (fun k => lam 0 (drop 13 o.2.1 k)) (lam 0 o.2.2)) s) ⦄ := by
  obtain ⟨h1, h2, ⟨b, hb, h3⟩, h4⟩ := hc
  have l1 := h1.1
  have l2 := h2.1
  have low := ho.low
  have := Rust.usize_big
  unfold held.level1.open
  simp only [hb]
  step as ⟨u, hu, hu'⟩
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq u cl.word.deref (by simp [Slice.length] at *; omega) as ⟨v, hv⟩
  step as ⟨w, hw, hw'⟩
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq v.deref w (by simp [Slice.length, hv] at *; omega) as ⟨pt, hpt⟩
  refine WP.spec_bind ho.shapes fun sh hsh => ?_
  step with pins_columns_spec p slots (by omega) as ⟨n, hn'⟩
  have hcols : n.val = cols := by rw [hn', ho.columns, hs, low]
  have key : Pt IsL pt.deref.val (S.n + 13) (cat (S.n - 6) o.1 (cat 13 o.2.1 (drop (S.n - 6) o.1))) := by
    have := (h1.take (a := S.n - 6) (by omega)).append (h2.append (h1.drop (S.n - 6)))
    rw [show S.n - 6 + (13 + (S.n - (S.n - 6))) = S.n + 13 by omega] at this
    have e : pt.deref.val = cl.slot.val.take (S.n - 6) ++ (cl.word.val ++ cl.slot.val.drop (S.n - 6)) := by
      simp [hpt, hv, hu, hw, low, List.slice]
    rw [e]; exact this
  exact hcols ▸ open_spec h _ n x _ _ _ (by simpa using hsh) (hcols ▸ ho.range) hf key (by simpa using h3) h4

theorem rest_spec (hX : Files X) (h : Rep c a k tr s m) (hst : StIs st dig S) (ho : Opens st.pin S lvs cols) {x f} (hf : IsFirst x f)
    {b : link.BitClaim} {l₀} (hl : PlanesIs b S.n l₀) :
    held.level1.rest tr st x b ⦃ r => Decides r m (restOne c.g S lvs cols c.bits f l₀ s) ⦄ := by
  have hn : 6 ≤ S.n ∧ S.n ≤ 10 := by have := hst.pin.sizes; simp at this; omega
  unfold held.level1.rest restOne
  step with linked_verify_spec (sample := none) (y := none) hX hst hl trivial h (by show 2 * _ ≤ 101; omega) as ⟨r, tr1, h1⟩
  rcases r with cl | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Decides.stop (Agrees.err.1 h1)
  obtain ⟨o, s1, m1, e1, h2, h3⟩ := Agrees.ok.1 h1
  simp only [branch_ok, bind_tc_ok]
  refine WP.spec_bind hst.slots_spec fun i hi => ?_
  step with open_claim_spec h3 ho hn i hi hf h2 as ⟨r, tr2, h4⟩
  rcases r with u | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Decides.after e1 (Decides.stop (Agrees.err.1 h4))
  obtain ⟨u', s2, m2, e2, -, h5⟩ := Agrees.ok.1 h4
  simp only [branch_ok, bind_tc_ok]
  refine WP.spec_mono (finish_spec h5) fun r h6 => Decides.after e1 (Decides.after e2 ?_)
  have e3 : lifted c.g (fun t => Aggregate.Reader.need (t.taken = c.bits ∧ t.rest = []) t) s2 =
      if s2.taken = c.bits ∧ s2.rest = [] then some ((), s2, False) else none := by
    show ((Aggregate.Reader.need (s2.taken = c.bits ∧ s2.rest = [])).on c.g s2).map _ = _
    rw [on_need]; split <;> rfl
  rw [e3]
  split
  · rw [decides_some]; cases r <;> simp_all
  · rw [decides_none]; cases r <;> simp_all

theorem first_words_spec (h : Rep c a k tr s m) : held.level1.first tr ⦃ o =>
    Agrees (Rep c a cap) m IsFirst o.1 o.2 (opened c.g s) ⦄ := by
  unfold held.level1.first opened
  step with words_spec h 1#usize (by simp) as ⟨r, tr1, h1⟩
  rcases r with w | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Agrees.stop h1
  obtain ⟨o, s1, m1, e1, -, h3⟩ := Agrees.ok.1 h1
  simp only [branch_ok, bind_tc_ok]
  have hf : s1.link.fresh := by
    have e2 : ((Ref.words 1).on c.g s).map _ = _ := e1
    rw [on_words] at e2
    split at e2
    · cases e2; exact fresh_took le_rfl ‹_›
    · cases e2
  exact WP.spec_mono (first_spec h3 (h3.fresh.2 hf)) fun o h4 => Agrees.after e1 h4

/-- The check after the reader is made. -/
theorem check_spec {R : Type} (rn : run.Runner R) (u : R) (hX : Files X) (hst : StIs st dig S) (ho : Opens st.pin S lvs cols)
    (hw : st.pin.form = .Whole ∧ st.w1.length = 0) (hg : st.pin.grind_first.val = 8 ∧ st.pin.grind_roots.val = 18)
    {known : List Word} (hk : st.words ⦃ v => wds v.val = known ∧ v.length ≤ 2 ^ 16 ⦄)
    (hb : pins.level1.Pin.nonce_bits st.pin ⦃ b => b.val = c.bits ⦄) (hn : c.I.named (byte st.pin.byte) known)
    (proof : Slice U64) (hp : proof.length + c.bits + 63 < 65535) : held.level1.check rn st proof u ⦃ r =>
      (∃ x, r = .Ok x) ↔ Rounds.Starts c.bits (wds proof.val) ∧
        (checkOne c.g dig S lvs cols c.bits).Passes (startAt (byte st.pin.byte) c.bits known (wds proof.val)) ⦄ := by
  have hn' : S.n ≤ 10 := hst.pin.small
  unfold held.level1.check
  step with hk as ⟨v, hv, hv'⟩
  step with hb as ⟨b, hb'⟩
  refine WP.spec_bind (over_spec c 0 st.pin.byte v.deref b proof hb' (by simpa [hv] using hn) (by simpa using hv') (by omega)) fun r h0 => ?_
  rcases r with tr | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact iff_of_false nofun fun x => h0 x.1
  obtain ⟨h0, h⟩ := h0
  rw [Rust.deref_val, hv] at h
  generalize startAt (byte st.pin.byte) c.bits known (wds proof.val) = s at h
  refine WP.spec_mono (P₀ := fun r => Decides r False (checkOne c.g dig S lvs cols c.bits s)) ?_ fun r hr => ?_
  swap
  · rw [and_iff_right h0]
    have : (checkOne c.g dig S lvs cols c.bits).Passes s ↔
        ∃ s' m', checkOne c.g dig S lvs cols c.bits s = some ((), s', m') ∧ ¬ (False ∨ m') :=
      ⟨fun ⟨_, s', m', e, h⟩ => ⟨s', m', e, by simpa⟩, fun ⟨s', m', e, h⟩ => ⟨_, s', m', e, by simpa using h⟩⟩
    rw [this]
    cases r
    · exact iff_of_true ⟨_, rfl⟩ hr
    · exact iff_of_false nofun hr
  simp only [branch_ok, bind_tc_ok]
  rw [checkOne_eq]
  step with first_words_spec h as ⟨r, tr1, h1⟩
  rcases r with x | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Decides.stop (Agrees.err.1 h1)
  obtain ⟨f, s1, m1, e1, hf, h2⟩ := Agrees.ok.1 h1
  simp only [branch_ok, bind_tc_ok]
  step with rounds_held h2 hst.pin hg.1 (by decide) (by decide) (by show 6 * _ ≤ 101; omega) (by show 6 * 8 + 4 ≤ 101; omega) as ⟨r, tr2, h3⟩
  rcases r with pts | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Decides.after e1 (Decides.stop (Agrees.err.1 h3))
  obtain ⟨y, s2, m2, e2, hy, h4⟩ := Agrees.ok.1 h3
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨_, es, sd, rfl, hsd⟩ := WP.spec_imp_exists (sides_whole_spec rn st pts u hst hw.1 hw.2 hy)
  step with linked_spec (k' := 0) rn u h4 hst hy (by rw [hg.2]; decide) (by omega) (by decide) es as ⟨r, tr3, h5⟩
  rw [hg.2] at h5
  rcases r with ⟨lk, sd'⟩ | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Decides.after e1 (Decides.after e2 (Decides.stop (Agrees.err.1 h5)))
  obtain ⟨l, s3, m3, e3, ⟨hl, rfl⟩, h6⟩ := Agrees.ok.1 h5
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨r1, e4, h7⟩ := WP.spec_imp_exists (rest_spec hX h6 hst ho hf (l₀ := l.planes S.r S.high) ⟨_, _, hl.2.2.1, rfl⟩)
  obtain ⟨r2, e5, h8⟩ := WP.spec_imp_exists (whole_leaves_spec rn u hst.pin hw.1 hst.slots_spec hy hl hsd)
  refine WP.spec_bind (Pₘ := fun r => run.paired r1 r2 = ok r) (m := held.level1.last rn tr3 st x pts lk sd' u)
    (by unfold held.level1.last; simp only [e4, e5, paired_eq, bind_tc_ok, WP.spec_ok]) fun r5 e7 => ?_
  rw [paired_eq, ok.injEq] at e7
  subst e7
  have key : ∀ r : core.result.Result Unit Refusal, ((∃ x, r = .Ok x) ↔ (∃ x, r1 = .Ok x) ∧ r2 = .Ok ()) → Decides r (((False ∨ m1) ∨ m2) ∨ m3)
      ((restOne c.g S lvs cols c.bits f (l.planes S.r S.high) >>= fun _ => Soft.need (WholeTests A B dig S y l)) s3) := by
    intro r hr
    rcases e6 : restOne c.g S lvs cols c.bits f (l.planes S.r S.high) s3 with _ | ⟨⟨⟩, s4, m4⟩
    · rw [e6, decides_none] at h7
      rw [Soft.bind_none e6, decides_none]
      exact fun a => h7 (hr.1 a).1
    · refine Decides.after e6 ?_
      rw [e6, decides_some] at h7
      rcases h8 with ⟨rfl, h8⟩ | ⟨_, rfl, h8⟩
      · rw [Soft.need_pos h8, Soft.pure_apply, decides_some, hr, h7, or_false, and_iff_left rfl]
      · rw [Soft.need_neg h8, decides_none, hr]; exact fun a => nomatch a.2
  rcases r1 with _ | _ <;> rcases r2 with _ | _ <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok, WP.spec_ok] <;>
    exact Decides.after e1 (Decides.after e2 (Decides.after e3 (key _ (by simp))))

end Refine.Flat.Code
