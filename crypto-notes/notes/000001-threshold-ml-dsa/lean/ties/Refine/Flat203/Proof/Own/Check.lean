import Refine.Flat203.Proof.Own.Classes
import Refine.Flat203.Proof.Same.Hashed
import Refine.Flat203.Proof.Same.HeldDigest
import Refine.Flat203.Proof.Same.LinkHeld
import Refine.Flat203.Proof.Same.Run
import Refine.Flat203.Proof.Three
import Rust.FlatVerify203.Funs.HeldLevel3
/-! # The check on held keys against its listing -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat3 (Sys Srt Val Dig)
open Aggregate.Flat (cat Digested)
variable [X : Ext] {g : Cell Srt → Val} {κ : Fin 8 → Word} {hr : RoundsBy X.sha512 roundLabel κ g}
  {ht : ∀ t, t ≠ 0 → TreeBy X.sha512 treeLabel κ g t}

variable (hr ht) in
/-- A run on the trees of the forms on held keys. -/
abbrev ctx : Ctx := ⟨Aggregate.Flat3.whole, rfl, g, κ, hr, ht⟩
omit X in
theorem ofWords_e4 : ofWords = fun w => Aggregate.Reader.e4 fun i => w i := funext fun w => by
  simp [ofWords, Aggregate.Reader.e4_apply, Fields.of4, sum_range_succ]
theorem tape_three : tape (ctx hr ht) = tapeThree g := by unfold tape; rw [ofWords_e4]
/-- After the end of a run, no nonce has failed. -/
def Over (_ : Unit) (_ : Refine.Flat203.St) (m : Prop) : Prop := ¬ m
/-- The root and the sample of the code stand for f. -/
def FirstIs (n wb : ℕ) (x : Array U64 6#usize × claims.Sample) (f : Dig × (ℕ → L) × (ℕ → L) × L) : Prop :=
  fn x.1 = f.1 ∧ SampleIs x.2 n wb f.2.1 f.2.2.1 f.2.2.2

omit X in
theorem by_parts {α β : Type} {x : Result (α × β)} {P : α → β → Prop} (h : x ⦃ a b => P a b ⦄) : x ⦃ o => P o.1 o.2 ⦄ :=
  WP.spec_mono h fun ⟨_, _⟩ h => h

variable {a k : ℕ} {tr : Reader} {s : St (ctx hr ht)} {m : Prop}

theorem sampled_spec (h : Rep (ctx hr ht) a k tr s m) (pin : pins.Pin) {n : ℕ} {wb : Usize} (hn : pin.n.val = n) (hn' : n ≤ 10)
    (hw : pin.form.log_words = ok wb) (hw' : wb.val ≤ 13) : held.level3.first tr pin ⦃ o =>
      Agrees (Rep (ctx hr ht) a cap) m (FirstIs n wb.val) o.1 o.2 (sampled g n wb.val s) ⦄ := by
  subst hn
  have e4 : statement.SALT.val = 4 := by simp [statement.SALT]
  unfold held.level3.first sampled
  rw [← tape_three (hr := hr) (ht := ht), ← e4]
  refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ => _) (words_spec h _ (by omega)) ?_ ?_
  · rintro ⟨_, tr⟩ v _ s m rfl - h
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ => _) (read_root_spec h) ?_ ?_
    · rintro ⟨_, tr⟩ root _ s m rfl rfl h
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, hw]
      refine Returns.seq (val := Prod.fst) (rd := Prod.snd)
        (by_parts (draw_es_spec (tr := tr) (k := wE * wb.val) pin.n (h.mono le_rfl (by simp only [wE, nw, cap]; omega)))) ?_
      rintro ⟨slot, tr⟩ y1 s m h1 h
      simp only [uncurry_apply_pair]
      refine Returns.seq (val := Prod.fst) (rd := Prod.snd) (by_parts (draw_es_spec (tr := tr) (k := 0) wb (h.mono le_rfl (by simp)))) ?_
      rintro ⟨word, tr⟩ y2 s m h2 h
      simp only [uncurry_apply_pair]
      refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ => _) (read_e_spec h) ?_ ?_
      · rintro ⟨_, tr⟩ v y3 s m rfl h3 h
        simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
        refine Agrees.pure ⟨funext fun i => ?_, h1, h2, h3⟩ h
        have : i.val < root.val.length := by simp; exact i.isLt
        simp only [digOf, fn, wds_getD _ this, getElem!_pos root.val i.val this]
      · rintro ⟨_, tr⟩ e rfl
        simp [branch_err, residual_err]
    · rintro ⟨_, tr⟩ e rfl
      simp [branch_err, residual_err]
  · rintro ⟨_, tr⟩ e rfl
    simp [branch_err, residual_err]

theorem finish_over (h : Rep (ctx hr ht) a k tr s m) :
    tr.finish ⦃ r => Agrees Over m (fun _ _ => True) r () (finished s) ⦄ := by
  refine WP.spec_mono (finish_spec h) fun r hr => ?_
  cases r with
  | Ok _ => rw [finished, Soft.need_pos hr.2]; exact Agrees.pure trivial hr.1
  | Err _ => exact Agrees.err.2 (Soft.need_neg (fun e => hr ⟨h.2, e⟩) s)

variable {R : Type} (rn : run.Runner R) (u : R) {st : statement.held.Statement} {S : Digested} {form : pins.Form} {b : ℕ} {y : Sys}
omit X in
open Classical in
theorem need_after {σ A : Type} (p : Prop) (a : Soft σ A) {s s' : σ} {x : A} {m' : Prop} (e : a s = some (x, s', m')) :
    (a >>= fun l => Soft.need p >>= fun _ => pure l) s = if p then some (x, s', m') else none := by
  rw [Soft.bind_some e, Soft.need_bind]
  split
  · exact congrArg some (by simp)
  · rfl

theorem link_sides_spec (h : Rep (ctx hr ht) a k tr s m) (hst : StIs st true S) (hg : st.pin.grind_roots.val = 12) {pts : primes.Rounds}
    {x : Points Fq Fp} (hx : RoundsIs pts S.n 4 true (Flat.shownAt B S) x) {P : Prop} {Q : primes.held.Sides → Prop}
    (hs : primes.held.sides rn st pts u ⦃ o => match o with | .Ok sd => P ∧ Q sd | .Err _ => ¬ P ⦄) :
    held.linked rn tr st pts u ⦃ o => Agrees (Rep (ctx hr ht) a 200) m (fun z l => LinkIs z.1 true S x l ∧ Q z.2) o.1 o.2
      (((tape (ctx hr ht)).link (A.d + B.d) S.r S.wide 12 true >>= fun l => Soft.need P >>= fun _ => pure l) s) ⦄ := by
  unfold held.linked
  refine WP.spec_bind hst.slots_spec fun i hi => WP.spec_bind (hst.pin.shape_spec i hi) fun sh hsh => ?_
  have := link_rounds_spec (k' := 200) rn u st.pin.grind_roots h hsh hst.pin.sizes hx (by rw [hg]; decide) (by rw [hg]; decide) (by decide)
  rw [hg, if_pos rfl] at this
  refine WP.spec_bind this ?_
  rintro ⟨r, tr1⟩ h1
  simp only [uncurry_apply_pair]
  refine WP.spec_bind hs fun r1 h2 => ?_
  simp only [paired_eq, bind_tc_ok, WP.spec_ok]
  cases r with
  | Err e => exact Agrees.stop h1
  | Ok lk =>
    obtain ⟨l, s', m', e, k1, k2⟩ := Agrees.ok.1 h1
    rw [need_after P _ e]
    cases r1 with
    | Ok sd => rw [if_pos h2.1]; exact ⟨⟨k1, h2.2⟩, k2⟩
    | Err e => rw [if_neg h2]; trivial

/-- The listing, with the test P of the sides, the rest of the transcript and the tests T on the link. -/
def listing (g : Cell Srt → Val) (S : Digested) (wb : ℕ) (P : Prop) (rest : Dig × (ℕ → L) × (ℕ → L) × L → Linked L → Soft Refine.Flat203.St Unit)
    (T : Points Fq Fp → Linked L → Prop) : Soft Refine.Flat203.St Unit :=
  sampled g S.n wb >>= fun f => (tapeThree g).primes A B true S.n 4 11 0 (Flat.shownAt B S) >>= fun x =>
    ((tapeThree g).link (A.d + B.d) S.r S.wide 12 true >>= fun l => Soft.need P >>= fun _ => pure l) >>= fun l =>
      rest f l >>= fun _ => Soft.need (T x l)

omit X in
theorem seq_over {α A ε ε' τ : Type} {Rp : τ → Refine.Flat203.St → Prop → Prop} {Q : α → A → Prop} {p : Soft Refine.Flat203.St A}
    {k : A → Soft Refine.Flat203.St Unit} {s : Refine.Flat203.St} {x : Result (core.result.Result α ε × τ)}
    {K : core.result.Result α ε × τ → Result (core.result.Result Unit ε')} (hx : x ⦃ o => Agrees Rp m Q o.1 o.2 (p s) ⦄)
    (hok : ∀ v tr y s' m', Q v y → Rp tr s' m' → K (.Ok v, tr) ⦃ o => Agrees Over m' (fun _ _ => True) o () (k y s') ⦄)
    (herr : ∀ e tr, K (.Err e, tr) ⦃ o => ∃ e', o = .Err e' ⦄) :
    (x >>= K) ⦃ o => Agrees Over m (fun _ _ => True) o () ((p >>= k) s) ⦄ := by
  refine WP.spec_bind hx ?_
  rintro ⟨r, tr⟩ h
  cases r with
  | Ok v =>
    obtain ⟨y, s', m', e, h1, h2⟩ := Agrees.ok.1 h
    exact WP.spec_mono (hok v tr y s' _ h1 h2) fun _ ho => ho.after e
  | Err e => exact WP.spec_mono (herr e tr) fun _ ⟨_, eo⟩ => eo ▸ Agrees.err.2 (Soft.bind_none (Agrees.err.1 h) k)

theorem check_of (hst : StIs st true S) (hp : SysIs st.pin form b y) (proof : Slice U64) {known : List Word} {wb : Usize}
    (hwb : form.log_words = ok wb ∧ wb.val ≤ 13) (hw : st.words ⦃ v => wds v.val = known ⦄)
    (hκ : κ = eight X.sha512 (keyBytes keyLabel (byte st.pin.byte) known))
    (h3 : known.length + proof.length + a ≤ Aggregate.Reader.Nw) {P : Prop} {Q : Points Fq Fp → primes.held.Sides → Prop}
    {rest : Dig × (ℕ → L) × (ℕ → L) × L → Linked L → Soft Refine.Flat203.St Unit} {T : Points Fq Fp → Linked L → Prop}
    (hsides : ∀ pts x, RoundsIs pts S.n 4 true (Flat.shownAt B S) x →
      primes.held.sides rn st pts u ⦃ o => match o with | .Ok sd => P ∧ Q x sd | .Err _ => ¬ P ⦄)
    (hrest : ∀ tr (s : St (ctx hr ht)) m root sample (lk : link.held.Link) f x l, Rep (ctx hr ht) a 200 tr s m →
      FirstIs S.n wb.val (root, sample) f → LinkIs lk true S x l →
      held.level3.rest rn tr st root lk.bits sample u ⦃ r => Agrees Over m (fun _ _ => True) r () (rest f l s) ⦄)
    (hleaves : ∀ pts lk sd x l, RoundsIs pts S.n 4 true (Flat.shownAt B S) x → LinkIs lk true S x l → Q x sd →
      held.leaves rn st pts lk sd u ⦃ o => (o = .Ok () ∧ T x l) ∨ ∃ k, o = .Err k ∧ ¬ T x l ⦄) :
    held.level3.check rn st proof u ⦃ o => Agrees Over False (fun _ _ => True) o ()
      (listing g S wb.val P rest T (started (ctx hr ht) (byte st.pin.byte) known (wds proof.val))) ⦄ := by
  have hn := hst.pin.small
  unfold held.level3.check listing
  refine WP.spec_bind hw fun v hv => ?_
  subst hv
  have ev : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  have hl : (wds v.val).length = v.deref.length := by simp [ev]
  rw [← ev] at hκ ⊢
  refine WP.spec_bind (keyed_spec (c := ctx hr ht) (a := a) st.pin.byte v.deref proof hκ (by omega)) fun tr h => ?_
  refine seq_over (sampled_spec h st.pin hst.pin.n hn (hp.kind ▸ hwb.1) hwb.2) ?_ (by simp [branch_err, residual_err])
  rintro ⟨root, sample⟩ tr f s m hf h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [← tape_three (hr := hr) (ht := ht)]
  refine seq_over (by_parts (rounds_held h hst.pin hp.first (by decide) trivial (by show 9 * _ ≤ 207; omega)
    (by show 77 ≤ 207 - 9 * _; omega))) ?_ (by simp [branch_err, residual_err])
  intro pts tr x s m hx h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine seq_over (link_sides_spec rn u h hst hp.roots hx (hsides pts x hx)) ?_ (by simp [branch_err, residual_err])
  rintro ⟨lk, sd⟩ tr l s m ⟨hl, hq⟩ h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (hrest tr s m root sample lk f x l h hf hl) fun r3 k3 => ?_
  refine WP.spec_bind (hleaves pts lk sd x l hx hl hq) fun r4 k4 => ?_
  simp only [paired_eq, bind_tc_ok]
  cases r3 with
  | Err e => simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]; exact Agrees.stop k3
  | Ok z =>
    obtain ⟨_, s', m', e, -, k⟩ := Agrees.ok.1 k3
    rcases k4 with ⟨rfl, t⟩ | ⟨c, rfl, t⟩
    · simp only [branch_ok, bind_tc_ok, WP.spec_ok]
      rw [Soft.need_pos t]
      exact Agrees.after e (Agrees.pure trivial k)
    · simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact Agrees.after e (Agrees.err.2 (Soft.need_neg t _))

omit X in
/-- The listing passes exactly if P holds and the rest passes. -/
theorem listing_iff {wb : ℕ} {P : Prop} {rest T} (s : Refine.Flat203.St) : (listing g S wb P rest T).Passes s ↔ P ∧
    (sampled g S.n wb >>= fun f => heldFront (tapeThree g) A B true S 11 0 12 >>= fun o =>
      rest f o.2 >>= fun _ => Soft.need (T o.1 o.2)).Passes s := by
  by_cases hP : P
  · simp only [listing, heldFront, Soft.need_pos hP, bind_assoc, pure_bind, if_true]
    exact (and_iff_right hP).symm
  · refine iff_of_false ?_ fun h => hP h.1
    rintro ⟨x, s', m, e, -⟩
    have none {A : Type} (a : Soft Refine.Flat203.St A) (k : A → Soft Refine.Flat203.St Unit) (hk : ∀ x s, k x s = none) (s) :
        (a >>= k) s = none := by
      cases h : a s with
      | none => exact Soft.bind_none h k
      | some z => rw [Soft.bind_some h, hk]; rfl
    rw [listing, none _ _ fun _ => none _ _ fun _ s => by
      rw [bind_assoc]; exact none _ _ (fun _ s => by rw [bind_assoc, Soft.need_bind, if_neg hP]) s] at e
    exact nomatch e
omit X in
theorem Agrees.over {ε : Type} {r : core.result.Result Unit ε} {p : Soft Refine.Flat203.St Unit} {s : Refine.Flat203.St}
    (h : Agrees Over False (fun _ _ => True) r () (p s)) : match r with | .Ok _ => p.Passes s | .Err _ => ¬ p.Passes s := by
  cases r with
  | Ok _ => obtain ⟨x, s', m, e, -, k⟩ := Agrees.ok.1 h; exact ⟨x, s', m, e, fun h => k (.inr h)⟩
  | Err _ => rintro ⟨x, s', m, e, -⟩; rw [Agrees.err.1 h] at e; exact nomatch e

end Refine.Flat203.Code
