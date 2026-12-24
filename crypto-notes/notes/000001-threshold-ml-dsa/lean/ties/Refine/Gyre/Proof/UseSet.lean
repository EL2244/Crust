import Refine.Gyre.Proof.UseBase
/-! # The steps of a set of attempts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Engine _root_.Gyre.Circuit
variable [X : gyre.Ext] {O : Party.Oracles} {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run}
  {me : Option Party.Identity} {req : Party.Request}

theorem Base.once (h : Base O keyed x y) (hk : x.task.kind = .Sign) : 1 ≤ x.task.at_once.val ∧ x.task.at_once.val ≤ 8 := by
  have := h.valid.2.2.2.2.2.2 (by rw [h.task.kind, hk]; rfl)
  rw [h.task.atOnce] at this
  exact this.2.2
theorem Base.sharing (h : Base O keyed x y) {s} (hs : s ∈ y.task.sharing) : ∃ s', x.task.sharing = some s' ∧ SharingIs s' s := by
  have := h.task.sharing
  rw [show y.task.sharing = some s from hs] at this
  generalize x.task.sharing = o at this ⊢
  cases this
  exact ⟨_, rfl, by assumption⟩
theorem Base.hat (h : Base O true x y) {s s'} (hx : x.task.sharing = some s') (hs : SharingIs s' s)
    (hk : x.task.kind = .Sign) : HatIs s'.key x.key_hat s.rho s.t y.s1 := by
  obtain ⟨h1, h2⟩ := (h.key rfl).2 (fun c => by rw [c.1] at hk; cases hk) s' hx
  have := transformed_hat hs.1 (share := x.key.deref) (deref_val x.key ▸ h1)
  rwa [h2, spec_ok] at this
theorem set_end_spec (h1 : x.task.at_once.val ≤ 8) (h2 : x.first.val ≤ 64) : online.Member.set_end x ⦃ e => e.val = endOf x ⦄ := by
  unfold online.Member.set_end endOf
  step as ⟨e, he⟩
  split <;> simp only [spec_ok] <;> scalar_tac
theorem set_length (h : x.first.val ≤ x.ready.val.length) : x.first.val + (setOf x).length = endOf x := by
  simp only [setOf, endOf, List.length_take, List.length_drop]; omega
theorem set_at {i : ℕ} (hi : i < (setOf x).length) : (setOf x)[i]? = x.ready.val[x.first.val + i]? := by
  have : i < x.task.at_once.val := by simp only [setOf, List.length_take] at hi; omega
  rw [setOf, List.getElem?_take_of_lt this, List.getElem?_drop]
theorem read_at {T : Type} {v : alloc.vec.Vec T} {i : Usize} {a : T} (h : v.val[i.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ z => z = a ⦄ := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec v i hl) fun z hz => by rw [hz]
/-- One more stretch of a row of vectors. -/
theorem extend_flat {vs : List (List Fq)} {k : ℕ} {v : List Fq} (hv : vs[k]? = some v) {s t : field.Shares}
    (hs : Holds s.val (vs.take k).flatten) (ht : Holds t.val v) (hl : vs.flatten.length < 2 ^ 24) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 s t.deref ⦃ z => Holds z.val (vs.take (k + 1)).flatten ⦄ := by
  have e : (vs.take (k + 1)).flatten = (vs.take k).flatten ++ v := by rw [List.take_add_one, hv]; simp
  have : (vs.take (k + 1)).flatten.length ≤ vs.flatten.length := ((List.take_sublist _ _).flatten).length_le
  have big := @usize_big
  refine spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val, hs.length, ht.length, ← List.length_append, ← e]; omega))
    fun z hz => ?_
  rw [hz, deref_val, e]; exact hs.append ht
theorem says_digits (hW : Words64) (hA : Answers O) (h : Live O true x y r) (hk : x.task.kind = .Sign) {s} (hs : s ∈ y.task.sharing)
    {m P} (hl : Left x y (some m) P) (hf : x.first.val < x.ready.val.length) (hm : Bound x s m) :
    online.Member.show_digits x ⦃ o x' => Says O true x (y.enter O E Ends me req r P) o x' ⦄ := by
  obtain ⟨s₀, hs₀, ms, n, -, h64, hp, hn, rfl⟩ := hl
  obtain rfl : s₀ = s := Option.mem_unique hs₀ hs
  obtain ⟨s', hx, hs'⟩ := h.base.sharing hs
  obtain ⟨o1, o8⟩ := h.base.once hk
  have hne : ms ≠ [] := fun e => by have := hp.length_eq; simp [e] at this; omega
  have hlen : 0 < ms.length := List.length_pos_iff.2 hne
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
  have ew : y.task.atOnce - 1 + 1 = x.task.at_once.val := by rw [h.base.task.atOnce]; omega
  have hsl := set_length hf.le
  have hsne : setOf x ≠ [] := by rw [← List.length_pos_iff]; unfold endOf at hsl; omega
  obtain ⟨vs, v1, v2, v3, v4⟩ := joint_round (xs := setOf x) (set_first s₀.t y.s1 (h.base.hat hx hs' hk) (List.forall₂_take x.task.at_once.val hp) x.mu) hsne
  obtain ⟨j, hj⟩ : ∃ j, (suite x.task.form).joint = j + 1 := by cases x.task.form; exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [spend_set _ _ _ _ _ _ m hne, ew, ← show bytes x.mu.val = _ from hm, hj]
  erw [v3]
  have hlv : vs.flatten.length < 2 ^ 24 := by rw [v2]; simp; unfold endOf at hsl; omega
  unfold online.Member.show_digits online.Member.show_digits_loop
  have : finish.DIGIT_VALUES.val = 308 := by unfold finish.DIGIT_VALUES; rfl
  step as ⟨i, _⟩; step as ⟨sh, esh⟩
  refine spec_bind (set_end_spec o8 (by omega)) fun e he => spec_bind (index_loop _
    (fun k (z : field.Shares) => x.first.val ≤ k ∧ Holds z.val (vs.take (k - x.first.val)).flatten) (fun z => Holds z.val vs.flatten)
    _ _ _ (by omega) ⟨le_rfl, by simpa [esh] using holds_nil⟩ ?_ ?_) fun sh hsh => ?_
  · rintro a it it' z ha e ⟨h1, h2⟩
    simp only [online.Member.show_digits_loop.body, e, bind_tc_ok]
    obtain ⟨c, hc⟩ : ∃ c, (setOf x)[a.val - x.first.val]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v, hv, -, hcall⟩ := forall₂_at v1.flip hc
    rw [set_at (by omega), show x.first.val + (a.val - x.first.val) = a.val by omega] at hc
    refine spec_bind (read_at hc) fun _ e' => e' ▸ spec_bind hcall fun d hd => spec_bind (extend_flat hv h2 hd hlv) fun z' hz =>
      (spec_ok _).2 ⟨_, rfl, by omega, by rwa [show a.val + 1 - x.first.val = a.val - x.first.val + 1 by omega]⟩
  · rintro it it' z e ⟨-, h2⟩
    simp only [online.Member.show_digits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [← v1.length_eq]; omega)] at h2⟩
  refine says_show hW hA h hsh hlv (n := 1) (if_neg (by simpa using ⟨by omega, hne⟩)).symm (by unfold message.ON_FIRST; rfl)
    fun a b => ⟨rfl, .inr ⟨_, _, ⟨hk, rfl, hf, h64, s₀, hs, m, ms.drop x.task.at_once.val, n, hm, ?_, ?_, rfl, rfl⟩, fun s'' hs'' => ?_⟩⟩
  · have := List.forall₂_drop x.task.at_once.val hp
    rw [List.drop_drop] at this
    show List.Forall₂ _ (x.ready.val.drop (endOf x)) _
    unfold endOf
    rcases le_total (x.first.val + x.task.at_once.val) x.ready.val.length with c | c
    · rwa [min_eq_left c]
    · rwa [min_eq_right c, List.drop_length, ← List.drop_of_length_le c]
  · simp at hn ⊢; omega
  · obtain rfl : s' = s'' := Option.some.inj (hx.symm.trans hs'')
    exact ⟨_, _, _, by rw [hj]; rfl, hsh, v2, v4⟩
theorem InSet.short {A B} (h : InSet keyed x y A B) (hb : Base O keyed x y) : setOf x ≠ [] ∧ (setOf x).length ≤ 8 ∧
    x.first.val + (setOf x).length = endOf x ∧ endOf x ≤ x.ready.val.length := by
  have := hb.once h.1; have h1 := h.2.2.1; have h2 := set_length h1.le
  refine ⟨?_, ?_, h2, min_le_right _ _⟩
  · rw [← List.length_pos_iff]; unfold endOf at h2; omega
  · unfold endOf at h2; omega
theorem forall₂_of {α β : Type} {P : α → β → Prop} {l : List α} {m : List β} (e : l.length = m.length)
    (h : ∀ (i : ℕ) a, l[i]? = some a → ∃ c, m[i]? = some c ∧ P a c) : List.Forall₂ P l m :=
  List.forall₂_iff_get.2 ⟨e, fun i h1 h2 => by
    obtain ⟨c, hc, hp⟩ := h i _ (List.getElem?_eq_getElem h1)
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    exact hp⟩
theorem slice_at {o : Slice U32} {u : List Fq} (ho : Holds o.val u) {a b : Usize} {i n : ℕ} (ha : a.val = i) (hb : b.val = i + n)
    (hl : i + n ≤ u.length) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) o ⟨a, b⟩ ⦃ z =>
      Holds z.val ((u.drop i).take n) ⦄ := by
  have := ho.length
  step as ⟨z, hz, _⟩
  rw [hz, List.slice, ha, hb, Nat.add_sub_cancel_left]
  exact (ho.drop i).take n
theorem zip_at {α β : Type} {l : List α} {m : List β} {i : ℕ} {a : α × β} (h : (l.zip m)[i]? = some a) : l[i]? = some a.1 ∧ m[i]? = some a.2 :=
  List.getElem?_zip_eq_some.1 h
theorem respond_code {β : Type} {f : field.Shares → Result β} {Q : β → Prop} {v : alloc.vec.Vec circuit.Ready} {a : Usize} {rd}
    (hr : v.val[a.val]? = some rd) {hat ch fm w} (hres : respond hat rd ch fm ⦃ v => Holds v.val w ⦄)
    (hf : ∀ v : field.Shares, Holds v.val w → f v ⦃ Q ⦄) :
    (do let own ← finish.responses hat.deref rd ch
        let b ← circuit.Form.Insts.CoreCmpPartialEqForm.eq fm circuit.Form.Wide
        let own1 ← (if b then do
            let (s4, back) ← lift (alloc.vec.Vec.deref_mut own)
            let r2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready) v a
            let r3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready) v a
            let s7 ← band.masked s4 r2.m.deref r3.m2.deref
            ok (back s7)
          else ok own : Result field.Shares)
        f own1) ⦃ Q ⦄ := by
  obtain ⟨_, e6, rfl⟩ := spec_imp_exists (read_at hr)
  have := spec_bind hres hf
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (form_eq fm .Wide)
  cases fm
  · obtain rfl : b = false := by simpa using hb
    simpa only [respond, eb, bind_tc_ok, Bool.false_eq_true, if_false] using this
  · obtain rfl : b = true := hb.2 rfl
    have e (v : field.Shares) : alloc.vec.Vec.deref v = v.slice := Slice.ext _ _ (deref_val _)
    simpa only [respond, eb, e6, e, bind_tc_ok, if_true, lift, alloc.vec.Vec.deref_mut, LawfulMonad.bind_assoc,
      Std.uncurry_apply_pair] using this
/-- The challenges `chs` and the shares `z` of the first `k` attempts of a set. -/
def Answered (x : member.Member) (key : finish.Key) (cs : List (Circ Fq (Option Sig))) (k : ℕ) (chs : List finish.Challenge)
    (z : List U32) : Prop := chs.length = k ∧ ∃ ws : List (List Fq), ws.length = k ∧ ws.flatten.length = k * 2816 ∧ Holds z ws.flatten ∧
  ∀ (i : ℕ) (a : circuit.Ready × finish.Challenge), ((setOf x).zip chs)[i]? = some a → (∃ c, cs[i]? = some c ∧
    Second x.task.form key x.key_hat a.1 a.2 c) ∧ ∃ w, ws[i]? = some w ∧ respond x.key_hat a.1 a.2 x.task.form ⦃ v => Holds v.val w ⦄
theorem responses_loop {o : Slice U32} {u} (ho : Holds o.val u) (hu : u.length = (setOf x).length * 308) {cs : List (Circ Fq (Option Sig))}
    {key} (hP : ∀ i a, (setOf x)[i]? = some a → ∃ c, cs[i]? = some c ∧ ∀ o : Slice U32, Holds o.val ((u.drop (i * 308)).take 308) →
      finish.challenge x.mu a.d.deref o ⦃ ch => Second x.task.form key x.key_hat a ch c ⦄) (h8 : (setOf x).length ≤ 8)
    {e : Usize} (he : e.val = x.first.val + (setOf x).length) {sh : field.Shares} (esh : sh.val = []) :
    online.Member.show_responses_loop ⟨x.first, e⟩ x.task.form x.ready x.key_hat x.first x.mu (alloc.vec.Vec.new _) o sh ⦃ z =>
      z.1 = x.key_hat ∧ Answered x key cs (setOf x).length z.2.1.val z.2.2.val ⦄ := by
  unfold online.Member.show_responses_loop
  have : finish.DIGIT_VALUES.val = 308 := by unfold finish.DIGIT_VALUES; rfl
  refine index_loop _ (fun k (z : field.Shares × alloc.vec.Vec finish.Challenge × field.Shares) => x.first.val ≤ k ∧ z.1 = x.key_hat ∧
    Answered x key cs (k - x.first.val) z.2.1.val z.2.2.val) _ _ _ _ (by omega)
    ⟨le_rfl, rfl, by simp, [], by simp, by simp, esh ▸ holds_nil, by simp⟩ ?_ ?_
  · rintro a it it' ⟨_, chs, z⟩ ha e' ⟨h1, rfl, h2, ws, h3, h4, h5, h6⟩
    simp only [online.Member.show_responses_loop.body, e', bind_tc_ok]
    dsimp only at h2 h5 h6
    obtain ⟨rd, hr⟩ : ∃ c, (setOf x)[a.val - x.first.val]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨c, hcc, hcall⟩ := hP _ _ hr
    have hr' := hr
    rw [set_at (by omega), show x.first.val + (a.val - x.first.val) = a.val by omega] at hr'
    step as ⟨i1, e1⟩; step as ⟨at', e2⟩
    refine spec_bind (read_at hr') fun _ e3 => ?_
    rw [e3]
    step as ⟨i2, e4⟩
    refine spec_bind (slice_at ho (i := (a.val - x.first.val) * 308) (n := 308) (by rw [e2, e1, this]) (by rw [e4, e2, e1, this])
      (by rw [hu, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))) fun sl hsl' => spec_bind (hcall sl hsl') fun ch hch =>
      spec_bind (read_at hr') fun _ e5 => ?_
    rw [e5]
    obtain ⟨w, k', ec, hw, hres, hk'⟩ := id hch
    refine respond_code hr' hres fun v hv => spec_bind (extend_flat (vs := ws ++ [w]) (k := ws.length) (by simp) (by simpa using h5) hv
      (by simp only [List.flatten_append, List.length_append, h4]; simp [hw]; omega)) fun z' hz => ?_
    step as ⟨chs', ech⟩
    refine ⟨_, rfl, by omega, rfl, by simp [ech]; omega, ws ++ [w], by simp; omega, ?_, by simpa [List.take_of_length_le] using hz,
      fun i p hp => ?_⟩
    · simp only [List.flatten_append, List.length_append, h4]; simp [hw]; omega
    obtain ⟨p1, p2⟩ := zip_at hp
    rw [ech] at p2
    by_cases ci : i < chs.val.length
    · rw [List.getElem?_append_left ci] at p2
      obtain ⟨q1, w', q2, q3⟩ := h6 i p (List.getElem?_zip_eq_some.2 ⟨p1, p2⟩)
      exact ⟨q1, w', by rw [List.getElem?_append_left (by omega)]; exact q2, q3⟩
    · have := (List.getElem?_eq_some_iff.1 p2).1
      obtain rfl : i = a.val - x.first.val := by simp at this; omega
      rw [← h2, List.getElem?_concat_length] at p2
      obtain ⟨p, p'⟩ := p
      obtain rfl : rd = p := Option.some.inj (hr.symm.trans p1)
      obtain rfl : ch = p' := Option.some.inj p2
      exact ⟨⟨c, hcc, hch⟩, w, by rw [← h3, List.getElem?_concat_length], hres⟩
  · rintro it it' ⟨_, chs, z⟩ e' ⟨-, rfl, h2⟩
    simp only [online.Member.show_responses_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [show e.val - x.first.val = (setOf x).length by omega] at h2⟩
attribute [local irreducible] Opens Tested respond in
theorem says_responses (hW : Words64) (hA : Answers O) (h : Live O true x y r) (hn : r.shown = 1) {A B} (hi : InSet true x y A B)
    {o : Slice U32} {u} (ho : Holds o.val u) (hu : u.length = (setOf x).length * 308) {cs : List (Circ Fq (Option Sig))}
    (hc : cs.length = (setOf x).length) {s} (hs : x.task.sharing = some s) (hP : ∀ i a, (setOf x)[i]? = some a → ∃ c, cs[i]? = some c ∧
      ∀ o : Slice U32, Holds o.val ((u.drop (i * 308)).take 308) →
        finish.challenge x.mu a.d.deref o ⦃ ch => Second x.task.form s.key x.key_hat a ch c ⦄) :
    online.Member.show_responses x o ⦃ v x' => Says O true x (y.enter O E Ends me req r
      (byShows (settleOn A B) (together false ((suite x.task.form).joint - 1) cs))) v x' ⦄ := by
  obtain ⟨o1, o8⟩ := h.base.once hi.1
  obtain ⟨hne, h8, hsl, hel⟩ := hi.short h.base
  have h64 := hi.2.2.2.1
  unfold online.Member.show_responses
  have hR : finish.RESPONSE_VALUES ⦃ n => n.val = 2816 ⦄ := by
    have := N1_val; have := N2_val
    unfold finish.RESPONSE_VALUES; step*
  refine spec_bind hR fun i _ => ?_
  step as ⟨i1, _⟩; step as ⟨sh, esh⟩
  refine spec_bind (set_end_spec (x := { x with challenges := _ }) o8 (by have := hi.2.2.1; dsimp only; omega)) fun e he =>
    spec_bind (responses_loop ho hu hP h8 (he.trans hsl.symm) esh) ?_
  rintro ⟨_, chs, z⟩ ⟨rfl, h2, ws, h3, h4, h5, h6⟩
  dsimp only at h2 h5 h6
  have lz : ((setOf x).zip chs.val).length = (setOf x).length := by simp [h2]
  obtain ⟨vs, v1, v2, v3, v4⟩ := joint_round (xs := (setOf x).zip chs.val) (cs := cs) (n := fun _ => 2816)
    (call := fun a => respond x.key_hat a.1 a.2 x.task.form) (P := fun a o _ c => Tested s.key a.1 a.2 o c x.task.form)
    (forall₂_of (lz.trans hc.symm) fun i a ha => (h6 i a ha).1.imp fun c hc => ⟨hc.1, by
      have := hc.2; unfold Second at this; exact this⟩)
    (by rw [← List.length_pos_iff, lz, List.length_pos_iff]; exact hne)
  obtain rfl : ws = vs := List.ext_getElem? fun i => by
    by_cases ci : i < ((setOf x).zip chs.val).length
    · obtain ⟨w, q2, q3⟩ := (h6 i _ (List.getElem?_eq_getElem ci)).2
      obtain ⟨v, q4, -, q5⟩ := forall₂_at v1.flip (List.getElem?_eq_getElem ci)
      obtain ⟨_, e1, q6⟩ := spec_imp_exists q3
      rw [e1, spec_ok] at q5
      rw [q2, q4, q6.unique q5]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [← v1.length_eq]; omega)]
  obtain ⟨j, hj⟩ : ∃ j, (suite x.task.form).joint = j + 2 := by cases x.task.form; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [hj, show j + 2 - 1 = j + 1 from rfl, v3]
  have live : Live O true { x with challenges := chs } y r :=
    ⟨{ h.base with }, { h.joined with }, h.many, h.vote, h.locked, h.links, h.view⟩
  refine says_show hW hA live h5 (h4 ▸ by omega) (n := 2) (by rw [if_pos rfl, hn]) (by unfold message.ON_SECOND; rfl)
    fun a b => ⟨rfl, .inr ⟨A, B, hi, h2, fun s' hs' => ?_⟩⟩
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  exact ⟨_, _, _, by rw [hj]; rfl, h5, v2, v4⟩
end Refine.Gyre
