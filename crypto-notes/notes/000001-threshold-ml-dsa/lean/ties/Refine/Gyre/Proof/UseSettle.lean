import Refine.Gyre.Proof.UseSet
/-! # The band, and the end of a set -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Engine _root_.Gyre.Circuit
variable [X : gyre.Ext] {O : Party.Oracles} {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run}
  {me : Option Party.Identity} {req : Party.Request}

theorem responses_count : finish.RESPONSE_VALUES ⦃ n => n.val = 2816 ⦄ := by
  have := N1_val; have := N2_val
  unfold finish.RESPONSE_VALUES; step*
theorem sum_le_of {γ : Type} {l : List γ} {n : γ → ℕ} {b : ℕ} (h : ∀ a ∈ l, n a ≤ b) : (l.map n).sum ≤ l.length * b := by
  simpa using List.sum_le_card_nsmul (l.map n) b (by simpa using h)
theorem says_band (hW : Words64) (hA : Answers O) (h : Live O true x y r) (hn : r.shown = 2) {A B} (hi : InSet true x y A B)
    (hf : x.task.form = .Wide) (hch : x.challenges.val.length = (setOf x).length)
    {o : Slice U32} {u} (ho : Holds o.val u) (hu : u.length = (setOf x).length * 2816) {cs : List (Circ Fq (Option Sig))}
    (hc : cs.length = (setOf x).length) {s} (hs : x.task.sharing = some s)
    (hP : ∀ (i : ℕ) a, ((setOf x).zip x.challenges.val)[i]? = some a → ∃ c, cs[i]? = some c ∧ ∀ o : Slice U32,
      Holds o.val ((u.drop (i * 2816)).take 2816) → finish.Doubt.new s.key a.2 a.1.d.deref o ⦃ d => Third a.1 d c ⦄) :
    online.Member.show_band x o ⦃ v x' => Says O true x (y.enter O E Ends me req r (byShows (settleOn A B) (together false 1 cs))) v x' ⦄ := by
  obtain ⟨hne, h8, hsl, hel⟩ := hi.short h.base
  have h64 := hi.2.2.2.1
  unfold online.Member.show_band online.Member.show_band_loop1 online.Member.show_band_loop2
  rw [hs]
  have hlc : (alloc.vec.Vec.len x.challenges).val = (setOf x).length := hch
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec finish.Doubt) => z.val.length = k ∧ ∀ (i : ℕ) (a : circuit.Ready × finish.Doubt),
      ((setOf x).zip z.val)[i]? = some a → ∃ c, cs[i]? = some c ∧ Third a.1 a.2 c)
    (fun z : task.Sharing × alloc.vec.Vec finish.Doubt => z.1 = s ∧ z.2.val.length = (setOf x).length ∧
      ∀ (i : ℕ) (a : circuit.Ready × finish.Doubt), ((setOf x).zip z.2.val)[i]? = some a → ∃ c, cs[i]? = some c ∧ Third a.1 a.2 c)
    _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro k it it' z hk e ⟨h1, h2⟩
    simp only [online.Member.show_band_loop1.body, e, bind_tc_ok]
    obtain ⟨a, ha⟩ : ∃ a, ((setOf x).zip x.challenges.val)[k.val]? = some a := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨c, hcc, hcall⟩ := hP _ _ ha
    obtain ⟨a1, a2⟩ := zip_at ha
    refine spec_bind responses_count fun i1 e1 => ?_
    step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
    refine spec_bind responses_count fun i4 e4 => ?_
    step as ⟨i5, e5⟩
    refine spec_bind (slice_at ho (i := k.val * 2816) (n := 2816) (by rw [e2, e1]) (by rw [e5, e3, e4, Nat.succ_mul])
      (by rw [hu, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))) fun sl hsl' => ?_
    step as ⟨i6, e6⟩
    refine spec_bind (read_at (a := a.1) (by rw [e6, ← set_at (by omega)]; exact a1)) fun _ e7 => spec_bind (read_at a2) fun _ e8 => ?_
    subst e7 e8
    refine spec_bind (hcall sl hsl') fun d hd => ?_
    step as ⟨z', ez⟩
    refine ⟨_, rfl, by simp [ez, h1], fun i p hp => ?_⟩
    obtain ⟨p1, p2⟩ := zip_at hp
    rw [ez] at p2
    by_cases ci : i < z.val.length
    · rw [List.getElem?_append_left ci] at p2
      exact h2 i p (List.getElem?_zip_eq_some.2 ⟨p1, p2⟩)
    · have := (List.getElem?_eq_some_iff.1 p2).1
      obtain rfl : i = k.val := by simp at this; omega
      rw [← h1, List.getElem?_concat_length] at p2
      rw [← Option.some.inj p2, ← Option.some.inj (a1.symm.trans p1)]
      exact ⟨c, hcc, hd⟩
  · rintro it it' z e ⟨h1, h2⟩
    simp only [online.Member.show_band_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1.trans hlc, h2⟩
  rintro ⟨_, ds⟩ ⟨rfl, h1, h2⟩
  dsimp only at h1 h2 hs
  have lz : ((setOf x).zip ds.val).length = (setOf x).length := by simp [h1]
  have each (d) (hd : d ∈ ds.val) : finish.Doubt.opens d ⦃ n => n.val = opensOf d ⦄ ∧ opensOf d ≤ 120 := by
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hd
    obtain ⟨c, -, hc⟩ := h2 i ((setOf x)[i]'(by omega), ds.val[i]) (List.getElem?_zip_eq_some.2 ⟨by simp, by simp⟩)
    exact ⟨hc.1, hc.2.1⟩
  obtain ⟨vs, v1, v2, v3, v4⟩ := joint_round (xs := (setOf x).zip ds.val) (cs := cs) (n := fun a => opensOf a.2)
    (call := fun a => finish.Doubt.masks a.2 a.1) (P := fun a o _ c => finish.Doubt.accepts a.2 o ⦃ Told (ok a.1.m) 1280 c ⦄)
    (forall₂_of (lz.trans hc.symm) fun i a ha => (h2 i a ha).imp fun c hc => ⟨hc.1, hc.2.2.2⟩)
    (by rw [← List.length_pos_iff, lz, List.length_pos_iff]; exact hne)
  have hlv : vs.flatten.length < 2 ^ 24 := by
    have := sum_le_of (l := (setOf x).zip ds.val) (n := fun a => opensOf a.2) fun a ha => (each _ (List.of_mem_zip ha).2).2
    omega
  have big := @usize_big
  refine spec_bind (band_values_spec ds.deref (fun d hd => (each d (deref_val ds ▸ hd)).1) (by
    have := sum_le_of (l := ds.val) (n := opensOf) fun d hd => (each d hd).2
    rw [deref_val]; omega)) fun i1 _ => ?_
  step as ⟨sh, esh⟩
  have hld : (alloc.vec.Vec.len ds).val = (setOf x).length := h1
  refine spec_bind (index_loop _ (fun k (z : field.Shares) => Holds z.val (vs.take k).flatten) (fun z => Holds z.val vs.flatten)
    _ _ _ (by simp) (by simpa [esh] using holds_nil) ?_ ?_) fun sh hsh => ?_
  · intro k it it' z hk e hz
    simp only [online.Member.show_band_loop2.body, e, bind_tc_ok]
    obtain ⟨a, ha⟩ : ∃ a, ((setOf x).zip ds.val)[k.val]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v, hv, -, hcall⟩ := forall₂_at v1.flip ha
    obtain ⟨a1, a2⟩ := zip_at ha
    refine spec_bind (read_at a2) fun _ e1 => ?_
    step as ⟨i6, e6⟩
    refine spec_bind (read_at (a := a.1) (by rw [e6, ← set_at (by omega)]; exact a1)) fun _ e7 => ?_
    subst e1 e7
    exact spec_bind hcall fun d hd => spec_bind (extend_flat hv hz hd hlv) fun z' hz' => (spec_ok _).2 ⟨_, rfl, hz'⟩
  · intro it it' z e hz
    simp only [online.Member.show_band_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [← v1.length_eq]; omega)] at hz⟩
  rw [v3, ← hs]
  exact says_show (x := { x with doubts := ds }) hW hA ⟨{ h.base with }, { h.joined with }, h.many, h.vote, h.locked, h.links, h.view⟩
    hsh hlv (n := 3) (by rw [if_pos rfl, hn]) (by unfold message.ON_THIRD; rfl) fun a b => ⟨rfl, hf, A, B, hi, h1, each, _, _, _, rfl, hsh, v2, v4⟩
theorem spend_loop (v : alloc.vec.Vec circuit.Ready) {a b : Usize} (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    online.Member.settle_loop ⟨a, b⟩ v ⦃ w => w.val.length = v.val.length ∧ w.val.drop b.val = v.val.drop b.val ⦄ := by
  unfold online.Member.settle_loop
  refine index_loop _ (fun _ (w : alloc.vec.Vec circuit.Ready) => w.val.length = v.val.length ∧ w.val.drop b.val = v.val.drop b.val)
    _ _ _ _ hab ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' w hk e ⟨h1, h2⟩
    simp only [online.Member.settle_loop.body, e, bind_tc_ok]
    step as ⟨z, back, _, eb⟩
    step as ⟨z', _⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, List.length_set, List.drop_set_of_lt hk]
    exact ⟨h1, h2⟩
  · rintro it it' w e h
    simp only [online.Member.settle_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The last vector of an accepted attempt, and its length. -/
def maskOf : circuit.Form → Option circuit.Ready → Result field.Shares
  | .Short, some a => finish.mask a | .Wide, some a => ok a.m | _, none => fail .panic
def maskLen : circuit.Form → ℕ | .Short => 640 | .Wide => 1280
theorem one_byte (k : U8) (h) : bytes (alloc.slice.Slice.into_vec (Array.make 1#usize [k] h).to_slice).val = [Party.byte k.val] := by
  simp [alloc.slice.Slice.into_vec, Array.make, bytes, byte, Party.byte, Fin.ext_iff]
theorem tell_mask {v : alloc.vec.Vec circuit.Ready} {j : Usize} {a} (ha : v.val[j.val]? = some a) {fm w} {wide : Bool}
    (hw : wide = true ↔ fm = .Wide) (hc : maskOf fm (some a) ⦃ z => Holds z.val w ⦄) (hl : w.length = maskLen fm)
    {out : alloc.vec.Vec U8} (ho : out.val.length = 1) :
    (if wide then do
        let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready) v j
        wire.pack out r.m.deref 0#usize circuit.N1
      else do
        let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready) v j
        let s1 ← finish.mask r
        let i ← finish.MASK_VALUES
        wire.pack out s1.deref 0#usize i : Result _) ⦃ z => bytes z.val = bytes out.val ++ Party.pack w ⦄ := by
  have big := @usize_big
  have := N1_val
  cases fm
  · rw [if_neg (by simpa using hw)]
    refine spec_bind (read_at ha) fun _ e => e ▸ spec_bind hc fun z hz => ?_
    have hm : finish.MASK_VALUES ⦃ n => n.val = 640 ⦄ := by unfold finish.MASK_VALUES; step*
    have := hz.length
    refine spec_bind hm fun i hi => pack_spec _ _ _ _ _ (by simp) (by rw [deref_val]; simp [maskLen] at hl; omega) ?_
      (by rw [hl, ho]; exact le_trans (by decide) big)
    rw [deref_val, hi]; simpa [List.take_of_length_le (show z.val.length ≤ 640 by simp [maskLen] at hl; omega)] using hz
  · rw [if_pos (hw.2 rfl)]
    replace hc : Holds a.m.val w := (spec_ok a.m).1 hc
    have := hc.length
    refine spec_bind (read_at ha) fun _ e => e ▸ pack_spec _ _ _ _ _ (by simp) (by rw [deref_val]; simp [maskLen] at hl; omega) ?_
      (by rw [hl, ho]; exact le_trans (by decide) big)
    rw [deref_val, N1_val]; simpa [List.take_of_length_le (show a.m.val.length ≤ 1280 by simp [maskLen] at hl; omega)] using hc
open Classical in
theorem says_settle (hW : Words64) (hA : Answers O) (h : Live O true x y r) {A B} (hi : InSet true x y A B) {o : Slice U32}
    {cs : List (Circ Fq (Option Sig))} (hc : cs.length = (setOf x).length) {s} (hs : x.task.sharing = some s)
    (hj : (if x.task.form = .Wide then online.first_cleared x.doubts.deref o else online.first_accepted s.key x.challenges.deref o) ⦃ j =>
      FirstOf (fun i b => ∃ c, cs[i]? = some c ∧ Told (maskOf x.task.form (setOf x)[i]?) (maskLen x.task.form) c b) cs.length j.val ⦄) :
    online.Member.settle x o ⦃ v x' => Says O true x (y.enter O E Ends me req r (settleOn A B cs)) v x' ⦄ := by
  obtain ⟨o1, o8⟩ := h.base.once hi.1
  obtain ⟨hne, h8, hsl, hel⟩ := hi.short h.base
  obtain ⟨hk, -, hf, h64, s₀, hs₀, m, ms, n, hm, hp, hn, rfl, rfl⟩ := hi
  unfold online.Member.settle
  refine spec_bind (set_end_spec o8 (by omega)) fun e he => spec_bind (form_eq _ _) fun wide hw => ?_
  obtain ⟨j, ej, hj⟩ := spec_imp_exists hj
  have hjl := hj.1
  obtain ⟨c, ec, hc'⟩ := spec_imp_exists (Usize.add_spec (x := x.first) (y := j) (by scalar_tac))
  have e1 : (if wide then do
        let i1 ← online.first_cleared x.doubts.deref o
        let chosen1 ← x.first + i1
        ok (s, chosen1)
      else do
        let i1 ← online.first_accepted s.key x.challenges.deref o
        let chosen1 ← x.first + i1
        ok (s, chosen1) : Result (task.Sharing × Usize)) = ok (s, c) := by
    split <;> rename_i c'
    · rw [if_pos (hw.1 c')] at ej; simp only [ej, ec, bind_tc_ok]
    · rw [if_neg (mt hw.2 c')] at ej; simp only [ej, ec, bind_tc_ok]
  rw [hs]
  simp only [e1, bind_tc_ok, Std.uncurry_apply_pair]
  rw [← hs]
  have left {v : alloc.vec.Vec circuit.Ready} (h1 : v.val.length = x.ready.val.length) (h2 : v.val.drop e.val = x.ready.val.drop e.val)
      (st vw mm) : Left { x with stage := st, view := vw, ready := v, first := e } y mm
        (spend (suite x.task.form) H (.of (s₀.rho, E s₀.rho) s₀.t) s₀.t y.s1 (y.task.atOnce - 1) n mm ms) :=
    ⟨s₀, hs₀, ms, n, by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [h2, he]; exact hp, by omega, rfl⟩
  have key := settle_chosen (spend (suite x.task.form) H (.of (s₀.rho, E s₀.rho) s₀.t) s₀.t y.s1 (y.task.atOnce - 1) n none ms)
    (spend (suite x.task.form) H (.of (s₀.rho, E s₀.rho) s₀.t) s₀.t y.s1 (y.task.atOnce - 1) n (some m) ms) hj
  by_cases cj : j.val < cs.length
  · have cc : c < e := by scalar_tac
    rw [if_pos cj] at key
    obtain ⟨w, e2, hw1, hw2⟩ := key
    simp only [if_pos cc, LawfulMonad.bind_assoc]
    step as ⟨out, eo⟩
    obtain ⟨a, ha⟩ : ∃ a, (setOf x)[j.val]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ha] at hw2
    refine spec_bind (tell_mask (by rw [hc', ← set_at (by omega)]; exact ha) hw hw2 hw1 (by simp [eo])) fun out' ho => ?_
    step as ⟨em, eem⟩
    refine spec_bind (view_spec hA _ _ _) fun vw hv => ?_
    try simp only [bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (spend_loop _ (by omega) (by omega)) fun v ⟨h1, h2⟩ => (spec_ok _).2 ?_
    have kind : y.task.kind ≠ .reshare := by rw [h.base.task.kind, hk]; nofun
    rw [e2]
    simp only [Party.Member.enter, if_neg kind]
    refine ⟨rfl, rfl, ?_, Live.inv (r := { r with plan := _, view := O.view r.view 15 [] })
      ⟨{ h.base with }, { h.joined with }, h.many, h.vote, h.locked, { h.links with }, ?_⟩ rfl (Used.congr (y := y) ⟨hk, left h1 h2 _ _ none⟩ rfl rfl)⟩
    · rw [ho, eo]; unfold message.MASK; rfl
    · rw [hv, h.view, eem]; unfold message.SIGNED; rfl
  have cc : ¬ c < e := by scalar_tac
  rw [if_neg cj] at key
  simp only [if_neg cc, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (spend_loop _ (by omega) (by omega)) fun v ⟨h1, h2⟩ => ?_
  rw [key]
  split
  · exact says_digits (x := { x with ready := v, first := e }) hW hA
      ⟨{ h.base with }, { h.joined with }, h.many, h.vote, h.locked, h.links, h.view⟩ hk hs₀ (left h1 h2 _ _ _) (by scalar_tac) hm
  · obtain rfl : ms = [] := by
      have := hp.length_eq
      rw [List.length_drop] at this
      exact List.length_eq_zero_iff.1 (by scalar_tac)
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ?_
    rw [spend_nil]
    simp only [Party.Member.enter, h.locked, if_true]
    refine ⟨rfl, rfl, by rw [one_byte]; unfold message.DONE; rfl, ended_inv (r := { r with plan := .stop, locked := true })
      { h.base with } { h.joined with } h.many h.vote rfl { h.links with } rfl rfl rfl⟩
end Refine.Gyre
