import Refine.Gyre.Proof.UseSettle
/-! # Key generation after the lock: the seed, the public vector and the stored share -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Engine _root_.Gyre.Circuit
variable [X : gyre.Ext] {O : Party.Oracles} {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run}
  {me : Option Party.Identity} {req : Party.Request} {k : Material Fq}

theorem vec_at {v : alloc.vec.Vec U32} {u : List Fq} (ho : Holds v.val u) {a b : Usize} {i n : ℕ} (ha : a.val = i) (hb : b.val = i + n)
    (hl : i + n ≤ u.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) v ⟨a, b⟩ ⦃ z =>
      Holds z.val ((u.drop i).take n) ⦄ := by
  have := ho.length
  step as ⟨z, hz, _⟩
  rw [hz, List.slice, ha, hb, Nat.add_sub_cancel_left]
  exact (ho.drop i).take n
attribute [local irreducible] List.ofFn in
theorem key_parts (k : Material Fq) : let w := List.ofFn k.rho ++ List.ofFn k.s1 ++ List.ofFn k.s2
    w.length = 2832 ∧ w.take 16 = List.ofFn k.rho ∧ (w.drop 16).take 1280 = List.ofFn k.s1 ∧ (w.drop 1296).take 1536 = List.ofFn k.s2 := by
  have l1 : (List.ofFn k.rho).length = 16 := List.length_ofFn
  have l2 : (List.ofFn k.s1).length = 1280 := List.length_ofFn
  have l3 : (List.ofFn k.s2).length = 1536 := List.length_ofFn
  generalize List.ofFn k.rho = a at *; generalize List.ofFn k.s1 = b at *; generalize List.ofFn k.s2 = c at *
  refine ⟨by simp [*], ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' l1]
  · rw [List.append_assoc, List.drop_left' l1, List.take_left' l2]
  · rw [List.drop_left' (by simp [*]), List.take_of_length_le l3.le]
/-- The rounds that open `ρ` and `t`. -/
theorem key_rounds (k : Material Fq) : ∃ kk, keyFinish E k = .ask ⟨[], List.ofFn k.rho⟩ kk ∧ ∀ (o : Slice U32) w (s1 s2 : Slice U32),
    Holds o.val w → w.length = 16 → Holds s1.val (List.ofFn k.s1) → Holds s2.val (List.ofFn k.s2) →
    finish.seed_of o ⦃ seed => mldsa.sample.expand_a .MlDsa65 seed ⦃ a => Opens (kk w) 1536 (finish.public_vector a s1 s2)
      fun _ t c => c = .ret (Rust.fixed 32 seed.val, (t.getD · 0)) ⦄ ⦄ := by
  have e : ∃ kk, keyFinish E k = .ask ⟨[], List.ofFn k.rho⟩ kk := by
    refine ⟨_, Eq.trans (by unfold keyFinish opens; rfl) (congrArg (fun v => Circ.ask ⟨[], v⟩ _) ?_)⟩
    exact List.ext_getElem (by simp) fun i h1 h2 => by
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, nth_lt k.rho (show i < 16 by simpa using h1)]
  obtain ⟨kk, e⟩ := e
  refine ⟨kk, e, fun o w s1 s2 ho hw h1 h2 => ?_⟩
  have ex : ∃ z : field.Shares, Holds z.val (List.ofFn k.rho) := by
    refine ⟨alloc.vec.Vec.from (List.ofFn fun i => U32.ofNatCore (k.rho i).val ((ZMod.val_lt _).trans (by decide))) (by simp; scalar_tac), ?_⟩
    simp [Holds, Rust.nats, List.map_ofFn, Function.comp_def]
  obtain ⟨z, hz⟩ := ex
  obtain ⟨v, k', e', -, -, hP⟩ := key_finishes z s1 s2 k hz h1 h2
  obtain ⟨-, e2⟩ := Circ.ask.inj (e.symm.trans e')
  exact e2 ▸ hP o w ho hw
theorem says_public (hW : Words64) (hA : Answers O) (h : Live O keyed x y r) (hn : r.shown = 1) (hk : Fresh x k) {kk}
    (e : keyFinish E k = .ask ⟨[], List.ofFn k.rho⟩ kk) {o : Slice U32} {w} (ho : Holds o.val w) (hw : w.length = 16) :
    online.Member.show_public x o ⦃ v x' => Says O keyed x (y.enter O E Ends me req r
      (byShows (fun a => .store a.1 a.2 k.s1) (kk w))) v x' ⦄ := by
  obtain ⟨kk', e', hP⟩ := key_rounds k
  obtain rfl : kk = kk' := (Circ.ask.inj (e.symm.trans e')).2
  obtain ⟨l0, -, l2, l3⟩ := key_parts k
  have := N1_val; have := N2_val
  unfold online.Member.show_public
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (Usize.add_spec (x := 16#usize) (y := circuit.N1) (by scalar_tac))
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := circuit.N2) (by scalar_tac))
  obtain ⟨s1, e1, h1⟩ := spec_imp_exists (vec_at hk.2 (a := 16#usize) (b := i) (i := 16) (n := 1280) rfl (by scalar_tac) (by omega))
  obtain ⟨s2, e2, h2⟩ := spec_imp_exists (vec_at hk.2 (a := i) (b := j) (i := 1296) (n := 1536) (by scalar_tac) (by scalar_tac) (by omega))
  simp only [ei, ej, e1, e2, bind_tc_ok]
  refine spec_bind (hP o w s1 s2 ho hw (l2 ▸ h1) (l3 ▸ h2)) fun seed hs => spec_bind hs fun a ⟨v, k', ec, hv, hcall, hret⟩ =>
    spec_bind hcall fun t ht => ?_
  have live : Live O keyed { x with rho := seed } y r := ⟨{ h.base with }, { h.joined with }, h.many, h.vote, h.locked, h.links, h.view⟩
  have ek : byShows (fun a : Rho × Vec 6 Fq => (.store a.1 a.2 k.s1 : Plan Fq)) (kk w) =
      .show v [] fun u => byShows (fun a => .store a.1 a.2 k.s1) (k' u) := by rw [ec]; rfl
  rw [ek]
  exact says_show hW hA live ht (by omega) (n := 2) (by rw [if_pos rfl, hn]) (by unfold message.ON_SECOND; rfl) fun a b =>
    ⟨rfl, .inl ⟨k, v, _, hk, ht, hv, rfl, fun o u ho hu => by rw [hret o u ho hu]; rfl⟩⟩
attribute [local irreducible] List.ofFn in
theorem says_store (hA : Answers O) (h : Live O keyed x y r) (hk : Fresh x k) (id : task.Identity) {o : Slice U32} {w}
    (ho : Holds o.val w) (hw : w.length = 1536) :
    online.Member.store x id o ⦃ v x' => Says O keyed x (y.enter O E Ends (some (caller x id)) req r
      (.store (Rust.fixed 32 x.rho.val) (w.getD · 0) k.s1)) v x' ⦄ := by
  have ht : Holds o.val (List.ofFn fun i : Fin (6 * 256) => w.getD i 0) :=
    (has_nth (k := 6 * 256) (f := (w.getD · 0)) (by have := holds_iff.1 ho; rwa [hw] at this) :)
  have none : x.task.sharing = none := by
    have h1 := h.base.valid.2.2.2.1
    have h2 := h.base.task.sharing
    rw [h.base.task.kind, hk.1] at h1
    generalize x.task.sharing = a at h2 ⊢; generalize y.task.sharing = b at h1 h2
    cases h2 <;> first | rfl | exact absurd rfl (h1.1 rfl)
  have same : bytes x.link.val = y.link := h.base.link fun c => by have := hk.1; rw [c.1] at this; cases this
  obtain ⟨l0, -, l2, -⟩ := key_parts k
  have := N1_val; have big := @usize_big
  unfold online.Member.store
  refine spec_bind (expands.2 x.rho o) ?_
  rintro (_ | key) ⟨h1, h2⟩
  · have hE : ¬ Ends (Rust.fixed 32 x.rho.val) := fun e => by simpa using h1.2 ⟨e, _, ht⟩
    simp only [bind_tc_ok]
    step as ⟨z, _⟩
    simp only [lift, bind_tc_ok, Party.Member.enter, if_neg hE]
    exact (spec_ok _).2 ⟨rfl, rfl, by rw [one_byte]; unfold message.DONE; rfl, ended_inv (r := { r with plan := .stop })
      { h.base with link := fun _ => same, key := fun e => ⟨(h.base.key e).1, fun _ s hs => by rw [none] at hs; cases hs⟩ } { h.joined with } h.many h.vote h.locked { h.links with } rfl rfl rfl⟩
  have hE : Ends (Rust.fixed 32 x.rho.val) := (h1.1 rfl).1
  have hK := h2 key rfl _ ht
  have kc : Keyed x.task.committee := .of_valid (h.base.task.who ▸ h.base.valid.1)
  dsimp only
  unfold online.Member.keep online.Member.share_of
  simp only [LawfulMonad.bind_assoc]
  have el : key.encoded.val.length = 1952 := by
    have := hK.stock.1; rw [hK.set, bytes_length] at this; exact this
  refine spec_bind (sharing_made_spec _ _ key _ _ hK hA) fun sh ⟨e1, hsh⟩ =>
    spec_bind (sharing_certificate_spec sh _ (by rw [e1, el]; decide) hA) fun what hwhat => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (identity_sign_spec id _ what _ hA) fun sg hsg => ?_
  rw [certificate_bytes, identity_sign_eq] at hsg
  have ls : sg.val.length = 4627 := by rw [← bytes_length, hsg, identity_sign_length hA]
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val, ls, ← bytes_length, one_byte]; exact le_trans (by decide) big))
    fun cert hcert => ?_
  step as ⟨i, ei⟩
  refine spec_bind (vec_at hk.2 (i := 16) (n := 1280) rfl (by omega) (by omega)) fun s1 hs1 => spec_bind (to_vec32 s1) fun v1 hv1 => ?_
  step as ⟨lk, elk⟩
  refine spec_bind (committee_name_spec _ kc hA) fun nm hnm => ?_
  try simp only [bind_tc_ok]
  step as ⟨z, _⟩
  simp only [Party.Member.enter, if_pos hE]
  rw [h.joined.shape.sid, h.view] at hsh
  refine ⟨rfl, rfl, by rw [one_byte]; unfold message.DONE; rfl, ended_inv (r := { r with plan := .stop })
    { h.base with link := fun _ => same, key := fun e => ⟨(h.base.key e).1, fun _ s hs => by rw [none] at hs; cases hs⟩, stored := .some ⟨⟨hsh, ?_, h.base.me.1, h.base.task.wide, ?_, ?_⟩, ?_⟩ }
    { h.joined with } h.many h.vote h.locked { h.links with } rfl rfl rfl⟩
  · rw [hnm, h.base.task.who]
  · rw [hv1, ← l2]; exact hs1
  · rw [elk]; exact same
  · show bytes cert.val = _
    rw [hcert, bytes_append, one_byte, deref_val, hsg, hwhat, h.base.called, e1, hK.encoded, hsh.2]
    unfold message.DONE; rfl
end Refine.Gyre
