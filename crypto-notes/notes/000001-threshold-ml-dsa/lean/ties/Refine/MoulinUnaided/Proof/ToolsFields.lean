import Refine.MoulinUnaided.Proof.ToolsCoins
/-! # src/rounds.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {c : coins.Coins} {C : Coins} {n : channel.Channel} {ch : Chan} {L : channel.Landed} {l : Landed}

/-- The field f is F, which keeps the protocol's sizes. -/
def One (ps : Parties) (f : wire.Field) (F : Field) : Prop := FieldsAre [f] ps [F]
variable {ps : Parties} {f g : wire.Field} {F G : Field}
omit X in
theorem FieldsAre.join {a b A B} (h : FieldsAre a ps A) (h' : FieldsAre b ps B) (few : A.length + B.length ≤ 1024) :
    FieldsAre (a ++ b) ps (A ++ B) :=
  ⟨by rw [List.map_append, h.eq, h'.eq], by simpa using few, fun f m => (List.mem_append.1 m).elim (h.fine f) (h'.fine f),
    fun f m => (List.mem_append.1 m).elim (h.digit f) (h'.digit f)⟩
omit X in
theorem FieldsAre.nil : FieldsAre [] ps [] := ⟨rfl, by simp, by simp, by simp⟩
omit X in
theorem One.of (e : fieldOf f = F) (fine : F.Fine ps) (d : ∀ k, f.route = .Echo (.Toss k) → k.val ≤ 9) : One ps f F :=
  ⟨by simp [e], by simp, by simpa using fine, by simpa using d⟩
omit X in
theorem One.eq (h : One ps f F) : fieldOf f = F := by simpa using FieldsAre.eq h
omit X in
theorem plain_fine {r entry src dst} (few : entry.length ≤ 256) (sane : ∀ v ∈ entry, v.Sane) (hr : ∀ a b, r ≠ .products a b) :
    (plain r entry src dst).Fine ps :=
  ⟨few, few, fun v m => (List.mem_append.1 m).elim (sane v) (sane v), fun _ => rfl, fun a b e => absurd e (hr a b)⟩
omit X in
theorem sane_q {k} (hk : k ≤ 2 ^ 28) : (Form.mod q k).Sane := by
  simp only [Form.Sane, Form.mod, bitsOf_q]; exact ⟨hk, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
/-- The route of a field that is no product. -/
def routeOf : wire.Route → Route
  | .Listed => .listed | .Summed => .summed | .Echo e => .echo (titleOf e) | .Handed => .handed | .Products => .products 0 []
theorem new_one (r : wire.Route) (hr : r ≠ .Products) (d : ∀ k, r = .Echo (.Toss k) → k.val ≤ 9) {s : Slice _} {entry}
    (hs : formsOf s.val = entry) (few : entry.length ≤ 256) (sane : ∀ v ∈ entry, v.Sane) :
    wire.Field.new r s ⦃ f => One ps f (plain (routeOf r) entry .signers .signers) ⦄ :=
  spec_mono (new_spec r s) fun f ⟨e1, e2, e3, e4, e5⟩ => .of
    (by cases r <;> first | exact absurd rfl hr | simp [fieldOf, plain, routeOf, sideOf, e1, e2, e3, e4, e5, hs])
    (plain_fine few sane (by cases r <;> first | exact absurd rfl hr | exact fun _ _ => nofun)) (e1 ▸ d)
theorem between_one {r entry a b} (h : One ps f (plain r entry a b)) (hr : ∀ a b, r ≠ .products a b) (s t) :
    wire.Field.between f s t ⦃ f => One ps f (plain r entry (sideOf s) (sideOf t)) ⦄ := by
  have fine := h.fine _ (List.mem_singleton_self _)
  have e := h.eq
  simp only [fieldOf, plain, Field.mk.injEq] at e
  exact spec.ret (.of (by simp [fieldOf, plain, e.1, e.2.1, e.2.2.1])
    (plain_fine fine.1 (fun v m => fine.2.2.1 v (List.mem_append_left _ m)) hr) (h.digit f (List.mem_singleton_self _)))
theorem values_one {k : Usize} (hk : k.val ≤ 2 ^ 28) : wire.Field.values k ⦃ f => One ps f (plain .summed [.mod P k.val] .signers .signers) ⦄ :=
  spec_mono (values_spec k) fun f h => .of h.1 (plain_fine (by simp) (by simpa using (sane_small hk).2) nofun) (by simp [h.2])
theorem bytes_one (r : wire.Route) (hr : r ≠ .Products) (d : ∀ k, r = .Echo (.Toss k) → k.val ≤ 9) {k : Usize} (hk : k.val ≤ 2 ^ 28)
    {β} {g : wire.Field → Result β} {Q : β → Prop} (h : ∀ f, One ps f (plain (routeOf r) [.bytes k.val] .signers .signers) → g f ⦃ Q ⦄) :
    (do let v ← moulin_core.pack.Vector.bytes k
        let f ← wire.Field.new r (Array.make 1#usize [v]).to_slice
        g f) ⦃ Q ⦄ :=
  spec_bind (vector_bytes k) fun v hv => spec_bind (new_one r hr d (by simp [formsOf, hv]) (by simp) (by simpa using (sane_small hk).1)) h
theorem toss_one (i : U8) (hi : i.val ≤ 9) : rounds.toss i ⦃ f => One ps f (tossing' i.val .signers .signers) ⦄ :=
  spec_bind opening_form_spec fun v hv => new_one (.Echo (.Toss i)) nofun (fun _ e => by cases e; exact hi) (by simpa using hv)
    (by simp) (by simpa using (sane_small (by norm_num)).1)
theorem commitments_one (k : Usize) (hk : k.val ≤ 5) : rounds.commitments k ⦃ f => One ps f (commitments k.val .signers .signers) ⦄ := by
  unfold rounds.commitments
  refine spec_bind (form_spec (by simp)) fun v hv => ?_
  refine spec_bind (Pₘ := fun e => formsOf e.val = List.replicate k.val (.bytes 128)) ?_ fun e he =>
    new_one .Listed nofun nofun (by simpa using he) (by simp; omega) fun v m => List.eq_of_mem_replicate m ▸ (sane_small (by norm_num)).1
  refine index_loop _ (fun i (e : alloc.vec.Vec _) => formsOf e.val = List.replicate i (.bytes 128)) _ _ k _ (by simp) rfl ?_ ?_
  · intro i it it' e hi en he
    simp only [rounds.commitments_loop.body, en, plumb]
    exact spec_bind (extend_forms (by simp [he, hv]; omega)) fun r hr =>
      spec.ret ⟨_, rfl, by rw [hr, he, vec_deref, hv, List.replicate_succ']; rfl⟩
  · intro it it' e en he
    simp only [rounds.commitments_loop.body, en, plumb]
    exact spec.ret ⟨_, rfl, he⟩
theorem ciphertexts_one : rounds.ciphertexts ⦃ f => One ps f (ciphertexts .signers .signers) ⦄ := by
  simp only [rounds.ciphertexts, plumb, show ext.KEM_CIPHERTEXT = 1568#usize by unfold ext.KEM_CIPHERTEXT; rfl]
  exact spec_bind (vector_bytes _) fun v hv => new_one .Handed nofun nofun (by simp [formsOf, hv]) (by simp)
    (by simpa using (sane_small (by norm_num)).1)
theorem tests_val : rounds.TESTS_P = 6#usize ∧ rounds.TESTS_Q = 21#usize ∧ rounds.CHECK_SHARE = 17#usize ∧ share.SHARE_P = 5895#usize := by
  unfold rounds.TESTS_P placement.DEAL_SUMS rounds.TESTS_Q rounds.CHECK_SHARE share.SHARE_P; exact ⟨rfl, rfl, rfl, rfl⟩
theorem dealt_q : rounds.DEALT_Q ⦃ r => r.val = 1301 ⦄ := by
  simp only [rounds.DEALT_Q, share.SHARE_Q, len_1280, tests_val, plumb]
  step*
theorem dealt_one : rounds.dealt ⦃ f => One ps f (dealt .signers) ⦄ := by
  simp only [rounds.dealt, rounds.DEALT_P, tests_val, plumb]
  step as ⟨i, hi⟩
  refine spec_bind (vector_values _) fun v hv => spec_bind dealt_q fun j hj => spec_bind (vector_values_q _) fun u hu => ?_
  exact new_one .Handed nofun nofun (by simp [formsOf, hv, hu, hi, hj]) (by simp)
    (by simpa using ⟨(sane_small (by norm_num)).2, sane_q (by norm_num)⟩)
theorem empty_one {e a} (he : titleOf e = ascii a) (plain : ∀ k, e ≠ .Toss k) (s t) :
    rounds.empty_echo e s t ⦃ f => One ps f (echo a [] (sideOf s) (sideOf t)) ⦄ := by
  simp only [rounds.empty_echo, plumb]
  refine spec_bind (new_one (ps := ps) (.Echo e) nofun (fun k z => by cases z; exact absurd rfl (plain k)) (entry := [])
    (by simp [formsOf, Std.Array.empty]) (by simp) (by simp)) fun f hf => ?_
  rw [routeOf, he] at hf
  exact between_one hf nofun s t
omit X in
theorem append_val {T} (v u : alloc.vec.Vec T) (h : v.val.length + u.val.length ≤ Usize.max) :
    alloc.vec.Vec.append Global v u ⦃ r => r.1.val = v.val ++ u.val ⦄ := by
  rw [alloc.vec.Vec.append, dif_pos (by simpa using h)]; exact spec.ret (by simp)
omit X in
theorem listed_val {T} {N} (l : List T) (h) : (alloc.slice.Slice.into_vec (Array.make N l h).to_slice).val = l := by
  simp [alloc.slice.Slice.into_vec]

variable (hp : ps.Fine)
include w hp
theorem nonces_spec (s) : rounds.nonces s ⦃ v => FieldsAre v.val ps (nonces (sideOf s)) ⦄ := by
  simp only [rounds.nonces, plumb]
  exact bytes_one .Listed nofun nofun (by simp) fun f hf => spec_bind (between_one hf nofun s .All) fun g hg =>
    spec.ret (by rw [listed_val]; exact hg)
theorem to_all_spec {k : Usize} (hk : k.val ≤ 2 ^ 24) : rounds.opened_to_all k ⦃ f => FieldsAre [f] ps [toAll k.val] ⦄ :=
  spec_bind (values_one (by omega)) fun f hf => between_one hf nofun .Signers .All
theorem fixed_fields : rounds.loading ⦃ f => FieldsAre [f] ps [toAll 7196] ⦄ ∧ rounds.seed ⦃ f => FieldsAre [f] ps [toAll 12] ⦄ ∧
    rounds.handed ⦃ f => FieldsAre [f] ps [handed] ⦄ ∧
    rounds.conversion_sums ⦃ v => FieldsAre v.val ps [toAll 21, echo "weights" [] .signers .new] ⦄ ∧
    (∀ s, rounds.listed_mod_q s ⦃ f => FieldsAre [f] ps [listedQ (sideOf s)] ⦄) ∧
    ∀ s, rounds.stored s ⦃ v => FieldsAre v.val ps (stored (sideOf s)).fields ⦄ := by
  refine ⟨?_, ?_, ?_, ?_, fun s => ?_, fun s => ?_⟩
  · simp only [rounds.loading, tests_val]
    refine spec_bind dealt_q fun j hj => ?_
    step as ⟨i, hi⟩
    exact (show i.val = 7196 by omega) ▸ to_all_spec w hp (by omega)
  · simp only [rounds.seed, show convert.SEED = 12#usize by unfold convert.SEED; rfl]
    exact to_all_spec w hp (by simp)
  · simp only [rounds.handed, plumb]
    exact spec_bind (vector_bytes _) fun v hv => spec_bind (new_one (.Echo .Handed) nofun nofun (entry := [.bytes 64])
      (by simp [formsOf, hv]) (by simp) (by simpa using (sane_small (by norm_num)).1)) fun f hf => between_one hf nofun .Signers .New
  · simp only [rounds.conversion_sums, tests_val, plumb]
    exact spec_bind (to_all_spec w hp (by simp)) fun f hf => spec_bind (empty_one (a := "weights") rfl (fun _ z => by cases z) .Signers .New) fun g hg =>
      spec.ret (by rw [listed_val]; exact hf.join hg (by simp))
  · simp only [rounds.listed_mod_q, tests_val, plumb]
    exact spec_bind (vector_values_q _) fun v hv => spec_bind (new_one .Listed nofun nofun (entry := [.mod q 21])
      (by simp [formsOf, hv]) (by simp) (by simpa using sane_q (by norm_num))) fun f hf => between_one hf nofun s .All
  · simp only [rounds.stored, plumb]
    exact spec_bind (empty_one (a := "stored") rfl (fun _ z => by cases z) s s) fun f hf => spec.ret (by rw [listed_val]; exact hf)
theorem check_fields {e a} (he : titleOf e = ascii a) (plain : ∀ k, e ≠ .Toss k) :
    rounds.check_commit e ⦃ f => FieldsAre [f] ps [echo a [.bytes 81] .signers .signers] ⦄ ∧
    rounds.check_open e ⦃ f => FieldsAre [f] ps [echo a [.bytes 64] .signers .signers] ⦄ := by
  have d : ∀ k, wire.Route.Echo e = .Echo (.Toss k) → k.val ≤ 9 := fun k z => by cases z; exact absurd rfl (plain k)
  simp only [rounds.check_commit, rounds.check_open, tests_val, echo, ← he]
  exact ⟨spec_bind (form_spec (by simp)) fun v hv => new_one (.Echo e) nofun d (by simpa using hv) (by simp)
      (by simpa using (sane_small (by norm_num)).1),
    spec_bind opening_form_spec fun v hv => new_one (.Echo e) nofun d (by simpa using hv) (by simp)
      (by simpa using (sane_small (by norm_num)).1)⟩
theorem deal_test_spec (s) {k : Usize} (hk : k.val ≤ 2 ^ 24) :
    rounds.deal_test s k ⦃ v => FieldsAre v.val ps (dealFields (sideOf s) k.val) ⦄ := by
  simp only [rounds.deal_test, tests_val, plumb]
  refine spec_bind (vector_values _) fun v hv => spec_bind (new_one (ps := ps) .Listed nofun nofun (entry := [.mod P 6])
    (by simp [formsOf, hv]) (by simp) (by simpa using (sane_small (by norm_num)).2)) fun f hf => ?_
  refine spec_bind (between_one hf nofun s .All) fun f1 h1 => spec_bind (values_one (ps := ps) (by simp)) fun f2 h2 => ?_
  refine spec_bind (between_one h2 nofun .Signers .All) fun f3 h3 => spec_bind (values_one (ps := ps) (by omega)) fun f4 h4 => ?_
  exact spec.ret (by rw [listed_val]; exact h3.join (h1.join h4 (by simp)) (by simp))
variable {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ Ly} (B : Box I Ly En σ) {r m : Usize}
  (hm : m.val = σ.signers.length ∧ ps.signers.length = m.val)
include B hm
theorem around_spec {a b : alloc.vec.Vec wire.Field} {la lb A A' T} {s} (ea : a.val = la) (eb : b.val = lb) (ha : FieldsAre la ps A)
    (hb : FieldsAre lb ps A') (e : A ++ En.fields (stepOf s) m ++ A' = T) (few : A.length ≤ 2 ∧ A'.length ≤ 2 := by simp) :
    rounds.around I a s Ly m b ⦃ v => FieldsAre v.val ps T ⦄ := by
  subst ea eb e
  have := usize_big
  have most : (En.fields (stepOf s) m).length ≤ 700 := hm.1 ▸ (B.shape _).1
  unfold rounds.around
  refine spec_bind (B.fields s m ps hm.1 hm.2 hp) fun v hv => ?_
  have l1 := ha.size; have l2 := hb.size; have l3 := hv.size
  refine spec_bind (append_val a v (by omega)) ?_
  rintro ⟨x, _⟩ hx
  dsimp only at hx
  refine spec_bind (append_val x b (by simp [hx]; omega)) ?_
  rintro ⟨y, _⟩ hy
  dsimp only at hy
  exact spec.ret (by rw [hy, hx]; exact (ha.join hv (by omega)).join hb (by simp; omega))
theorem batch_opening_spec : rounds.batch_opening I r Ly m ⦃ v => FieldsAre v.val ps (match r.val with
    | 1 => commitments 3 .signers .signers :: En.fields .upload m | 2 => tossing' 1 .signers .signers :: En.fields .jointKey m
    | _ => En.fields .multiply m) ⦄ := by
  unfold rounds.batch_opening
  split <;> rename_i e <;> simp only [plumb]
  · rw [e]
    exact spec_bind (commitments_one (ps := ps) _ (by simp)) fun f hf =>
      around_spec w hp B hm (listed_val _ _) rfl hf .nil (List.append_nil _)
  · rw [e]
    exact spec_bind (toss_one (ps := ps) _ (by simp)) fun f hf =>
      around_spec w hp B hm (listed_val _ _) rfl hf .nil (List.append_nil _)
  · exact around_spec w hp B hm rfl rfl .nil .nil (List.append_nil _)
theorem keygen_opening_spec : rounds.keygen_opening I r Ly m ⦃ v => FieldsAre v.val ps (keyFields En true m r) ⦄ := by
  unfold rounds.keygen_opening
  split <;> rename_i e <;> simp only [plumb]
  · rw [e]
    exact spec_bind (commitments_one (ps := ps) _ (by simp)) fun f hf => spec_bind (ciphertexts_one (ps := ps)) fun g hg =>
      around_spec w hp B hm (listed_val _ _) (listed_val _ _)
        (hf) (hg) rfl
  · rw [e]
    exact spec_bind (toss_one (ps := ps) _ (by simp)) fun f hf => spec_bind (dealt_one (ps := ps)) fun g hg =>
      around_spec w hp B hm (listed_val _ _) (listed_val _ _)
        (hf) (hg) rfl
  · rw [keyFields]
    · exact spec_bind (toss_one (ps := ps) _ (by simp)) fun f hf =>
      around_spec w hp B hm (listed_val _ _) rfl hf .nil (List.append_nil _)
    all_goals assumption
theorem reshare_opening_spec : rounds.reshare_opening I r Ly m ⦃ v => FieldsAre v.val ps (keyFields En false m r) ⦄ := by
  unfold rounds.reshare_opening
  split <;> rename_i e <;> simp only [plumb]
  · rw [e]
    refine spec_bind (commitments_one (ps := ps) _ (by simp)) fun f hf => spec_bind (between_one hf nofun .New .All) fun f1 h1 => ?_
    refine spec_bind (commitments_one (ps := ps) _ (by simp)) fun f2 h2 => spec_bind (ciphertexts_one (ps := ps)) fun f3 h3 => ?_
    refine spec_bind (between_one h3 nofun .Signers .New) fun f4 h4 => spec_bind (ciphertexts_one (ps := ps)) fun f5 h5 => ?_
    exact spec_bind (between_one h5 nofun .New .All) fun f6 h6 => around_spec w hp B hm (listed_val _ _) (listed_val _ _)
        (h1.join h2 (by simp)) (h4.join h6 (by simp)) rfl
  · rw [e]
    refine spec_bind (toss_one (ps := ps) _ (by simp)) fun f hf => spec_bind (between_one hf nofun .All .All) fun f1 h1 => ?_
    have ne : core.cmp.PartialEq.ne.trait_default wire.Route.Insts.CoreCmpPartialEqRoute f1.route .Handed = ok true := by
      have e := congrArg (·.route) h1.eq
      cases c : f1.route <;> simp [fieldOf, c, tossing', plain] at e
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, wire.Route.Insts.CoreCmpPartialEqRoute,
        wire.Route.Insts.CoreCmpPartialEqRoute.eq, read_discriminant, wire.Route.read_discriminant]
    simp only [wire.Field.with_new_entry, ne, massert, if_true, LawfulMonad.bind_assoc, plumb]
    refine spec_bind (to_vec_spec' _ vclone _) fun v hv => spec_bind (dealt_one (ps := ps)) fun f3 h3 => ?_
    have h2 : One ps { f1 with new_entry := v } { tossing' 1 .all .all with newEntry := [] } := by
      have e := h1.eq
      refine .of (show { fieldOf f1 with newEntry := formsOf v.val } = _ by
        rw [e, show formsOf v.val = [] by simp [hv, formsOf, Std.Array.empty]]; rfl) ⟨by simp [tossing', plain],
        by simp, by simpa [tossing', plain] using (sane_small (by norm_num)).1, fun z => absurd trivial z, nofun⟩
        (h1.digit f1 (List.mem_singleton_self _))
    exact spec_bind (between_one h3 nofun .Signers .New) fun f4 h4 => around_spec w hp B hm (listed_val _ _) (listed_val _ _)
        (h2) (h4) rfl
  · rw [keyFields]
    · exact spec_bind (toss_one (ps := ps) _ (by simp)) fun f hf => spec_bind (between_one hf nofun .New .All) fun g hg =>
      around_spec w hp B hm (listed_val _ _) rfl hg .nil (List.append_nil _)
    all_goals assumption
theorem final_check_fields : rounds.final_check I r Ly m ⦃ v => FieldsAre v.val ps (Prep.checkFields En m r) ⦄ := by
  unfold rounds.final_check
  split <;> rename_i e <;> try simp only [plumb]
  · rw [e]; exact spec_bind (toss_one (ps := ps) _ (by simp)) fun f hf => spec.ret (by rw [listed_val]; exact hf)
  · rw [e]; exact B.fields _ m ps hm.1 hm.2 hp
  · rw [e]; exact spec_bind (toss_one (ps := ps) _ (by simp)) fun f hf => spec.ret (by rw [listed_val]; exact hf)
  · rw [e]; exact B.fields _ m ps hm.1 hm.2 hp
  · rw [Prep.checkFields]
    · exact spec_bind (empty_one (ps := ps) (a := "final") rfl (fun _ z => by cases z) .All .Signers) fun f hf => spec.ret (by rw [listed_val]; exact hf)
    all_goals assumption
end Refine.MoulinUnaided.Wire
