import Refine.RimeOpen.Proof.Face.Held
/-! # open_link.rs: the calls before a batch, Commit and Reveal -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
namespace Opening
theorem post_pos {c a b : Prop} {_ : Decidable c} (h : c) (ha : a) : if c then a else b := (if_pos h).mpr ha
theorem post_neg {c a b : Prop} {_ : Decidable c} (h : ¬ c) (hb : b) : if c then a else b := (if_neg h).mpr hb
theorem err_refused {α : Type} : Refuses (.Err .Refused : Res α) .refused := ⟨_, rfl, rfl⟩
section
variable {ℓ : Line} {u : Table ℓ}
theorem each_length {ι : Type} {v : List Text} {l : List ι} {f} (h : Each v l f) : v.length = l.length := by
  simpa [owned] using congrArg List.length h
theorem each_mem {ι : Type} {v : List Text} {l : List ι} {f} (h : Each v l f) {b} (hb : b ∈ v) : ∃ j ∈ l, f j = bytes b.val :=
  List.mem_map.1 ((show owned v = _ from h) ▸ List.mem_map_of_mem (f := fun s : Text => bytes s.val) hb)
theorem lists_slot {v : List Text} (h : v.length = u.signers.card) : u.Lists v (u.slot v) := by
  refine List.ext_getElem (by simp [owned, h]) fun i h1 h2 => ?_
  rw [List.getElem_map, Table.slot, entry, (listOf_nodup _).idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
theorem slot_room {v : List Text} (hv : ∀ b ∈ v, Room b.val.length) (j) : Room (u.slot v j).length := by
  have := Sess.big
  rw [Table.slot, entry, List.getD_eq_getElem?_getD]
  cases e : (owned v)[(listOf u.signers).idxOf j]? with
  | none => simp [Room]; omega
  | some x =>
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    simpa using hv b hb
theorem value_room (idle : ∀ w ∈ u.waits, ∀ j ∈ u.signers, ∀ z, w j = .held z → z = [] ∨ z.length = 64) {v : List Text} (hv : ∀ b ∈ v, Room b.val.length)
    {j} (hj : j ∈ u.signers) : Room (u.value v j).length := by
  have := Sess.big
  have s := slot_room (u := u) hv j
  unfold Table.value Room at *
  cases e : u.waits with
  | none => simp; omega
  | some w =>
    rw [Option.elim_some]
    cases f : w j with
    | due a b => simp only [List.length_drop]; omega
    | held z => rcases idle w e j hj z f with c | c <;> simp only [c, List.length_nil] <;> omega
theorem failed_batch (e P) : (u.failed e P).batch = u.batch ∧ (u.failed e P).counts = u.counts := by cases e <;> exact ⟨rfl, rfl⟩
theorem failed_idle (idle : ∀ w ∈ u.waits, ∀ j ∈ u.signers, ∀ z, w j = .held z → z = [] ∨ z.length = 64) (e P) :
    ∀ w ∈ (u.failed e P).waits, ∀ j ∈ (u.failed e P).signers, ∀ z, w j = .held z → z = [] ∨ z.length = 64 := by
  cases e <;> first | exact idle | exact fun _ h => nomatch h
theorem failed_unpaired (n : ∀ j, ¬ u.Peer j) (e P) : ∀ j, ¬ (u.failed e P).Peer j := by
  cases e <;> first | exact n | exact fun _ ⟨_, _, h, _⟩ => nomatch h
end
end Opening
open Opening
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [X : rime.Ext] {J : OpenSession → Record φ κ → Prop}
  {y : group.Group} (hℓ : ℓ ∈ lines) (hX : Computes φ O) (hJ : Judges O g J y) (hy : dig y.gid = g.gid)
set_option linter.unusedSectionVars false
include hℓ hX hJ hy
theorem face_new (ht : y.row.t.val = ℓ.t) (hn : y.row.n.val = ℓ.n) (hf : params.Row.form y.row = ok .Open) : ∀ order : Slice U16, OpenCoordinator.new y order ⦃ r =>
    ((∀ l : List (Fin ℓ.n), l.Perm (List.finRange _) → nats order.val ≠ l.map (·.val + 1)) → Refuses r .refused) ∧
    ∀ l : List (Fin ℓ.n), l.Perm (List.finRange _) → nats order.val = l.map (·.val + 1) →
      Gives r (IsFace O g J · ⟨l, fun _ => [], ∅, ∅, none, none, (0#u64, 0#u64)⟩) ⦄ := fun order => by
  unfold OpenCoordinator.new
  rw [hf, bind_tc_ok, Host.form_ne, bind_tc_ok, if_neg (by simp)]
  refine spec_bind (new_spec (O := O) hℓ y hy ht hn order) fun r ⟨h1, h2⟩ => ?_
  rcases r with d | e
  · exact Sess.try_ok _ _ ((spec_ok _).2 ⟨fun a => (nomatch h1 a), fun l a b =>
      ⟨_, rfl, gives_ok (P := (IsDesk O g · _)) (h2 l a b), rfl, rfl, fun _ h => (nomatch h), fun _ _ h => (nomatch h),
        fun _ _ ⟨_, _, h, _⟩ => (nomatch h)⟩⟩)
  · refine Sess.try_err _ _ ?_
    dsimp only; rw [Sess.residual]
    exact (spec_ok _).2 ⟨fun a => by cases h1 a; exact err_refused, fun l a b => by obtain ⟨_, c, -⟩ := h2 l a b; cases c⟩
theorem face_sound : ∀ k u, IsFace O g J k u → u.order.Perm (List.finRange _) ∧ (∀ j, u.handle j = [] ∨ (u.handle j).length = 64) ∧
    (∀ x ∈ u.batch, ∃ t, J x t ∧ t.S.1 = u.signers) ∧
    (u.batch = none → ∀ w ∈ u.waits, ∀ j ∈ u.signers, ∀ z, w j = .held z → z = [] ∨ z.length = 64) := fun _ _ h => ⟨h.desk.perm, h.desk.whole, h.inner, h.idle⟩
theorem face_shows : ∀ k u, IsFace O g J k u → k.order ⦃ o => nats o.val = u.order.map (·.val + 1) ⦄ ∧ k.signers ⦃ s => s.val = setNo u.signers ⦄ ∧
    k.is_open = ok u.batch.isSome ∧ k.suspects ⦃ s => s.val = setNo u.suspects ⦄ ∧ k.attempts = ok u.counts ∧
    ∀ (j : U16) (b : Slice U8), k.answers y j b ⦃ a => a = true ↔ ∃ i : Fin ℓ.n, j.val = i.val + 1 ∧ u.Answers O g i (bytes b.val) ⦄ := fun k u h =>
  ⟨(spec_ok _).2 (by rw [deref_val]; exact h.desk.order), signers_spec hℓ h.desk, by rw [OpenCoordinator.is_open, h.batch]; rfl, (spec_ok _).2 h.desk.suspects,
    by rw [OpenCoordinator.attempts, h.counts], fun j b => spec_mono (answers_spec hℓ h.desk j b) fun _ e => e.trans (and_iff_right hy)⟩
theorem face_forget : ∀ k u s, IsFace O g J k u → k.forget s ⦃ k' => IsFace O g J k' { u.forget (parts ℓ s) with
    waits := if u.batch.isSome then u.waits else u.waits.map fun w j => if j ∈ parts ℓ s then .held [] else w j } ⦄ := fun k u s h => by
  unfold OpenCoordinator.forget
  refine spec_bind (forget_spec hℓ h.desk s) fun d hd => ?_
  obtain hb | ⟨x, hb⟩ := Option.eq_none_or_eq_some u.batch
  · rw [if_neg (show ¬ u.batch.isSome by rw [hb]; simp)]
    dsimp only
    rw [if_pos (by rw [h.batch, hb]; rfl)]
    refine spec_bind (mute_spec hℓ hd s) fun d' hd' => (spec_ok _).2 ⟨hd', h.batch, h.counts, h.inner, fun _ w' a j hj z e => ?_, fun _ j ⟨hj, w', a, q, e⟩ => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Option.mem_map.1 a
      dsimp only at e
      split at e
      · cases e; exact .inl rfl
      · exact h.idle hb w hw j hj z e
    · obtain ⟨w, hw, rfl⟩ := Option.mem_map.1 a
      dsimp only at e
      split at e
      · cases e
      · exact h.unpaired hb j ⟨hj, w, hw, q, e⟩
  · rw [if_pos (show u.batch.isSome by rw [hb]; rfl)]
    dsimp only
    rw [if_neg (by rw [h.batch, hb]; simp)]
    exact (spec_ok _).2 ⟨hd, h.batch, h.counts, h.inner, h.idle, h.unpaired⟩
theorem face_offer : ∀ k u (names : Slice (Array U8 32#usize)), IsFace O g J k u → k.offer y names ⦃ r k' =>
    if u.batch.isSome ∨ u.waits.isSome ∨ names.length ≠ ℓ.t then Refuses r .refused ∧ k' = k else
      let w (j : Fin ℓ.n) : Wait := if u.handle j = [] then .due .Offer ((names.val.map key).getD ((listOf u.signers).idxOf j) 0).bytes else .held (u.handle j)
      Gives r (fun out => u.Lists out.val fun j => (w j).request) ∧ IsFace O g J k' { u with waits := some w, gone := ∅ } ⦄ := fun k u names h => by
  unfold OpenCoordinator.offer
  dsimp only
  by_cases hb : u.batch.isSome
  · rw [if_pos (by rw [h.batch]; exact hb)]
    exact (spec_ok _).2 (post_pos (.inl hb) ⟨err_refused, rfl⟩)
  rw [if_neg (by rw [h.batch]; exact hb)]
  simp only [lift, bind_tc_ok]
  by_cases hn : u.waits.isSome ∨ names.length ≠ ℓ.t
  · rw [offer_refused hℓ h.desk names _ _ (.inr hn), bind_tc_ok]
    refine Sess.try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (post_pos (.inr hn) ⟨err_refused, rfl⟩)
  refine spec_bind (offer_spec hℓ hX h.desk hy names _ rfl (not_not.1 (not_or.1 hn).2) (Option.not_isSome_iff_eq_none.1 (not_or.1 hn).1)) ?_
  rintro ⟨r, d⟩ ⟨rfl, hd⟩
  refine Sess.try_ok _ _ (spec_bind (requests_spec hℓ hd rfl) fun out ho => (spec_ok _).2 (post_neg (not_or.2 ⟨hb, hn⟩)
    ⟨⟨_, rfl, ho⟩, hd, h.batch, h.counts, h.inner, ?_, ?_⟩))
  · rintro - w ⟨⟩ j - z e
    dsimp only at e
    split at e
    · cases e
    · cases e; exact h.desk.whole j
  · rintro - j ⟨-, w, ⟨⟩, q, e⟩
    dsimp only at e
    split at e <;> cases e
theorem face_begin : ∀ k u (v : Slice Text) salts, IsFace O g J k u → (∀ b ∈ v.val, Room b.val.length) → k.begin y v salts ⦃ r k' =>
    if u.batch.isSome ∨ ¬ u.Fits O g v.val then Refuses r .refused ∧ k' = k else
      ∃ w s r₀, u.Holds w (u.value v.val) ∧ (s : U16).val = setNo u.signers ∧ OpenSession.begin y s w salts = ok r₀ ∧ match r₀ with
        | .Ok z => r = .Ok z.2 ∧ IsFace O g J k' { u.keep fun _ => [] with waits := some fun j => .due .Commit (u.slot z.2.val j), batch := some z.1 }
        | .Err .Refused => r = .Err .Refused ∧ k' = k
        | .Err e => r = .Err e ∧ IsFace O g J k' ((u.keep (u.value v.val)).failed e (u.signers.filter fun j => u.value v.val j = [])) ⦄ := fun k u v salts h hv => by
  have big := Sess.big
  have two := (line_sizes hℓ).1
  unfold OpenCoordinator.begin
  dsimp only
  by_cases hb : u.batch.isSome
  · rw [if_pos (by rw [h.batch]; exact hb)]
    exact (spec_ok _).2 (post_pos (.inl hb) ⟨err_refused, rfl⟩)
  rw [if_neg (by rw [h.batch]; exact hb)]
  have hb' : u.batch = none := by simpa using hb
  refine spec_bind (take_spec (y := y) hℓ h.desk v) fun r hr => ?_
  by_cases hf : u.Fits O g v.val
  swap
  · rw [if_neg fun a => hf a.2] at hr
    subst hr
    refine Sess.try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (post_pos (.inr hf) ⟨err_refused, rfl⟩)
  rw [if_pos ⟨hy, hf⟩] at hr
  obtain ⟨w, rfl, hw⟩ := hr
  refine Sess.try_ok _ _ (spec_bind (signers_spec hℓ h.desk) fun s hs => ?_)
  have room : ∀ b ∈ w.deref.val, Room b.val.length := fun b m => by
    unfold Table.Holds at hw
    split at hw
    · obtain ⟨j, hj, e⟩ := each_mem hw m
      have := value_room (h.idle hb') hv ((mem_listOf _ _).1 hj)
      rwa [e, Rust.bytes_length] at this
    · rw [hw] at m; cases m
  have card := signers_card hℓ h.desk.perm
  let S : SignerSet (G φ κ) := ⟨u.signers, card⟩
  obtain ⟨r₀, e₀, h₀⟩ := spec_imp_exists (hJ.begin s w.deref salts room)
  rw [e₀, bind_tc_ok]
  replace h₀ := h₀.2 S hs
  have lists (n : ¬ Refuses r₀ .refused) : u.Lists w.deref.val (u.value v.val) := by
    unfold Table.Holds at hw
    split at hw
    · exact hw
    · rw [if_pos (.inl (by rw [Slice.length, hw, List.length_nil]; omega))] at h₀; exact (n h₀).elim
  have no : ¬ (u.batch.isSome ∨ ¬ u.Fits O g v.val) := by simp [hb, hf]
  rcases r₀ with ⟨x, req⟩ | e
  · obtain ⟨b, -, hreq, hx⟩ := begins hJ (S := S) ⟨s, salts, hs, room, e₀⟩
    have len := each_length (lists not_refuses)
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ (vec_clone _)) fun z hz => spec_bind (keep_spec hℓ h.desk z.deref (f := fun _ => []) ?_) fun d hd =>
      spec_bind (ask_spec hℓ hX hd .Commit (by simp) req.deref ?_ ?_) fun d' hd' => (spec_ok _).2 (post_neg no
        ⟨w.deref, s, _, hw, hs, e₀, rfl, by rw [deref_val] at hd'; exact hd'.with _ _, rfl, h.counts, ?_, fun a => (nomatch a), fun a => nomatch a⟩)
    · rw [Table.Lists, Each, deref_val, hz.1, owned, List.map_replicate, List.map_const', ← len, deref_val]; rfl
    · rw [Slice.length, deref_val]; exact (each_length hreq).trans ((listOf_length _).trans card)
    · intro q m
      rw [deref_val] at m
      obtain ⟨j, -, e⟩ := each_mem hreq m
      have : q.val.length = 98 := by rw [← Rust.bytes_length, ← e]; simp [commitRequestBytes, le16]
      exact ⟨fun c => by simp [c] at this, by unfold Room; omega⟩
    · rintro _ ⟨⟩; exact ⟨_, hx, rfl⟩
  · have tail (n : e ≠ .Refused) : (do
        let d ← link.Desk.keep k.d 0#u8 w.deref
        let i ← link.Desk.silent d w.deref
        let (_, d') ← link.Desk.fail d e i
        ok ((.Err e : Res (alloc.vec.Vec Text)), { k with d := d' })) ⦃ r k' => r = .Err e ∧
          IsFace O g J k' ((u.keep (u.value v.val)).failed e (u.signers.filter fun j => u.value v.val j = [])) ⦄ := by
      have l := lists fun ⟨a, b, c⟩ => n (by cases b; cases e <;> first | rfl | cases c)
      refine spec_bind (keep_spec hℓ h.desk _ l) fun d hd => spec_bind (silent_spec hℓ hd _ l) fun i hi => spec_bind (fail_spec hℓ hd e i hi) ?_
      rintro ⟨b, d'⟩ ⟨hd', -⟩
      exact (spec_ok _).2 ⟨rfl, hd', h.batch.trans (failed_batch (u := u.keep _) _ _).1.symm,
        h.counts.trans (failed_batch (u := u.keep _) _ _).2.symm,
        fun x a => (nomatch hb'.symm.trans ((failed_batch (u := u.keep _) _ _).1.symm.trans a)), fun _ => failed_idle (u := u.keep _) (h.idle hb') _ _,
        fun _ => failed_unpaired (u := u.keep _) (h.unpaired hb') _ _⟩
    cases e
    case Refused => exact (spec_ok _).2 (post_neg no ⟨w.deref, s, _, hw, hs, e₀, rfl, rfl⟩)
    all_goals exact spec_mono (tail (by simp)) fun ⟨_, _⟩ a => post_neg no ⟨w.deref, s, _, hw, hs, e₀, a⟩
theorem face_committed : ∀ k u v, IsFace O g J k u → k.committed y v ⦃ r k' => Turn O g k u v r k' fun x => ∃ w, u.Holds w (u.value v.val) ∧
    Inner (IsFace O g J) k' u (OpenSession.committed x y w) r fun out x' =>
      r = .Ok () ∧ IsFace O g J k' { u.keep (u.slot out.val) with waits := none, batch := some x' } ⦄ := fun k u v h => by
  unfold OpenCoordinator.committed
  refine spec_bind (take_spec (y := y) hℓ h.desk v) fun r hr => ?_
  by_cases hf : u.Fits O g v.val
  swap
  · rw [if_neg fun a => hf a.2] at hr
    subst hr
    refine Sess.try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (post_pos (.inr hf) ⟨err_refused, rfl⟩)
  rw [if_pos ⟨hy, hf⟩] at hr
  obtain ⟨w, rfl, hw⟩ := hr
  refine Sess.try_ok _ _ ?_
  dsimp only
  obtain hb | ⟨x, hb⟩ := Option.eq_none_or_eq_some u.batch
  · have hk := h.batch.trans hb
    rw [hk, open_link.committed, bind_tc_ok]
    show (OpenCoordinator.failed { k with batch := none } .Refused >>= _) ⦃ _ ⦄
    rw [failed_none (k := { k with batch := none }) hℓ h.desk rfl, bind_tc_ok]
    exact (spec_ok _).2 (post_pos (.inl hb) ⟨err_refused, by rw [← hk]⟩)
  obtain ⟨t, hx, ht⟩ := h.inner x hb
  obtain ⟨⟨r₀, x'⟩, e₀, h₀⟩ := spec_imp_exists (hJ.committed x t w.deref hx)
  have no : ¬ (u.batch = none ∨ ¬ u.Fits O g v.val) := by simp [hb, hf]
  rw [show open_link.committed k.batch y w.deref = ok (r₀, some x') by rw [h.batch.trans hb, open_link.committed, e₀, bind_tc_ok]; rfl, bind_tc_ok]
  rcases r₀ with out | e
  · obtain ⟨nx, all⟩ := took h₀
    obtain ⟨c, hc⟩ := any_values (fun c => .commit c) is_commit all (0, 0, fun _ => (0, 0), 0)
    obtain ⟨⟨_, ⟨⟩, ho⟩, hx'⟩ := nx c hc
    have len := (each_length ho).trans ((listOf_length _).trans (congrArg Finset.card ht))
    refine spec_bind (keep_spec hℓ h.desk out.deref (f := u.slot out.val) (by rw [deref_val]; exact lists_slot len)) fun d hd => spec_bind (rest_spec hℓ hd) fun d' hd' =>
      (spec_ok _).2 (post_neg no ?_)
    rintro _ a
    obtain rfl := Option.some.inj (hb.symm.trans a)
    refine ⟨w.deref, hw, _, x', e₀, rfl, hd'.with _ _, rfl, h.counts, ?_, fun a => (nomatch a), fun a => nomatch a⟩
    rintro _ ⟨⟩; exact ⟨_, hx', ht⟩
  · obtain ⟨t', hx', ht'⟩ := still (P := fun t' => t'.S = t.S) h₀ rfl rfl fun all nx => by
      obtain ⟨c, hc⟩ := any_values (fun c => .commit c) is_commit all (0, 0, fun _ => (0, 0), 0)
      obtain ⟨⟨_, ⟨⟩, -⟩, -⟩ := nx c hc
    refine spec_bind (failed_spec (k := { k with batch := some x' }) hℓ hJ h.desk h.counts rfl hx' (ht' ▸ ht) e) ?_
    rintro ⟨_, k'⟩ ⟨rfl, hk'⟩
    refine (spec_ok _).2 (post_neg no fun _ a => ?_)
    obtain rfl := Option.some.inj (hb.symm.trans a)
    exact ⟨w.deref, hw, _, x', e₀, rfl, hk'⟩
theorem face_reveal : ∀ k u ctx (msg : Slice U8) aud, IsFace O g J k u → Room (msg.length + 2 ^ 22) → k.reveal y ctx msg aud ⦃ r k' =>
    if u.batch = none then Refuses r .refused ∧ k' = k else ∀ x ∈ u.batch, Inner (IsFace O g J) k' u (OpenSession.reveal x y ctx msg aud) r fun out x' =>
      r = .Ok out ∧ IsFace O g J k' { u with waits := some fun j => .due .Reveal (u.slot out.val j), batch := some x' } ⦄ := fun k u ctx msg aud h hm => by
  unfold OpenCoordinator.reveal
  obtain hb | ⟨x, hb⟩ := Option.eq_none_or_eq_some u.batch
  · have hk := h.batch.trans hb
    rw [hk, open_link.reveal, bind_tc_ok]
    refine Sess.try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (post_pos hb ⟨err_refused, by rw [← hk]⟩)
  obtain ⟨t, hx, ht⟩ := h.inner x hb
  obtain ⟨⟨r₀, x'⟩, e₀, h₀⟩ := spec_imp_exists (hJ.reveal x t ctx msg aud hx (by unfold Room at hm ⊢; omega))
  have no : ¬ u.batch = none := by simp [hb]
  rw [show open_link.reveal k.batch y ctx msg aud = ok (r₀, some x') by rw [h.batch.trans hb, open_link.reveal, e₀, bind_tc_ok]; rfl, bind_tc_ok]
  change (if _ then _ else _) at h₀
  split_ifs at h₀ with c
  · obtain ⟨⟨e, rfl, he⟩, hx'⟩ := h₀
    obtain rfl : e = .Refused := by cases e <;> first | rfl | cases he
    refine Sess.try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    refine (spec_ok _).2 (post_neg no fun _ a => ?_)
    obtain rfl := Option.some.inj (hb.symm.trans a)
    refine ⟨_, x', e₀, rfl, post_neg (by simp) ⟨h.desk.with _ _, rfl, h.counts, ?_, fun a => (nomatch a), fun a => nomatch a⟩⟩
    rintro _ ⟨⟩; exact ⟨_, hx', ht⟩
  obtain ⟨⟨out, rfl, ho⟩, hx'⟩ := h₀
  refine Sess.try_ok _ _ (spec_bind (ask_spec hℓ hX h.desk .Reveal (by simp) out.deref ?_ ?_) fun d hd => (spec_ok _).2 (post_neg no fun _ a => ?_))
  · rw [Slice.length, deref_val]; exact (each_length ho).trans ((listOf_length _).trans t.S.2)
  · intro q m
    rw [deref_val] at m
    obtain ⟨j, -, e⟩ := each_mem ho m
    obtain ⟨-, s2, s3, -, s5, -, -, -, s9⟩ := OpenTie.line_sizes ℓ hℓ
    have w : 192 * bits ℓ.t * ℓ.K ≤ 192 * 13 * 125 := Nat.mul_le_mul (Nat.mul_le_mul_left _ s9) s5
    have : q.val.length = 64 + 32 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K + (ctx.length + 1) + msg.length := by
      rw [← Rust.bytes_length, ← e, revealRequestBytes]
      simp only [List.length_append, List.length_cons, length_B, members_len, wraps_len_t]
      simp only [Record.ask, Rust.bytes_length]
    exact ⟨fun c => by rw [c] at this; simp at this, by unfold Room at hm ⊢; omega⟩
  · obtain rfl := Option.some.inj (hb.symm.trans a)
    rw [deref_val] at hd
    refine ⟨_, x', e₀, rfl, hd.with _ _, rfl, h.counts, ?_, fun a => (nomatch a), fun a => nomatch a⟩
    rintro _ ⟨⟩; exact ⟨_, hx', ht⟩
end Rime.Tie.OpenTie.Face
