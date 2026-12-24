import Refine.MoulinMajority.Proof.Reshare.Parts
open Common MoulinMajority
/-! # The messages of rounds 2 to 5 -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Moulin.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {early : Bool} {s : reshare.Reshare} {H : Here G}

def Shares (p : Fixed G) (s : reshare.Reshare) (H : Here G) : Prop := H.l.party ∈ H.l.task.parties → HoldsBoth s.held (2944, 1280) p.share
def Owns (role : Role) (s : reshare.Reshare) (H : Here G) : Prop := ∃ a b, s.own.val = [a, b] ∧ OwnIs role H false a ∧ OwnIs role H true b
def HeldIs (role : Role) (s : reshare.Reshare) (H : Here G) (keep : OutputShares) : Prop := Under (role = .live) s.held (2960, 1312) (held H.l.task H.l.party keep)
def CoinIs (s : reshare.Reshare) (H : Here G) (keep : OutputShares) : Prop := Under (H.l.party ∈ H.l.task.parties) s.coins (16, 32) (keep .checkCoin)
theorem Under.inP {c x n v} (h : Under c x n v) : HoldsIn fpLaws false x.1.val (if c then n.1 else 0) v := by
  unfold Under at h; split_ifs at h ⊢
  exacts [holdsIn_p.2 h.1, by rw [h.1]; exact ⟨by simp, rfl⟩]
theorem Under.inQ {c x n v} (h : Under c x n v) : HoldsIn fqLaws true x.2.val (if c then n.2 else 0) v := by
  unfold Under at h; split_ifs at h ⊢
  exacts [holdsIn_q.2 h.2, by rw [h.2]; exact ⟨by simp, rfl⟩]
theorem extend_any {T : Type} (W : zeroize.DefaultIsZeroes T) (hc : ∀ a, W.coremarkerCopyInst.cloneInst.clone a = ok a) (v : alloc.vec.Vec T) (y : Slice T)
    (hl : v.val.length + y.val.length ≤ Usize.max) : secret.SecretVec.extend_from_slice W v y ⦃ r => alloc.vec.Vec.val r = v.val ++ y.val ⦄ := by
  unfold secret.SecretVec.extend_from_slice secret.SecretVec.room
  simp only [bind_tc_ok]
  exact spec_bind (extend_spec' _ hc v y hl) fun r e => (spec_ok _).2 e
/-- Two vectors, one after the other. -/
theorem join_spec {a c : ℕ} {z : Vals} (ha : a < 2 ^ 20) (hc : c < 2 ^ 20) {e f : alloc.vec.Vec U8} (he : bytes e.val = MoulinMajority.pack [(false, a)] z)
    (hf : bytes f.val = MoulinMajority.pack [(true, c)] z) : secret.SecretVec.extend_from_slice moulin_majority.U8.Insts.ZeroizeDefaultIsZeroes e f.deref ⦃ r =>
      bytes (show alloc.vec.Vec U8 from r).val = MoulinMajority.pack [(false, a), (true, c)] z ⦄ := by
  have l1 : e.val.length = Form.size [(false, a)] := by simpa [Byte.pack_length _ _] using congrArg List.length he
  have l2 : f.val.length = Form.size [(true, c)] := by simpa [Byte.pack_length _ _] using congrArg List.length hf
  have big := usize_big
  refine spec_mono (extend_any _ (fun _ => rfl) e f.deref (by rw [deref_val, l1, l2]; simp [Form.size, width]; omega)) fun r er => ?_
  rw [show (show alloc.vec.Vec U8 from r).val = _ from er, deref_val, bytes_append, he, hf, pack_pair]
theorem all_spec {t : MoulinMajority.Task G} {g : group.Group} (hg : GroupIs g t) {i : Usize} (hi : i.val = (partyList t).length) :
    group.span 0#usize i ⦃ r => nats r.val = placesOf t (partyList t) ⦄ :=
  spec_mono (span_spec _ _ (by simp)) fun r e => by rw [e, hg.sound.places_all, hi]; simp [List.range_eq_range']
/-- The one echo of a round. -/
theorem Base.echo (h : Base X role p early s H) {s' : reshare.Reshare} (hs : s'.ch.group = s.ch.group) {w by' to' F} (hf : H.l.fields = [.echo w by' to' F])
    {b : Message G} {echo lists} {step : MoulinMajority.Step} (ht : step = .other ∨ step = .commit) {nm : Slice U8} (hn : bytes nm.val = text w)
    {«from» «to» : Slice Usize} (h1 : nats «from».val = placesOf H.l.task by') (h2 : nats «to».val = placesOf H.l.task to') (h3 : to' ⊆ partyList H.l.task)
    (h4 : to'.Nodup) {form : Slice pack.Vector} (h5 : List.Forall₂ FormIs form.val F) : reshare.Reshare.echo s' nm «from» «to» form ⦃ c =>
      ∀ e : alloc.vec.Vec U8, (role ≠ .follower → H.l.party ∈ by' → bytes e.val = MoulinMajority.pack F (b.entry H.l.party)) →
        channel.single c e ⦃ MessageIs X role (H.sending b echo lists false step) b ⦄ ⦄ := by
  unfold reshare.Reshare.echo
  rw [hs]
  refine spec_mono (new_echo (l := (H.sending b echo lists false step).l) h.ch.group (by rcases ht with rfl | rfl <;> exact hn.trans (List.append_nil _).symm)
    h1 h3 h4 h2 h5) fun c hc e he => message_one X (by rcases ht with rfl | rfl <;> exact hf) hc fun r u => ?_
  rw [he r u]; exact congrArg (MoulinMajority.pack · _) (echo_entry ..).symm
theorem no_forms : List.Forall₂ FormIs (Std.Array.empty pack.Vector).to_slice.val [] := by simp [Std.Array.empty]

/-- Round 2: the pair keys, and both deals. -/
theorem deal_ok (h : Base X role p false s H) (h0 : H.l.n = 0) {o : Host} (hg : role = .live → GreetingIs s.greeting o.seed H)
    {x : Cut G} {common : Bytes} {c : channel.Channel} (hc : ChannelIs role false 0 c { H with l := H.linkAt X x common })
    {d : wire.Landed} (hd : LandedIs role H.l d x common) : reshare.Reshare.deal (X := X.ext) { s with ch := c } d ⦃ r =>
      let H1 := H.afterAt X o x common; let y := dealing H.l.task H.l.party
      ∃ m, r.1 = .Ok m ∧ Base X role p true r.2 H1 ∧ MessageIs X role (H1.sent' y) (y.body H1.own) m ∧ Owns role r.2 H1 ∧
        r.2.held = s.held ∧ r.2.coins = s.coins ⦄ := by
  have k := took_afterAt X H o x common
  obtain ⟨pv, hx, -⟩ := hd.cut
  unfold reshare.Reshare.deal
  simp only [core.mem.take, pairs.Greeting.Insts.CoreDefaultDefault.default, secret_new, empty_eq,
    bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (greeting_finish X (by rcases h.who with a | a <;> simp [a]) h.task h.attempts h0 h.plain.2 hg
    (fun a j hj ne u e => by have := h.keys a j hj ne (.inr u); rw [e] at this; cases this) hc hd) fun ⟨r, c1⟩ ⟨r1, r2, _⟩ => ?_
  dsimp only at r1 r2
  subst r1
  generalize hH : H.afterAt X o x common = H1 at *
  have e : H1.l.parts = H.l.parts ∧ H1.l.start = H.l.start ∧ H1.l.attempts = H.l.attempts := by rw [k.link]; exact ⟨rfl, rfl, rfl⟩
  have kf (j) := keys_first X h.sound h.ch.member h0 h.plain.2 hx o j
  rw [hH] at kf
  have B (g own) : Base X role p true { s with ch := c1, greeting := g, own := own } H1 := by
    refine ⟨k.t.trans h.t, r2, by rw [k.t, e.1]; exact h.task, by rw [e.2.1, e.2.2]; exact h.plain, h.next, by rw [k.t, k.party]; exact h.who,
      fun _ _ => hH ▸ named_first h.sound h0 o, fun a j hj ne _ => ?_, fun a b => ?_⟩
    · rw [k.t] at hj; rw [k.party] at ne
      have := kf j
      split_ifs at this with u
      exacts [this, this ▸ h.keys a j hj ne (.inr u)]
    · rw [k.t, k.party] at b
      have := kf H.l.party
      rw [if_neg (by
        have n : H.l.party ∉ H.l.task.parties := fun u => h.apart u b
        have nd := h.sound.nodup
        rw [h.t] at n nd ⊢
        simp only [greeted, if_neg n]; exact nd.not_mem_erase)] at this
      rw [k.party, this]; exact h.own a b
  have b := B s.greeting s.own
  have n1 : H1.l.n = 1 := by rw [k.n, h0]
  have N : role ≠ .follower → H1.Named X := fun a => b.named (b.live a) (by omega)
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, deals_eq, deal0, deal1]
  refine spec_bind (deal_send_spec r2 (fun _ => rfl) N (b.deal false (d := plainDeal) rfl rfl)) fun ⟨a1, e1⟩ ⟨o1, m1⟩ => ?_
  refine spec_bind (deal_send_spec r2 (fun _ => rfl) N (b.deal true (d := keptDeal) rfl rfl)) fun ⟨a2, e2⟩ ⟨o2, m2⟩ => ?_
  simp only [uncurry_apply_pair]
  rw [← k.t, ← k.party]
  refine spec_bind (deal_field_spec (b.deal false (d := plainDeal) rfl rfl) (l := (H1.sent' (dealing H1.l.task H1.l.party)).l) rfl r2.group) fun f1 g1 => ?_
  refine spec_bind (single_spec f1 e1) fun ⟨fs, es⟩ ⟨u1, u2⟩ => ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (deal_field_spec (b.deal true (d := keptDeal) rfl rfl) (l := (H1.sent' (dealing H1.l.task H1.l.party)).l) rfl r2.group) fun f2 g2 => ?_
  dsimp only at u1 u2
  step as ⟨fs', v1⟩
  step as ⟨es', v2⟩
  have f : (H1.sent' (dealing H1.l.task H1.l.party)).l.fields = [.deal false, .deal true] := by
    show H1.l.fields = _; rw [fields_eq b.t b.plain.2, n1]; rfl
  refine ⟨_, rfl, B _ _, ⟨?_, ?_⟩, a1, a2, by simp, o1, o2⟩
  · rw [FieldsAre, f, v1, u1]; exact .cons g1 (.cons g2 .nil)
  · rw [f, v2, u2]; exact .cons (m1 _ _ rfl rfl rfl) (.cons (m2 _ _ rfl rfl rfl) .nil)

theorem skip_holds {F : Type} {I : field.Scalar F} {h : Bool} {L : Laws I (modulus h)} {l : List F} {m : ℕ × ℕ} {n : ℕ} {z : Vals}
    (e : HoldsIn L h l (side h m + n) z) : HoldsIn L h (l.take (side h m)) (side h m) (cut m z) ∧ HoldsIn L h (l.drop (side h m)) n (skip m z) := by
  obtain ⟨a, b⟩ := holdsIn_iff.1 e
  refine ⟨holdsIn_iff.2 ⟨fun x hx => a x (List.mem_of_mem_take hx), ?_⟩, holdsIn_iff.2 ⟨fun x hx => a x (List.mem_of_mem_drop hx), ?_⟩⟩
  · rw [List.map_take, b, ← List.map_take, List.take_range, min_eq_left (by omega)]
    exact List.map_congr_left fun k hk => (half_cut h m z k ▸ if_pos (List.mem_range.1 hk)).symm
  · rw [List.map_drop, b, List.range_add, List.map_append, List.drop_left' (by simp), List.map_map]
    exact List.map_congr_left fun k _ => (half_skip h m z k).symm
theorem cat_holds {F : Type} {I : field.Scalar F} {h : Bool} {L : Laws I (modulus h)} {l l' : List F} {m : ℕ × ℕ} {n : ℕ} {x y : Vals}
    (e : HoldsIn L h l (side h m) x) (e' : HoldsIn L h l' n y) : HoldsIn L h (l ++ l') (side h m + n) (cat m x y) := by
  obtain ⟨a, b⟩ := holdsIn_iff.1 e; obtain ⟨a', b'⟩ := holdsIn_iff.1 e'
  refine holdsIn_iff.2 ⟨fun z hz => (List.mem_append.1 hz).elim (a z) (a' z), ?_⟩
  rw [List.map_append, b, b', List.range_add, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun k hk => (half_cat h m x y k ▸ if_pos (List.mem_range.1 hk)).symm
  · exact List.map_congr_left fun k _ => by
      rw [Function.comp_apply, half_cat, if_neg (by show ¬ side h m + k < side h m; omega)]; congr 2; show k = side h m + k - side h m; omega
/-- Round 3: the points of both deals, and the echo that ends them. -/
theorem dealt_ok (h : Base X role p true s H) (h2 : H.l.n = 2) (ho : Owns role s H) (hs : Shares p s H) (hb : Bare s.coins)
    {l : Link G} {d x common} (hd : LandedIs role l d x common) (ht : l.task = H.l.task) (hi : l.party = H.l.party) (hf : l.fields = [.deal false, .deal true])
    (hh : H.handed = l.received x) : reshare.Reshare.dealt (X := X.ext) s d ⦃ r => let y := locking H.l.task
      Base X role p false r.2 H ∧ MessageIs X role (H.sent' y) (y.body H.own) r.1 ∧ HeldIs role r.2 H (keepAt H p.share) ∧
        CoinIs r.2 H (keepAt H p.share) ∧ r.2.own = s.own ⦄ := by
  obtain ⟨a, b, eo, oa, ob⟩ := ho
  have N : role ≠ .follower → H.Named X := fun a => h.named (h.live a) (by omega)
  have c (b : Bool) : H.l.task.plan.count H.l.task b = if b then (2960, 1312) else (32, 64) := by rw [h.t]; rfl
  have big := usize_big
  unfold reshare.Reshare.dealt
  refine spec_bind h.ch.group.size_spec fun i ei => spec_bind (all_spec h.ch.group ei) fun all ea => ?_
  simp only [deals_eq, deal0, deal1, bind_tc_ok]
  step as ⟨a', e1⟩
  obtain rfl : a = a' := by simp [e1, eo]
  refine spec_bind (deal_take_spec h.ch (fun _ => rfl) N (h.deal false (d := plainDeal) rfl rfl) oa hd ht hi 0#usize (by rw [hf]; rfl)
    fun j _ => by rw [hh]) fun ⟨p1, p2⟩ hp => ?_
  step as ⟨b', e2⟩
  obtain rfl : b = b' := by simp [e2, eo]
  refine spec_bind (deal_take_spec h.ch (fun _ => rfl) N (h.deal true (d := keptDeal) rfl rfl) ob hd ht hi 1#usize (by rw [hf]; rfl)
    fun j _ => by rw [hh]) fun k hk => ?_
  rw [c, h.parties] at hp hk
  simp only [if_true, Bool.false_eq_true, if_false, mem_olds, mem_news] at hp hk
  simp only [secret_deref, bind_tc_ok, secret_new, coin0, coin1]
  step as ⟨u, eu⟩
  refine spec_bind (Pₘ := fun r : (alloc.vec.Vec U64 × alloc.vec.Vec U32) × (alloc.vec.Vec U64 × alloc.vec.Vec U32) =>
    Under (role = .live) r.1 (2960, 1312) (held H.l.task H.l.party (keepAt H p.share)) ∧
    Under (H.l.party ∈ H.l.task.parties) r.2 (16, 32) (keepAt H p.share .checkCoin)) ?_ fun ⟨q1, q2⟩ ⟨w1, w2⟩ => ?_
  · by_cases o : H.l.party ∈ H.l.task.parties
    · have lv := h.live_of_old o
      rw [if_pos ⟨by simp [lv], o⟩] at hp
      obtain ⟨hp1, hp2⟩ := hp; obtain ⟨s1, s2⟩ := hs o
      have x1 := skip_holds (h := false) (m := (16, 32)) (n := 16) (holdsIn_p.2 hp1)
      have x2 := skip_holds (h := true) (m := (16, 32)) (n := 32) (holdsIn_q.2 hp2)
      have l1 : p1.val.length = 32 := (holdsIn_p.2 hp1).length
      have l2 : p2.val.length = 64 := (holdsIn_q.2 hp2).length
      have l3 : s.held.1.val.length = 2944 := (holdsIn_p.2 s1).length
      have l4 : s.held.2.val.length = 1280 := (holdsIn_q.2 s2).length
      rw [if_neg (by rw [eu]; intro e; simp at e; simp [e] at l1)]
      rcases hh' : s.held with ⟨g1, g2⟩
      rw [hh'] at s1 s2 l3 l4
      simp only [uncurry_apply_pair]
      step as ⟨t1, f1⟩
      refine spec_bind (copies_p.extend g1 t1 (by rw [f1, List.length_drop, show g1.val.length = _ from l3]; omega)) fun t2 f2 => ?_
      step as ⟨t3, f3⟩
      refine spec_bind (copies_q.extend g2 t3 (by rw [f3, List.length_drop, show g2.val.length = _ from l4]; omega)) fun t4 f4 => ?_
      step as ⟨t5, f5⟩
      refine spec_bind (to_vec_any _ fpLaws.clone t5) fun t6 f6 => ?_
      step as ⟨t7, f7⟩
      refine spec_bind (to_vec_any _ fqLaws.clone t7) fun t8 f8 => (spec_ok _).2 ?_
      have k1 : held H.l.task H.l.party (keepAt H p.share) = cat (2944, 1280) p.share (skip (16, 32) (H.l.task.plan.points H.l.task H.l.party H.own false)) := by
        simp [held, keepAt, kept, o]
      have k2 : keepAt H p.share .checkCoin = cut (16, 32) (H.l.task.plan.points H.l.task H.l.party H.own false) := by simp [keepAt, kept, o]
      rw [Under, Under, if_pos lv, if_pos o, k1, k2]
      exact ⟨⟨holdsIn_p.1 (by rw [f2, f1]; exact cat_holds (h := false) (m := (2944, 1280)) (n := 16) (holdsIn_p.2 s1) x1.2),
        holdsIn_q.1 (by rw [f4, f3]; exact cat_holds (h := true) (m := (2944, 1280)) (n := 32) (holdsIn_q.2 s2) x2.2)⟩,
        holdsIn_p.1 (by rw [f6, f5]; exact x1.1), holdsIn_q.1 (by rw [f8, f7]; exact x2.1)⟩
    · rw [if_neg (fun u => o u.2)] at hp
      rw [if_pos (by rw [eu]; simpa using hp.1)]
      have nw := h.side.resolve_left o
      refine (spec_ok _).2 ⟨?_, by rw [Under, if_neg o]; exact hb⟩
      have k1 : held H.l.task H.l.party (keepAt H p.share) = H.l.task.plan.points H.l.task H.l.party H.own true := by simp [held, keepAt, kept, o]
      rw [Under, k1]
      rcases h.who with a | a
      · rw [if_pos a]; rwa [if_pos ⟨by simp [a], nw⟩] at hk
      · rw [if_neg (by simp [a.1])]; rwa [if_neg (by simp [a.1])] at hk
  simp only [uncurry_apply_pair, erase_eq, bind_tc_ok, Std.lift, empty_eq]
  refine spec_bind (h.echo (b := {}) (echo := H.l.task.parties ∪ H.l.task.receivers) (lists := false) rfl (w := "dealt") (by rw [fields_eq h.t h.plain.2, h2]; rfl)
    (.inr rfl) (by decide +kernel) (by rwa [deref_val]) (by rwa [deref_val]) (fun _ u => u) h.sound.nodup no_forms) fun f hf' => ?_
  exact spec_bind (hf' _ fun _ _ => rfl) fun m hm => (spec_ok _).2 ⟨h.congr h.ch.erase rfl rfl rfl, hm, w1, w2, rfl⟩
/-- Round 4: the key less the masks. -/
theorem sum_ok (h : Base X role p false s H) (h3 : H.l.n = 3) (ho : Owns role s H) (hk : HeldIs role s H (keepAt H p.share)) :
    reshare.Reshare.sum (X := X.ext) s ⦃ r => let b := (summing H.l.task H.l.party).body (keepAt H p.share)
      MessageIs X role ((passed H).sending b ∅ false false .other) b r.1 ∧ r.2 = { s with own := r.2.own } ⦄ := by
  obtain ⟨a, ⟨b1, b2⟩, eo, -, ob⟩ := ho
  unfold reshare.Reshare.sum
  refine spec_bind h.ch.group.olds_spec fun o e => spec_bind (h.ch.among (ls := H.l.task.partyList) (fun _ u => List.mem_append_left _ u) (ps := o.deref)
    (by rwa [deref_val])) fun u hu => ?_
  refine spec_bind (Pₘ := fun e : alloc.vec.Vec U8 => H.l.party ∈ H.l.task.parties →
    bytes e.val = MoulinMajority.pack [(false, 2960), (true, 1312)] ((summing H.l.task H.l.party).body (keepAt H p.share)).sum) ?_ fun pts hp => ?_
  · by_cases c : H.l.party ∈ H.l.task.parties
    swap
    · rw [if_neg (by simp [hu, mem_olds, c]), empty_eq]; exact (spec_ok _).2 fun u => absurd u c
    have lv := h.live_of_old c
    rw [if_pos (by simp [hu, mem_olds, c, lv])]
    rw [OwnIs, if_pos ⟨by simp [lv], by rw [h.dealers]; exact mem_olds.2 c⟩] at ob
    rw [HeldIs, Under, if_pos lv] at hk
    unfold reshare.Reshare.terms
    rcases hh : s.held with ⟨g1, g2⟩
    rw [hh] at hk
    have i1 : Array.index_usize s.own 1#usize = ok (b1, b2) := by
      obtain ⟨r, e, v⟩ := spec_imp_exists (Array.index_usize_spec s.own 1#usize (by simp))
      rw [e, v]; simp [eo]
    simp only [uncurry_apply_pair, secret_deref, bind_tc_ok, i1]
    refine spec_bind (term_spec (h := false) side_p h c (by omega) g1.deref b1.deref (by rw [deref_val]; exact holdsIn_p.2 hk.1)
      (by rw [deref_val]; exact holdsIn_p.2 ob.1)) fun t1 u1 => ?_
    refine spec_bind (entry_spec (b := false) side_p (v := alloc.vec.Vec.deref t1) (by rw [deref_val]; exact u1) (by simp [side]; scalar_tac)) fun e1 v1 => ?_
    refine spec_bind (term_spec (h := true) side_q h c (by omega) g2.deref b2.deref (by rw [deref_val]; exact holdsIn_q.2 hk.2)
      (by rw [deref_val]; exact holdsIn_q.2 ob.2)) fun t2 u2 => ?_
    refine spec_bind (entry_spec (b := true) side_q (v := alloc.vec.Vec.deref t2) (by rw [deref_val]; exact u2) (by simp [side]; scalar_tac)) fun e2 v2 => ?_
    refine spec_mono (join_spec (by simp [side]) (by simp [side]) v1 v2) fun r er _ => er.trans ?_
    simp only [summing, if_pos c]
    rw [show ((2960, 1312) : ℕ × ℕ) = Form.span [(false, 2960), (true, 1312)] from rfl, Byte.pack_cut]
    congr 1
    have n : H.l.party ∉ H.l.task.holders true := by rw [h.parties, if_pos rfl, mem_news]; exact h.apart c
    simp [keepAt, kept, c, ownRow, n]
    abel
  simp only [deal_none, coin0, coin1, share_eq, len_eq, sum_p, sum_q, bind_tc_ok, Std.lift]
  refine spec_bind (values_spec _) fun v hv => spec_bind (values_q_spec _) fun v1 hv1 => ?_
  generalize hb : (summing H.l.task H.l.party).body (keepAt H p.share) = b at *
  refine spec_bind (plain_spec (l := ((passed H).sending b ∅ false false .other).l) (f := .sum H.l.task.partyList [(false, 2960), (true, 1312)]) h.ch.group rfl rfl
    (by rwa [deref_val]) fun _ _ => by simpa [ShapesAre, entryShape, ShapeIs] using ⟨hv, hv1⟩) fun f hf => ?_
  exact spec_bind (message_one X (H := (passed H).sending b ∅ false false .other) (b := b) (show H.l.fields = _ by rw [fields_eq h.t h.plain.2, h3]; rfl) hf fun _ u => hp (mem_olds.1 u))
    fun m hm => (spec_ok _).2 ⟨hm, rfl⟩
/-- Round 5: the sums come in, and the coins open. -/
theorem coin_ok (h : Base X role p false s H) (h4 : H.l.n = 4) {keep : OutputShares} (hk : CoinIs s H keep)
    {l : Link G} {d x common} (hd : LandedIs role l d x common) (hf : l.fields = [.sum l.task.partyList [(false, 2960), (true, 1312)]]) (l' : Link G) (w a c) :
    reshare.Reshare.coin s d ⦃ r => let y := coining H.l.task H.l.party
      MessageIs X role (H.sending (y.body keep) y.echo y.lists false .other) (y.body keep) r.1 ∧ r.2 = { s with sums := r.2.sums } ∧
        HoldsBoth r.2.sums (2960, 1312) (l'.common x w a c).sum ⦄ := by
  unfold reshare.Reshare.coin
  refine spec_bind (hd.values_sum (b := false) side_p (by rw [hf]; rfl) (cnt := 2960) rfl l' w a c) fun v hv => ?_
  refine spec_bind (hd.values_sum (b := true) side_q (by rw [hf]; rfl) (cnt := 1312) rfl l' w a c) fun v1 hv1 => ?_
  have a1 := Under.inP hk; have a2 := Under.inQ hk
  rcases hh : s.coins with ⟨g1, g2⟩
  rw [hh] at a1 a2
  simp only [uncurry_apply_pair, secret_deref, bind_tc_ok, Std.lift]
  refine spec_bind (entry_spec (b := false) side_p (v := alloc.vec.Vec.deref g1) (by rw [deref_val]; exact a1) (by split_ifs <;> scalar_tac)) fun e1 u1 => ?_
  refine spec_bind (entry_spec (b := true) side_q (v := alloc.vec.Vec.deref g2) (by rw [deref_val]; exact a2) (by split_ifs <;> scalar_tac)) fun e2 u2 => ?_
  refine spec_bind (join_spec (by split_ifs <;> simp) (by split_ifs <;> simp) u1 u2) fun e he => ?_
  refine spec_bind h.ch.group.olds_spec fun o eo => spec_bind h.ch.group.size_spec fun i ei => spec_bind (all_spec h.ch.group ei) fun all ea => ?_
  refine spec_bind elements_spec fun el hel => ?_
  refine spec_bind (h.echo (b := (coining H.l.task H.l.party).body keep) (echo := (coining H.l.task H.l.party).echo) (lists := (coining H.l.task H.l.party).lists) rfl (w := "coin") (by rw [fields_eq h.t h.plain.2, h4]; rfl) (.inl rfl) (by decide +kernel) (by rwa [deref_val])
    (by rwa [deref_val]) (fun _ u => u) h.sound.nodup hel) fun f hf' => ?_
  refine spec_bind (hf' e fun _ u => ?_) fun m hm => (spec_ok _).2 ⟨hm, by rw [← hh], holdsIn_p.1 (hv.congr fun k _ => ?_), holdsIn_q.1 (hv1.congr fun k _ => ?_)⟩
  · rw [he]; simp only [coining, if_pos (mem_olds.1 u)]
  · rw [half_skip]; simp [Form.span]
  · rw [half_skip]; simp [Form.span, span]
end Refine.Moulin.Reshare
