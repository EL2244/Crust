import Refine.MoulinHelped.Proof.Task.Places
import Refine.MoulinHelped.Proof.Task.Setup
open Common Refine.Moulin MoulinHelped
/-! # The first round of key generation and resharing -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result Refine.Helped.Code
attribute [-simp] List.ofFn_succ List.take_append_getElem
variable {g : group.Group} {t : MoulinHelped.Task G} {j : Party G} {old new : committee.Committee} {keys : Party G → Bytes}

theorem keying_cases (h : t.attempts = 0) (hs : Sound t) : (∃ ρ, t = .keygen ρ) ∨ ∃ S key ρ, t = .reshare S key ρ := by
  cases t with
  | keygen ρ => exact .inl ⟨ρ, rfl⟩
  | batch S key K => have := hs.task.2.2.2.1; exact absurd h (by show K.attempts ≠ 0; omega)
  | reshare S key ρ => exact .inr ⟨S, key, ρ, rfl⟩
theorem reshare_new (hg : GroupIs g t) {S key ρ} (e : t = .reshare S key ρ) : g.new > 0#usize := by
  subst e; have := card_pos.2 hg.sound.task.2.2.2.2.2; have h : g.new.val = #(G.members ρ) := hg.new; scalar_tac
theorem new_zero (hg : GroupIs g t) {ρ} (e : t = .keygen ρ) : ¬ g.new > 0#usize := by
  subst e; have h : g.new.val = 0 := hg.new; scalar_tac
theorem targets_spec (hg : GroupIs g t) (ht : t.attempts = 0) (hj : j ∈ partyList t) {me : Usize} (e : me.val = placeOf t j) :
    pairs.targets g me ⦃ r => nats r.val = placesOf t (greeted t j) ⦄ := by
  have all : (do let i ← g.size; let v ← group.span 0#usize i; group.without v.deref me) ⦃ r => nats r.val = placesOf t ((partyList t).erase j) ⦄ := by
    refine spec_bind hg.size_spec fun n hn => ?_
    step as ⟨v, hv⟩
    refine spec_mono (without_spec _ _) fun r hr => ?_
    rw [hr, deref_val, hv, e, ← placesOf_erase (List.Subset.refl _) hg.sound.nodup hj, hg.sound.places_all, List.range_eq_range', hn]; rfl
  unfold pairs.targets
  rcases keying_cases ht hg.sound with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
  · rw [if_neg (new_zero hg h)]
    subst h; simpa [partyList, Task.receiverList, Task.receivers, greeted] using all
  · rw [if_pos (reshare_new hg h)]
    have := hg.old_length; have := hg.sound.place_old hj
    dsimp only
    split
    · refine spec_mono hg.news_spec fun r hr => ?_
      subst h; rw [hr, greeted, if_pos (this.1 (by scalar_tac))]
    · refine spec_mono all fun r hr => ?_
      subst h; rw [hr, greeted, if_neg fun u => by have := this.2 u; scalar_tac]
theorem key_at_spec (hG : Laid G) (hg : GroupIs g t) (hr : Registered old new t keys) (hj : j ∈ partyList t) {p : Usize} (e : p.val = placeOf t j) :
    pairs.key_at g old new p ⦃ r => bytes r.val = keys j ⦄ := by
  have := hg.old_length; have ho := hg.sound.place_old hj
  unfold pairs.key_at
  dsimp only
  split
  · obtain ⟨y, hc, hk⟩ := hr.1
    have hj' := ho.1 (by scalar_tac)
    have := hG.point_le (hg.sound.task.1 hj')
    refine spec_bind (hg.point_party hj e) fun i hi => spec_mono ((hc.indexed hG).key_spec i (by omega) (by omega)) fun r hr => ?_
    rw [hr, hk j hj', hi]; rfl
  · have hj' := (mem_partiesOf.1 hj).resolve_left fun u => by have := ho.2 u; scalar_tac
    cases t with
    | reshare S key ρ =>
      obtain ⟨y, hc, hk⟩ := hr.2 S key ρ rfl
      have := hG.point_le (show j ∈ G.members ρ from hj')
      refine spec_bind (hg.point_party hj e) fun i hi => spec_mono ((hc.indexed hG).key_spec i (by omega) (by omega)) fun r hr => ?_
      rw [hr, hk j hj', hi]; rfl
    | _ => simp [Task.receivers] at hj'
/-- Two parties of one side have distinct keys. -/
theorem Registered.inj (hG : Laid G) (hs : Sound t) (hr : Registered old new t keys) (b : Bool) {i : Party G} (hi : i ∈ if b then t.receivers else t.parties)
    (hj : j ∈ if b then t.receivers else t.parties) (e : keys i = keys j) : i = j := by
  have main {c ρ y} (hc : CommitteeIs (G := G) c ρ y) (hi : i ∈ G.members ρ) (hj : j ∈ G.members ρ) (e : keyIn y i = keyIn y j) : i = j := by
    have a := hG.point_le hi; have b := hG.point_le hj
    have := (hc.indexed hG).key_inj (i := G.point i - 1) (j := G.point j - 1) (by omega) (by omega) e
    exact (hG.ok.2 ρ).1.injOn hi hj (by omega)
  cases b
  · obtain ⟨y, hc, hk⟩ := hr.1
    exact main hc (hs.task.1 hi) (hs.task.1 hj) (by rw [← hk i hi, ← hk j hj, e])
  · cases t with
    | reshare S key ρ =>
      obtain ⟨y, hc, hk⟩ := hr.2 S key ρ rfl
      exact main hc hi hj (by rw [← hk i hi, ← hk j hj, e])
    | _ => simp [Task.receivers] at hi
theorem place_with_spec (hG : Laid G) (hg : GroupIs g t) (hr : Registered old new t keys) (joins : Bool) (own : Slice U8) :
    pairs.place_with g old new joins own ⦃ r => (∀ j ∈ (if joins then t.receivers else t.parties), keys j = bytes own.val → r.val = placeOf t j) ∧
      ((∀ j ∈ (if joins then t.receivers else t.parties), keys j ≠ bytes own.val) → r.val = (partyList t).length) ⦄ := by
  have hl := hg.old_length; have hs := hg.sound
  have sub {j} (h : j ∈ (if joins then t.receivers else t.parties)) : j ∈ partyList t := mem_partiesOf.2 (by cases joins; exacts [.inl h, .inr h])
  unfold pairs.place_with pairs.place_with_loop
  refine spec_bind hg.size_spec fun me hme => spec_bind hg.size_spec fun n hn => ?_
  refine index_loop _ (fun k (p : Usize) => (∀ j ∈ (if joins then t.receivers else t.parties), keys j = bytes own.val → placeOf t j < k → p.val = placeOf t j) ∧
    ((∀ j ∈ (if joins then t.receivers else t.parties), keys j ≠ bytes own.val) → p.val = (partyList t).length)) _ _ _ _ (by simp) ⟨by simp, fun _ => hme⟩ ?_ ?_
  · rintro i it it' p hi e ⟨h1, h2⟩
    have hi : i.val < (partyList t).length := by omega
    have hm := List.getElem_mem hi
    have pl : placeOf t (partyList t)[i.val] = i.val := hs.nodup.idxOf_getElem _ _
    have side : ((i ≥ g.old.len) = (joins = true)) ↔ (partyList t)[i.val] ∈ (if joins then t.receivers else t.parties) := by
      have ho := hs.place_old hm
      rw [pl] at ho
      have : (partyList t)[i.val] ∈ t.receivers ↔ (partyList t)[i.val] ∉ t.parties := ⟨fun a b => hs.apart b a, (mem_partiesOf.1 hm).resolve_left⟩
      cases joins <;> simp only [Bool.false_eq_true, if_false, if_true, this, ← ho, eq_iff_iff, iff_false, iff_true] <;> scalar_tac
    have keep (u : ¬ ((partyList t)[i.val] ∈ (if joins then t.receivers else t.parties) ∧ keys (partyList t)[i.val] = bytes own.val)) :
        ∀ j ∈ (if joins then t.receivers else t.parties), keys j = bytes own.val → placeOf t j < i.val + 1 → p.val = placeOf t j := fun j hj ej lt =>
      h1 j hj ej (lt_of_le_of_ne (by omega) fun eq => u (by rw [← placeOf_inj (sub hj) (eq.trans pl.symm)]; exact ⟨hj, ej⟩))
    simp only [pairs.place_with_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    by_cases hc : (i ≥ g.old.len) = (joins = true)
    · have hside := side.1 hc
      rw [if_pos hc]
      refine spec_bind (key_at_spec hG hg hr hm pl.symm) fun s hs' => ?_
      simp only [Rust.slice_eq, bind_tc_ok, decide_eq_true_eq]
      by_cases hq : s.val = own.val
      · have ek : keys (partyList t)[i.val] = bytes own.val := by rw [← hs', hq]
        rw [if_pos hq]
        exact (spec_ok _).2 ⟨_, rfl, fun j hj ej _ => by rw [hr.inj hG hs joins hj hside (ej.trans ek.symm), pl], fun u => absurd ek (u _ hside)⟩
      · rw [if_neg hq]; exact (spec_ok _).2 ⟨_, rfl, keep fun u => hq (bytes_injective (hs'.trans u.2)), h2⟩
    · rw [if_neg hc]; exact (spec_ok _).2 ⟨_, rfl, keep fun u => hc (side.2 u.1), h2⟩
  · rintro it it' p e ⟨h1, h2⟩
    simp only [pairs.place_with_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj ej => h1 j hj ej (hn ▸ placeOf_lt (sub hj)), h2⟩

theorem full_index {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
    ok a.to_slice := rfl
theorem extend_bytes (z : zeroize.DefaultIsZeroes U8) (hz : z.coremarkerCopyInst.cloneInst = core.clone.CloneU8) (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => (show alloc.vec.Vec U8 from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok, hz]
  exact spec_bind (extend_spec v s h) fun _ e => (spec_ok _).2 e
theorem encapsulate_spec (hK : Sized X.K) (key : Slice U8) (coins : Array U8 32#usize) (sent secrets : alloc.vec.Vec U8)
    (h1 : sent.val.length < 2 ^ 31) (h2 : secrets.val.length < 2 ^ 31) : pairs.encapsulate (X := X.ext) key coins sent secrets ⦃ r =>
      let y := X.K.enc (bytes key.val) (Rust.fixed 32 coins.val)
      if X.K.key (bytes key.val) then r.1 = true ∧ bytes r.2.1.val = bytes sent.val ++ y.1 ∧
        bytes (show alloc.vec.Vec U8 from r.2.2).val = bytes secrets.val ++ List.ofFn y.2 else r = (false, sent, secrets) ⦄ := by
  have := usize_big
  unfold pairs.encapsulate
  show ((ok (if X.K.key (bytes key.val) then _ else none) : Result _) >>= _) ⦃ _ ⦄
  rw [bind_tc_ok]
  by_cases hv : X.K.key (bytes key.val)
  · simp only [if_pos hv, Std.lift, bind_tc_ok, secret_new, secret_deref, full_index, uncurry_apply_pair]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun s1 e1 => spec_bind (extend_bytes _ rfl _ _ (by simp; omega)) fun s2 e2 => (spec_ok _).2 ?_
    refine ⟨rfl, ?_, ?_⟩
    · rw [e1, bytes_append, to_slice_val, bytes_arr]; exact congrArg _ (ofFn_fix _ _ (hK.made _ _ hv))
    · rw [e2, bytes_append, to_slice_val]; exact congrArg _ (bytes_arr 32#usize _)
  · simp only [if_neg hv]; exact (spec_ok _).2 rfl
/-- The ciphertext and the secret for party i among the parties xs, on the stream u. -/
def madeFor (keys : Party G → Bytes) (u : MoulinHelped.Stream) (xs : List (Party G)) (i : Party G) : Bytes × Coins := X.K.enc (keys i) (fix 32 (u.read (32 * xs.idxOf i) 32))
theorem greet_all_spec (hG : Laid G) (hK : Sized X.K) (hg : GroupIs g t) (ht : t.attempts = 0) (hr : Registered old new t keys) (hj : j ∈ partyList t)
    {me : Usize} (e : me.val = placeOf t j) (seed : Array U8 64#usize) : pairs.Greeting.greet_all (X := X.ext) g old new me seed ⦃ r =>
      let u := X.gOf "source" [bytes seed.val, [], le 8 0]; let xs := greeted t j
      (r.2 = true ↔ ∀ i ∈ xs, X.K.key (keys i)) ∧ (r.2 = true → bytes r.1.sent.val = xs.flatMap (fun i => (madeFor X keys u xs i).1) ∧
        bytes (show alloc.vec.Vec U8 from r.1.secrets).val = xs.flatMap fun i => List.ofFn (madeFor X keys u xs i).2) ⦄ := by
  have hnd := (greeted_nodup (j := j) hg.sound).1
  have h256 : (greeted t j).length ≤ 256 := (hnd.subperm greeted_sub).length_le.trans hg.sound.size_le
  unfold pairs.Greeting.greet_all pairs.Greeting.greet_all_loop pairs.Greeting.Insts.CoreDefaultDefault.default
  refine spec_bind (targets_spec hg ht hj e) fun tos hto => spec_bind (source_spec X seed _) fun s0 hs0 => ?_
  have hl : tos.val.length = (greeted t j).length := by simpa [placesOf] using congrArg List.length hto
  rw [show suite.FOR_KEM.val = 0 by unfold suite.FOR_KEM; rfl] at hs0
  simp only [secret_new, empty_eq, bind_tc_ok]
  generalize X.gOf "source" [bytes seed.val, [], le 8 0] = u at hs0 ⊢
  generalize hx : greeted t j = xs at *
  refine index_loop _ (fun k (s : hash.Stream × pairs.Greeting × Bool) => ReadsAt s.1 u (32 * k) ∧ s.2.1.sent.val.length ≤ 1568 * k ∧
    (show alloc.vec.Vec U8 from s.2.1.secrets).val.length ≤ 32 * k ∧ (s.2.2 = true ↔ ∀ i ∈ xs.take k, X.K.key (keys i)) ∧
    (s.2.2 = true → bytes s.2.1.sent.val = (xs.take k).flatMap (fun i => (madeFor X keys u xs i).1) ∧
      bytes (show alloc.vec.Vec U8 from s.2.1.secrets).val = (xs.take k).flatMap fun i => List.ofFn (madeFor X keys u xs i).2))
    _ _ _ _ (by simp) ⟨hs0.at, by simp, by simp, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨st, gr, valid⟩ hk e' ⟨h1, h2, h3, h4, h5⟩
    have hk : k.val < xs.length := by simpa [hl] using hk
    dsimp only at h1 h2 h3 h4 h5
    simp only [pairs.Greeting.greet_all_loop.body, e', bind_tc_ok, uncurry_apply_pair, pairs.Greeting.greet, LawfulMonad.bind_assoc, secret_new, secret_deref]
    step as ⟨p, hp⟩
    have hp : p.val = placeOf t xs[k.val] := by rw [hp]; simpa [nats, placesOf, hk, hl] using congrArg (·[k.val]?) hto
    refine spec_bind (h1.bytes 32#usize (by simp; omega)) fun ⟨a, st'⟩ ⟨ha, hst⟩ => ?_
    simp only [uncurry_apply_pair, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (key_at_spec hG hg hr (greeted_sub (j := j) (by rw [hx]; exact List.getElem_mem hk)) hp) fun key hkey => ?_
    refine spec_bind (encapsulate_spec X hK key a _ _ (by omega) (by omega)) fun ⟨b, v, s1⟩ hb => ?_
    simp only [uncurry_apply_pair, bind_tc_ok, spec_ok]
    have hm : X.K.enc (bytes key.val) (Rust.fixed 32 a.val) = madeFor X keys u xs xs[k.val] := by
      rw [madeFor, hnd.idxOf_getElem, hkey, Rust.fixed]; exact congrArg (fun z => X.K.enc _ (fix 32 z)) ha
    simp only [hm] at hb
    rw [hkey] at hb
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hk]
    split at hb
    · rename_i hv
      obtain ⟨rfl, b2, b3⟩ := hb
      have l2 := congrArg List.length b2; have l3 := congrArg List.length b3
      have := hK.made _ (fix 32 (u.read (32 * xs.idxOf xs[k.val]) 32)) hv
      simp only [bytes_length, List.length_append, List.length_ofFn, madeFor] at l2 l3
      refine ⟨hst, by dsimp only; omega, by dsimp only; omega, by simp [h4, or_imp, forall_and, hv], fun u => ?_⟩
      obtain ⟨c1, c2⟩ := h5 (by simpa using u)
      exact ⟨by rw [b2, c1]; simp, by rw [b3, c2]; simp⟩
    · rename_i hv
      obtain ⟨rfl, rfl, rfl⟩ := hb
      exact ⟨hst, by dsimp only; omega, by dsimp only; omega, by simp [or_imp, forall_and, hv], by simp⟩
  · rintro it it' ⟨st, gr, valid⟩ e' ⟨-, -, -, h4, h5⟩
    simp only [pairs.Greeting.greet_all_loop.body, e', bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [hl] using And.intro h4 h5

/-- The fields of the first round, for each role. -/
theorem fields_spec (role : Role) {g : group.Group} {H : Here G} (hg : GroupIs g H.l.task) (ht : H.l.task.attempts = 0)
    (hn : H.l.n = 0) (h0 : H.l.attempts = 0) (nonce : alloc.vec.Vec U8) (sent : Slice U8) (b : Message G)
    (he : role ≠ .follower → bytes nonce.val = H.l.nonce ∧ bytes sent.val = (greeted H.l.task H.l.party).flatMap fun i => (H.sent i).1) :
    pairs.Greeting.fields g nonce sent ⦃ MessageIs X role H b ⦄ := by
  have hs := hg.sound
  have hf := round_one hn h0
  have caps {by' to' : List (Party G)} {f t : Slice Usize} {v} (hv : OctetsIs v 1568) (h1 : nats f.val = placesOf H.l.task by') (h2 : nats t.val = placesOf H.l.task to')
      (h3 : to' ⊆ partyList H.l.task) (h4 : to'.Nodup) (s hl) : wire.Field.new g .Hand s f t (Array.make 1#usize [v] hl).to_slice ⦃ c => FieldIs H.l c (.ciphertexts by' to') ⦄ :=
    spec_mono (new_spec hg _ _ _ _ _) fun c hc => hc.is hs rfl trivial h1 h3 h4 h2 (fun _ _ => rfl)
      (fun _ _ => by simpa [ShapesAre, entryShape, ShapeIs] using hv) (by simp)
  unfold pairs.Greeting.fields committee.KEM_KEY
  refine spec_bind (nonces_spec hg) fun f0 h0' => spec_bind (single_spec _ _) fun ⟨fs, es⟩ ⟨e1, e2⟩ => spec_bind (octets_spec _) fun v hv => ?_
  dsimp only at e1 e2
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok, to_vec_eq, secret_new]
  rcases keying_cases ht hs with ⟨ρ, h⟩ | ⟨S, key, ρ, h⟩
  · simp only [if_neg (new_zero hg h)]
    refine spec_bind hg.olds_spec fun a ha => spec_bind hg.olds_spec fun c hc => ?_
    refine spec_bind (caps hv (by simpa using hc) (by simpa using ha) (List.subset_append_left _ _) (sort_nodup _ _) _ _) fun f1 h1 => ?_
    refine spec_bind (push' _ _ (by simp [*])) fun fs1 a1 => spec_bind (push' _ _ (by simp [*])) fun es1 a2 => (spec_ok _).2 ?_
    have hf' : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.partyList] := by rw [hf, h]; rfl
    refine ⟨by rw [FieldsAre, hf', a1, e1]; exact .cons h0' (.cons h1 .nil), ?_⟩
    rw [hf', a2, e2]
    refine .cons (fun r _ => (he r).1) (.cons (fun r _ => (he r).2.trans ?_) .nil)
    show _ = (H.l.task.partyList.erase _).flatMap _
    rw [h]; rfl
  · simp only [if_pos (reshare_new hg h)]
    refine spec_bind hg.news_spec fun a ha => spec_bind hg.olds_spec fun c hc => ?_
    refine spec_bind (caps hv (by simpa using hc) (by simpa using ha) (List.subset_append_right _ _) (sort_nodup _ _) _ _) fun f1 h1 => ?_
    refine spec_bind (push' _ _ (by simp [*])) fun fs1 a1 => spec_bind (push' _ _ (by simp [*])) fun es1 a2 => ?_
    refine spec_bind hg.news_spec fun a' ha' => spec_bind hg.size_spec fun n hn' => spec_bind (span_spec _ _ (by simp)) fun v4 h4 => ?_
    refine spec_bind (caps (to' := partyList H.l.task) hv (by simpa using ha') (by rw [deref_val, h4, hs.places_all, List.range_eq_range', hn']; rfl)
      (List.Subset.refl _) hs.nodup _ _) fun f2 h2 => ?_
    refine spec_bind (push' _ _ (by simp [*])) fun fs2 a3 => spec_bind (push' _ _ (by simp [*])) fun es2 a4 => (spec_ok _).2 ?_
    have hf' : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (partyList H.l.task)] := by rw [hf, h]; rfl
    have hgr : greeted H.l.task H.l.party = if H.l.party ∈ H.l.task.parties then H.l.task.receiverList else (partyList H.l.task).erase H.l.party := by rw [h]; rfl
    refine ⟨by rw [FieldsAre, hf', a3, a1, e1]; exact .cons h0' (.cons h1 (.cons h2 .nil)), ?_⟩
    rw [hf', a4, a2, e2]
    refine .cons (fun r _ => (he r).1) (.cons (fun r u => (he r).2.trans ?_) (.cons (fun r u => (he r).2.trans ?_) .nil))
    · have u := mem_olds.1 u
      show _ = (H.l.task.receiverList.erase _).flatMap _
      rw [hgr, if_pos u, List.erase_of_not_mem fun w => hs.apart u (mem_news.1 w)]
    · show _ = ((partyList H.l.task).erase _).flatMap _
      rw [hgr, if_neg fun w => hs.apart w (mem_news.1 u)]
end Refine.Helped
