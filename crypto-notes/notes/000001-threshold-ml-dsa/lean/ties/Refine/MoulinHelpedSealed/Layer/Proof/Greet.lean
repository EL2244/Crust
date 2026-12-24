import Refine.MoulinHelpedSealed.Layer.Proof.Wrap
import Refine.MoulinHelpedSealed.Layer.Statement.Starts
import Refine.MoulinHelped.Proof.Task.Greet
/-! # The first message of key generation and resharing -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {ch : channel.Channel} {olds news : List (Party G)}

open Moulin.Engine (nth)
theorem kem_eq (hK : Sized R.X.K) (kem : Array U8 64#usize) : ∃ v, ext.kem_key (X := R.X.ext) kem = ok v ∧ bytes v.deref.val = (R.X.K.gen (digest kem)).1 := by
  obtain ⟨v, e, h⟩ := spec_imp_exists (vec_spec (R.X.K.gen (digest kem)).1 (by rw [hK.key]; have := usize_big; omega))
  exact ⟨v, e, by rw [deref_val, h]⟩
theorem coins_spec (X : Tables) (secret task : Slice U8) (a b) (key : Slice U8) : sealed.coins (X := X.ext) secret task a b key ⦃ r =>
    Rust.fixed 32 (show Array U8 32#usize from r).val = first 32 (X.prfOf (bytes secret.val) "sealed coins" [bytes task.val, bytes a.val, bytes b.val, bytes key.val]) ⦄ := by
  unfold sealed.coins
  simp only [Std.lift, bind_tc_ok, secret_new]
  refine spec_bind (X.prf_spec secret (show Labels suite.SEALED_COINS "sealed coins" by unfold suite.SEALED_COINS; exact names_toStr _ _) _) fun s h => ?_
  refine spec_bind (opened_bytes h 32#usize (by decide)) fun ⟨c, _⟩ e => (spec_ok _).2 ?_
  rw [Rust.fixed, show bytes c.val = _ from e]
  exact (fix_ofFn _).trans (by simp [parts]; rfl)
section
variable {g : group.Group} {old new : committee.Committee} (I : Indexed g old new)
include I
theorem Indexed.size : ∃ n, g.size = ok n ∧ n.val = placeCount g := by
  obtain ⟨_, _, -, -, -, h, -⟩ := I
  have := usize_big
  refine spec_imp_exists (?_ : _ ⦃ (n : Usize) => n.val = placeCount g ⦄)
  unfold group.Group.size placeCount at *
  step as ⟨n, e⟩; simpa using e
theorem Indexed.point {p : Usize} (hp : p.val < placeCount g) : ∃ b, g.point p = ok b ∧ b.val = indexAt g p.val ∧
    ∃ k, committee.Committee.key (if p.val < g.old.val.length then old else new) b = ok k ∧ bytes k.val = keyAt g old new p.val := by
  obtain ⟨m, em, hm⟩ := I.size
  obtain ⟨n, n', l, l', e, -, a, a'⟩ := I
  unfold placeCount at hp hm
  have : g.point p ⦃ b => b.val = indexAt g p.val ∧ b.val ∈ nats (if p.val < g.old.val.length then g.old.val else g.joining.val) ⦄ := by
    unfold group.Group.point indexAt
    dsimp only
    split
    · have c : p.val < g.old.val.length := by scalar_tac
      step as ⟨r, u⟩
      rw [if_pos c, nats_append, List.getD_append _ _ _ _ (by simpa), List.getD_eq_getElem?_getD, nats_at c, u]
      exact ⟨rfl, List.mem_map_of_mem (List.getElem_mem _)⟩
    · have c : g.old.val.length ≤ p.val := by scalar_tac
      rw [em, bind_tc_ok, if_pos (by scalar_tac)]
      step as ⟨j, hj⟩
      have d : j.val < g.joining.val.length := by scalar_tac
      step as ⟨r, u⟩
      rw [if_neg (by omega), nats_append, List.getD_append_right _ _ _ _ (by simpa), nats_length, show p.val - g.old.val.length = j.val by scalar_tac,
        List.getD_eq_getElem?_getD, nats_at d, u]
      exact ⟨rfl, List.mem_map_of_mem (List.getElem_mem _)⟩
  obtain ⟨b, eb, h1, h2⟩ := spec_imp_exists this
  refine ⟨b, eb, h1, ?_⟩
  unfold keyAt
  rw [← h1]
  split_ifs at h2 ⊢
  · exact spec_imp_exists (key_raw old l.1 b (a _ h2).1 (by have := l.2.1; have := (a _ h2).2; nlinarith))
  · exact spec_imp_exists (key_raw new l'.1 b (a' _ h2).1 (by have := l'.2.1; have := (a' _ h2).2; nlinarith))
theorem Indexed.number {p : Usize} (hp : p.val < placeCount g) : ∃ a, g.number p = ok a ∧ bytes a.val = numberAt g p.val := by
  obtain ⟨b, eb, hb, -⟩ := I.point hp
  refine spec_imp_exists (?_ : _ ⦃ (a : Array U8 2#usize) => bytes a.val = numberAt g p.val ⦄)
  unfold group.Group.number numberAt
  rw [eb, bind_tc_ok, ← hb]
  step as ⟨y, hy⟩
  by_cases c : p < alloc.vec.Vec.len g.old
  · simp only [c, if_true, bind_tc_ok]
    step as ⟨z, hz⟩
    rw [if_pos (by scalar_tac)]; exact (Rust.u16_to_le z).trans (congrArg (Rust.le 2) (by scalar_tac))
  · simp only [c, if_false, bind_tc_ok]
    step as ⟨z, hz⟩
    rw [if_neg (by scalar_tac)]; exact (Rust.u16_to_le z).trans (congrArg (Rust.le 2) (by scalar_tac))
theorem Indexed.targets (me : Usize) : pairs.targets g me ⦃ r => nats r.val = greets g me.val ⦄ := by
  obtain ⟨n, en, hn⟩ := I.size
  have all : (do let v ← group.span 0#usize n; group.without v.deref me) ⦃ r => nats r.val = (List.range (placeCount g)).filter (· ≠ me.val) ⦄ :=
    spec_bind (span_spec _ _ (by simp)) fun v hv => spec_mono (without_spec _ _) fun r e => by rw [e, deref_val, hv, hn, List.range_eq_range']; rfl
  unfold pairs.targets greets group.Group.news
  simp only [en, bind_tc_ok]
  split_ifs with a b c c c
  · exact spec_mono (span_spec _ _ (by rw [hn, placeCount]; simp)) fun r e => by rw [e, hn, placeCount]; simp
  · exact absurd ⟨by scalar_tac, by scalar_tac⟩ c
  · exact absurd (by have := c.2; scalar_tac) b
  · exact all
  · exact absurd (by have := c.1; scalar_tac) a
  · exact all
theorem Indexed.seek (joins : Bool) (own : Octets) {n : Usize} (hn : n.val = placeCount g) :
    pairs.Greeting.sealed_loop0 ⟨0#usize, n⟩ old new joins g own n ⦃ r => r.1 = g ∧ r.2.val = (placeWith g old new joins (bytes own.val)).getD n.val ⦄ := by
  unfold pairs.Greeting.sealed_loop0 placeWith
  generalize hP : (fun p => decide (decide (g.old.val.length ≤ p) = joins ∧ keyAt g old new p = bytes own.val)) = P
  refine index_loop _ (fun k (m : Usize) => m.val = ((List.range k).filter P).getLast?.getD n.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' m hp u h
    obtain ⟨b, eb, -, k, ek, hk⟩ := I.point (p := p) (by omega)
    have pick : (if p ≥ g.old.len then ok new else ok old : Result _) = ok (if p.val < g.old.val.length then old else new) := by
      split_ifs with a c c <;> first | rfl | (exfalso; scalar_tac)
    have side : ((p ≥ g.old.len) = (joins = true)) ↔ decide (g.old.val.length ≤ p.val) = joins := by
      cases joins <;> simp only [Bool.false_eq_true, eq_iff_iff, iff_false, iff_true, decide_eq_true_eq, decide_eq_false_iff_not] <;> scalar_tac
    simp only [pairs.Greeting.sealed_loop0.body, u, bind_tc_ok, uncurry_apply_pair, pick, eb, ek,
      show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) own () = ok own.slice from rfl, Rust.slice_eq, decide_eq_true_eq]
    have keep (c : P p.val = false) : m.val = ((List.range (p.val + 1)).filter P).getLast?.getD n.val := by rw [List.range_succ, List.filter_append]; simpa [c] using h
    split_ifs with c d
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have : P p.val = true := by rw [← hP]; exact decide_eq_true ⟨side.1 c, hk.symm.trans (congrArg bytes d)⟩
      rw [List.range_succ, List.filter_append]; simp [this]
    · exact (spec_ok _).2 ⟨_, rfl, keep (by rw [← hP]; exact decide_eq_false fun z => d (bytes_injective (hk.trans z.2)))⟩
    · exact (spec_ok _).2 ⟨_, rfl, keep (by rw [← hP]; exact decide_eq_false fun z => c (side.2 z.1))⟩
  · intro it it' m u h
    simp only [pairs.Greeting.sealed_loop0.body, u, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hn ▸ h⟩
theorem Indexed.greet (hK : Sized R.X.K) (draw : Slice U8) (ld : 64 ≤ draw.val.length) {me : Usize} (hm : me.val < placeCount g) (w : Octets) {tos : alloc.vec.Vec Usize}
    (lt : ∀ p ∈ nats tos.val, p < placeCount g) (l : tos.val.length ≤ 256) (h₀ : pairs.Greeting) (e₁ : h₀.sent.val = []) (e₂ : (show Octets from h₀.secrets).val = []) :
    pairs.Greeting.sealed_loop1 (X := R.X.ext) ⟨0#usize, tos.len⟩ old new draw g me tos w h₀ true ⦃ r => let key := keyAt g old new
      let made (p : ℕ) := R.X.K.enc (key p) (first 32 (R.X.prfOf ((bytes draw.val).drop 64) "sealed coins" [bytes w.val, numberAt g me.val, numberAt g p, key p]))
      r.1 = g ∧ (r.2.2 = true ↔ ∀ p ∈ nats tos.val, R.X.K.key (key p)) ∧ (r.2.2 = true → bytes r.2.1.sent.val = (nats tos.val).flatMap (fun p => (made p).1) ∧
        bytes (show Octets from r.2.1.secrets).val = (nats tos.val).flatMap fun p => List.ofFn (made p).2) ⦄ := by
  have kv := key_val
  obtain ⟨a, ea, ha⟩ := I.number hm
  unfold pairs.Greeting.sealed_loop1
  generalize hx : nats tos.val = xs at *
  have hl : xs.length = tos.val.length := by rw [← hx, nats_length]
  generalize hM : (fun p : ℕ => R.X.K.enc (keyAt g old new p) (first 32 (R.X.prfOf ((bytes draw.val).drop 64) "sealed coins"
    [bytes w.val, numberAt g me.val, numberAt g p, keyAt g old new p]))) = made
  refine index_loop _ (fun k (s : pairs.Greeting × Bool) => s.1.sent.val.length ≤ 1568 * k ∧ (show Octets from s.1.secrets).val.length ≤ 32 * k ∧
    (s.2 = true ↔ ∀ p ∈ xs.take k, R.X.K.key (keyAt g old new p)) ∧ (s.2 = true → bytes s.1.sent.val = (xs.take k).flatMap (fun p => (made p).1) ∧
      bytes (show Octets from s.1.secrets).val = (xs.take k).flatMap fun p => List.ofFn (made p).2)) _ _ _ _ (by simp) (by simp [e₁, e₂]) ?_ ?_
  · rintro k it it' ⟨gr, valid⟩ hk u ⟨h2, h3, h4, h5⟩
    have hk' : k.val < tos.val.length := by simpa using hk
    have hk : k.val < xs.length := by omega
    dsimp only at h2 h3 h4 h5
    have ep : (tos.val[k.val]).val = xs[k.val] := by subst hx; simp [nats]
    have at' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) tos k = ok tos.val[k.val] := by
      obtain ⟨_, e, rfl⟩ := spec_imp_exists (show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) tos k ⦃ r => r = tos.val[k.val] ⦄ by step as ⟨r, e⟩; exact e)
      exact e
    generalize tos.val[k.val] = p at ep at'
    have lp : p.val < placeCount g := lt _ (ep ▸ List.getElem_mem hk)
    obtain ⟨b, eb, -, key, ek, hkey⟩ := I.point lp
    obtain ⟨c, ec, hc⟩ := I.number lp
    have pick : (if p < g.old.len then ok old else ok new : Result _) = ok (if p.val < g.old.val.length then old else new) := by
      split_ifs with a c c <;> first | rfl | (exfalso; scalar_tac)
    simp only [pairs.Greeting.sealed_loop1.body, u, bind_tc_ok, uncurry_apply_pair, at', pick, eb, ek, ea, ec, secret_deref]
    step as ⟨s, hs⟩
    refine spec_bind (coins_spec R.X s w.deref a c key) fun z hz => ?_
    rw [List.take_succ_eq_append_getElem hk, ← ep]
    cases valid with
    | false => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, by simp [or_imp, forall_and, ← h4], by simp⟩
    | true =>
      rw [if_pos rfl]
      refine spec_bind (encapsulate_spec R.X hK key z _ _ (by omega) (by omega)) fun ⟨v, s1, s2⟩ hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have hm : R.X.K.enc (bytes key.val) (Rust.fixed 32 (show Array U8 32#usize from z).val) = made p.val := by
        rw [hz, ← hM, hkey, ha, hc, deref_val, hs, ← bytes_drop, kv]
      dsimp only at hb
      erw [hm] at hb
      rw [hkey] at hb
      split at hb
      · rename_i hv
        obtain ⟨rfl, b2, b3⟩ := hb
        have l2 := congrArg List.length b2; have l3 := congrArg List.length b3
        have : (made p.val).1.length = 1568 := by rw [← hM]; exact hK.made _ _ hv
        simp only [bytes_length, List.length_append, List.length_ofFn] at l2 l3
        obtain ⟨c1, c2⟩ := h5 rfl
        exact ⟨by dsimp only; omega, by dsimp only; omega, by simp [← h4, or_imp, forall_and, hv], fun _ => ⟨by rw [b2, c1]; simp, by rw [b3, c2]; simp⟩⟩
      · rename_i hv
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨by dsimp only; omega, by dsimp only; omega, by simp [or_imp, forall_and, hv], by simp⟩
  · rintro it it' ⟨gr, valid⟩ u ⟨-, -, h4, h5⟩
    simp only [pairs.Greeting.sealed_loop1.body, u, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    subst hM
    simpa [← hl] using And.intro h4 h5
end
theorem fields_head {g : group.Group} {nonce : Octets} {sent f} (h : pairs.Greeting.fields g nonce sent = ok f) : f.2.val.head? = some nonce := by
  have push {T : Type} {v v' : alloc.vec.Vec T} {x : T} (e : v.push x = ok v') : v'.val = v.val ++ [x] := by
    unfold alloc.vec.Vec.push at e
    dsimp only at e
    split at e
    · cases Result.ok_injective e; simp
    · have := congrArg Result.match e; simp at this
  unfold pairs.Greeting.fields at h
  obtain ⟨c, -, h⟩ := of_bind h
  obtain ⟨⟨fs, es⟩, e, -, he⟩ := spec_imp_exists (single_spec c nonce)
  rw [e, bind_tc_ok] at h
  iterate 6 obtain ⟨_, -, h⟩ := of_bind h
  iterate 3 obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨e1, h1, h⟩ := of_bind h
  split at h
  · iterate 9 obtain ⟨_, -, h⟩ := of_bind h
    obtain ⟨e2, h2, h⟩ := of_bind h
    cases Result.ok_injective h
    rw [push h2, push h1, show es.val = _ from he]; rfl
  · cases Result.ok_injective h
    rw [push h1, show es.val = _ from he]; rfl
theorem greet_spec (hw : System.Platform.numBits = 64) (t : committee.Task) (old new joins kem) (held : Octets) (draw : Slice U8) (w : Octets) (hK : Sized R.X.K)
    (I : Indexed t.group old new) (ew : t.write = .ok w) (ld : 64 ≤ draw.val.length) (hf : ∀ a b, ∃ q, pairs.Greeting.fields t.group a b = .ok q) :
    pairs.Greeting.sealed (X := R.X.ext) t old new joins kem held draw ⦃ r => match placeWith t.group old new joins (R.X.K.gen (digest kem)).1 with
      | none => r = .Err .Task
      | some me => let key := keyAt t.group old new
        let made (p : ℕ) := R.X.K.enc (key p) (first 32 (R.X.prfOf ((bytes draw.val).drop 64) "sealed coins" [bytes w.val, numberAt t.group me, numberAt t.group p, key p]))
        if ∀ p ∈ greets t.group me, R.X.K.key (key p) then ∃ ch h fields nonce, r = .Ok (ch, h, fields) ∧
          Fresh ch t.group me (if held.val = [] then List.replicate (64 * placeCount t.group) 0 else bytes held.val) ∧ h.kem_seed = kem ∧
          bytes h.sent.val = (greets t.group me).flatMap (fun p => (made p).1) ∧
          bytes (show Octets from h.secrets).val = (greets t.group me).flatMap (fun p => List.ofFn (made p).2) ∧
          bytes nonce.val = (bytes draw.val).take 64 ∧ pairs.Greeting.fields t.group nonce h.sent.deref = .ok fields ∧ fields.2.val.head? = some nonce
        else r = .Err .Task ⦄ := by
  have kv := key_val; have := usize_big
  obtain ⟨own, eo, ho⟩ := kem_eq hK kem
  obtain ⟨n, en, hn⟩ := I.size
  have few : placeCount t.group ≤ 256 := let ⟨_, _, _, _, _, h, _⟩ := I; h
  unfold pairs.Greeting.sealed
  simp only [eo, en, bind_tc_ok]
  refine spec_bind (I.seek joins own hn) ?_
  rintro ⟨g, me⟩ ⟨rfl, hm⟩
  rw [← ho, deref_val]
  simp only [uncurry_apply_pair, en, bind_tc_ok]
  cases c : placeWith t.group old new joins (bytes own.val) with
  | none =>
    rw [c] at hm
    have : me.val = n.val := hm
    rw [decide_eq_false (show ¬ me < n from fun a => absurd (show me.val < n.val from a) (by omega))]
    simp only [show moulin_majority.require false .Task = ok (.Err .Task) from rfl, bind_tc_ok, go_off, go_back]
    exact (spec_ok _).2 rfl
  | some p =>
    rw [c] at hm
    obtain rfl : me.val = p := hm
    have lt : me.val < placeCount t.group := List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_getLast? c))
    rw [decide_eq_true (by scalar_tac), show moulin_majority.require true .Task = ok (.Ok ()) from rfl]
    simp only [bind_tc_ok, go_on, ew]
    refine spec_bind (I.targets me) fun tos ht => ?_
    have sub : ∀ p ∈ greets t.group me.val, p < placeCount t.group := fun p h => by
      unfold greets at h
      split at h
      · have := List.mem_range'_1.1 h; unfold placeCount; omega
      · exact List.mem_range.1 (List.mem_of_mem_filter h)
    have len : tos.val.length ≤ 256 := by
      rw [← nats_length, ht]; unfold greets
      split
      · unfold placeCount at few; simp; omega
      · exact (List.length_filter_le _ _).trans (by simpa)
    unfold pairs.Greeting.Insts.CoreDefaultDefault.default
    simp only [secret_new, empty_eq, bind_tc_ok]
    refine spec_bind (I.greet hK draw ld lt w (ht ▸ sub) len _ rfl rfl) ?_
    rintro ⟨g, h, valid⟩ ⟨rfl, h1, h2⟩
    rw [ht] at h1 h2
    simp only [uncurry_apply_pair]
    by_cases d : ∀ p ∈ greets t.group me.val, R.X.K.key (keyAt t.group old new p)
    on_goal 2 =>
      obtain rfl : valid = false := Bool.eq_false_iff.2 (mt h1.1 d)
      simp only [if_neg d, show moulin_majority.require false .Task = ok (.Err .Task) from rfl, bind_tc_ok, go_off, go_back]
      exact (spec_ok _).2 rfl
    simp only [if_pos d]
    obtain rfl : valid = true := h1.2 d
    simp only [show moulin_majority.require true .Task = ok (.Ok ()) from rfl, bind_tc_ok, go_on, secret_new, secret_deref, en, group_clone]
    step as ⟨s, hs⟩
    refine spec_bind (to_vec' _ (fun _ => rfl) _) fun v hv => ?_
    obtain ⟨f, ef⟩ := hf v h.sent.deref
    rw [ef, bind_tc_ok]
    have new' (k : Octets) : channel.Channel.new t.group me k ⦃ c => Fresh c t.group me.val (bytes k.val) ⦄ := by
      unfold channel.Channel.new
      simp [Fresh]
    step as ⟨b, hb⟩
    refine spec_bind (Pₘ := fun (k : Octets) => bytes k.val = if held.val = [] then List.replicate (64 * placeCount t.group) 0 else bytes held.val) ?_ fun k hk =>
      spec_bind (new' k) fun c hc => (spec_ok _).2 ⟨_, _, _, v, rfl, hk ▸ hc, rfl, (h2 rfl).1, (h2 rfl).2, by rw [hv, hs, ← bytes_take, kv]; simp [List.slice], ef, fields_head ef⟩
    split_ifs with a a' a'
    · step as ⟨m, hm⟩
      step as ⟨z, hz⟩
      rw [hz, hm, kv, hn]; simp [bytes]; exact .inr rfl
    · exact absurd (by simpa [hb] using a) a'
    · exact absurd (by simp [hb, a']) a
    · exact (spec_ok _).2 rfl
end Refine.HelpedLayer
