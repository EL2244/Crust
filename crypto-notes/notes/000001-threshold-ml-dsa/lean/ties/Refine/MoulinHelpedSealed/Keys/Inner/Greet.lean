import Refine.MoulinHelpedSealed.Keys.Inner.Stands
import Refine.MoulinHelpedSealed.Layer.Proof.Greet
open Common MoulinMajority MoulinHelped
/-! # The first message of a sealed key run -/
noncomputable section
namespace Refine.Helped.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Key
open Refine.Helped.Shut (bareCh viewCh rehash shutView)
open Refine.Helped.Code
attribute [-simp] List.ofFn_succ List.take_append_getElem
variable {G : Setup} (X : Tables) {g : group.Group} {t : MoulinHelped.Task G} {j : Party G} {old new : committee.Committee} {key : Party G → Bytes}

theorem key_at_eq (hG : Laid G) (hg : GroupIs g t) (hr : Registered old new t key) (hj : j ∈ partyList t) {p : Usize} (e : p.val = placeOf t j) :
    ∃ b k, g.point p = ok b ∧ committee.Committee.key (if p.val < g.old.val.length then old else new) b = ok k ∧ bytes k.val = key j := by
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (key_at_spec hG hg hr hj e)
  unfold pairs.key_at at ek
  dsimp only at ek
  split at ek
  · obtain ⟨b, eb, u⟩ := Shut.of_bind ek
    exact ⟨b, k, eb, by rw [if_pos (by scalar_tac)]; exact u, hk⟩
  · obtain ⟨b, eb, u⟩ := Shut.of_bind ek
    exact ⟨b, k, eb, by rw [if_neg (by scalar_tac)]; exact u, hk⟩
theorem seek_spec (hG : Laid G) (hg : GroupIs g t) (hr : Registered old new t key) (joins : Bool) (own : alloc.vec.Vec U8) {n : Usize}
    (hn : n.val = (partyList t).length) : pairs.Greeting.sealed_loop0 ⟨0#usize, n⟩ old new joins g own n ⦃ r => r.1 = g ∧
      (∀ j ∈ (if joins then t.receivers else t.parties), key j = bytes own.val → r.2.val = placeOf t j) ∧
      ((∀ j ∈ (if joins then t.receivers else t.parties), key j ≠ bytes own.val) → r.2.val = (partyList t).length) ⦄ := by
  have hl := hg.old_length; have hs := hg.sound
  have sub {j} (h : j ∈ (if joins then t.receivers else t.parties)) : j ∈ partyList t := mem_partiesOf.2 (by cases joins; exacts [.inl h, .inr h])
  unfold pairs.Greeting.sealed_loop0
  refine index_loop _ (fun k (p : Usize) => (∀ j ∈ (if joins then t.receivers else t.parties), key j = bytes own.val → placeOf t j < k → p.val = placeOf t j) ∧
    ((∀ j ∈ (if joins then t.receivers else t.parties), key j ≠ bytes own.val) → p.val = (partyList t).length)) _ _ _ _ (by simp) ⟨by simp, fun _ => hn⟩ ?_ ?_
  · rintro i it it' p hi e ⟨h1, h2⟩
    have hi : i.val < (partyList t).length := by omega
    have hm := List.getElem_mem hi
    have pl : placeOf t (partyList t)[i.val] = i.val := hs.nodup.idxOf_getElem _ _
    have side : ((i ≥ g.old.len) = (joins = true)) ↔ (partyList t)[i.val] ∈ (if joins then t.receivers else t.parties) := by
      have ho := hs.place_old hm
      rw [pl] at ho
      have : (partyList t)[i.val] ∈ t.receivers ↔ (partyList t)[i.val] ∉ t.parties := ⟨fun a b => hs.apart b a, (mem_partiesOf.1 hm).resolve_left⟩
      cases joins <;> simp only [Bool.false_eq_true, if_false, if_true, this, ← ho, eq_iff_iff, iff_false, iff_true] <;> scalar_tac
    have keep (u : ¬ ((partyList t)[i.val] ∈ (if joins then t.receivers else t.parties) ∧ key (partyList t)[i.val] = bytes own.val)) :
        ∀ j ∈ (if joins then t.receivers else t.parties), key j = bytes own.val → placeOf t j < i.val + 1 → p.val = placeOf t j := fun j hj ej lt =>
      h1 j hj ej (lt_of_le_of_ne (by omega) fun eq => u (by rw [← placeOf_inj (sub hj) (eq.trans pl.symm)]; exact ⟨hj, ej⟩))
    obtain ⟨b, k, eb, ek, hk⟩ := key_at_eq hG hg hr hm pl.symm
    have pick : (if i ≥ g.old.len then ok new else ok old : Result _) = ok (if i.val < g.old.val.length then old else new) := by
      clear side keep h1 h2 pl hk ek sub; split_ifs with a c c <;> first | rfl | (exfalso; scalar_tac)
    simp only [pairs.Greeting.sealed_loop0.body, e, bind_tc_ok, uncurry_apply_pair, pick, eb, ek,
      show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) own () = ok own.slice from rfl, Rust.slice_eq, decide_eq_true_eq]
    by_cases c : (i ≥ g.old.len) = (joins = true)
    swap; · rw [if_neg c]; exact (spec_ok _).2 ⟨_, rfl, keep fun u => c (side.2 u.1), h2⟩
    rw [if_pos c]
    by_cases d : k.val = own.slice.val
    · have ek' : key (partyList t)[i.val] = bytes own.val := hk.symm.trans (congrArg bytes d)
      rw [if_pos d]
      exact (spec_ok _).2 ⟨_, rfl, fun j hj ej _ => by rw [hr.inj hG hs joins hj (side.1 c) (ej.trans ek'.symm), pl], fun u => absurd ek' (u _ (side.1 c))⟩
    · rw [if_neg d]; exact (spec_ok _).2 ⟨_, rfl, keep fun u => d (bytes_injective (hk.trans u.2)), h2⟩
  · rintro it it' p e ⟨h1, h2⟩
    simp only [pairs.Greeting.sealed_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, fun j hj ej => h1 j hj ej (hn ▸ placeOf_lt (sub hj)), h2⟩
theorem first_fix (s : MoulinHelped.Stream) : HelpedLayer.first 32 s = fix 32 (s.read 0 32) := by
  funext k
  simp [HelpedLayer.first, fix, Stream.read, List.getD_eq_getElem?_getD, k.2]
theorem made_spec (hG : Laid G) (hK : Sized X.K) (hg : GroupIs g t) (hr : Registered old new t key) (hj : j ∈ partyList t) {me : Usize} (e : me.val = placeOf t j)
    (draw : Slice U8) (ld : 64 ≤ draw.val.length) (w : alloc.vec.Vec U8) {parts : List Bytes} (ew : bytes w.val = encode parts) {tos : alloc.vec.Vec Usize}
    (hto : nats tos.val = placesOf t (greeted t j)) (h₀ : pairs.Greeting) (e₁ : h₀.sent.val = []) (e₂ : (show alloc.vec.Vec U8 from h₀.secrets).val = []) :
    pairs.Greeting.sealed_loop1 (X := X.ext) ⟨0#usize, tos.len⟩ old new draw g me tos w h₀ true ⦃ r =>
      let made (i : Party G) := X.K.enc (key i) (coins X t parts ((bytes draw.val).drop 64) key j i); let xs := greeted t j
      r.1 = g ∧ (r.2.2 = true ↔ ∀ i ∈ xs, X.K.key (key i)) ∧ (r.2.2 = true → bytes r.2.1.sent.val = xs.flatMap (fun i => (made i).1) ∧
        bytes (show alloc.vec.Vec U8 from r.2.1.secrets).val = xs.flatMap fun i => List.ofFn (made i).2) ⦄ := by
  have kv : committee.KEY.val = 64 := by simp [committee.KEY]
  have hnd := (greeted_nodup (j := j) hg.sound).1
  have h256 : (greeted t j).length ≤ 256 := (hnd.subperm greeted_sub).length_le.trans hg.sound.size_le
  have hl : tos.val.length = (greeted t j).length := by simpa [placesOf] using congrArg List.length hto
  have sub := @greeted_sub G t j
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (hg.number_spec hj e)
  unfold pairs.Greeting.sealed_loop1
  generalize greeted t j = xs at *
  generalize hM : (fun i : Party G => X.K.enc (key i) (coins X t parts ((bytes draw.val).drop 64) key j i)) = made
  refine index_loop _ (fun k (s : pairs.Greeting × Bool) => s.1.sent.val.length ≤ 1568 * k ∧ (show alloc.vec.Vec U8 from s.1.secrets).val.length ≤ 32 * k ∧
    (s.2 = true ↔ ∀ i ∈ xs.take k, X.K.key (key i)) ∧ (s.2 = true → bytes s.1.sent.val = (xs.take k).flatMap (fun i => (made i).1) ∧
      bytes (show alloc.vec.Vec U8 from s.1.secrets).val = (xs.take k).flatMap fun i => List.ofFn (made i).2)) _ _ _ _ (by simp) (by simp [e₁, e₂]) ?_ ?_
  · rintro k it it' ⟨gr, valid⟩ hk u ⟨h2, h3, h4, h5⟩
    have hk' : k.val < tos.val.length := by simpa using hk
    have hk : k.val < xs.length := by omega
    dsimp only at h2 h3 h4 h5
    have ep : (tos.val[k.val]).val = placeOf t xs[k.val] := by simpa [nats, placesOf, hk, hk'] using congrArg (·[k.val]?) hto
    have at' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) tos k = ok tos.val[k.val] := by
      obtain ⟨_, e, rfl⟩ := spec_imp_exists (show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) tos k ⦃ r => r = tos.val[k.val] ⦄ by step as ⟨r, e⟩; exact e)
      exact e
    generalize tos.val[k.val] = p at ep at'
    have mi := sub (List.getElem_mem hk)
    obtain ⟨b, y, eb, ek, hkey⟩ := key_at_eq hG hg hr mi ep
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (hg.number_spec mi ep)
    have pick : (if p < g.old.len then ok old else ok new : Result _) = ok (if p.val < g.old.val.length then old else new) := by
      split_ifs with a c c <;> first | rfl | (exfalso; scalar_tac)
    simp only [pairs.Greeting.sealed_loop1.body, u, bind_tc_ok, uncurry_apply_pair, at', pick, eb, ek, ea, ec, Moulin.secret_deref]
    step as ⟨s, hs⟩
    refine spec_bind (HelpedLayer.coins_spec X s w.deref a c y) fun z hz => ?_
    rw [List.take_succ_eq_append_getElem hk]
    cases valid with
    | false => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, by simp [or_imp, forall_and, ← h4], by simp⟩
    | true =>
      rw [if_pos rfl]
      refine spec_bind (encapsulate_spec X hK y z _ _ (by omega) (by omega)) fun ⟨v, s1, s2⟩ hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have hm : X.K.enc (bytes y.val) (Rust.fixed 32 (show Array U8 32#usize from z).val) = made xs[k.val] := by
        rw [hz, ← hM, hkey, ha, hc, deref_val, hs, ← bytes_drop, kv, ew, first_fix]; rfl
      dsimp only at hb
      erw [hm] at hb
      rw [hkey] at hb
      split at hb
      · rename_i hv
        obtain ⟨rfl, b2, b3⟩ := hb
        have l2 := congrArg List.length b2; have l3 := congrArg List.length b3
        have : (made xs[k.val]).1.length = 1568 := by rw [← hM]; exact hK.made _ _ hv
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
    simpa [hl] using And.intro h4 h5
variable (hG : Laid G) (hK : Sized X.K) {c : committee.Task} (hg : GroupIs c.group t) (hr : Registered old new t key) (joins : Bool) (kem : Array U8 64#usize)
  (held : alloc.vec.Vec U8) (draw : Slice U8)
include hG hK hg hr
/-- The start where no party of the named side has this key. -/
theorem greeting_none (hk : ∀ j ∈ (if joins then t.receivers else t.parties), key j ≠ ownKey X kem) :
    pairs.Greeting.sealed (X := X.ext) c old new joins kem held draw ⦃ r => r = .Err .Task ⦄ := by
  unfold pairs.Greeting.sealed
  refine spec_bind (kem_key_spec X hK kem) fun v hv => ?_
  obtain ⟨n, en, hn⟩ := spec_imp_exists hg.size_spec
  simp only [en, bind_tc_ok]
  refine spec_bind (seek_spec hG hg hr joins v hn) ?_
  rintro ⟨_, me⟩ ⟨rfl, -, hme⟩
  have : me.val = _ := hme (by rw [hv]; exact hk)
  simp only [uncurry_apply_pair, en, require_eq, bind_tc_ok, decide_eq_true_eq, if_neg (show ¬ me < n by scalar_tac), branch_err, residual_err, spec_ok]
/-- The start at party j, whose key comes from kem. held is empty, or holds the pair keys that the party had. -/
theorem greeting_sealed (ht : t.attempts = 0) {parts : List Bytes} (hw : committee.Task.write c ⦃ r => bytes r.val = encode parts ⦄) {keys : Party G → Bytes}
    {nonce secret : Bytes} (hd : bytes draw.val = nonce ++ secret) (ln : nonce.length = 64) (hj : j ∈ if joins then t.receivers else t.parties) (hk : key j = ownKey X kem)
    (hkeys : held.val = [] ∧ (∀ i, keys i = []) ∨ KeysIn held.val t j keys ∧ keys j ≠ []) :
    pairs.Greeting.sealed (X := X.ext) c old new joins kem held draw ⦃ r => let H := greeting X j t parts nonce secret key keys
      if ∀ i ∈ greeted t j, X.K.key (key i) then ∃ ch g m, r = .Ok (ch, g, m) ∧ ChannelIs .live false 0 ch H ∧
        GreetingIs g (Rust.fixed 64 kem.val) H ∧ MessageIs X .live H {} m
      else r = .Err .Task ⦄ := by
  have := usize_big; have kv : committee.KEY.val = 64 := by simp [committee.KEY]
  have hs := hg.sound; have h256 := hs.size_le
  have hm : j ∈ partyList t := mem_partiesOf.2 (by cases joins; exacts [.inl hj, .inr hj])
  have lt := placeOf_lt hm
  have ld : 64 ≤ draw.val.length := by rw [← bytes_length, hd, List.length_append]; omega
  have ds : (bytes draw.val).drop 64 = secret := by rw [hd, List.drop_left' ln]
  obtain ⟨w, ew, hw⟩ := spec_imp_exists hw
  unfold pairs.Greeting.sealed
  refine spec_bind (kem_key_spec X hK kem) fun v hv => ?_
  obtain ⟨n, en, hn⟩ := spec_imp_exists hg.size_spec
  simp only [en, bind_tc_ok]
  refine spec_bind (seek_spec hG hg hr joins v hn) ?_
  rintro ⟨_, me⟩ ⟨rfl, hme, -⟩
  have hme : me.val = placeOf t j := hme j hj (by rw [hv]; exact hk)
  simp only [uncurry_apply_pair, en, require_eq, bind_tc_ok, decide_eq_true_eq, if_pos (show me < n by scalar_tac), branch_ok, ew]
  refine spec_bind (targets_spec hg ht hm hme) fun tos hto => ?_
  unfold pairs.Greeting.Insts.CoreDefaultDefault.default
  simp only [Moulin.secret_new, empty_eq, bind_tc_ok]
  refine spec_bind (made_spec X hG hK hg hr hm hme draw ld w hw hto _ rfl rfl) ?_
  rintro ⟨_, gr, valid⟩ ⟨rfl, h1, h2⟩
  rw [ds] at h2
  simp only [uncurry_apply_pair]
  cases valid
  · simp only [Bool.false_eq_true, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    rw [if_neg fun u => by simpa using h1.2 u]; trivial
  obtain ⟨s1, s2⟩ := h2 rfl
  have hval := h1.1 rfl
  simp only [if_true, branch_ok, bind_tc_ok, if_pos hval, to_vec_eq, group_clone, Moulin.secret_deref, en]
  step as ⟨s, hs'⟩
  generalize eH : greeting X j t parts nonce secret key keys = H
  have sent (i) (hi : i ∈ greeted t j) : H.sent i = X.K.enc (key i) (coins X t parts secret key j i) := by subst eH; exact if_pos hi
  have e1 : bytes gr.sent.val = (greeted t j).flatMap fun i => (H.sent i).1 := s1.trans (List.flatMap_congr fun i hi => by rw [sent i hi])
  subst eH
  refine spec_bind (fields_spec X .live (H := greeting X j t parts nonce secret key keys) hg ht rfl rfl _ _ {} fun _ => ⟨?_, by rw [deref_val]; exact e1⟩) fun m hm' => ?_
  · rw [vec_mk_val, hs']
    show bytes _ = nonce
    rw [← List.take_left' (l₂ := secret) ln, ← hd, ← bytes_take, kv]; simp [List.slice]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ held.val = []) (by simp [alloc.vec.Vec.is_empty]) fun b hb => ?_
  refine spec_bind (Pₘ := fun k : alloc.vec.Vec U8 => KeysIn k.val t j keys ∧ (keys j = [] → blockAt 64 (placeOf t j) (bytes k.val) = List.replicate 64 0))
    ?_ fun k ⟨k1, k2⟩ => ?_
  · rcases hkeys with ⟨e, z⟩ | ⟨e, z⟩
    · rw [if_pos (hb.2 e)]
      step as ⟨i2, hi2⟩
      step as ⟨u, hu⟩
      have e : i2.val = 64 * n.val := by rw [hi2, kv]
      exact ⟨⟨by rw [hu]; simp; omega, fun i _ _ u => absurd (z i) u⟩, fun _ => by rw [hu]; exact blockAt_zero (by rw [e]; exact Nat.mul_le_mul_left _ (by omega))⟩
    · rw [if_neg fun u => by have := e.1; rw [hb.1 u, List.length_nil] at this; omega]
      exact (spec_ok _).2 ⟨e, fun u => absurd u z⟩
  refine spec_bind (new_live (H := greeting X j t parts nonce secret key keys) hg hm hme ⟨rfl, rfl⟩ k1.1 k1.2 k2) fun ch ⟨hch, _⟩ => (spec_ok _).2 ?_
  exact ⟨_, _, _, rfl, hch, ⟨rfl, e1, s2.trans (List.flatMap_congr fun i hi => by rw [sent i hi]),
    fun i hi => by rw [sent i hi]; exact hK.made _ _ (hval i hi)⟩, hm'⟩
end Refine.Helped.ShutKey
