import Refine.MoulinMajority.Proof.Sign.Spend
import Refine.MoulinMajority.Proof.Task.Places
import Refine.MoulinMajority.Proof.Task.Spec
import Refine.MoulinMajority.Proof.Labels
import Refine.MoulinMajority.Proof.Key.LateShare
import Rust.MoulinMajorityFile.Funs
open Common MoulinMajority
/-! # The call that signs a key file -/
noncomputable section
namespace Refine.Moulin.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {H : Here G} {keep : OutputShares} {p : ReadyBatch} {b : sign.Batch}

theorem file_free (h : ReadyAs role pub b H keep p) (nb : Slice U8) (c : Bool) :
    key_file.spend_loop0 ⟨0#usize, nb.len⟩ b nb c ⦃ r => r.1 = b ∧
      (r.2 = true ↔ c = true ∧ (nats nb.val).Pairwise (· < ·) ∧ ∀ τ ∈ nats nb.val, p.image τ ≠ none) ⦄ := by
  let f (i : ℕ) := (nats nb.val).getD i 0
  let P (i : ℕ) := (i = 0 ∨ f (i - 1) < f i) ∧ p.image (f i) ≠ none
  have fa (i : ℕ) (hi : i < nb.val.length) : f i = nb.val[i].val := by simp [f, nats, hi]
  unfold key_file.spend_loop0
  refine index_loop _ (fun k (x : Bool) => x = true ↔ c = true ∧ ∀ j < k, P j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e hx
    replace hi : i.val < nb.val.length := by simpa using hi
    suffices key_file.spend_loop0.body b nb it x ⦃ r => ∃ x', r = .cont (it', x') ∧ (x' = true ↔ x = true ∧ P i.val) ⦄ by
      refine spec_mono this ?_
      rintro _ ⟨x', rfl, e'⟩
      refine ⟨x', rfl, ?_⟩
      rw [e', hx, Nat.forall_lt_succ_right, and_assoc]
    simp only [key_file.spend_loop0.body, e, bind_tc_ok, Std.lift]
    step as ⟨n, en⟩
    replace en : n.val = f i.val := by rw [fa _ hi, en]
    refine spec_bind (Pₘ := fun y : Bool => y = true ↔ p.image (f i.val) ≠ none) ?_ fun y hy => ?_
    · split <;> rename_i w
      · have w' : n.val < b.attempts.val.length := by scalar_tac
        step as ⟨v, ev⟩
        replace ev : v.val = n.val := by rw [en, fa _ hi, ev]
        have cv : (UScalar.cast .Usize v).val = n.val := by scalar_tac
        step as ⟨o, eo⟩
        have ha := h.attempts n w'
        rw [show b.attempts.val[n.val] = o by rw [eo]; simp only [cv], en] at ha
        generalize p.image (f i.val) = z at ha ⊢
        cases ha <;> simp
      · exact (spec_ok _).2 (by simpa using by_contra fun u => w (by have := (h.low u).1; scalar_tac))
    cases x
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    rw [if_pos rfl]
    split <;> rename_i z
    · exact (spec_ok _).2 ⟨_, rfl, hy.trans ⟨fun u => ⟨rfl, .inl (by scalar_tac), u⟩, fun u => u.2.2⟩⟩
    · have : i.val ≠ 0 := fun u => z (by scalar_tac)
      step as ⟨j, ej⟩
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      replace eu : u.val = f (i.val - 1) := by rw [fa _ (by omega), eu]; simp only [ej]
      replace ew : w.val = f i.val := by rw [fa _ hi, ew]
      split <;> rename_i c'
      · exact (spec_ok _).2 ⟨_, rfl, hy.trans ⟨fun v => ⟨.inr (by scalar_tac), v⟩, fun v => v.2⟩⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff, P]; rintro ⟨a | a, -⟩ <;> scalar_tac⟩
  · rintro it it' x e hx
    simp only [key_file.spend_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, hx.trans (and_congr_right fun _ => ?_)⟩
    have g (j : ℕ) (hj : j < (nats nb.val).length) : (nats nb.val)[j] = f j := (List.getD_eq_getElem _ _ hj).symm
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem, List.forall_mem_iff_getElem, show nb.len.val = (nats nb.val).length by simp]
    refine ⟨fun a => ⟨fun j hj => ?_, fun j hj => g j hj ▸ (a j hj).2⟩, fun ⟨a, c⟩ j u => ⟨?_, g j u ▸ c j u⟩⟩
    · rw [g, g]; exact (a (j + 1) hj).1.resolve_left (by omega)
    · rcases j with _ | j
      · exact .inl rfl
      · have := a j u
        rw [g, g] at this; exact .inr this
theorem file_move (h : ReadyAs role pub b H keep p) (nb : Slice U8) {ts} (e : nats nb.val = ts) (ha : Asked ts) (hl : ∀ τ ∈ ts, p.image τ ≠ none) :
    key_file.spend_loop1 ⟨0#usize, nb.len⟩ b nb (alloc.vec.Vec.new _) ⦃ r => r.1.ch = b.ch ∧ r.1.key = b.key ∧
      ReadyAs role pub r.1 H keep (less p ts) ∧ LiveIs role keep pub (imageIn p ts) r.2.val ts ⦄ := by
  have ln : nb.val.length = ts.length := by rw [← e]; simp
  have h32 := ha.le
  unfold key_file.spend_loop1
  refine index_loop _ (fun k (x : sign.Batch × alloc.vec.Vec (Option sign.Attempt)) => x.1.ch = b.ch ∧ x.1.key = b.key ∧
    ReadyAs role pub x.1 H keep (less p (ts.take k)) ∧ LiveIs role keep pub (imageIn p ts) x.2.val (ts.take k)) _ _ _ _
    (by simp) ⟨rfl, rfl, by simpa [less] using h, by simp [LiveIs]⟩ ?_ ?_
  · rintro i it it' ⟨x, live⟩ hi en ⟨e1, e2, hx, hv⟩
    dsimp only at e1 e2 hx hv
    replace hi : i.val < nb.val.length := by simpa using hi
    have hk : i.val < ts.length := by omega
    have ll : live.val.length ≤ 32 := by rw [hv.length_eq, List.length_take]; omega
    simp only [key_file.spend_loop1.body, en, bind_tc_ok]
    step as ⟨n, e3⟩
    replace e3 : n.val = ts[i.val] := by subst e; simp [nats, e3]
    have cn : (UScalar.cast .Usize n).val = ts[i.val] := by scalar_tac
    have fresh : ts[i.val] ∉ ts.take i.val := fun u => by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem u
      rw [List.getElem_take, ha.nodup.getElem_inj_iff] at ej
      simp at hj; omega
    have mem := List.getElem_mem hk
    have im : (less p (ts.take i.val)).image ts[i.val] = p.image ts[i.val] := if_neg fresh
    have lt := (hx.low (im ▸ hl _ mem)).1
    have at' := hx.attempts _ lt
    simp only [Std.lift, bind_tc_ok]
    step as ⟨o, back, eo, eb⟩
    rw [show x.attempts.val[ts[i.val]] = o by rw [eo]; simp only [cn], im] at at'
    step as ⟨live', el⟩
    have t1 : ts.take (i.val + 1) = ts.take i.val ++ [ts[i.val]] := List.take_succ_eq_append_getElem hk
    refine ⟨_, rfl, e1, e2, ⟨⟨hx.ch, hx.task, hx.past, hx.keyed, hx.key, hx.table, hx.params, hx.difference, hx.gram, hx.s1⟩,
      by simpa [eb] using hx.count, fun τ u => ?_, fun τ u => ?_⟩, ?_⟩
    · have := hx.beyond τ u
      simp only [less, t1, List.mem_append] at this ⊢
      split_ifs at this ⊢ <;> simp_all
    · simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set, cn, less, t1, List.mem_append, List.mem_singleton]
      split <;> rename_i c
      · rw [if_pos (.inr c.symm)]; exact .none
      · have := hx.attempts τ (by simpa [eb] using u)
        simp only [less] at this
        rw [if_congr (or_iff_left (Ne.symm c)) rfl rfl]; exact this
    · rw [el, t1]
      refine List.rel_append hv (.cons ?_ .nil)
      obtain ⟨z, ez⟩ := Option.ne_none_iff_exists'.1 (hl _ mem)
      rw [ez] at at'
      cases at' with
      | some u => exact ⟨_, rfl, by rw [imageIn, if_pos mem, ez]; exact u⟩
  · rintro it it' ⟨x, live⟩ en ⟨e1, e2, hx, hv⟩
    simp only [key_file.spend_loop1.body, en, bind_tc_ok]
    rw [show nb.len.val = ts.length by simpa using ln, List.take_length] at hx hv
    exact (spec_ok _).2 ⟨_, rfl, e1, e2, hx, hv⟩
/-- What a start of a phase gives. -/
def Starts (X : Tables) (role : Role) (pub : ℕ → ℕ → Fq) (b : sign.Batch) (H : Here G) (keep : OutputShares) (p : ReadyBatch) (request m : Bytes)
    (r : core.result.Result (sign.Signing × alloc.vec.Vec U8) Abort × sign.Batch) : Prop :=
  (∀ ts, Admits H p request m ts → ∃ s v, r.1 = .Ok (s, v) ∧ bytes v.val = sentAt X role (firstSent X H ts m) {} ∧ ReadyAs role pub r.2 H keep (less p ts) ∧
    SignAt X role pub H keep p ts (muAt X p m) 0 (fun _ => none) s (firstSent X H ts m) (after1 H.l.task H.l.party p ts (muAt X p m))) ∧
  ((∀ ts, ¬ Admits H p request m ts) → r = (.Err .Task, b))
theorem file_start (h : ReadyAs role pub b H keep p) (nb m : Slice U8) (ln : nb.val.length < 2 ^ 60) {request : Bytes} (hr : request.length < 2 ^ 60)
    (enc : request = encode [H.l.sid, counted (nats nb.val), bytes m.val]) (same : ∀ ts, Admits H p request (bytes m.val) ts → ts = nats nb.val) :
    key_file.start (X := X.ext) b nb m ⦃ Starts X role pub b H keep p request (bytes m.val) ⦄ := by
  have mx : Usize.max = 2 ^ 64 - 1 := h.ch.group.sound.max
  unfold key_file.start key_file.spend
  simp only [Std.lift, bind_tc_ok, LawfulMonad.bind_assoc, h.numbered, req_true, try_ok]
  refine spec_bind (core.slice.Slice.is_empty_spec nb) fun z hz => spec_bind (file_free h nb _) ?_
  rintro ⟨b0, free⟩ ⟨e0, hf⟩
  obtain rfl : b = b0 := e0.symm
  have zn : (decide ¬ z = true) = true ↔ nats nb.val ≠ [] := by simp [hz, nats, List.length_eq_zero_iff]
  rw [zn] at hf
  cases free
  · simp only [req_false, try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨fun ts a => absurd (hf.2 (same ts a ▸ a.2)) nofun, fun _ => rfl⟩
  have a : Admits H p request (bytes m.val) (nats nb.val) := ⟨enc, hf.1 rfl⟩
  simp only [req_true, try_ok, bind_tc_ok, uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine spec_bind (file_move h nb rfl (a.asked h) a.2.2.2) ?_
  rintro ⟨b', live⟩ ⟨e1, e2, hb', hl⟩
  dsimp only at e1 e2 hb' hl
  simp only [uncurry_apply_pair, LawfulMonad.bind_assoc, bind_tc_ok]
  refine spec_bind (counted_eq nb (by omega)) fun cv ecv => ?_
  refine spec_bind (hb'.ch.branch_spec (X := X) (by have := h.past; show H.l.n ≠ 0; omega) _ m (by simp [Std.Array.empty])) fun c ⟨hc₀, _⟩ => ?_
  refine spec_bind (to_vec_spec nb) fun nv _ => spec_bind (Fips.mu_spec (X := X.core) hb'.key m) fun u eu => ?_
  generalize ets : nats nb.val = ts at a hb' hl ecv
  have hc : ChannelIs role false 0 c (opened X H ts (bytes m.val)) := hc₀.congr rfl rfl rfl rfl (by rw [Gate.deref_val, ecv]; rfl) rfl rfl fun _ => rfl
  let s : sign.Spent := { ch := c, numbers := nv, live := live, mu := u }
  have ask := a.asked h
  have ph := (Admits.phase (X := X) (H := H) (ts := ts) (bytes m.val)).sending {} H.l.task.parties false false .other
  have fs : (firstSent X H ts (bytes m.val)).l.fields = [.echo "sign" H.l.task.partyList H.l.task.partyList] := ph.fields ask
  have fl : Flies role (firstSent X H ts (bytes m.val)) := ph.flies h.toLoaded ask (by omega) (.inr rfl) fun _ _ _ u => by
    change _ ∈ (firstSent X H ts (bytes m.val)).l.fields at u; rw [fs] at u; simp at u
  simp only [try_ok, bind_tc_ok, uncurry_apply_pair]
  unfold sign.Signing.start
  simp only [Std.lift, empty_eq, secret_new, LawfulMonad.bind_assoc, bind_tc_ok]
  refine spec_bind (echo_spec (l := (firstSent X H ts (bytes m.val)).l) (w := "sign") (F := []) hc.group
    (by unfold suite.SIGN_ECHO; simp [Array.make]; rfl) (by simp [Std.Array.empty])) fun f hf => ?_
  refine spec_bind (single_spec f _) fun g ⟨g1, g2⟩ => ?_
  have hm' : MessageIs X role (firstSent X H ts (bytes m.val)) {} g := by
    refine ⟨?_, ?_⟩
    · rw [FieldsAre, g1, fs]; exact .cons (h.toLoaded.keepers ▸ hf) .nil
    · rw [g2, fs]; exact .cons (fun _ _ => by simp [Here.entryAt, Field.entry, MoulinMajority.pack]) .nil
  have hc' : ChannelIs role false 0 s.ch (firstSent X H ts (bytes m.val)) := hc.sending ..
  refine spec_bind (hc'.send_spec fl (fun _ => sized_of_values (by rw [fs]; simp)) hm') ?_
  rintro ⟨v, ch⟩ ⟨ev, rfl⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  refine (spec_ok _).2 ⟨fun ts' a' => ?_, fun u => absurd a (u _)⟩
  obtain rfl : ts = ts' := Admits.unique a a' h (by omega)
  exact ⟨_, v, rfl, ev, hb', ⟨hc'.fields .., ⟨hm', by rw [fs]; simp⟩, fl, eu⟩, fun _ => back_of_quiet X rfl, ask, ph,
    .one hl rfl rfl⟩
/-- The report on a sharing. -/
def reportOf (X : Tables) (y view : Bytes) (key : KeyInfo) (old : Bytes) : Bytes :=
  encode [List.ofFn (X.hashOf "cohort" [y]), view, List.ofFn key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t)), text "moulin-m-1", old]
theorem report_spec (hG : Laid G) (hw : System.Platform.numBits = 64) {on : committee.Shared} {view key y} (h : SharedIs (G := G) X on view key y) (old : Slice U8) (hl : old.val.length < 2 ^ 60) :
    key_file.report (X := X.ext) on old ⦃ r => bytes r.val = reportOf X y view key (bytes old.val) ⦄ := by
  have := usize_big
  have mx : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
  unfold key_file.report
  simp only [fips.PublicKey.impl.matrix, fips.Matrix.impl.rho, fips.PublicKey.impl.t, committee.Committee.impl.form, Std.lift, bind_tc_ok, secret_deref]
  refine spec_bind (Bits.write_q (n := 6 * 256) (below_holdsQ.1 (by simpa using h.2.2.2.1)) (by omega)) fun v hv => ?_
  refine spec_bind ((h.2.1.indexed hG).hash_spec X) fun d hd => ?_
  have e : parts (Array.to_slice (Array.make 6#usize [Array.to_slice d, Array.to_slice on.name, Array.to_slice on.key.matrix.rho, v.deref, on.committee.form.version.deref, old])).val =
      [List.ofFn (X.hashOf "cohort" [y]), view, List.ofFn key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t)), text "moulin-m-1", bytes old.val] := by
    have er : bytes on.key.matrix.rho.val = List.ofFn key.rho := by rw [← h.2.2.1.1]; exact (ofFn_fixed 32 _ (by simp)).symm
    rw [← er]; simp [parts, Array.make, hd, hv, h.1, h.2.1.2.2.2.1.2.2.2.1, bytes_arr64]
  have lv : view.length = 64 := by rw [← h.1]; simp
  have lp : (MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t))).length = 4416 := by rw [Byte.pack_length]; rfl
  have lt : (text "moulin-m-1").length = 10 := rfl
  refine spec_bind (encode_spec' _ (by
    rw [e]; simp only [Code.short_cons, lv, lp, lt, List.length_ofFn, bytes_length]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, Code.short_nil⟩) (by
    rw [e]; simp only [Code.roomOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lv, lp, lt, List.length_ofFn, bytes_length]; omega)) fun w ew => ?_
  refine spec_mono (to_vec_spec _) fun r er => ?_
  rw [er, Gate.deref_val, ew, e, reportOf]
theorem message_spec (y : Slice U8) : key_file.message (X := X.ext) y ⦃ r => bytes r.val = 255 :: List.ofFn (X.hashOf "holds" [bytes y.val]) ⦄ := by
  have := usize_big
  have a : Labels key_file.HOLDS "holds" := by unfold key_file.HOLDS; exact names_toStr _ _
  unfold key_file.message
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun v hv => spec_bind (X.hash_spec a _) fun d hd => spec_mono (extend_spec _ _ (by simp [hv]; omega)) fun r e => ?_
  rw [e, bytes_append, hv, hd]; simp [parts, Array.make, bytes_arr64]; rfl
/-- On the share of the batch, the call starts a phase on the string of the report as a request would. -/
theorem file_sign (hG : Laid G) (h : ReadyAs .live pub b H keep p) {share : committee.Share} {y x} (hs : ShareIs X share H.l.party p.key y x)
    (keys : ∀ i ∈ H.l.task.parties, i ≠ H.l.party → H.keys i = x.keys (G.point i)) (mine : H.keys H.l.party = []) (zero : x.keys (G.point H.l.party) = List.replicate 64 0)
    (old request : Slice U8) (ho : old.val.length < 2 ^ 60) (hr : request.val.length < 2 ^ 60) :
    key_file.sign (X := X.ext) b share old request ⦃ Starts X .live pub b H keep p (bytes request.val) (255 :: List.ofFn (X.hashOf "holds" [reportOf X y x.view p.key (bytes old.val)])) ⦄ := by
  have hg : GroupIs b.ch.group H.l.task := h.ch.group
  have T := hg.sound
  obtain ⟨S, K, et⟩ := h.task
  have cm : H.l.task.committee = p.key.committee := by rw [et]; rfl
  have rc : H.l.task.receivers = ∅ := by rw [et]; rfl
  have lr := h.toLoaded.rid_length
  unfold key_file.sign
  rw [hs.shared.2.1.own, bind_tc_ok, if_pos rfl]
  simp only [LawfulMonad.bind_assoc, bind_tc_ok]
  refine spec_bind ((hs.shared.2.1.indexed hG).admits_spec _) fun a ha => ?_
  have e : nats b.ch.group.old.deref.val = _ := (congrArg nats (deref_val _)).trans hg.old
  obtain rfl : a = true := ha.2 ⟨e ▸ sorted_points hG.ok T.task.1, by
    have l := congrArg List.length e; rw [nats_length, List.length_map, Task.partyList, Finset.length_sort] at l; exact l ▸ cm ▸ T.task.2.2.1, e ▸ cm ▸ hG.points_le T.task.1⟩
  simp only [uncurry_apply_pair, req_true, try_ok, bind_tc_ok, secret_deref]
  refine spec_bind (report_spec hG T.wide hs.shared old ho) fun v ev => spec_bind (message_spec (X := X) _) fun m em => ?_
  rw [Gate.deref_val, ev] at em
  rw [← em, ← Gate.deref_val m]
  have lm : m.deref.val.length < 2 ^ 60 := by rw [← bytes_length, Gate.deref_val, em]; simp
  refine spec_bind (placed_spec X hG hs hg cm) fun ks hk => spec_bind (same_spec ..) fun c hc => ?_
  replace hk := hk (fun i => x.keys (G.point i)) (fun _ _ => rfl) (by simp [rc])
  have sized (n) : x.keys n ≠ [] := fun u => by have := hs.sized n; rw [u] at this; cases this
  obtain ⟨k₁, k₂⟩ := (if_pos rfl).mp h.ch.keys
  obtain rfl : c = true := hc.2 (by
    rw [Gate.deref_val, Gate.deref_val, Key.flat_blocks 64 (partyList H.l.task).length (bytes (show alloc.vec.Vec U8 from ks).val) (by rw [bytes_length]; exact (hk H.l.party).1),
      Key.flat_blocks 64 (partyList H.l.task).length (bytes (show alloc.vec.Vec U8 from b.ch.pair_keys).val) (by rw [bytes_length]; exact k₁)]
    refine List.flatMap_congr fun n hn => ?_
    have lt := List.mem_range.1 hn
    have mj := List.getElem_mem lt
    rw [← T.placeOf_at lt]
    generalize (partyList H.l.task)[n] = j at mj
    have mp : j ∈ H.l.task.parties := (mem_partiesOf.1 mj).resolve_right (by simp [rc])
    obtain ⟨o, -, no⟩ := Finset.exists_mem_ne (s := H.l.task.parties) (by
      have := ((hG.ok.2 _).2.2.resolve_left fun u => by have := T.task.1 mp; rw [u] at this; simp at this).1
      have := T.task.2.2.1
      omega) j
    rw [(hk o).2 j mj no.symm (sized _)]
    by_cases u : j = H.l.party
    · rw [u]; exact zero.trans (h.ch.own rfl mine).symm
    · exact ((k₂ j mj u (by show H.keys j ≠ []; rw [keys j mp u]; exact sized _)).trans (keys j mp u)).symm)
  simp only [req_true, try_ok, bind_tc_ok]
  have short {z : Bytes} (u : encode [H.l.sid, z, bytes m.deref.val] = bytes request.val) : Code.ShortParts [H.l.sid, z, bytes m.deref.val] :=
    Code.short_of_length (by rw [u, bytes_length]; omega)
  refine spec_bind (spans_spec request 3#usize) fun o ho => ?_
  cases o with
  | none => exact (spec_ok _).2 ⟨fun ts a => absurd a.1.symm (ho _ (short a.1.symm) rfl), fun _ => rfl⟩
  | some l =>
  obtain ⟨q, h1, h2, h3, h4⟩ := ho
  refine Code.vec_part_bind h1 1#usize (by rw [show q.length = 3 from h3]; decide) fun nb es => ?_
  have ln : nb.val.length < 2 ^ 60 := by
    obtain ⟨a1, a2, a3⟩ := h1.get 1 (by rw [h1.length, show q.length = 3 from h3]; decide)
    rw [← bytes_length, es]
    show (q.getD 1 []).length < _
    rw [← a3, Code.between_length a2]; rw [bytes_length] at a2; omega
  have of_admits {ts} (a : Admits H p (bytes request.val) (bytes m.deref.val) ts) : nb.val ≠ [] ∧ ts = nats nb.val.tail := by
    have u : bytes nb.val = counted ts := by rw [es, Code.encode_inj h2 (short a.1.symm) (h4.trans a.1)]; rfl
    refine ⟨fun w => (by rw [w] at u; cases u), ?_⟩
    rw [← counted_back ts (a.asked h).low, ← u]; simp [bytes, nats, List.map_tail, Function.comp_def]
  refine spec_bind (core.slice.Slice.is_empty_spec nb) fun z hz => ?_
  refine spec_bind (Pₘ := fun c : Bool => c = true ↔ nb.val ≠ [] ∧ encode [H.l.sid, counted (nats nb.val.tail), bytes m.deref.val] = bytes request.val) ?_ fun c hc => ?_
  · split <;> rename_i u
    · exact (spec_ok _).2 ⟨nofun, fun a => absurd (by simpa [hz] using u) a.1⟩
    · have u' : nb.val ≠ [] := by simpa [hz] using u
      have : 0 < nb.val.length := List.length_pos_iff.2 u'
      step as ⟨s, es'⟩
      replace es' : s.val = nb.val.tail := by rw [es']; simp
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (request_spec h.toLoaded s m.deref lm (by rw [es']; simp; omega) (by simp [Std.Array.empty])) fun w ew => ?_
      rw [es'] at ew
      unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
      rw [← ew, bytes_inj]
      split <;> rename_i r
      · rw [core.cmp.listEq_lawful _ fun _ _ => rfl]; simp [u']
      · exact (spec_ok _).2 ⟨nofun, fun a => absurd (congrArg _ a.2) r⟩
  cases c
  · simp only [req_false, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun ts a => absurd (hc.2 ⟨(of_admits a).1, (of_admits a).2 ▸ a.1.symm⟩) nofun, fun _ => rfl⟩
  obtain ⟨ne, enc⟩ := hc.1 rfl
  have : 0 < nb.val.length := List.length_pos_iff.2 ne
  simp only [req_true, try_ok, bind_tc_ok]
  step as ⟨s, es'⟩
  replace es' : s.val = nb.val.tail := by rw [es']; simp
  exact file_start h s m.deref (by rw [es']; simp; omega) (by rw [bytes_length]; exact hr) (es' ▸ enc.symm) fun ts a => es' ▸ (of_admits a).2
end Refine.Moulin.Sign
