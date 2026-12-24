import Refine.FrazilRobust.Statement.Case
import Refine.FrazilRobust.Proof.Rebuild.Nonces
import Refine.FrazilRobust.Proof.Commit
import Refine.FrazilRobust.Proof.Audit
import Refine.FrazilRobust.Proof.Story
/-! # Calls that holders and shadows share -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open Refine.Frazil.Sources (window window_read)
variable {σ : Type}

/-- The code gives the refusal or the state that the script gives. -/
def Took (y : Res Unit × σ) (r : Except Abort σ) : Prop := Matches (fun _ x => y.2 = x) y.1 r
theorem took (x : Result (Res Unit × σ)) : Tracks x Took (changed x) :=
  .tail (.changed (fun _ e => .pure (e ▸ (spec_ok _).2 rfl)) fun _ _ e => e ▸ (spec_ok _).2 rfl)
theorem into_vec_val {T : Type} (x : T) (h) : alloc.slice.Slice.into_vec (Array.make 1#usize [x] h).to_slice = vec [x] :=
  toVec_of (l := [x]) (by simp [alloc.slice.Slice.into_vec])
theorem word_one : word 1 = 1#usize := (word_of (by simp)).symm
theorem audit_rows_took (sheet : Sheet) (x : audit.Sums) {y} (h : IsTotals x y) :
    Tracks (case.audit_rows sheet x) Took ((auditRows y.first y.second y.mu y.keys).foldlM Entry.on sheet) := by
  obtain ⟨rfl, h⟩ := h
  simp only [case.audit_rows, auditRows, totalsIn, List.foldlM_cons, List.foldlM_nil, Entry.on, wordsOf_nats, sliceOf, ← word_of (x := 17#usize) (n := 17) (by simp), ← word_of Values.sums_val,
    word_one, dataF, dataK, List.map_singleton, asK_elK, asF_of (a := x.mu) ⟨h, rfl⟩, lift, bind_tc_ok, into_vec_val, bind_pure,
    SeedEngine.Proof.Gr.aget x.x 0#usize (by simp), SeedEngine.Proof.Gr.aget x.x 1#usize (by simp)]
  iterate 3
    refine .both (took _) (fun ⟨_, _⟩ _ h => ?_) fun ⟨_, _⟩ _ h => by cases matches_err' h; simp [Took]
    obtain ⟨_, rfl, rfl⟩ := matches_ok' h
    simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
  exact took _
theorem both_tracks (sheet : Sheet) (a b c d e f : Data) (wide : Bool) :
    Tracks (case.both sheet (a, b, c) (d, e, f) wide) (Matches (· = ·)) ((Entry.row .K a b c :: if wide then [.row .Large6 d e f] else []).foldlM Entry.on sheet) := by
  simp only [case.both, List.foldlM_cons, Entry.on]
  refine .changed (fun _ e => ?_) fun _ _ e => by simp [e]
  cases wide
  · exact .pure (by simp [e])
  · simp only [e, bind_tc_ok, uncurry_apply_pair, branch_ok, if_true, List.foldlM_cons, List.foldlM_nil, Entry.on]
    exact .changed (fun _ e => .pure (by simp [e])) fun _ _ e => by simp [e]
theorem value_row_took (sheet : Sheet) (G : Plan) (ring) (x : Option Data) : Tracks (case.value_row sheet G ring x) Took (valueRow G ring x sheet) := by
  rcases x with _ | x
  · exact .clear (fun _ e => by cases e) fun _ e => by cases e; exact (spec_ok _).2 rfl
  refine .clear (fun y e => ?_) fun _ e => by cases e
  cases e
  cases ring <;> simp only [case.value_row, Entry.on, word_one] <;> try exact took _
  refine .ask fun ⟨a, rings⟩ e => ?_
  simp only [case.lowered, e, bind_tc_ok, uncurry_apply_pair, core.slice.Slice.last, deref_val]
  rcases rings.val.getLast? with _ | r
  · exact took _
  cases r <;> try exact took _
  refine .ask fun held e => ?_
  simp only [e, bind_tc_ok, word_self]
  refine .step (wide_data x) fun s hs => ?_
  rw [sliceOf_words (s := s) (by rw [hs]; cases x <;> rfl)]
  exact took _
theorem basic_row_took [Ext] (sheet : Sheet) (k) (s : items.Source) (G : Plan) (last : Digest) (row) (x : Option Data) :
    Tracks (case.basic_row sheet k (s, G, last) row x) Took (basicRow k s G last row x sheet) := by
  refine .ask fun ⟨a, rings⟩ e => ?_
  simp only [case.basic_row, e, bind_tc_ok, preparers_eq, uncurry_apply_pair]
  cases row
  · rw [sliceOf_list (s := (Array.make 1#usize [seed_engine.program.Ring.K]).to_slice) (by simp)]
    simp only [lift, bind_tc_ok]
    exact took _
  · exact took _
  · refine .ask fun o e => ?_
    simp only [seed_engine.firm.lanes.Wire.number, bind_tc_ok, e]
    rcases o with _ | ⟨w, r, o⟩
    · exact .clear (fun _ e => by cases e) fun _ e => by cases e; exact (spec_ok _).2 rfl
    · exact .clear (fun _ e => by cases e; exact value_row_took _ _ _ _) fun _ e => by cases e
  · exact value_row_took _ _ _ _
theorem weight_spec (W : Words64) {t : Terms} (h : Valid t) (S : U32) (j slot : Usize) (hS : S.val < 2 ^ t.n.val) (hj : j.val < t.n.val) (hs : slot.val < t.slots.val) :
    case.weight t S j slot ⦃ r => elK r = weight (pointE (degreeOf t)) (slotE t slot.val) S.val j.val ⦄ := by
  obtain ⟨e, e1, he⟩ := spec_imp_exists (SeedEngine.Proof.small_spec t h)
  have := h.2.2.1
  simp only [case.weight, e1, bind_tc_ok]
  refine spec_bind (((SeedEngine.Proof.onTerms W t).2.1 h).2.2.2.1 slot hs) fun a ha => ?_
  refine spec_bind ((((SeedEngine.Proof.inE_holds.2 e _ he).2.1 a _ ha).2.2.2.2.1 t.n.val S j ?_ hS hj (by omega)).2.1) fun b hb =>
    SeedEngine.Proof.embedK_spec e b he hb
  obtain ⟨-, -, h3, -, h5, -⟩ := h
  unfold degreeOf degree
  split_ifs <;> omega
theorem beside_spec (b : Slice U8) : case.beside b ⦃ r => bytes r.val = besideOf (bytes b.val) ⦄ := by
  simp only [case.beside, lift, bind_tc_ok]
  refine spec_mono (SeedEngine.Proof.digest_spec _ _ ⟨by decide, by decide⟩) fun r h => ?_
  rw [h, besideOf]; simp [joined, parts]
theorem keys_length {p : Profile} {a : Site} (h : a.Fits p) (hp : Robust p) : a.keys.length = p.t.val * (p.t.val + 1) / 2 := by
  have e : (rising a.members).length = p.t.val := h.panels.2.1.trans hp.panels.2.2
  have := Values.pairs_length (n := p.t.val) (e ▸ rising_le _)
  rw [Site.keys, List.length_append, List.length_map, List.length_map, Values.self_map (rising a.members), Values.pairs_map, List.length_map, List.length_map,
    List.length_range, e, this]
  rcases p.t.val with _ | n
  · rfl
  · rw [Nat.add_sub_cancel, show (n + 1) * (n + 1 + 1) = (n + 1) * n + 2 * (n + 1) by ring, Nat.add_mul_div_left _ _ two_pos, add_comm]
theorem keys_of_spec (W : Words64) {g : Group} (hp : Robust g.profile) {s} (hs : IsSource g s) (set : Slice Usize) (hl : set.val.length ≤ 128)
    (hy : ∀ y ∈ set.val, y.val < 128) : case.keys_of g s set ⦃ r => r.val.map wish = keysOf g.profile s (nats set.val) ∧
      r.val.length = g.profile.t.val * (g.profile.t.val + 1) / 2 * set.val.length ⦄ := by
  have := huge W
  have t := hp.numbers
  have b : g.profile.t.val * (g.profile.t.val + 1) / 2 ≤ 17 * 18 := (Nat.div_le_self ..).trans (Nat.mul_le_mul (by omega) (by omega))
  unfold case.keys_of case.keys_of_loop
  refine spec_mono (cat_loop (fun (o : alloc.vec.Vec frazil.sources.Want) => o.val.map wish) _ (fun i => (siteOf g.profile s (nats set.val)[i]!).keys)
    (fun i o => o.val.length = g.profile.t.val * (g.profile.t.val + 1) / 2 * i) _ _ (by simp) ?_ ?_) fun r ⟨e, l⟩ => ⟨?_, by simpa using l⟩
  · rintro i it it' o hi e - lo
    have hi : i.val < set.val.length := by simpa using hi
    obtain ⟨a1, a2⟩ := (sites_holds W g hp).1 s _ hs (hy _ (List.getElem_mem hi))
    simp only [case.keys_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat set i hi, nats_at hi]
    refine spec_bind a1 fun a ha => spec_bind ((sites_holds W g hp).2 a (ha ▸ a2)).1 fun v hv => ?_
    have lv : v.val.length = g.profile.t.val * (g.profile.t.val + 1) / 2 := by rw [← keys_length a2 hp, ← ha, ← hv, List.length_map]
    have := Nat.mul_le_mul b (hi.le.trans hl)
    exact spec_bind (extend_spec' _ (fun _ => rfl) o v.deref (by simp; omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, by simp [ho, hv, ha], by simp [ho, lo, lv, mul_add]⟩
  · intro it it' o e
    simp [case.keys_of_loop.body, e]
  · rw [e, keysOf, List.flatMap_def, List.flatMap_def, ← map_range (nats set.val) _ _ fun i hi => by rw [← getElem!_pos _ i hi]]
    simp

/-! ## Planes for the run for u -/
theorem range_mul {α : Type} (m n : ℕ) (f : ℕ → ℕ → List α) :
    (List.range (m * n)).flatMap (fun k => f (k / n) (k % n)) = (List.range m).flatMap fun c => (List.range n).flatMap (f c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    exact congrArg _ (List.flatMap_congr fun a ha => by
      have := List.mem_range.1 ha
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this, add_zero])
/-- A loop that writes one run of len words in each turn. -/
theorem runs_loop (len : ℕ) (n : Usize) (g : ℕ → List ℕ) (hg : ∀ k < n.val, (g k).length = len) (out : alloc.vec.Vec U64) (ho : out.val.length = len * n.val) {body}
    (hs : ∀ (k : Usize) it it' (x : alloc.vec.Vec U64), k.val < n.val → nextOf it = ok (some k, it') → x.val.length = len * n.val → body (it, x) ⦃ r =>
      ∃ y, r = cont (it', y) ∧ y.val.length = x.val.length ∧ ∀ j, (y.val[j]!).val = if len * k.val ≤ j ∧ j < len * k.val + len then (g k.val)[j - len * k.val]! else (x.val[j]!).val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => nats r.val = (List.range n.val).flatMap g ⦄ := by
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => x.val.length = len * n.val ∧ (nats x.val).take (len * k) = (List.range k).flatMap g) _ _ _ _ (by simp)
    ⟨ho, by simp⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have up : len * k.val + len ≤ len * n.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
    refine spec_mono (hs k it it' x hk e h1) ?_
    rintro _ ⟨y, rfl, l, p⟩
    refine ⟨_, rfl, l.trans h1, ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← h2]
    refine List.ext_getElem (by simp only [List.length_take, List.length_append, nats_length, l, h1, hg _ hk, mul_add]; omega) fun j a b => ?_
    have a : j < len * k.val + len := (List.length_take_le ..).trans_lt' a
    rw [List.getElem_take, ← getElem!_pos (nats y.val) j (by simp; omega), nats_get, p, List.getElem_append]
    split
    · rw [dif_neg (by simp; omega), getElem!_pos _ _ (by rw [hg _ hk]; omega)]
      simp only [List.length_take, nats_length, h1, Nat.min_eq_left (show len * k.val ≤ len * n.val by omega)]
    · rw [dif_pos (by simp; omega), List.getElem_take, ← nats_get, getElem!_pos (nats x.val) j (by simp; omega)]
  · rintro it it' x e ⟨h1, h2⟩
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h1])] at h2⟩
theorem planes_spec (W : Words64) (x : Slice (zeroize.Zeroizing (alloc.vec.Vec U64))) (κ slot m count : Usize) (f : ℕ → List ℕ) (hm : m.val ≤ 8) (hc : count.val ≤ 128)
    (hx : ∀ a < count.val, ∃ z ∈ x.val[κ.val * a + slot.val]?, nats z.val.val = f (κ.val * a + slot.val) ∧ z.val.val.length = m.val * 2816) :
    case.planes x (κ, slot) m count ⦃ r => nats r.val = laid κ.val slot.val m.val count.val 2816 f ⦄ := by
  have := huge W
  have := x.property
  have B := BOTH_val
  have : m.val * count.val ≤ 8 * 128 := Nat.mul_le_mul hm hc
  have : m.val * 2816 * count.val = 2816 * (m.val * count.val) := by ring
  simp only [case.planes, case.planes_loop]
  step as ⟨a, ha⟩
  rw [B] at ha
  refine spec_bind (Usize.mul_spec (x := a) (y := count) (by rw [ha]; scalar_tac)) fun b hb => spec_bind (zeros_spec _ _ rfl b) fun o ho => ?_
  step as ⟨n, hn⟩
  rw [laid, ← range_mul, ← hn]
  have near (k : ℕ) (h : k < n.val) : k % count.val < count.val ∧ k / count.val < m.val :=
    ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero fun c => by simp [hn, c] at h), Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hn])⟩
  refine runs_loop 2816 n _ (fun k h => ?_) o (by rw [ho, List.length_replicate, hb, ha, hn]; omega) ?_ ?_
  · obtain ⟨z, -, e, l⟩ := hx _ (near k h).1
    have := (near k h).2
    rw [← e, List.length_take, List.length_drop, nats_length, l]; omega
  · intro k it it' y hk e ly
    obtain ⟨p, q⟩ := near _ hk
    simp only [case.planes_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_mut, alloc.vec.Vec.index, bind_assoc_eq, pure,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, hi⟩
    rw [← hi] at p ⊢
    obtain ⟨z, e1, e2, l⟩ := hx _ p
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e1
    step as ⟨i1, h1⟩
    step as ⟨u, hu⟩
    step as ⟨c, hc⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    rw [B] at h2 h4
    refine spec_bind (window y.slice i2 i4 2816 (by omega) (by show _ ≤ y.val.length; omega)) fun ⟨s, back⟩ ⟨s1, _, s3⟩ => ?_
    simp only [uncurry_apply_pair, bind_tc_ok, sat x u (by omega), hu, h1]
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    rw [B] at h5 h7
    refine spec_bind (window_read _ i5 i7 2816 (by omega) (by show _ ≤ (x.val[κ.val * i.val + slot.val]).val.val.length; omega)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨s', hs⟩
    obtain ⟨b1, b2⟩ := s3 t t1
    refine ⟨_, rfl, hs ▸ b1, fun j => ?_⟩
    rw [hs]
    show ((back t).val[j]!).val = _
    rw [b2, h2]
    split
    · rw [t2 _ (by omega), List.getElem!_take_of_lt _ _ _ (by omega), List.getElem!_drop, ← e2, nats_get, h5, hc]; rfl
    · rfl
  · intro it it' y e
    simp [case.planes_loop.body, e]
theorem steady [Ext] : Steady := fun M w x M' e => by
  unfold Mirror.give_wide at e
  iterate 6 obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨⟨_, _⟩, -, e⟩ := ok_of_bind e
  rw [← ok_inj e]

end Refine.FrazilRobust.Proof.Parts
