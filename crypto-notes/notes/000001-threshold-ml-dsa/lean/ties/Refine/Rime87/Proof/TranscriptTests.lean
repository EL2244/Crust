import Refine.Rime87.Proof.Transcript
/-! # transcript.rs: entries, and the checks of rounds 1 and 2 -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Keygen
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Mldsa87.Encoding
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

/-- The list holds the entries es, which have the lengths of their parties. -/
def AreListed (l : List transcript.Listed) (es : Party (G φ κ) → Entry (G φ κ)) : Prop :=
  l.map (bytes ·.entry.val) = (parties _).map (fun j => eb (es j)) ∧ ∀ j, Shaped j (es j)
def AreSigned (l : List transcript.Listed) (s : Party (G φ κ) → B 4627) : Prop :=
  l.map (bytes ·.sig.val) = (parties _).map fun j => (s j).bytes
/-- The closed round k has the entries es. -/
def Holds (t : transcript.Transcript) (k : ℕ) (es : Party (G φ κ) → Entry (G φ κ)) : Prop :=
  ∃ l, t.entries.val[k - 1]? = some l ∧ AreListed l.val es
theorem map_get {α ι β : Type} {l : List α} {L : List ι} {f : α → β} {g : ι → β} (h : l.map f = L.map g) {k : ℕ} (hk : k < l.length)
    (hk' : k < L.length) : f l[k] = g L[k] := by
  have := congrArg (·[k]?) h
  simpa [hk, hk'] using this
theorem AreListed.length {l} {es : Party (G φ κ) → Entry (G φ κ)} (h : AreListed l es) : l.length = ρ.n := by
  simpa using congrArg List.length h.1
theorem party_get (j : Party (G φ κ)) (h : j.val < (parties (G φ κ)).length) : (parties (G φ κ))[j.val] = j := Fin.ext (rising_parties _ h)
theorem AreListed.get {l} {es : Party (G φ κ) → Entry (G φ κ)} (h : AreListed l es) {k : ℕ} (hk : k < l.length)
    (hk' : k < (parties (G φ κ)).length) : bytes l[k].entry.val = eb (es (parties _)[k]) := map_get h.1 hk hk'
theorem party_at (a : Usize) (b : U16) (hk : a.val < (parties (G φ κ)).length) (hb : b.val = a.val + 1) :
    IsParty b (parties (G φ κ))[a.val] := by rw [IsParty, rising_parties _ hk, hb]
theorem entry_small {row : params.Row} (hr : IsRow row ρ) {j : Party (G φ κ)} {e} (h : Shaped j e) : (eb e).length ≤ 2 ^ 18 := by
  have := listedLen_le hr (roundNo e) j
  rw [entry_length h]; unfold listedLen at this; omega

theorem entry_spec {t : transcript.Transcript} {k : Usize} {es : Party (G φ κ) → Entry (G φ κ)} (h : Holds t k.val es) (hk : 1 ≤ k.val)
    {a : U16} {j : Party (G φ κ)} (ha : IsParty a j) : transcript.Transcript.entry t k a ⦃ s => bytes s.val = eb (es j) ⦄ := by
  unfold transcript.Transcript.entry
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  have ha' : a.val = j.val + 1 := ha
  have hl := h2.length
  have : j.val < ρ.n := j.2
  step as ⟨x, hx⟩
  step as ⟨v, hv⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  obtain rfl : v = t.entries.val[k.val - 1] := by simp [hv, hx]
  step as ⟨w, hw⟩
  have e : z.val = j.val := by omega
  have := h2.get (k := j.val) (by omega) (by simp)
  rw [party_get] at this
  simp [hw, e, this]
theorem view_spec {t : transcript.Transcript} {v : Dig} (h : (t.views.val.map dig).getLast? = some v) :
    transcript.Transcript.view t ⦃ r => dig r = v ⦄ := by
  unfold transcript.Transcript.view
  rw [List.getLast?_eq_getElem?, List.getElem?_map, List.length_map] at h
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  simp [hz, hy]
theorem views_spec {t : transcript.Transcript} {v : Dig} (k : Usize) (h : (t.views.val.map dig)[k.val]? = some v) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 64#usize)) t.views k ⦃ r => dig r = v ⦄ := by
  rw [List.getElem?_map] at h
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  step as ⟨z, hz⟩
  rw [hz]
theorem digs_get (l : List Dig) {k : ℕ} (hk : k < l.length) : ((digs l).drop (64 * k)).take 64 = l[k].bytes := by
  rw [digs, drop_flatMap, List.drop_eq_getElem_cons hk, List.flatMap_cons, List.take_left' (by simp)]
theorem two_take (m : SecondEntry (G φ κ)) : (eb (.two m)).take 1568 = B.bytes (n := 1568) m.ek := by
  have : ∀ (x : B 1568) (y : Bytes), (x.bytes ++ y).take 1568 = x.bytes := fun x y => List.take_left' (length_B x)
  simp only [entryBytes, this]
theorem same_dig {x : List U8} {y : Array U8 64#usize} {d e : Dig} (hx : bytes x = d.bytes) (hy : dig y = e) :
    x = y.to_slice.val ↔ d = e := by
  rw [← Rust.bytes_inj, hx, dig_slice, hy, inj_B]
theorem deal_of {e : FirstEntry} {i j : Party (G φ κ)} (h : Shaped i (.one e)) (hij : i < j) :
    ∃ hk : j.val - i.val - 1 < e.deals.length, e.deal i j = some e.deals[j.val - i.val - 1] := by
  have : j.val - i.val - 1 < e.deals.length := by
    rw [show e.deals.length = _ from h, ← above_idxOf i j hij]; exact List.idxOf_lt_length_of_mem ((mem_above ..).2 hij)
  exact ⟨this, by rw [FirstEntry.deal, above_idxOf i j hij, List.getElem?_eq_getElem this]⟩
theorem listed_deal_spec {row : params.Row} (hr : IsRow row ρ) (x : Slice U8) {e : FirstEntry} {a b : U16} {i j : Party (G φ κ)}
    (ha : IsParty a i) (hb : IsParty b j) (hij : i < j) (hs : Shaped i (.one e)) (h : bytes x.val = eb (φ := φ) (κ := κ) (.one e)) :
    transcript.listed_deal row x a b ⦃ s => ∃ d ∈ e.deal i j, bytes s.val = d.bytes ⦄ := by
  unfold transcript.listed_deal
  obtain ⟨hk, hd⟩ := deal_of hs hij
  have ha' : a.val = i.val + 1 := ha
  have hb' : b.val = j.val + 1 := hb
  have hij' : i.val < j.val := hij
  have hl := length_of h
  have := usize_big
  have := entry_small hr hs
  simp only [entryBytes, List.length_append, length_B, digs_length] at hl this
  refine spec_bind (coin_len_row hr) fun c hc => ?_
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨x4, h4⟩
  step as ⟨x5, h5⟩
  step as ⟨x6, h6⟩
  step as ⟨x7, h7⟩
  have : x7.val ≤ x.length := by show _ ≤ x.val.length; omega
  step as ⟨s, hs1, hs2⟩
  refine ⟨_, hd, ?_⟩
  have e6 : x6.val = 96 + 64 * (j.val - i.val - 1) := by omega
  rw [hs1, List.slice, bytes_take, bytes_drop, h, h7, e6, ← digs_get _ hk, Nat.add_sub_cancel_left, ← List.drop_drop]
  exact congrArg (fun y => (List.drop _ y).take 64) (List.drop_left' (by simp))

variable (hX : Computes φ O) {t : transcript.Transcript} (hd : IsDesc O t.d p)
include hX hd
theorem opens_deal_spec {e₁ : Party (G φ κ) → FirstEntry} (h1 : Holds t 1 fun j => .one (e₁ j)) {a b : U16} {i j : Party (G φ κ)}
    (ha : IsParty a i) (hb : IsParty b j) (hij : i < j) (x : Slice U8) {l : List Key} (h : bytes x.val = flat l) (hl : l.length ≤ 100) :
    transcript.Transcript.opens_deal t a b x ⦃ r => r = true ↔ (e₁ i).deal i j = some (hk O (.dealDigest (pid O p) i j l)) ⦄ := by
  unfold transcript.Transcript.opens_deal
  obtain ⟨_, -, -, hs⟩ := id h1
  refine spec_bind (entry_spec (k := 1#usize) h1 (by simp) ha) fun s hs' => ?_
  refine spec_bind (listed_deal_spec hd.row s ha hb hij (hs i) hs') fun s1 ⟨d, hd1, hd2⟩ => ?_
  refine spec_bind (deal_digest_spec hX hd ha hb x h hl) fun y hy => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (same_spec _ _) fun r hr => ?_
  rw [hr, decide_eq_true_eq, same_dig hd2 hy, show (e₁ i).deal i j = some d from hd1, Option.some.injEq]
theorem empty_deal_spec {e : FirstEntry} {a b : U16} {i j : Party (G φ κ)} (ha : IsParty a i) (hb : IsParty b j) (hij : i < j)
    (x : Slice U8) (hs : Shaped i (.one e)) (h : bytes x.val = eb (φ := φ) (κ := κ) (.one e)) :
    transcript.Transcript.empty_deal t a b x ⦃ r => r = true ↔ (sent i j = [] → e.deal i j = some (hk O (.dealDigest (pid O p) i j []))) ⦄ := by
  unfold transcript.Transcript.empty_deal
  refine spec_bind (sent_row hd.row ha hb) fun v hv => ?_
  have hl := hv.length
  step as ⟨c, hc⟩
  split_ifs with c1
  · have e0 : sent i j = [] := List.eq_nil_of_length_eq_zero (by rw [← hl]; simpa [c1] using hc.symm)
    refine spec_bind (listed_deal_spec hd.row x ha hb hij hs h) fun s1 ⟨d, hd1, hd2⟩ => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (deal_digest_spec hX hd ha hb _ (l := []) (by simp [flat, Std.Array.empty]) (by simp)) fun y hy => ?_
    refine spec_mono (same_spec _ _) fun r hr => ?_
    rw [hr, decide_eq_true_eq, same_dig hd2 hy, show e.deal i j = some d from hd1, Option.some.injEq]; simp [e0]
  · refine (spec_ok _).2 (iff_of_true rfl fun e0 => absurd ?_ c1)
    rw [e0] at hl; simp [hc, List.eq_nil_of_length_eq_zero hl]
theorem empty_deals_spec {e : FirstEntry} {a : U16} {i : Party (G φ κ)} (ha : IsParty a i) (n : U16) (hn : n.val = ρ.n + 1)
    (x : Slice U8) (hs : Shaped i (.one e)) (h : bytes x.val = eb (φ := φ) (κ := κ) (.one e)) :
    transcript.Transcript.empty_deals t a n x ⦃ r => r = true ↔
      ∀ j ∈ above i, sent i j = [] → e.deal i j = some (hk O (.dealDigest (pid O p) i j [])) ⦄ := by
  unfold transcript.Transcript.empty_deals transcript.Transcript.empty_deals_loop
  have := small hd.row i i
  have ha' : a.val = i.val + 1 := ha
  step as ⟨c, hc⟩
  refine list_loop steps16 (above i).length _ (fun k (r : Bool) => r = true ↔
    ∀ j ∈ (above i).take k, sent i j = [] → e.deal i j = some (hk O (.dealDigest (pid O p) i j []))) _ _ _ _ (by omega) (by simp) ?_ ?_
  · intro b it it' r k hk e1 e' hr
    unfold transcript.Transcript.empty_deals_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (empty_deal_spec hX hd ha (j := (above i)[k]) (by rw [IsParty, above_val]; omega)
      ((mem_above ..).1 (List.getElem_mem hk)) x hs h) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hr, hy, List.take_succ_eq_append_getElem hk, List.forall_mem_append, List.forall_mem_singleton]
  · intro it it' r e' hr
    unfold transcript.Transcript.empty_deals_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
theorem false_empty_spec (l : Slice transcript.Listed) {e : Party (G φ κ) → FirstEntry} (hl : AreListed l.val fun j => .one (e j))
    (n : U16) (hn : n.val = ρ.n + 1) : transcript.Transcript.false_empty t l n ⦃ r => r.val = leastIn (parties _) fun j =>
      ∃ k ∈ above j, sent j k = [] ∧ (e j).deal j k ≠ some (hk O (.dealDigest (pid O p) j k [])) ⦄ := by
  unfold transcript.Transcript.false_empty transcript.Transcript.false_empty_loop
  have := hd.row.sizes; have h0 := hl.length
  refine first_loop _ _ _ _ ((Slice.len_val _).trans (h0.trans parties_len.symm)) ?_ ?_
  · intro a it it' x hk e'
    unfold transcript.Transcript.false_empty_loop.body
    simp only [e', bind_tc_ok, lift]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    refine spec_bind (empty_deals_spec hX hd (party_at a c hk (by omega)) n hn _ (hl.2 _)
      (by rw [deref_val, hy]; exact hl.get _ hk)) fun z hz => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [rising_parties _ hk]
    exact first_turn hw (hz.trans (by push Not; rfl)) (by omega)
  · intro it it' x e'
    unfold transcript.Transcript.false_empty_loop.body
    simp [e']
theorem signed_spec {v : Dig} (hv : (t.views.val.map dig).getLast? = some v) {a : U16} {j : Party (G φ κ)} (ha : IsParty a j)
    (x : Slice U8) {e : Entry (G φ κ)} (h : bytes x.val = eb e) (hs : Shaped j e) :
    transcript.Transcript.signed t a x ⦃ r => dig r = hk O (.round v t.round.val (number j) (hk O (.entry e))) ⦄ := by
  unfold transcript.Transcript.signed
  simp only [lift, bind_tc_ok]
  have := entry_small hd.row hs
  refine spec_bind (hk_short "round" "rime/keygen/round" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (view_spec hv) fun w hw => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ rfl (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ ha.num (by simp)) fun f hf => ?_
  refine spec_bind (entry_digest_spec hX x h (by omega)) fun y hy => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  rw [hw, hy] at hf
  exact spec_mono (public_frame hX hf.1 _) fun r h => dig_of h
section
variable {vw₁ : Dig} (hv : (t.views.val.map dig).getLast? = some vw₁) (hr : t.round.val = 2) (l : Slice transcript.Listed)
  {e : Party (G φ κ) → SecondEntry (G φ κ) × B 4627} (hl : AreListed l.val fun j => .two (e j).1) (hs : AreSigned l.val fun j => (e j).2)
include hv hr hl hs in
theorem unsigned_spec : transcript.Transcript.unsigned t l ⦃ r => r.val = leastIn (parties _) fun j => ¬ φ.verify (p.keys j) (context "round")
    (B.bytes (n := 64) (hk O (.round vw₁ 2 (number j) (hk O (.entry (.two (e j).1)))))) (e j).2 ⦄ := by
  unfold transcript.Transcript.unsigned transcript.Transcript.unsigned_loop
  have := hd.row.sizes; have h0 := hl.length
  refine first_loop _ _ _ _ ((Slice.len_val _).trans (h0.trans parties_len.symm)) ?_ ?_
  · intro a it it' x hk e'
    unfold transcript.Transcript.unsigned_loop.body transcript.Transcript.is_signed
    simp only [e', bind_tc_ok, lift, LawfulMonad.bind_assoc]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    have hp := party_at (φ := φ) (κ := κ) a c hk (by omega)
    refine spec_bind (key_desc hd hp) fun k hk1 => ?_
    refine spec_bind (signed_spec hX hd hv hp _ (by rw [deref_val, hy]; exact hl.get _ hk) (hl.2 _)) fun m hm => ?_
    refine spec_bind (verify_as hX "round" _ _ _ _ (by decide) (by decide)) fun z hz => ?_
    have h2 : bytes (alloc.vec.Vec.deref y.sig).val = B.bytes (e (parties _)[a.val]).2 := by rw [deref_val, hy]; exact map_get hs _ hk
    rw [fixed_of hk1, fixed_of h2, dig_slice, hm, hr, Slice.length, Slice.length, length_of hk1, length_of h2] at hz
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [rising_parties _ hk]
    exact first_turn hw (hz.trans (by simp)) (by omega)
  · intro it it' x e'
    unfold transcript.Transcript.unsigned_loop.body
    simp [e']
include hl in
theorem invalid_key_spec : transcript.invalid_key l ⦃ r => r.val = leastIn (parties _) fun j => ¬ φ.valid (e j).1.ek ⦄ := by
  unfold transcript.invalid_key transcript.invalid_key_loop
  have := hd.row.sizes; have h0 := hl.length; have := kem_val
  refine first_loop _ _ _ _ ((Slice.len_val _).trans (h0.trans parties_len.symm)) ?_ ?_
  · intro a it it' x hk e'
    unfold transcript.invalid_key_loop.body
    simp only [e', bind_tc_ok, lift]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    have h1 : bytes y.entry.val = _ := hy ▸ hl.get _ hk
    have h2 : y.entry.val.length = 1600 := (length_of h1).trans (entry_length (hl.2 _))
    step as ⟨s, hs1, hs2⟩
    have h3 : bytes s.val = B.bytes (n := 1568) (e (parties _)[a.val]).1.ek := by
      rw [hs1, kem_val, List.slice, List.drop_zero, Nat.sub_zero, bytes_take]
      rw [h1]; exact two_take _
    have h4 : s.length = 1568 := by rw [hs2]; exact kem_val
    have h5 := hX.valid s h4
    refine spec_bind h5 fun z hz => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [rising_parties _ hk]
    exact first_turn hw (by rw [hz, fixed_of h3, not_not]) (by omega)
  · intro it it' x e'
    unfold transcript.invalid_key_loop.body
    simp [e']
theorem coin_part (x : Slice U8) {m : SecondEntry (G φ κ)} (h : bytes x.val = eb (.two m)) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) x { start := params.KEM }
      ⦃ s => bytes s.val = m.coin.bytes ⦄ := by
  have h2 : x.val.length = 1600 := (length_of h).trans (by simp [entryBytes])
  have := kem_val
  step as ⟨s, hs1, hs2⟩
  rw [hs1, kem_val, bytes_drop, h]
  exact List.drop_left' (by simp)
include hl in
theorem false_coin_spec {e₁ : Party (G φ κ) → FirstEntry} (h1 : Holds t 1 fun j => .one (e₁ j)) : transcript.Transcript.false_coin t l
    ⦃ r => r.val = leastIn (parties _) fun j => hk O (.coin (pid O p) j (e j).1.coin) ≠ (e₁ j).coin ⦄ := by
  unfold transcript.Transcript.false_coin transcript.Transcript.false_coin_loop
  have := hd.row.sizes; have h0 := hl.length
  refine first_loop _ _ _ _ ((Slice.len_val _).trans (h0.trans parties_len.symm)) ?_ ?_
  · intro a it it' x hk e'
    unfold transcript.Transcript.false_coin_loop.body transcript.Transcript.opens_coin
    simp only [e', bind_tc_ok, lift, LawfulMonad.bind_assoc]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    have hp := party_at (φ := φ) (κ := κ) a c hk (by omega)
    refine spec_bind (entry_spec (k := 1#usize) h1 (by simp) hp) fun s hs => spec_bind (coin_len_row hd.row) fun n hn => ?_
    have hs' := length_of hs
    simp only [entryBytes, List.length_append, length_B] at hs'
    step as ⟨m, hm⟩
    step as ⟨s1, hs1, hs2⟩
    refine spec_bind (coin_part hX hd _ (by rw [deref_val, hy]; exact hl.get _ hk)) fun s2 hs3 => ?_
    refine spec_bind (coin_digest_spec hX hd hp s2 hs3) fun v hv => spec_bind (same_spec _ _) fun z hz => ?_
    have h3 : bytes s1.val = (e₁ (parties _)[a.val]).coin.bytes := by
      rw [hs1, List.slice, bytes_take, bytes_drop, hs, hm, hn, eb, entryBytes, List.append_assoc]
      exact (congrArg _ (List.drop_left' (by simp))).trans (List.take_left' (by simp))
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [rising_parties _ hk]
    exact first_turn hw (by rw [hz, decide_eq_true_eq, ← Rust.bytes_inj, h3, deref_val, hv, inj_B, not_not]; exact eq_comm) (by omega)
  · intro it it' x e'
    unfold transcript.Transcript.false_coin_loop.body
    simp [e']
include hv hr hl hs in
theorem test_second_spec {e₁ : Party (G φ κ) → FirstEntry} (h1 : Holds t 1 fun j => .one (e₁ j)) :
    transcript.Transcript.test_second t l ⦃ r => (secondBlame O p vw₁ e₁ e).elim (r = .Ok ()) (Refuses r) ⦄ := by
  unfold transcript.Transcript.test_second secondBlame
  refine spec_bind (unsigned_spec hX hd hv hr l hl hs) fun a ha => spec_bind (require_spec a _ _ ha) fun r h => ?_
  generalize unnamed (parties _) _ = o at h ⊢
  rcases o with _ | w
  swap
  · obtain ⟨x, rfl, hx⟩ := h
    simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨x, rfl, hx⟩
  obtain rfl : r = .Ok () := h
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (invalid_key_spec hX hd l hl) fun a ha => spec_bind (convict_spec a _ _ ha) fun r h => ?_
  generalize naming (parties _) (fun j => ¬ φ.valid (e j).1.ek) = o at h ⊢
  rcases o with _ | w
  swap
  · obtain ⟨x, rfl, hx⟩ := h
    simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨x, rfl, hx⟩
  obtain rfl : r = .Ok () := h
  simp only [branch_ok, bind_tc_ok]
  exact spec_bind (false_coin_spec hX hd l hl h1) fun a ha => convict_spec a _ _ ha
end
end Rime.Mldsa87.MaskedForm.Tie.Keygen
