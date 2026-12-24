import Refine.Rime.Proof.KeygenDraws
import Refine.RimeSeeded.Proof.TranscriptClose
import Rust.Rime.Funs.Keygen
/-! # keygen.rs: the draws of a run, and its first two messages -/
noncomputable section
namespace Rime.Tie.Seeded.Keygen
open Rime.Tie.Keygen hiding hk_input wiped_eq sent_width Core pair_secret_spec padded_spec tag_spec pair_key_spec draw_spec deal_spec coin_spec own_root_spec dealt_spec dealt_seed_spec deal_to_spec first_entry_spec second_spec opening_spec opening_shaped fourth_spec
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Encoding hiding entryBytes publicBytes bytes_length bytes_inj
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

theorem hk_input (x : Point (G φ κ)) : hk O x = Estimates.Repair.Encoding.read (O.shake256 (Estimates.Repair.Encoding.input (wire φ κ) x)) x := rfl
/-- The key of a pair in the other forms, which a run computes and these suites do not use. -/
def pairKeyAt (O : Oracles (ρ := ρ.toRow) φ κ) (x : Dig) : Key := (O.shake256 (frame (pre ++ "dkg/pairkey") [x.bytes])).cut 0 32
theorem wiped_eq {T : Type} (i : zeroize.Zeroize T) (x : T) : wipe.Wiped.new i x = ok x := rfl
theorem sent_width (i j : Party (G φ κ)) : (sent i j).length ≤ (G φ κ).width := by
  have := sent_le i j; have := dealtBy_le i; have := Tie.held_le i
  unfold Setting.width; omega
/-- What a run keeps through all rounds. -/
structure Core (O : Oracles (ρ := ρ.toRow) φ κ) (p : Description (G φ κ)) (i : Party (G φ κ)) (s : Key) (a : keygen.KeyGen) (draw rs : Dig) : Prop where
  (desc : IsDesc O a.run.d p) (party : IsParty a.i i) (seed : key a.seed = s) (root : dig a.root = draw) (role : dig a.role = rs)

variable (hX : Computes φ O)
include hX
theorem pair_secret_spec (k : Array U8 32#usize) (v : Array U8 64#usize) {a b : U16} {i j : Party (G φ κ)} (ha : IsParty a i)
    (hb : IsParty b j) (ct : Slice U8) {c : B 1568} (h : bytes ct.val = c.bytes) :
    keygen.pair_secret k v a b ct ⦃ r => dig r = hk O (.pair (key k) (dig v) (number i) (number j) c) ⦄ := by
  unfold keygen.pair_secret
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_short "pair" "rime/keygen/pair" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (key_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ (isParty_num ha) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ (isParty_num hb) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) (by rw [length_B]; omega)) fun f hf => ?_
  exact spec_mono (secret_frame hX hf.1 _) fun r h => dig_of (by rw [hk_input]; simp only [Estimates.Repair.Encoding.input, Estimates.Repair.Encoding.read]; exact h)
theorem padded_spec (ps : Array U8 64#usize) (x : Slice U8) {l : List Key} (h : bytes x.val = flat l) (hl : l.length ≤ (G φ κ).width) :
    keygen.padded ps x ⦃ r => bytes r.val = flat (hide l (hk O (.pad (dig ps)))) ⦄ := by
  unfold keygen.padded
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (hk_short "pad" "rime/keygen/pad" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (stream_frame hX hf.1 _) fun w hw => ?_
  have hw' : bytes w.slice.val = _ := hw
  refine spec_bind (xor_spec _ _ (by rw [length_of hw']; simp [first])) fun z hz => (spec_ok _).2 ?_
  rw [vec_mk_val, hz, hw', h, hide, flat_hide _ _ hl, xorBytes_comm, ← xorBytes_take _ (flat (List.ofFn _))]
  erw [cut_keys]
  rw [cut_take _ (by rw [flat_length]; omega), Slice.len_val, Slice.length, length_of h]; rfl
theorem tag_spec (ps : Array U8 64#usize) (x : Slice U8) {l : List Key} (h : bytes x.val = flat l) (hl : l.length ≤ 100) :
    keygen.tag ps x ⦃ r => dig r = hk O (.tag (dig ps) l) ⦄ := by
  unfold keygen.tag
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_short "tag" "rime/keygen/tag" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h (by simp) (by rw [flat_length]; omega)) fun f hf => ?_
  exact spec_mono (public_frame hX hf.1 _) fun r h => dig_of h
theorem pair_key_spec {row : params.Row} (hr : IsRow row ρ) (ps : Array U8 64#usize) :
    keygen.pair_key row ps ⦃ r => key r = (pairKeyAt O (hk O (.give (dig ps)))) ⦄ := by
  unfold keygen.pair_key
  simp only [lift, bind_tc_ok, Tie.Keygen.whole]
  refine spec_bind (hk_short "give" "rime/keygen/give" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (secret_frame hX hf.1 _) fun g hg => ?_
  have hg' : dig g = hk O (.give (dig ps)) := dig_of hg
  refine spec_bind (h_short "dkg/pairkey" hr _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  rw [hg'] at hf
  exact spec_mono (secret_frame hX hf.1 _) fun r h => key_of h
omit hX in
theorem draw_spec {a : keygen.KeyGen} {draw v : Dig} (h : dig a.root = draw) (hv : (a.run.views.val.map dig).getLast? = some v)
    (nm : String) (x : Slice U8) (hx : bytes x.val = ascii nm) (hl : (ascii nm).length ≤ 2 ^ 20) :
    keygen.KeyGen.draw a x ⦃ f => Short f "rime/keygen/draw" [draw.bytes, v.bytes, ascii nm] ⦄ := by
  unfold keygen.KeyGen.draw
  simp only [lift, bind_tc_ok, Tie.Keygen.whole]
  refine spec_bind (hk_short "draw" "rime/keygen/draw" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (view_spec hv) fun w hw => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  rw [h, hw] at hf
  exact part_short hf _ hx (by simp) hl
variable {i : Party (G φ κ)} {s : Key} {a : keygen.KeyGen} {draw rs : Dig} (h : Core O p i s a draw rs)
include h
omit hX in
theorem deal_spec (nm : String) (x y : Slice U8) (hx : bytes x.val = ascii nm) (hl : (ascii nm).length ≤ 2 ^ 20) {z : Bytes}
    (hy : bytes y.val = z) (hz : z.length ≤ 2 ^ 20) :
    keygen.KeyGen.deal a x y ⦃ f => Short f (pre ++ "dkg/draw") [rs.bytes, ascii nm, z] ⦄ := by
  unfold keygen.KeyGen.deal
  simp only [lift, bind_tc_ok, Tie.Keygen.whole, row_eq]
  refine spec_bind (h_short "dkg/draw" h.desc.row _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ hx (by simp) hl) fun f hf => ?_
  rw [h.role] at hf
  exact part_short hf _ hy (by simp) hz
theorem coin_spec : keygen.KeyGen.coin a ⦃ r => key r = hk O (.dealDraw rs .coin) ⦄ := by
  unfold keygen.KeyGen.coin
  simp only [lift, bind_tc_ok]
  refine spec_bind (deal_spec h "coin" _ _ (by decide) (by decide) (z := le16 0) (by decide) (by simp)) fun f hf => ?_
  exact spec_mono (secret_frame hX hf.1 _) fun r h => key_of h
omit hX in
theorem dealt_spec : keygen.KeyGen.dealt a ⦃ r => ArePieces r.val (dealtBy i) ⦄ := by
  unfold keygen.KeyGen.dealt
  simp only [bind_tc_ok, row_eq]
  exact dealt_row h.desc.row h.party
theorem dealt_seed_spec {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) :
    keygen.KeyGen.dealt_seed a c ⦃ r => key r = hk O (.dealDraw rs (.seed C)) ⦄ := by
  unfold keygen.KeyGen.dealt_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (deal_spec h "seed" _ _ (by decide) (by decide) (z := le16 (setNo C.1))
    (by rw [Array.val_to_slice, u16_to_le, le16_eq, hc]) (by simp)) fun f hf => ?_
  exact spec_mono (secret_frame hX hf.1 _) fun r h => key_of h
theorem deal_to_spec {b : U16} {j : Party (G φ κ)} (hb : IsParty b j) : keygen.KeyGen.deal_to a b ⦃ r => bytes r.val = flat (seedsAt O rs i j) ⦄ := by
  unfold keygen.KeyGen.deal_to keygen.KeyGen.dealt_seeds keygen.KeyGen.dealt_seeds_loop
  simp only [bind_tc_ok, row_eq, wiped_eq]
  have := small h.desc.row i j; have := usize_big
  refine spec_bind (sent_row h.desc.row h.party hb) fun v hv => ?_
  have hl := hv.length
  step as ⟨n, hn⟩
  · simp; scalar_tac
  refine spec_mono (grow_loop stepsSize (fun x : alloc.vec.Vec U8 => bytes x.val) (sent i j)
    (fun C => B.bytes (n := 32) (hk O (.dealDraw rs (.seed C)))) _ _ _ _ (by simp [hl]) ?_ ?_)
    fun r h => by simpa [flat, seedsAt, List.flatMap_map] using h
  · intro m it it' x k hk e1 e' hx
    obtain rfl : k = m.val := by simpa using e1.symm
    unfold keygen.KeyGen.dealt_seeds_loop.body
    simp only [e', bind_tc_ok, Tie.Keygen.whole]
    refine spec_bind (slice_index _ m (by simpa [hl] using hk)) fun c hc => ?_
    refine spec_bind (dealt_seed_spec hX h (by rw [hc, deref_val]; exact hv.get hk)) fun w hw => ?_
    rw [← List.flatMap_map, flatMap_bytes_length] at hx
    simp at hx
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, bytes_append, key_slice, hw]⟩
  · intro it it' x e'
    unfold keygen.KeyGen.dealt_seeds_loop.body
    simp [e']
theorem first_entry_spec (hv : (a.run.views.val.map dig).getLast? = some (pid O p)) :
    keygen.KeyGen.first_entry a ⦃ r => bytes r.val = eb (φ := φ) (κ := κ) (.one (firstAt O p i draw rs)) ⦄ := by
  unfold keygen.KeyGen.first_entry keygen.KeyGen.put_deal_digests keygen.KeyGen.put_deal_digests_loop
  simp only [lift, bind_tc_ok, Tie.Keygen.whole, row_eq]
  have := small h.desc.row i i; have := usize_big; have hi : a.i.val = i.val + 1 := h.party
  refine spec_bind (draw_spec h.root hv "nonce" _ (by decide) (by decide)) fun f hf => spec_bind (public_frame hX hf.1 _) fun n hn => ?_
  have hn' : key n = hk O (.draw draw (pid O p) .nonce) := key_of hn
  refine spec_bind (coin_spec hX h) fun c hc => ?_
  refine spec_bind (coin_digest_spec hX h.desc h.party _ ((key_slice c).trans (congrArg B.bytes hc))) fun d hd => ?_
  refine spec_bind (join_bytes (key_slice n) (deref_bytes hd) (by simp)) fun o ho => ?_
  step as ⟨b, hb⟩
  refine spec_bind (succ_n h.desc.row) fun e he => ?_
  refine spec_mono (grow_loop steps16 (fun x : alloc.vec.Vec U8 => bytes x.val) (above i)
    (fun j => B.bytes (n := 64) (hk O (.dealDigest (pid O p) i j (seedsAt O rs i j)))) _ _ _ _ (by omega) ?_ ?_) fun r hr => ?_
  · intro m it it' x k hk e1 e' hx
    unfold keygen.KeyGen.put_deal_digests_loop.body keygen.KeyGen.deal_digest
    simp only [e', bind_tc_ok, lift, LawfulMonad.bind_assoc]
    have hm : IsParty m (above i)[k] := by rw [IsParty, above_val]; omega
    refine spec_bind (deal_to_spec hX h hm) fun w hw => ?_
    have := small h.desc.row i (above i)[k]
    refine spec_bind (deal_digest_spec hX h.desc h.party hm _ ((congrArg bytes (deref_val w)).trans hw) (by simp [seedsAt]; omega)) fun y hy => ?_
    rw [← List.flatMap_map, flatMap_bytes_length] at hx
    simp [ho, -Rust.bytes_length] at hx
    exact spec_bind (extend_bytes rfl (dig_slice y) (by simp [-Rust.bytes_length]; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, hy ▸ hu⟩
  · intro it it' x e'
    unfold keygen.KeyGen.put_deal_digests_loop.body
    simp [e']
  · rw [hr, ho, hn']
    simp only [entryBytes, firstAt, digs, List.flatMap_map]
theorem second_spec {vw₁ : Dig} (hv : (a.run.views.val.map dig).getLast? = some vw₁) (hr : a.run.round.val = 2) :
    keygen.KeyGen.second a ⦃ r a' => Matches r (secondSig O s i draw rs vw₁) .nobody fun m x =>
      bytes m.val = signedBytes (secondAt O draw rs vw₁, x) ∧ ∃ dz, a' = { a with dz := dz, mine := m } ∧ dig dz = hk O (.draw draw vw₁ .kem) ⦄ := by
  unfold keygen.KeyGen.second
  simp only [lift, bind_tc_ok, Tie.Keygen.whole]
  have := usize_big
  refine spec_bind (draw_spec h.root hv "kem" _ (by decide) (by decide)) fun f hf => spec_bind (secret_frame hX hf.1 _) fun dz hdz => ?_
  have hdz' : dig dz = hk O (.draw draw vw₁ .kem) := dig_of hdz
  refine spec_bind (hX.ek dz) fun ek hek => ?_
  refine spec_bind (coin_spec hX (a := { a with dz := dz }) ⟨h.desc, h.party, h.seed, h.root, h.role⟩) fun c hc => ?_
  refine spec_bind (join_bytes (deref_bytes hek) (key_slice c) (by rw [length_B, length_B]; omega)) fun e he => ?_
  have he' : bytes (alloc.vec.Vec.deref e).val = eb (.two (secondAt O draw rs vw₁)) := by
    rw [deref_val, he, hc, hdz']; simp only [entryBytes, secondAt]
  refine spec_bind (draw_spec (a := { a with dz := dz }) h.root hv "sig" _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (secret_frame hX hf.1 _) fun rnd hrnd => ?_
  have hrnd' : key rnd = hk O (.draw draw vw₁ .sig) := key_of hrnd
  refine spec_bind (signed_spec hX h.desc hv h.party _ he' trivial) fun m hm => ?_
  refine spec_bind (sign_as hX "round" _ _ _ _ (by decide) (by decide)) fun r hs => ?_
  rw [h.seed, dig_slice, hm, hr, hrnd'] at hs
  change Matches r (secondSig O s i draw rs vw₁) _ _ at hs
  rcases ho : secondSig O s i draw rs vw₁ with _ | x <;> rw [ho] at hs
  · obtain ⟨x, rfl, hx⟩ := hs
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨x, rfl, hx⟩
  · obtain ⟨y, rfl, hy⟩ := hs
    simp only [branch_ok, bind_tc_ok, vec_clone]
    refine spec_bind (join_bytes he' (deref_bytes hy) (by rw [length_B, entry_length (j := i) (e := .two _) trivial]; simp only [entryLen, roundNo]; norm_num))
      fun v hv' => ?_
    rw [spec_ok]
    exact ⟨_, rfl, hv', _, rfl, hdz'⟩
theorem opening_spec {vw₂ : Dig} (hv : (a.run.views.val.map dig)[2]? = some vw₂) :
    keygen.KeyGen.opening a ⦃ r => bytes r.val = eb (φ := φ) (κ := κ) (.four (openingAt O i rs vw₂)) ⦄ := by
  unfold keygen.KeyGen.opening
  simp only [lift, bind_tc_ok]
  refine spec_bind (dealt_spec h) fun v hv' => ?_
  have hl := hv'.length
  step as ⟨n, hn⟩
  refine spec_bind (views_spec 2#usize hv) fun w hw => ?_
  refine spec_bind (deal_spec h "opening" _ _ (by decide) (by decide) (dig_slice w) (by simp)) fun f hf => ?_
  step as ⟨m, hm⟩
  refine spec_mono (stream_frame hX hf.1 _) fun r hr => ?_
  have : m.val = 48 * min (dealtBy i).length 1 := by simp [hm, hn, hl]
  rw [hr, this, min_one, hw, openingAt]
  split <;> rfl
omit hX h in
theorem opening_shaped (vw₂ : Dig) : Shaped i (.four (openingAt O i rs vw₂)) := by
  simp only [openingAt, Shaped]; split <;> simp [*]
theorem fourth_spec {vw₂ : Dig} (hv : (a.run.views.val.map dig)[2]? = some vw₂) : keygen.KeyGen.fourth a
    ⦃ m a' => bytes m.val = eb (φ := φ) (κ := κ) (.four (openingAt O i rs vw₂)) ∧ a' = { a with mine := m } ⦄ := by
  unfold keygen.KeyGen.fourth
  simp only [row_eq, bind_tc_ok, h.desc.row.bound, Bool.false_eq_true, if_false, LawfulMonad.bind_assoc]
  refine spec_bind (opening_spec hX h hv) fun w hw => ?_
  step as ⟨v, hv'⟩
  simp only [vec_clone, bind_tc_ok, spec_ok]
  exact ⟨by rw [hv', deref_val, hw], rfl⟩
end Rime.Tie.Seeded.Keygen
