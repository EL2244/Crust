import Refine.GraupelKeygen.Proof.Honest
import Refine.GraupelKeygen.Proof.Rows
import Refine.GraupelKeygen.Proof.Draws
import Refine.MoulinUnaided.Proof.HonestTools
import Refine.GraupelReshare.Proof.Values
/-! # The coordinator and the parties take each other's forms -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
namespace Carry
open Finset Refine.MoulinUnaided.Wire.Run

theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem test_ok {a p u} (h : test a p = .ok u) : p := by unfold test at h; split at h; assumption; cases h
theorem mem_first {n j s} (hs : s ≠ .new) : j ∈ (first n).places s ↔ j < n := by cases s <;> simp_all [first, Parties.places]
theorem entry_first {f : Field} {n j} (h : j < n) : f.entryOf (first n) j = f.entry := if_neg (by simpa [first, Parties.IsNew] using h)
theorem count_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : ((List.range n).filter p).length = #{i ∈ range n | p i} := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range]
  simp
theorem no_uploads {r} (h : r ≠ 24) (h' : r ≠ 26) : ofUploaders r = [] := by unfold ofUploaders; split <;> simp_all
theorem sane_P {n} (h : n ≤ 2 ^ 28) : (Form.mod Moulin.P n).Sane := by
  refine ⟨h, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> simp only [Form.mod, bitsOf_P] <;> norm_num
theorem sane_Q : ∀ v ∈ formsQ 10, v.Sane := by unfold Form.Sane; decide +kernel
theorem sane_bytes {n} (h : n ≤ 2 ^ 28) : (Form.bytes n).Sane := ⟨h, by simp [Form.bytes], by simp [Form.bytes], fun e => (e rfl).elim⟩
theorem plain_fine {r e ps} (hl : e.length ≤ 256) (h : ∀ v ∈ e, Form.Sane v) (hr : ∀ a b, r ≠ .products a b) :
    (plain r e .signers .signers).Fine ps :=
  ⟨hl, hl, fun v hv => h v (by simpa [plain] using hv), fun _ => rfl, fun a b e => (hr a b e).elim⟩
theorem values_fine {n ps} (h : n ≤ 2 ^ 28) : (Field.values n).Fine ps :=
  plain_fine (r := .summed) (e := [.mod Moulin.P n]) (by simp) (by simpa using sane_P h) nofun
/-- The fields are fine, go from all to all, and are sums, lists, echoes or tags. -/
theorem ofAll_fine (r ps) : ∀ f ∈ ofAll r, f.Fine ps ∧ f.src = .signers ∧ f.dst = .signers ∧ (∀ a b, f.route ≠ .products a b) ∧
    (f.route = .handed → f.entry = [.bytes 32]) := by
  have v {n} (h : n ≤ 2 ^ 28) : (Field.values n).Fine ps ∧ (Field.values n).src = .signers ∧ (Field.values n).dst = .signers ∧
      (∀ a b, (Field.values n).route ≠ .products a b) ∧ ((Field.values n).route = .handed → (Field.values n).entry = [.bytes 32]) :=
    ⟨values_fine h, rfl, rfl, nofun, nofun⟩
  have e (t : String) {l : List Form} (hl : l.length ≤ 256) (h : ∀ v ∈ l, Form.Sane v) : let f := echo t l .signers .signers
      f.Fine ps ∧ f.src = .signers ∧ f.dst = .signers ∧ (∀ a b, f.route ≠ .products a b) ∧ (f.route = .handed → f.entry = [.bytes 32]) :=
    ⟨plain_fine (r := .echo _) hl h nofun, rfl, rfl, nofun, nofun⟩
  unfold ofAll
  split <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact v (by simp only [At.long]; norm_num)
  · exact v (by norm_num)
  · exact ⟨v (by norm_num), e _ (by simp) (by simp)⟩
  · exact ⟨v (by norm_num), plain_fine (by simp [formsQ]) sane_Q nofun, rfl, rfl, nofun, nofun⟩
  · exact e _ (by simp) (by simpa using sane_bytes (by norm_num))
  · exact e _ (by simp) (by simpa using sane_bytes (by norm_num))
  · exact ⟨plain_fine (by simp) (by simpa using sane_bytes (by norm_num)) nofun, rfl, rfl, nofun, fun _ => rfl⟩
  · exact v (by norm_num)

/-! ## Messages -/
variable {O : Calls}
theorem take_ok {C : Committee} {r j m} (hj : j < if r = 24 then C.T else C.N)
    (h : Fits ((if j < C.T then ofUploaders r else []) ++ (ofAll r).flatMap (·.sent (first C.N) j) ++
      [.bytes (if r = 24 then pointBytes * (C.N - C.T) else 0)]) m) : (Open.take ⟨C, r, fun _ => none⟩ j m).isOk := by
  unfold Open.take test
  rw [if_pos ⟨by simpa [Open.owing] using hj, h⟩]
  rfl
/-- A round that leaves through the channel. -/
theorem sent_ok {C : Committee} {ch : Chan} {r fs data} (hp : ch.parties = first C.N) (hj : ch.place < C.N) (h24 : r ≠ 24) (h26 : r ≠ 26)
    (e : fs = ofAll r) (h : List.Forall₂ (Wire.Run.Formed (first C.N) ch.place) fs data) :
    (Open.take ⟨C, r, fun _ => none⟩ ch.place (ch.message O ⟨fs, data⟩)).isOk := by
  refine take_ok (by rwa [if_neg h24]) ?_
  rw [no_uploads h24 h26, ite_self, if_neg h24, List.nil_append, ← List.append_nil (ch.message O _), ← e]
  exact fits_app (hp ▸ (formed_message (hp ▸ h)).1) (fits_bytes rfl)
theorem padded_fits (s : Late) (x : List Fp) : Fits [.mod Moulin.P x.length] (s.padded O x) := by
  have := fits_pack (s.ch.pad { O with prf := fun k _ => O.prf k (Wire.ascii "graupel/keygen/late") } "" [Wire.le 2 s.round, s.ch.dg] x)
  rwa [Chan.pad, List.length_ofFn] at this
theorem values_sent {n N j} (h : j < N) : (Field.values n).sent (first N) j = [.mod Moulin.P n] := by
  rw [Field.sent, if_pos ((mem_first (by simp [Field.values, plain])).2 h), entry_first h]; rfl
theorem values_formed (s : Late) (x : List Fp) {n N j} (hx : x.length = n) (h : j < N) : Wire.Run.Formed (first N) j (.values n) (s.padded O x) :=
  fun _ => by show Fits ((Field.values n).sent _ _) _; rw [values_sent h, ← hx]; exact padded_fits s x
theorem echo_formed {t e N j x} (h : j < N) (hx : Fits e x) : Wire.Run.Formed (first N) j (echo t e .signers .signers) x :=
  fun _ => by show Fits (Field.entryOf _ _ _) _; rwa [entry_first h]
theorem coin_ok (s : Late) (k) (hp : s.ch.parties = first s.com.N) (hj : s.ch.place < s.com.N) (hr : s.round = 25 ∨ s.round = 27) {m t}
    (h : s.sendValues O (s.coinShare k) [] = (.send m, some t)) : (Open.take ⟨s.com, t.round, fun _ => none⟩ s.ch.place m).isOk := by
  cases h
  have e : ofAll s.round = [.values 12] := by rcases hr with e | e <;> rw [e] <;> rfl
  refine sent_ok hp hj (by show s.round ≠ 24; omega) (by show s.round ≠ 26; omega) rfl ?_
  rw [e]
  exact .cons (values_formed s _ (upTo_length ..) hj) .nil
theorem receive_ok {ch : Chan} {r y l ch'} (h : engine (ch.receive O r y) = .ok (l, ch')) : ch'.parties = ch.parties ∧ ch'.place = ch.place := by
  unfold engine at h
  rcases e : ch.receive O r y with a | x <;> rw [e] at h
  · cases h
  obtain rfl : x = (l, ch') := by cases h; rfl
  unfold Chan.receive at e
  split at e
  · obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
    unfold Chan.absorb; split <;> exact ⟨rfl, rfl⟩
  · cases e
theorem sums_ok {s t : Late} {fs n y} (h : s.takeSums O fs n y = .ok t) : ∃ d, t = { s with ch := { s.ch with dg := d } } := by
  obtain ⟨_, -, h⟩ := bind_ok h
  exact ⟨_, (Except.ok.inj h).symm⟩
theorem upload_fits (seed ξ γ ρ e) : Fits (ofUploaders 24) (write (ofUploaders 24) (formAll U seed ξ γ ρ e)) := by
  refine (fits_write ((List.forall₂_and_left _ _).2 ⟨fun f hf => ((uploads_sane 24).2.2 f hf).1, formAll_fine seed ξ γ ρ e⟩ |>.imp
    fun f v h => ⟨h.2.1, fun x hx => ?_⟩)).1
  have := h.2.2 x hx
  exact ⟨this.trans_le (h.1.2.2.2 (by omega)).2, .inr this⟩
theorem list_fits (v : Public) (x) : Fits (formsQ 10) (write (formsQ 10) (List.ofFn fun l : Fin 6 => upTo 10 fun k => (v.listed U x l k).val)) := by
  refine (fits_write ?_).1
  rw [formsQ, List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  refine fun a _ => ⟨upTo_length _ _, fun w hw => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
  have := ZMod.val_lt (v.listed U x a k)
  exact ⟨this.trans_le (Nat.le_pow_clog one_lt_two _), .inr this⟩
theorem raised_fits (w : ℕ → Fin 512 → ℤ) (h : ∀ b < 55, ∀ r, 0 ≤ w b r ∧ w b r < 2 ^ width b) :
    Fits (ofUploaders 26) (write (ofUploaders 26) (upTo 55 fun b => List.ofFn fun r => (w b r).toNat)) := by
  refine (fits_write ?_).1
  show List.Forall₂ _ (upTo 55 _) _
  rw [upTo, upTo, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  refine fun b hb => ⟨List.length_ofFn, fun x hx => ⟨?_, .inl rfl⟩⟩
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨h0, h1⟩ := h b (List.mem_range.1 hb) r
  show (w b r).toNat < 2 ^ width b
  zify; rwa [Int.toNat_of_nonneg h0]

theorem begun {ch : Chan} {coins rows masks} {c : Committee} {hk m} (hp : ch.parties = first c.N) (hj : ch.place < c.N)
    (e : (Late.begin O ch coins rows masks c hk).1 = .send m) : (Open.take ⟨c, 23, fun _ => none⟩ ch.place m).isOk := by
  cases e
  exact sent_ok (r := 23) hp hj nofun nofun rfl (.cons (values_formed _ _ (by simp [Late.coinShare]) hj) .nil)
theorem stored {s st y z o} (h : LateIs U s st) (e : st.step O U y = .ok (.store z, o)) :
    (Open.take ⟨st.com, 32, fun _ => none⟩ st.ch.place z.sent).isOk := by
  obtain ⟨hc, party, hp, -⟩ := h.channel
  have hj : st.ch.place < st.com.N := (mem_first (by simp [Field.values, plain])).1 (hp ▸ (hc.keys party).1)
  obtain ⟨-, lo, hi⟩ := h.round
  obtain hr | hr | hr | hr | hr | hr | hr | hr | hr : st.round = 23 ∨ st.round = 24 ∨ st.round = 25 ∨ st.round = 26 ∨ st.round = 27 ∨
    st.round = 28 ∨ st.round = 29 ∨ st.round = 30 ∨ st.round = 31 := by omega
  all_goals
    simp only [Late.step, hr, Nat.reduceEqDiff, if_false, if_true] at e
    obtain ⟨x, r, e⟩ := bind_ok e
  · simp only [Late.upload] at e
    obtain ⟨_, -, e⟩ := bind_ok e
    split at e
    · obtain ⟨_, -, e⟩ := bind_ok e
      cases e
    · cases e
  · cases e
  · simp only [Late.project] at e
    split at e <;> repeat (obtain ⟨_, -, e⟩ := bind_ok e)
    all_goals cases e
  · cases e
  · cases e
  · obtain ⟨_, -, e⟩ := bind_ok e
    cases e
  · obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e
  · cases e
  · obtain ⟨l, ch⟩ := x
    obtain ⟨pa, pl⟩ := receive_ok r
    obtain ⟨v, a, e⟩ := bind_ok e
    cases e
    obtain ⟨_, -, a⟩ := bind_ok a
    obtain ⟨_, -, a⟩ := bind_ok a
    cases a
    refine take_ok (r := 32) (by simpa using hj) ?_
    rw [no_uploads (r := 32) nofun nofun, ite_self, if_neg (by decide), List.nil_append, ← List.append_nil (List.flatMap _ (ch.parties.others _ _))]
    refine fits_app ?_ (fits_bytes rfl)
    rw [show ofAll 32 = [plain .handed [.bytes 32] .signers .signers] from rfl, List.flatMap_singleton, Field.sent,
      if_pos ((mem_first (by simp [plain])).2 hj), entry_first hj]
    dsimp only [plain]
    rw [List.flatten_replicate_singleton]
    refine fits_many ?_
    rw [flatMap_length (n := 32) fun _ => by simp [Chan.tag, Stream.first], pa, pl, hp]
theorem messages {s st y m st'} (h : LateIs U s st)
    (e : st.step O U y = .ok (.send m, some st')) : (Open.take ⟨st.com, st'.round, fun _ => none⟩ st.ch.place m).isOk := by
  have hm (c : st.round < 26) : st.masks.isSome ↔ st.ch.place < st.com.T := h.uploads.trans ⟨(·.2), fun d => ⟨c, d⟩⟩
  obtain ⟨hc, party, hp, -⟩ := h.channel
  have hj : st.ch.place < st.com.N := (mem_first (by simp [Field.values, plain])).1 (hp ▸ (hc.keys party).1)
  obtain ⟨T2, TN, -⟩ := h.held.2.2.1
  obtain ⟨-, lo, hi⟩ := h.round
  have check := h.check
  obtain hr | hr | hr | hr | hr | hr | hr | hr | hr : st.round = 23 ∨ st.round = 24 ∨ st.round = 25 ∨ st.round = 26 ∨ st.round = 27 ∨
    st.round = 28 ∨ st.round = 29 ∨ st.round = 30 ∨ st.round = 31 := by omega
  all_goals simp only [Late.step, hr, Nat.reduceEqDiff, if_false, if_true] at e
  · obtain ⟨⟨l, ch⟩, r, e⟩ := bind_ok e
    obtain ⟨-, pl⟩ := receive_ok r
    simp only [Late.upload] at e
    obtain ⟨_, -, e⟩ := bind_ok e
    split at e
    · rename_i f hf
      obtain ⟨g, -, e⟩ := bind_ok e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj e)
      cases e1; cases e2
      have up : st.ch.place < st.com.T := (hm (by omega)).1 (by rw [show st.masks = some f from hf]; rfl)
      refine take_ok (r := 24) (by simpa using up) ?_
      rw [if_pos up, if_pos rfl, show ofAll 24 = [] from rfl, List.flatMap_nil, List.append_nil]
      refine fits_app (upload_fits ..) (fits_bytes ?_)
      rw [flatMap_length (n := pointBytes) fun _ => Refine.GraupelReshare.limbBytes_length .., count_filter, pl,
        (travels_count st.com ⟨by omega, TN⟩ hj).2]
    · cases e
  · obtain ⟨t, a, e⟩ := bind_ok e
    obtain ⟨u, a0, a⟩ := bind_ok a
    obtain ⟨d, rfl⟩ := sums_ok a0
    obtain ⟨_, -, a⟩ := bind_ok a
    obtain ⟨⟨_, _⟩, -, a⟩ := bind_ok a
    obtain ⟨_, -, a⟩ := bind_ok a
    obtain rfl := Except.ok.inj a
    have e' := Except.ok.inj e
    have := coin_ok _ 1 (by exact hp) (by exact hj) (.inl (by show st.round + 1 = 25; omega)) e'
    exact this
  · obtain ⟨⟨l, ch⟩, r, e⟩ := bind_ok e
    simp only [Late.project] at e
    have mid : (ofAll 26).flatMap (·.sent (first st.com.N) st.ch.place) = [.mod Moulin.P 1024] := by
      rw [show ofAll 26 = [.values 1024] from rfl, List.flatMap_singleton, values_sent hj]
    have fin {front} (t : Late) (x : ℕ → Fp) (hf : Fits (if st.ch.place < st.com.T then ofUploaders 26 else []) front) :
        (Open.take ⟨st.com, 26, fun _ => none⟩ st.ch.place (front ++ t.padded O (upTo 1024 x))).isOk := by
      refine take_ok (by simpa using hj) ?_
      rw [mid, ← List.append_nil (_ ++ t.padded O _)]
      exact fits_app (fits_app hf (by simpa using padded_fits (O := O) t (upTo 1024 x))) (fits_bytes rfl)
    split at e
    · rename_i hf
      obtain ⟨_, a, e⟩ := bind_ok e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj e)
      cases a; cases e1; cases e2
      refine fin _ _ ?_
      rw [if_neg fun up => by have := (hm (by omega)).2 up; rw [show st.masks = none from hf] at this; cases this]
      exact fits_nil
    · rename_i f hf
      obtain ⟨_, a, e⟩ := bind_ok e
      obtain ⟨_, b, e⟩ := bind_ok e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj e)
      cases b; cases e1; cases e2
      refine fin _ _ ?_
      rw [if_pos ((hm (by omega)).1 (by rw [show st.masks = some f from hf]; rfl))]
      exact raised_fits _ (test_ok a)
  · obtain ⟨t, a, e⟩ := bind_ok e
    obtain ⟨u, a0, a⟩ := bind_ok a
    obtain ⟨d, rfl⟩ := sums_ok a0
    obtain ⟨_, -, a⟩ := bind_ok a
    obtain ⟨_, -, a⟩ := bind_ok a
    obtain ⟨_, -, a⟩ := bind_ok a
    obtain rfl := Except.ok.inj a
    have e' := Except.ok.inj e
    have := coin_ok _ 2 (by exact hp) (by exact hj) (.inr (by show st.round + 1 = 27; omega)) e'
    exact this
  all_goals
    obtain ⟨⟨l, ch⟩, r, e⟩ := bind_ok e
    obtain ⟨pa, pl⟩ := receive_ok r
    have hp' : ch.parties = first st.com.N := pa.trans hp
    have hj' : ch.place < st.com.N := pl ▸ hj
    rw [← pl]
  · cases e
    exact sent_ok (r := 28) hp' hj' nofun nofun rfl (.cons (values_formed _ _ (upTo_length ..) hj') (.cons (echo_formed hj' fits_nil) .nil))
  · obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    refine sent_ok (r := 29) hp' hj' nofun nofun rfl (.cons (values_formed _ _ (upTo_length ..) hj') (.cons (fun _ => ?_) .nil))
    show Fits (Field.sent _ _ _) _
    rw [Field.sent, if_pos ((mem_first (by simp [Field.values, plain])).2 hj'), entry_first hj']
    exact list_fits ..
  · obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨⟨k, rd⟩, a, e⟩ := bind_ok e
    cases e
    unfold engine at a
    rcases b : Checking.start O _ "key-commit" "key-open" _ with _ | x <;> rw [b] at a <;> cases a
    obtain ⟨rnd, -, b⟩ := bind_ok b
    cases b
    exact sent_ok (r := 30) hp' hj' nofun nofun rfl (.cons (echo_formed hj' (fits_bytes (by
      rw [commit_length, packMod, length_pack, List.length_map, Chan.pad, List.length_ofFn, List.length_ofFn, bitsOf_P]))) .nil)
  · cases e
    obtain ⟨-, -, -, some', len, -⟩ := check.1 hr
    refine sent_ok (r := 31) hp' hj' nofun nofun (by rw [check.2.1 (by omega)]; rfl) (.cons (echo_formed hj' (fits_bytes ?_)) .nil)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (some'.trans party)
    rw [hz]; exact len z hz
  · obtain ⟨_, -, e⟩ := bind_ok e
    cases e

/-! ## Replies -/
theorem summed_fits (g : Gather) (i) {f : Field} (r : f.route = .summed) (h : ∀ v ∈ f.entry, v.Sane) :
    Fits (f.common g.parties) (g.common [] i f) := by
  unfold Field.common Gather.common
  simp only [r]
  have : f.entry.map (·.summed (g.parties.places f.src).length) =
      f.entry.zipIdx.flatMap fun x => [x.1.summed (g.parties.places f.src).length] := by
    rw [← List.map_eq_flatMap]
    conv_lhs => rw [← List.zipIdx_map_fst 0 f.entry, List.map_map]
    rfl
  rw [this]
  refine fits_flatMap fun ⟨v, k⟩ hv => fits_one.2 ?_
  have back := unpack_pack (l := g.sum i f k v) fun _ => Gather.sum_lt (h v (List.fst_mem_of_mem_zipIdx hv))
  rw [Gather.sum_length] at back
  have read : (v.summed (g.parties.places f.src).length).read (Wire.pack (v.summed (g.parties.places f.src).length).bits (g.sum i f k v)) =
      g.sum i f k v := back
  exact ⟨by rw [read], by rw [read]; exact fun _ => Gather.sum_mod⟩
theorem over_fields {fs : List Field} {F : Field → List Form} {Y : ℕ → Field → Bytes} (h : ∀ i (hi : i < fs.length), Fits (F fs[i]) (Y i fs[i])) :
    Fits (fs.flatMap F) (fs.zipIdx.flatMap fun (f, i) => Y i f) := by
  conv_lhs => rw [← List.zipIdx_map_fst 0 fs, List.flatMap_map]
  refine fits_flatMap fun ⟨f, i⟩ hx => ?_
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
  have e : fs[i] = f := e
  show Fits (F f) (Y i f)
  rw [← e]
  exact h i hi
theorem own_fits {g : Gather} (w : g.Whole) {n j i} (hp : g.parties = first n) (hj : j < n) (hi : i < g.fields.length)
    (h : g.fields[i].src = .signers ∧ g.fields[i].dst = .signers ∧ (∀ a b, g.fields[i].route ≠ .products a b) ∧
      (g.fields[i].route = .handed → g.fields[i].entry = [.bytes 32])) : Fits (g.fields[i].own g.parties j) (g.own [] j i g.fields[i]) := by
  have fits := fun k => w.fits (k := k) hi
  generalize g.fields[i] = f at *
  obtain ⟨src, dst, no, hand⟩ := h
  have here : j ∈ g.parties.places f.dst := by rw [dst, hp]; exact (mem_first (by simp)).2 hj
  have part (hs : ¬ f.Sums) (k) (hk : k ∈ g.parties.others f.src j) : (g.part i f j k).length = f.each g.parties k := by
    obtain ⟨ne, mem⟩ := mem_others.1 hk
    have lt := List.idxOf_lt_length_of_mem (mem_others.2 ⟨ne.symm, here⟩)
    have := Nat.mul_le_mul_left (f.each g.parties k) (Nat.succ_le_of_lt lt)
    rw [Gather.part, List.length_take, List.length_drop, (fits k mem).1, sent_len hs mem]
    rw [Nat.mul_succ] at this
    omega
  have total (hs : ¬ f.Sums) (h32 : ∀ k ∈ g.parties.others f.src j, f.each g.parties k = 32) :
      (g.own [] j i f).length = 32 * (g.parties.others f.src j).length := by
    rw [Gather.own_eq hs, if_pos here, List.length_flatMap, List.map_congr_left fun k hk => (part hs k hk).trans (h32 k hk)]
    simp [mul_comm]
  unfold Field.own
  rw [if_pos here]
  cases e : f.route with
  | listed => simp only [Gather.own, e]; exact fits_nil
  | summed => simp only [Gather.own, e]; exact fits_nil
  | echo t => exact fits_bytes (total (by simp [Field.Sums, e]) fun k _ => by simp [Field.each, e])
  | handed =>
    dsimp only
    rw [hand e, List.flatten_replicate_singleton]
    refine fits_many (total (by simp [Field.Sums, e]) fun k hk => ?_)
    have : k < n := (mem_first (s := .signers) (by simp)).1 (by have := (mem_others.1 hk).2; rwa [src, hp] at this)
    simp [Field.each, e, hp, entry_first this, hand e]
  | products a b => exact (no a b e).elim

theorem replies (g : Open) (hv : g.com.Valid U) (all : g.owing = [])
    (came : ∀ j y, g.came j = some y → Fits (g.own j ++ g.middle j ++ [.bytes g.points]) y) {j} (hj : j < g.com.N) :
    let y := g.common ++ g.apart j
    if g.round = 24 ∨ g.round = 26 then
      let fs := (ofUploaders g.round).map (·.summed g.com.T) ++ (ofAll g.round).flatMap (·.common (first g.com.N))
      Fits fs (y.take (len fs)) ∧ y.length = len fs + if g.round = 24 then pointBytes * #{i ∈ range g.com.T | g.com.Travels i j} else 0
    else (land (ofAll g.round) (first g.com.N) j y).isSome := by
  obtain ⟨T2, TN, N128, -⟩ := hv
  have has {k} (hk : k < if g.round = 24 then g.com.T else g.com.N) : ∃ y, g.came k = some y :=
    Option.ne_none_iff_exists'.1 fun e => by
      have : k ∈ g.owing := List.mem_filter.2 ⟨List.mem_range.2 hk, by simpa⟩
      simp [all] at this
  have up : Fits ((ofUploaders g.round).map (·.summed g.com.T)) (g.uploads.landed []).common.flatten := by
    have := summed_fits g.uploads 0 (f := plain .summed (ofUploaders g.round) .signers .signers) rfl
      fun v hv => ((uploads_sane _).2.2 v hv).1
    simpa [Gather.landed, Open.uploads, Field.common, plain, first, Parties.places] using this
  intro y
  split_ifs with r r24
  · have e : g.all.fields = [] := by show ofAll g.round = []; rw [r24]; rfl
    have size : (g.apart j).length = pointBytes * #{i ∈ range g.com.T | g.com.Travels i j} := by
      rw [Open.apart, e, if_pos r24, List.zipIdx_nil, List.flatMap_nil, List.nil_append, List.length_flatMap,
        List.map_congr_left (g := fun _ => pointBytes) fun i hi => ?_, ← count_filter]
      · simp [mul_comm]
      obtain ⟨hi, tr⟩ := List.mem_filter.1 hi
      have hi := List.mem_range.1 hi
      obtain ⟨x, hx⟩ := has (k := i) (by rwa [if_pos r24])
      have l := (came i x hx).1
      rw [len_append, len_append, len_cons, len_nil, len_bytes, Open.points, if_pos r24] at l
      have c : #{k ∈ range j | g.com.Travels i k} + 1 ≤ g.com.N - g.com.T := by
        rw [← (travels_count g.com ⟨by omega, TN⟩ (by omega : i < g.com.N)).2, ← card_insert_of_notMem (a := j) (by simp)]
        refine card_le_card fun k hk => ?_
        rcases mem_insert.1 hk with rfl | hk
        · exact mem_filter.2 ⟨mem_range.2 hj, by simpa using tr⟩
        · exact mem_filter.2 ⟨mem_range.2 ((mem_range.1 (mem_filter.1 hk).1).trans hj), (mem_filter.1 hk).2⟩
      have := Nat.mul_le_mul_left pointBytes c
      rw [hx, Option.getD_some, List.length_take, List.length_drop]
      rw [Nat.mul_succ] at this
      omega
    have f : Fits ((ofUploaders g.round).map (·.summed g.com.T) ++ (ofAll g.round).flatMap (·.common (first g.com.N))) g.common :=
      fits_app up (by rw [show ofAll g.round = [] from e, Gather.landed, e]; exact fits_nil)
    intro fs
    exact ⟨by rw [← f.1, List.take_left]; exact f, by rw [List.length_append, f.1, size]⟩
  · have r26 := r.resolve_left r24
    have e : g.all.fields = [.values 1024] := by show ofAll g.round = _; rw [r26]; rfl
    have f : Fits ((ofUploaders g.round).map (·.summed g.com.T) ++ (ofAll g.round).flatMap (·.common (first g.com.N))) g.common := by
      refine fits_app up ?_
      have := summed_fits g.all 0 (f := .values 1024) rfl (by simpa [Field.values] using sane_P (by norm_num))
      rw [show ofAll g.round = _ from e, Gather.landed, e]
      simpa [show g.all.parties = first g.com.N from rfl] using this
    have none' : g.apart j = [] := by rw [Open.apart, e, if_neg r24]; simp [Gather.own, Field.values]
    intro fs
    exact ⟨by rw [← f.1, List.take_left]; exact f, by rw [List.length_append, f.1, none']; rfl⟩
  · have r24 : g.round ≠ 24 := fun e => r (.inl e)
    have r26 : g.round ≠ 26 := fun e => r (.inr e)
    have fine := ofAll_fine g.round (first g.com.N)
    have w : g.all.Whole := by
      refine ⟨by simp [Open.all, first, Parties.Fine, N128], fun f hf => (fine f hf).1, fun k x hx => ?_, List.filter_eq_nil_iff.2 fun k hk => ?_⟩
      · simp only [Open.all, r24, false_and, if_false] at hx
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
        have := came k z hz
        rw [List.append_assoc] at this
        exact (fits_append.1 (fits_append.1 this).2).1
      · have : k < g.com.N := by simpa [Open.all, first, Parties.places] using places_all hk
        obtain ⟨x, hx⟩ := has (k := k) (by rwa [if_neg r24])
        simp [Open.all, r24, hx]
    have c : Fits ((ofAll g.round).flatMap (·.common (first g.com.N))) g.common := by
      have u : (g.uploads.landed []).common.flatten = [] := List.length_eq_zero_iff.1 (by rw [up.1, no_uploads r24 r26]; rfl)
      rw [Open.common, u, List.nil_append, Gather.landed, ← List.flatMap_def]
      exact over_fields (Y := g.all.common []) fun i hi => w.common_fits (fun f hf a b e => ((fine f hf).2.2.2.1 a b e).elim) hi
    have o : Fits ((ofAll g.round).flatMap (·.own (first g.com.N) j)) (g.apart j) := by
      rw [Open.apart, if_neg r24, List.append_nil]
      exact over_fields (Y := g.all.own [] j) fun i hi => own_fits w rfl hj hi (fine _ (List.getElem_mem hi)).2
    have old : ¬ (first g.com.N).IsNew j := by simpa [first, Parties.IsNew] using hj
    have rd (f : Field) : f.ReadBy (first g.com.N) j := .inl old
    simp only [land, rd, old, if_true, if_false, List.append_nil, y]
    rw [if_pos ⟨by rw [List.length_append, c.1]; omega, by rw [← c.1, List.take_left]; exact c, by rw [← c.1, List.drop_left]; exact o⟩]
    rfl
end Carry

theorem carries : Carries := ⟨fun _ _ _ _ _ _ _ _ _ _ _ hp hj e => Carry.begun hp hj e,
  fun _ _ _ _ _ h => ⟨fun _ _ e => Carry.messages h e, fun _ _ e => Carry.stored h e⟩,
  fun _ g hv _ _ all came _ hj => Carry.replies g hv all came hj⟩
end Refine.GraupelKeygen
