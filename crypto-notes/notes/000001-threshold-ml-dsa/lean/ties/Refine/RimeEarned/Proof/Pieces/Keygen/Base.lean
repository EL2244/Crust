import Refine.RimeEarned.Proof.Pieces.Keygen.Tools
import Refine.RimeEarned.Proof.Pieces.Group
import Refine.RimeEarned.Proof.Pieces.Check
/-! # How the states of key generation are read -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

/-- The number of seeds that j sends to the parties below l, and the length of the body of party j in round r. -/
def sentOf (ρ : Row) (j l : ℕ) : ℕ := ((List.range' 1 (l - 1)).map fun l' => (ρ.dealt j l').length).sum
def lenAt (ρ : Row) (r j : ℕ) : ℕ :=
  match r with
  | 1 => 64 + 1568 * (ρ.N - 1) | 2 => 32 * sentOf ρ j (ρ.N + 1) | 3 => 64 * (ρ.held j).length | 4 => 32 | 5 => 64 | 7 => 736 * ρ.k + 32
  | _ => 0
structure IsBoard (φ : Fns) (x : transcript.Transcript) (t : Board) : Prop where
  (d : IsDescription φ x.d t.d) (holders : AreSets x.holders.val t.d.ρ.holders)
  (round : x.round.val = t.round ∧ 1 ≤ t.round ∧ t.round ≤ 9 ∧ t.bodies.length + 1 = t.round)
  (view : bytes x.view.val = t.view (t.round - 1))
  (first : 1 < t.round → bytes x.first.val = t.view 1 ∧ owned x.pledges.val = t.bodies[0]!)
  (fourth : 4 < t.round → bytes x.fourth.val = t.view 4 ∧ bytes x.salt.val = t.salt φ ∧ bytes x.rho.val = t.rho φ)
  (commitments : 5 < t.round → owned x.commitments.val = t.bodies[4]!)
  (record : 7 < t.round → Same x.record (t.record φ) ∧ (t.record φ).length = t.d.recordLen ∧
    bytes x.kid.val = t.d.kid φ (t.view 1) (t.record φ))
  (lens : ∀ r, 1 ≤ r → r < t.round → t.bodies[r - 1]!.length = t.d.ρ.N ∧
    ∀ j, 1 ≤ j → j ≤ t.d.ρ.N → (t.body r j).length = lenAt t.d.ρ r j)
/-- v holds the entries e of the open round of t. -/
def IsEntries (t : Board) (v : List transcript.Entry) (e : ℕ → Bytes × Bytes) : Prop := v.length = t.d.ρ.N ∧
  ∀ a (h : a < v.length), bytes v[a].body.val = (e (a + 1)).1 ∧ bytes v[a].sig.val = (e (a + 1)).2 ∧
    (e (a + 1)).1.length = t.bodyLen (a + 1)
/-- v holds the bodies of the last closed round of t. -/
def IsClosed (t : Board) (v : List transcript.Entry) : Prop := v.length = t.d.ρ.N ∧
  ∀ a (h : a < v.length), bytes v[a].body.val = t.body (t.round - 1) (a + 1)
/-- What a run holds from its start on. -/
structure Core (φ : Fns) (x : keygen.KeyGen) (u : Run) : Prop where
  (board : IsBoard φ x.run u.t) (seed : bytes x.seed.val = u.seed) (party : x.i.val = u.i ∧ 1 ≤ u.i ∧ u.i ≤ u.t.d.ρ.N)
  (root : bytes x.root.val = u.run) (held : nats x.held.val = u.held)
  (lens : x.pairs.val.length = 32 * u.t.d.ρ.N ∧ x.seeds.val.length = 32 * u.held.length)
def HasPairs (v : List U8) (u : Run) : Prop := ∀ j, 1 ≤ j → j ≤ u.t.d.ρ.N → j ≠ u.i → part (bytes v) (32 * (j - 1)) 32 = u.pair j
/-- The dealt seeds are in place, and all seeds if all holds. -/
def HasSeeds (all : Prop) (v : List U8) (u : Run) : Prop :=
  ∀ a < u.held.length, all ∨ u.Deals u.held[a]! → part (bytes v) (32 * a) 32 = u.seeds u.held[a]!
/-- A run that has made the body of round k. -/
structure IsRun (φ : Fns) (k : ℕ) (x : keygen.KeyGen) (u : Run) : Prop extends Core φ x u where
  (pairs : HasPairs x.pairs.val u) (seeds : HasSeeds (3 ≤ k) x.seeds.val u)
  (opening : Same x.opening u.opening ∧ (5 ≤ k → u.opening.length = 736 * u.t.d.ρ.k + 32))
  (mine : Same x.mine u.mine) (pledge : bytes x.pledge.val = u.pledge)
/-- The guard is the digest that memory gives. -/
def Sealed (x : keygen.KeyGen) : Prop := keygen.KeyGen.waiting x = ok x.guard
structure IsSearch (φ : Fns) (x : keygen.Search) (s : Search) : Prop where
  (run : IsRun φ 7 x.run s.u) (round : s.u.t.round = 8) (group : IsGroup x.g s.g) (sampled : IsSampled x.sampled s)
  (drawn : bytes x.drawn.val = s.s.drawn φ s.g.ρ s.u.i s.u.seed s.g.gid) (guard : Sealed x.run)
abbrev runs (φ : Fns) : Runs := ⟨fun x u => IsRun φ u.t.round x u ∧ u.t.round ≤ 7 ∧ (u.t.round = 7 → 736 * u.t.d.ρ.k ≤ u.mine.length) ∧ Sealed x, IsSearch φ, IsTally φ,
  fun x t => IsBoard φ x.run t ∧ t.round ≤ 8⟩
/-- The body of a round and the run after it. -/
def Makes (φ : Fns) (k : ℕ) (u : Run) (x : keygen.KeyGen) (v : alloc.vec.Vec U8) (z : Run × Bytes) : Prop :=
  Same v z.2 ∧ z.2.length ≤ 2 ^ 25 ∧ IsRun φ k x z.1 ∧ z.1.t = u.t

variable {bx : transcript.Transcript} {t : Board} {y : keygen.KeyGen} {u : Run}
omit [rime_earned.Ext] in section
theorem sent_eq (t : Board) (j l : ℕ) : t.sent j l = sentOf t.d.ρ j l := rfl
theorem bodyLen_eq (t : Board) (j : ℕ) : t.bodyLen j = lenAt t.d.ρ t.round j := rfl
theorem dealt_le (h : ρ ∈ rows) (j l : ℕ) : (ρ.dealt j l).length ≤ 18564 :=
  (List.length_filter_le _ _).trans ((rows_counted ρ h).holders.2 l)
theorem sentOf_succ (ρ : Row) (j : ℕ) {l : ℕ} (hl : 1 ≤ l) : sentOf ρ j (l + 1) = sentOf ρ j l + (ρ.dealt j l).length := by
  unfold sentOf
  rw [show l + 1 - 1 = l - 1 + 1 by omega, List.range'_concat, List.map_append, List.sum_append]
  simp [show 1 + (l - 1) = l by omega]
theorem sentOf_mono (ρ : Row) (j : ℕ) {l l' : ℕ} (hl : 1 ≤ l) (h : l ≤ l') : sentOf ρ j l ≤ sentOf ρ j l' := by
  induction h with
  | refl => exact le_rfl
  | step h ih => rw [sentOf_succ ρ j (hl.trans h)]; omega
theorem sentOf_le (h : ρ ∈ rows) (j l : ℕ) : sentOf ρ j l ≤ 18564 * (l - 1) := by
  induction l with
  | zero => simp [sentOf]
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | p
    · simp [sentOf]
    · have := dealt_le h j l
      rw [sentOf_succ ρ j p]; omega
theorem sentOf_all (ρ : Row) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ ρ.N) : sentOf ρ j (ρ.N + 1) = (ρ.g - 1) * (ρ.N - j).choose (ρ.g - 1) := by
  have := sent_all ρ.N (ρ.g - 1) hj
  rw [show ρ.g - 1 + 1 = ρ.g from rfl] at this
  refine Eq.trans ?_ this
  unfold sentOf Row.dealt Row.held Row.holders Row.sets
  congr!
theorem lenAt_le (h : ρ ∈ rows) (r j : ℕ) : lenAt ρ r j ≤ 2 ^ 24 := by
  have c := rows_counted ρ h
  have := c.N; have := c.holders.2 j; have := sentOf_le h j (ρ.N + 1); have := (rows_sized h).k
  unfold lenAt; split <;> omega
theorem mem_held {i m : ℕ} : m ∈ ρ.held i ↔ m < ρ.holders.length ∧ i ∈ ρ.holders[m]! := by
  rw [Row.held, mem_holding]; simp
theorem held_nodup (ρ : Row) (i : ℕ) : (ρ.held i).Nodup := (holding_sorted _ _).imp fun h => h.ne
theorem flat_parts {b : Bytes} {n : ℕ} {l : List ℕ} {f : ℕ → Bytes} (hb : b.length = n * l.length)
    (h : ∀ a < l.length, part b (n * a) n = f l[a]!) : b = l.flatMap f := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons m l ih =>
    have h0 := h 0 (by simp)
    simp only [List.length_cons, Nat.mul_succ] at hb
    rw [List.flatMap_cons, ← ih (b := b.drop n) (by simp; omega) fun a ha => ?_]
    · rw [show f m = b.take n by simpa [part] using h0.symm, List.take_append_drop]
    · have := h (a + 1) (by simpa using ha)
      simpa [part, Nat.mul_succ, Nat.add_comm] using this
end
theorem IsBoard.row (h : IsBoard φ bx t) : t.d.ρ ∈ rows := h.d.row.1
theorem IsBoard.N (h : IsBoard φ bx t) : 2 ≤ t.d.ρ.T ∧ t.d.ρ.T < t.d.ρ.N ∧ t.d.ρ.N ≤ 19 :=
  ⟨by have := h.d.row.sizes.T; omega, h.d.row.counted.N⟩
theorem IsBoard.k (h : IsBoard φ bx t) : 6 ≤ t.d.ρ.k ∧ t.d.ρ.k ≤ 8 ∧ t.d.ρ.l + 1 = t.d.ρ.k ∧ t.d.ρ.nP = 256 * t.d.ρ.k :=
  ⟨h.d.row.sizes.k.1, h.d.row.sizes.k.2.1, h.d.row.sizes.k.2.2, rfl⟩
theorem Core.held_le (h : Core φ y u) : u.held.length ≤ 18564 := (rows_counted _ h.board.row).holders.2 _
theorem Core.held_len (h : Core φ y u) : y.held.val.length = u.held.length := by rw [← h.held, nats_length]
theorem Core.held_at (h : Core φ y u) {a : ℕ} (ha : a < u.held.length) : (y.held.val[a]!).val = u.held[a]! := by
  rw [← h.held, getElem!_pos y.held.val a (h.held_len ▸ ha), getElem!_pos _ a (by rw [h.held]; exact ha)]; simp [nats]
theorem IsRun.common {k} (h : IsRun φ k y u) (hk : 3 ≤ k) : bytes y.seeds.val = u.common :=
  flat_parts (by rw [bytes_length, h.lens.2]) fun a ha => h.seeds a ha (.inl hk)
/-- A new board keeps the rest of a run. -/
theorem IsRun.board' {k} (h : IsRun φ k y u) {bx t} (hb : IsBoard φ bx t) (e : t.d = u.t.d) :
    IsRun φ k { y with run := bx } { u with t := t } := by
  obtain ⟨d, vs, bs⟩ := t
  subst e
  exact ⟨⟨hb, h.seed, h.party, h.root, h.held, h.lens⟩, h.pairs, h.seeds, h.opening, h.mine, h.pledge⟩

theorem over_spec (h : IsBoard φ bx t) : transcript.Transcript.over bx ⦃ a => bytes a.val = t.under φ ⦄ := by
  unfold transcript.Transcript.over Board.under
  have e := h.round.1
  split_ifs with c c' c'
  · exact (spec_ok _).2 (h.record (by omega)).2.2
  · exact absurd (by rw [← e, c]; rfl) c'
  · exact absurd (UScalar.eq_of_val_eq (show bx.round.val = (8#u8).val from e.trans c')) c
  · exact (spec_ok _).2 h.view
theorem draw_spec (C : Computes φ) (h : bytes y.root.val = u.run) (s : Slice U8) (title : String) (hs : bytes s.val = ascii title)
    (n : U64) : keygen.KeyGen.draw y s n ⦃ a => bytes a.val = u.draw φ title n.val ⦄ := by
  unfold keygen.KeyGen.draw
  refine spec_bind (C.draw _ s n 32#usize (by simp)) fun w hw => ?_
  have l := length_of hw
  rw [HW_length] at l
  refine spec_mono (cut_spec _ _ _ (by simp [l])) fun a ha => ?_
  rw [ha, bytes_part, deref_val, hw, h, hs]
  exact List.take_of_length_le (le_of_eq (HW_length _ _ _))
theorem own_pair_spec {N : ℕ} (hl : y.pairs.val.length = 32 * N) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ N) :
    keygen.KeyGen.pair y j ⦃ a => bytes a.val = part (bytes y.pairs.val) (32 * (j.val - 1)) 32 ⦄ := by
  unfold keygen.KeyGen.pair
  have := usize_big; have := j.hBounds
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  refine spec_mono (cut_spec _ _ _ (by simp [hl]; omega)) fun a ha => ?_
  rw [ha, bytes_part, deref_val, h2, h1, hi]; rfl
theorem set_at {v : List U64} {L : List Parties} (h : AreSets v L) {m : ℕ} (hm : m < L.length) : IsSet v[m]! L[m]! := by
  have e := h.length_eq
  rw [getElem!_pos v m (by omega), getElem!_pos L m hm]
  exact h.get (by omega) hm
theorem deals_spec (h : Core φ y u) (a : Usize) (ha : a.val < u.held.length) :
    keygen.KeyGen.deals y a ⦃ b => b = true ↔ u.Deals u.held[a.val]! ⦄ := by
  unfold keygen.KeyGen.deals
  have m := mem_held.1 (get_mem ha)
  refine spec_bind (vec_index _ a (h.held_len ▸ ha)) fun i hi => ?_
  have ei : i.val = u.held[a.val]! := by rw [hi, h.held_at ha]
  refine spec_bind (vec_index _ i (by rw [h.board.holders.length_eq, ei]; exact m.1)) fun s hs => ?_
  refine spec_bind (least_spec (S := u.t.d.ρ.holders[u.held[a.val]!]!) (by rw [hs, ei]; exact set_at h.board.holders m.1)
    (List.ne_nil_of_mem m.2)) fun l hl => ?_
  rw [spec_ok, decide_eq_true_iff, UScalar.eq_equiv, hl, h.party.1, Run.Deals]
  have := h.party.2.1
  cases u.t.d.ρ.holders[u.held[a.val]!]! <;> simp; omega
theorem entry_spec (C : Computes φ) (h : Core φ y u) (v : alloc.vec.Vec U8) {b : Bytes} (hv : Same v b) (hb : b.length ≤ 2 ^ 25) :
    keygen.KeyGen.entry y v ⦃ r y' => y' = { y with mine := v } ∧
      Gives (fun m z => Same m z.2 ∧ z.1 = { u with mine := b }) r (u.entry φ b) ⦄ := by
  unfold keygen.KeyGen.entry Run.entry
  simp only [ct.open_slice, wipe.Wiped.new, lift, bind_tc_ok]
  refine spec_bind (C.subSeed _ _) fun id hid => ?_
  refine spec_bind (over_spec h.board) fun a ha => ?_
  refine spec_bind (C.entry _ _ _ _ _) fun sg hs => ?_
  refine spec_bind (draw_spec (u := u) C h.root _ "sig" (by rw [Array.val_to_slice]; decide) _) fun w hw => ?_
  refine spec_bind (C.sign _ _ _ _ (by rw [context_val.2]; norm_num)) fun o ⟨ho, eo⟩ => ?_
  have e : φ.sign (identitySeed φ u.seed) (ascii "rime-wider/keygen") (u.t.d.signed φ (u.t.under φ) u.t.round u.i b)
      (u.draw φ "sig" u.t.round) = o.map (bytes ·.val) := by
    rw [eo, hid, context_val.1, Array.val_to_slice sg, hs, hw, h.seed, ha, h.board.d.did, h.board.round.1, h.party.1, deref_val, hv]
    simp only [core.convert.num.FromU64U8.from_val_eq, h.board.round.1, Array.val_to_slice]
    rfl
  rw [e]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, rfl⟩
  | some sig =>
    have l : (bytes sig.val).length = 4627 := by rw [bytes_length]; exact ho sig rfl
    exact spec_bind (join_bytes (deref_bytes hv) (deref_bytes rfl) (by omega)) fun r hr => (spec_ok _).2 ⟨rfl, hr, rfl⟩
theorem mark_spec (C : Computes φ) (hp : bytes y.pledge.val = u.pledge) (hr : y.run.round.val = u.t.round) :
    keygen.KeyGen.mark y ⦃ a => bytes a.val = u.mark φ ⦄ := by
  unfold keygen.KeyGen.mark
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_short "mark" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes hp) (by rw [arr_length hp]; simp)) fun f1 h1 => ?_
  refine spec_bind (part_short h1 (b := le 1 u.t.round) (by rw [← hr, le_one]; rfl) (by simp)) fun f2 h2 => ?_
  exact public_spec C h2.1 _
theorem lists_spec (y : keygen.KeyGen) (l1 : y.run.holders.val.length ≤ 2 ^ 16) (l2 : y.held.val.length ≤ 2 ^ 16) : keygen.KeyGen.lists y ⦃ r =>
    bytes r.val = y.run.holders.val.flatMap (le 8 ·.val) ++ y.held.val.flatMap (le 8 ·.val) ∧ r.val.length ≤ 2 ^ 20 ⦄ := by
  have := usize_big
  unfold keygen.KeyGen.lists
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U8 => bytes v.val = y.run.holders.val.flatMap (le 8 ·.val) ∧
    v.val.length = 8 * y.run.holders.val.length) ?_ fun v ⟨hv, lv⟩ => ?_
  · unfold keygen.KeyGen.lists_loop0
    refine index_loop _ (fun k (z : alloc.vec.Vec U8) => bytes z.val = (y.run.holders.val.take k).flatMap (le 8 ·.val) ∧
      z.val.length = 8 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro p it it' z hp e ⟨hz, lz⟩
      have hp : p.val < y.run.holders.val.length := by simpa using hp
      simp only [keygen.KeyGen.lists_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (vec_index _ p hp) fun m hm => ?_
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hr]; simp; omega⟩
      rw [hr, bytes_append, hz, Array.val_to_slice, u64_to_le, hm, List.take_succ_eq_append_getElem hp, List.flatMap_append,
        List.flatMap_singleton, getElem!_pos y.run.holders.val _ hp]
    · rintro it it' z e ⟨hz, lz⟩
      simp only [keygen.KeyGen.lists_loop0.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp)] at hz
      exact (spec_ok _).2 ⟨_, rfl, hz, by simpa using lz⟩
  unfold keygen.KeyGen.lists_loop1
  refine index_loop _ (fun k (z : alloc.vec.Vec U8) => bytes z.val = bytes v.val ++ (y.held.val.take k).flatMap (le 8 ·.val) ∧
    z.val.length = v.val.length + 8 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' z hp e ⟨hz, lz⟩
    have hp : p.val < y.held.val.length := by simpa using hp
    simp only [keygen.KeyGen.lists_loop1.body, e, bind_tc_ok, lift]
    refine spec_bind (vec_index _ p hp) fun m hm => ?_
    have em : (UScalar.cast .U64 m).val = m.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (m.hBounds.trans_le (Nat.pow_le_pow_right (by decide) (by
        show System.Platform.numBits ≤ 64; cases System.Platform.numBits_eq <;> omega)))
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hr]; simp; omega⟩
    rw [hr, bytes_append, hz, Array.val_to_slice, u64_to_le, em, hm, List.take_succ_eq_append_getElem hp, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc, getElem!_pos y.held.val _ hp]
  · rintro it it' z e ⟨hz, lz⟩
    simp only [keygen.KeyGen.lists_loop1.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp), hv] at hz
    exact (spec_ok _).2 ⟨_, rfl, hz, by simp at lz; omega⟩
theorem guard_reads (C : Computes φ) (y : keygen.KeyGen) (r : alloc.vec.Vec U8) (er : y.run.d.row.record = ok r) (lr : r.length ≤ 2 ^ 10)
    (lp : y.pairs.length ≤ 2 ^ 10) (ls : y.seeds.length ≤ 2 ^ 20) (l1 : y.run.holders.length ≤ 2 ^ 16) (l2 : y.held.length ≤ 2 ^ 16) :
    keygen.KeyGen.waiting y ⦃ (bytes ·.val = φ.H "guard" (guardParts y (bytes r.val)) 32) ⦄ := by
  have lr : r.val.length ≤ 2 ^ 10 := lr
  have lp : y.pairs.val.length ≤ 2 ^ 10 := lp
  have ls : y.seeds.val.length ≤ 2 ^ 20 := ls
  unfold keygen.KeyGen.waiting
  simp only [lift, bind_tc_ok, full, er]
  refine spec_bind (h_short "guard" (by rw [Array.val_to_slice]; decide) (by simp)) fun f h => ?_
  refine spec_bind (part_short h (arr_bytes rfl) (by simp)) fun f h => spec_bind (word_short h y.i rfl) fun f h => ?_
  refine spec_bind (part_short h (b := le 1 y.run.round.val) (by rw [le_one]; rfl) (by simp)) fun f h => ?_
  iterate 7 refine spec_bind (part_short h (arr_bytes rfl) (by simp)) fun f h => ?_
  refine spec_bind (part_short h (deref_bytes rfl) (by rw [bytes_length]; omega)) fun f h => ?_
  refine spec_bind (lists_spec y l1 l2) fun v ⟨hv, lv⟩ => ?_
  refine spec_bind (part_short h (deref_bytes hv) (by rw [← hv, bytes_length]; omega)) fun f h => ?_
  iterate 2 refine spec_bind (part_short h (deref_bytes rfl) (by rw [bytes_length]; omega)) fun f h => ?_
  exact secret_spec C h.1 _
/-- A run that takes its guard. -/
theorem seal_spec (C : Computes φ) (h : Core φ y u) : keygen.KeyGen.waiting y ⦃ w => Sealed { y with guard := w } ⦄ := by
  obtain ⟨r, er, -, lr⟩ := spec_imp_exists (RimeEarned.record_spec h.board.d.row.first)
  have := h.board.N; have := h.held_le; have := h.lens
  obtain ⟨w, e, -⟩ := spec_imp_exists (guard_reads C y r er lr (by show y.pairs.val.length ≤ _; omega) (by show y.seeds.val.length ≤ _; omega)
    (by show y.run.holders.val.length ≤ _; rw [h.board.holders.length_eq]; have := (rows_counted _ h.board.row).holders.1; omega)
    (by show y.held.val.length ≤ _; rw [h.held_len]; omega))
  rw [e]; exact (spec_ok _).2 e
theorem IsRun.sealed {k} (h : IsRun φ k y u) (w) : IsRun φ k { y with guard := w } u :=
  ⟨⟨h.board, h.seed, h.party, h.root, h.held, h.lens⟩, h.pairs, h.seeds, h.opening, h.mine, h.pledge⟩
theorem guarded_eq {k} (e : keygen.KeyGen.waiting y = ok k) :
    keygen.KeyGen.guarded y = ok (if k = y.guard then .Ok () else .Err .Fault) := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (same_spec k.to_slice y.guard.to_slice)
  unfold keygen.KeyGen.guarded
  simp only [e, full, bind_tc_ok, eb]
  by_cases c : k = y.guard
  · rw [if_pos (hb.2 (by rw [c])), if_pos c]
  · rw [if_neg fun d : b = true => c (Aeneas.Std.Array.ext _ _ (by simpa using hb.1 d)), if_neg c]
/-- An entry that waits. -/
theorem pending_of (C : Computes φ) (h : IsRun φ u.t.round y u) (hr : u.t.round ≤ 7 ∧ (u.t.round = 7 → 736 * u.t.d.ρ.k ≤ u.mine.length) ∧ Sealed y)
    {m : alloc.vec.Vec U8} {b} (hm : Same m b) :
    (runs φ).pending φ ⟨y, m⟩ (u, b) :=
  ⟨mark_spec C h.pledge h.board.round.1, spec_bind (vec_bytes (deref_bytes hm)) fun _ e => (spec_ok _).2 ⟨⟨h, hr⟩, e⟩⟩
end Refine.RimeEarned.Pieces.Keygen
