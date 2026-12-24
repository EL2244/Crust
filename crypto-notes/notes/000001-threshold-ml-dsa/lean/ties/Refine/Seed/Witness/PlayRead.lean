import Refine.Seed.Witness.Run
import Refine.Seed.Proof.SessionTop

/-! # The honest run in the session's game, as the machine reads it

On a draw y of the game, with one process ρ j for each party j, the states and posts of the honest run in closed form,
the replies that seal them, and the round that a delivery of these replies gives. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.Play

open Aeneas Aeneas.Std varve Classical Finset Common Refine.Seed.Session Refine.Seed.Session.Proof
open Refine.Seed.SessionTop
open Refine.Seed.SessionTop.Proof.Cells (qz ez Good Back back good_post readUp)
open _root_.Seed.Session (Member Post Joins Inbox dom members dealers missing)
open _root_.Seed.Session.Real (joinList)
open _root_.Seed.Uq (Poly)
open Honest (stateAt postAt Gets all)
attribute [local irreducible] rising

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} (ρ : F → Pr) (y : CDraws st G)

/-- The joins, each process's surroundings, and the states and posts of the run. -/
def joined : Joins (F := F) (τ st G) := fun j =>
  if j ∈ party st then some (((kem G).keygen (y.1.1.1 (.inl (ρ j)))).1, .inl (ρ j)) else none
def envs (j : F) := ez y.1.2 y.1.1 (ρ j) (joined ρ y)
abbrev state (k : ℕ) (j : F) := stateAt (qz y.1.2 y.1.1) (envs ρ y) k j
abbrev post (k : ℕ) (j : F) := postAt (qz y.1.2 y.1.1) (envs ρ y) k j
/-- The signature on the post of round k + 1, or none if ML-DSA gives up. -/
def signature (k : ℕ) (j : F) : Option (List ℕ) :=
  signWith G y.2.1 (toSign (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y (k + 1) j) (ρ j) (post ρ y k j))
/-- No call of this run fails by chance: ML-KEM decapsulates each ciphertext of the dealings to its key, and ML-DSA makes
the keys of each process and the 8n signatures. -/
def Lucky : Prop := Honest.Exact (qz y.1.2 y.1.1) (envs ρ y) ∧
  ∀ j ∈ party st, joinKey st G (keysOf G y.2.1) (ρ j) ≠ none ∧ ∀ k < 8, (signature ρ y k j).isSome
variable (G) in
/-- A signature passes under the key that goes with its signing key, and one of a lasting key has 3,309 bytes. -/
def Sound : Prop :=
  (∀ s c m r, ∀ x ∈ G.base.sign (G.lasting s).1 c m r, x.length = 3309 ∧ G.base.verify (G.lasting s).2 c m x) ∧
  ∀ s, ∀ a ∈ G.base.phasePair s, ∃ v ∈ G.base.phaseKey a.2, ∀ c m r, ∀ x ∈ G.base.sign a.1 c m r, G.base.verify v c m x

abbrev head (k : ℕ) (j : F) := SessionTop.headOf (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y (k + 1) j) (ρ j) (post ρ y k j)
abbrev pieces (k : ℕ) (j : F) := partsOf (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y (k + 1) j) (ρ j) (post ρ y k j)
abbrev calls (k : ℕ) (j : F) := reading (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y k j)
abbrev body (k : ℕ) (j : F) := bodyBytes (calls ρ y (k + 1) j) st (SessionTop.proc G (ρ j) 0) (down (keysOf G y.2.1) y.1.2
  (state ρ y (k + 1) j)) (bodyDown (keysOf G y.2.1) y.1.2 (dom (p := model st) () (state ρ y (k + 1) j).joins)
    (G.point (ρ j)) (post ρ y k j).2.1)
def reply (k : ℕ) (j : F) : List ℕ := Log.replyOf (head ρ y k j) ((signature ρ y k j).getD []) (pieces ρ y k j)

variable {ρ y}
theorem joins_eq : Honest.joins (qz y.1.2 y.1.1) (envs ρ y) = joined ρ y := funext fun j => by
  unfold Honest.joins all joined
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl
theorem number_at (k : ℕ) (j : F) : number (state ρ y k j).last = if k ≤ 3 then k else min (k + 2) 10 := by
  rw [Honest.last_at]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | (rw [if_neg (by omega), min_eq_right (by omega)]; rfl)
theorem dom_joins {k : ℕ} (hk : 2 ≤ k) (j : F) : dom (p := model st) () (state ρ y k j).joins = party st := by
  rw [Honest.joins_at, if_neg (by omega)]; exact Honest.dom_all (e := envs ρ y) _
theorem dom_counted {k : ℕ} (hk : 4 ≤ k) (j : F) : dom (p := model st) () (state ρ y k j).counted = party st := by
  rw [Honest.counted_at, if_neg (by omega)]; exact Honest.dom_all (e := envs ρ y) _
theorem calls_eq (k : ℕ) (i j : F) : calls ρ y k i = calls ρ y k j := by
  have a : (calls ρ y k i).post = (calls ρ y k j).post := funext fun _ => funext fun _ => funext fun _ =>
    SessionTop.Proof.Machine.post_same (fun _ => by rw [Honest.joins_at, Honest.joins_at])
      fun _ => by rw [Honest.counted_at, Honest.counted_at]
  have b : (calls ρ y k i).part = (calls ρ y k j).part := by
    by_cases c : number (state ρ y k j).last < 7
    · exact SessionTop.Proof.Machine.part_early (by rw [number_at] at c ⊢; exact c) c
    · exact SessionTop.Proof.Machine.part_late (by rw [number_at] at c ⊢; omega) (by omega)
        (by rw [Honest.counted_at, Honest.counted_at])
  unfold calls reading at a b ⊢
  dsimp only at a b
  rw [a, b]

omit [Fintype Pr] in
theorem body_rest {H : Calls} {π : Process} {m : Member (model st) (types st)} {i x u} (h : bodyOf H st π m i x = some u) :
    (m.last = some .deal → ∃ P : Prop, u.2.1 = x.part.map (partOf st P)) ∧
    u.2.2 = if m.last = some .spread ∧ ¬ (x.parts = [] ∧ x.body = []) then
      (x.part.bind (unpackF · (width st #(dealers (env H st π) m)))).map (columns st) else none := by
  unfold bodyOf at h
  rcases hl : m.last with _ | s
  · rw [hl] at h; cases h
  cases s <;> rw [hl] at h <;> dsimp only at h <;> (try split_ifs at h) <;>
    first
      | (cases h; exact ⟨nofun, (if_neg fun c => c.2 ‹_›).symm⟩)
      | (cases h; exact ⟨nofun, (if_pos ⟨rfl, ‹_›⟩).symm⟩)
      | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨fun _ => ⟨_, rfl⟩, (if_neg fun c => nomatch c.1).symm⟩)
      | (cases h; exact ⟨nofun, (if_neg fun c => nomatch c.1).symm⟩)

variable (ok : Ok st G) (hρ : ∀ j ∈ party st, G.point (ρ j) = j)
include ok

theorem fits : Honest.Fits (qz y.1.2 y.1.1) (envs ρ y) {u | ∀ c : Columns st, width st #(party st) ≤ c.val → u c = 0} :=
  have f := Witness.fits (H := G.base) (o := 0) (sd := 0) ok.2.1
  { many := f.many, zero := f.zero, streamed := f.streamed, low := f.low, coin := f.coin, col := f.col
    slice := fun j i c h => by
      rw [Honest.sliceAt, Finset.sum_apply]
      refine sum_eq_zero fun l _ => ?_
      have z : ∀ (x : _root_.Seed.Session.Entries (model st)) (l : Fin (st.f.val + 1)), flat st (party st) x l c = 0 :=
        fun x l => by rw [flat, LinearMap.pi_apply, LinearMap.pi_apply, if_neg (not_lt.2 h), LinearMap.zero_apply]
      exact mul_eq_zero_of_right _ (z _ l) }

include hρ
theorem env_eq {j : F} (hj : j ∈ party st) : Honest.E (envs ρ y) j = envs ρ y j := by
  have : (envs ρ y j).me = j := hρ j hj
  unfold Honest.E
  conv_lhs => rw [← this]
  rw [this]
  show _ = { envs ρ y j with me := (envs ρ y j).me }
  rw [this]
  rfl

omit hρ in
theorem ring_pass {H : Calls} {l : List F} (hl : l.length ≤ st.n.val) {x : F → Option mldsa.verify.PublicKey}
    {v : F → mldsa.verify.PublicKey}    (h : ∀ j ∈ l, x j = some (v j)) {j : F} (hj : j ∈ l) (c m s) :
    Log.signedBy H.toCalls (ringOf (present l x)) j.val c m s = H.verify (v j) c m s := by
  have fit : ∀ {α : Type} (g : F → α), (vec (l.map g)).val = l.map g := fun g => SessionTop.Proof.Machine.vec_val
    (SessionTop.Proof.Machine.fits ok (by rw [List.length_map]; have := ok.2.1.2.1; omega))
  rw [present_total _ _ v h]
  refine lookup ?_ ?_ hj c m s
  · show Rust.nats (vec _).val = _
    rw [List.map_map, fit, Rust.nats, List.map_map]
    exact List.map_congr_left fun a _ => SessionTop.Proof.Wrap.word_val a
  · show (vec _).val = _
    rw [List.map_map, fit]; rfl

/-- The digest that i signs in round k + 1. -/
abbrev signed (ρ : F → Pr) (y : CDraws st G) (k : ℕ) (i : F) : Dig :=
  (calls ρ y (k + 1) i).post (digestOf G (post ρ y k i).1) (G.point (ρ i)).val (head ρ y k i)

variable (hS : Sound G) {i j : F} {k : ℕ} (hi : i ∈ party st)
include hS hi
theorem lasting_pass (hk : k = 0 ∨ k = 7) {H : Calls} (hv : H.verify = G.base.verify) : ∀ s ∈ signature ρ y k i,
    s.length = 3309 ∧ Log.signedBy H.toCalls (lastingRing (st := st) (keysOf G y.2.1)) i.val Log.context
      (Log.bytesOf (signed ρ y k i)) s := fun s hs => by
  have e : signature ρ y k i = G.base.sign (G.lasting (y.2.1 (.inr ((model st).party () (G.point (ρ i)))))).1 Log.context
      (Log.bytesOf (signed ρ y k i)) (G.hedge (ρ i) (number (state ρ y (k + 1) i).last)) := by
    rcases hk with rfl | rfl <;> rfl
  rw [e, hρ i hi] at hs
  obtain ⟨a, b⟩ := hS.1 _ _ _ _ s hs
  refine ⟨a, ?_⟩
  refine (ring_pass ok parties_length.le (v := fun j => (G.lasting (y.2.1 (.inr ((model st).party () j)))).2)
    (fun _ _ => rfl) ((mem_parties ok.2.1.2.1).2 hi) ..).trans ?_
  rw [hv]
  exact b

theorem phase_pass (hL : Lucky ρ y) (h0 : 0 < k) (h7 : k < 7) : ∀ s ∈ signature ρ y k i,
    Log.signedBy (calls ρ y (k + 1) j).toCalls (ringOf (present (rising (dom (p := model st) () (state ρ y (k + 1) j).joins))
      fun l => (joinsDown (keysOf G y.2.1) (state ρ y (k + 1) j).joins l).bind fun x => G.base.phaseKey (x.2.take 2592)))
      i.val Log.context (Log.bytesOf (signed ρ y k i)) s := fun s hs => by
  have pair : ∀ l ∈ party st, ∃ a ∈ G.base.phasePair (y.2.1 (.inl (ρ l))), ∃ v ∈ G.base.phaseKey a.2,
      (∀ c m r, ∀ x ∈ G.base.sign a.1 c m r, G.base.verify v c m x) ∧
      (unname st G (keysOf G y.2.1) (.inl (ρ l))).take 2592 = a.2 := fun l hl => by
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (hL.2 l hl).1
    have e := hu
    rw [SessionTop.Proof.Machine.joinKey_eq ok] at e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, hv, g⟩ := hS.2 _ a ha
    have len := ok.2.2.1.2.2.1 _ a ha
    refine ⟨a, ha, v, hv, g, ?_⟩
    show ((joinKey st G (keysOf G y.2.1) (ρ l)).getD []).take 2592 = _
    rw [hu, Option.getD_some]
    split_ifs at e
    · rw [← Option.some.inj e, List.take_of_length_le len.le]
    · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact List.take_left' len
  have : Nonempty (ext.SigningKey × List ℕ) := ⟨(pair i hi).choose⟩
  have : Nonempty mldsa.verify.PublicKey := ⟨(G.lasting 0).2⟩
  choose! a ha v hv g using pair
  have e : signature ρ y k i = ((G.base.phasePair (y.2.1 (.inl (ρ i)))).map (·.1)).bind (G.base.sign · Log.context
      (Log.bytesOf (signed ρ y k i)) (G.hedge (ρ i) (number (state ρ y (k + 1) i).last))) := by
    interval_cases k <;> rfl
  rw [e, show G.base.phasePair _ = _ from ha i hi] at hs
  rw [dom_joins (by omega), ring_pass ok (by rw [rising_length, (sizes ok.2.1).1]) (v := v) (fun l hl => ?_) (mem_rising.2 hi)]
  · exact (g i hi).1 _ _ _ s hs
  · have hl := mem_rising.1 hl
    rw [Honest.joins_at, if_neg (by omega), joins_eq, joinsDown, joined, if_pos hl]
    exact (congrArg G.base.phaseKey (g l hl).2).trans (hv l hl)

omit hS hρ in
theorem sealed_parts : ∀ l, ∀ a ∈ (post ρ y 1 i).2.2.1 l, a.1.isSome := fun l a ha => by
  rw [Honest.parts_fst (q := qz y.1.2 y.1.1) (e := envs ρ y) l i a ha]
  exact SessionTop.Proof.Cells.Back.encaps_some (SessionTop.Proof.Cells.Back.valid_key ok _) _

omit hS hρ in
/-- The bodies and parts of the run are short. -/
theorem small (hL : Lucky ρ y) (hk : k < 8) : (body ρ y k i).length < 2 ^ 30 ∧
    ((pieces ρ y k i).length = 0 ∨ (pieces ρ y k i).length = st.n.val) ∧ ∀ p ∈ pieces ρ y k i, p.length < 2 ^ 30 := by
  have hs := ok.2.1
  obtain ⟨hn, -, hf, -⟩ := setup_sizes hs
  have dealers' : ∀ k, 4 ≤ k → #(dealers (env (calls ρ y k i) st (SessionTop.proc G (ρ i) 0))
      (down (keysOf G y.2.1) y.1.2 (state ρ y k i))) = st.n.val := fun k hk => by
    rw [SessionTop.Proof.Cells.Back.dealers_down, dom_counted hk, (sizes hs).1]
  interval_cases k
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (hL.2 i hi).1
    show (ofBlock _ ++ (joinKey st G (keysOf G y.2.1) (ρ i)).getD []).length < _
    rw [List.length_append, SessionTop.Proof.Cells.Back.ofBlock_length, hu, Option.getD_some,
      (SessionTop.Proof.Cells.Back.joinKey_spec ok hu).1, vkLen]
    split_ifs <;> omega
  · refine ⟨?_, .inr (List.length_map _ |>.trans parties_length), fun p hp' => ?_⟩
    · show (packF (responses _ _ _).flatten).length < _
      rw [packF_length, responses, ← List.flatMap_def, flatMap_const _ _ 36 fun _ _ => blind_length _, List.length_cons,
        following_length]
      unfold packedLen; omega
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hp'
      refine part_small hs _ fun w hw => ?_
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (sealed_parts ok hi l a ha)
      show (ctBytes a.1).length = _
      rw [hb, SessionTop.Proof.Cells.Back.ctBytes_some, SessionTop.Proof.Cells.Back.ofBlock_length]
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (List.flatMap _ _).length < _
    rw [flatMap_const _ _ 49 fun i _ => by split <;> simp [bytesOf_length], rising_length,
      SessionTop.Proof.Cells.Back.members_down, dom_joins (by omega), (sizes hs).1]
    omega
  · exact ⟨by show ([] : List ℕ).length < _; simp, .inl rfl, fun _ hp => by cases hp⟩
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (packF _).length < _
    rw [packF_length, coin_length]; decide
  · refine ⟨?_, .inr (List.length_map _ |>.trans parties_length), fun p hp' => ?_⟩
    · show (packF (shownList (missing _ _) _)).length < _
      rw [SessionTop.Proof.Cells.Back.missing_down _ _ (Honest.E (envs ρ y) i) rfl, Honest.missing_of _ _ rfl, shownList,
        rising_empty, List.flatMap_nil]
      decide
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hp'
      rw [dealers' _ (by omega)]; exact slice_small hs _
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (sliceBytes _ _).length < _
    rw [dealers' _ (by omega)]; exact slice_small hs _
  · exact ⟨by show (Log.bytesOf _).length < _; rw [bytesOf_length]; omega, .inl rfl, fun _ hp => by cases hp⟩

omit hS hρ in
theorem head_short (hL : Lucky ρ y) (hk : k < 8) : (head ρ y k i).length < 2 ^ 31 := by
  obtain ⟨a, b, -⟩ := small ok hi hL hk
  have := ok.2.1.2.1
  show (Log.headOf _ _ (body ρ y k i) (pieces ρ y k i)).length < _
  rw [Log.Proof.headOf_eq, List.length_append, List.length_append, Log.Proof.flat_length, List.length_map]
  simp only [List.length_cons, List.length_nil]
  omega

omit hi in
/-- A member reads the posts of the round before from the delivery of their replies. -/
theorem gets (hL : Lucky ρ y) (hk : k < 7) (hj : j ∈ party st)
    (hB : ∀ i ∈ party st, Back (keysOf G y.2.1) y.1.2 y.2.2 y.1.1 (ρ i) (state ρ y (k + 1) i) (post ρ y k i))
    (hb : ∀ i ∈ party st, ∀ v ∈ reply ρ y k i, v < 256) :
    ∃ ms ∈ messages (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y (k + 1) j) (ρ j) (digestOf G (post ρ y k j).1)
      (Log.delivered ((parties st).map (reply ρ y k)) j.val),
      Gets (envs ρ y) (post ρ y k) j (inboxUp (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y (k + 1) j) (ρ j) ms) := by
  have hs := ok.2.1
  have hn := hs.2.1
  obtain ⟨j1, j2⟩ := (mem_committee hn).1 hj
  have hl : ((parties st).map (reply ρ y k)).length ≤ st.n.val := by rw [List.length_map, parties_length]
  have bytes : ∀ b ∈ (parties st).map (reply ρ y k), ∀ v ∈ b, v < 256 := fun b h => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact hb i ((mem_parties hn).1 hi)
  obtain ⟨hd, -⟩ := Log.Proof.delivered_framed (r := j.val) (by omega : st.n.val < 256) hl bytes rfl
  have last : (state ρ y (k + 1) j).last ≠ none := fun c => by
    have := number_at (ρ := ρ) (y := y) (k + 1) j
    rw [c] at this
    split_ifs at this <;> simp [number] at this
  unfold messages
  dsimp only
  rw [if_neg last, hρ j hj]
  generalize hring : (if (state ρ y (k + 1) j).last = some .join then lastingRing (st := st) (keysOf G y.2.1) else _) = ring
  obtain ⟨ps, hp, trip⟩ := Log.Proof.round_trip (calls ρ y (k + 1) j).toCalls st.n.val ring (digestOf G (post ρ y k j).1)
    (number (state ρ y (k + 1) j).last) j.val _ (by omega) hl j1 j2 bytes
  refine ⟨_, Option.mem_map_of_mem _ hp, fun i hi => ?_, fun i hi => ?_⟩
  · have : Log.inbox _ ps i = none := Option.eq_none_iff_forall_not_mem.2 fun m hm => hi ((mem_committee hn).2
      (by have := (Log.Proof.posts_mean _ _ _ _ _ _ _ hd ps hp).2.2 i m hm; exact ⟨this.1, this.2.1⟩))
    rw [inboxUp, inboxOf, this]; rfl
  have hi : i ∈ party st := hi
  obtain ⟨i1, i2⟩ := (mem_committee hn).1 hi
  obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.1 ((hL.2 i hi).2 k (by omega))
  obtain ⟨-, h4, h5⟩ := small ok hi hL (k := k) (by omega)
  have eh : head ρ y k i = Log.headOf (calls ρ y (k + 1) j).toCalls (number (state ρ y (k + 1) j).last) (body ρ y k i)
      (pieces ρ y k i) := by
    rw [← calls_eq (k + 1) i j, Honest.last_at (k + 1) j, ← Honest.last_at (q := qz y.1.2 y.1.1) (e := envs ρ y) (k + 1) i]; rfl
  have ec : (post ρ y k i).1 = (post ρ y k j).1 :=
    (Honest.context_at k (by omega) i j).symm.trans (Honest.context_at k (by omega) j j)
  have ei : signed ρ y k i = Log.idOf (calls ρ y (k + 1) j).toCalls (digestOf G (post ρ y k j).1) i.val
      (number (state ρ y (k + 1) j).last) (body ρ y k i) (pieces ρ y k i) := by
    rw [signed, hρ i hi, ec, calls_eq (k + 1) i j, eh, Log.idOf, Nat.mod_eq_of_lt (by omega)]
  have short : Log.Short s := by
    have e := hs'
    obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact (ok.2.2.1.2.2.2.1 _ _ _ _ s e).trans (by norm_num)
  have got := trip (i.val - 1) (body ρ y k i) s (pieces ρ y k i)
    (by rw [List.getElem?_map, Params.parties_getElem? hs ((mem_parties hn).2 hi), Option.map_some, reply, hs', eh]; rfl) h4
    (by rw [← eh]; exact (head_short ok hi hL (by omega)).trans (by norm_num)) short
    (fun p hp => (h5 p hp).trans (by norm_num)) (by
      rw [Nat.sub_add_cancel i1, ← ei, ← hring]
      obtain rfl | k0 := Nat.eq_zero_or_pos k
      · rw [if_pos (show (state ρ y (0 + 1) j).last = some .join from rfl)]; exact (lasting_pass ok hρ hS hi (.inl rfl) rfl s hs').2
      · rw [if_neg (by rw [Honest.last_at]; interval_cases k <;> nofun)]
        exact phase_pass ok hρ hS hi hL k0 hk s hs')
  rw [Nat.sub_add_cancel i1, cast_val] at got
  have c1 : (head ρ y k i).getD 1 0 = (pieces ρ y k i).length := by
    rw [eh, Log.Proof.headOf_eq]; exact Nat.mod_eq_of_lt (by omega)
  have fl : ([number (state ρ y (k + 1) j).last, (pieces ρ y k i).length % 256] ++
      ((pieces ρ y k i).map (calls ρ y (k + 1) j).part).flatMap Log.bytesOf).length = 2 + 48 * (pieces ρ y k i).length := by
    rw [List.length_append, Log.Proof.flat_length, List.length_map]; rfl
  have up := (hB i hi).2.2.2.2 (state ρ y (k + 1) j) (ρ j) ⟨Log.idOf (calls ρ y (k + 1) j).toCalls (digestOf G (post ρ y k j).1)
      i.val (number (state ρ y (k + 1) j).last) (body ρ y k i) (pieces ρ y k i), (pieces ρ y k i).map (calls ρ y (k + 1) j).part,
      body ρ y k i, s, (pieces ρ y k i)[j.val - 1]?, false⟩ (by rw [Honest.last_at, Honest.last_at])
    (fun _ _ => by rw [Honest.joins_at, Honest.joins_at]) (fun _ _ => by rw [Honest.counted_at, Honest.counted_at])
    (by
      show _ = Log.digestsIn (head ρ y k i) ((head ρ y k i).getD 1 0)
      rw [c1, eh, Log.Proof.headOf_eq, ← List.length_map (calls ρ y (k + 1) j).part, Log.Proof.digestsIn_flat])
    (by
      show _ = (head ρ y k i).drop (2 + 48 * (head ρ y k i).getD 1 0)
      rw [c1, eh, Log.Proof.headOf_eq, List.drop_left' fl])
  rw [hρ i hi] at up
  obtain ⟨u, hu, eu⟩ := Option.map_eq_some_iff.1 up
  obtain ⟨r1, r2⟩ := body_rest hu
  have at_j : ∀ g : F → List ℕ, ((parties st).map g)[j.val - 1]? = some (g j) := fun g => by
    rw [List.getElem?_map, Params.parties_getElem? hs ((mem_parties hn).2 hj)]; rfl
  refine ⟨u.2.1.map fun a => (ctOf a.1, a.2), ?_, fun ne some' => ?_⟩
  · rw [inboxUp, inboxOf, got, Option.bind_some, hu, Option.map_some, eu, Option.filter_some, if_pos (by
      interval_cases k <;> rfl), r2]
    refine congrArg some (Prod.ext rfl (Prod.ext rfl ?_))
    dsimp only
    by_cases c : k = 5
    · subst c
      have e : pieces ρ y 5 i = (parties st).map fun l => sliceBytes st.n.val ((post ρ y 5 i).2.2.2 l) := by
        show (parties st).map _ = _
        rw [SessionTop.Proof.Cells.Back.dealers_down, dom_counted (by omega), (sizes hs).1]
      rw [if_pos ⟨rfl, fun c => by
        have := congrArg List.length c.1
        rw [List.length_map, e, List.length_map, parties_length] at this
        simp only [List.length_nil] at this
        omega⟩, SessionTop.Proof.Cells.Back.dealers_down, dom_counted (by omega), (sizes hs).1, e]
      rw [at_j, Option.bind_some]
      refine Params.slice_back hs ((sizes hs).1 ▸ (sizes hs).2.1) (by omega) _ fun w hw c hc => ?_
      rw [show (post ρ y 5 i).2.2.2 j = _ from Honest.all_pos (e := envs ρ y) _ hj] at hw
      cases hw
      exact (fits ok).slice i j c ((sizes hs).1 ▸ hc)
    · rw [if_neg fun a => c (by
        have := a.1
        rw [show (down _ _ (state ρ y (k + 1) j)).last = (state ρ y (k + 1) j).last from rfl, Honest.last_at] at this
        interval_cases k <;> first | rfl | cases this)]
      interval_cases k <;> first | rfl | exact absurd rfl c
  · by_cases c : k = 1
    · subst c
      obtain ⟨P, hP⟩ := r1 rfl
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 some'
      obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 (sealed_parts ok hi j a ha)
      have hc := SessionTop.Proof.Cells.Back.ofBlock_length b
      rw [hP, ha]
      show (Option.map _ (((parties st).map _)[j.val - 1]?)).map _ = _
      rw [at_j]
      dsimp only
      rw [ha, Option.map_some, Option.map_some, Option.map_some, hb', SessionTop.Proof.Cells.Back.ctBytes_some, partBytes,
        if_pos hc, partOf, if_pos (by rw [List.length_append]; omega), List.drop_left' hc, Params.restOf_restBytes hs]
      dsimp only
      rw [List.take_left' hc, SessionTop.Proof.Cells.Back.ctOf_ofBlock, ← hb']
    · interval_cases k <;> first | exact absurd rfl c | cases some'

omit hi hS in
/-- On these posts, the game's round gives the next state and post of the run. -/
theorem outcome_at (hL : Lucky ρ y) (hk : k < 8) (hj : j ∈ party st) {g : Ghost y.1.1} (h1 : g.σ.mem (ρ j) = state ρ y k j)
    (h2 : g.σ.book = {}) (h3 : g.spent = ∅) {b : List ℕ} (hb : k ≠ 0 →
      ∃ ms ∈ messages (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y k j) (ρ j) (digestOf G (post ρ y (k - 1) j).1) b,
        Gets (envs ρ y) (post ρ y (k - 1)) j (inboxUp (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y k j) (ρ j) ms)) :
    outcome (keysOf G y.2.1) y.1.2 y.2.2 (ρ j) g b = .post (state ρ y (k + 1) j) (post ρ y k j) := by
  unfold outcome contextAt
  dsimp only
  rw [h1, h2, h3, if_neg (by simp), if_neg fun c => (hL.2 j hj).1 c.2]
  obtain _ | k := k
  · rfl
  obtain ⟨ms, hms, gets⟩ := hb (by omega)
  have rd := Honest.rounds (fits ok) hL.1 hj (k + 1) hk fun _ => gets
  rw [env_eq ok hρ hj] at rd
  replace hms : messages (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y (k + 1) j) (ρ j) (digestOf G (post ρ y k j).1) b = some ms := hms
  have k7 : k < 7 := by omega
  have cx : _root_.Seed.Session.context (qz y.1.2 y.1.1) (ez y.1.2 y.1.1 (ρ j) (state ρ y (k + 1) j).joins)
      (state ρ y (k + 1) j) = (post ρ y k j).1 := by
    obtain rfl | k0 := Nat.eq_zero_or_pos k
    · rfl
    · have c := Honest.context_at (q := qz y.1.2 y.1.1) (e := envs ρ y) k (by omega) j j
      rw [env_eq ok hρ hj] at c
      rw [Honest.joins_at, if_neg (by omega), joins_eq]
      exact c
  have e : (if (state ρ y (k + 1) j).last = some .join then joinList (w := frame st G) ()
      (inboxUp (keysOf G y.2.1) y.1.2 y.2.2 (state ρ y (k + 1) j) (ρ j) ms) else (state ρ y (k + 1) j).joins) = joined ρ y := by
    obtain rfl | k0 := Nat.eq_zero_or_pos k
    · refine (if_pos rfl).trans (funext fun i => ?_)
      unfold _root_.Seed.Session.Real.joinList joined
      by_cases hi : i ∈ party st
      · obtain ⟨a, ea, -⟩ := gets.2 i hi
        rw [ea, if_pos hi]; exact if_pos hi
      · rw [gets.1 i hi, if_neg hi]
    · rw [if_neg (by rw [Honest.last_at]; interval_cases k <;> nofun), Honest.joins_at, if_neg (by omega), joins_eq]
  rw [show _root_.Seed.Session.context _ _ _ = _ from cx, hms]
  dsimp only
  rw [e, show _root_.Seed.Session.round _ (ez y.1.2 y.1.1 (ρ j) (joined ρ y)) _ _ = _ from rd]

end Refine.Seed.Witness.Play
