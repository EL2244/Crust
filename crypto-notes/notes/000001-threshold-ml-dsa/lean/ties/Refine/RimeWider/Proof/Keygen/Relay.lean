import Refine.RimeWider.Proof.Keygen.Eighth
import Refine.RimeWider.Statement.Sums
/-! # The relay -/
noncomputable section
namespace Refine.RimeWider.Relaying
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (slice_index)
open Late Lengths

/-! ## Entries in a reply -/
section
variable {φ : Fns} {ρ : Row} {r : ℕ} {v : List Bytes} (hl : v.length = ρ.N)
  (h : ∀ j ∈ ρ.parties, (v[j - 1]!).length = ρ.bodyLen φ r j + 4627)
include hl h
theorem flat_length : ∀ k ≤ ρ.N, (v.take k).flatten.length = ρ.entryAt φ r (k + 1)
  | 0, _ => by simp [Row.entryAt]
  | k + 1, hk => by
    have := h (k + 1) (mem_parties.2 ⟨by omega, hk⟩)
    rw [take_succ_get v (by omega), List.flatten_append, List.length_append, flat_length k (by omega),
      entryAt_succ r (show 1 ≤ k + 1 by omega)]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Nat.add_sub_cancel] at this ⊢
    omega
theorem flat_whole : v.flatten.length = ρ.entryAt φ r (ρ.N + 1) := by
  rw [← flat_length hl h ρ.N le_rfl, ← hl, List.take_length]
/-- The body and the signature of party j in the reply are those of its entry. -/
theorem flat_parts {j : ℕ} (hj : j ∈ ρ.parties) : cutAt φ ρ r v.flatten j = (v[j - 1]!).take (ρ.bodyLen φ r j) ∧
    part v.flatten (ρ.entryAt φ r j + ρ.bodyLen φ r j) 4627 = (v[j - 1]!).drop (ρ.bodyLen φ r j) := by
  have ⟨j1, j2⟩ := mem_parties.1 hj
  have lj := h j hj
  have e : v.flatten.drop (ρ.entryAt φ r j) = v[j - 1]! ++ (v.drop j).flatten := by
    have k := flat_length hl h (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at k
    have s : v = v.take (j - 1) ++ [v[j - 1]!] ++ v.drop j := by
      rw [← take_succ_get v (by omega), show j - 1 + 1 = j by omega, List.take_append_drop]
    conv_lhs => rw [s]
    rw [List.append_assoc, List.flatten_append, List.drop_left' k]; simp
  refine ⟨by rw [cutAt, part, e, List.take_append_of_le_length (by omega)], ?_⟩
  rw [part, ← List.drop_drop, e, List.drop_append_of_le_length (by omega), List.take_left' (by rw [List.length_drop]; omega)]
end
theorem blame_all {l : List ℕ} {p : ℕ → Prop} (h : ∀ j ∈ l, p j) : blame l p = .ok () := by
  rw [blame, List.find?_eq_none.2 fun j hj k => (of_decide_eq_true k : ¬ p j) (h j hj)]
theorem owned_at {v : List (alloc.vec.Vec U8)} {k : ℕ} (h : k < v.length) : (owned v)[k]! = bytes (v[k]!).val := by
  rw [getElem!_pos (owned v) k (by simpa [owned] using h), getElem!_pos v k h]; simp [owned]
theorem bodies_of_spec (v : Values) (h : ∀ b ∈ v.val, 4627 ≤ b.val.length) :
    keygen.bodies_of v ⦃ y => owned y.val = (owned v.val).map fun b => b.take (b.length - 4627) ⦄ := by
  have top := v.property
  unfold keygen.bodies_of keygen.bodies_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => o.val.length = k ∧
    owned o.val = (owned (v.val.take k)).map fun b => b.take (b.length - 4627)) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · rintro j it it' o hj e ⟨hl, ho⟩
    have hj : j.val < v.val.length := by simpa using hj
    simp only [keygen.bodies_of_loop.body, e, bind_tc_ok, SIGNATURE_val]
    refine spec_bind (slice_index _ _ hj) fun u hu => spec_bind (slice_index _ _ hj) fun u' hu' => ?_
    obtain rfl : u' = u := hu'.trans hu.symm
    have hu' : 4627 ≤ u'.val.length := hu ▸ h _ (get_mem hj)
    step as ⟨n, hn⟩
    rw [vec_len_val] at hn
    refine spec_bind (Describing.vec_to u' n (by omega)) fun s hs => spec_bind (to_vec_spec s) fun w hw => ?_
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', hl], ?_⟩
    rw [owned_take_succ _ hj, List.map_append, ← ho, ho', List.map_singleton, ← hu, bytes_length, ← bytes_take]
    simp only [owned, List.map_append, List.map_singleton, hw, hs, hn]
  · rintro it it' o e ⟨-, ho⟩
    simp only [keygen.bodies_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
/-- The entries of the round that is due, each of its length. -/
def Fitting (φ : Fns) (u : Run) (v : List Bytes) : Prop :=
  v.length = u.d.ρ.N ∧ ∀ j ∈ u.d.ρ.parties, (v[j - 1]!).length = u.d.ρ.bodyLen φ u.round j + 4627
theorem closed_spec {φ : Fns} {u : Run} (v : Values) (h : Fitting φ u (owned v.val)) :
    keygen.bodies_of v ⦃ y => Closed φ y.val { u with replies := u.replies ++ [(owned v.val).flatten] } u.round ⦄ := by
  have lv : v.val.length = u.d.ρ.N := by simpa [owned] using h.1
  refine spec_mono (bodies_of_spec v fun b hb => ?_) fun y hy => ?_
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have := h.2 (k + 1) (mem_parties.2 ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel, owned_at hk, bytes_length, getElem!_pos v.val k hk] at this
    omega
  unfold Closed
  rw [body_last]
  refine ⟨hy.trans (List.ext_getElem (by simp [h.1, Row.parties]) fun k h1 h2 => ?_), fun j hj => ?_⟩
  · have hk : k < (owned v.val).length := by simpa using h1
    have hj : k + 1 ∈ u.d.ρ.parties := mem_parties.2 ⟨by omega, by have := h.1; omega⟩
    have e := (flat_parts h.1 h.2 hj).1
    have l := h.2 _ hj
    rw [Nat.add_sub_cancel, getElem!_pos _ k hk] at e l
    simp only [List.getElem_map, Row.parties, List.getElem_range', one_mul, Nat.add_comm 1 k, e, l, Nat.add_sub_cancel]
  · show (cutAt φ u.d.ρ u.round _ j).length = _
    rw [(flat_parts h.1 h.2 hj).1, List.length_take, h.2 j hj]; exact min_eq_left (by omega)
/-- A further reply changes nothing that the relay has kept. -/
theorem kept_append {φ : Fns} {x : keygen.Relay} {u : Run} (h : Kept φ x u u.round) (b : Bytes) :
    Kept φ x { u with replies := u.replies ++ [b] } u.round := by
  refine ⟨h.setup, h.row, fun c => by rw [view_append u b (by omega)]; exact h.first c, fun c => ?_, fun c => ?_⟩
  · have k := h.toss c
    simp only [Run.salt, Run.rho] at k ⊢
    rwa [toss_congr (u := u) (u' := { u with replies := u.replies ++ [b] }) rfl (view_append u b (by omega))
      (body_append u b (by omega) (by omega)), view_append u b (by omega)]
  · unfold Posted
    rw [body_append u b (by omega) (by omega)]; exact h.posted c

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.Relay}
include hX
theorem takes_spec {t : Relay} (h : IsRelay φ x t) (j : U16) (e : Slice U8) :
    keygen.Relay.takes x j e ⦃ b => b = true ↔ t.Takes φ j.val (bytes e.val) ⦄ := by
  have big := usize_big
  have hs : IsSetup φ x.s t.d := h.kept.setup
  have hn : x.s.row.n.val = t.d.ρ.N := hs.row.sizes.2.2.1
  have hr := h.round.1
  have no {p : Prop} (c : ¬ p) : (ok false : Result Bool) ⦃ b => b = true ↔ p ⦄ := (spec_ok _).2 ⟨nofun, fun k => absurd k c⟩
  unfold keygen.Relay.takes Relay.Takes
  dsimp only
  by_cases c1 : j = 0#u16
  · rw [if_pos c1]; exact no fun k => by have := mem_parties.1 k.1; subst c1; simp at this
  rw [if_neg c1]
  by_cases c2 : j > x.s.row.n
  · rw [if_pos c2]; exact no fun k => by have := mem_parties.1 k.1; scalar_tac
  rw [if_neg c2]
  by_cases c3 : x.round > 8#u8
  · rw [if_pos c3]; exact no fun k => by have := k.2.1; scalar_tac
  rw [if_neg c3]
  have hj : j.val ∈ t.d.ρ.parties := mem_parties.2 ⟨by scalar_tac, by scalar_tac⟩
  have most := bodyLen_lt (φ := φ) hs.row.listed t.seen.round hj
  refine spec_bind (body_len_spec hs x.round j hj) fun n en => ?_
  rw [hr] at en
  rw [SIGNATURE_val]
  step as ⟨m, em⟩
  by_cases c4 : (e.len != m) = true
  · rw [if_pos c4]; exact no fun k => by have := k.2.2.1; rw [bytes_length] at this; scalar_tac
  rw [if_neg c4]
  have le : e.val.length = t.d.ρ.bodyLen φ t.seen.round j.val + 4627 := by scalar_tac
  refine spec_bind (Pₘ := fun a => bytes a.val = t.seen.under φ) ?_ fun a ea => ?_
  · unfold Run.under
    by_cases c : t.seen.round = 8
    · rw [if_pos (UScalar.eq_of_val_eq (by rw [hr, c]; rfl)), if_pos c]
      exact (spec_ok _).2 (h.kid c)
    · rw [if_neg fun k => c (by rw [← hr, k]; rfl), if_neg c]
      exact (spec_ok _).2 h.view
  refine spec_bind (Describing.range_to e n (by omega)) fun s es => spec_bind (hX.entry _ _ _ _ _) fun msg eg => ?_
  refine spec_bind (identity_spec hs.toIsKeys j hj) fun vk ek => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨sig, esig, _⟩
  refine spec_mono (hX.verify _ _ _ _) fun b eb => ?_
  rw [eb, ek, to_slice_val, to_slice_val, CONTEXT_val, eg, hs.did, ea, hr, es, esig, bytes_take, bytes_drop, en]
  exact ⟨fun k => ⟨hj, by scalar_tac, by rwa [bytes_length], k⟩, fun k => k.2.2.2⟩
theorem takes_all_spec {t : Relay} (h : IsRelay φ x t) (v : Values) (hl : v.val.length = t.d.ρ.N) :
    keygen.Relay.takes_all x v ⦃ b => b = true ↔ ∀ j ∈ t.d.ρ.parties, t.Takes φ j (owned v.val)[j - 1]! ⦄ := by
  have hs : IsSetup φ x.s t.d := h.kept.setup
  have hN := (tame hs.row.listed).sizes.2.2.1
  unfold keygen.Relay.takes_all keygen.Relay.takes_all_loop
  refine spec_mono (all_loop _ (fun k => t.Takes φ (k + 1) (owned v.val)[k]!) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro k it it' y _ hk e
    have hk : k.val < v.val.length := by simpa using hk
    simp only [keygen.Relay.takes_all_loop.body, e, bind_tc_ok, lift]
    cases y
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind (Describing.cast16 k (by omega)) fun j ej => spec_bind (slice_index v k hk) fun u eu => ?_
    refine spec_bind (takes_spec hX h j _) fun z ez => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ez, ej, deref_val, eu, owned_at hk]; simp
  · intro it it' y e
    simp [keygen.Relay.takes_all_loop.body, e]
  · rw [hb, eq_self, true_and]
    refine ⟨fun k j hj => ?_, fun k j _ hj => k (j + 1) (mem_parties.2 ⟨by omega, by simp at hj; omega⟩)⟩
    have ⟨j1, j2⟩ := mem_parties.1 hj
    have := k (j - 1) (by simp) (by simp; omega)
    rwa [show j - 1 + 1 = j by omega] at this
/-- The key's identifier, from the entries of round 7. -/
theorem identifier_spec {u : Run} (h : Kept φ x u 7) (r7 : u.round = 7) (v : Values) (hv : Fitting φ u (owned v.val)) :
    let w : Run := { u with replies := u.replies ++ [(owned v.val).flatten] }
    keygen.Relay.identifier x v ⦃ (Gives (fun a _ => bytes a.val = u.d.kid φ (w.view φ 1) ⟨u.d.ρ, w.record φ⟩) ·
      (blame u.d.ρ.parties (w.Opens φ))) ⦄ := by
  intro w
  have k : Kept φ x w 7 := r7 ▸ kept_append (r7.symm ▸ h) _
  have ⟨e1, e2, e3⟩ := k.toss (by omega)
  unfold keygen.Relay.identifier
  refine spec_bind (closed_spec v hv) fun y hy => ?_
  rw [r7] at hy
  refine spec_bind (opened_spec hX (w := w) k.setup.toIsKeys e3 _ _ _ (by rw [deref_val, deref_val]; exact k.posted (by omega))
    (by rw [deref_val]; exact hy)) fun r hr => ?_
  rcases hr.cases with ⟨o, _, rfl, eb, ho⟩ | ⟨e, rfl, eb⟩
  swap
  · simp only [branch_err, err_out, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show blame u.d.ρ.parties _ = _ from eb]; rfl)
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (recorded_spec hX k.setup.toIsKeys k.row (row_grid _) e1 e2 _ (by rw [deref_val]; exact ho) (blame_ok eb)) fun rec er => ?_
  refine spec_bind (id_spec hX _ _) fun gid eg => spec_bind (hX.kid _ _ _ _) fun kid ek => (spec_ok _).2 ?_
  rw [show blame u.d.ρ.parties _ = _ from eb]
  have r2 : (part (w.record φ) 69 1952).take 32 = w.rho φ := (record_parts k.row.listed (by rw [← e2]; simp) _ _ _ _ _).2
  show bytes kid.val = _
  rw [ek, k.setup.did, k.first (by omega), e2, eg, deref_val, er, ← record_on, ← r2]; rfl
/-- What the relay keeps of the round that it closes. -/
theorem keep_spec {u : Run} (v : Values) (hv : Fitting φ u (owned v.val)) (r : U8) (hr : r.val = u.round) :
    let w : Run := { u with replies := u.replies ++ [(owned v.val).flatten] }
    Kept φ x w u.round → bytes x.view.val = w.view φ u.round →
    keygen.Relay.keep x r v ⦃ y => Kept φ y w (u.round + 1) ∧ y.view = x.view ∧ y.kid = x.kid ⦄ := by
  intro w h ev
  have hs := h.setup
  have hN : u.d.ρ.N ≤ 64 := (tame hs.row.listed).sizes.2.2.1
  have r1 : 1 ≤ u.round := Nat.le_add_left _ _
  unfold keygen.Relay.keep
  split_ifs with c1 c4 c5
  · have e : u.round = 1 := by rw [← hr, c1]; rfl
    exact (spec_ok _).2 ⟨⟨hs, h.row, fun _ => e ▸ ev, fun c => by omega, fun c => by omega⟩, rfl, rfl⟩
  · have e : u.round = 4 := by rw [← hr, c4]; rfl
    refine spec_bind (closed_spec v hv) fun y hy => ?_
    rw [e] at hy ev
    have ej : (owned y.deref.val).flatten = u.d.ρ.parties.flatMap (w.body φ 4) := by rw [deref_val, hy.1, List.flatMap_def]
    have lj : (owned y.deref.val).flatten.length ≤ u.d.ρ.parties.length • 32 := by
      rw [ej, List.length_flatMap, ← List.length_map (f := fun a => (w.body φ 4 a).length)]
      refine List.sum_le_card_nsmul _ _ fun n hn => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      exact (hy.2 a ha).le
    refine spec_bind (joined_spec _ (by simp only [Row.parties, List.length_range', smul_eq_mul] at lj; omega)) fun coins ec => ?_
    refine spec_bind (hX.salt _ _ _) ?_
    rintro ⟨salt, rho⟩ es
    have es : bytes salt.val ++ bytes rho.val = w.toss φ := by
      rw [es, deref_val, ec, ej, hs.did, h.first (by omega)]; rfl
    exact (spec_ok _).2 ⟨⟨hs, h.row, fun _ => h.first (by omega), fun _ => ⟨by rw [Run.salt, ← es, List.take_left' (by simp)],
      by rw [Run.rho, ← es, List.drop_left' (by simp)], ev⟩, fun c => by omega⟩, rfl, rfl⟩
  · have e : u.round = 5 := by rw [← hr, c5]; rfl
    refine spec_bind (closed_spec v hv) fun y hy => ?_
    rw [e] at hy
    have len : ∀ j ∈ u.d.ρ.parties, (w.body φ 5 j).length = 64 + 352 * u.d.ρ.grid + 4416 := hy.2
    have long : ∀ b ∈ y.deref.val, 64 ≤ b.val.length := fun b hb => by
      rw [deref_val] at hb
      have : bytes b.val ∈ u.d.ρ.parties.map (w.body φ 5) := hy.1 ▸ List.mem_map_of_mem hb
      obtain ⟨j, hj, ej⟩ := List.mem_map.1 this
      rw [← bytes_length, ← ej, len j hj]; omega
    refine spec_bind (digests_of_spec _ long) fun cs ec => spec_bind (tails_of_spec _ long) fun ps ep => (spec_ok _).2 ?_
    rw [deref_val, hy.1, List.map_map] at ec ep
    exact ⟨⟨hs, h.row, fun _ => h.first (by omega), fun _ => h.toss (by omega), fun _ => ⟨ec, ep, len⟩⟩, rfl, rfl⟩
  · have ne (k : ℕ) (hk : k < 256) (c : ¬ r = ⟨BitVec.ofNat 8 k⟩) : u.round ≠ k := fun e =>
      c (UScalar.eq_of_val_eq (by rw [hr, e]; exact (Nat.mod_eq_of_lt hk).symm))
    have := ne 1 (by omega) c1; have := ne 4 (by omega) c4; have := ne 5 (by omega) c5
    exact (spec_ok _).2 ⟨⟨hs, h.row, fun _ => h.first (by omega), fun _ => h.toss (by omega), fun _ => h.posted (by omega)⟩, rfl, rfl⟩
theorem round_spec {t : Relay} (h : IsRelay φ x t) (v : Values) :
    keygen.Relay.impl.round x v ⦃ r x' => Moves Same (IsRelay φ) t (t.step φ (owned v.val)) r x' ⦄ := by
  have len : (owned v.val).length = v.val.length := by simp [owned]
  have hs : IsSetup φ x.s t.d := h.kept.setup
  have hr := h.round
  unfold keygen.Relay.impl.round Relay.step
  refine spec_bind (parties_spec hs.row) fun n hn => ?_
  dsimp only
  by_cases c1 : (v.len != n) = true
  · rw [if_pos c1, need_bind_neg fun c => by rw [len] at c; scalar_tac]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  rw [if_neg c1]
  by_cases c2 : x.round > 8#u8
  · rw [if_pos c2, need_bind_neg fun c => by scalar_tac]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  rw [if_neg c2]
  have hl : v.val.length = t.d.ρ.N := by scalar_tac
  have h8 : t.seen.round ≤ 8 := by scalar_tac
  rw [need_bind_pos ⟨by rw [len, hl], h8⟩]
  refine spec_bind (takes_all_spec hX h v hl) fun b hb => ?_
  cases b
  · rw [if_neg (by simp), need_bind_neg fun c => by simpa using hb.2 c]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  have all := hb.1 rfl
  rw [if_pos rfl, need_bind_pos all]
  have fit : Fitting φ t.seen (owned v.val) := ⟨len.trans hl, fun j hj => (all j hj).2.2.1⟩
  have top := entryAt_lt (φ := φ) hs.row.listed t.seen.round
  have total := flat_whole fit.1 fit.2
  let t' : Relay := { t with replies := t.replies ++ [(owned v.val).flatten] }
  have next : t'.seen.round = t.seen.round + 1 := by simp [t', Relay.seen, Run.round]
  have close (kid : Array U8 64#usize)
      (hk : t.seen.round = 7 → bytes kid.val = t.d.kid φ (t'.seen.view φ 1) ⟨t.d.ρ, t'.seen.record φ⟩) : (do
      let all ← keygen.joined v
      let a ← labels.view x.view x.round all.deref
      let y ← keygen.Relay.keep { x with view := a, kid := kid } x.round v
      let i ← x.round + 1#u8
      ok ((.Ok all : Res (alloc.vec.Vec U8)), { y with round := i })) ⦃ r x' =>
        Moves Same (IsRelay φ) t (.ok ((owned v.val).flatten, t')) r x' ⦄ := by
    refine spec_bind (joined_spec v (by rw [total]; exact top)) fun y ey => spec_bind (hX.view _ _ _) fun a ea => ?_
    have ev : bytes a.val = t'.seen.view φ t.seen.round := by
      rw [ea, h.view, hr.1, deref_val, ey]
      show _ = Run.view φ t'.seen (t.replies.length + 1)
      rw [Run.view, show t'.seen.view φ t.replies.length = t.seen.view φ t.replies.length from
        view_append t.seen _ (Nat.lt_succ_self _)]
      simp [t', Relay.seen, Run.round]
    have k := kept_append h.kept (owned v.val).flatten
    refine spec_bind (keep_spec hX (x := { x with view := a, kid := kid }) v fit x.round hr.1
      ⟨k.setup, k.row, k.first, k.toss, k.posted⟩ ev) fun z ⟨z1, z2, z3⟩ => ?_
    step as ⟨i, ei⟩
    refine ⟨⟨ey, show IsRelay φ _ t' from ⟨?_, ⟨by rw [next]; show i.val = _; omega, by omega⟩, ?_, fun c => ?_⟩⟩, nofun⟩
    · rw [next]; exact ⟨z1.setup, z1.row, z1.first, z1.toss, z1.posted⟩
    · rw [next, Nat.add_sub_cancel, ← ev]; exact congrArg (bytes ·.val) z2
    · rw [← hk (by omega)]; exact congrArg (bytes ·.val) z3
  by_cases c7 : t.seen.round = 7
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [hr.1, c7]; rfl))]
    simp only [c7, forall_const]
    refine spec_bind (identifier_spec hX (c7 ▸ h.kept) c7 v fit) fun r k => ?_
    change Gives _ r (blame t.d.ρ.parties fun j => Run.Opens φ (Relay.seen ⟨t.d, t.replies ++ [(owned v.val).flatten]⟩) j) at k
    rcases k.cases with ⟨kid, _, rfl, eb, ek⟩ | ⟨e, rfl, eb⟩
    · rw [eb, branch_ok, bind_tc_ok]
      exact close kid fun _ => ek
    · rw [eb]
      simp only [branch_err, err_out, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  · rw [if_neg fun k => c7 (by rw [← hr.1, k]; rfl), blame_all fun j _ e => absurd e c7]
    exact close x.kid fun k => absurd k c7
omit [rime_wider.Ext] hX in
/-- A relay before round 1. -/
theorem on_spec {s : keygen.Setup} {d : Description} (h : IsSetup φ s d) {y : params.Row} (hy : IsRow y d.row) :
    keygen.Relay.on s y ⦃ x => IsRelay φ x ⟨d, []⟩ ⦄ :=
  (spec_ok _).2 ⟨⟨h, hy, nofun, nofun, nofun⟩, ⟨rfl, show 1 ≤ 9 by decide⟩, h.did, nofun⟩
theorem new_spec (d : Slice U8) (hF : Served φ (bytes d.val)) :
    keygen.Relay.new d ⦃ (Gives (IsRelay φ) · ((⟨·, []⟩) <$> Description.read φ (bytes d.val))) ⦄ := by
  unfold keygen.Relay.new
  refine spec_bind (setup_read_spec hX _ hF) fun r hr => ?_
  obtain ⟨x, s, rfl, e1, h⟩ | ⟨w, rfl, e1⟩ := hr.cases
  · simp only [e1, branch_ok, bind_tc_ok, Rows.clone_row]
    exact spec_bind (on_spec h (by rw [Description.row, (described_nine e1).2]; exact h.row)) fun y hy => (spec_ok _).2 hy
  · simp only [e1, branch_err, err_out, bind_tc_ok]
    exact (spec_ok _).2 rfl
end Refine.RimeWider.Relaying
namespace Refine.RimeWider.Heads
open Relaying Lengths
open Describing (need_ok)
/-- A reply of the relay passes the first tests of each party whose entry it holds. -/
theorem relays : Relays := by
  intro φ t t' v b u h hd hr hi own
  obtain ⟨⟨hl, -⟩, h⟩ := need_ok (k := fun _ => _) h
  obtain ⟨all, h⟩ := need_ok (k := fun _ => _) h
  generalize blame t.d.ρ.parties _ = y at h
  cases y <;> cases h
  have r : t.seen.round = u.round := by rw [Run.round, Run.round, hr]; rfl
  have e : t.seen.d = u.d := hd.symm
  have s : t.seen.replies = u.replies := hr.symm
  have under : t.seen.under φ = u.under φ := by
    rw [Run.under, Run.under, r, view_same e s, view_same e s, record_congr e (toss_congr e (view_same e s 1) (body_same e s 4))
      (view_same e s 4) (body_same e s 5) (body_same e s 7), e]
  simp only [Relay.Takes, r, under, ← hd] at all hl
  have fit := fun j hj => (all j hj).2.2.1
  unfold Run.tests
  dsimp only
  rw [body_last, need_bind_pos (flat_whole hl fit), need_bind_pos ((flat_parts hl fit hi).1.trans own)]
  refine blame_all fun j hj => ?_
  rw [(flat_parts hl fit hj).1, (flat_parts hl fit hj).2]
  exact (all j hj).2.2.2
end Refine.RimeWider.Heads
