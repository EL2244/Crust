import Refine.RimeEarned.Proof.FixedSet.Keygen.Third
/-! # Receiving, reading and taking replies -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}
variable {x : keygen.KeyGen} {u : Run}

def secretFrom (φ : Fns) (u : Run) (j : ℕ) (ct : Bytes) : Bytes := pairSecret φ (φ.dec u.dz ct) u.t.views[2]! j u.i ct
theorem receive_spec (C : Computes φ) (h : IsRun φ x u) (h3 : 3 ≤ u.t.round) (j : U16) {s : Slice U8} {ct : Bytes} (hs : bytes s.val = ct)
    (hl : ct.length = 1568) : keygen.KeyGen.receive x j s ⦃ a => bytes a.val = secretFrom φ u j.val ct ⦄ := by
  unfold keygen.KeyGen.receive
  refine spec_bind (C.dec x.dz s ((length_of hs).trans hl)) fun k hk => ?_
  refine spec_bind (views_spec h.t.views.1 2#usize (by have := h.t.views.2; simp; omega)) fun a ha => ?_
  refine spec_mono (pair_secret_spec C k a j x.i hs (by omega)) fun r hr => ?_
  rw [hr, hk, ha, h.dz, hs, h.i.1]; rfl
theorem vec_part {v : alloc.vec.Vec U8} {b : Bytes} (h : bytes v.val = b) (a e : Usize) {n : ℕ} (hn : e.val = a.val + n) (he : e.val ≤ b.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := e } ⦃ r => bytes r.val = part b a.val n ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, part, ← bytes_drop, ← bytes_take]; simp [List.slice, hn]
theorem receive_all_spec (C : Computes φ) (h : IsRun φ x u) (h3 : u.t.round = 3) {l : Slice transcript.Listed} {e s : ℕ → Bytes}
    (hl : IsListed l.val u.t.d.ρ.T e s) (he : Fill u.t e) (v : Slice (alloc.vec.Vec U8)) {ct : ℕ → Bytes}
    (hv : owned v.val = (List.range' 1 (u.i - 1)).map ct) (hc : ∀ j, 1 ≤ j → j < u.i → (ct j).length = 1568) :
    keygen.KeyGen.receive_all x l v ⦃ w keys => Names w (u.i - 1) (fun j => part (e j) (64 * (u.i - j - 1)) 64 = tag φ (secretFrom φ u j (ct j))) ∧
      bytes keys.val = (List.range' 1 (u.i - 1)).flatMap fun j => pairKey φ u.t.d.ρ.P (secretFrom φ u j (ct j)) ⦄ := by
  unfold keygen.KeyGen.receive_all keygen.KeyGen.receive_all_loop
  have := usize_big; have hT := h.t.T; have hi := h.i
  have n : v.len.val = u.i - 1 := by simpa [owned] using congrArg List.length hv
  step as ⟨i, e1⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine index_loop _ (fun k (y : U16 × alloc.vec.Vec U8) =>
    Names y.1 k (fun j => part (e j) (64 * (u.i - j - 1)) 64 = tag φ (secretFrom φ u j (ct j))) ∧
    bytes y.2.val = (List.range' 1 k).flatMap fun j => pairKey φ u.t.d.ρ.P (secretFrom φ u j (ct j))) _ _ _ _ (by simp) ⟨names_zero _, rfl⟩ ?_ ?_
  · rintro a it it' ⟨w, o⟩ ha en ⟨h1, h2⟩
    unfold nextOf at en
    simp only [keygen.KeyGen.receive_all_loop.body, en, bind_tc_ok, lift, whole]
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (owned_spec hv a (by simp; omega)) fun c hc' => ?_
    rw [map_at ct (by omega)] at hc'
    refine spec_bind (receive_spec C h h3.ge j (deref_bytes hc') (hc _ (by omega) (by omega))) fun ps hps => ?_
    rw [hj] at hps
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    refine spec_bind (party_spec a (by omega)) fun j' hj' => spec_bind (listed_at hl a (by omega)) fun y hy => ?_
    step as ⟨i7, e7⟩
    have ly := he (a.val + 1) (by omega) (by omega)
    rw [h3] at ly
    refine spec_bind (vec_part hy.1 i5 i7 e7 (by rw [ly]; simp only [lenAt]; omega)) fun s1 hs1 => spec_bind (tag_spec C ps) fun m hm => ?_
    refine spec_bind (same_bytes hs1 (arr_bytes hm)) fun b hb => ?_
    refine spec_bind (first_spec h1 hj' (by rw [hb, hps, show i5.val = 64 * (u.i - (a.val + 1) - 1) by omega])) fun w' hw' => ?_
    rw [keygen.KeyGen.row, bind_tc_ok]
    refine spec_bind (pair_key_spec C h.t.d.row.set ps) fun k hk => ?_
    have : ((List.range' 1 a.val).flatMap fun j => pairKey φ u.t.d.ρ.P (secretFrom φ u j (ct j))).length = 32 * a.val :=
      flat_length fun _ _ _ => HR_length ..
    refine spec_bind (extend_bytes h2 (arr_bytes hk) (by rw [this, arr_length hk]; simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, hw', ?_⟩
    rw [List.range'_concat, List.flatMap_append]; simpa [hps, Nat.add_comm 1] using ho'
  · rintro it it' ⟨w, o⟩ en hy
    unfold nextOf at en
    simp only [keygen.KeyGen.receive_all_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ hy⟩
/-- The lengths of the parts of a reply. -/
def replyLens (u : Run) : List ℕ :=
  (List.range' 1 u.t.d.ρ.T).map u.t.listedLen ++ List.replicate (if u.t.round = 3 then u.i - 1 else 0) 1568
theorem read_reply_spec (h : IsRun φ x u) (b : Slice U8) :
    keygen.KeyGen.read_reply x b ⦃ (Gives (owned ·.val = ·) · (must .malformed (split (replyLens u) (bytes b.val)))) ⦄ := by
  unfold keygen.KeyGen.read_reply
  have := usize_big; have hT := h.t.T; have hi := h.i
  refine spec_bind (t_spec h.t.d) fun T e1 => ?_
  step as ⟨i1, e2⟩
  refine spec_bind (listed_lens_spec h.t i1 (by omega)) fun v hv => ?_
  refine spec_bind (Pₘ := fun r : Usize => r.val = if u.t.round = 3 then u.i - 1 else 0) ?_ fun r hr => ?_
  · split
    · next c => rw [if_pos (by rw [← h.t.round.1, c]; rfl)]; step*
    · next c => rw [if_neg fun e : u.t.round = 3 => c (UScalar.eq_of_val_eq (h.t.round.1.trans e))]; exact (spec_ok _).2 rfl
  have : r.val ≤ 17 := by rw [hr]; split <;> omega
  have lv : v.val.length = u.t.d.ρ.T := by simpa using congrArg List.length hv
  step as ⟨n, hn⟩
  refine spec_bind (resize_spec v n (k := r.val) (by simpa using hn)) fun l hl => ?_
  have e : nats l.deref.val = replyLens u := by rw [deref_val, hl, hv, replyLens, ← hr]
  have s : ((List.range' 1 u.t.d.ρ.T).map u.t.listedLen).sum ≤ 17 * 13000 :=
    (List.sum_le_card_nsmul _ 13000 fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact listedLen_le h.t.d.row.sizes j).trans
      (by simp; omega)
  have := split_spec b l.deref (by rw [e, replyLens, ← hr, List.sum_append]; simp at s ⊢; omega)
  rwa [e] at this
/-- The run after a reply. -/
def Took (φ : Fns) (u : Run) (x' : keygen.KeyGen) (u' : Run) : Prop :=
  IsRun φ x' u' ∧ u'.t.round = u.t.round + 1 ∧ u'.upper = u.upper ∧ u'.t.d = u.t.d ∧ u'.i = u.i ∧ (Small u → Small u')
theorem take_spec (C : Computes φ) (h : IsRun φ x u) (h4 : u.t.round ≤ 4) (b : Slice U8) :
    keygen.KeyGen.take x b ⦃ r x' => Gives (fun _ u' => Took φ u x' u') r (u.take φ (bytes b.val)) ⦄ := by
  unfold keygen.KeyGen.take keygen.KeyGen.row Run.take
  have := usize_big; have hT := h.t.T; have hi := h.i; have et := h.t.d.row.t
  refine spec_bind (read_reply_spec h b) fun r hr => ?_
  unfold replyLens at hr
  dsimp only
  rcases cases_of hr with ⟨v, L, rfl, ez, hL⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap; · exact then_err (then_leave ((spec_ok _).2 rfl))
  have len : L.map List.length = replyLens u := by
    unfold replyLens; revert ez; cases e : split _ (bytes b.val) <;> intro ez <;> cases ez; exact split_lengths e
  have lL : L.length = u.t.d.ρ.T + if u.t.round = 3 then u.i - 1 else 0 := by simpa [replyLens] using congrArg List.length len
  have lv : v.val.length = L.length := by rw [← hL, owned_length]
  have low j (j1 : 1 ≤ j) (j2 : j ≤ u.t.d.ρ.T) : (L.take u.t.d.ρ.T)[j - 1]! = L[j - 1]! ∧ (L[j - 1]!).length = u.t.listedLen j := by
    refine ⟨by simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show j - 1 < u.t.d.ρ.T by omega)], ?_⟩
    rw [(length_at len (a := j - 1) (by simp [replyLens]; omega)).2]
    simp only [replyLens]
    rw [List.getElem_append_left (by simp; omega)]; simp [show 1 + (j - 1) = j by omega]
  refine then_ok ?_
  rw [ok_bind]
  step as ⟨i, e1⟩
  step as ⟨i1, e2⟩
  refine spec_bind (owned_vec hL i1 (by omega)) fun m hm => spec_bind (same_bytes (deref_bytes hm) (deref_bytes h.mine)) fun c hc => ?_
  rw [show i1.val = u.i - 1 by omega] at hc
  split
  swap
  · next e => rw [need_neg (mt hc.2 e)]; exact (spec_ok _).2 rfl
  next e =>
  rw [need_pos (hc.1 e), ok_bind]
  step as ⟨s2, e3⟩
  have e3 : owned s2.val = L.take u.t.d.ρ.T := by rw [e3, ← hL, ← et]; simp [owned, List.slice, List.map_take]
  have hb j (j1 : 1 ≤ j) (j2 : j ≤ u.t.d.ρ.T) : ((L.take u.t.d.ρ.T)[j - 1]!).length = u.t.listedLen j := by rw [(low j j1 j2).1, (low j j1 j2).2]
  refine spec_bind (all_listed_spec h.t s2 e3 (by simp; omega) hb) fun l hl => ?_
  have close (lower : alloc.vec.Vec U8) (hlow : 3 ≤ u.t.round → lower.val.length = 32 * (u.i - 1))
      (hs : Small u → lower.val.length ≤ 2 ^ 20) :
      (do let (r, t) ← transcript.Transcript.close x.run l; ok (r, { x with run := t, lower := lower })) ⦃ r x' =>
        Gives (fun _ u' => Took φ u x' u') r (do pure { u with t := ← u.t.close φ (L.take u.t.d.ρ.T), lower := bytes lower.val }) ⦄ := by
    refine spec_bind (close_spec C h.t h4 l hl hb) fun ⟨r, t⟩ ⟨hr, _⟩ => (spec_ok _).2 ?_
    rcases cases_of hr with ⟨_, t', rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
    swap; · rfl
    exact ⟨{ h with t := hz.1, i := by dsimp only; rw [hz.2.1]; exact hi, lower := ⟨rfl, fun c => by
      rw [bytes_length]; exact hlow (by have := hz.2.2; dsimp only at c; omega)⟩ }, hz.2.2, rfl, hz.2.1, rfl,
      fun s => ⟨(bytes_length _).trans_le (hs s), s.2⟩⟩
  split
  · next c =>
    have c : u.t.round = 3 := by rw [← h.t.round.1, c]; rfl
    simp only [c, if_true] at lL ⊢
    step as ⟨s4, e4⟩
    have hi' j (j1 : 1 ≤ j) (j2 : j < u.i) : (L[u.t.d.ρ.T + j - 1]!).length = 1568 := by
      rw [(length_at len (a := u.t.d.ρ.T + j - 1) (by simp [replyLens, c]; omega)).2]
      simp only [replyLens]
      rw [List.getElem_append_right (by simp; omega)]; simp
    have e4 : owned s4.val = (List.range' 1 (u.i - 1)).map fun j => L[u.t.d.ρ.T + j - 1]! := by
      have : owned s4.val = L.drop u.t.d.ρ.T := by rw [e4, ← hL, ← et]; simp [owned, List.map_drop]
      rw [this]
      refine List.ext_getElem (by simp; omega) fun a h1 _ => ?_
      have : u.t.d.ρ.T + a < L.length := by simp at h1; omega
      simp [show u.t.d.ρ.T + (1 + a) - 1 = u.t.d.ρ.T + a by omega, List.getElem?_eq_getElem this]
    have ent j (j1 : 1 ≤ j) (j2 : j ≤ u.t.d.ρ.T) : ((L.take u.t.d.ρ.T)[j - 1]!).take (u.t.entryLen j) = L[j - 1]! := by
      rw [(low j j1 j2).1, List.take_of_length_le (by rw [(low j j1 j2).2, Board.listedLen, c]; simp)]
    refine spec_bind (receive_all_spec C h c ((deref_val l).symm ▸ hl) (fun j j1 j2 => by
      rw [ent j j1 j2, (low j j1 j2).2, Board.listedLen, entryLen_eq, c]; simp) s4 e4 hi') fun ⟨w, keys⟩ ⟨hw, hk⟩ => ?_
    refine spec_bind (nobody_spec hw) fun r hr => ?_
    rw [quiet_congr (q := fun j => part L[j - 1]! (64 * (u.i - j - 1)) 64 = tag φ (secretFrom φ u j L[u.t.d.ρ.T + j - 1]!))
      fun j j1 j2 => by rw [ent j j1 (by omega)]] at hr
    unfold secretFrom at hr hk
    rcases cases_of hr with ⟨_, _, rfl, ez, -⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
    · rw [← hk]
      have lk : keys.val.length = 32 * (u.i - 1) := (length_of hk).trans (flat_length fun _ _ _ => HR_length ..)
      exact then_ok (close keys (fun _ => lk) fun _ => by omega)
    · exact then_err (then_leave ((spec_ok _).2 rfl))
  · next c =>
    have c : u.t.round ≠ 3 := fun e => c (UScalar.eq_of_val_eq (h.t.round.1.trans e))
    simp only [c, if_false]
    rw [show ∀ p, quiet 0 p = .ok () from fun _ => need_pos (by simp), ok_bind, ← show bytes x.lower.val = u.lower from h.lower.1]
    exact close x.lower (fun c3 => (length_of h.lower.1).trans (h.lower.2 (by omega))) fun s => (length_of h.lower.1).trans_le s.1
end Refine.RimeEarned.FixedSet.Keygen
