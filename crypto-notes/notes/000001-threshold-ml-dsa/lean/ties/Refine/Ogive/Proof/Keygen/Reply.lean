import Refine.Ogive.Proof.Keygen.Third
/-! # The tests on a reply -/
noncomputable section
namespace Refine.Ogive.Keygen
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly AllRed read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns}
variable {x : keygen.KeyGen} {u : KeyRun}

def secretFrom (φ : Fns) (u : KeyRun) (j : ℕ) (m : Bytes) : Bytes :=
  pairSecret φ (φ.rime.dec (fix 64 u.dz) (fix 1568 (m.take 1568))).bytes u.t.views[2]! j u.i (m.take 1568)
theorem receive_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : 3 ≤ u.t.round) (j : U16) (hj : j.val < u.i) {y s : Slice U8} {e m : Bytes}
    (hy : bytes y.val = e) (he : 64 * (u.τ.N - j.val) ≤ e.length) (hs : bytes s.val = m) (hl : 1568 ≤ m.length) :
    keygen.KeyGen.receive x j y s ⦃ r => (r.holds = true ↔ part e (64 * (u.i - j.val - 1)) 64 = dealTag φ (secretFrom φ u j.val m) (m.drop 1568)) ∧
      bytes r.seeds.val = padded φ (secretFrom φ u j.val m) (m.drop 1568) ∧ bytes r.key.val = pairKey φ u.τ.form (secretFrom φ u j.val m) ⦄ := by
  unfold keygen.KeyGen.receive
  have := usize_big; have hT := h.N; have hi := h.i
  refine spec_bind (slice_to hs _ (by rw [kem_val]; omega)) fun ct hc => spec_bind (slice_from hs _ (by rw [kem_val]; omega)) fun z hz => ?_
  rw [kem_val] at hc hz
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨a, ea⟩
  refine spec_bind (decaps_spec C x.dz ct ((length_of hc).trans (by simp; omega))) fun k hk => spec_bind (second_view h.t h3) fun v hv => ?_
  refine spec_bind (pair_secret_spec C k v j x.i hc) fun ps hps => ?_
  have hps : bytes ps.val = secretFrom φ u j.val m := by rw [hps, hk, hv, h.dz, hc, hi.1]; rfl
  step as ⟨i3, e3⟩
  refine spec_bind (slice_range hy a i3 e3 (by omega)) fun w hw => spec_bind (tag_spec C ps hz) fun g hg => ?_
  simp only [lift, bind_tc_ok, terms_eq]
  refine spec_bind (same_bytes hw (arr_bytes hg)) fun b hb => spec_bind (padded_spec C ps hz) fun p hp => ?_
  refine spec_bind (pair_key_spec C h.terms ps) fun w' hw' => (spec_ok _).2 ⟨?_, hps ▸ hp, hps ▸ hw'⟩
  rw [hb, hps, show a.val = 64 * (u.i - j.val - 1) by omega]
theorem receive_all_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : u.t.round = 3) {l : Slice transcript.Listed} {e s : ℕ → Bytes}
    (hl : IsListed l.val u.τ.N e s) (he : Fill u.t e) (v : Slice (alloc.vec.Vec U8)) {m : ℕ → Bytes}
    (hv : owned v.val = (List.range' 1 (u.i - 1)).map m) (hc : ∀ j, 1 ≤ j → j < u.i → 1568 ≤ (m j).length) :
    keygen.KeyGen.receive_all x l v ⦃ w deals keys =>
      Names w (u.i - 1) (fun j => part (e j) (64 * (u.i - j - 1)) 64 = dealTag φ (secretFrom φ u j (m j)) ((m j).drop 1568)) ∧
      owned deals.val = (List.range' 1 (u.i - 1)).map (fun j => padded φ (secretFrom φ u j (m j)) ((m j).drop 1568)) ∧
      bytes keys.val = (List.range' 1 (u.i - 1)).flatMap fun j => pairKey φ u.τ.form (secretFrom φ u j (m j)) ⦄ := by
  unfold keygen.KeyGen.receive_all keygen.KeyGen.receive_all_loop
  have := usize_big; have hT := h.N; have hi := h.i
  have n : v.len.val = u.i - 1 := by simpa [owned] using congrArg List.length hv
  step as ⟨i, e1⟩
  simp only [wiped_new, bind_tc_ok]
  refine index_loop _ (fun k (y : U16 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8) =>
    Names y.1 k (fun j => part (e j) (64 * (u.i - j - 1)) 64 = dealTag φ (secretFrom φ u j (m j)) ((m j).drop 1568)) ∧
    owned y.2.1.val = (List.range' 1 k).map (fun j => padded φ (secretFrom φ u j (m j)) ((m j).drop 1568)) ∧
    bytes y.2.2.val = (List.range' 1 k).flatMap fun j => pairKey φ u.τ.form (secretFrom φ u j (m j))) _ _ _ _ (by simp)
    ⟨names_zero _, rfl, rfl⟩ ?_ ?_
  · rintro a it it' ⟨w, d, o⟩ ha en ⟨h1, h4, h2⟩
    unfold nextOf at en
    simp only [keygen.KeyGen.receive_all_loop.body, en, bind_tc_ok, lift, whole]
    dsimp only at h1 h2 h4
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (listed_at hl a (by omega)) fun y hy => ?_
    refine spec_bind (owned_spec hv a (by simp; omega)) fun c hc' => ?_
    rw [map_at m (by omega)] at hc'
    have ly : (e (a.val + 1)).length = 64 * (u.τ.N - (a.val + 1)) + _ + _ := (he (a.val + 1) (by omega) (by dsimp only [KeyRun.τ] at *; omega)).trans (by rw [h3]; rfl)
    refine spec_bind (receive_spec C h h3.ge j (by omega) (deref_bytes hy.1) (by rw [hj]; omega) (deref_bytes hc') (hc _ (by omega) (by omega)))
      fun r ⟨r1, r2, r3⟩ => ?_
    rw [hj] at r1 r2 r3
    refine spec_bind (party_spec a (by omega)) fun j' hj' => spec_bind (first_spec h1 hj' r1) fun w' hw' => ?_
    have : ((List.range' 1 a.val).flatMap fun j => pairKey φ u.τ.form (secretFrom φ u j (m j))).length = 32 * a.val :=
      flat_length fun _ _ _ => H_length ..
    refine spec_bind (extend_bytes h2 (arr_bytes r3) (by rw [this, arr_length r3]; simp; omega)) fun o' ho' => ?_
    have : d.val.length = a.val := by simpa [owned] using congrArg List.length h4
    step as ⟨d', hd'⟩
    refine ⟨_, rfl, hw', ?_, ?_⟩
    · rw [List.range'_concat, List.map_append, ← h4, hd']; simp [owned, r2, Nat.add_comm 1]
    · rw [List.range'_concat, List.flatMap_append]; simpa [Nat.add_comm 1] using ho'
  · rintro it it' ⟨w, d, o⟩ en hy
    unfold nextOf at en
    simp only [keygen.KeyGen.receive_all_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ hy⟩
theorem false_deal_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : u.t.round = 3) (v : Slice (alloc.vec.Vec U8)) {f : ℕ → Bytes}
    (hv : owned v.val = (List.range' 1 (u.i - 1)).map f) : keygen.KeyGen.false_deal x v
      ⦃ (Names · (u.i - 1) fun j => u.τ.listedDeal (u.t.entry 1 j) j u.i = u.t.dealDigest φ j u.i (f j)) ⦄ := by
  unfold keygen.KeyGen.false_deal keygen.KeyGen.false_deal_loop
  have hT := h.N; have hi := h.i
  have n : v.len.val = u.i - 1 := by simpa [owned] using congrArg List.length hv
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [keygen.KeyGen.false_deal_loop.body, keygen.KeyGen.opens_deal, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
  refine spec_bind (owned_spec hv a (by simp; omega)) fun c hc => ?_
  rw [map_at f (by omega)] at hc
  refine spec_bind (opens_deal_spec C h.t (by omega) j' x.i (by dsimp only [KeyRun.τ] at *; omega) (deref_bytes hc)) fun b hb => ?_
  exact spec_bind (first_spec hw hj (by rw [hb, hj', hi.1])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem take_deals_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : u.t.round = 3) {l : Slice transcript.Listed} {e s : ℕ → Bytes}
    (hl : IsListed l.val u.τ.N e s) (he : Fill u.t e) (v : Slice (alloc.vec.Vec U8)) {m : ℕ → Bytes}
    (hv : owned v.val = (List.range' 1 (u.i - 1)).map m) (hc : ∀ j, 1 ≤ j → j < u.i → 1568 ≤ (m j).length) :
    keygen.KeyGen.take_deals x l v ⦃ r x' => Gave (fun _ _ => ∃ deals keys, x' = { x with lower := keys, deals := deals } ∧
      owned deals.val = (List.range' 1 (u.i - 1)).map (fun j => padded φ (secretFrom φ u j (m j)) ((m j).drop 1568)) ∧
      bytes keys.val = (List.range' 1 (u.i - 1)).flatMap fun j => pairKey φ u.τ.form (secretFrom φ u j (m j))) r (do
        need (∀ j ∈ below u.i, part (e j) (64 * (u.i - j - 1)) 64 = dealTag φ (secretFrom φ u j (m j)) ((m j).drop 1568)) .nobody
        need (∀ j ∈ below u.i, u.τ.listedDeal (u.t.entry 1 j) j u.i =
          u.t.dealDigest φ j u.i (padded φ (secretFrom φ u j (m j)) ((m j).drop 1568))) .nobody) ⦄ := by
  unfold keygen.KeyGen.take_deals below
  refine spec_bind (receive_all_spec C h h3 hl he v hv hc) fun ⟨w, deals, keys⟩ ⟨hw, hd, hk⟩ => spec_bind (require_spec hw) fun r hr => ?_
  rcases hr.cases with ⟨_, _, rfl, ez, -⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap; · exact then_err (then_leave ((spec_ok _).2 rfl))
  refine then_ok (spec_bind (false_deal_spec C h h3 _ ((deref_val deals).symm ▸ hd)) fun w hw => spec_bind (require_spec hw) fun r hr => ?_)
  rw [step_ok]
  rcases hr.cases with ⟨_, _, rfl, ez, -⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  exacts [then_ok ((spec_ok _).2 ⟨_, _, rfl, hd, hk⟩), then_err (then_leave ((spec_ok _).2 rfl))]
/-- The lengths of the parts of a reply. -/
def replyLens (u : KeyRun) : List ℕ :=
  u.τ.parties.map u.t.listedLen ++ (if u.t.round = 3 then below u.i else []).map (u.τ.privateLen · u.i)
theorem read_reply_spec (h : IsKeyRun φ x u) (b : Slice U8) :
    keygen.KeyGen.read_reply x b ⦃ (Gave (owned ·.val = ·) · (must .coordinator (split (replyLens u) (bytes b.val)))) ⦄ := by
  unfold keygen.KeyGen.read_reply
  have := usize_big; have hT := h.N; have hi := h.i; have := h.terms.N
  rw [terms_eq, bind_tc_ok]
  step as ⟨i1, e2⟩
  refine spec_bind (listed_lens_spec h.t i1 (by dsimp only [KeyRun.τ] at *; omega)) fun v hv => ?_
  refine spec_bind (Pₘ := fun r : U16 => r.val = if u.t.round = 3 then u.i else 1) ?_ fun r hr => ?_
  · unfold keygen.KeyGen.senders
    split
    · next c => rw [if_pos (by rw [← h.t.round.1, c]; rfl)]; exact (spec_ok _).2 hi.1
    · next c => rw [if_neg fun e : u.t.round = 3 => c (UScalar.eq_of_val_eq (h.t.round.1.trans e))]; exact (spec_ok _).2 rfl
  have lv : v.val.length = u.τ.N := by simpa [Terms.parties] using congrArg List.length hv
  refine spec_bind (Pₘ := fun l : alloc.vec.Vec Usize => nats l.val = replyLens u) ?_ fun l hl => ?_
  · unfold keygen.KeyGen.put_received_lens keygen.KeyGen.put_received_lens_loop
    refine spec_mono (push_loop _ (u.τ.privateLen · u.i) 1#u16 r v (by rw [hr]; split <;> simp; omega) (by omega) (keygen.KeyGen.received_len x)
      (fun l => by unfold keygen.KeyGen.received_len; rw [terms_eq, bind_tc_ok]; exact hi.1 ▸ private_len_spec h.terms l x.i)
      (fun l it it' o en => by simp only [keygen.KeyGen.put_received_lens_loop.body, en, bind_tc_ok]; rfl)
      fun it it' o en => by simp only [keygen.KeyGen.put_received_lens_loop.body, en, bind_tc_ok]; rfl) fun l hl => ?_
    rw [hl, hv, replyLens, hr, below]
    split <;> simp
  have s : (u.τ.parties.map u.t.listedLen).sum ≤ 16 * 30000 :=
    (List.sum_le_card_nsmul _ 30000 fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact listedLen_le h.t.fit j).trans
      (by simp [Terms.parties]; omega)
  have s' : ((if u.t.round = 3 then below u.i else []).map (u.τ.privateLen · u.i)).sum ≤ 16 * 1728 :=
    sum_private h.t.fit (fun l => (l, u.i)) _ (by split <;> simp [below]; omega)
  have := split_spec b l.deref .Coordinator (by rw [deref_val, hl, replyLens, List.sum_append]; omega)
  rwa [deref_val l, hl] at this
/-- The run after a reply. -/
def Took (φ : Fns) (u : KeyRun) (x' : keygen.KeyGen) (u' : KeyRun) : Prop :=
  IsKeyRun φ x' u' ∧ u'.t.round = u.t.round + 1 ∧ u'.upper = u.upper ∧ u'.t.d = u.t.d ∧ u'.i = u.i
theorem take_spec (C : Computes φ) (h : IsKeyRun φ x u) (h4 : u.t.round ≤ 4) (b : Slice U8) :
    keygen.KeyGen.take x b ⦃ r x' => Gave (fun _ u' => Took φ u x' u') r (u.take φ (bytes b.val)) ⦄ := by
  unfold keygen.KeyGen.take KeyRun.take
  have := usize_big; have hT := h.N; have hi := h.i; have et := h.terms.N
  refine spec_bind (read_reply_spec h b) fun r hr => ?_
  unfold replyLens at hr
  dsimp only
  rcases hr.cases with ⟨v, L, rfl, ez, hL⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap; · exact then_err (then_leave ((spec_ok _).2 rfl))
  have len : L.map List.length = replyLens u := by
    unfold replyLens; revert ez; cases e : split _ (bytes b.val) <;> intro ez <;> cases ez; exact split_lengths e
  have lL : L.length = u.τ.N + if u.t.round = 3 then u.i - 1 else 0 := by
    have := congrArg List.length len
    by_cases c : u.t.round = 3 <;> simpa [replyLens, c, Terms.parties, below] using this
  have lv : v.val.length = L.length := by rw [← hL, owned_length]
  have low j (j1 : 1 ≤ j) (j2 : j ≤ u.τ.N) : (L.take u.τ.N)[j - 1]! = L[j - 1]! ∧ (L[j - 1]!).length = u.t.listedLen j := by
    refine ⟨by simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show j - 1 < u.τ.N by omega)], ?_⟩
    rw [(length_at len (a := j - 1) (by simp [replyLens, Terms.parties]; omega)).2]
    simp only [replyLens]
    rw [List.getElem_append_left (by simp [Terms.parties]; omega)]; simp [Terms.parties, show 1 + (j - 1) = j by omega]
  refine then_ok ?_
  rw [step_ok]
  step as ⟨i, e1⟩
  step as ⟨i1, e2⟩
  refine spec_bind (owned_vec hL i1 (by omega)) fun m hm => spec_bind (same_bytes (deref_bytes hm) (deref_bytes h.mine)) fun c hc => ?_
  rw [show i1.val = u.i - 1 by omega] at hc
  split
  swap
  · next e => rw [need_neg (mt hc.2 e)]; exact (spec_ok _).2 rfl
  next e =>
  rw [need_pos (hc.1 e), step_ok, terms_eq, bind_tc_ok]
  step as ⟨n, en⟩
  step as ⟨s2, e3⟩
  have e3 : owned s2.val = L.take u.τ.N := by rw [e3, ← hL, ← et, ← en]; simp [owned, List.slice, List.map_take]
  have hb j (j1 : 1 ≤ j) (j2 : j ≤ u.τ.N) : ((L.take u.τ.N)[j - 1]!).length = u.t.listedLen j := by rw [(low j j1 j2).1, (low j j1 j2).2]
  refine spec_bind (all_listed_spec h.t s2 e3 (by simp; omega) hb) fun l hl => ?_
  split
  · next c =>
    have c : u.t.round = 3 := by rw [← h.t.round.1, c]; rfl
    simp only [c, if_true] at lL ⊢
    step as ⟨s4, e4⟩
    have hi' j (j1 : 1 ≤ j) (j2 : j < u.i) : (L[u.τ.N + j - 1]!).length = u.τ.privateLen j u.i := by
      rw [(length_at len (a := u.τ.N + j - 1) (by simp [replyLens, c, Terms.parties, below]; omega)).2]
      simp only [replyLens, c, if_true]
      rw [List.getElem_append_right (by simp [Terms.parties]; omega)]
      simp [Terms.parties, below, show 1 + (u.τ.N + j - 1 - u.τ.N) = j by omega]
    have e4 : owned s4.val = (List.range' 1 (u.i - 1)).map fun j => L[u.τ.N + j - 1]! := by
      have : owned s4.val = L.drop u.τ.N := by rw [e4, ← hL, ← et, ← en]; simp [owned, List.map_drop]
      rw [this]
      refine List.ext_getElem (by simp; omega) fun a h1 _ => ?_
      have : u.τ.N + a < L.length := by simp at h1; omega
      simp [show u.τ.N + (1 + a) - 1 = u.τ.N + a by omega, List.getElem?_eq_getElem this]
    have ent j (j1 : 1 ≤ j) (j2 : j ≤ u.τ.N) : ((L.take u.τ.N)[j - 1]!).take (u.τ.entryLen u.t.round j) = L[j - 1]! := by
      rw [(low j j1 j2).1, List.take_of_length_le (by rw [(low j j1 j2).2, Board.listedLen, c]; simp)]
    refine spec_bind (take_deals_spec C h c ((deref_val l).symm ▸ hl) (fill_of hb) s4 e4 fun j j1 j2 => by
      rw [hi' j j1 j2]; exact (privateLen_le h.t.fit _ _).1) fun ⟨r, y⟩ hr => ?_
    unfold below at hr ⊢
    rw [all_congr (q := fun j => part L[j - 1]! (64 * (u.i - j - 1)) 64 =
      dealTag φ (secretFrom φ u j L[u.τ.N + j - 1]!) (L[u.τ.N + j - 1]!.drop 1568)) fun j j1 j2 => by rw [ent j j1 (by omega)]] at hr
    unfold secretFrom at hr
    rw [← LawfulMonad.bind_assoc]
    rcases hr.cases with ⟨_, _, rfl, ez, deals, keys, rfl, hd, hk⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
    swap; · exact then_err (then_leave ((spec_ok _).2 rfl))
    refine then_ok ?_
    rw [step_ok]
    refine spec_bind (close_spec C h.t h4 l hl hb) fun ⟨r, t⟩ ⟨hr, _⟩ => (spec_ok _).2 ?_
    rcases hr.cases with ⟨_, t', rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
    swap; · rfl
    have eτ : t'.d.τ = u.τ := by rw [hz.2.1]
    exact ⟨{ h with
      t := hz.1, i := by dsimp only [KeyRun.τ]; rw [hz.2.1]; exact hi
      lower := ⟨hk, fun _ => flat_length fun _ _ _ => H_length ..⟩
      deals := ⟨hd, fun _ => ⟨by simp, fun j j1 j2 => by
        dsimp only [KeyRun.τ] at j2 ⊢
        rw [map_at _ (by omega), padded_length, List.length_drop, Nat.sub_add_cancel j1, hi' j j1 j2, eτ, Terms.privateLen]; omega⟩⟩ },
      hz.2.2, rfl, hz.2.1, rfl⟩
  · next c =>
    have c : u.t.round ≠ 3 := fun e => c (UScalar.eq_of_val_eq (h.t.round.1.trans e))
    simp only [c, if_false, List.not_mem_nil, false_imp_iff, implies_true, need_pos trivial, step_ok]
    refine spec_bind (close_spec C h.t h4 l hl hb) fun ⟨r, t⟩ ⟨hr, _⟩ => (spec_ok _).2 ?_
    rcases hr.cases with ⟨_, t', rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
    swap; · rfl
    have := hz.2.2
    exact ⟨{ h with
      t := hz.1, i := by dsimp only [KeyRun.τ]; rw [hz.2.1]; exact hi
      lower := ⟨h.lower.1, fun k => h.lower.2 (by dsimp only at k; omega)⟩
      deals := ⟨h.deals.1, fun k => by dsimp only [KeyRun.τ] at k ⊢; rw [hz.2.1]; exact h.deals.2 (by omega)⟩ }, hz.2.2, rfl, hz.2.1, rfl⟩
end Refine.Ogive.Keygen
