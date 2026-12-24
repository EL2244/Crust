import Refine.Ogive.Proof.Keygen.Close
import Refine.Ogive.Proof.Recover.Record
/-! # The relay -/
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
variable {x : keygen.Relay} {t : Board}

/-- The lengths of the parts of the message of party j. -/
def lensOf (t : Board) (j : ℕ) : List ℕ := t.listedLen j :: if t.round = 3 then (t.d.τ.above j).map (t.d.τ.privateLen j) else []
def deep (v : List (alloc.vec.Vec (alloc.vec.Vec U8))) : List (List Bytes) := v.map (owned ·.val)
theorem new_relay (C : Computes φ) (b : Slice U8) :
    keygen.Relay.new b ⦃ (Gave (fun x t => IsBoard φ x.run t) · ((readDescription (bytes b.val)).map (Board.start φ))) ⦄ := by
  unfold keygen.Relay.new
  refine spec_bind (description_read_spec C b) fun r hr => ?_
  rcases hr.cases with ⟨u, d, rfl, ez, h⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  exacts [then_ok (spec_bind (new_spec h) fun y hy => (spec_ok _).2 hy), then_err (leave_spec rfl)]
/-- A loop over the parties from a on and below b that pushes f j. -/
theorem push_loop (body : Stretch .U16 × alloc.vec.Vec Usize → Result (ControlFlow (Stretch .U16 × alloc.vec.Vec Usize) (alloc.vec.Vec Usize)))
    (f : ℕ → ℕ) (a b : U16) (out : alloc.vec.Vec Usize) (hab : a.val ≤ b.val) (ho : out.val.length ≤ 2 ^ 16)
    (g : U16 → Result Usize) (hg : ∀ j : U16, g j ⦃ r => r.val = f j.val ⦄)
    (hs : ∀ (j : U16) it it' o, core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (some j, it') →
      body (it, o) = (do let i ← g j; let o' ← alloc.vec.Vec.push o i; ok (cont (it', o'))))
    (hd : ∀ it it' o, core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (none, it') → body (it, o) = ok (done o)) :
    loop body (⟨a, b⟩, out) ⦃ r => nats r.val = nats out.val ++ (List.range' a.val (b.val - a.val)).map f ⦄ := by
  have := usize_big
  refine span_loop steps16 body (fun k o => nats o.val = nats out.val ++ (List.range' a.val (k - a.val)).map f) _ a b out (by simp) ?_ ?_
  · intro j it it' o h1 h2 e h
    rw [hs j it it' o e]
    refine spec_bind (hg j) fun i hi => ?_
    have l : o.val.length = out.val.length + (j.val - a.val) := by simpa using congrArg List.length h
    have : j.val < 2 ^ 16 := j.hBounds
    step as ⟨o', ho'⟩
    exact .inl ⟨_, rfl, by rw [map_succ f h1, ← List.append_assoc, ← h, ho', ← hi]; simp [nats]⟩
  · intro it it' o e h
    rw [hd it it' o e]; exact (spec_ok _).2 ⟨_, rfl, by rwa [max_eq_right hab] at h⟩
omit X in
theorem sum_private {τ : Terms} (h : τ.Fit) (f : ℕ → ℕ × ℕ) (l : List ℕ) (hl : l.length ≤ 16) :
    (l.map fun j => τ.privateLen (f j).1 (f j).2).sum ≤ 16 * 1728 :=
  (List.sum_le_card_nsmul _ 1728 fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact (privateLen_le h _ _).2).trans (by simp; omega)
theorem relay_read_spec (h : IsBoard φ x.run t) (j : U16) (hj : j.val ≤ t.d.τ.N) (b : Slice U8) :
    keygen.Relay.read x j b ⦃ (Gave (owned ·.val = ·) · (must .nobody (split (lensOf t j.val) (bytes b.val)))) ⦄ := by
  unfold keygen.Relay.read keygen.Relay.receivers
  have := usize_big; have hT := h.N; have := listedLen_le h.fit j.val; have := h.terms.N
  refine spec_bind (listed_len_spec h j hj) fun i hi => ?_
  step as ⟨v, hv⟩
  refine spec_bind (Pₘ := fun r : U16 => r.val = if t.round = 3 then t.d.τ.N + 1 else j.val + 1) ?_ fun r hr => ?_
  · split
    · next c => rw [if_pos (by rw [← h.round.1, c]; rfl)]; step; omega
    · next c => rw [if_neg fun e : t.round = 3 => c (UScalar.eq_of_val_eq (h.round.1.trans e))]; step; assumption
  refine spec_bind (Pₘ := fun l : alloc.vec.Vec Usize => nats l.val = lensOf t j.val) ?_ fun l hl => ?_
  · unfold keygen.Relay.put_sent_lens keygen.Relay.put_sent_lens_loop
    step as ⟨a, ha⟩
    refine spec_mono (push_loop _ (t.d.τ.privateLen j.val) a r v (by rw [hr]; split <;> omega) (by simp [hv]) (keygen.Relay.sent_len x j)
      (fun l => private_len_spec h.terms j l) (fun l it it' o en => by simp only [keygen.Relay.put_sent_lens_loop.body, en, bind_tc_ok]; rfl)
      fun it it' o en => by simp only [keygen.Relay.put_sent_lens_loop.body, en, bind_tc_ok]; rfl) fun l hl => ?_
    rw [hl, hv, lensOf, ← hi, hr, ha, Terms.above]
    split <;> simp [nats]
  · have := split_spec b l.deref .Nobody (by
      rw [deref_val, hl, lensOf, List.sum_cons]
      split
      · have : ((t.d.τ.above j.val).map (t.d.τ.privateLen j.val)).sum ≤ 16 * 1728 :=
          sum_private h.fit (fun l => (j.val, l)) (t.d.τ.above j.val) (by simp [Terms.above]; omega)
        omega
      · simp; omega)
    rwa [deref_val l, hl] at this
theorem read_all_spec (h : IsBoard φ x.run t) (v : Slice (alloc.vec.Vec U8)) (hv : v.length = t.d.τ.N) :
    keygen.Relay.read_all x v ⦃ w o => let parts j := split (lensOf t j) (owned v.val)[j - 1]!
      Names w t.d.τ.N (fun j => (parts j).isSome) ∧ ((∀ j, 1 ≤ j → j ≤ t.d.τ.N → (parts j).isSome) →
        deep o.val = (List.range' 1 t.d.τ.N).map fun j => (parts j).getD []) ⦄ := by
  unfold keygen.Relay.read_all keygen.Relay.read_all_loop
  have := usize_big; have hT := h.N
  have n : v.len.val = t.d.τ.N := by simpa using hv
  refine index_loop _ (fun k (y : U16 × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) =>
    let parts j := split (lensOf t j) (owned v.val)[j - 1]!
    y.2.val.length ≤ k ∧ Names y.1 k (fun j => (parts j).isSome) ∧ ((∀ j, 1 ≤ j → j ≤ k → (parts j).isSome) →
      deep y.2.val = (List.range' 1 k).map fun j => (parts j).getD [])) _ _ _ _ (by simp) ⟨by simp, names_zero _, fun _ => rfl⟩ ?_ ?_
  · rintro a it it' ⟨w, o⟩ ha en ⟨h1, h2, h3⟩
    unfold nextOf at en
    simp only [keygen.Relay.read_all_loop.body, en, bind_tc_ok, lift]
    dsimp only at h1 h2 h3
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (owned_spec rfl a (by
      rw [owned_length]; have : v.val.length = t.d.τ.N := hv; omega)) fun u hu => ?_
    refine spec_bind (relay_read_spec h j (by omega) _) fun r hr => ?_
    rw [deref_bytes hu, hj] at hr
    cases e : split (lensOf t (a.val + 1)) (owned v.val)[a.val]! <;> rw [e] at hr <;> rcases r with p | w
    · exact hr.elim
    · refine spec_bind (party_spec a (by omega)) fun j' hj' => ?_
      refine spec_bind (first_spec h2 hj' (by simp [e, -List.getElem!_eq_getElem?_getD])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, hw', fun c => ?_⟩
      have := c (a.val + 1) (by omega) le_rfl
      simp [e, -List.getElem!_eq_getElem?_getD] at this
    · dsimp only
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, by simp [ho', h1], names_pass h2 (by simp [e, -List.getElem!_eq_getElem?_getD]), fun c => ?_⟩
      rw [List.range'_concat, List.map_append, ← h3 fun j j1 j2 => c j j1 (by omega), ho']
      simp [deep, Nat.add_comm 1, e, show owned p.val = _ from hr, -List.getElem!_eq_getElem?_getD]
    · exact hr.elim
  · rintro it it' ⟨w, o⟩ en ⟨-, h2, h3⟩
    unfold nextOf at en
    simp only [keygen.Relay.read_all_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ⟨h2, h3⟩⟩
variable {f : ℕ → List Bytes} {T : ℕ} {p : Slice (alloc.vec.Vec (alloc.vec.Vec U8))}
theorem deep_spec (hp : deep p.val = (List.range' 1 T).map f) (a : Usize) (ha : a.val < T) :
    Slice.index_usize p a ⦃ y => owned y.val = f (a.val + 1) ⦄ := by
  have l : p.val.length = T := by simpa [deep] using congrArg List.length hp
  step as ⟨y, hy⟩
  rw [← map_at f ha, ← hp, hy, getElem!_pos _ _ (by simp [deep]; omega)]; simp [deep]
theorem reply_to_spec (hp : deep p.val = (List.range' 1 T).map f) (hT : T ≤ 16) {all : Slice U8} {A : Bytes} (hA : bytes all.val = A)
    (lA : A.length ≤ 2 ^ 20) (a : Usize) (ha : a.val ≤ T)
    (hf : ∀ j, 1 ≤ j → j ≤ a.val → a.val + 1 - j < (f j).length ∧ ((f j)[a.val + 1 - j]!).length ≤ 1728) :
    keygen.reply_to all p a ⦃ r => bytes r.val = A ++ (List.range' 1 a.val).flatMap fun j => (f j)[a.val + 1 - j]! ⦄ := by
  unfold keygen.reply_to keygen.reply_to_loop
  refine spec_bind (vec_bytes hA) fun o ho => ?_
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = A ++ (List.range' 1 k).flatMap fun j => (f j)[a.val + 1 - j]!)
    _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · intro m it it' o hm en ho
    unfold nextOf at en
    simp only [keygen.reply_to_loop.body, en, bind_tc_ok]
    refine spec_bind (deep_spec hp m (by omega)) fun v hv => ?_
    step as ⟨i, hi⟩
    have l := hf (m.val + 1) (by omega) (by omega)
    have hi : i.val = a.val + 1 - (m.val + 1) := by omega
    refine spec_bind (owned_vec hv i (hi ▸ l.1)) fun u hu => ?_
    have : ((List.range' 1 m.val).flatMap fun j => (f j)[a.val + 1 - j]!).length ≤ 1728 * m.val :=
      flat_le fun j j1 j2 => (hf j j1 (by omega)).2
    refine spec_bind (extend_bytes ho (deref_bytes hu) (by rw [hi, List.length_append]; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', hi, List.range'_concat, List.flatMap_append]; simp [Nat.add_comm 1]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [keygen.reply_to_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem replies_spec (hp : deep p.val = (List.range' 1 T).map f) (hT : T ≤ 16) {all : Slice U8} {A : Bytes} (hA : bytes all.val = A)
    (lA : A.length ≤ 2 ^ 20) (k : Usize) {c : Prop} [Decidable c] (hk : k.val = if c then 1 else 0)
    (hf : c → ∀ i j, 1 ≤ j → j < i → i ≤ T → i - j < (f j).length ∧ ((f j)[i - j]!).length ≤ 1728) :
    keygen.replies all p k ⦃ r => owned r.val = (List.range' 1 T).map fun i =>
      A ++ if c then (List.range' 1 (i - 1)).flatMap fun j => (f j)[i - j]! else [] ⦄ := by
  unfold keygen.replies keygen.replies_loop
  have := usize_big
  have n : p.len.val = T := by simpa [deep] using congrArg List.length hp
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (List.range' 1 k).map fun i =>
    A ++ if c then (List.range' 1 (i - 1)).flatMap fun j => (f j)[i - j]! else []) _ _ _ _ (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [keygen.replies_loop.body, en, bind_tc_ok]
    have e : a.val * k.val = if c then a.val else 0 := by rw [hk]; split <;> simp
    have : a.val * k.val ≤ a.val := by rw [e]; split <;> omega
    step as ⟨i, hi⟩
    rw [e] at hi
    refine spec_bind (reply_to_spec hp hT hA lA i (by omega) fun j j1 j2 => ?_) fun v hv => ?_
    · by_cases hc : c
      · rw [if_pos hc] at hi; exact hf hc _ j j1 (by omega) (by omega)
      · rw [if_neg hc] at hi; omega
    have : o.val.length = a.val := by simpa [owned] using congrArg List.length ho
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range'_concat, List.map_append, ← ho, ho']
    by_cases hc : c <;> simp [hc] at hi <;> simp [owned, hv, hi, hc, Nat.add_comm 1]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [keygen.replies_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩
theorem heads_spec (hp : deep p.val = (List.range' 1 T).map f) (hT : T ≤ 16) (hf : ∀ j, 1 ≤ j → j ≤ T → 0 < (f j).length) :
    keygen.heads p ⦃ r => owned r.val = (List.range' 1 T).map fun j => (f j)[0]! ⦄ := by
  unfold keygen.heads keygen.heads_loop
  have := usize_big
  have n : p.len.val = T := by simpa [deep] using congrArg List.length hp
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (List.range' 1 k).map fun j => (f j)[0]!)
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [keygen.heads_loop.body, en, bind_tc_ok, vec_clone]
    refine spec_bind (deep_spec hp a (by omega)) fun v hv => ?_
    refine spec_bind (owned_vec hv 0#usize (hf _ (by omega) (by omega))) fun u hu => ?_
    have : o.val.length = a.val := by simpa [owned] using congrArg List.length ho
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range'_concat, List.map_append, ← ho, ho']; simp [owned, hu, Nat.add_comm 1]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [keygen.heads_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩
theorem round_spec (C : Computes φ) (h : IsBoard φ x.run t) (v : Slice (alloc.vec.Vec U8)) : keygen.Relay.round x v ⦃ r x' =>
    Gave (fun out z => Sames out z.1 ∧ IsBoard φ x'.run z.2) r (t.relay φ (owned v.val)) ∧ ∀ e, r = .Err e → IsBoard φ x'.run t ⦄ := by
  unfold keygen.Relay.round Board.relay Terms.parties below
  have hT := h.N; have e1 := h.terms.N; have e2 := h.round.1
  simp only [lift, bind_tc_ok]
  split
  · next c =>
    rw [need_neg (by rw [owned_length]; scalar_tac)]; exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  next c1 =>
  have n : v.val.length = t.d.τ.N := by scalar_tac
  split
  · next c => rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  next c2 =>
  have h4 : t.round ≤ 4 := by scalar_tac
  have fold j b : t.parts j b = split (lensOf t j) b := rfl
  simp only [fold]
  rw [need_pos ⟨by rw [owned_length, n], h4⟩, step_ok]
  refine spec_bind (read_all_spec h v n) fun ⟨w, o⟩ ⟨hw, ho⟩ => spec_bind (require_spec hw) fun r hr => ?_
  dsimp only at hr ho
  rcases hr.cases with ⟨_, _, rfl, ez, -⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  simp only [branch_ok, bind_tc_ok, step_ok]
  have some := all_ok ez
  have ho : deep o.deref.val = _ := (deref_val o).symm ▸ ho some
  have len j (j1 : 1 ≤ j) (j2 : j ≤ t.d.τ.N) : ((split (lensOf t j) (owned v.val)[j - 1]!).getD []).map List.length = lensOf t j := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (some j j1 j2)
    rw [hz]; exact split_lengths hz
  have head j j1 j2 := length_at (len j j1 j2) (a := 0) (by simp [lensOf])
  refine spec_bind (heads_spec ho hT.2 fun j j1 j2 => (head j j1 j2).1) fun pub hp => ?_
  have lA : ((List.range' 1 t.d.τ.N).map fun j => ((split (lensOf t j) (owned v.val)[j - 1]!).getD [])[0]!).flatten.length ≤ 2 ^ 20 := by
    rw [← List.flatMap_def]
    exact (flat_le (m := 30000) fun j j1 j2 => by rw [(head j j1 (by omega)).2]; exact listedLen_le h.fit j).trans (by omega)
  have hp' : owned pub.deref.val = _ := (deref_val pub).symm ▸ hp
  refine spec_bind (concat_spec _ (by rw [hp']; omega)) fun all hA => ?_
  rw [hp'] at hA
  refine spec_bind (replies_spec (c := t.round = 3) ho hT.2 (deref_bytes hA) lA _ ?_ fun c i j j1 j2 j3 => ?_) fun out hout => ?_
  · by_cases c : t.round = 3
    · rw [if_pos c, decide_eq_true (UScalar.eq_of_val_eq (j := 3#u16) (e2.trans c))]; rfl
    · rw [if_neg c, decide_eq_false fun e => c (by rw [← e2, e]; rfl)]; rfl
  · have := length_at (len j j1 (by omega)) (a := i - j) (by simp [lensOf, c, Terms.above]; omega)
    refine ⟨this.1, this.2.trans_le ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, i - j = m + 1 := ⟨i - j - 1, by omega⟩
    simp only [lensOf, hm, List.getElem_cons_succ, c, if_true, List.getElem_map]
    exact (privateLen_le h.fit _ _).2
  have hb j (j1 : 1 ≤ j) (j2 : j ≤ t.d.τ.N) : (((List.range' 1 t.d.τ.N).map fun j =>
      ((split (lensOf t j) (owned v.val)[j - 1]!).getD [])[0]!)[j - 1]!).length = t.listedLen j := by
    rw [map_at _ (by omega), Nat.sub_add_cancel j1]; exact (head j j1 j2).2
  refine spec_bind (all_listed_spec h _ hp' (by simp) hb) fun l hl => spec_bind (close_spec C h h4 l hl hb) fun ⟨r, y⟩ ⟨hr, hy⟩ => ?_
  rcases hr.cases with ⟨_, _, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  · exact then_ok ((spec_ok _).2 ⟨⟨hout, hz.1⟩, fun _ c => by cases c⟩)
  · exact then_err (then_leave ((spec_ok _).2 ⟨rfl, fun _ _ => hy _ rfl ▸ h⟩))
theorem certifies_spec (C : Computes φ) (h : IsBoard φ x.run t) (gid) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N) {c : Slice U8} {b : Bytes}
    (hc : bytes c.val = b) : keygen.Relay.certifies x gid j c ⦃ r => (r = true ↔ b.length = t.d.τ.certLen j.val ∧ t.d.Signed φ j.val "certify"
      (certified φ (bytes gid.val) j.val (b.take (t.d.τ.secretLen j.val + 64))) (b.drop (t.d.τ.secretLen j.val + 64))) ∧
      t.d.τ.certLen j.val ≤ 6000 ⦄ := by
  unfold keygen.Relay.certifies Terms.certLen
  have := usize_big; have := signature_val; have l := length_of hc
  refine spec_bind (secret_len_spec h.terms j) fun m hm => ?_
  step as ⟨n, hn⟩
  step as ⟨i, hi⟩
  have hn : n.val = t.d.τ.secretLen j.val + 64 := by omega
  split
  · next e =>
    have e : b.length = t.d.τ.secretLen j.val + 64 + 4627 := by scalar_tac
    simp only [lift, bind_tc_ok]
    refine spec_bind (description_key_spec h.d j (Terms.mem_parties.2 hj)) fun k hk => spec_bind (slice_to hc n (by omega)) fun u hu => ?_
    refine spec_bind (certified_spec C gid j u) fun a ha => spec_bind (slice_from hc n (by omega)) fun u' hu' => ?_
    refine spec_mono (identity_verify_spec C "certify" _ _ _ _ hk (by decide) (by decide)) fun r hr => ⟨?_, by omega⟩
    rw [hr, arr_bytes ha, hu, hu', hn]; exact (and_iff_right e).symm
  · next e => exact (spec_ok _).2 ⟨iff_of_false (by simp) fun c => e (by scalar_tac), by omega⟩
omit X in
theorem publicLen_le {τ : Terms} (h : τ.Fit) : τ.publicLen ≤ 2 ^ 17 := by
  have := h.N; have lb := h.blocks_length
  have : τ.blocks.length ≤ 16 := by rw [lb]; split <;> omega
  have : (τ.parties.map τ.idsLen).sum ≤ 16 * 1088 :=
    (List.sum_le_card_nsmul _ 1088 fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact h.idsLen_le j).trans
      (by simp [Terms.parties]; omega)
  unfold Terms.publicLen; omega
omit X in
theorem certLen_le {τ : Terms} (h : τ.Fit) (j : ℕ) : τ.certLen j ≤ 6000 := by
  have := h.N; have lb := h.blocks_length
  have : τ.blocks.length ≤ 16 := by rw [lb]; split <;> omega
  have : (τ.held j).length ≤ τ.blocks.length := List.length_filter_le ..
  unfold Terms.certLen Terms.secretLen Terms.boxedKeys; split <;> omega
theorem gid_spec (C : Computes φ) (h : IsBoard φ x.run t) :
    keygen.Relay.gid x ⦃ a => bytes a.val = keyName φ (t.d.did φ) t.view t.pub ⦄ := by
  unfold keygen.Relay.gid
  refine spec_bind (view_spec h) fun a ha => spec_mono (key_name_spec C _ a _) fun gid hg => ?_
  rwa [h.d.did, ha, deref_bytes h.pub.1] at hg
theorem takes_spec (C : Computes φ) (h : IsBoard φ x.run t) (j : U16) (b : Slice U8) :
    keygen.Relay.takes x j b ⦃ (· = true ↔ t.Takes φ j.val (bytes b.val)) ⦄ := by
  unfold keygen.Relay.takes Board.Takes
  have e1 := h.terms.N; have e2 := h.round.1
  split
  · next c => exact (spec_ok _).2 (iff_of_false (by simp) fun a => absurd (Terms.mem_parties.1 a.1).1 (by scalar_tac))
  next c1 =>
  split
  · next c => exact (spec_ok _).2 (iff_of_false (by simp) fun a => absurd (Terms.mem_parties.1 a.1).2 (by scalar_tac))
  next c2 =>
  have hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N := by scalar_tac
  simp only [Terms.mem_parties.2 hj, true_and]
  split
  · next c =>
    simp only [if_pos (show 4 < t.round by scalar_tac)]
    exact spec_bind (gid_spec C h) fun a ha => spec_mono (certifies_spec C h a j hj rfl) fun r hr => by rw [hr.1, ha]; rfl
  next c =>
  have h4 : t.round ≤ 4 := by scalar_tac
  simp only [if_neg (show ¬ 4 < t.round by omega)]
  unfold keygen.Relay.fits
  refine spec_bind (relay_read_spec h j hj.2 b) fun r hr => ?_
  have fold : t.parts j.val (bytes b.val) = split (lensOf t j.val) (bytes b.val) := rfl
  simp only [fold]
  cases e : split (lensOf t j.val) (bytes b.val) <;> rw [e] at hr <;> rcases r with p | w
  · exact hr.elim
  · exact (spec_ok _).2 (by simp)
  · next L =>
    have hp : owned p.val = L := hr
    have head := length_at (split_lengths e) (a := 0) (by simp [lensOf])
    have l0 : 0 < p.val.length := by rw [← owned_length, hp]; exact head.1
    step as ⟨u, hu⟩
    have hu : bytes u.val = L[0]! := by rw [hu, ← hp]; simp [owned, l0]
    exact spec_mono (passes_spec C h h4 j hj (deref_bytes hu) head.2) fun r hr => hr.trans (by simp)
  · exact hr.elim
theorem finish_relay (C : Computes φ) (h : IsBoard φ x.run t) (v : Slice (alloc.vec.Vec U8)) :
    keygen.Relay.finish x v ⦃ (Gave Same · (t.finish φ (owned v.val))) ⦄ := by
  unfold keygen.Relay.finish Board.finish Terms.parties
  have hT := h.N; have e1 := h.terms.N; have e2 := h.round.1
  simp only [lift, bind_tc_ok]
  split
  · next c => rw [need_neg (by rw [owned_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  next c1 =>
  have n : v.val.length = t.d.τ.N := by scalar_tac
  split
  · next c => rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  next c2 =>
  have h5 : t.round = 5 := by scalar_tac
  rw [need_pos ⟨by rw [owned_length, n], h5⟩, step_ok]
  have lp : t.pub.length ≤ 2 ^ 17 := by rw [h.pub.2, if_pos h5]; exact publicLen_le h.fit
  have hp := deref_bytes h.pub.1
  refine spec_bind (gid_spec C h) fun gid hg => ?_
  refine spec_bind (Pₘ := (Names · t.d.τ.N fun j => t.Certifies φ j (owned v.val)[j - 1]!)) ?_
    fun w hw => spec_bind (require_spec hw) fun r hr => try_then hr (fun _ => residual_err _ _) fun _ _ ez _ => ?_
  · unfold keygen.Relay.uncertified keygen.Relay.uncertified_loop
    have n' : v.len.val = t.d.τ.N := by simpa using n
    rw [← n']
    refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
      simp only [keygen.Relay.uncertified_loop.body, en, bind_tc_ok, lift]
    swap; · rfl
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
    refine spec_bind (owned_spec rfl a (by rw [owned_length]; omega)) fun u hu => ?_
    refine spec_bind (certifies_spec C h gid j' (by omega) (deref_bytes hu)) fun b hb => ?_
    exact spec_bind (first_spec hw hj (by rw [hb.1, hj', hg]; rfl)) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
  have ld := h.d.bytes.2
  have lb : x.run.d.bytes.val.length = t.d.bytes.length := length_of h.d.bytes.1
  have lv : (owned v.val).flatten.length ≤ 2 ^ 20 := by
    have e : owned v.val = (List.range' 1 t.d.τ.N).map fun j => (owned v.val)[j - 1]! := by
      refine List.ext_getElem (by simp [owned, n]) fun a h1 _ => ?_
      simp [List.getElem?_eq_getElem h1]
    rw [e, ← List.flatMap_def]
    exact (flat_le (m := 6000) fun j j1 j2 => by rw [(all_ok ez j j1 (by omega)).1]; exact certLen_le h.fit j).trans (by omega)
  have e4 : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x.run.d.bytes.len)).val = le 4 t.d.bytes.length := by
    rw [u32_to_le]; congr 1; scalar_tac
  refine spec_bind (join_bytes (arr_bytes e4) (deref_bytes h.d.bytes.1) (by simp; omega)) fun d0 h0 => ?_
  refine spec_bind (view_spec h) fun a' ha' => ?_
  have la : t.view.length = 64 := arr_length ha'
  refine spec_bind (extend_bytes h0 (arr_bytes ha') (by simp; omega)) fun d1 h1 => ?_
  refine spec_bind (extend_bytes h1 hp (by simp; omega)) fun d2 h2 => ?_
  refine spec_bind (concat_spec v (by omega)) fun all hA => ?_
  exact spec_bind (extend_bytes h2 (deref_bytes hA) (by simp only [List.length_append, le_length]; omega)) fun d3 h3 => (spec_ok _).2 h3
end Refine.Ogive.Keygen
