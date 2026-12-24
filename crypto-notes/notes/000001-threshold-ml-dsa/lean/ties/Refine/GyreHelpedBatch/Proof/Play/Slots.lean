import Refine.GyreHelpedBatch.Proof.Play.Good
/-! # Slots of the oracles, numbers as digests, and requests -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

/-! ## Lists of new streams -/
theorem foldl_digest (u : List (Inp × (ℕ → Fq))) : (u.foldl setValues O).digest = O.digest := by
  induction u generalizing O with
  | nil => rfl
  | cons x u ih => exact ih _
theorem foldl_short (u : List (Inp × (ℕ → Fq))) : (u.foldl setValues O).short = O.short := by
  induction u generalizing O with
  | nil => rfl
  | cons x u ih => exact ih _
theorem foldl_miss {u : List (Inp × (ℕ → Fq))} {l p} (h : ∀ x ∈ u, x.1 ≠ (l, p)) : (u.foldl setValues O).values l p = O.values l p := by
  induction u generalizing O with
  | nil => rfl
  | cons x u ih =>
    rw [List.foldl_cons, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    exact if_neg (h x List.mem_cons_self).symm
theorem foldl_hit {u : List (Inp × (ℕ → Fq))} {l p f} (h : ((l, p), f) ∈ u) (same : ∀ x ∈ u, x.1 = (l, p) → x.2 = f) :
    (u.foldl setValues O).values l p = f := by
  induction u generalizing O with
  | nil => cases h
  | cons x u ih =>
    rw [List.foldl_cons]
    by_cases later : ∃ y ∈ u, y.1 = (l, p)
    · obtain ⟨y, hy, e⟩ := later
      have := same y (List.mem_cons_of_mem _ hy) e
      exact ih _ (by rw [← e, ← this]; exact hy) fun z hz => same z (List.mem_cons_of_mem _ hz)
    · rw [foldl_miss _ fun y hy e => later ⟨y, hy, e⟩]
      rcases List.mem_cons.1 h with rfl | h
      · exact if_pos rfl
      · exact absurd ⟨_, h, rfl⟩ later

/-! ## Numbers in bytes -/
theorem ofFn_dig (n : ℕ) : ofFn (dig n) = le 64 n := ofFn_fix 64 _ (le_length _ _)
theorem number_dig {n : ℕ} (h : n < 2 ^ 512) : number (ofFn (dig n)) = n := by
  rw [ofFn_dig, number_le, Nat.mod_eq_of_lt (by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]; exact h)]
theorem dig_inj {m n : ℕ} (hm : m < 2 ^ 512) (hn : n < 2 ^ 512) (h : ofFn (dig m) = ofFn (dig n)) : m = n := by
  rw [← number_dig hm, h, number_dig hn]
theorem nonceOf_dig {n : ℕ} (h : n < 2 ^ 512) : (nonceOf (ofFn (dig n))).val = n := by
  rw [nonceOf, Fin.val_ofNat, number_dig h, Nat.mod_eq_of_lt h]
theorem listed_own {n : ℕ} (h : n < 2 ^ 255) (t : TaskName) : (listed t (ofFn (nonceAt n t))).val = n := by
  have l : (le 32 n).length = 32 := le_length _ _
  have h' : n < 256 ^ 32 := h.trans (by norm_num)
  rw [nonceAt, ofFn_fix 64 _ (by simp), listed, List.take_left' l, List.drop_left' l, number_le, Nat.mod_eq_of_lt h',
    Nat.add_sub_cancel_left, Nat.mod_self, Nat.mul_zero, Nat.add_zero, Fin.val_ofNat,
    Nat.mod_eq_of_lt (h.trans (Nat.pow_lt_pow_right (by decide) (by decide)))]
theorem le_number : ∀ b : Bytes, le b.length (number b) = b
  | [] => rfl
  | a :: b => by
    have := a.2
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number b) / 256 = number b by omega, le_number b]
    congr 1
    exact Fin.ext (by rw [Fin.val_ofNat]; omega)
theorem dig_nonceOf {b : Bytes} (h : b.length = 64) : ofFn (dig (nonceOf b)) = b := by
  have := number_lt b
  rw [h, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul] at this
  rw [ofFn_dig, nonceOf, Fin.val_ofNat, Nat.mod_eq_of_lt this, ← h, le_number]
theorem le4_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : le 4 a = le 4 b) : a = b :=
  (le4_append_inj (a := []) (b := []) ha hb (by simpa using h)).1
theorem run_lt (r : Run c.p) : r.val < 2 ^ 512 := r.2.trans_le c.caps.1
theorem helper_lt (a : Fin c.M) : a.val < 2 ^ 32 := by have := a.2; have := c.valid.2.2.1.2; omega
theorem holder_lt (a : Fin c.N) : a.val < 2 ^ 32 := by have := a.2; have := c.valid.1.2.2; omega
theorem value_lt (g : Fq) : g.val < 2 ^ 32 := g.val_lt.trans (by decide)

/-! ## The oracles of a hand-off or a take -/
section Masks
variable (T : Tab c) (l : ℕ) (e : Spoken c) (S : List (Fin c.N)) (sl : List (Bytes × Fq × Fin c.M × Fin c.N))
/-- The stream of the table for a group, a sender and a signer. -/
def streamAt (g : ℕ) (a : Fin c.M) (j : Fin c.N) : Share c.N := (T (.stream e.2 g a j)).getD 0
def masked : Oracles := (sl.map fun x => ((label "hand-off", [x.1, le 4 x.2.2.1, le 4 x.2.2.2, ofFn (dig l), le 4 x.2.1.val]),
  fun k => ((streamAt T e x.2.1.val x.2.2.1 x.2.2.2).flat S).getD k 0)).foldl setValues (setDigest O (label "label", e.1) (dig l))
theorem has_mapM {α β : Type} {T : Tab c} {f : α → Run' c β} {g : α → β} : ∀ {u : List α}, (∀ x ∈ u, Has T (f x) (g x)) → Has T (u.mapM f) (u.map g)
  | [], _ => by rw [List.mapM_nil]; exact has_pure
  | x :: u, h => by
    rw [List.mapM_cons]
    exact (h x List.mem_cons_self).bind ((has_mapM fun y hy => h y (List.mem_cons_of_mem _ hy)).bind has_pure)
variable {T l e S sl}
theorem has_masks {ω g who} (h : ∀ x ∈ sl, (T (.stream e.2 x.2.1.val x.2.2.1 x.2.2.2)).isSome) :
    Has T (ideal O key ω g who (.masks l e S sl)) (masked O T l e S sl) := by
  refine Has.bind (has_mapM fun x hx => ?_) has_pure
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h x hx)
  have := (has_raw hv).map fun v : Share c.N => ((label "hand-off", [x.1, le 4 x.2.2.1, le 4 x.2.2.2, ofFn (dig l), le 4 x.2.1.val]),
    fun k => (v.flat S).getD k 0)
  simpa only [streamAt, hv, Option.getD_some] using this
theorem masked_short : (masked O T l e S sl).short = O.short := foldl_short _ _
theorem masked_digest (l' p) : (masked O T l e S sl).digest l' p = if (l', p) = (label "label", e.1) then dig l else O.digest l' p :=
  congrFun₂ (foldl_digest _ _) l' p
theorem masked_mac (k a j d) : GyreHelped.mac (masked O T l e S sl) k a j d = GyreHelped.mac O k a j d := by
  rw [GyreHelped.mac, masked_short]; rfl
theorem masked_hit {k g a j} (h : (k, g, a, j) ∈ sl) :
    GyreHelped.masks (masked O T l e S sl) k a j (dig l) g = fun i => ((streamAt T e g.val a j).flat S).getD i 0 := by
  refine foldl_hit _ (List.mem_map.2 ⟨_, h, rfl⟩) fun y hy same => ?_
  obtain ⟨⟨k', g', a', j'⟩, -, rfl⟩ := List.mem_map.1 hy
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at same
  obtain ⟨-, h1, h2, h3⟩ := same
  rw [Fin.ext (le4_inj (helper_lt _) (helper_lt _) h1), Fin.ext (le4_inj (holder_lt _) (holder_lt _) h2),
    le4_inj (value_lt _) (value_lt _) h3]
theorem masked_miss {k} {g : Fq} {a : Fin c.M} {j : Fin c.N} (h : ∀ x ∈ sl, ¬ (x.2.2.1 = a ∧ x.2.2.2 = j)) :
    GyreHelped.masks (masked O T l e S sl) k a j (dig l) g = GyreHelped.masks O k a j (dig l) g := by
  refine foldl_miss _ fun y hy same => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at same
  exact h x hx ⟨Fin.ext (le4_inj (helper_lt _) (helper_lt _) same.2.1), Fin.ext (le4_inj (holder_lt _) (holder_lt _) same.2.2.1)⟩
end Masks

/-! ## Requests -/
section Requests
variable {r : Run c.p} {q : GyreHelped.Request}
/-- The rules, the signers and the senders do not depend on the key. -/
theorem rules_key (pk) : q.Rules (c.setting r pk) ↔ q.Rules (c.setting r 0) := Iff.rfl
theorem S_key (pk) : q.S (c.setting r pk) = q.S (c.setting r 0) := rfl
theorem A_key (pk) : q.A (c.setting r pk) = q.A (c.setting r 0) := rfl
theorem mem_signers {i : Fin c.N} : i ∈ (requestOf r q).signers ↔ i ∈ q.S (c.setting r 0) := List.mem_toFinset
theorem mem_senders {a : Fin c.M} : a ∈ (requestOf r q).senders ↔ a ∈ q.A (c.setting r 0) := List.mem_toFinset
theorem mem_groups {g : ℕ} : g ∈ (requestOf r q).groups ↔ ∃ x ∈ q.groups, x.val = g := List.mem_map
theorem requestOf_rules (h : q.Rules (c.setting r 0)) : (requestOf r q).Rules := by
  obtain ⟨-, -, f3, f4, f5, f6⟩ := h.facts
  obtain ⟨h1, h2, -, -, -, -, h7, -, -, h10, h11⟩ := h
  have e : #(requestOf r q).senders = q.senders.length := (List.toFinset_card_of_nodup f6).trans f4
  refine ⟨fun e => h1 (List.map_eq_nil_iff.1 e), h2.map (ZMod.val_injective _), (List.toFinset_card_of_nodup f5).trans f3,
    List.mem_singleton.2 h7, ?_, ?_⟩
  · rw [e]; show c.h + c.k - 1 + c.h + q.level - 1 < _; rw [h7]; exact h10
  · rw [e]; exact h11
theorem requestOf_level (h : q.Rules (c.setting r 0)) : (requestOf r q).level = c.l := h.2.2.2.2.2.2.1
theorem requestOf_nonce {i : Fin c.N} (h : i ∈ q.S (c.setting r 0)) :
    (requestOf r q).nonces i = nonceOf (q.nonces.getD ((q.S (c.setting r 0)).idxOf i) []) := if_pos h
end Requests
end Refine.GyreHelpedBatch.Play
