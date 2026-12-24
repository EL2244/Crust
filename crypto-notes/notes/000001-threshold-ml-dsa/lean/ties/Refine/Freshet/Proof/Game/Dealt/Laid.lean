import Refine.Freshet.Proof.Game.Dealt.Lists
import Refine.Freshet.Proof.Game.Dealt.Rows
/-! # The form of what is dealt, and the table of the session -/
noncomputable section
namespace Refine.Freshet.Dealt
open Common Rust Spec Classical
open Refine.RangeKeys.Spec (cut numbers)

section Leaves
variable {Q α β : Type} {R : Q → Type}
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h a
  | draw l f ih => exact fun b => ih b
  | ask x f ih => exact fun v => ih v
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_fixed {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → R x) :
    ∀ u ∈ (Common.fixed g p).support, P u := by
  induction p with
  | ret a => exact fun u hu => (PMF.mem_support_pure_iff ..).1 hu ▸ h
  | draw l c ih => exact fun u hu => let ⟨b, _, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu; ih b (h b) u hu
  | ask x c ih => exact ih _ (h _)
end Leaves

theorem count_ok {s : Setting} {first views span k : ℕ} (hs : s.Ok) (h : keyCount s first views span = .ok k) :
    1 ≤ span ∧ views ≤ 16384 ∧ k ≤ 16 ∧ ∀ p < views, p / span < k := by
  have := hs.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold keyCount at h
  split_ifs at h with c
  obtain rfl := Except.ok.inj h
  have h1 : 0 < span := by omega
  refine ⟨h1, by omega, Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h1).2 (by omega)), fun p hp => ?_⟩
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Nat.add_div_right p h1]
  exact Nat.div_le_div_right (by omega)
theorem terms_ok {s : Setting} {x : Bytes} {a e : ℕ} {τ : Terms} (h : readTerms s x a = .ok (τ, e)) :
    τ.Ok s ∧ e = a + 15 + τ.note.length + 1952 * τ.count := by
  unfold readTerms at h
  simp only at h
  split_ifs at h with h1
  generalize c : keyCount s _ _ _ = r at h
  rcases r with _ | k
  · cases h
  simp only [bind, Except.bind] at h
  split_ifs at h with h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have h3 : x[a]!.val ≠ 0 := fun e => h1 (.inr (.inl (Fin.ext e)))
  have h4 := x[a]!.isLt
  have l1 : (cut x (a + 1) x[a]!.val).length = x[a]!.val := by rw [Refine.RangeKeys.cut_length]; omega
  have l2 : (cut x (a + 1 + x[a]!.val + 14) (1952 * k)).length = 1952 * k := by rw [Refine.RangeKeys.cut_length]; omega
  simp only [Terms.Ok, Terms.count, l1, l2, c, Nat.mul_div_cancel_left k (show 0 < 1952 by norm_num)]
  exact ⟨⟨by omega, by omega, trivial, trivial⟩, by omega⟩
end Refine.Freshet.Dealt

namespace Refine.Freshet.Code
open Common Rust Spec Dealt Classical Function _root_.Freshet
open Refine.RangeKeys.Spec (cut pack zeros numbers)
variable [Lock] {Y : Setting}

/-- Each lock has the dealt form, and a key shows all its nonces at once. -/
structure Shaped (m : Views.State Y.St) : Prop where
  locks : ∀ v Φ, m.locks v = some Φ → ∀ k, ∃ ψ, Φ k = Views.poly2 (St := Y.St) ψ
  nonces : ∀ κ, (m.nonces κ 0).isSome → ∀ n < Y.S.cap, (m.nonces κ n).isSome
theorem shaped_empty : Shaped (Views.State.empty : Views.State Y.St) := ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩
/-- The steps of the model keep the form. -/
theorem Shaped.step (ok : Y.Ok) {m : Views.State Y.St} (h : Shaped m) (g : Y.Table) (a : Rho × Mat) (y : Views.Move Y.St) :
    ∀ r ∈ (Common.fixed g (Views.step Y.St a y m)).support, Shaped r.2 := by
  refine leaves_fixed (P := fun r : y.Reply × Views.State Y.St => Shaped r.2) ?_ g
  cases y with
  | hash x => exact fun _ => h
  | oracle z => exact fun _ => h
  | table κ r =>
    simp only [Views.step]; split_ifs
    · refine leaves_bind _ fun ys => leaves_bind _ fun coins => leaves_pure ⟨h.locks, fun κ' => ?_⟩
      by_cases e : κ' = κ
      · subst e
        intro _ n hn
        simp only [update_self]
        rw [dif_pos hn]; rfl
      · simp only [update_of_ne e]; exact h.nonces κ'
    · exact leaves_pure h
  | deal v ψ =>
    simp only [Views.step]; split_ifs
    · refine leaves_bind _ fun φ => leaves_pure ⟨fun v' Φ e k => ?_, h.nonces⟩
      by_cases c : v' = v
      · subst c
        simp only [update_self] at e
        obtain rfl := Option.some.inj e
        have := ok.1.sizes
        exact poly2_shift (St := Y.St) ok.2.1 (show 2 * Y.s.f < Y.s.n by omega) (ψ k) (φ k)
      · simp only [update_of_ne c] at e; exact h.locks v' Φ e k
    · exact leaves_pure h
  | key | entry | notarize | finalize =>
    simp only [Views.step]
    repeat (first | exact leaves_pure ⟨h.locks, h.nonces⟩ | (refine leaves_bind _ fun _ => ?_) | split)
/-- The table T of the session, with all keys, nonces and locks dealt. -/
structure Laid (a : Rho × Mat) (m : Views.State Y.St) (T : Table) : Prop where
  (ok : Y.Ok) (table : T.Ok) (s : T.s = Y.s) (tab : T.tab.length = 64) (shaped : Shaped m)
  (ready : Ready (Y := Y) (fun κ => (m.keys κ).isSome) (fun κ => (m.nonces κ 0).isSome) fun p => (m.locks p).isSome)
  (terms : T.terms = Y.terms (keyBytes Y a fun κ => (m.keys κ).map (·.t)))
  (entries : T.entries = 79 + Y.note.length + 1952 * Y.count + Y.s.t)
omit [Lock] in
/-- A table that is read, with the terms of the session, has its entries at this place. -/
theorem read_entries {O : Oracles} {x keys : Bytes} {T : Table} (ok : Y.Ok) (h : readTable O Y.s x = .ok T) (ht : T.terms = Y.terms keys) :
    T.Ok ∧ T.s = Y.s ∧ T.bytes = x ∧ T.entries = 79 + Y.note.length + 1952 * Y.count + Y.s.t ∧
      T.tab = bytesG O "freshet/table" (le 1 Y.s.n ++ x) 64 ∧ ∀ O', readTable O' Y.s x =
        .ok { T with tab := bytesG O' "freshet/table" (le 1 Y.s.n ++ x) 64 } := by
  unfold readTable at h ⊢
  generalize c : readTerms Y.s x 64 = r at h
  rcases r with _ | ⟨τ, e⟩
  · cases h
  obtain ⟨t1, t2⟩ := terms_ok c
  simp only [bind, Except.bind] at h ⊢
  split_ifs at h with h1 h2 h3
  obtain rfl := Except.ok.inj h
  obtain rfl : τ = Y.terms keys := ht
  have hc : (Y.terms keys).count = Y.count := Except.ok.inj (t1.2.2.1.symm.trans ok.2.2.2.2)
  have hn : (Y.terms keys).note = Y.note := rfl
  rw [not_or, not_not, not_not] at h1
  refine ⟨⟨t1, h1.2, ?_, h1.1, h2⟩, rfl, rfl, by rw [t2, hc, hn], rfl, fun O' => ?_⟩
  · show (numbers (cut x e Y.s.t)).length = Y.s.t
    rw [numbers, List.length_map, Refine.RangeKeys.cut_length]; omega
  · rw [if_neg (not_or.2 ⟨not_not.2 h1.1, not_not.2 h1.2⟩), if_neg (not_not.2 h2), if_neg (not_not.2 h3)]; rfl
variable {a : Rho × Mat} {m : Views.State Y.St} {T : Table} {i : Party Y} {o : Offsets Y}
theorem Laid.fit (h : Laid a m T) {p : ℕ} (hp : p < Y.views) (hn : (T.entry p).nonce ≠ noNonce) :
    (T.entry p).nonce / Y.S.cap = p / Y.S.cap ∧ ∀ u < p, (T.entry u).nonce ≠ noNonce → (T.entry u).nonce < (T.entry p).nonce := by
  have := h.table.2.2.2.2
  rw [h.terms] at this
  exact ⟨(this p hp hn).1, (this p hp hn).2.2⟩
theorem Laid.entries_eq (h : Laid a m T) (κ : ℕ) (v : Fin Y.St.L) : Y.entries T.bytes κ v =
    if κ * Y.S.cap + v < Y.views ∧ (T.entry (κ * Y.S.cap + v)).nonce ≠ noNonce then
      some (⟨(T.entry (κ * Y.S.cap + v)).nonce % Y.S.cap, Nat.mod_lt _ v.pos⟩, (T.entry (κ * Y.S.cap + v)).w1) else none := by
  simp only [Setting.entries, Table.entry, h.entries]
theorem Laid.rising (h : Laid a m T) (κ : ℕ) : Views.Rising (St := Y.St) (Y.entries T.bytes κ) := by
  intro u v huv x y hx hy
  rw [h.entries_eq] at hx hy
  split_ifs at hx hy with c d
  obtain rfl := Option.some.inj hx
  obtain rfl := Option.some.inj hy
  have q (w : Fin Y.St.L) : (κ * Y.S.cap + w) / Y.S.cap = κ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ w.pos, Nat.div_eq_of_lt w.isLt, Nat.zero_add]
  have lt := (h.fit d.1 d.2).2 _ (Nat.add_lt_add_left huv _) c.2
  have e1 := Nat.div_add_mod (T.entry (κ * Y.S.cap + u)).nonce Y.S.cap
  have e2 := Nat.div_add_mod (T.entry (κ * Y.S.cap + v)).nonce Y.S.cap
  rw [(h.fit c.1 c.2).1, q] at e1
  rw [(h.fit d.1 d.2).1, q] at e2
  show _ % Y.S.cap < _ % Y.S.cap
  omega
theorem Laid.place (h : Laid a m T) {M : Bytes} {p : ℕ} (e : T.placeOf M = .ok p) : Y.view M = p ∧ p < Y.views ∧
    p / Y.S.cap < Y.count ∧ ∃ n, Views.entAt (St := Y.St) (Y.entries T.bytes (p / Y.S.cap)) p = some (n, (T.entry p).w1) := by
  obtain ⟨c1, -, -, c2⟩ := count_ok h.ok.1 h.ok.2.2.2.2
  have e1 : T.terms.viewOf M = (Y.terms []).viewOf M := by rw [h.terms]; rfl
  have e2 (v : ℕ) : T.terms.place v = (Y.terms []).place v := by rw [h.terms]; rfl
  unfold Table.placeOf Table.place at e
  unfold Setting.view
  simp only [e1, e2] at e
  generalize (Y.terms []).viewOf M = r at e ⊢
  rcases r with _ | v
  · cases e
  simp only [bind, Except.bind] at e ⊢
  generalize c : (Y.terms []).place v = r at e ⊢
  rcases r with _ | p'
  · cases e
  simp only at e
  split_ifs at e with hn
  obtain rfl := Except.ok.inj e
  have hp : p' < Y.views := by
    unfold Terms.place at c
    split_ifs at c with d
    obtain rfl := Except.ok.inj c
    simp only [Setting.terms] at d ⊢
    omega
  have e3 : p' / Y.S.cap * Y.S.cap + p' % Y.S.cap = p' := Nat.div_add_mod' _ _
  refine ⟨rfl, hp, c2 _ hp, ?_⟩
  rw [Views.entAt, dif_pos (Nat.mod_lt _ c1), h.entries_eq]
  simp only [e3]
  exact ⟨_, if_pos ⟨hp, hn⟩⟩
theorem Laid.key (h : Laid a m T) {p : ℕ} (hp : p < Y.views) :
    ∃ k, m.keys (p / Y.S.cap) = some k ∧ T.terms.keyFor p = (PK.of a k.t).encode := by
  have c := (count_ok h.ok.1 h.ok.2.2.2.2).2.2.2 p hp
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h.ready.1 _ c).1
  refine ⟨k, hk, ?_⟩
  have l (k : PK) : k.encode.length = 1952 := by
    rw [PK.encode_form, List.length_append, bitPack, List.length_ofFn, List.length_ofFn]
  rw [h.terms, Terms.keyFor, keyAt]
  simp only [Setting.terms, keyBytes]
  rw [cut_flat _ (fun _ _ => l _) c, hk, Option.map_some, Option.getD_some]
/-- The holding depends only on what was dealt for the session. -/
theorem dealt_congr {m' : Views.State Y.St} (hk : ∀ κ < Y.count, m'.keys κ = m.keys κ ∧ m'.nonces κ = m.nonces κ)
    (hl : ∀ p < Y.views, m'.locks p = m.locks p) (ok : Y.Ok) : dealt m' i o T = dealt m i o T := by
  have c := (count_ok ok.1 ok.2.2.2.2).2.2.2
  rw [dealt, dealt, List.flatMap_congr (f := record m' i o T) (g := record m i o T) fun p hp => ?_,
    List.flatMap_congr (g := fun κ => List.ofFn (keyShare m i o κ)) fun κ hκ => ?_]
  · rw [keyShare, keyShare, (hk κ (List.mem_range.1 hκ)).1]
  · have hp := List.mem_range.1 hp
    rw [record, record, nonceShare, nonceShare, hl p hp, (hk _ (c p hp)).2]

end Refine.Freshet.Code
