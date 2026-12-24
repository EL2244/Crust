import Refine.GyreHelpedBatch.Main.Keygen
import Refine.GyreHelpedBatch.Witness.Service
import Refine.GyreHelpedBatch.Witness.Outside
import Refine.GyreHelped.Witness
import Refine.GyreHelped.Proof.Exists
/-! # A holder of setting B ends key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Holder
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
abbrev nil : Oracles := ⟨0, 0, 0⟩
abbrev kem : Kem := Refine.GyreHelpedBatch.Witness.flat
variable (w : Member) (y : Party w.c)
theorem s1 (hp : y.phase = .start) : let z := (y.round nil kem w w.task).2
    z.phase = .keys ∧ z.link.n = y.link.n ∧ z.link.me = y.link.me := by
  have one : ∃ o y', y.link.first nil kem = .ok (o, y') ∧ y'.n = y.link.n ∧ y'.me = y.link.me := by
    unfold Linking.first
    simp only []
    rw [if_pos]
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · exact fun _ _ => rfl
  obtain ⟨o, y', e, a, b⟩ := one
  unfold Party.round
  simp only [hp, if_true, e, Except.map]
  exact ⟨trivial, a, b⟩
theorem s2 (hp : y.phase = .keys) (m : Bytes) (h : m.length = (y.link.n - 1) * 3136) : let z := (y.round nil kem w m).2
    z.phase = .ciphers ∧ z.link.n = y.link.n ∧ z.link.me = y.link.me := by
  have two : ∃ o y', y.link.second nil kem m = .ok (o, y') ∧ y'.n = y.link.n ∧ y'.me = y.link.me := by
    unfold Linking.second
    simp only []
    rw [if_pos]
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · exact ⟨h, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨o, y', e, a, b⟩ := two
  unfold Party.round
  simp only [hp, e, Except.map]
  exact ⟨trivial, a, b⟩
theorem s3 (hp : y.phase = .ciphers) (hn : y.link.n = 6) (hm : y.link.me = 3) (h : ¬ w.me < w.c.M) :
    (y.round nil kem w (List.replicate 8000 0)).2.phase = .final := by
  have pe : y.link.peers = [0, 1, 2, 4, 5] := by rw [Linking.peers, hn, hm]; decide
  have three : ∃ keys, y.link.third nil kem (List.replicate 8000 0) = .ok keys := by
    unfold Linking.third
    simp only []
    rw [if_neg (by rw [hn, List.length_replicate]; decide), if_neg (not_not.2 ?_), if_pos]
    · exact ⟨_, rfl⟩
    · exact fun _ _ => rfl
    · intro p hp
      have lt : y.link.peers.idxOf p < 5 := by have := List.idxOf_lt_length_of_mem hp; rw [pe] at this ⊢; exact this
      rw [Linking.part, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
      show List.replicate 32 (0 : Fin 256) = ofFn (0 : Fin 32 → Fin 256)
      decide
  obtain ⟨k, e⟩ := three
  unfold Party.round
  simp only [hp, e, Except.map, if_neg h]
theorem s4 (hp : y.phase = .final) (h : ¬ w.me < w.c.M) (h' : w.me - w.c.M < w.c.N) (x : Party.Handed w.c ⟨_, h'⟩) (ht : x.tag = 0)
    (hx : Refine.GyreHelpedBatch.expand x.rho ≠ none) : (y.round nil kem w x.bytes).2.phase = .done := by
  have e : read (Party.Handed.bytes (i := ⟨_, h'⟩)) x.bytes = some x :=
    read_enc fun x' e => (handed_inj (w := w) x x' (rest := []) (by rw [e, List.append_nil])).1
  unfold Party.round
  simp only [hp, dif_neg h, dif_pos h']
  unfold Party.receive
  rw [e]
  simp only []
  rw [if_neg hx, if_pos fun a => by rw [ht]; rfl]

def c0 : Committee := ⟨3, 2, 3, 1, 1, 1, false⟩
def com : keygen.Committee := ⟨3#usize, 2#usize, 3#usize, 1#usize, 1#usize, 1#usize, false⟩
theorem c0_valid : c0.Valid := by simp [Committee.Valid, c0]
def keyOf (p : ℕ) : Bytes := List.replicate 1568 (if p = 3 then 0 else .ofNat 256 (p + 1))
theorem wire_len (v : List Fq) : (wire v).length = 4 + (23 * v.length + 7) / 8 := by simp [wire]

/-- The translated party is made as a holder of setting B (3 holders, 2 sign, 3 helpers), and four messages take it to its end, where it
gives a public value and a key. -/
theorem holder_done [wd : Wide] : ∃ (X : Streams) (me : Usize) (task : Array U8 32#usize) (keys : alloc.vec.Vec (alloc.vec.Vec U8)) (own : Array U8 64#usize)
    (seed : Array U8 32#usize) (b₁ b₂ b₃ b₄ : Slice U8) (x₀ x₁ x₂ x₃ x₄ : keygen.Party), keygen.Party.new com me task keys own seed = ok (.Ok x₀) ∧
    (∃ r, x₀.round b₁ = ok (r, x₁)) ∧ (∃ r, x₁.round b₂ = ok (r, x₂)) ∧ (∃ r, x₂.round b₃ = ok (r, x₃)) ∧ (∃ r, x₃.round b₄ = ok (r, x₄)) ∧
    x₄.step = .Done ∧ (∃ p x', x₄.take_public = ok (some p, x')) ∧ ∃ k x', keygen.Party.impl.holder_key x₄ = ok (some k, x') := by
  obtain ⟨X, hX⟩ := Refine.GyreHelpedBatch.Witness.any_outside wd nil kem 0
  obtain ⟨task, et⟩ := exists_array 32#usize (b := List.replicate 32 0) (by simp)
  obtain ⟨own, eo⟩ := exists_array 64#usize (b := List.replicate 64 0) (by simp)
  obtain ⟨keys, ek⟩ := exists_map (f := fun s : alloc.vec.Vec U8 => bytes s.val) (l := (List.range 6).map keyOf) (by simp [Refine.GyreHelped.Small])
    fun b hb => exists_bytes (by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hb; rw [Refine.GyreHelped.Small, keyOf, List.length_replicate]; norm_num)
  have nd : ((List.range 6).map keyOf).Nodup := List.Nodup.map_on (fun p hp q hq h => by
    have h' := (List.replicate_right_inj (by decide)).1 h
    rw [List.mem_range] at hp hq
    revert h'; interval_cases p <;> interval_cases q <;> decide) List.nodup_range
  have named : Names kem ⟨c0, c0_valid, 3, by decide, List.replicate 32 0, keyOf, List.replicate 64 0, List.replicate 32 0⟩ com 3#usize task keys own task :=
    ⟨⟨rfl, rfl⟩, ⟨et, eo, et⟩, ⟨ek, by rw [owned, ek]; exact nd⟩, fun p _ => List.length_replicate, rfl⟩
  have short : ∀ k ∈ keys.val, k.val.length < 2 ^ 21 := fun k hk => by
    have : bytes k.val ∈ (List.range 6).map keyOf := ek ▸ List.mem_map_of_mem hk
    obtain ⟨p, -, e⟩ := List.mem_map.1 this
    have := congrArg List.length e
    rw [keyOf, List.length_replicate, bytes, List.length_map] at this
    omega
  obtain ⟨r, e₀, hr⟩ := WP.spec_imp_exists (generates wd X nil kem 0 hX com 3#usize task keys own task short)
  cases r with
  | Err e => exact absurd ⟨_, named⟩ hr.2
  | Ok x₀ =>
    obtain ⟨w, nm, R, r₀, hR⟩ := hr
    obtain ⟨c, valid, me, mem, tk, ks, ow, sd⟩ := w
    obtain ⟨hc, hme⟩ := nm.shape
    obtain rfl : c0 = c := hc
    obtain rfl : 3 = me := hme
    have etk : tk = List.replicate 32 0 := nm.seeds.1.symm.trans et
    subst etk
    revert R
    set w : Member := ⟨c0, valid, 3, mem, List.replicate 32 0, ks, ow, sd⟩ with hw
    intro R r₀ hR
    have nh : ¬ w.me < w.c.M := show ¬ 3 < 3 by decide
    have lt : w.me - w.c.M < w.c.N := show 3 - 3 < 3 by decide
    obtain ⟨rho, A, hA⟩ := Refine.GyreHelped.Witness.expands
    let x : Party.Handed w.c ⟨_, lt⟩ := ⟨rho, 0, 0, fun _ => List.replicate w.c.handed 0,
      fun a => List.replicate (if (⟨_, lt⟩ : Fin w.c.N) ∈ Deal.maskSeeds w.c.N w.c.T a then 0 else w.c.handed) 0, 0,
      fun a => ⟨List.length_replicate, List.length_replicate⟩⟩
    have sx : Refine.GyreHelped.Small x.bytes := by
      have hd : w.c.handed = 9728 := by show 1280 + 3 * 256 * 11 = 9728; norm_num
      have part (a : Fin w.c.M) : (wire (x.v a) ++ wire (x.m a) ++ ofFn (x.tag a)).length ≤ 60000 := by
        rw [List.length_append, List.length_append, wire_len, wire_len, (x.lengths a).1, (x.lengths a).2, List.length_ofFn, hd]
        split <;> norm_num
      rw [Refine.GyreHelped.Small, Party.Handed.bytes, List.length_append, List.length_append, List.length_append, wire_len, List.length_ofFn, List.length_ofFn,
        List.length_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn]
      have := Finset.sum_le_card_nsmul univ (List.length ∘ fun a : Fin w.c.M => wire (x.v a) ++ wire (x.m a) ++ ofFn (x.tag a)) 60000 fun a _ => part a
      rw [card_univ, Fintype.card_fin, smul_eq_mul] at this
      exact lt_of_le_of_lt (Nat.add_le_add_left (this.trans (Nat.mul_le_mul_right 60000 (show w.c.M ≤ 3 from le_rfl))) _) (by norm_num)
    obtain ⟨b₁, f₁⟩ := exists_slice (b := w.task) (by simp [Refine.GyreHelped.Small, w])
    obtain ⟨b₂, f₂⟩ := exists_slice (b := List.replicate 15680 0) (by rw [Refine.GyreHelped.Small, List.length_replicate]; norm_num)
    obtain ⟨b₃, f₃⟩ := exists_slice (b := List.replicate 8000 0) (by rw [Refine.GyreHelped.Small, List.length_replicate]; norm_num)
    obtain ⟨b₄, f₄⟩ := exists_slice sx
    have sm {b : Slice U8} {l : Bytes} (f : bytes b.val = l) (h : Refine.GyreHelped.Small l) : Refine.GyreHelped.Small b.val := by
      rw [← f, bytes, Refine.GyreHelped.Small, List.length_map] at h; exact h
    obtain ⟨⟨q₁, x₁⟩, e₁, -, r₁⟩ := WP.spec_imp_exists ((hR _ _ r₀).2 b₁ (sm f₁ (by simp [Refine.GyreHelped.Small, w])))
    obtain ⟨⟨q₂, x₂⟩, e₂, -, r₂⟩ := WP.spec_imp_exists ((hR _ _ r₁).2 b₂ (sm f₂ (by rw [Refine.GyreHelped.Small, List.length_replicate]; norm_num)))
    obtain ⟨⟨q₃, x₃⟩, e₃, -, r₃⟩ := WP.spec_imp_exists ((hR _ _ r₂).2 b₃ (sm f₃ (by rw [Refine.GyreHelped.Small, List.length_replicate]; norm_num)))
    obtain ⟨⟨q₄, x₄⟩, e₄, -, r₄⟩ := WP.spec_imp_exists ((hR _ _ r₃).2 b₄ (sm f₄ sx))
    rw [f₁, f₂, f₃, f₄] at r₄
    obtain ⟨p₁, n₁, m₁⟩ := s1 w (w.start nil 0) rfl
    obtain ⟨p₂, n₂, m₂⟩ := s2 w _ p₁ (List.replicate 15680 0) (by rw [n₁, List.length_replicate, show (w.start nil 0).link.n = 6 from rfl])
    have p₃ := s3 w _ p₂ (n₂.trans (n₁.trans rfl)) (m₂.trans (m₁.trans rfl)) nh
    have p₄ := s4 w _ p₃ nh lt x rfl (by rw [Refine.GyreHelpedBatch.expand, show x.rho = rho from rfl, hA]; exact Option.some_ne_none _)
    have fin (y₄ : Party w.c) (r : R x₄ y₄) (p : y₄.phase = .done) : x₄.step = .Done ∧ (∃ p x', x₄.take_public = ok (some p, x')) ∧
        ∃ k x', keygen.Party.impl.holder_key x₄ = ok (some k, x') := by
      have en := (hR _ _ r).1
      refine ⟨((WP.spec_ok _).1 en.step).1.2 p, ?_, ?_⟩
      · obtain ⟨⟨o, x'⟩, e, ho⟩ := WP.spec_imp_exists en.key
        cases o with
        | none => exact absurd p ho
        | some p => exact ⟨p, x', e⟩
      · obtain ⟨⟨o, x'⟩, e, ho⟩ := WP.spec_imp_exists en.holder
        cases o with
        | none => exact absurd ⟨p, .inr (show 3 ≤ 3 by decide)⟩ ho
        | some p => exact ⟨p, x', e⟩
    generalize List.replicate 15680 (0 : Fin 256) = m₂' at r₄ p₄
    generalize List.replicate 8000 (0 : Fin 256) = m₃' at r₄ p₄
    exact ⟨X, _, task, keys, own, task, b₁, b₂, b₃, b₄, x₀, x₁, x₂, x₃, x₄, e₀, ⟨_, e₁⟩, ⟨_, e₂⟩, ⟨_, e₃⟩, ⟨_, e₄⟩, fin _ r₄ p₄⟩
end Refine.GyreHelpedBatch.Witness.Holder
