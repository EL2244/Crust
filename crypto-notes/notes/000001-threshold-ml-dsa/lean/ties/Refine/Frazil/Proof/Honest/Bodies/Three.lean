import Refine.Frazil.Proof.Honest.Coins
/-! # In three rounds the terms add up to σ + b δ -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Common (Bytes)

theorem bodyThree_eq {s : list.Signer} {m : Store} {o : Opened} {w : Waiting} {y} (e : o.bodyThree s m w = some (.ok y)) :
    let p := s.share.group.profile; let j := s.share.me.val
    let seed l n := w.σ.pointK (seedAt w.index l + 2 * n) w.kit.slot.val (2 ^ l)
    let own n := w.σ.ownK (seedAt w.index j + 2 * n) (2 ^ j)
    ∃ a, y = o.sealed s a (paddedK (o.pads s 3 o.accept.length) ((rising o.signers).map fun l =>
      (seed l 0 + inE (deg p) (nats w.kit.bits.val)[firstCell p w.told]! * seed l 1) * o.weightK s w.kit.slot.val)) (kBytes (own 0)) (kBytes (own 0 + own 1)) := by
  simp only [Opened.bodyThree] at e
  rcases c : m.attempt (o.attemptAt o.accept.length) with _ | a <;> rw [c] at e
  · cases e
  · exact ⟨a.1.data, (Except.ok.inj (Option.some.inj e)).symm⟩

theorem three_holds {g all S s d o} (h : Team g all S s d o) (three : Three g.profile) (aes : Cipher) (m : ℕ → Store) (w : ℕ → Waiting)
    (y : ℕ → Opened × Bytes) (rid : Bytes) (i index slot told : ℕ) (b : K) (x : Ident) (H : Held) (hs : slot < g.profile.slots.val) (ht : H.tables = none)
    (hw : ∀ j ∈ members S, (o j).accept.length = i ∧ (w j).σ = ofBatch aes (s j).keys rid ∧ (w j).index = index ∧ (w j).told = told ∧
      (w j).kit.slot.val = slot ∧ (o j).bodyThree (s j) (m j) (w j) = some (.ok (y j)))
    (hb : Shares (pointE (deg g.profile)) (slotK g.profile slot) g.profile.f.val S
      (fun j => inE (deg g.profile) (nats (w j).kit.bits.val)[firstCell g.profile told]!) b) :
    let key l := kBytes ((ofBatch aes all rid).ownK (seedAt index l) (2 ^ l) + b * (ofBatch aes all rid).ownK (seedAt index l + 2) (2 ^ l))
    Board.keysOf g S x H (cutAt ((rising S).map fun j => wrapped d i (o j).chain (y j).2) 0 (termsBytes g.profile)) =
      some (some ((rising S).map key, (rising S).map key)) ∧ ∀ l ∈ members S,
      (b = 0 → (y l).1.chain = chainRejected (o l).chain (key l)) ∧ (b = 1 → (y l).1.accept = (o l).accept ++ [key l ++ List.replicate 32 0]) := by
  intro key
  let bit j := inE (deg g.profile) (nats (w j).kit.bits.val)[firstCell g.profile told]!
  let seed j l n := (ofBatch aes (s j).keys rid).pointK (seedAt index l + n) slot (2 ^ l)
  let own l n := (ofBatch aes all rid).ownK (seedAt index l + n) (2 ^ l)
  let t j := (rising S).map fun l => (seed j l 0 + bit j * seed j l 2) * weight (pointE (deg g.profile)) (slotK g.profile slot) S j
  have body : ∀ j ∈ members S, ∃ a, y j = (o j).sealed (s j) a (paddedK ((o j).pads (s j) 3 i) (t j)) (kBytes (own j 0)) (kBytes (own j 0 + own j 2)) :=
    fun j hj => by
      obtain ⟨e1, e2, e3, e4, e5, e⟩ := hw j hj
      obtain ⟨g1, g2, g3, -⟩ := h.own j hj
      obtain ⟨a, ea⟩ := bodyThree_eq e
      refine ⟨a, ?_⟩
      rw [ea]
      simp only [e1, e2, e3, e4, e5, g1, g2, g3, h.weightK_eq hj, h.ownK aes rid _ hj, Nat.mul_zero, Nat.mul_one, t, seed, bit, own]
  refine ⟨?_, fun l hl => ?_⟩
  · have cut : cutAt ((rising S).map fun j => wrapped d i (o j).chain (y j).2) 0 (termsBytes g.profile) =
        (rising S).map fun j => paddedK ((o j).pads (s j) 3 i) (t j) ++ [] := by
      rw [cutAt, List.map_map]
      refine List.map_congr_left fun j hj => ?_
      obtain ⟨a, ea⟩ := body j (mem_iff.1 hj)
      simp only [Function.comp_apply, ea, Opened.sealed, (h.own j (mem_iff.1 hj)).2.2.2, (hw j (mem_iff.1 hj)).1, wrapped, under_under,
        List.drop_zero, List.append_nil, h.plain j (mem_iff.1 hj), Bool.false_eq_true, if_false]
      exact List.take_left' (by rw [padded_length, termsBytes, if_pos three, List.length_map, h.signers.1])
    have sum : (List.range (rising S).length).map (fun n => xorAt ((rising S).map fun j => paddedK ((o j).pads (s j) 3 i) (t j) ++ []) (32 * n) 32) =
        (rising S).map key := by
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      have hn : n < (rising S).length := by simpa using h2
      rw [List.getElem_map, List.getElem_range, List.getElem_map, xor_padded h 3 i t _ fun j _ => by simpa [t] using hn]
      refine congrArg kBytes ?_
      rw [← h.value (apartE h.row.1 hs) (two_mul _).ge (((h.sharesK aes rid (seedAt index (rising S)[n]) (2 ^ (rising S)[n]) hs).mono
        (Nat.le_add_right _ _)).add (hb.mul (h.sharesK aes rid (seedAt index (rising S)[n] + 2) (2 ^ (rising S)[n]) hs)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [getElem!_pos _ n (by simpa [t] using hn), List.getElem_map, mul_comm]
      rfl
    rw [cut, Board.keysOf, ht]
    simp only [List.length_map, sum]
  · obtain ⟨a, ea⟩ := body l hl
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp only [ea, Opened.sealed, key, own, e, zero_mul, one_mul, add_zero, kBytes_len]

end Refine.Frazil.Honest
