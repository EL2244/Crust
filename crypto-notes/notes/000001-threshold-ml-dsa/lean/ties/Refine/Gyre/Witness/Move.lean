import Gyre.Party.Witness.HonestMove
import Refine.Gyre.Witness.GiftA
import Refine.Gyre.Witness.GiftB
import Refine.Gyre.Witness.GiftC
import Refine.Gyre.Witness.Signed
/-! # Witness: three members of the code hand a key on to a new record of three -/
noncomputable section
namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Common gyre Rust Classical Polynomial
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Witness
open Fips204.Twin (bnd)
variable {vk sk : ℕ → Bytes}

/-- The first three keys sign the two texts of a resharing. -/
def Movers (sk : ℕ → Bytes) : Prop := ∀ i ∈ upTo 3, ∀ p ∈ ["gyre/given", "gyre/stored"],
  (Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used (sk i) (formatted (text p) (zeros 64)) (zeros 32)).isSome
theorem moving_key {n b : ℕ} (h : partCheck n b (contexts.take 2) = true) (h₂ : partCheck n b (contexts.drop 2) = true)
    (h' : moveCheck n = true) : ∃ k : Bytes × Bytes, (k.1.getD 0 0).val = b ∧
    ((∃ ξ, Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used ξ = some (k.1, k.2)) ∧
    ∀ p ∈ ["gyre/link", "gyre/hello", "gyre/header", "gyre/certificate"],
      (Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used k.2 (formatted (text p) (zeros 64)) (zeros 32)).isSome) ∧
    ∀ p ∈ ["gyre/given", "gyre/stored"],
      (Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used k.2 (formatted (text p) (zeros 64)) (zeros 32)).isSome := by
  obtain ⟨pk, sk, e, first, s⟩ := halves_spec h h₂
  obtain ⟨pk', sk', e', s'⟩ := moveCheck_spec h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
  refine ⟨(pk, sk), first, ⟨⟨_, Fips204.keyGenInternal_keeps _ _ _ le_used _ e⟩, fun p hp => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨c, hc, ec⟩ := in_contexts hp
    obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (s c hc)
    rw [ec]
    exact Option.isSome_iff_exists.2 ⟨σ, Fips204.signInternal_keeps _ _ _ _ _ le_used _ eσ⟩
  · obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (s' (text p) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide +kernel))
    rw [show formatted (text p) (zeros 64) = 0 :: Fips204.integerToBytes (text p).length 1 ++ text p ++ .replicate 64 0 by
      simp [formatted, zeros, Party.byte, Fips204.integerToBytes]]
    exact Option.isSome_iff_exists.2 ⟨σ, Fips204.signInternal_keeps _ _ _ _ _ le_used _ eσ⟩
theorem movers : ∃ vk sk, Signers vk sk ∧ Movers sk := by
  obtain ⟨a, a0, a1, a2⟩ := moving_key keyE_first keyE_rest giftA_check
  obtain ⟨b, b0, b1, b2⟩ := moving_key keyF_first keyF_rest giftB_check
  obtain ⟨c, c0, c1, c2⟩ := moving_key keyG_first keyG_rest giftC_check
  obtain ⟨d, d0, d1⟩ := one_key keyD_check
  have ne {x y : Bytes} {m n : ℕ} (hx : (x.getD 0 0).val = m) (hy : (y.getD 0 0).val = n) (h : m ≠ n) : x ≠ y :=
    fun e => h (hx ▸ hy ▸ e ▸ rfl)
  refine ⟨fun i => ([a, a, b, c, d].getD i a).1, fun i => ([a, a, b, c, d].getD i a).2, ⟨?_, fun i hi => ?_⟩, fun i hi => ?_⟩
  · show [a.1, b.1, c.1, d.1].Nodup
    simp [ne a0 b0, ne a0 c0, ne a0 d0, ne b0 c0, ne b0 d0, ne c0 d0]
  · have : i ∈ [1, 2, 3, 4] := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [a1, b1, c1, d1]
  · have : i ∈ [1, 2, 3] := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl
    exacts [a2, b2, c2]
theorem three_four {i : ℕ} (h : i ∈ upTo 3) : i ∈ upTo 4 := mem_upTo.2 (by have := mem_upTo.1 h; omega)
theorem moves_text (h : Signers vk sk) (h' : Movers sk) {i} (hi : i ∈ upTo 3) {p} (hp : p ∈ ["gyre/given", "gyre/stored"]) (r : Bytes) :
    (field 0).verify (vk i) (text p) (zeros 64) (Identity.sign (field 0) { who vk sk i with fresh := r } p (zeros 64)) := by
  obtain ⟨ξ, e⟩ := (h.2 i (three_four hi)).1
  obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (h' i hi p hp)
  obtain ⟨c1, c2⟩ := Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) Fips204.real Mldsa.used (vk i) (sk i)
  obtain ⟨-, l, pr⟩ := c1 ξ e
  have few : (text p).length ≤ 255 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide
  rw [Identity.sign, coins_zero]
  simp only [who, if_pos (three_four hi), oracles, if_pos few, stock, if_pos l, eσ, Option.getD_some]
  exact ⟨few, (c2 l pr _ _ [] [] σ).2.1 eσ⟩
/-- The record of the first three parties, with new link keys. -/
def small (vk sk : ℕ → Bytes) : Committee := ⟨1, 3, zeros 32, zeros 64, zeros 64, (upTo 3).map vk,
  (upTo 3).map fun i => ek (i + 8) ++ (who vk sk i).sign (field 0) "gyre/link" (zeros 64)⟩
theorem small_key {i} (hi : i ∈ upTo 3) : (small vk sk).keys.getD (i - 1) [] = vk i ∧ (small vk sk).linkKey i = ek (i + 8) ∧
    (small vk sk).links.getD (i - 1) [] = ek (i + 8) ++ (who vk sk i).sign (field 0) "gyre/link" (zeros 64) :=
  have l : (small vk sk).links.getD (i - 1) [] = ek (i + 8) ++ (who vk sk i).sign (field 0) "gyre/link" (zeros 64) :=
    Party.Witness.getD_upTo (fun i => ek (i + 8) ++ (who vk sk i).sign (field 0) "gyre/link" (zeros 64)) hi _
  ⟨Party.Witness.getD_upTo _ hi _, by rw [Committee.linkKey, l, List.take_left' (ek_length _)], l⟩
theorem small_valid (h : Signers vk sk) : (small vk sk).Valid (field 0) := by
  refine ⟨le_rfl, le_rfl, le_rfl, (by decide : 3 ≤ 128), rfl, h.1.sublist ((show (upTo 3).Sublist (upTo 4) by decide).map _),
    (List.nodup_range' ..).map_on fun i hi j hj e => later_inj (three_four hi) (three_four hj) ?_, fun i hi => ?_⟩
  · rw [(small_key hi).2.1, (small_key hj).2.1] at e
    exact (List.cons.inj (show byte (i + 8) :: _ = byte (j + 8) :: _ from e)).1
  obtain ⟨k1, k2, k3⟩ := small_key (vk := vk) (sk := sk) hi
  obtain ⟨ξ, e⟩ := (h.2 i (three_four hi)).1
  refine ⟨k1 ▸ ((Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) Fips204.real Mldsa.used _ _).1 ξ e).1,
    by rw [k3, List.length_append, sign_len, ek_length], trivial, ?_⟩
  rw [Committee.signed, k1, k3, List.drop_left' (ek_length _), digest_zero]
  exact signs_text 0 h (three_four hi) (by simp) (who vk sk i).fresh

/-- **An honest resharing by the code.** Three of four members give, each of three newcomers receives a share under a new link seed and signs its receipt,
and with these receipts each old share may go. -/
theorem moves (w : Words64) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧ ∃ me task link fresh held, ∃ new : ℕ → Array U8 64#usize,
    (∀ i ∈ [1, 2, 3], ∀ j ∈ [1, 2, 3], link i ≠ new j) ∧ ∃ s ∈ Run.start me task link fresh held [1, 2, 3], ∃ e ∈ Run.drive me 4 s, e.1 = .Gifts ∧
      ∃ out ∈ got (conduct.Coordinator.gifts e.2.c), out.val.map (·.1.val) = [1, 2, 3] ∧ ∃ receipts : Slice (alloc.vec.Vec U8),
        List.Forall₂ (fun a σ => ∃ b, got (newcomer.receive (me a.1.val) task a.1 (new a.1.val) .Nothing a.2.deref (fresh a.1.val)) = some (.Ok (b, σ)) ∧
          b.party = a.1) out.val receipts.val ∧
        ∃ p ∈ (got (conduct.Coordinator.erasure_proof e.2.c receipts)).join, ∀ i ∈ [1, 2, 3], ∃ a ∈ held i,
          got (newcomer.may_erase a task p.deref) = some true := by
  obtain ⟨vk, sk, h, h'⟩ := movers
  let g : Sharing := ⟨0, 0, zeros 64⟩
  let x : Task := ⟨.reshare, board 0 vk sk, some g, 0, 0, false, some (small vk sk)⟩
  have v : x.Valid (field 0) := ⟨board_valid 0 h, by simp [x], by rintro _ ⟨⟩; exact ⟨small_valid h, (digest_zero ..).symm⟩, by simp [x],
    by rintro _ ⟨⟩ _ ⟨⟩; rfl, nofun, nofun⟩
  have hC : Committed (field 0) x (who vk sk) link fresh [1, 2, 3] :=
    (committed' 0 h rfl v).fewer (show [1, 2, 3].Sublist [1, 2, 3, 4] by decide) le_rfl
  let X₀ := calls (field 0)
  have hA : Answers (field 0) := answers stock_ok (table 0)
  have z64 : (zeros 64).length = 64 := List.length_replicate
  choose me eme using held_who h
  choose lk elk using fun i => held_array 64#usize (link i) (List.length_ofFn ..)
  choose nw enw using fun i => held_array 64#usize (newLink i) List.length_replicate
  choose fr efr using fun i => held_array 64#usize (fresh i) (List.length_ofFn ..)
  obtain ⟨g', eg⟩ := held_sharing g zero_ends z64
  obtain ⟨task, ht, -⟩ := held_task x v ⟨List.length_replicate, z64, z64⟩ (by rintro _ ⟨⟩; exact ⟨List.length_replicate, z64, z64⟩)
    (by simp [x]) (some g') (.some eg)
  have sh : ∀ i, i ∈ [1, 2, 3] → ∃ a, ShareIs a ⟨g, x.who.name (field 0), i, false, fun _ => (X : Fq[X]).eval (i : Fq), link i⟩ := fun i hi =>
    held_share _ zero_ends z64 ((sound' 0).long.1 ..) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; dsimp only; omega) (List.length_ofFn ..)
  choose held eh using sh
  obtain ⟨dec, hs⟩ := Main.runReshares (field 0) w hA
  have hs := hs me task x lk fr (fun i => if hi : i ∈ [1, 2, 3] then some (held i hi) else none) [1, 2, 3] g (small vk sk) fun _ => X
  dsimp only at hs
  rw [show Run.ids me = who vk sk from funext eme, show Run.seeds lk = link from funext elk, show Run.seeds fr = fresh from funext efr] at hs
  obtain ⟨c, xs, -, hl, s, es, q⟩ := hs ht (sound' 0) rfl rfl rfl hC (fun i hi => by rw [dif_pos hi]; exact .some (eh i hi))
    (fun _ => natDegree_X_le) fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩
  replace hl : c.batch.listed = upTo 3 := hl
  obtain ⟨e, ee, e1, out, eo, lo, ⟨Q, -, take⟩, erase⟩ := q (fun i hi => works' 0 h rfl (three_four (hl ▸ hi)) (by simp) _ _) fun i hi _ => by
    rw [digest_zero]
    exact ⟨by rw [Committee.signed, (board_key 0 (three_four (hl ▸ hi))).1]; exact moves_text h h' (hl ▸ hi) (by simp) _, sign_len ..⟩
  have fresh' (i r) : identity (me i) r = { who vk sk i with fresh := r } := by rw [← eme i]; rfl
  have one : ∀ a ∈ out.val, ∃ σ, (∃ b, got (newcomer.receive (me a.1.val) task a.1 (nw a.1.val) .Nothing a.2.deref (fr a.1.val)) = some (.Ok (b, σ)) ∧
      b.party = a.1) ∧ (small vk sk).signed (field 0) a.1.val "gyre/stored" (zeros 64) (bytes σ.val) ∧ σ.val.length = sigBytes := fun a ha => by
    have hj : a.1.val ∈ upTo 3 := show _ ∈ (small vk sk).all from lo ▸ List.mem_map_of_mem ha
    obtain ⟨b, eb, b1, b2⟩ := take a ha (me a.1.val) (nw a.1.val) (fr a.1.val)
      (by rw [(small_key hj).1, fresh', who, if_pos (three_four hj)])
      (by rw [(small_key hj).2.1, enw]; exact congrArg stock.kemKey (newLink_seed 0 _)) (by rintro _ _ _ ⟨⟩; rfl)
    rw [digest_zero, fresh'] at b2
    exact ⟨b.2, ⟨b.1, eb, UScalar.eq_of_val_eq b1.party⟩, by rw [Committee.signed, (small_key hj).1, b2]; exact moves_text h h' hj (by simp) _,
      by rw [← bytes_length, b2, sign_len]⟩
  choose! σ hσ using one
  obtain ⟨rs, ers⟩ := Run.vec_of (out.val.map σ) (by rw [List.length_map]; exact out.property)
  obtain ⟨p, ep, hp⟩ := erase rs.deref (by
    rw [deref_val, ers, ← lo, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same, digest_zero]
    exact fun a ha => (hσ a ha).2)
  refine ⟨X₀, _, hA, me, task, lk, fr, _, nw, fun i hi j hj e => ?_, s, es, e, ee, by revert e1; cases e.1 <;> simp [EventIs], out, eo, lo, rs.deref, ?_, p, ep,
    fun i hi => ⟨held i hi, dif_pos hi, hp i _ ⟨_, rfl, eh i hi⟩⟩⟩
  · have := congrArg Fin.val (List.cons.inj (show byte i :: _ = byte (j + 8) :: _ from
      (link_eq (three_four hi)).symm.trans ((elk i).symm.trans (e ▸ enw j)))).1
    have a := mem_upTo.1 (show i ∈ upTo 3 from hi); have b := mem_upTo.1 (show j ∈ upTo 3 from hj)
    rw [val_byte (by omega), val_byte (by omega)] at this
    omega
  rw [deref_val, ers, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun a ha => (hσ a ha).1
end Refine.Gyre.Witness
