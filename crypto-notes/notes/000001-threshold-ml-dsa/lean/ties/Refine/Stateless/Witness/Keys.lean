import Refine.Stateless.Witness.Outside
import Refine.Stateless.Proof.Sign
import Refine.Mldsa.Witness
/-! # Stored keys, and a run that is ready for steps 6 to 9, exist -/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak.Witness (exF exNonce ltq vf)
open nunatak_stateless

/-- A seed of ρ on which ExpandA ends. -/
theorem seed_ends : ∃ rho, Code.Expands rho := by
  obtain ⟨vk, -, pk, -, hs, -, hp, -⟩ := Refine.Mldsa.Witness.keys_exist .MlDsa65
  obtain ⟨set, m, t1, tr⟩ := vk
  obtain rfl : set = .MlDsa65 := hs
  obtain ⟨hl, ⟨A, hA, -⟩, -⟩ := hp
  have p65 : (Refine.Mldsa.par .MlDsa65).pkLen = 1952 := by decide +kernel
  have hl' : pk.length = 1952 := hl.trans p65
  have l : (Fips204.pkDecode Fips204.ml65 pk).1.length = 32 := by simp [Fips204.pkDecode, Fips204.part, hl']
  refine ⟨fix 32 (Fips204.pkDecode Fips204.ml65 pk).1, ?_⟩
  rw [Code.Expands, ofFn_fix 32 _ l]
  exact Option.isSome_iff_exists.2 ⟨A, hA⟩
/-- For each MAC, a key exists that all four parties store. -/
theorem keys_met (mac : Mac) : ∃ K : Keys, K.Z.mac = mac ∧ K.M = .full 0 ∧ ∃ stored : Party → keys.Keys, ∀ e, HoldsKeys K e (stored e) := by
  obtain ⟨rho, h⟩ := seed_ends
  let z (n : ℕ) : Bytes := List.replicate n 0
  exact ⟨⟨(rho, Code.expand rho), 0, 0, fun _ => z 32, 1, 0, ⟨mac, z 64, fun _ => z 32, fun _ _ => z 32⟩, .full 0⟩, rfl, rfl,
    (Code.stored_iff rfl (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z]) 1#u32 rfl rfl).2 h⟩

theorem exQ {n : ℕ} (x : Fin n → Fq) (h : n ≤ 2 ^ 20) : ∃ v : alloc.vec.Vec U32, Below q v.val x :=
  exF .U32 _ h fun _ => ltq _
theorem exSmall {m n : ℕ} [NeZero m] (x : Fin n → ZMod m) (h : n ≤ 2 ^ 20) (hm : m ≤ 256) :
    ∃ v : alloc.vec.Vec U8, Below m v.val x := exF .U8 _ h fun _ => lt_of_lt_of_le (ZMod.val_lt _) hm
def one {α : Type} (x : α) : alloc.vec.Vec α := .from [x] (by simp; scalar_tac)
/-- Attempt 0 of nonce 0 on the empty message, with the parties 0, 1 and 2 as D, E₁ and E₂. -/
def first : link.Session := ⟨.Attempts, 0#u8, .make 3#usize [0#usize, 1#usize, 2#usize], .new _, one (0#u32, 0#u32)⟩
theorem first_eq : listing first = ⟨true, 0, 0, 1, 2, [], [(0, 0)]⟩ := by simp [listing, first, one]
def idle : adder.Adder := ⟨⟨0#usize, 0#usize, .new _, .new _⟩, .First, 0#usize, arr _ 0, arr _ 0, zeros, zeros, .new _, .new _,
  .new _, .new _, .new _, .new _, .new _, .new _, .new _, .new _, .new _, .new _, 0#usize, .new _, .new _, .new _, .new _,
  .new _, 0#usize, .repeat _ (.repeat _ ⟨.new _, .new _, .new _⟩), false⟩
/-- For all values of the oracles, g and w₁, each evaluator has keys and a run that meet the premises of steps 6 to 8. -/
def Prepared : Prop := ∀ (O : Oracles) (e : Party), e = 1 ∨ e = 2 → ∀ g w1, ∃ K k s dealt r, K.Z.mac = O.mac ∧
  HoldsKeys K e k ∧ K.Fits s e ∧ Begun s (setting O K s e g w1 dealt) r ∧ Ready s (setting O K s e g w1 dealt) [] [] r
theorem ready_met : Prepared := by
  intro O e he g w1
  obtain ⟨K, hm, hw', stored, hk⟩ := keys_met O.mac
  let L := setting O K (listing first) e g w1 0
  have items : L.items = [(0, 0)] := by show (listing first).listed = _; rw [first_eq]; rfl
  have nonces : L.nonces = [0] := by rw [Setting.nonces, items]; rfl
  obtain ⟨f, ef⟩ := Code.exists_slice [] (by simp)
  obtain ⟨mu, -, hmu⟩ := spec_imp_exists (Sign.mu_key (hk e).key.1 f)
  have hmu : bytes mu.val = L.mu := by rw [hmu, ef]; show _ = muOf _ _ (listing first).msg; rw [first_eq]; rfl
  obtain ⟨vg, hg⟩ := exSmall (g 0) (by norm_num) (by norm_num)
  obtain ⟨vw, hw⟩ := exSmall (w1 (0, 0)) (by norm_num) (by norm_num)
  obtain ⟨y, hy⟩ := Code.exists_array 4#usize (P := fun j x => x = (exNonce (L.X 0 j)).choose.1) fun _ => ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := Code.exists_array 4#usize (P := fun j x => x = (exNonce (L.X 0 j)).choose.2) fun _ => ⟨_, rfl⟩
  obtain ⟨xi, hxi⟩ := Code.exists_array 4#usize fun j => exQ (fun i => ((L.X 0 j i).val : Fq)) (by norm_num)
  obtain ⟨x2, hx2⟩ := Code.exists_array 4#usize fun j => exQ (itemPart L.a.2 (L.X 0 j) (L.P (0, 0) j)).low (by norm_num)
  obtain ⟨⟨ct, c⟩, -, hct, hc⟩ := spec_imp_exists (Sign.challenge_spec mu vw.deref _ (by simpa [alloc.vec.Vec.deref] using hw))
  obtain ⟨c0, -, hc0⟩ := spec_imp_exists (Sign.ct0_spec c (stored e).t0.deref _ K.t hc
    (by simpa [alloc.vec.Vec.deref] using (hk e).key.2))
  obtain ⟨sh, hsh⟩ := exQ (L.part L.other (0, 0)).low (by norm_num)
  obtain ⟨ow, how⟩ := exQ (L.own (0, 0)).low (by norm_num)
  obtain ⟨tags, ht⟩ := Code.exists_tags (List.replicate 11 0)
  have lt : tags.length ≤ Usize.max := by rw [ht.length_eq]; simp; scalar_tac
  rw [hmu] at hct hc hc0
  let z : nunatak.field.Gf256 := .repeat _ 0#u64
  let r : party.Run := ⟨first, if e = 1 then .First else .Second, (stored e).me, first.roles, mu, arr _ 0, 0#usize, 0#usize,
    0#usize, idle, .repeat _ none, false, one ⟨0#u32, vg, y, xi, u⟩, one x2, arr _ 0, arr _ 0, arr _ 0, (z, z), .new _,
    arr _ 0, (z, z), .new _, arr _ 0, .from tags lt, one ⟨0#u32, 0#u32, 0#usize, vw, ct, c, c0, sh, ow⟩, one none, .new _,
    0#usize, none⟩
  have b : Begun (listing first) L r := by
    refine ⟨⟨rfl, ?_, rfl, (hk e).me.1, hmu⟩, ?_, ?_, fun _ => ?_⟩
    · rw [first_eq]; simp [Listing.Valid]
      intro ν; exact (List.length_filter_le _ _).trans (by simp)
    · rcases he with rfl | rfl
      exacts [.inl ⟨rfl, by rw [first_eq]; rfl⟩, .inr ⟨rfl, by rw [first_eq]; rfl⟩]
    · rw [nonces, show r.nonces.val = [_] from vf ..]
      refine .cons ⟨rfl, fun _ => hg, fun j _ => ⟨?_, hxi j⟩⟩ .nil
      rw [show y.val[j.val]! = _ from hy j, show u.val[j.val]! = _ from hu j]
      exact (exNonce _).choose_spec
    · rw [items, show r.xi2.val = [_] from vf ..]
      exact .cons (fun j _ => hx2 j) .nil
  refine ⟨K, stored e, listing first, 0, r, hm, hk e, K.fits_whole ⟨_, hw'⟩ .., b, ⟨by rw [first_eq], b, ?_, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · show List.Forall₂ _ _ ((L.items.flatMap _) ++ L.nonces.flatMap _)
    rw [items, nonces, show r.dealer_tags.val = tags from vf ..]
    exact ht
  · show List.Forall₂ _ _ L.items
    rw [items, show r.attempts.val = [_] from vf ..]
    exact .cons ⟨rfl, rfl, by show 0 = L.nonces.idxOf 0; rw [nonces]; rfl, hw, hct, hc, hc0, hsh, how⟩ .nil
  · show _ = L.nonces.map _
    rw [nonces, show r.passes.val = [_] from vf ..]; rfl
  · exact .nil

end Refine.Stateless.Witness
