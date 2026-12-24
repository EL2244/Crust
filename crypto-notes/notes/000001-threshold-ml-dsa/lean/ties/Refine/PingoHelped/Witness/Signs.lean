import Refine.Pingo.Witness.Signs
import Refine.PingoHelped.Witness.World
import Refine.PingoHelped.Proof.Desk.Combine
import Fips204.Witness.Keccak
/-! # Combine can sign -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Twin
open Fips204 (real ml65 integerToBytes w1Encode ballAfter ballStep)
set_option maxRecDepth 20000
variable {Γ : Family}

/-- Replies can give each vector: Combines puts no limit on what is assembled. -/
theorem any_sum (K : Signer Γ) (b : ℕ) (vw : Bytes) (a0 : Slot Γ) (y : Common.Vec 5 Fq) :
    ∃ replies : List Bytes, replies.length = Γ.row.T ∧ (∀ r ∈ replies, r.length ≤ 32 * (Γ.row.f + 1) + 3680) ∧
      (K.unlocked replies b vw []).run = some (.ok (y, [])) := by
  let L : Common.Vec 5 Fq := ∑ a : Slot Γ with Keeps a, vector (lockOf vw (K.party (K.seat b a)) 0) 0
  let z (p : Place Γ) : Common.Vec 5 Fq := if p = K.seat b a0 then y + L else 0
  let m (p : Place Γ) : Bytes := (List.range (Γ.row.f + 1)).flatMap (fun _ => putF 0) ++
    if K.Active b p then putBits (.replicate 1280 23) (List.ofFn fun i => (z p i).val) else []
  have q : Common.q < 2 ^ 23 := by norm_num [Common.q]
  refine ⟨List.ofFn m, List.length_ofFn, fun r hr => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hr
    simp only [m]
    rw [List.length_append, Rl.flat_length _ 32 _ fun _ _ => Pingo.Witness.putF_length _, List.length_range]
    split_ifs
    · rw [Rl.bits_length]
    · exact Nat.add_le_add_left (Nat.zero_le _) _
  have e := ((Eats.need (e := .Malformed) (c := (List.ofFn m).length = Γ.row.T) List.length_ofFn).bind0
    (f := fun _ => ((List.finRange Γ.row.T).mapM fun p => within (List.ofFn m)[p.val]! do
      let keys ← many (Γ.row.f + 1) element'
      let z ← if K.Active b p then do
          let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
          need (∀ x ∈ v, x < Common.q) .Malformed
          pure fun i : Fin (5 * 256) => (v[i.val]! : Fq)
        else pure 0
      pure (keys, z)) >>= fun r => pure ((r.map (·.2)).sum - ∑ a : Slot Γ with Keeps a, vector (lockOf vw (K.party (K.seat b a)) (r.map (·.1[a.val]!)).sum) 0))
    (Eats.mapM0 (List.finRange Γ.row.T) (fun p => ((List.range (Γ.row.f + 1)).map fun _ => (0 : F), z p)) (fun p _ => by
      rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]
      refine Eats.within ((Eats.many _ (fun _ => putF 0) (fun _ => 0) fun _ => Eats.element 0).bind ?_)
      by_cases h : K.Active b p
      · have lt : ∀ x ∈ List.ofFn fun i => (z p i).val, x < Common.q := fun x hx => by
          obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx; exact ZMod.val_lt _
        have back : (fun i : Fin (5 * 256) => (((List.ofFn fun i => (z p i).val)[i.val]! : ℕ) : Fq)) = z p := funext fun i => by
          rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]; exact ZMod.natCast_zmod_val _
        simp only [if_pos h]
        have len : (List.ofFn fun i => (z p i).val).length = 1280 := List.length_ofFn.trans (by norm_num)
        generalize (List.ofFn fun i => (z p i).val) = u at lt back len ⊢
        have bl : (putBits (.replicate 1280 23) u).length = 3680 := (Rl.bits_length ..).trans (by norm_num)
        have bb := Rl.bits_back 1280 23 u len fun x hx => (lt x hx).trans q
        generalize putBits (.replicate 1280 23) u = w at bl bb ⊢
        generalize List.replicate 1280 23 = ws at bb ⊢
        refine (Eats.take bl).bind1 ((Eats.orElse bb).bind0 ((Eats.need lt).bind0 ?_))
        rw [← back]; exact .pure _
      · have : z p = 0 := if_neg fun e => h ⟨a0, by rw [e]; rfl⟩
        simp only [if_neg h, this]
        exact .pure _)).last) []
  have s1 : (((List.finRange Γ.row.T).map fun p => ((List.range (Γ.row.f + 1)).map fun _ => (0 : F), z p)).map (·.2)).sum = y + L := by
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; simp [z]
  have s2 (a : Slot Γ) : (((List.finRange Γ.row.T).map fun p => ((List.range (Γ.row.f + 1)).map fun _ => (0 : F), z p)).map (·.1[a.val]!)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨_, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hw
    by_cases c : a.val < Γ.row.f + 1
    · rw [getElem!_pos _ _ (by simpa using c), List.getElem_map]
    · rw [getElem!_neg _ _ (by simpa using c)]; rfl
  simp only [s1, s2, List.append_nil] at e
  rw [show y + L - ∑ a : Slot Γ with Keeps a, vector (lockOf vw (K.party (K.seat b a)) 0) 0 = y from add_sub_cancel_right y L] at e
  exact e

/-- The count of turns that SampleInBall has taken after 256 bytes of the number M. -/
def turnsOf (M : ℕ) : ℕ := (List.range' 8 248).foldl (fun i t => if i < 256 ∧ M / 256 ^ t % 256 ≤ i then i + 1 else i) 207
set_option maxRecDepth 100000 in
theorem ball_full : now (hN (.replicate 832 0) 1) (fun N => now (hN (integerToBytes N 48) 2) fun M => Nat.beq (turnsOf M) 256) = true := by
  decide +kernel
theorem encode_zero : w1Encode ml65 (.replicate _ (.replicate _ 0)) = .replicate 768 0 := by
  rewrite [w1Encode, Fips204.simpleBitPack_fun, Fips204.bitsToBytes_fun, Fips204.bitsToInteger_fun, Fips204.integerToBits_fun]; decide +kernel
/-- The hash of mu = 0 and w1 = 0 gives a challenge of full weight. -/
theorem full_weight : ∑ k, Common.sampleInBall (shake (real.h (.replicate 832 0) 48)) k ^ 2 = 49 := by
  have b := ball_full
  rw [now_eq, now_eq, ← h_eq _ 1 48 (by norm_num)] at b
  generalize real.h (.replicate 832 0) 48 = ct at b ⊢
  have e : (ballAfter 49 (real.H ct) 256).2 = turnsOf (hN ct 2) := by
    have step : ∀ (l : List ℕ) (s : (ℕ → ℤ) × ℕ), (∀ t ∈ l, t < 272) → ((l.map (real.H ct)).foldl (ballStep 49 (real.H ct)) s).2 =
        l.foldl (fun i t => if i < 256 ∧ hN ct 2 / 256 ^ t % 256 ≤ i then i + 1 else i) s.2 := fun l => by
      induction l with
      | nil => exact fun _ _ => rfl
      | cons t l ih =>
        intro s h
        rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih _ fun u m => h u (List.mem_cons_of_mem _ m), ← show (real.H ct t).val = hN ct 2 / 256 ^ t % 256 from by
          rw [real, Fips204.Keccak.shake256]; exact sponge_eq 136 (by omega) _ (by decide) ct 2 t (h t (by simp))]
        unfold ballStep
        split <;> rfl
    exact step _ _ fun t m => by have := List.mem_range'_1.1 m; omega
  obtain ⟨w1, ws⟩ := St.after_weight 49 256 (real.H ct)
  rw [e, Nat.eq_of_beq_eq_true b] at ws
  have : ∑ k : Fin 256, Common.sampleInBall (real.out ct) k ^ 2 = ∑ k : Fin 256, (((ballAfter 49 (real.H ct) 256).1 k).natAbs : ℤ) :=
    Finset.sum_congr rfl fun k _ => by
      rw [St.ball_after]
      have := w1 k
      generalize (ballAfter 49 (real.H ct) 256).1 k = z at this
      obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      all_goals rfl
  refine this.trans ?_
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range fun k => ((ballAfter 49 (real.H ct) 256).1 k).natAbs]
  omega
/-- The premises of Combines hold together, and there the translated answered gives a signature on some replies. -/
theorem signs (hw : Words64) : ∃ (Γ : Family) (co : glaze_helped.coordinator.Coordinator) (K : Signer Γ) (D s y x σ A u : _),
    IsDesk co K D ∧ IsAsked K s y ∧ Verifies co.group.val A u ∧ glaze_helped.coordinator.Coordinator.answered co s x = ok (.Ok (some σ)) := by
  obtain ⟨pk, lp, t1⟩ : ∃ pk : Bytes, pk.length = ml65.pkLen ∧ (Fips204.pkDecode ml65 pk).2 = .replicate _ (.replicate _ 0) := by
    have := Fips204.pk_trip (p := ml65) (.replicate 32 0) (.replicate _ (.replicate _ 0)) List.length_replicate (fun i j => by simp)
    exact ⟨_, this.1, congrArg Prod.snd this.2⟩
  have n : ml65.pkLen = 1952 := by decide
  obtain ⟨key, σ, h, -, -, ep, ef, -⟩ := exists_key (Γ := triangle) hw triangle_row (fun _ => rfl) (.refl (Fin 5)) (4 : Fin 5) false 3
    (by norm_num) .Triangle nofun sides { public₁ with t1 := same 6 zero32, pk := vecOf pk } (same 5 zero32)
  generalize signer (Γ := triangle) (.refl (Fin 5)) (4 : Fin 5) σ false 3 = K₀ at h
  let K : Signer triangle := { K₀ with blocks := 1, size := 1 }
  have pkb : bytes key.group.val.public.pk.val = pk := by rw [ep]; exact vecOf_bytes pk (by omega)
  have hv : Verifies key.group.val rows₀ (flat key.group.val.fraction.val) := ⟨by rw [ep]; rfl,
    by have := congrArg List.length pkb; rw [bytes, List.length_map] at this; exact this.trans lp, by rw [ep]; exact matrix_is,
    by rw [pkb, t1, ep]; exact red0 6 le_rfl,
    ⟨by rw [ef]; show 5 ≤ (same 5 zero32).val.length; rw [same_val _ (by norm_num), List.length_replicate], ef ▸ (red0 5 (by norm_num)).1, rfl⟩⟩
  have lr : (K.request 1 1).length ≤ 2 ^ 17 := by
    have twos (l : List ℕ) : (l.flatMap two).length = 2 * l.length := by simpa [input] using input_length [] l
    have a : K.signers.length ≤ 5 := (List.length_filter_le ..).trans List.length_range.le
    have b : K.active.length ≤ 5 := by unfold Signer.active; split <;> simp; exact .inr le_rfl
    simp only [Signer.request, request, List.length_append, two_length, twos]; omega
  let ct := real.h (.replicate 832 0) 48
  have lc : ct.length = 48 := List.length_ofFn
  let pick : Pingo.Pick := ⟨(0#usize, 0#usize), none, same 6 zero32, .from (unbytes (ct ++ .replicate 16 0)) (by simp [lc]), .repeat _ 0#i64⟩
  have ec : (bytes pick.c_tilde.val).take 48 = ct := by simp [pick, lc]
  have w : Mldsa.vi pick.w1.val 6 = .replicate _ (.replicate _ 0) := (red0 6 le_rfl).2
  have z64 := zeros_bytes 64#usize
  let s : glaze_helped.coordinator.Session := ⟨⟨zeros _, 0#usize, vecOf (.replicate 192 0), vecOf (.replicate 1920 0)⟩, 0#u64, zeros _, zeros _, .new _,
    some (pick, .new _), zeros _⟩
  let co : glaze_helped.coordinator.Coordinator := ⟨key.group, key.order, vecOf (K.request 1 1), ⟨1#usize, 1#usize⟩, zeros _, none,
    ⟨.new _, zeros _⟩, zeros _, zeros _⟩
  let D : Desk := ⟨.replicate 64 0, .replicate 64 0, .replicate 64 0, .replicate 64 0, [], none⟩
  let Y : Asked := ⟨⟨.replicate 64 0, 0, .replicate 192 0, .replicate 1920 0⟩, 0, .replicate 64 0, .replicate 64 0, [], some (pick, []), .replicate 64 0⟩
  have hd : IsDesk co K D := ⟨⟨⟨h.group.row, h.group.plan, h.group.engine, h.group.names⟩, h.set.2.2.1, vecOf_bytes _ lr⟩,
    ⟨rfl, rfl, by simp [K], by simp [K], by simp [K], by simp [K]⟩, ⟨z64, z64, z64⟩, ⟨z64, rfl, by simp [D]⟩, .none⟩
  have hs : IsAsked K s Y := ⟨⟨z64, rfl, vecOf_bytes _ (by simp), vecOf_bytes _ (by simp), List.length_replicate, List.length_replicate⟩,
    rfl, z64, z64, rfl, rfl, z64, fun c m => by
      obtain rfl : (pick, []) = c := Option.some.inj m
      refine ⟨⟨rfl, by show (same 6 zero32).val.length = _; rw [same_val _ (by norm_num), List.length_replicate], by simp [pick], by simp [pick], ?_⟩,
        by simp⟩
      dsimp only
      rw [ec, w, encode_zero, ← List.replicate_add]
      exact ⟨rfl, full_weight⟩⟩
  let c := Common.sampleInBall (shake ((bytes pick.c_tilde.val).take 48))
  let o := JointTest.offsetVec (pick.offset.1.val, .ofNat 8 pick.offset.2.val)
  let y : Common.Vec 5 Fq := Common.scale c (flat key.group.val.fraction.val) - Common.modq o
  obtain ⟨r, r1, r2, r3⟩ := any_sum K 0 (.replicate 64 0) (0 : Fin 3) y
  have r1 : r.length = 5 := r1
  let x : Slice (alloc.vec.Vec U8) := .from (r.map vecOf) (fits _ (by simp [r1]))
  have hx : owned x.val = r := by
    show List.map _ (Slice.from _ _).val = r
    rw [Slice.from_val, List.map_map]
    exact (List.map_congr_left fun b hb => vecOf_bytes b ((r2 b hb).trans (by decide))).trans (List.map_id _)
  have g := (combines hw triangle co K D s Y rows₀ _ x hd hs hv).2 pick [] ⟨rfl, Nat.one_pos⟩ rfl
  dsimp only at g
  rw [hx, show (K.unlocked r Y.block.b Y.view []).run = _ from r3] at g
  obtain ⟨_ | _, e, g⟩ := spec_imp_exists g
  swap; exact g.elim
  rename_i a
  have g := g.1
  have z : polys (Common.modq o + y - Common.scale c (flat key.group.val.fraction.val)) = .replicate _ (.replicate _ 0) := by
    have : Common.modq o + y - Common.scale c (flat key.group.val.fraction.val) = 0 := by simp only [y]; abel
    rw [this]; ext i hi k hk; simp [polys]
  have k := some_at_zero rows₀ (.ofFn c) (bytes key.group.val.public.pk.val) ((bytes pick.c_tilde.val).take 48) (by rw [pkb, t1])
  rw [← z, ← w] at k
  have k : (a.map Glaze.text).isSome := g ▸ k
  obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.1 (by simpa using k : a.isSome)
  exact ⟨triangle, co, K, D, s, Y, x, τ, _, _, hd, hs, hv, e⟩

end Refine.PingoHelped.Witness
