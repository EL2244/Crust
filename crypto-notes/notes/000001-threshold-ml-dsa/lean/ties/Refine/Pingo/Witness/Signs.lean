import Refine.Pingo.Keys
import Refine.Pingo.Main
import Refine.Pingo.Witness.Eats
import Refine.Pingo.Witness.World
import Fips204.Proof.RoundTrip
/-! # Combine can sign -/
noncomputable section
namespace Refine.Pingo.Witness
set_option maxRecDepth 20000
section
open Classical Fips204
/-- Under t1 = 0, assembleOn gives a signature at z = 0 and w1 = 0, for each matrix, challenge and hash. -/
theorem some_at_zero (A : Vector (Vector Rq 5) 6) (c : R) (pk ct : Common.Bytes) (h : (pkDecode ml65 pk).2 = .replicate _ (.replicate _ 0)) :
    (Mldsa.assembleOn ml65 A c pk ct (.replicate _ (.replicate _ 0)) (.replicate _ (.replicate _ 0))).isSome := by
  have z : Fips204.centre (.replicate ml65.l (.replicate 256 0) : Vector Rq ml65.l) = .replicate _ (.replicate _ 0) := by
    simp [Fips204.centre, Common.modpm, Common.q]
  have v : approximation ml65 A (.replicate _ (.replicate _ 0)) c (.replicate _ (.replicate _ 0)) = .replicate _ (.replicate _ 0) := by
    ext i hi k hk
    simp [approximation, Fips204.sub, matrixVector, Fips204.modq, toRq, ringProduct]
  have d0 : Fips204.decompose ml65 0 = (0, 0) := by decide +kernel
  have hh : hintFor ml65 (.replicate _ (.replicate _ 0)) (.replicate _ (.replicate _ 0)) = .replicate _ (.replicate _ false) := by
    ext i hi k hk
    simp [hintFor, highBits, d0]
  have n : Fips204.norm (.replicate ml65.l (.replicate 256 0) : Vector R ml65.l) < ml65.gamma1 - ml65.beta := by decide +kernel
  have w : Fips204.weight (.replicate ml65.k (.replicate 256 false) : Vector R2 ml65.k) ≤ ml65.omega := by decide +kernel
  simp only [Mldsa.assembleOn, z, h, v, hh]
  rw [if_pos ⟨by ext i hi k hk; simp [useHint, d0], n, w⟩]
  rfl
end
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust pingo
open Classical _root_.Pingo
open Common (Bytes Fq)
variable {Γ : Family}
/-- Replies can give each vector: Combines puts no limit on what is assembled. -/
theorem any_sum (j : Place Γ) (party) (b : ℕ) (vw : Bytes) (a0 : Slot Γ) (y : Common.Vec 5 Fq) :
    ∃ replies : List Bytes, replies.length = Γ.row.T ∧ (∀ r ∈ replies, r.length ≤ 32 * (Γ.row.f + 1) + 3680) ∧
      (unlocked j party b vw replies []).run = some (.ok (y, [])) := by
  let L : Common.Vec 5 Fq := ∑ a : Slot Γ with Keeps a, vector (lockOf vw (party (Γ.seat j b a)) 0) 0
  let z (p : Place Γ) : Common.Vec 5 Fq := if p = Γ.seat j b a0 then y + L else 0
  let m (p : Place Γ) : Bytes := (List.range (Γ.row.f + 1)).flatMap (fun _ => putF 0) ++
    if Γ.Active b p then putBits (.replicate 1280 23) (List.ofFn fun i => (z p i).val) else []
  have q : Common.q < 2 ^ 23 := by norm_num [Common.q]
  refine ⟨List.ofFn m, List.length_ofFn, fun r hr => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hr
    simp only [m]
    rw [List.length_append, Rl.flat_length _ 32 _ fun _ _ => Witness.putF_length _, List.length_range]
    split_ifs
    · rw [Rl.bits_length]
    · exact Nat.add_le_add_left (Nat.zero_le _) _
  have e := ((Eats.need (e := .Malformed) (c := (List.ofFn m).length = Γ.row.T) List.length_ofFn).bind0
    (f := fun _ => ((List.finRange Γ.row.T).mapM fun p => within (List.ofFn m)[p.val]! do
      let keys ← many (Γ.row.f + 1) element'
      let z ← if Γ.Active b p then do
          let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
          need (∀ x ∈ v, x < Common.q) .Malformed
          pure fun i : Fin (5 * 256) => (v[i.val]! : Fq)
        else pure 0
      pure (keys, z)) >>= fun r => pure ((r.map (·.2)).sum - ∑ a : Slot Γ with Keeps a, vector (lockOf vw (party (Γ.seat j b a)) (r.map (·.1[a.val]!)).sum) 0))
    (Eats.mapM0 (List.finRange Γ.row.T) (fun p => ((List.range (Γ.row.f + 1)).map fun _ => (0 : F), z p)) (fun p _ => by
      rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]
      refine Eats.within ((Eats.many _ (fun _ => putF 0) (fun _ => 0) fun _ => Eats.element 0).bind ?_)
      by_cases h : Γ.Active b p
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
        first | (rw [← back]; exact .pure _) | (refine (Eats.pure _).bind0 ?_; rw [back]; exact .pure _)
      · have : z p = 0 := if_neg fun e => h ⟨a0, by rw [e]; rfl⟩
        simp only [if_neg h, this]
        first | exact .pure _ | exact (Eats.pure _).bind0 (.pure _))).last) []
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
  rw [show y + L - ∑ a : Slot Γ with Keeps a, vector (lockOf vw (party (Γ.seat j b a)) 0) 0 = y from add_sub_cancel_right y L] at e
  exact e

def vecOf (b : Bytes) : alloc.vec.Vec U8 := .from ((b.take (2 ^ 17)).map fun x => ⟨BitVec.ofFin x⟩) (fits _ (by simp))
theorem vecOf_bytes (b : Bytes) (h : b.length ≤ 2 ^ 17) : bytes (vecOf b).val = b := by
  rw [vecOf, alloc.vec.Vec.from_val, List.take_of_length_le h]
  simp [bytes, List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)
def zero32 : Std.Array U32 256#usize := .repeat _ 0#u32
theorem red0 (n : ℕ) (h : n ≤ 6) : Mldsa.AllRed (same n zero32).val n ∧ Mldsa.vi (same n zero32).val n = .replicate _ (.replicate _ 0) := by
  have e : (same n zero32).val = .replicate n zero32 := same_val _ (by omega)
  refine ⟨⟨by rw [e, List.length_replicate], fun i hi k hk => ?_⟩, ?_⟩
  · rw [e, rep_get _ hi, zero32, Array.repeat_val, rep_get (n := (256#usize).val) _ hk]; decide
  · ext i hi k hk
    simp only [Mldsa.vi, Mldsa.ri, Vector.getElem_ofFn, Vector.getElem_replicate]
    rw [e, rep_get _ hi, zero32, Array.repeat_val, rep_get (n := (256#usize).val) _ hk]; rfl
/-- The premises of Combines hold together, and there the translated answered gives a signature on some replies. -/
theorem signs (hw : Words64) : ∃ (co : coordinator.Coordinator) (s x σ A u : _), OnRow co.group.val.d family.row ∧ Verifies co.group.val A u ∧
    nats co.set.val = List.ofFn (fun p : Fin 5 => p.val) ∧ coordinator.Coordinator.answered co s x = ok (.Ok (some σ)) := by
  obtain ⟨d, set, -, -, hd, hs, -⟩ := exists_seeds hw
  obtain ⟨pk, lp, t1⟩ : ∃ pk : Bytes, pk.length = Fips204.ml65.pkLen ∧ (Fips204.pkDecode Fips204.ml65 pk).2 = .replicate _ (.replicate _ 0) := by
    have := Fips204.pk_trip (p := Fips204.ml65) (.replicate 32 0) (.replicate _ (.replicate _ 0)) List.length_replicate (fun i j => by simp)
    exact ⟨_, this.1, congrArg Prod.snd this.2⟩
  have n : Fips204.ml65.pkLen = 1952 := by decide
  let g : key.Group := { group₀ d with
    «public» := ⟨params.FORMAT, zeros _, matrix₀, same 6 zero32, .new _, vecOf pk, zeros _⟩, fraction := same 5 zero32 }
  have pkb : bytes g.public.pk.val = pk := vecOf_bytes pk (by omega)
  have hv : Verifies g rows₀ (flat g.fraction.val) := ⟨rfl, by have := congrArg List.length pkb; rw [bytes, List.length_map] at this; exact this.trans lp,
    matrix_is, ⟨(red0 6 le_rfl).1, by rw [pkb, t1]; exact (red0 6 le_rfl).2⟩,
    ⟨by show (same 5 zero32).val.length = _; rw [same_val _ (by norm_num), List.length_replicate], (red0 5 (by norm_num)).1, rfl⟩⟩
  let pick : Pick := ⟨(0#usize, 0#usize), none, same 6 zero32, zeros _, .repeat _ 0#i64⟩
  let s : coordinator.Session := ⟨⟨zeros _, 0#usize, .new _, .new _⟩, zeros _, zeros _, .new _, some (pick, .new _), zeros _⟩
  let co : coordinator.Coordinator := ⟨⟨g⟩, set, ⟨0#usize, 0#usize⟩, zeros _, none, ⟨.new _, zeros _⟩, zeros _, zeros _⟩
  let c := Common.sampleInBall (shake ((bytes pick.c_tilde.val).take 48))
  let y : Common.Vec 5 Fq := Common.scale c (flat g.fraction.val) - Common.modq (JointTest.offsetVec (0, 0))
  obtain ⟨r, r1, r2, r3⟩ := any_sum (Γ := family) (4 : Fin 5) (fun p : Fin 5 => p.val) s.block.b.val (bytes s.view.val) (0 : Fin 3) y
  have r1 : r.length = 5 := r1
  let x : Slice (alloc.vec.Vec U8) := .from (r.map vecOf) (fits _ (by simp [r1]))
  have hx : owned x.val = r := by
    show List.map _ (Slice.from _ _).val = r
    rw [Slice.from_val, List.map_map]
    exact (List.map_congr_left fun b hb => vecOf_bytes b ((r2 b hb).trans (by decide))).trans (List.map_id _)
  have h := (combining hw family (4 : Fin 5) (fun p : Fin 5 => p.val) co s rows₀ _ x hd hv hs).2 pick _ (0, 0) rfl rfl
    (by show (same 6 zero32).val.length = _; rw [same_val _ (by norm_num), List.length_replicate]) rfl
  dsimp only at h
  rw [hx, r3] at h
  obtain ⟨_ | _, e, h⟩ := spec_imp_exists h
  swap; exact h.elim
  rename_i a
  have h := h.1
  have z : polys (Common.modq (JointTest.offsetVec (0, 0)) + y - Common.scale c (flat g.fraction.val)) = .replicate _ (.replicate _ 0) := by
    have : Common.modq (JointTest.offsetVec (0, 0)) + y - Common.scale c (flat g.fraction.val) = 0 := by simp only [y]; abel
    rw [this]; ext i hi k hk; simp [polys]
  have w : Mldsa.vi pick.w1.val 6 = .replicate _ (.replicate _ 0) := (red0 6 le_rfl).2
  have k := some_at_zero rows₀ (.ofFn c) (bytes g.public.pk.val) ((bytes pick.c_tilde.val).take 48) (by rw [pkb, t1])
  rw [← z, ← w] at k
  have k : (a.map Glaze.text).isSome := h ▸ k
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 (by simpa using k : a.isSome)
  exact ⟨co, s, x, σ, _, _, hd, hv, hs, e⟩
end Refine.Pingo.Witness
