import Refine.Freshet.Statement.Prepare.Counts
import Refine.Freshet.Witness.Blame.UnnamedRun
import Refine.Freshet.Witness.Honest.Live
/-! # A false complaint on an honest dealer -/
noncomputable section
namespace Refine.Freshet.Prepare.Counts
open Common Rust Spec Classical Honest Blame Unnamed
open Refine.RangeKeys.Spec (Vals cut zeros)
open Fips204.Keccak (cshake256)
open Sharing Greet
variable {R : Run} {out : Deal}

/-- G gives the first bytes of its input, but that byte 1 tells whether the input has n bytes. -/
def echoing (n : ℕ) (_ x : Bytes) (i : ℕ) : Fin 256 := if i = 1 then if x.length = n then 1 else 0 else x[i]!
theorem echoing_at {O : Oracles} {n : ℕ} (h : O.g = echoing n) (lab : String) (x : Bytes) {i : ℕ} (hi : i < 64) :
    (bytesG O lab x 64)[i]! = echoing n [] x i := by
  rw [bytesG, h, Refine.Nilas.first, getElem!_pos _ i (by rwa [List.length_ofFn]), List.getElem_ofFn]; rfl
theorem filled_at {n i : ℕ} (hi : i < n) (x : Bytes) : (filled n x)[i]! = x[i]! := by
  rw [filled, getElem!_pos _ i (by rwa [List.length_ofFn]), List.getElem_ofFn, fix, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
/-- Only one place of the reply begins with 9 and is long enough. -/
theorem only_place {v σ pc s p : Bytes} (hv : ∀ i < v.length, v[i]! ≠ 9) (hσ : σ.length = 64) (sub : s ++ p <:+: v ++ (σ ++ pc))
    (a : s[0]! = 9) (b : s[63]! = 9) (len : p.length = pc.length) : s = σ ∧ p = pc := by
  have long : 64 ≤ s.length := by_contra fun c => by rw [getElem!_neg s 63 (by omega)] at b; cases b
  obtain ⟨u, t, e⟩ := sub
  have n := congrArg List.length e
  simp only [List.length_append] at n
  have front : v.length ≤ u.length := by_contra fun c => hv u.length (by omega) (by
    have := congrArg (·[u.length]!) e
    simp only [List.append_assoc] at this
    simp only [Refine.RangeKeys.append_get!, lt_self_iff_false, if_false, Nat.sub_self, if_pos (show 0 < s.length by omega),
      if_pos (show u.length < v.length by omega)] at this
    rw [← this, a])
  obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [List.append_nil] at e
  exact List.append_inj (List.append_inj e (by omega)).2 (by omega)
theorem kept_keys : (kept R out).keys = R.all R.keys := by
  have : ∀ (L : List ℕ) (c : Checking), (L.foldl (fun c i => (c.take R.O R.g i (deals R out i).front (deals R out i).back).2) c).keys =
      c.keys := fun L => by
    induction L with
    | nil => exact fun _ => rfl
    | cons i L ih => exact fun c => (ih _).trans (by unfold Checking.take; dsimp only; split <;> rfl)
  exact this ..

theorem complained (h : Seven R) (sh : R.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩) (eG : R.O.g = echoing (64 + R.sh.parcelLen R.g 1 6))
    (eK : R.O.kemKey = filled 1568) (eS : R.seed 6 2 = .replicate 64 9) : FalseComplaint := by
  obtain ⟨out, F⟩ := forged h
  have one : 1 ∈ five := by decide
  obtain ⟨m1, p1⟩ := h.mem (l := 1) (by omega) (by omega)
  obtain ⟨m6, p6⟩ := h.mem (l := 6) (by omega) (by omega)
  have r6 : 6 ∈ R.rest 1 := List.mem_filter.2 ⟨m6, by decide⟩
  have f := facing_holds h F one
  have I := inv h.ok h.std.lengths f
  have csh : (kept R out).shape = R.sh := I.seat.shape
  have joined : (kept R out).Joined 6 := by rw [Checking.Joined, kept_keys, all_mem h.toFair _ m6]; exact keys_ne h.toFair 6
  have fr : (kept R out).fronts[1 - 1]! = (R.deal 1).front := kept_fronts h F 1 p1
  let σ := (R.seeds 6)[1 - 1]!
  have dg : keyDig R.O (R.O.kemKey σ) = (R.drawn 1).keys.digests[6 - 1]! :=
    ((on_at (fun l => keyDig R.O (R.ek l 1)) _ p6).trans (if_pos r6)).symm
  have dec : R.O.decaps σ (R.drawn 1).keys.ciphertexts[6 - 1]! = (R.drawn 1).keys.secrets[6 - 1]! := by
    rw [show (R.drawn 1).keys.ciphertexts[6 - 1]! = _ from (on_at (fun l => (R.capsule 1 l).1) _ p6).trans (if_pos r6),
      show (R.drawn 1).keys.secrets[6 - 1]! = _ from parties_at (R.secret 1) p6]
    exact h.decaps 1 m1 6 r6
  obtain ⟨fl, pl, named, passes⟩ := Prepare.passes R.O R.g (R.drawn 1) _ _ 6 σ h.std.lengths I.seat.drew
    ((h.invites.seal 1 m1).trans (if_pos (h.sealed 1 m1))) r6 dec
  generalize hpc : (R.deal 1).parcels[6 - 1]! = pc at pl named passes
  replace pl : pc.length = R.sh.parcelLen R.g 1 6 := pl
  have ne : (R.deal 1).front ≠ [] := List.ne_nil_of_length_pos (by rw [fl, Shape.frontLen]; omega)
  obtain ⟨l₁, rest, es⟩ : ∃ lab rest, σ = bytesG R.O lab (R.seed 6 2 ++ rest) 64 :=
    ⟨_, _, (parties_at _ p1).trans (by simp only [List.append_assoc]; rfl)⟩
  obtain ⟨l₂, ek⟩ : ∃ lab, ∀ k, keyDig R.O k = bytesG R.O lab k 64 := ⟨_, fun _ => rfl⟩
  obtain ⟨l₃, ep⟩ : ∃ lab, ∀ k p, parcelDig R.O k p = bytesG R.O lab (k ++ p) 64 := ⟨_, fun _ _ => rfl⟩
  have sl : σ.length = 64 := es ▸ bytesG_length ..
  have nine {i : ℕ} (hi : i < 64) (n : i ≠ 1) : σ[i]! = 9 := by
    rw [es, echoing_at eG _ _ hi, echoing, if_neg n, eS, Refine.RangeKeys.append_get!, if_pos (by simpa using hi),
      getElem!_pos _ i (by simpa using hi), List.getElem_replicate]
  have free : ¬ (kept R out).Convicts R.O R.g 1 6 σ pc := fun c => c.2.2 (by
    rw [fr, csh, show (kept R out).sid = R.sid from I.seat.sid]
    exact (congrArg Except.toBool passes).trans rfl)
  let parcel i := if i = 1 then pc else zeros (R.sh.parcelLen R.g i 6)
  have eb : reply R.g [2, 0, 0, 0, 0, 0, 0] (fun _ => σ) parcel = [2, 0, 0, 0, 0, 0, 0] ++ (σ ++ pc) := by
    rw [reply, h.parties, show List.filter _ _ = [1] from rfl, List.flatMap_singleton]; rfl
  have fair : ∀ s p, s ++ p <:+: [2, 0, 0, 0, 0, 0, 0] ++ (σ ++ pc) →
      keyDig R.O (R.O.kemKey s) = (R.drawn 1).keys.digests[6 - 1]! → Named R.O (R.deal 1).front 6 (keyDig R.O (R.O.kemKey s)) p →
        p = pc ∧ R.O.decaps s (R.drawn 1).keys.ciphertexts[6 - 1]! = (R.drawn 1).keys.secrets[6 - 1]! := fun s p sub e₁ e₂ => by
    have same {i : ℕ} (hi : i < 64) (n : i ≠ 1) : s[i]! = 9 := by
      have := congrArg (·[i]!) (e₁.trans dg.symm)
      simp only [ek, echoing_at eG _ _ hi, echoing, if_neg n, eK, filled_at (show i < 1568 by omega)] at this
      exact this.trans (nine hi n)
    have len : p.length = pc.length := by
      rw [e₁] at e₂
      have := congrArg (·[1]!) (Eq.trans (Eq.symm e₂) named)
      have kl : (R.drawn 1).keys.digests[6 - 1]!.length = 64 := by rw [← dg, ek]; exact bytesG_length ..
      simp only [ep, echoing_at eG _ _ (show 1 < 64 by omega), echoing, if_true, List.length_append, kl, pl] at this
      split at this
      · omega
      · cases this
    obtain ⟨rfl, rfl⟩ := only_place (by decide) sl sub (same (by omega) (by omega)) (same (by omega) (by omega)) len
    exact ⟨rfl, dec⟩
  have hears : Hears R.O R.g (R.drawn 1) (R.deal 1) (kept R out) (holds R out 1) 6 ([2, 0, 0, 0, 0, 0, 0] ++ (σ ++ pc)) :=
    (if_neg (by decide : ¬ 6 = 1)).mpr fun s p sub _ => hpc ▸ fair s p (hpc ▸ sub)
  have start : Seen R 1 (.checking (kept R out) (holds R out 1)) := .starts f (by rw [kept_named]; nofun)
  have ez : (kept R out).judge R.O R.g 6 ([2, 0, 0, 0, 0, 0, 0] ++ (σ ++ pc)) = { kept R out with named := [6] } := by
    unfold Checking.judge
    dsimp only
    rw [show List.filter _ R.g.s.parties = [1] by rw [h.parties]; rfl, if_pos ⟨p6, joined, by
      simp only [List.length_append, sl, pl, csh, h.n, List.map_singleton, List.sum_singleton]; rfl⟩,
      List.drop_left' (by rw [h.n]; rfl), hear]
    rw [if_neg (fr ▸ ne), List.take_left' sl, cut, List.drop_left' sl, List.take_of_length_le (by rw [pl, csh]), if_neg free, kept_named]
    rfl
  refine ⟨R.O, R.g, R.drawn 1, R.deal 1, R.low, kept R out, holds R out 1, fun _ => σ, parcel, h.n, h.std.lengths, rfl, start, csh.trans sh,
    kept_named, joined, fr, ne, fun i => ⟨sl, ?_⟩, dg, hpc.symm, named, free, ?_⟩
  · rw [csh]
    unfold parcel
    split
    · rw [pl, ‹i = 1›]
    · exact zeros_len _
  · rw [eb]
    exact ⟨hpc ▸ fair, hears, by rw [ez], by rw [ez], .hears _ _ start hears⟩

theorem falseComplaint : FalseComplaint := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Rho, (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn ρ)).isSome := ⟨_, expands⟩
  let g : Group := ⟨⟨7⟩, ⟨[], distinct 7, []⟩, (ρ, 0)⟩
  let sh : Shape := ⟨[1], 0, 1, 1, 48, 15, 0⟩
  let R : Run := ⟨Honest.oracles (echoing (64 + sh.parcelLen g 1 6)), g, [1, 2, 3, 4, 5, 6, 7], sh, fun _ => [], fun _ _ => .replicate 64 9,
    zeros 32, Honest.signs g.m, 0, 3⟩
  have signed : R.Signed R.joinBody := fun i hi =>
    ⟨mark_length .., by fin_cases hi <;> decide, by
      rw [show R.g.m.keys.length = _ from (distinct_facts (n := 7) (by omega)).1]; fin_cases hi <;> decide, verify_iff.2 rfl⟩
  refine complained (R := R) ⟨⟨⟨⟨standard hρ, (by decide : 4 ≤ 7 ∧ 7 ≤ 128), ?_, (by decide : Setting.t ⟨7⟩ ≤ 7), shapes_fit.1, Nat.zero_le _,
    (by decide : Setting.f ⟨7⟩ < 3 ∧ 3 ≤ 7), List.length_replicate⟩, fun _ _ => rfl, signed⟩, fun _ _ => rfl, fun i _ j hj => ?_⟩, rfl, rfl,
    fun _ _ _ => rfl⟩ rfl rfl rfl rfl
  · show Setting.Rising ⟨7⟩ [1, 2, 3, 4, 5, 6, 7]
    unfold Setting.Rising Refine.Nilas.Rising; decide
  · rw [Run.secret, if_pos hj]
    exact filled_twice (by norm_num) _

end Refine.Freshet.Prepare.Counts
