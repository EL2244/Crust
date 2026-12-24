import Refine.FrazilLarge.Proof.Coordinator.Base
import Refine.Mldsa.Proof.Verify
/-! # The signature -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
open Refine.Mldsa (vq vi AllRed)

/-- Word j of a list of polynomials. -/
def cell (l : List Mldsa.Poly) (j : ℕ) : U32 := (l[j / 256]!).val[j % 256]!
theorem cell_set {N : Usize} (a : Std.Array Mldsa.Poly N) (r s : Usize) (v : U32) (i j : ℕ) (hr : r.val = i / 256) (hs : s.val = i % 256)
    (h : r.val < a.val.length) : cell (a.set r (a.val[r.val].set s v)).val j = if j = i then v else cell a.val j := by
  unfold cell
  have l := a.val[r.val].property
  by_cases e : j / 256 = r.val
  · rw [Array.set_val_eq, e, getElem!_pos (a.val.set _ _) _ (by simpa using h), List.getElem_set_self, Array.set_val_eq, getElem!_pos a.val _ h]
    split_ifs with c
    · subst c; rw [← hs, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
    · simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_set_ne (by omega)]
  · rw [if_neg (by rintro rfl; omega), Array.set_val_eq]
    simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_set_ne (by omega)]
theorem cell_pair (l : List Mldsa.Poly) {n : ℕ} (i : Fin n) (k : Fin 256) : cell l (finProdFinEquiv (i, k)).val = (l[i.val]!).val[k.val]! := by
  have := k.isLt
  simp only [cell, finProdFinEquiv_apply_val]
  rw [show (k.val + 256 * i.val) / 256 = i.val by omega, show (k.val + 256 * i.val) % 256 = k.val by omega]
theorem below_at {ty m n} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) :
    l.length = n ∧ ∀ (i : ℕ) (hi : i < n) (hl : i < l.length), l[i].val = (x ⟨i, hi⟩).val := by
  refine ⟨by simpa [nats] using congrArg List.length h, fun i hi hl => ?_⟩
  have := congrArg (·[i]?) h
  simpa [nats, List.getElem?_eq_getElem hl, hi] using this

theorem finish_spec {c : Coordinator} (hset : c.verifier.set = .MlDsa65) (hkey : Mldsa.IsPublic c.verifier (bytes c.group.pk.val)) (μ : Digest)
    (y : view.Picked) (fit : (taken y).Fit) (z : Slice U32) (Z : Vec 5 Fq) (hz : Below q z.val Z) :
    Coordinator.finish c μ y z ⦃ r => r.map sent = signature c.group (bytes μ.val) Z (taken y) ⦄ := by
  obtain ⟨Y, eY, -⟩ := fit
  have hy : Below q y.shift.val Y.shift ∧ Below 16 y.pick.w1.val Y.w₁ ∧ bytes y.pick.ctilde.val = Y.pick.ct := by
    simp only [taken, takenOf, Taken.mk.injEq] at eY
    exact ⟨eY.1, eY.2.2.1, eY.2.2.2.1⟩
  have e0 : signature c.group (bytes μ.val) Z (taken y) = (Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used (bytes c.group.pk.val) Y.pick.ct
      (Fips204.ofVec (Z + Y.shift)) (Fips204.ofVec fun i => ((Y.w₁ i).val : ℤ))).filter
      fun sig => Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used (bytes c.group.pk.val) (bytes μ.val) sig = some true := by
    rw [signature, eY]
    simp only [takenOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dif_pos, Fin.eta, Option.getD_some, ZMod.natCast_zmod_val]
    rfl
  rw [e0]
  clear e0 eY
  obtain ⟨lz, gz⟩ := below_at hz
  obtain ⟨ls, gs⟩ := below_at hy.1
  obtain ⟨lw, gw⟩ := below_at hy.2.1
  unfold Coordinator.finish
  step as ⟨n, hn⟩
  step as ⟨out, ho⟩
  step with Calls.PLACES_at 0#usize (by simp) as ⟨i, hi⟩
  have hi : i.val = 1280 := hi
  refine spec_bind (?_ : _ ⦃ (fun x : view.Picked × Std.Array Mldsa.Poly 5#usize => x.1 = y ∧
    ∀ j (hj : j < 1280), (cell x.2.val j).val = ((Z + Y.shift) ⟨j, hj⟩).val) ⦄) ?_
  · unfold Coordinator.finish_loop0
    refine index_loop _ (fun k s => ∀ j (hj : j < 1280), j < k → (cell s.val j).val = ((Z + Y.shift) ⟨j, hj⟩).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' s hk e hs
      simp only [Coordinator.finish_loop0.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have eu : u.val = (Z ⟨k.val, by omega⟩).val := by rw [hu]; exact gz _ _ _
      have ev : v.val = (Y.shift ⟨k.val, by omega⟩).val := by rw [hv]; exact gs _ _ _
      have := ZMod.val_lt (Z ⟨k.val, by omega⟩); have := ZMod.val_lt (Y.shift ⟨k.val, by omega⟩)
      step with Mldsa.add_spec u v (eu ▸ ZMod.val_lt _) (ev ▸ ZMod.val_lt _) as ⟨w, hw0, hw⟩
      step as ⟨r, hr⟩
      step as ⟨t, ht⟩
      step as ⟨a, back, ha, hb⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, fun j hj hjk => ?_⟩
      rw [hb, ha', ha, cell_set s r t w k.val j hr ht]
      split_ifs with c
      · subst c; rw [← ZMod.val_cast_of_lt hw0, hw, eu, ev, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; rfl
      · exact hs j hj (by omega)
    · intro it it' s e hs
      simp only [Coordinator.finish_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, fun j hj => hs j hj (by omega)⟩
  rintro ⟨y1, sum⟩ ⟨ey, hsum⟩
  dsimp only at ey hsum ⊢
  subst y1
  step with Calls.PLACES_at 1#usize (by simp) as ⟨i', hi'⟩
  have hi' : i'.val = 1536 := hi'
  refine spec_bind (?_ : _ ⦃ (fun x : view.Picked × Std.Array Mldsa.Poly 6#usize => x.1 = y ∧
    ∀ j (hj : j < 1536), (cell x.2.val j).val = (Y.w₁ ⟨j, hj⟩).val) ⦄) ?_
  · unfold Coordinator.finish_loop1
    refine index_loop _ (fun k s => ∀ j (hj : j < 1536), j < k → (cell s.val j).val = (Y.w₁ ⟨j, hj⟩).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' s hk e hs
      simp only [Coordinator.finish_loop1.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      have eu : u.val = (Y.w₁ ⟨k.val, by omega⟩).val := by rw [hu]; exact gw _ _ _
      step as ⟨r, hr⟩
      step as ⟨t, ht⟩
      step as ⟨a, back, ha, hb⟩
      step as ⟨w, hw⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, fun j hj hjk => ?_⟩
      rw [hb, ha', ha, cell_set s r t w k.val j hr ht]
      split_ifs with c
      · subst c; rw [← eu]; scalar_tac
      · exact hs j hj (by omega)
    · intro it it' s e hs
      simp only [Coordinator.finish_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, fun j hj => hs j hj (by omega)⟩
  rintro ⟨y1, high⟩ ⟨ey, hhigh⟩
  dsimp only at ey hhigh ⊢
  subst y1
  have e1 : vq sum.val 5 = Fips204.ofVec (Z + Y.shift) := by
    ext i hi k hk
    have := hsum _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 5), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    simp only [vq, Mldsa.rq, Fips204.ofVec, Vector.getElem_ofFn, this, ZMod.natCast_zmod_val]
  have e2 : vi high.val 6 = Fips204.ofVec fun i => ((Y.w₁ i).val : ℤ) := by
    ext i hi k hk
    have := hhigh _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 6), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    simp only [vi, Mldsa.ri, Fips204.ofVec, Vector.getElem_ofFn, this]
  have red : AllRed sum.val 5 := ⟨by simp, fun i hi k hk => by
    have := hsum _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 5), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    exact this ▸ ZMod.val_lt _⟩
  have ct : (bytes y.pick.ctilde.val).take 48 = Y.pick.ct := by rw [List.take_of_length_le (by simp [bytes]), hy.2.2]
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have asm := Mldsa.assemble_total c.verifier y.pick.ctilde.to_slice sum.to_slice high.to_slice out.slice hkey
  have ver := fun s => Mldsa.verify_mu_spec c.verifier μ s hkey
  revert asm ver
  generalize c.verifier = key at hset
  obtain ⟨set, ka, kt, ktr⟩ := key
  dsimp only at hset
  subst hset
  intro asm ver
  refine spec_bind asm ?_
  rintro ⟨good, s⟩ ⟨g1, -, g3⟩
  simp only [Mldsa.par, Array.val_to_slice] at g1 g3 ver
  change (_ ↔ _ ∧ _ ∧ _ ∧ _ ∧ (Fips204.assemble Fips204.ml65 _ _ _ ((bytes y.pick.ctilde.val).take 48) (vq sum.val 5) (vi high.val 6)).isSome) at g1
  change (_ → Fips204.assemble Fips204.ml65 _ _ _ ((bytes y.pick.ctilde.val).take 48) (vq sum.val 5) (vi high.val 6) = _) at g3
  rw [ct, e1, e2] at g1 g3
  clear asm
  show (if good = true then _ else _ : Result _) ⦃ _ ⦄
  split
  · rw [g3 ‹_›]
    step with ver as ⟨v, hv⟩
    rw [deref_val] at hv
    split <;> rw [spec_ok]
    · rw [Option.filter_some, if_pos (by simpa using hv.1 ‹_›)]; rfl
    · rw [Option.filter_some, if_neg (by simpa using mt hv.2 ‹_›)]; rfl
  · rw [spec_ok]
    have := mt g1.2 ‹_›
    rcases e : Fips204.assemble Fips204.ml65 _ _ _ Y.pick.ct _ _ with _ | x
    · rfl
    · refine absurd ⟨by simp, ?_, red, by simp, by rw [e]; rfl⟩ this
      show out.val.length = _
      rw [ho, List.length_replicate]; exact hn

end Refine.FrazilLarge.Desk
