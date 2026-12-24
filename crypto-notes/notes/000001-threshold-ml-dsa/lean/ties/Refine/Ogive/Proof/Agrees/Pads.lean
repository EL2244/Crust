import Refine.Ogive.Proof.Agrees.Decodes
import Refine.Ogive.Proof.Halves.Parts
import Refine.Ogive.Proof.Sets.Math
/-! # The pads of Commit cancel -/
noncomputable section
namespace Refine.Ogive
open Classical
open Common hiding part
open Fips204 (part)
open Blocks

theorem steps_upTo {α : Type} {f : ℕ → Step α} {g : ℕ → α} : ∀ n, (∀ j < n, f j = .ok (g j)) → (List.range n).mapM f = .ok (upTo n g)
  | 0, _ => rfl
  | n + 1, h => by rw [steps_succ (steps_upTo n fun j hj => h j (by omega)) (h n (by omega)), upTo_succ]
theorem somes_upTo {α : Type} {f : ℕ → Option α} {g : ℕ → α} : ∀ n, (∀ j < n, f j = some (g j)) → (List.range n).mapM f = some (upTo n g)
  | 0, _ => rfl
  | n + 1, h => by rw [somes_succ (somes_upTo n fun j hj => h j (by omega)) (h n (by omega)), upTo_succ]
theorem part_upTo {α : Type} {n K j : ℕ} {f : ℕ → List α} (h : ∀ i < K, (f i).length = n) (hj : j < K) :
    part (upTo K f).flatten (n * j) n = f j := by
  rw [flatten_part (fun v hv => by obtain ⟨i, hi, rfl⟩ := mem_upTo.1 hv; exact h i hi) (by simpa using hj), upTo_get _ hj]
theorem upTo_pairs {α : Type} (E : ℕ → List α) (K : ℕ) : (upTo K fun j => E (2 * j) ++ E (2 * j + 1)).flatten = (upTo (2 * K) E).flatten := by
  induction K with
  | zero => rfl
  | succ K ih => rw [upTo_succ, Nat.mul_succ, upTo_succ, upTo_succ, List.flatten_append, ih]; simp
/-- 768 values below m. -/
def Half (m : ℕ) (v : List ℕ) : Prop := v.length = 768 ∧ ∀ y ∈ v, y < m
theorem Half.plus {m : ℕ} (hm : 0 < m) {a b : List ℕ} (ha : a.length = 768) (hb : b.length = 768) : Half m (plus m a b) := by
  refine ⟨by rw [Ogive.plus, List.length_zipWith, ha, hb]; rfl, fun u hu => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  rw [show (Ogive.plus m a b)[i] = _ from List.getElem_zipWith]; exact Nat.mod_lt _ hm
theorem unpad_one {m a b p q : ℕ} (hm : 0 < m) : subMod (((a + p) % m + (b + q) % m) % m) ((p + q) % m) m = (a + b) % m := by
  have lt := Nat.mod_lt (p + q) hm
  have e : ((a + p) % m + (b + q) % m) % m + m - (p + q) % m + (p + q) ≡ a + b + (p + q) [MOD m] := by
    have s : ((a + p) % m + (b + q) % m) % m + m - (p + q) % m + (p + q) % m = ((a + p) % m + (b + q) % m) % m + m := by omega
    refine ((Nat.mod_modEq (p + q) m).symm.add_left _).trans ?_
    rw [s, show a + b + (p + q) = a + p + (b + q) by omega]
    simp [Nat.ModEq]
  exact Nat.ModEq.add_right_cancel' _ e
theorem unpad {m : ℕ} (hm : 0 < m) {a b p q : List ℕ} (ha : a.length = 768) (hb : b.length = 768) (hp : p.length = 768) (hq : q.length = 768) :
    minus m (plus m (plus m a p) (plus m b q)) (plus m p q) = plus m a b :=
  List.ext_getElem (by simp [minus, plus, ha, hb, hp, hq]) fun i _ _ => by simp only [minus, plus, List.getElem_zipWith, unpad_one hm]
theorem unpads : Unpads := by
  rintro φ c x sd parts r ⟨hρ, hS, hk, hc, hs⟩
  choose! pads tail h1 h2 h3 h4 h5 using hs
  have hb := Row.h_bounds hρ
  have wc := c.g.τ.width_cases
  have lp : c.places.length = c.g.τ.width := hS.length
  generalize hm : c.g.τ.row.m = m at *
  generalize hw : c.g.τ.width = w at *
  obtain ⟨q, hq, q4⟩ : ∃ q, q = (if c.g.τ.form = .three then 2 else 3) ∧ q < w := ⟨_, rfl, by split <;> simp_all⟩
  have add (f : ℕ → List ℕ) : addHalves c.g.τ.form m f = (plus m (f 0) (f 2), plus m (f 1) (f q)) := by rw [hq]; rfl
  have pad (p) (hp : p < w) (j) (hj : j < x.count) : (pads p)[j]!.length = 768 := by
    obtain ⟨l, s⟩ := pads_shape hρ (h1 p hp)
    rw [getElem!_pos _ j (by omega)]; exact (s _ (List.getElem_mem _)).1
  generalize hP : (fun p j => plus m (parts p j) (pads p)[j]!) = P
  have eP (p j) : plus m (parts p j) (pads p)[j]! = P p j := by rw [← hP]
  simp only [eP] at h5
  have half (p) (hp : p < w) (j) (hj : j < x.count) : Half m (P p j) := eP p j ▸ Half.plus (by omega) (h4 p hp j hj).1 (pad p hp j hj)
  have cm (p) : (commitment φ c.g x.pid x.first x.count c.places[p]! (sd p)).1.length = 64 := read_length ..
  have body (p) (hp : p < w) : (upTo x.count fun j => c.g.τ.row.enc (P p j)).flatten.length = c.g.τ.row.h * x.count := by
    rw [flatten_length (n := c.g.τ.row.h) fun v hv => ?_, upTo_length]
    obtain ⟨j, hj, rfl⟩ := mem_upTo.1 hv
    exact enc_length hρ (half p hp j hj).1
  have dec (p) (hp : p < w) (j) (hj : j < x.count) : c.g.τ.row.dec (part (upTo w r)[p]! (64 + c.g.τ.row.h * j) c.g.τ.row.h) = some (P p j) := by
    have up : c.g.τ.row.h * j + c.g.τ.row.h ≤ c.g.τ.row.h * x.count := Nat.mul_le_mul_left _ hj
    rw [upTo_get _ hp, h5 p hp, List.append_assoc, part, ← List.drop_drop, List.drop_left' (cm p), List.drop_append_of_le_length
      (by rw [body p hp]; omega), List.take_append_of_le_length (by rw [List.length_drop, body p hp]; omega), ← part,
      part_upTo (fun i hi => enc_length hρ (half p hp i hi).1) hj]
    exact decodes _ hρ _ (half p hp j hj).1 (hm ▸ (half p hp j hj).2)
  generalize hY : (fun n => if n % 2 = 0 then plus m (P 0 (n / 2)) (P 2 (n / 2)) else plus m (P 1 (n / 2)) (P q (n / 2))) = Y
  have y0 (j) : Y (2 * j) = plus m (P 0 j) (P 2 j) := by rw [← hY]; simp
  have y1 (j) : Y (2 * j + 1) = plus m (P 1 j) (P q j) := by
    rw [← hY]; dsimp only; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]
  have halfY (n) (hn : n < 2 * x.count) : Half m (Y n) := by
    rw [← hY]; dsimp only
    split <;> exact Half.plus (by omega) (half _ (by omega) _ (by omega)).1 (half _ (by omega) _ (by omega)).1
  have sums : (List.range x.count).mapM (fun j => (do
      need (∀ p < w, (c.g.τ.row.dec (part (upTo w r)[p]! (64 + c.g.τ.row.h * j) c.g.τ.row.h)).isSome) .malformed
      let y := addHalves c.g.τ.form m fun p => (c.g.τ.row.dec (part (upTo w r)[p]! (64 + c.g.τ.row.h * j) c.g.τ.row.h)).getD []
      pure (c.g.τ.row.enc y.1 ++ c.g.τ.row.enc y.2) : Step Bytes)) =
      .ok (upTo x.count fun j => c.g.τ.row.enc (Y (2 * j)) ++ c.g.τ.row.enc (Y (2 * j + 1))) := steps_upTo _ fun j hj => by
    rw [need_pos fun p hp => ?_, step_ok, add, dec 0 (by omega) j hj, dec 2 (by omega) j hj, dec 1 (by omega) j hj, dec q q4 j hj, y0, y1]
    · rfl
    · rw [dec p hp j hj]; rfl
  have lens : c.lengths (upTo w r) (64 + x.count * c.g.τ.row.h + if x.links then 32 else 0) = .ok () := by
    unfold Coordinator.lengths
    rw [need_pos (by rw [upTo_length, lp]), step_ok, need_pos fun p hp => ?_]
    have hp : p < w := by simpa [lp] using hp
    rw [upTo_get _ hp, h5 p hp, List.length_append, List.length_append, cm, body p hp, h3 p hp, Nat.mul_comm]
  have ecm : (upTo w r).flatMap (·.take 64) = (upTo w fun p => (commitment φ c.g x.pid x.first x.count c.places[p]! (sd p)).1).flatten := by
    rw [List.flatMap_def, upTo, upTo, List.map_map]
    refine congrArg _ (List.map_congr_left fun p hp => ?_)
    have hp : p < w := by simpa using hp
    rw [Function.comp, h5 p hp, List.append_assoc, List.take_left' (cm p)]
  refine ⟨_, _, (upTo (2 * x.count) Y).flatten, by
    unfold Stocking.committed
    dsimp only
    rw [hk, step_ok, need_pos hc, step_ok, lens, step_ok, hm, hw, sums]
    rfl, ?_, ?_⟩
  · dsimp only
    have le (n) (hn : n < 2 * x.count) := enc_length hρ (halfY n hn).1
    unfold readSums
    rw [upTo_pairs fun n => c.g.τ.row.enc (Y n), need_pos, step_ok, somes_upTo (g := Y) _ fun n hn => ?_]
    · rfl
    · rw [part_upTo le hn]; exact decodes _ hρ _ (halfY n hn).1 (hm ▸ (halfY n hn).2)
    · rw [flatten_length (n := c.g.τ.row.h) fun v hv => ?_, upTo_length, Nat.mul_comm]
      obtain ⟨n, hn, rfl⟩ := mem_upTo.1 hv
      exact le n hn
  · dsimp only
    unfold openedSums
    rw [ecm, lp, steps_upTo (g := pads) w fun p hp => ?_, step_ok]
    swap
    · dsimp only
      rw [part_upTo h2 hp, part_upTo (fun p _ => cm p) hp, need_pos rfl, step_ok, h1 p hp]; rfl
    refine congrArg Except.ok (List.map_congr_left fun j hj => ?_)
    have hj : j < x.count := by simpa using hj
    dsimp only
    rw [hm, add, add, ← upTo_pairs, part_upTo (n := 1536) (fun i hi => by
      rw [List.length_append, (halfY _ (by omega)).1, (halfY _ (by omega)).1]) hj, y0, y1, upTo_get _ (by omega : 0 < w),
      upTo_get _ (by omega : 2 < w), upTo_get _ (by omega : 1 < w), upTo_get _ q4, minus, List.zipWith_append, ← minus, ← minus,
      ← eP, ← eP, ← eP, ← eP, unpad (by omega) (h4 0 (by omega) j hj).1 (h4 2 (by omega) j hj).1 (pad 0 (by omega) j hj) (pad 2 (by omega) j hj),
      unpad (by omega) (h4 1 (by omega) j hj).1 (h4 q q4 j hj).1 (pad 1 (by omega) j hj) (pad q q4 j hj)]
    rw [← y0, (halfY _ (by omega)).1, (Half.plus (by omega) (pad 0 (by omega) j hj) (pad 2 (by omega) j hj)).1]
theorem commits : Commits := by
  intro φ K K' b r hρ e
  have hb := Row.h_bounds hρ
  have fl (key purpose counter label) {n : ℕ} (h : n ≤ 136) : (φ.F key purpose counter label n).length = n := by
    rw [Fns.F, List.length_take, List.length_ofFn]; omega
  unfold Keeper.commit at e
  cases ea : K.admits b with
  | error w => rw [ea] at e; cases e
  | ok n =>
  have hn' : n < K.pools.length ∧ K.pools[n]!.id = (readHead b).1 := by
    unfold Keeper.admits at ea
    dsimp only at ea
    by_cases c : b.length = 19
    swap
    · rw [need_neg c] at ea; cases ea
    rw [need_pos c, step_ok] at ea
    cases d : K.pool (readHead b).1 with
    | error w => rw [d] at ea; cases ea
    | ok n' =>
      rw [d, step_ok] at ea
      unfold need at ea
      split at ea <;> cases ea
      unfold Keeper.pool at d
      cases f : K.pools.findIdx? (·.id = (readHead b).1) with
      | none => rw [f] at d; cases d
      | some k =>
        rw [f] at d; cases d
        obtain ⟨a1, a2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 f
        exact ⟨a1, by rw [getElem!_pos K.pools _ a1]; simpa using a2⟩
  obtain ⟨hn, hid⟩ := hn'
  rw [ea] at e
  dsimp only at e
  split at e
  · cases e
  rename_i pads d
  split at e
  · cases e
  rename_i z dz
  cases e
  have r := mapM_some dz
  have lz : z.length = (readHead b).2.2 := by simpa using r.length_eq.symm
  obtain ⟨s1, s2⟩ := pads_shape hρ d
  have each (j) (hj : j < (readHead b).2.2) : ∃ u, K.pools[n]!.links.mapM (draw φ K.s.g · K.pools[n]!.toss ((readHead b).2.1 + j)) = some u ∧
      z[j]! = (u.map (·.1), K.s.g.τ.row.enc (plus K.s.g.τ.row.m
        (K.s.g.τ.row.partAt K.s.g.τ.form K.pools[n]!.p u.head!.2 u.getLast!.2) pads[j]!)) := by
    have := Desk.rel_get r (i := j) (x := j) (List.getElem?_range hj)
    simp only [attempt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at this
    obtain ⟨u, h1, h2⟩ := this
    exact ⟨u, h1, h2.symm⟩
  choose! u h1 h2 using each
  refine ⟨K.pools[n]!, by rw [getElem!_pos _ n hn]; exact List.getElem_mem hn, _,
    fun j => K.s.g.τ.row.partAt K.s.g.τ.form K.pools[n]!.p (u j).head!.2 (u j).getLast!.2, ⟨hid, rfl, rfl, rfl⟩, rfl,
    ⟨pads, _, d, fl _ _ _ _ (by decide), ?_, fun j _ => partAt_shape hρ .., congrArg₂ _ (congrArg _ ?_) rfl⟩,
    fun f => by rw [if_neg f]; exact List.suffix_append _ _, fun j hj => ⟨u j, h1 j hj, ?_, rfl⟩⟩
  · split
    · rfl
    · rw [xor_length, linkPad, fl _ _ _ _ (by decide), Link.H, read_length]; rfl
  · conv_lhs => rw [← self_upTo z, lz, upTo, List.flatMap_map, List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun j hj => by rw [h2 j (by simpa using hj)])
  · dsimp only at hj ⊢
    rw [getElem!_pos _ j (by simpa [lz] using hj), List.getElem_map, ← getElem!_pos z j, h2 j hj]
end Refine.Ogive
