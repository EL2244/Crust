import Refine.Frazil.Proof.Coordinator.Entries
import Refine.Frazil.Proof.Coordinator.Tools
/-! # The keys of keepers and the masked numbers -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext]

omit X in
theorem mapM_getD {α β : Type} {f : α → Option β} {l : List α} {k : List β} (h : l.mapM f = some k) (d : β) : k = l.map fun x => (f x).getD d := by
  have := congrArg (List.map (·.getD d)) (mapM_eq h)
  simpa [List.map_map, Function.comp_def] using this.symm
omit X in
theorem forall_take {α : Type} (l : List α) (k : ℕ) (h : k < l.length) (p : α → Prop) : (∀ x ∈ l.take (k + 1), p x) ↔ (∀ x ∈ l.take k, p x) ∧ p l[k] := by
  rw [List.take_succ_eq_append_getElem h, List.forall_mem_append, List.forall_mem_singleton]
omit X in
theorem sum_take {α R : Type} [AddMonoid R] (l : List α) (k : ℕ) (h : k < l.length) (f : α → R) :
    ((l.take (k + 1)).map f).sum = ((l.take k).map f).sum + f l[k] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

omit X in
theorem keeper_key_spec (W : Words64) (m : Messages) (i : Usize) (h : ∀ x ∈ m.val, i.val + 37 ≤ x.val.length) :
    coordinator.keeper_key m i ⦃ r => Matches (fun a y => Large.IsSix a y) r
      (orElse .Malformed (((cutAt (owned m.val) i.val 37).mapM (Large.unpackP 6)).map fun l => (l.map Large.sixFrom).sum)) ⦄ := by
  have hb := Large.bytesSix_val
  set T := cutAt (owned m.val) i.val 37 with hT
  have lT : T.length = m.val.length := by simp [hT, cutAt, owned]
  unfold coordinator.keeper_key coordinator.keeper_key_loop
  step as ⟨z, hz⟩
  refine spec_bind (index_loop _ (fun k (s : seed_engine.large.Six × Bool) => Large.RedP s.1.val ∧ (s.2 = true ↔ ∀ x ∈ T.take k, (Large.unpackP 6 x).isSome) ∧
    (s.2 = true → Large.elSix s.1 = ((T.take k).map fun x => Large.sixFrom ((Large.unpackP 6 x).getD [])).sum)) (fun s => Large.RedP s.1.val ∧
    (s.2 = true ↔ ∀ x ∈ T, (Large.unpackP 6 x).isSome) ∧ (s.2 = true → Large.elSix s.1 = (T.map fun x => Large.sixFrom ((Large.unpackP 6 x).getD [])).sum))
    _ _ (z, true) (by simp) ⟨hz.1, by simp, by simpa using hz.2⟩ ?_ ?_) ?_
  · rintro k it it' ⟨s, good⟩ hk e ⟨h1, h2, h3⟩
    have hk : k.val < m.val.length := by simpa using hk
    simp only [coordinator.keeper_key_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    have := h v (hv ▸ List.getElem_mem hk)
    have := v.property
    step as ⟨j, hj⟩
    step as ⟨t, ht, _⟩
    have et : bytes t.val = T[k.val] := by
      simp only [hT, cutAt, owned, List.getElem_map, ← hv, ht, List.slice, bytes, List.map_take, List.map_drop]
      congr 1; omega
    step with Large.decodeSix_spec W t as ⟨r, hr⟩
    rw [et] at hr
    rcases eu : Large.unpackP 6 T[k.val] with _ | l <;> rw [eu] at hr <;> rcases r with a | a <;> simp only [orElse, Matches] at hr
    · exact (spec_ok _).2 ⟨_, rfl, h1, by rw [forall_take T _ (by omega), eu]; simp, nofun⟩
    · have red : Large.RedP a.val := fun x hx => Large.unpackP_lt eu _ (hr ▸ List.mem_map_of_mem hx)
      step with Large.plusSix_spec s a h1 red as ⟨u, hu⟩
      refine ⟨_, rfl, hu.1, by rw [forall_take T _ (by omega), eu]; simpa using h2, fun g => ?_⟩
      dsimp only at h3 g ⊢
      rw [hu.2, h3 g, sum_take T _ (by omega), eu, Large.elSix, hr]; rfl
  · rintro it it' ⟨s, good⟩ e hI
    simp only [coordinator.keeper_key_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lT])] at hI
    exact ⟨_, rfl, hI⟩
  · rintro ⟨s, good⟩ ⟨h1, h2, h3⟩
    rw [← mapM_isSome] at h2
    show (if good = true then _ else _ : Result _) ⦃ _ ⦄
    rcases e : T.mapM (Large.unpackP 6) with _ | l <;> rw [e] at h2
    · rw [if_neg (by simpa using h2), spec_ok]; rfl
    · rw [if_pos (h2.2 rfl), spec_ok]
      exact ⟨h1, by rw [h3 (h2.2 rfl), mapM_getD e []]; simp only [List.map_map]; rfl⟩

omit X in
theorem add_terms_spec (s t : Slice U64) (hs : Large.RedP s.val) (ht : Large.RedP t.val) (l : t.val.length = s.val.length) :
    coordinator.add_terms s t ⦃ r => r.val.length = s.val.length ∧ ∀ j < s.val.length, (nats r.val)[j]! = ((nats s.val)[j]! + (nats t.val)[j]!) % P ⦄ := by
  unfold coordinator.add_terms coordinator.add_terms_loop
  refine index_loop _ (fun k (x : Slice U64) => x.val.length = s.val.length ∧ ∀ j < s.val.length,
    (nats x.val)[j]! = if j < k then ((nats s.val)[j]! + (nats t.val)[j]!) % P else (nats s.val)[j]!) _ _ _ s (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk : k.val < s.val.length := by simpa using hk
    simp only [coordinator.add_terms_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = (nats s.val)[k.val]! := by
      have := h2 _ hk
      rw [if_neg (lt_irrefl _), getElem!_pos _ _ (by simp [nats]; omega)] at this
      rw [← this, ha]; simp [nats]
    have eb : b.val = (nats t.val)[k.val]! := by rw [hb, getElem!_pos _ _ (by simp [nats]; omega)]; simp [nats]
    have la : a.val < P := by rw [ea, getElem!_pos _ _ (by simp [nats]; omega)]; simpa [nats] using hs _ (List.getElem_mem hk)
    step with Large.prime_add a b la (hb ▸ ht _ (List.getElem_mem _)) as ⟨c, hc⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], fun j hj => ?_⟩
    have := h2 j hj
    rw [hy, Slice.set_val_eq, nats, List.map_set]
    by_cases c : j = k.val
    · subst c; rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (by omega), hc, ea, eb]
    · simp only [List.getElem!_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_set_ne (Ne.symm c), ← nats, this]
      split_ifs <;> first | rfl | omega
  · rintro it it' x e ⟨h1, h2⟩
    simp only [coordinator.add_terms_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, fun j hj => by rw [h2 j hj, if_pos (by simpa using hj)]⟩

omit X in
theorem masked_spec (W : Words64) (m : Messages) (i count : Usize) (h : ∀ x ∈ m.val, i.val ≤ x.val.length) (hc : count.val < 2 ^ 32) :
    coordinator.masked m i count ⦃ r => Matches (fun v y => sent v = y ∧ v.val.length = (count.val * 49 + 7) / 8) r
      (orElse .Malformed (maskedSums (owned m.val) i.val count.val)) ⦄ := by
  set T := (owned m.val).map (·.drop i.val) with hT
  have lT : T.length = m.val.length := by simp [hT, owned]
  have red : ∀ (v : List U64), (∀ j < v.length, ∃ x, (nats v)[j]! = x % P) → Large.RedP v := fun v hv x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, e⟩ := hv j hj
    rw [getElem!_pos _ _ (by simpa [nats] using hj)] at e
    simp only [nats, List.getElem_map] at e
    rw [e]; exact Nat.mod_lt _ Large.P_pos
  unfold coordinator.masked coordinator.masked_loop maskedSums
  step as ⟨z, hz, lz⟩
  let I (L : List Bytes) (s : alloc.vec.Vec U64 × Bool) : Prop := s.1.val.length = count.val ∧ Large.RedP s.1.val ∧
    (s.2 = true ↔ ∀ x ∈ L, (Large.unpackP count.val x).isSome) ∧
    (s.2 = true → ∀ j < count.val, (nats s.1.val)[j]! = (L.map fun x => ((Large.unpackP count.val x).getD [])[j]!).sum % P)
  refine spec_bind (index_loop _ (fun k s => I (T.take k) s) (I T) _ _ (z, true) (by simp)
    ⟨by simp [hz], fun x hx => by rw [hz] at hx; rw [List.eq_of_mem_replicate hx]; exact Large.P_pos, by simp,
      fun _ j hj => by simp [hz, nats, hj]⟩ ?_ ?_) ?_
  · rintro k it it' ⟨s, good⟩ hk e ⟨h0, h1, h2, h3⟩
    have hk : k.val < m.val.length := by simpa using hk
    dsimp only at h0 h1 h2 h3
    simp only [coordinator.masked_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    have := h v (hv ▸ List.getElem_mem hk)
    step as ⟨t, ht, _⟩
    have et : bytes t.val = T[k.val] := by simp only [hT, owned, List.getElem_map, ← hv, ht, bytes, List.map_drop]
    step with Large.takeP_spec W t count (by omega) as ⟨r, hr⟩
    rw [et] at hr
    rcases eu : Large.unpackP count.val T[k.val] with _ | l <;> rw [eu] at hr <;> rcases r with a | a <;> simp only [orElse, Matches] at hr
    · exact (spec_ok _).2 ⟨_, rfl, h0, h1, by rw [forall_take T _ (by omega), eu]; simp, nofun⟩
    · have la : a.val.length = count.val := by rw [← Large.unpackP_length eu, ← hr]; simp [nats]
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step with add_terms_spec s.slice a.deref h1 (fun x hx => Large.unpackP_lt eu _ (hr ▸ List.mem_map_of_mem (deref_val a ▸ hx)))
        (by rw [deref_val, la]; exact h0.symm) as ⟨u, lu, hu⟩
      change u.val.length = s.val.length at lu
      change ∀ j < s.val.length, (nats u.val)[j]! = ((nats s.val)[j]! + _) % P at hu
      refine ⟨_, rfl, lu.trans h0, red u.val fun j hj => ⟨_, hu j (by omega)⟩, by rw [forall_take T _ (by omega), eu]; simpa using h2, fun g j hj => ?_⟩
      show (nats u.val)[j]! = _
      rw [hu j (by omega), h3 g j hj, deref_val, hr, sum_take T _ (by omega), eu, Nat.mod_add_mod]; rfl
  · rintro it it' ⟨s, good⟩ e hI
    simp only [coordinator.masked_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lT])] at hI
    exact ⟨_, rfl, hI⟩
  · rintro ⟨s, good⟩ ⟨h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2 h3
    rw [← mapM_isSome] at h2
    step with Large.putP_spec W (.new U8) s.deref (by simp) (by rw [deref_val]; omega) (by rw [deref_val]; exact h1) as ⟨w, hw⟩
    rw [deref_val] at hw
    rcases e : T.mapM (Large.unpackP count.val) with _ | l <;> rw [e] at h2
    · rw [if_neg (by simpa using h2), spec_ok]; rfl
    · rw [if_pos (h2.2 rfl), spec_ok]
      have : nats s.val = (List.range count.val).map fun k => (l.map (·[k]!)).sum % P :=
        List.ext_getElem (by simp [nats, h0]) fun j k1 k2 => by
          have := h3 (h2.2 rfl) j (by simpa using k2)
          rw [getElem!_pos (nats s.val) j k1] at this
          rw [this, List.getElem_map, List.getElem_range, mapM_getD e [], List.map_map (l := T)]; rfl
      refine ⟨by beta_reduce; rw [← this]; exact hw, ?_⟩
      simpa [bytes, pack, nats, h0] using congrArg List.length hw

end Refine.Frazil.Desk.Proof
