import Refine.GlazeEngine.Proof.Network
/-! # An honest pool -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Common _root_.Moulin
open Finset hiding ext
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze.Play (coin ext field)
open Truly

/-! ## Sums of coins -/
theorem ext_add (x y) : ext (x + y) = ext x + ext y := by
  rw [ext, ext, ext, ← map_add]; exact congrArg _ (funext fun j => map_add field _ _)
theorem ext_smul (c x) : ext (c • x) = field c • ext x := by
  rw [ext, ext, ← map_smul]; exact congrArg _ (funext fun j => map_mul field _ _)
theorem total_coin (u : ℕ → Glaze.Game.Coin) : ∀ S : List ℕ, total S (coin ∘ u) = coin (S.map u).sum
  | [] => by
    have z : ext 0 = 0 := by simpa using ext_smul 0 0
    simp only [total, coin, List.map_nil, List.sum_nil, Prod.fst_zero, Prod.snd_zero, map_zero, z, Pi.zero_apply, Glaze.Coin.mk.injEq, true_and]
    exact ⟨funext fun _ => (map_zero field).symm, funext fun j => by cases j using Fin.cases <;> rfl⟩
  | i :: S => by
    have ih := total_coin u S
    simp only [total, coin, List.map_cons, List.sum_cons, Function.comp, Glaze.Coin.mk.injEq] at ih ⊢
    rw [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    exact ⟨(map_add ..).symm, funext fun _ => (map_add field ..).symm, (ext_add ..).symm,
      funext fun j => by cases j using Fin.cases <;> exact (ext_add ..).symm⟩
theorem sum_set {α} [AddCommMonoid α] {l : List ℕ} (h : l.Nodup) (g : ℕ → α) : ∑ i ∈ l.toFinset, g i = ((List.range l.length).map fun j => g l[j]!).sum := by
  rw [List.sum_toFinset _ h]
  exact congrArg _ (List.ext_getElem (by simp) fun j h₁ _ => by simp [List.getElem?_eq_getElem (show j < l.length by simpa using h₁)])
theorem cancel {α} [AddCommGroup α] (T : Finset ℕ) (P : ℕ → ℕ → α) (h : ∀ i ∈ T, ∀ l ∈ T, P i l = P l i) :
    ∑ i ∈ T, ∑ l ∈ T.erase i, (if i < l then P i l else -P i l) = 0 := by
  have one i (hi : i ∈ T) : ∑ l ∈ T.erase i, (if i < l then P i l else -P i l) = ∑ l ∈ T, ((if i < l then P i l else 0) - if l < i then P l i else 0) := by
    rw [← sum_erase T (a := i) (by simp)]
    refine sum_congr rfl fun l hl => ?_
    rcases lt_or_gt_of_ne (mem_erase.1 hl).1 with c | c <;> simp [c, c.not_gt, h i hi l (mem_erase.1 hl).2]
  simp only [sum_congr rfl one, sum_sub_distrib]
  exact sub_eq_zero.2 sum_comm
theorem mapM_some {α β} [Zero β] {g : α → Option β} : ∀ {l : List α} {x}, l.mapM g = some x → x = l.map fun a => (g a).getD 0
  | [], _, h => (Option.some.inj h).symm
  | a :: l, _, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, ey, z, ez, rfl⟩ := h
    rw [List.map_cons, ey, ← mapM_some ez]; rfl
theorem padded_some {H a i pairs u sid dg c} (h : padded H a i pairs u sid dg = some c) : let id := poolId H dg
    c = ⟨id, a.set, i, a.group, a.chain, a.far, a.tag, (List.range a.attempts).map (coin ∘ (u + ((a.set.erase i).map fun j =>
      let y := (padOf H pairs[j]! id sid i j a.attempts).getD 0; if i < j then y else -y).sum))⟩ := by
  simp only [padded, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨x, ex, rfl⟩ := h
  rw [mapM_some ex]
  refine congrArg (fun l : List Kept => Glaze.Coins.mk _ _ _ _ _ _ _ (List.map (coin ∘ (u + l.sum)) _)) (List.map_congr_left fun j _ => ?_)
  cases padOf H pairs[j]! (poolId H dg) sid i j a.attempts <;> simp

/-! ## The claims -/
theorem poolEnds : PoolEnds := fun ε ω H O G read N h => by
  obtain ⟨n, done⟩ := reached (G := G) (read := read) h
  refine ⟨n, ?_⟩
  have pl := placed h
  have nodup : N.a.set.Nodup := (List.isChain_iff_pairwise.1 pl.2.2.1).imp ne_of_lt
  generalize N.relay H O G read n = x at done
  rcases x with a | x
  · exact done.1
  obtain ⟨fresh, products, o, kept, sid, dg, -, told, id, ends⟩ := done
  refine ⟨by rw [id]; exact List.length_ofFn, _, _, ends, fun j _ => ⟨rfl, fun c hc => ⟨_, id ▸ padded_some hc, by simp⟩⟩, fun τ c exact hc k hk => ?_⟩
  obtain ⟨signs, sum⟩ := told_true pl.2.2.2.2.2 (by have := pl.1; omega) (fun _ _ => rfl) told exact hk
  refine ⟨signs, ?_⟩
  let P i j := (padOf H (N.key i).pairs[j]! (poolId H dg) sid i j N.a.attempts).getD 0 k
  let pad i := ∑ j ∈ N.a.set.toFinset.erase i, if i < j then P i j else -P i j
  have each j (hj : j ∈ List.range N.a.set.length) : (c j).shares[k]! = coin (kept j k + pad N.a.set[j]!) := by
    rw [padded_some (hc j (List.mem_range.1 hj)), getElem!_pos _ _ (by simpa using hk), List.getElem_map, List.getElem_range, Function.comp,
      Pi.add_apply, ← List.sum_toFinset _ (nodup.erase _), Finset.sum_apply]
    refine congrArg (fun x => coin (_ + x)) (sum_congr (by ext; simp [nodup.mem_erase_iff]) fun l _ => ?_)
    split_ifs <;> rfl
  have zero : ∑ i ∈ N.a.set.toFinset, pad i = 0 := cancel _ P fun i hi l hl => by
    simp only [P, padOf, h.pairs i hi l hl, min_comm i, max_comm i]
  have : total (List.range N.a.set.length) (fun j => (c j).shares[k]!) = total (List.range N.a.set.length) (coin ∘ fun j => kept j k + pad N.a.set[j]!) := by
    simp only [total, List.map_congr_left fun j hj => congrArg Glaze.Coin.e (each j hj), List.map_congr_left fun j hj => congrArg Glaze.Coin.mu (each j hj),
      List.map_congr_left fun j hj => congrArg Glaze.Coin.key (each j hj), List.map_congr_left fun j hj => congrArg Glaze.Coin.macs (each j hj), Function.comp]
  rw [this, total_coin, List.sum_map_add, ← sum_set nodup, zero, add_zero, ← sum_list, sum]
theorem deals : Deals := fun ε ω G N O Γ S coins given τ ask pl ended held fits => by
  have nodup : S.set.Nodup := by have := (List.isChain_iff_pairwise.1 pl.2.2.1).imp ne_of_lt; rwa [ask] at this
  have count : N.a.attempts = S.blocks * Γ.perBlock := by
    have := few pl.2.2.2.2.2
    rw [ask] at this ⊢
    simp only [Ask.of, Ask.model] at this ⊢; omega
  have set : N.a.set = S.set := by rw [ask]; rfl
  obtain ⟨named, sums⟩ := ended
  simp only [set, count] at named sums
  refine ⟨fun i hi => ?_, fun exact k hk => ?_⟩
  · have lt := List.idxOf_lt_length_of_mem hi
    have at' : S.set[S.set.idxOf i]! = i := by rw [getElem!_pos S.set _ lt, List.getElem_idxOf]
    obtain ⟨shares, e, len⟩ := (named _ lt).2 _ (held _ lt)
    exact ⟨shares, by rw [at', ask] at e; rw [e, (fits i hi).1]; rfl, len⟩
  · have e := (sums τ _ exact held k hk).2
    simp only [total, coin, Glaze.Coin.mk.injEq, ← sum_set nodup fun i => (S.coins i).shares[k]!.e, ← sum_set nodup fun i => (S.coins i).shares[k]!.mu,
      ← sum_set nodup fun i => (S.coins i).shares[k]!.key, ← sum_set nodup fun i => (S.coins i).shares[k]!.macs] at e
    obtain ⟨e1, e2, e3, e4⟩ := e
    refine ⟨_, e3, ?_, fun j => ?_⟩ <;> rw [← Finset.sum_apply, e4]
    · rw [e1]; exact ext_smul ..
    · rw [e2]; exact ext_smul ..
end Refine.GlazeEngine
