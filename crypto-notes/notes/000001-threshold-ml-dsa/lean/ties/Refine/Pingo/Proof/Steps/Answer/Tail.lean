import Refine.Pingo.Proof.Steps.Answer.Parts
import Refine.Pingo.Proof.Steps.Answer.Tests
/-! # Answer: small facts for the step as a whole -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
variable {Γ : Family} {β : Type}
namespace An

/-- A reading takes w bytes. -/
def Eats (p : P β) (w : ℕ) : Prop := ∀ s v s', (p s).run = some (.ok (v, s')) → s'.length + w = s.length
theorem eats_num {δ : Type} (g : ℕ → P δ) (h : ∀ k, Eats (g k) 0) : Eats (num >>= g) 2 := by
  intro s v s' e
  rw [run_bind, run_num] at e
  split at e
  · have := h _ _ _ _ e; simp at this; omega
  · cases e
theorem eats_test (c : Prop) (e) (a : β) : Eats (need c e >>= fun _ => pure a) 0 := by
  intro s v s' h
  rw [run_bind, run_need] at h
  split at h <;> cases h; rfl
theorem eats_many (p : P β) (w : ℕ) (h : Eats p w) (n : ℕ) : Eats (many n p) (w * n) := by
  suffices h' : ∀ l : List ℕ, Eats (l.mapM fun _ => p) (w * l.length) by simpa [many] using h' (List.range n)
  intro l
  induction l with
  | nil => intro s v s' e; cases e; rfl
  | cons a l ih =>
    intro s v s' e
    rw [List.mapM_cons, run_bind] at e
    rcases e1 : (p s).run with _ | _ | ⟨a, s1⟩ <;> rw [e1] at e <;> try cases e
    rw [Option.bind_eq_bind, Option.bind_some] at e
    dsimp only at e
    rw [run_bind] at e
    rcases e2 : (l.mapM (fun _ => p) s1).run with _ | _ | ⟨b, s2⟩ <;> rw [e2] at e <;> cases e
    have := h _ _ _ e1
    have := ih _ _ _ e2
    rw [List.length_cons, Nat.mul_succ]; dsimp only; omega

theorem flat_keepers (h : Γ.row.f + 1 ≤ Γ.row.active) (G : ℕ → Bytes) (H : Slot Γ → Bytes) (e : ∀ a : Slot Γ, a.val ≤ Γ.row.f → G a.val = H a) :
    (List.range (Γ.row.f + 1)).flatMap G = ((List.finRange _).filter fun a : Slot Γ => Keeps a).flatMap H := by
  have : ((List.finRange _).filter fun a : Slot Γ => Keeps a).map (·.val) = List.range (Γ.row.f + 1) := by
    rw [List.filter_congr (p := fun a : Slot Γ => Keeps a) (q := (fun n => decide (n ≤ Γ.row.f)) ∘ Fin.val) fun a _ =>
      Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq, Function.comp]; rfl), ← List.filter_map,
      List.map_coe_finRange_eq_range]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, List.range_add, List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp; omega), List.append_nil]
  rw [← this, List.flatMap_map]
  exact List.flatMap_congr fun a ha => e a (show Keeps a by simpa using (List.mem_filter.1 ha).2)
theorem listing_move {K : Signer Γ} {r r' x x' roots m} (h : Listing K r x roots m) (hk : r'.kappa = r.kappa) (hp : x'.pid = x.pid) :
    Listing K r' x' roots m := by
  unfold Listing KappaIs at *
  rwa [hk, hp]
theorem rooted_clear [Loose] {K : Signer Γ} {O tr r x} (h : RootedIs K O tr r x) (b : ℕ) (hb : x.blocks[b]! = .used) (v e)
    (hv : v.val = r.ahead.val.set b e) : RootedIs K O tr { r with ahead := v } x := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := h
  refine ⟨p1, p2, p3, p4, p5, p6, by simpa [hv] using p7, p8, p9, p10, fun i u hu => ⟨(p11 i u hu).1, ?_⟩⟩
  by_cases q : i = b
  · exact .inl (q ▸ hb)
  · refine (p11 i u hu).2.imp_right fun h w hw => h w ?_
    rwa [hv, List.getElem?_set_ne (Ne.symm q)] at hw

variable [X : Ext] [Loose] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c
theorem view_at (x : Digest) (l : Slice (alloc.vec.Vec U8)) (ps) (hp : owned l.val = ps) (n) (hn : ps.length = n) (hl : ∀ v ∈ ps, v.length < 2 ^ 32)
    (s : Slice U8) (hs : Short s) : names.view x s l ⦃ vw γ => bytes vw.val = List.ofFn (folds n (.view (bytes x.val :: bytes s.val :: ps))).1 ∧
      Holds γ.val (List.ofFn (folds n (.view (bytes x.val :: bytes s.val :: ps))).2) ⦄ := by
  subst hp
  obtain rfl : l.length = n := by simpa [owned] using hn
  refine spec_mono ((views c.words x l fun v hv => ?_).2 s hs) ?_
  · have := hl _ (List.mem_map_of_mem hv); simp at this ⊢; omega
  · rintro ⟨vw, γ⟩ ⟨h1, h2⟩; exact ⟨by rw [← h1, Nm.ofFn_dig], h2⟩
theorem passes_at (x : Pool) (b k : ℕ) (o) (u : U16) (hu : u.val = x.coins[b * K.size + k]!) (s : Slice U16) (hs : nats s.val = o)
    (hl : o.length = Γ.row.active) : names.passes key.group.val.d u s ⦃ r => (r = true ↔ K.Window x b k o) ⦄ := by
  have l : s.length = Γ.row.active := by rw [← hl, ← hs]; simp
  have := c.facts
  refine spec_mono ((seats Γ K.j _ c.row).2.2 u s (by omega)) fun r hr => ?_
  rw [hr, Signer.Window, ← hu]
  have e : ∀ n (h : n = s.length), Coin.total (u.val : Coin.Score) Finset.univ (fun a : Fin s.length => ((s.val[a.val]!).val : Coin.Score)) =
      Coin.total (u.val : Coin.Score) Finset.univ fun a : Fin n => (o[a.val]! : Coin.Score) := by
    rintro _ rfl
    congr 1
    funext a
    rw [← hs, getElem!_pos s.val _ a.2, getElem!_pos (nats s.val) _ (by simp)]; simp [nats]
  rw [e _ l.symm]
theorem sums_at (pid : Bytes) (b : ℕ) (y : Slice U8) (hy : bytes y.val = input pid [b]) (hp : pid.length = 64) (v : Slice Usize)
    (hv : nats v.val = List.ofFn fun a => (Γ.seat K.j b a).val) (k : Usize) (hk : k.val < K.size) :
    seeds.Seeds.bit_points key.seeds y v k ⦃ r => ∀ a : Slot Γ, ∃ h : a.val < r.val.length, Holds r.val[a.val].val
      (List.ofFn fun l => Γ.places.point (without (Γ.seat K.j b a) fun U => ((K.bit pid b k.val a l U).toNat : F)) K.j) ⦄ := by
  have := c.facts
  have := c.size
  refine spec_mono (bit_points_spec c.laws c.words c.isKey.seeds y (by rw [Slice.length, ← bytes_length, hy, input_length, hp]; simp) v
    (List.ofFn (Γ.seat K.j b)) k (by rw [hv, List.map_ofFn]; rfl) (by simp; omega) (by simp; omega) (by omega)) fun r hr a => ?_
  have l := hr.length_eq
  simp only [List.length_mapIdx, List.length_ofFn] at l
  have := List.forall₂_iff_get.1 hr |>.2 a.val (a.2.trans_eq l.symm) (by simp)
  simp only [List.get_eq_getElem, List.getElem_mapIdx, List.getElem_ofFn, List.length_ofFn, hy] at this
  exact ⟨a.2.trans_eq l.symm, this⟩
theorem locks_at (b : ℕ) (vw : Digest) (v : List Usize) (hv : nats v = List.ofFn fun a => (Γ.seat K.j b a).val) (x : Slice Usize)
    (hx : x.val = v.take (Γ.row.f + 1)) : let key' (m : ℕ) (U) := drawF (K.ofSet "pingo/key" (bytes vw.val) U) (32 * m)
    seeds.Seeds.locks key.seeds vw x ⦃ r =>
      Each r.keys.val (Γ.row.f + 1) (fun m => if h : m < Γ.row.active then Γ.places.point (without (Γ.seat K.j b ⟨m, h⟩) (key' m)) K.j else 0) ∧
      Each r.blinds.val (Γ.row.f + 1) (fun m => Γ.places.point (fun U => drawF (K.ofSet "pingo/blind" (bytes vw.val) U) (32 * m)) K.j) ∧
      (∀ y ∈ r.own, Canon y) ∧ ∀ g : F → Common.Vec 5 Fq, (r.own.map fe).elim 0 g =
        if K.j ∈ Γ.keepers b then (K.slot b).elim 0 fun s => g (value (without K.j (key' s.val))) else 0 ⦄ := by
  intro key'
  have := c.facts
  let kp := List.ofFn fun m : Fin (Γ.row.f + 1) => Γ.seat K.j b ⟨m.val, by omega⟩
  have kl : kp.length = Γ.row.f + 1 := List.length_ofFn
  refine spec_mono (locks_spec c.laws c.words c.isKey.seeds vw x kp ?_ ?_) ?_
  · rw [hx, nats, List.map_take, show v.map _ = nats v from rfl, hv]
    refine List.ext_getElem (by simp [kp]; omega) fun i h1 h2 => by simp only [kp, List.getElem_take, List.getElem_map, List.getElem_ofFn]
  · exact List.nodup_ofFn.2 fun a a' h => Fin.ext (Fin.mk.inj (c.seat_inj b h))
  rintro r ⟨h1, h2, h3, h4⟩
  refine ⟨⟨by simpa [kl] using h1.length, fun m hm => ?_⟩, ⟨by simpa [kl] using h2.length, fun m hm => ?_⟩, h4, fun g => ?_⟩
  · have := (Each.of h1).2 m (by simpa [kl] using hm)
    beta_reduce at this ⊢
    rw [dif_pos (by omega)]
    rwa [getElem!_pos (kp.mapIdx _) m (by simpa [kl] using hm), List.getElem_mapIdx, List.getElem_ofFn] at this
  · have := (Each.of h2).2 m (by simpa [kl] using hm)
    beta_reduce at this ⊢
    rwa [getElem!_pos (kp.mapIdx _) m (by simpa [kl] using hm), List.getElem_mapIdx] at this
  · rw [h3]
    rcases e : kp.idxOf? K.j with _ | m
    · rw [if_neg]; · rfl
      simp only [Family.keepers, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨a, ha, e'⟩
      exact List.idxOf?_eq_none_iff.1 e (List.mem_ofFn.2 ⟨⟨a.val, Nat.lt_succ_of_le ha⟩, e'⟩)
    · obtain ⟨hm, e1, -⟩ := List.idxOf?_eq_some_iff.1 e
      rw [List.getElem_ofFn] at e1
      rw [(c.slot_iff b _).2 e1, if_pos]; · rfl
      simp only [Family.keepers, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, Nat.le_of_lt_succ (hm.trans_eq kl), e1⟩

end An

end Refine.Pingo
