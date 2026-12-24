import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.OpenHalf
import Rust.MoulinMajorityFull.Funs.Batch
open Common Moulin Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)

theorem less_spec' {share m : Slice field.Fp} {n n₁ : ℕ} {sv mv : ℕ → Fp} (hs : Audit.Tab IsP share.val n₁ sv)
    (hm : Audit.Tab IsP m.val n mv) (hle : n ≤ n₁) (hn : n < Usize.max) :
    batch.less share m ⦃ r => Audit.Tab IsP r.val n (fun k => sv k - mv k) ⦄ := by
  unfold batch.less batch.less_loop
  have e : (if share.len < m.len then ok share.len else ok m.len : Result Usize) = ok m.len := by
    have : ¬ share.len < m.len := by simp [Slice.len, hs.1, hm.1]; scalar_tac
    rw [if_neg this]
  dsimp only
  rw [e, bind_tc_ok]
  step as ⟨p0, hp0⟩
  refine Fips.range_loop _ n (fun c (v : secret.Secret (alloc.vec.Vec field.Fp)) => Audit.Tab IsP v.val c (fun k => sv k - mv k))
    _ _ _ (by simp [Slice.len, hm.1]) (by simp)
    (by rw [hp0]; exact ⟨by simp [alloc.vec.Vec.with_capacity], fun _ h => absurd h (by simp [alloc.vec.Vec.with_capacity] at h)⟩) ?_ ?_
  · intro c it it' v hc en hv
    simp only [batch.less_loop.body, en, bind_tc_ok]
    have hcs : c.val < share.val.length := by rw [hs.1]; omega
    have hcm : c.val < m.val.length := by rw [hm.1]; exact hc
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ha' : IsP a (sv c.val) := by rw [ha]; exact hs.2 c.val hcs
    have hb' : IsP b (mv c.val) := by rw [hb]; exact hm.2 c.val hcm
    refine spec_bind (fpLaws.sub a b ha'.1 hb'.1) fun d hd => ?_
    have hvl : v.val.length < Usize.max := by rw [hv.1]; omega
    refine spec_bind (Check.secret_push _ v d hvl) fun r hr => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr]
    refine hv.push ⟨hd.1, ?_⟩
    rw [hd.2, ha'.2, hb'.2]
  · intro it v en hv
    simp only [batch.less_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

theorem past_nil {share : Slice field.Fp} (hs : share.val = []) (first : Usize) :
    batch.past share first ⦃ r => r.val = [] ⦄ := by
  unfold batch.past
  have : ¬ share.len > first := by simp [Slice.len, hs]
  dsimp only
  rw [if_neg this]
  simp [secret.Secret.new, alloc.vec.Vec.new]

theorem fps_of_tab {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Audit.Tab IsP l n f) : Fps l n f :=
  ⟨h.1, fun i hi => by rw [getElem!_pos l i (by rw [h.1]; exact hi)]; exact h.2 i (by rw [h.1]; exact hi)⟩

theorem tab_of_fps {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Fps l n f) : Audit.Tab IsP l n f :=
  ⟨h.1, fun i hi => by have := h.2 i (by rw [← h.1]; exact hi); rwa [getElem!_pos l i hi] at this⟩

theorem slots_apply (f : ℕ → Fp) (n : ℕ) (hn : n < 2816) :
    Mapping.slots.apply 2816 f n = slot f (n / 256) (n % 256) := by
  have e : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
  have h1 : n / 256 < 11 := by omega
  have h2 : n % 256 < 256 := Nat.mod_lt _ (by norm_num)
  conv_lhs => rw [e]
  have e1 : (256 * (n / 256) + n % 256) / 256 = n / 256 := by omega
  have e2 : (256 * (n / 256) + n % 256) % 256 = n % 256 := by omega
  simp [Mapping.apply, Mapping.whole, Mapping.size, e1, e2, slot, show 256 * (n / 256) + n % 256 < 2816 by omega]

theorem imageOf_rounded {G : Setup} (t : MoulinMajority.Task G) (A : Mat) (x : ℕ → Fp) :
    imageOf A (fun g => Audit.roundedAt t.row x (fun _ => 0) g) = image A (MoulinMajority.rounded t x 0) := by
  have f0 : (flat (0 : Pair) : ℕ → ℤ) = fun _ => 0 := by
    funext g; unfold flat; split_ifs <;> simp [nth]
  have hr : ∀ g < 2816, Audit.roundedAt t.row x (fun _ => 0) g = ((flat (MoulinMajority.rounded t x 0) g : ℤ) : Fq) := by
    intro g hg; rw [Audit.rounded_flat t x 0 hg, f0]
  have h1 : (both fun g => Audit.roundedAt t.row x (fun _ => 0) g).1 = modq (MoulinMajority.rounded t x 0).1 := by
    funext k
    show Audit.roundedAt t.row x (fun _ => 0) k = ((MoulinMajority.rounded t x 0).1 k : Fq)
    rw [hr k (by have := k.isLt; omega)]
    have hk : (k : ℕ) < 1280 := k.isLt
    simp only [flat, if_pos hk, nth, dif_pos hk]
  have h2 : (both fun g => Audit.roundedAt t.row x (fun _ => 0) g).2 = modq (MoulinMajority.rounded t x 0).2 := by
    funext k
    show Audit.roundedAt t.row x (fun _ => 0) (1280 + k) = ((MoulinMajority.rounded t x 0).2 k : Fq)
    rw [hr (1280 + k) (by have := k.isLt; omega)]
    have hk : ¬ (1280 + (k : ℕ) < 1280) := by omega
    simp only [flat, if_neg hk, nth, Nat.add_sub_cancel_left, dif_pos k.isLt]
  show A.app (both fun g => Audit.roundedAt t.row x (fun _ => 0) g).1 + (both fun g => Audit.roundedAt t.row x (fun _ => 0) g).2 =
    A.app (modq (MoulinMajority.rounded t x 0).1) + modq (MoulinMajority.rounded t x 0).2
  rw [h1, h2]

theorem roundedAt_first {G : Setup} (t : MoulinMajority.Task G) (x : ℕ → Fp) (m : ℕ) (hm : m < 1280) :
    Audit.roundedAt t.row x (fun _ => 0) m = ((nth (MoulinMajority.rounded t x 0).1 m : ℤ) : Fq) := by
  have f0 : (flat (0 : Pair) : ℕ → ℤ) = fun _ => 0 := by
    funext g; unfold flat; split_ifs <;> simp [nth]
  rw [← f0, ← Audit.rounded_flat t x 0 (by omega)]
  simp [flat, hm]

theorem fps_of_goods {l : List U64} {n : ℕ} {v : Vals} (hg : Goods fpLaws l) (hv : l.map fpLaws.val = halfRow halfP v n) :
    Fps l n fun k => (v k).1 := by
  have hlen : l.length = n := by
    have := congrArg List.length hv; simpa [halfRow] using this
  refine ⟨hlen, fun k hk => ?_⟩
  have hk' : k < l.length := by omega
  rw [getElem!_pos l k hk']
  have e := congrArg (fun m => m[k]?) hv
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk', halfRow, List.getElem?_range hk, Option.map_some] at e
  exact ⟨hg _ (List.getElem_mem hk'), Option.some.inj e⟩

end Refine.MoulinMajorityFull.Batch
