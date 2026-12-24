import Refine.RimeWider.Proof.Share.Classes.Places
import Refine.RimeWider.Proof.Bytes
/-! # The sums of the classes of pieces -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)
open AllLive.Tie (range_get)

theorem deref_words {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := Slice.from_val _ _
/-- The loop over the 11 polynomials. -/
theorem classes_loop_spec {G : ℕ} {list : List U64} (held : Slice U64) (pieces : Slice I32) (g count : Usize)
    (place : alloc.vec.Vec Usize) (out sums : alloc.vec.Vec I64) (hg : g.val = G) (hc : count.val = list.length)
    (ho : out.val.length = list.length * G * 2816) (hs : sums.val.length = list.length * G * 256)
    (hp : Places G list held.val place.val) (hq : pieces.val.length = 2816 * held.val.length)
    (hm : ∀ m < held.val.length, ∀ b < list.length, 1 ≤ meet held.val list[b]! m ∧ meet held.val list[b]! m ≤ G)
    (n : Usize) (hn : n.val = 11) : share.classes_loop ⟨0#usize, n⟩ held pieces g count place out sums
      ⦃ y => y.val.length = list.length * G * 2816 ∧ ∀ b < list.length, ∀ k < G, ∀ c < 2816,
        wd y.val ((b * G + k) * 2816 + c) ≡ classSum held.val pieces.val list[b]! (k + 1) c [ZMOD 2 ^ 64] ⦄ := by
  have b1 := sums.property
  unfold share.classes_loop
  refine index_loop _ (fun l (y : alloc.vec.Vec I64 × alloc.vec.Vec I64) => y.1.val.length = list.length * G * 2816 ∧
    y.2.val.length = list.length * G * 256 ∧ ∀ b < list.length, ∀ k < G, ∀ c < 2816, c < 256 * l →
      wd y.1.val ((b * G + k) * 2816 + c) ≡ classSum held.val pieces.val list[b]! (k + 1) c [ZMOD 2 ^ 64])
    _ _ _ (out, sums) (by simp) ⟨ho, hs, by simp⟩ ?_ ?_
  · rintro l it it' ⟨y, z⟩ hl e ⟨ly, lz, hy⟩
    dsimp only at ly lz hy
    simp only [share.classes_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (clear_spec _) fun s ⟨ls, hs0⟩ => ?_
    rw [← ls] at hs0
    have ls : s.val.length = list.length * G * 256 := ls.trans lz
    refine spec_bind (add_rows_spec (G := G) (list := list) (held := held.val) s place.deref count pieces l hc ls
      (by rw [deref_words]; exact hp) hq (by omega) hm
      held.len (by simp) hs0) fun u ⟨lu, hu⟩ => ?_
    have lu : u.val.length = list.length * G * 256 := lu.trans ls
    refine spec_bind (Usize.mul_spec (x := count) (y := g) (by rw [hc, hg]; omega)) fun t ht => ?_
    rw [hc, hg] at ht
    refine spec_bind (move_rows_spec y.slice (alloc.vec.Vec.deref ⟨u⟩) t l (by rw [ht]; exact ly)
      (by rw [ht, deref_words]; exact lu) (by omega)) fun w ⟨lw, hw⟩ =>
      (spec_ok _).2 ⟨(_, _), rfl, lw.trans ly, lu, fun b hb k hk c hc' hl' => ?_⟩
    have k1 := hw (b * G + k) (ht ▸ cell_lt hb hk) c hc'
    refine (show wd w.val _ ≡ _ [ZMOD 2 ^ 64] from ?_)
    rw [k1, deref_words]
    split_ifs with d
    · have k2 := hu b hb k hk (c % 256) (by omega)
      rwa [show 256 * l.val + c % 256 = c by omega] at k2
    · exact hy b hb k hk c hc' (by omega)
  · rintro it it' ⟨y, z⟩ e ⟨ly, -, hy⟩
    simp only [share.classes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, fun b hb k hk c hc' => hy b hb k hk c hc' (by omega)⟩

theorem classes_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) (list held : Slice U64) (pieces : Slice I32)
    (hl : list.val.length ≤ 24) (hh : held.val.length ≤ 735471) (hp : pieces.val.length = 2816 * held.val.length)
    (hm : ∀ m < held.val.length, ∀ s ∈ list.val, 1 ≤ meet held.val s m ∧ meet held.val s m ≤ min ρ.g ρ.T) :
    share.classes x list held pieces ⦃ v => v.val.length = list.val.length * min ρ.g ρ.T * 2816 ∧ ∀ b < list.val.length,
      Classes (min ρ.g ρ.T) held.val pieces.val list.val[b]! (part v.val (b * min ρ.g ρ.T * 2816) (min ρ.g ρ.T * 2816)) ⦄ := by
  have h9 : min ρ.g ρ.T ≤ 9 := (tame h.listed).sizes.2.2.2.2.2
  have hm' : ∀ m < held.val.length, ∀ b < list.val.length,
      1 ≤ meet held.val list.val[b]! m ∧ meet held.val list.val[b]! m ≤ min ρ.g ρ.T := fun m hm' b hb =>
    hm m hm' _ (by rw [getElem!_pos list.val b hb]; exact List.getElem_mem hb)
  unfold share.classes
  refine spec_bind (kinds_spec h) fun g hg => ?_
  generalize min ρ.g ρ.T = G at *
  have big : list.val.length * G ≤ 24 * 9 := Nat.mul_le_mul hl h9
  have hc : list.len.val = list.val.length := by simp
  refine spec_bind (places_spec g list held (by omega) hl hh (hg ▸ hm')) fun place hpl => ?_
  rw [hg] at hpl
  simp only [size_eq, bind_tc_ok, L_val, K_val]
  refine spec_bind (Usize.mul_spec (x := list.len) (y := g) (by rw [hc, hg]; scalar_tac)) fun i hi => ?_
  rw [hc, hg] at hi
  step as ⟨i2, h2⟩
  refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneI64 0#i64 i2 rfl) fun v ⟨hv, _⟩ => ?_
  refine spec_bind (wiped_new_spec _ _) fun out eo => ?_
  refine spec_bind (Usize.mul_spec (x := list.len) (y := g) (by rw [hc, hg]; scalar_tac)) fun i3 h3 => ?_
  rw [hc, hg] at h3
  step as ⟨i4, h4⟩
  refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneI64 0#i64 i4 rfl) fun v1 ⟨hv1, _⟩ => ?_
  refine spec_bind (wiped_new_spec _ _) fun sums es => ?_
  step as ⟨n, hn⟩
  refine spec_mono (classes_loop_spec (G := G) (list := list.val) held pieces g list.len place out sums hg hc
    (by rw [eo, hv, List.length_replicate, h2, hi]) (by rw [es, hv1, List.length_replicate, h4, h3]) hpl hp hm' n (by omega))
    fun y ⟨ly, hy⟩ => ⟨ly, fun b hb => ⟨?_, fun k hk c hc' => ?_⟩⟩
  · have : (b + 1) * G ≤ list.val.length * G := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul] at this
    rw [Fips204.part, List.length_take, List.length_drop]; omega
  · rw [wd, Fips204.part, range_get _ _ _ _ (by omega), show b * G * 2816 + (k * 2816 + c) = (b * G + k) * 2816 + c by ring]
    exact hy b hb k hk c hc'
end Refine.RimeWider.Share
