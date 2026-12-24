import Refine.MoulinMajorityFull.Proof.BatchEarlyOutDefs
import Refine.MoulinMajorityFull.Proof.BatchLoadParts
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.Program
import Moulin.Proof.Signer.Whole.Base
open Common Moulin
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {c : program.Program} {m : Prog}

theorem shown_tab (hc : Prog.Is c m) (s : core.ops.range.Range Usize) {b n : ℕ} (h1 : s.start.val = b) (h2 : s.end.val = b + n)
    (hb : b + n ≤ m.values.length) : c.revealed s ⦃ r => Audit.Tab IsP r.val n fun k => m.path 0 (b + k) ⦄ := by
  refine spec_mono (Prog.shown_spec hc s (by omega) (by omega)) fun r ⟨e, g⟩ => ?_
  rw [h1, h2, Nat.add_sub_cancel_left] at e
  have l : r.val.length = n := by simpa [show n ≤ m.values.length - b by omega] using congrArg List.length e
  refine ⟨l, fun k hk => ⟨g _ (List.getElem_mem hk), ?_⟩⟩
  have := congrArg (·[k]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, List.getElem?_take, List.getElem?_drop, if_pos (l ▸ hk)] at this
  show fpOf r.val[k] = m.path 0 (b + k)
  rw [Prog.path, if_pos (by omega), List.getD_eq_getElem?_getD, ← this]; rfl
theorem tab_of_plus {kept shown r : List field.Fp} {N n a : ℕ} {kv sv : ℕ → Fp} (hk : Audit.Tab IsP kept N kv) (hs : Audit.Tab IsP shown n sv)
    (g : Goods fpLaws r) (e : r.map fpLaws.val = plusL kept shown a (a + n)) : Audit.Tab IsP r (if a + n ≤ N then n else 0) fun k => kv (a + k) + sv k := by
  rw [plusL, hk.1, hs.1, Nat.add_sub_cancel_left, min_self] at e
  split_ifs with u
  · rw [if_pos ⟨by omega, u⟩] at e
    have l : r.length = n := by simpa using congrArg List.length e
    refine ⟨l, fun k h => ⟨g _ (List.getElem_mem h), ?_⟩⟩
    have h1 : a + k < kept.length := by rw [hk.1]; omega
    have h2 : k < shown.length := by rw [hs.1]; omega
    have := congrArg (·[k]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, List.getElem?_range (l ▸ h), Option.some_inj] at this
    rw [this, getElem!_pos kept (a + k) h1, getElem!_pos shown k h2, (hk.2 _ h1).2, (hs.2 _ h2).2]
  · rw [if_neg fun z => u z.2, List.map_eq_nil_iff] at e
    exact e ▸ Tab.nil _
theorem goods_tab {l : List field.Fp} {n f} (h : Audit.Tab IsP l n f) : Goods fpLaws l := fun x u => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem u; exact (h.2 j hj).1
theorem unmasked_tab (hc : Prog.Is c m) {p : dealt.Points} {N nk n : ℕ} {kv v : ℕ → Fp} (hk : Audit.Tab IsP p.kept.val N kv) {g : program.Masked}
    (h : Unmasks m kv nk g n v) (hN : nk ≤ N ∨ N = 0) (pos : 0 < n) : p.unmasked c g ⦃ r => Audit.Tab IsP r.val (if N = 0 then 0 else n) v ⦄ := by
  obtain ⟨a, b, a1, a2, b1, b2, ha, hb, e⟩ := h
  obtain ⟨s, es, hs⟩ := spec_imp_exists (shown_tab hc g.revealed b1 b2 hb)
  refine spec_mono (dealt_unmasked_spec p c g s es (goods_tab hk) (goods_tab hs)) fun r ⟨g1, g2⟩ => ?_
  rw [a1, a2] at g2
  have := tab_of_plus hk hs g1 g2
  rw [show (if a + n ≤ N then n else 0) = if N = 0 then 0 else n by split_ifs <;> omega] at this
  exact this.congr fun k u => (e k (by split_ifs at u <;> omega)).symm
theorem candidate_tab {T V : Type} {R : T → V → Prop} (all : Slice T) (x : Usize) {N f} (h : Audit.Tab R all.val N f) (small : x.val < 2 ^ 16) :
    batch.candidate all x ⦃ s => Audit.Tab R s.val (if 2816 * (x.val + 1) ≤ N then 2816 else 0) fun k => f (2816 * x.val + k) ⦄ := by
  have big := Code.usize_big
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  have hl := h.1
  unfold batch.candidate
  step as ⟨st, hst⟩
  step as ⟨c1, hc1⟩
  step as ⟨en, hen⟩
  rw [hco] at hst hen
  split_ifs with u v v
  · step as ⟨s, hs⟩
    have := h.slice (a := st.val) (b := en.val) (by omega)
    rwa [← hs, show en.val - st.val = 2816 by omega, hst] at this
  · exact absurd (by scalar_tac) v
  · exact absurd (by scalar_tac) u
  · step as ⟨s, hs⟩
    exact ⟨by simp [hs], fun i hi => absurd hi (by simp [hs])⟩
theorem to_vec_val {T : Type} (I : core.clone.Clone T) (s : Slice T) (h : ∀ x, I.clone x = ok x) :
    alloc.slice.Slice.to_vec I s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec I s fun x _ => h x)
  rw [e]; exact (spec_ok _).2 rfl
variable [X : MoulinMajority.Rust.Ext]
theorem keep_spec (hc : Prog.Is c m) {p : dealt.Points} {N nk K : ℕ} {kv : ℕ → Fp} {kq wv dyv : ℕ → Fq} {lv : ℕ → ℕ}
    (hk : Audit.Tab IsP p.kept.val N kv) (hN : nk ≤ N ∨ N = 0) (room : 5632 * K ≤ nk) (few : K ≤ 32) {Nq : ℕ}
    (hNq : N ≠ 0 → 5632 * K ≤ Nq) (hq : Audit.Tab IsQ p.kept_q.val (if N = 0 then 0 else Nq) kq) {live : Slice Usize} (hl : Audit.Tab (fun (x : Usize) n => x.val = n) live.val K lv)
    (low : ∀ τ < K, lv τ < 2 * K) {images dy : Slice field.Fq} (hi : Audit.Tab IsQ images.val (1536 * K) wv)
    (hd : Audit.Tab IsQ dy.val (if N = 0 then 5632 * K else 0) dyv) {s : batch.Revealed} {o : Outputs Fp} (h : AttemptAt m kv nk K lv s o) :
    batch.keep c p live images dy s ⦃ τ sh tr => τ = s.number ∧ Audit.Tab IsP sh.val 2816 ((o.revealed τ.val).getD 0) ∧
      Audit.Tab IsQ tr.image.val 1536 (fun j => wv (1536 * τ.val + j)) ∧ Audit.Tab IsQ tr.z.val (if N = 0 then 1280 else 0) (fun k => dyv (2816 * lv τ.val + k)) ∧
      (N ≠ 0 → Audit.Tab IsP tr.gate.val 3072 (fun n => if n < 2816 then slot (o.shared (.nonce τ.val)) (n / 256) (n % 256) else o.shared (.cross τ.val) (n - 2816)) ∧
        Audit.Tab IsP tr.coin.val 121 (o.shared (.noise τ.val)) ∧ Audit.Tab IsQ tr.mq.val 2816 fun n => kq (2816 * lv τ.val + n)) ⦄ := by
  have big := Code.usize_big
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  obtain ⟨num, ⟨nb, x, ex, hx⟩, hu, hcoin⟩ := h
  have lt := low _ num
  obtain ⟨lk, K1, ek⟩ := spec_imp_exists (show fips.LEN_K ⦃ r => r.val = 1536 ⦄ by unfold fips.LEN_K fips.K fips.N; step*)
  obtain ⟨ll, L1, el⟩ := spec_imp_exists (show fips.LEN_L ⦃ r => r.val = 1280 ⦄ by unfold fips.LEN_L fips.L fips.N; step*)
  have vl : m.values.length ≤ Usize.max := by rw [← hc.values.1, List.length_map]; exact c.values.property
  unfold batch.keep
  refine spec_bind (Audit.tab_slice live s.number hl num) fun cd ecd => ?_
  step as ⟨i, ei⟩
  refine spec_bind (shown_tab hc ⟨s.nx, i⟩ rfl (by rw [ei, hco]) nb) fun sh hsh => ?_
  refine spec_bind (unmasked_tab hc hk hcoin hN (by decide)) fun coin tc => ?_
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [hco] at e1 e3
  refine spec_bind (dealt_plus_spec p ⟨i1, i3⟩ sh (goods_tab hk) (goods_tab hsh)) fun nx ⟨g1, g2⟩ => ?_
  have tn := tab_of_plus (a := 2816 * cd.val) hk hsh g1 (by rw [g2]; congr 1; dsimp only; omega)
  rw [show (if 2816 * cd.val + 2816 ≤ N then 2816 else 0) = if N = 0 then 0 else 2816 by split_ifs <;> omega] at tn
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.new, Std.lift,
    alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, K1, L1]
  refine spec_bind (Circ.forward_each_spec _ _ _ (fps_of_tab tn)) fun s1 f1 => ?_
  have t1 := tab_of_fps f1
  refine spec_bind (unmasked_tab hc hk hu hN (by decide)) fun u tu => ?_
  have l1 : s1.val.length ≤ 2816 := by rw [t1.1]; split_ifs <;> omega
  have l2 : u.val.length ≤ 256 := by rw [tu.1]; split_ifs <;> omega
  have sv : ({ slice := s1 } : alloc.vec.Vec field.Fp).val = s1.val := rfl
  refine spec_bind (Usize.add_spec (by simp [alloc.vec.Vec.len, sv]; omega)) fun i6 _ => ?_
  refine spec_bind (pts_secret_extend_spec _ (fun _ => rfl) _ _ (by simp [alloc.vec.Vec.with_capacity])) fun g2 eg2 => ?_
  have eg2 : (show alloc.vec.Vec field.Fp from g2).val = s1.val := by rw [← sv]; simpa [alloc.vec.Vec.with_capacity] using eg2
  refine spec_bind (pts_secret_extend_spec _ (fun _ => rfl) _ _ (by simp [eg2]; omega)) fun g3 eg3 => ?_
  have eg3 : (show alloc.vec.Vec field.Fp from g3).val = s1.val ++ u.val := by simpa [eg2] using eg3
  have il := hi.1
  have : lk.val * s.number.val = 1536 * s.number.val := by rw [ek]
  step as ⟨i8, e8⟩
  step as ⟨s4, e4⟩
  step as ⟨s5, e5⟩
  · simp [Slice.length, e4]; omega
  refine spec_bind (to_vec_val _ s5 fun _ => rfl) fun image eim => ?_
  refine spec_bind (candidate_tab dy cd hd (by omega)) fun z tz => ?_
  rw [show (if 2816 * (cd.val + 1) ≤ (if N = 0 then 5632 * K else 0) then 2816 else 0) = if N = 0 then 2816 else 0 by split_ifs <;> omega] at tz
  have zl := tz.1
  refine spec_bind (Pₘ := fun y : Usize => y.val = if N = 0 then 1280 else 0) (by
    have : z.len.val = z.val.length := rfl
    split_ifs at zl ⊢ <;> simp only [spec_ok] <;> scalar_tac) fun i12 e12 => ?_
  step as ⟨s6, e6⟩
  · split_ifs at zl e12 <;> scalar_tac
  refine spec_bind (to_vec_val _ s6 fun _ => rfl) fun z1 ez => ?_
  refine spec_bind (candidate_tab _ cd hq.deref (by omega)) fun s8 t8 => ?_
  refine spec_bind (to_vec_val _ s8 fun _ => rfl) fun v8 e8' => ?_
  refine spec_bind (to_vec_val _ sh fun _ => rfl) fun v9 e9 => ?_
  refine (spec_ok _).2 ⟨rfl, ?_, ?_, ?_, fun n0 => ⟨?_, by simpa only [if_neg n0] using tc, ?_⟩⟩
  · rw [e9, ex]; exact hsh.congr fun g u => ((hx g u).1).symm
  · have := (hi.drop i8.val).take (m := 1536) (by omega)
    rw [eim, e5, e4, ek]
    rw [show i8.val = 1536 * s.number.val by omega] at this ⊢
    simpa [List.slice] using this
  · rw [ez, e6, e12, ← ecd]; exact tz.take (by split_ifs <;> omega)
  · rw [if_neg n0] at t1 tu
    show Audit.Tab IsP (show alloc.vec.Vec field.Fp from g3).val (2816 + 256) _
    rw [eg3]
    refine (t1.congr fun n u => ?_).append (tu.congr fun n u => by simp)
    rw [if_pos u, slots_apply _ n u, slot, slot]
    refine congrArg (ntt · _) (funext fun j => ?_)
    have := j.isLt
    rw [(hx _ (by omega)).2, (hx _ (by omega)).1, ecd]
  · have := hNq n0
    rw [if_neg n0, if_pos (by omega)] at t8
    rw [e8', ← ecd]; exact t8
end Refine.MoulinMajorityFull.Batch
