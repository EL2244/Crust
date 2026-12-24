import Refine.Serac.Proof.Passes.Calls
import Refine.Serac.Proof.Joined.KitsPlan
import Refine.Serac.Statement.Passes
import Refine.NunatakCores.Proof.Layout.Passes.Upper
/-! # On one slot, the engine takes the programs of nonces and kits -/
noncomputable section
namespace Refine.Serac.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build Classical
open seed_engine.program (Plan Program Wire Public)
open Refine.NunatakCores (Build Build.call Build.act Build.times Build.source word32 Serves)
open Refine.NunatakCores.Proof (seq item_then mapM_spec forall₂_out map_spec)
open Refine.Serac.Proof.Joined (draw_total below_total products_total coin_total cells_total nonce_usable digits_usable names_or_one)
open nunatak_cores.circuit (Builder)
theorem zip_five {α β : Type} (g : β → ℕ) {a : List α} {b : List β} (ha : a.length = 5) (hb : b.length = 6) :
    (a.zip b).map (g ·.2) ++ [g b[5]] = b.map g := by
  match a, ha, b, hb with
  | [_, _, _, _, _], _, [_, _, _, _, _, _], _ => rfl
variable {c : Builder} {n k M : ℕ} (W : Words64) (h : Good c n) (hk : 0 < k ∧ k ≤ M) (hM : 40000 ≤ M)
set_option maxRecDepth 8000
theorem lows_lt (h : Good c n) {w : ℕ} (hw : c.P.nodes.val.length ≤ w) : w ∉ lows c := fun q => (h.2.lows.2 w q).1.not_ge hw
include W h hk hM
theorem fair_ok (t : ℕ) (hn : n + t * (13 * M) < 2 ^ 31) : Build.times t (Build.source .All .Bit k) c ⦃ out c' => Good c' (n + t * (13 * M)) ∧ Same c c' ∧
    out.length = t ∧ ∀ w ∈ out, Clear c' w .Bit k ⦄ :=
  spec_mono (same.mapM (List.range t) _ (fun _ w d => Clear d w .Bit k) (13 * M) h (by simpa) (fun _ _ _ _ e a => a.later e.more)
    fun _ _ d m _ s hm => spec_mono (source_ok W s hk.1 (by omega) (.inl rfl)) fun ⟨_, _⟩ a => ⟨a.1.mono (by lia), a.2.1, a.2.2.1⟩)
    fun ⟨_, _⟩ ⟨s, x, g⟩ => ⟨by simpa using s, x, by simpa using g.length_eq.symm, forall₂_out g fun _ _ a => a⟩
theorem nonceSlot_ok {count : ℕ} (e : k = 1280 * count) (hn : 2 * (n + 2000 * M) < 2 ^ 31) :
    Nonces.slot c.wide.val count c ⦃ _l c' => Good c' (2 * (n + 2000 * M)) ∧ More c c' ∧ c'.P.lines.val ≠ [] ⦄ := by
  have T := summed W hk (show 33040 ≤ M by omega)
  unfold Nonces.slot
  rw [← e]
  refine seq (fair_ok W h hk hM 65 (by omega)) fun fair c1 ⟨u1, v1, l1, f1⟩ => ?_
  refine seq (mapM_spec _ _ (fun pre (out : List (Wire × Public)) d => Good d (n + 845 * M + pre.length * (50 * M)) ∧ Same c1 d ∧ out.length = pre.length ∧
    (∀ y ∈ out, Drawn d y.1 k ∧ y.1.val ∉ lows d) ∧ (out.map (·.1.val)).Nodup) c1 ⟨u1.mono (by simp; lia), .refl _, rfl, by simp, by simp⟩ ?_)
    fun lifted c2 ⟨u2, v2, l2, f2, d2⟩ => ?_
  · rintro pre i post out d q ⟨a, b, l, g, o⟩
    have : pre.length + 1 ≤ 6 := by have := congrArg List.length q; simp at this; omega
    have : pre.length * (50 * M) ≤ 5 * (50 * M) := Nat.mul_le_mul_right _ (by omega)
    rw [← (v1.trans b).wide]
    refine spec_mono (square_ok W a (b := 17 - i % 5) hk.1 (by omega) (by omega)) fun ⟨y, d'⟩ ⟨s, x, z, new, _⟩ => ⟨s.mono (by simp [Nat.add_mul]; lia),
      b.trans x, by simp [l], fun w m => ?_, ?_⟩
    · rw [x.lows, List.append_nil]
      rcases List.mem_append.1 m with m | m
      · exact ⟨(g w m).1.later x.more, (g w m).2⟩
      · exact List.mem_singleton.1 m ▸ ⟨z, lows_lt a new⟩
    · rw [List.map_append]
      refine List.nodup_append.2 ⟨o, by simp, fun u m v m' e => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 m
      obtain ⟨_, q, -⟩ := (g w hw).1
      exact q.1.1.not_ge (e ▸ List.mem_singleton.1 m' ▸ new)
  simp only [List.length_range] at u2 l2
  refine seq (up_ok W u2 (by omega) (by omega)) fun r c3 ⟨u3, v3⟩ => ?_
  refine item_then (by omega) ?_
  have g5 := f2 _ (List.getElem_mem (show 5 < lifted.length by omega))
  refine seq (low_ok W u3 hk.1 (by omega) (g5.1.later v3.more) (by simpa [v3.lows] using g5.2)) fun s c4 ⟨u4, v4, s4⟩ => ?_
  refine seq (draw_total T nonce_usable u4 (by norm_num) (by norm_num; omega) (by omega) (by simp)
    (fun w m => (f1 w m).later (v2.more.trans (v3.more.trans v4.more))) (by simpa using s4)) fun forms c5 ⟨u5, v5, l5, f5⟩ => ?_
  have e5 := v3.trans (v4.trans v5)
  have z5 := zip_five (fun y : Wire × Public => y.1.val) l5 l2
  refine seq (mapM_spec _ _ (fun pre (out : List (Public × ℕ)) d => Good d (n + 1660 * M + pre.length * (5 * M)) ∧ Adds (pre.map (·.2.1.val)) c5 d ∧
    ∀ y ∈ out, y.2 ≤ (n + 1700 * M) / 33040) c5 ⟨u5.mono (by simp; lia), .refl _, by simp⟩ ?_) fun kept c6 ⟨u6, v6, f6⟩ => ?_
  · rintro pre x post out d q ⟨a, b, g⟩
    have m : x ∈ forms.zip lifted := by simp [q]
    have : pre.length + 1 ≤ 5 := by have := congrArg List.length q; simp [l5, l2] at this; omega
    have : pre.length * (5 * M) ≤ 4 * (5 * M) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨b1, b2, b3⟩ := f5 _ (List.of_mem_zip m).1
    obtain ⟨y1, y2⟩ := f2 _ (List.of_mem_zip m).2
    rw [← (v1.trans (v2.trans (e5.trans b))).wide]
    refine seq (under_ok W a hk.1 (by omega) (b1.later b.more) (b2.later b.more) (fun w q => (b3 w q).later b.more) (y1.later (e5.trans b).more) ?_)
      fun p d1 ⟨x1, x2, x3⟩ => seq (ready_ok W x1 x3) ?_
    · rw [← z5, q] at d2
      simp only [(e5.trans b).lows, List.mem_append, List.nil_append, List.append_nil, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
        List.mem_cons, List.not_mem_nil] at d2 ⊢
      rintro (o | (o | o) | o)
      exacts [y2 o, d2.2.2 _ (.inr (.inl rfl)) _ (.inl rfl) o, o, d2.1.2.2 _ o _ (.inl rfl) rfl]
    · rintro t _ ⟨le, rfl⟩
      refine .ret ⟨x1.mono (by simp [Nat.add_mul]; lia), by simpa using b.trans x2, fun y o => (List.mem_append.1 o).elim (g y) fun o => ?_⟩
      rw [List.mem_singleton.1 o]; dsimp only; omega
  simp only [List.length_zip, l5, l2, show min 5 6 = 5 from rfl] at u6
  have t1 : (kept.map (·.2)).foldr max 0 ≤ (n + 1700 * M) / 33040 := most_le (List.forall_mem_map.2 f6)
  have z17 : 1 ≤ (17#usize).val ∧ (17#usize).val ≤ 41 := by simp
  refine seq (given_ok W u6 hk.1 (by omega) z17) fun x c7 ⟨u7, v7, x1⟩ => seq (given_ok W u7 (by omega) (by omega) z17) fun key c8 ⟨u8, v8, k1⟩ =>
    seq (given_ok W u8 (by omega) (by omega) z17) fun minus c9 ⟨u9, v9, m1⟩ => ?_
  have all := v1.trans (v2.trans (e5.trans (v6.trans (v7.trans (v8.trans v9)))))
  have x3 := x1.later (v8.trans v9).more
  have k3 := k1.later v9.more
  refine seq (open_ok W u9 (b := 17#usize) (k := 256 * count) (by omega) (by simp [formWires]) (by simpa [formWires] using ⟨minus, rfl, m1.1⟩)
    (by rw [word32, ← set_eq rfl, ← all.wide]; exact u9.wide) (.inl rfl) ?_ (by simp) (.inr ?_) (by omega)) fun o c10 ⟨u10, v10, l10⟩ =>
    .ret ⟨u10.mono (by lia), (all.trans v10).more, l10⟩
  · rintro _ ⟨⟩; exact ⟨5, le_rfl, Dvd.intro _ rfl, (show 5 * (256 * count) = k by omega) ▸ x3.1, k3.1⟩
  · simpa [reads, formWires, starWires] using ⟨m1.2, x3.2, k3.2⟩
theorem kitSlot_ok {s U : ℕ} (hs : s ∈ [320, 384, 480]) (hU : Seats c (word32 U) 1) (hn : n + 16000 * M < 2 ^ 31) :
    Kits.slot s c.wide.val U k c ⦃ _l c' => Good c' (n + 16000 * M) ∧ More c c' ∧ c'.P.lines.val ≠ [] ⦄ := by
  have S := summed W hk (show 33040 ≤ M by omega)
  unfold Kits.slot
  refine seq (down_ok W h hk.1 (by omega)) fun mask c1 ⟨s1, x1⟩ => seq (fair_ok W s1 hk hM 557 (by omega)) fun fair c2 ⟨s2, x2, l2, g2⟩ => ?_
  refine seq (more.mapM (List.range 41) _ (fun _ (y : (Wire × Public) × Wire) d => Clear d y.2 .Bit k) (50 * M) s2 (by simp; omega)
    (fun _ _ _ _ e a => a.later e) fun i hi d m ⟨_, e⟩ s hm => ?_) fun lifted c3 ⟨s3, x3, g3⟩ => ?_
  · have := List.mem_range.1 hi
    rw [← (x1.trans (x2.trans e)).wide]
    refine seq (square_ok W s (b := 41 - i) hk.1 (by omega) (by omega)) fun y d1 ⟨t1, u1, v1, v2, _⟩ => ?_
    exact seq (low_ok W t1 hk.1 (by omega) v1 (by simpa [u1.lows] using lows_lt s v2)) fun w d2 ⟨t2, u2, v5⟩ =>
      .ret ⟨t2.mono (by lia), (u1.trans u2).more, v5⟩
  have l3 : lifted.length = 41 := by simpa using g3.length_eq.symm
  replace g3 := forall₂_out (Q := fun y => Clear c3 y.2 .Bit k) g3 fun _ _ a => a
  simp only [List.length_range] at s3
  refine seq (given_ok W s3 hk.1 (by omega) (by simp)) fun cov c4 ⟨s4, x4, g4⟩ => ?_
  refine seq (open_ok W s4 (b := 41#usize) hk.1 (by simp [formWires]) (by simpa [formWires] using ⟨cov, rfl, g4.1⟩)
    (hU.later ((x1.trans x2).more.trans (x3.trans x4.more))) (.inr ⟨rfl, by simp, rfl⟩) nofun (by simp) (.inr (by simpa [reads, formWires, starWires] using g4.2))
    (by omega)) fun e c5 ⟨s5, x5, l5⟩ => ?_
  refine seq (same.mapM (List.range 41) _ (fun _ (u : Public) d => IsShown d.P u.val .Bit k) (3 * M) s5 (by simp; omega) (fun _ _ _ _ e a => shown_later a e.more)
    fun _ _ d m _ s hm => spec_mono (public_ok W s (by simp; omega)) fun ⟨_, _⟩ a => ⟨a.1.mono (by simp; lia), a.2⟩) fun bits c6 ⟨s6, x6, g6⟩ => ?_
  have l6 : bits.length = 41 := by simpa using g6.length_eq.symm
  simp only [List.length_range] at s6
  have y6 := x4.trans (x5.trans x6)
  generalize eL : M + 8 = L at S
  refine seq (coin_total S.toSteady (K := 358 * L) (fun g hg b d m lb s hm hb => ?_) (fun b d m lb s hm hb => ?_) fair s6 (by omega) l2
    fun w hw => (g2 w hw).later (x3.trans y6.more)) fun coin c7 ⟨s7, x7, l7, g7⟩ => ?_
  · exact draw_total S (further := []) ((digits_usable _ hs).1 g hg) s (by omega) hm lb (by simp) hb (by simp)
  · obtain ⟨i, hi, q⟩ := (digits_usable _ hs).2
    exact spec_mono (below_total S s (by rw [lb]; omega) (by simp) (by simp) hb ⟨i, lb ▸ hi, .inr ((names_or_one (n := 0) (values := [topCell _]) (j := 0)
      (by omega) rfl (by omega) q).resolve_left fun ⟨_, _, _, _⟩ => by omega)⟩) fun ⟨w, d'⟩ ⟨a, o⟩ => ⟨a.mono (by rw [lb]; lia), o⟩
  refine seq (cells_total S.toSteady (K := 256 * L) (fun b d m lb s hm hb => ?_) bits _ coin s7 (by omega) l6 (by simpa) l7
    (fun u hu => shown_later (forall₂_out g6 (fun _ _ a => a) u hu) x7.more)
    (fun w hw => let ⟨y, hy, q⟩ := List.mem_map.1 hw; q ▸ (g3 y hy).later (y6.trans x7).more) g7) fun out c8 ⟨s8, x8, l8, g8⟩ => ?_
  · have := products_total S s (by rintro rfl; simp at lb) lb.le (by rw [lb]; omega) hb
    rwa [lb, show 2 ^ 6 * (4 * L) = 256 * L by omega] at this
  rw [NunatakCores.Proof.Pass.forM_eq, bind_assoc]
  refine seq (same.mapM _ _ (fun _ _ _ => True) 1 s8 (by simp; omega) (fun _ _ _ _ _ _ => trivial) fun w hw d m e s hm =>
    spec_mono (output_ok W s hm ((g8 w (List.mem_of_mem_tail hw)).later e.more)) fun ⟨_, _⟩ a => ⟨a.1, a.2, trivial⟩) fun _ c9 ⟨s9, x9, _⟩ => ?_
  rw [pure_bind]
  have z := x6.trans (x7.trans (x8.trans x9))
  exact .ret ⟨s9.mono (by simp; lia), (x1.trans x2).more.trans (x3.trans (x4.trans (x5.trans z)).more),
    fun e => l5 (List.prefix_nil.1 (e ▸ z.ext.lists.2.2.1))⟩

omit h hk hM in
open Refine.NunatakCores.Proof (begun begun_built begun_ok) in
/-- A script that ends in a good state gives a plan. -/
theorem planned_ok {α : Type} {p : profile.Profile} {t} {S A : U32} {script : Build α} (hp : Row p) (ht : Valid t) (hv : Serves t p.cores) (one : slots p = 1)
    (hS : Chosen p S.val) (hA : A.val = everyone p) (hx : ∀ c, Good c 1 → c.wide = A → Seats c (word32 (narrow p S.val A.val)) 1 →
      script c ⦃ _a c' => (∃ n < 2 ^ 31, Good c' n) ∧ c'.P.lines.val ≠ [] ⦄) : ∃ a, planned p t S A script = .ok (.Ok a) := by
  have z := hp.sizes
  have tn : t.n.val = N p := congrArg (·.val) hv.1
  have tf : t.f.val = f p := congrArg (·.val) hv.2.1
  have mA : members A.val = Finset.range (N p) := Finset.ext fun j => by simp [Proof.mem_members, hA, everyone]; omega
  have sub : ∀ j ∈ NunatakCores.order S.val A.val, j < N p := fun j hj => (List.mem_append.1 hj).elim
    (fun q => by simpa [mA] using NunatakCores.Proof.mem_listed.1 (List.mem_of_mem_filter q)) fun q => hS.lt (NunatakCores.Proof.mem_listed.1 q)
  have nd := (NunatakCores.Proof.Pass.order_nodup S.val A.val).sublist (List.take_sublist (f p + 1) _)
  have len : ((NunatakCores.order S.val A.val).take (f p + 1)).length = f p + 1 := by
    have := hS.length; simp only [List.length_take, NunatakCores.order, List.length_append]; omega
  have e : narrow p S.val A.val = ∑ i ∈ ((NunatakCores.order S.val A.val).take (f p + 1)).toFinset, 2 ^ i := (List.sum_toFinset _ nd).symm
  have lt : ∀ j, (narrow p S.val A.val).testBit j → j < N p := fun j q =>
    sub j (List.mem_of_mem_take (List.mem_toFinset.1 ((testBit_sum _ j).1 (e ▸ q))))
  have small := Nat.lt_pow_two_of_testBit (n := N p) _ fun j hj => Bool.eq_false_iff.2 fun q => (lt j q).not_ge hj
  have v : (word32 (narrow p S.val A.val)).val = narrow p S.val A.val := Batch.Build.set_val (small.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have cd : card (word32 (narrow p S.val A.val)) = f p + 1 := by
    rw [card, v, show members _ = _ from Finset.ext fun j => Proof.mem_members.trans ⟨fun q => (testBit_sum _ j).1 (e ▸ q.2),
      fun q => ⟨by have := sub j (List.mem_of_mem_take (List.mem_toFinset.1 q)); omega, e ▸ (testBit_sum _ j).2 q⟩⟩, List.toFinset_card_of_nodup nd, len]
  have wi : Within (word32 (narrow p S.val A.val)) A := by
    rw [Within, v]; exact (congrArg _ hA).trans ((Nat.and_two_pow_sub_one_eq_mod ..).trans (Nat.mod_eq_of_lt small))
  have cA : 2 * t.f.val < card A := by rw [card, mA, Finset.card_range]; omega
  have sg : Within S A ∧ t.f.val < card S :=
    ⟨(congrArg _ hA).trans ((Nat.and_two_pow_sub_one_eq_mod ..).trans (Nat.mod_eq_of_lt hS.2)), by rw [card, hS.1]; omega⟩
  have few : Within (if p.sealed then S else word32 (narrow p S.val A.val)) A ∧ t.f.val < card (if p.sealed then S else word32 (narrow p S.val A.val)) := by
    split
    exacts [sg, ⟨wi, by omega⟩]
  have ok : (new t (crew p A (word32 (narrow p S.val A.val)) S)).refused = false := by
    simp only [new, Bool.not_eq_false', decide_eq_true_iff]
    have := Nat.two_pow_pos (N p)
    exact ⟨by simp [hA, tn, everyone], by simp, Nat.and_self _, few.1, cA, few.2, .inl one, .inl ((congrArg (·.val) hv.2.2).trans one)⟩
  obtain ⟨⟨a, c⟩, e1, ⟨n, hn, g⟩, l⟩ := spec_imp_exists (hx ⟨begun p.sealed t (crew p A (word32 (narrow p S.val A.val)) S) S, A⟩
    ⟨⟨1, le_rfl, begun_built ht (one_slot hv.2.2 ..), (NunatakCores.Proof.Pass.Deep.new t (crew p A (word32 (narrow p S.val A.val)) S)).of rfl rfl rfl rfl⟩,
      begun_ok ok fun _ => sg, ⟨(congrArg (·.val) hv.2.2).trans one, rfl⟩, ⟨rfl, cA⟩, by simp [begun, new], by simp [begun, new],
      by simp [begun, new, lows], by simp [begun, new]⟩ rfl ⟨by show 1 * t.f.val < _; omega, wi⟩)
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (g.finish hn l)
  obtain ⟨k, -, b, -⟩ := g.1
  refine ⟨(a, P), ?_⟩
  simp only [planned, blank_eq W p ht, bind_tc_ok, e1]
  show (Program.finish c.program >>= _) = _
  rw [(closes_holds W _ k b).1, hP, bind_tc_ok]; rfl
omit W h hk hM in
theorem takes {p : profile.Profile} {t} {S A : U32} {count most : ℕ} (hp : Row p) (hv : Serves t p.cores) (one : slots p = 1) (hS : Chosen p S.val)
    (hA : A.val = everyone p) (hc : 1 ≤ count ∧ count ≤ most) : Takes p t S.val A.val count most ∧ filled p count = [0] ∧ inSlot p count 0 = count := by
  have z := hp.sizes
  have mA : members A.val = Finset.range (N p) := Finset.ext fun j => by simp [Proof.mem_members, hA, everyone]; omega
  have n : N p = 2 * f p + 1 := (by decide : ∀ l ∈ allRows, l[3]! = 1 → l[1]! = 2 * l[2]! + 1) _ hp.mem one
  refine ⟨⟨hv, fun _ => one, hS.1, ?_, fun j q => mA ▸ Finset.mem_range.2 (hS.lt q), hc⟩, by simp [filled, one, hc.1], by simp [inSlot, one, Nat.mod_one]⟩
  rw [mA, Finset.card_range, NunatakCores.preparing, if_pos one]; exact n
omit h hk hM in
theorem nonces_passes {p t} (hp : Row p) (ht : Valid t) (hv : Serves t p.cores) (one : slots p = 1) {S A : U32} (hS : Chosen p S.val)
    (hA : A.val = everyone p) (count : Usize) (h1 : 1 ≤ count.val) (h2 : count.val ≤ 128) : ∃ a, Nonces.program p t S A count = .ok (.Ok a) := by
  obtain ⟨a, b, d⟩ := takes hp hv one hS hA ⟨h1, h2⟩
  rw [Nonces.program, if_pos a]
  refine planned_ok W hp ht hv one hS hA fun c g e _ => map_spec (P := fun _ c' => (∃ n < 2 ^ 31, Good c' n) ∧ c'.P.lines.val ≠ []) ?_ fun _ _ x => x
  simp only [bySlot, b, List.mapM_cons, List.mapM_nil, d, bind_assoc, pure_bind]
  refine seq (turn_ok W g (by norm_num)) fun _ c1 ⟨s, x⟩ => ?_
  rw [← e, ← x.wide]
  exact seq (nonceSlot_ok W s (M := 163840) ⟨by omega, by omega⟩ (by norm_num) rfl (by norm_num)) fun _ _ u => .ret ⟨⟨_, by norm_num, u.1⟩, u.2.2⟩
omit h hk hM in
theorem kits_passes {p t} (hp : Row p) (ht : Valid t) (hv : Serves t p.cores) (one : slots p = 1) {S A : U32} (hS : Chosen p S.val)
    (hA : A.val = everyone p) (count : Usize) (h1 : 1 ≤ count.val) (h2 : count.val ≤ 1024) : ∃ a, Kits.program p t S A count = .ok (.Ok a) := by
  obtain ⟨a, b, d⟩ := takes hp hv one hS hA ⟨h1, h2⟩
  have z := hp.sizes
  rw [Kits.program, if_pos a, if_pos one]
  refine planned_ok W hp ht hv one hS hA fun c g e U => ?_
  simp only [bySlot, b, List.mapM_cons, List.mapM_nil, d, bind_assoc, pure_bind]
  refine seq (turn_ok W g (by norm_num)) fun _ c1 ⟨s, x⟩ => ?_
  subst e
  rw [← x.wide] at U ⊢
  refine seq (kitSlot_ok W s (M := 40000) ⟨by omega, by omega⟩ le_rfl (by simp; omega) (U.later x.more) (by norm_num)) fun _ c2 ⟨s2, _, l2⟩ => ?_
  have big := Nat.mul_le_mul h2 z.2.2.2.1
  have pos := Nat.mul_pos h1 (show 0 < T p by omega)
  have three : (if p.kind = .First then [1, count.val, count.val * T p] else []).length ≤ 3 := by split <;> simp
  have room := Nat.mul_le_mul_right (2000 * 1280) three
  refine seq (same.mapM _ _ (fun _ _ _ => True) (2000 * 1280) s2 (by omega) (fun _ _ _ _ _ _ => trivial) fun m hm d j _ s hj => ?_)
    fun _ c3 ⟨s3, x3, _⟩ => .ret ⟨⟨_, by omega, s3⟩, fun e => l2 (List.prefix_nil.1 (e ▸ x3.ext.lists.2.2.1))⟩
  have : 0 < m ∧ m ≤ 17 * 1024 := by split at hm <;> simp at hm; omega
  exact seq (source_ok W s (by omega) (by omega) (by simp)) fun a d1 ⟨t1, u1, _⟩ => seq (source_ok W t1 (by omega) (by omega) (by simp)) fun b d2 ⟨t2, u2, _⟩ =>
    .ret ⟨t2.mono (by lia), u1.trans u2, trivial⟩

end Refine.Serac.Proof.Pass
