import Aggregate.Flat.Proof.Hashed.Live3Open
import Aggregate.Flat.Proof.Hashed.LiveFlat
import Aggregate.Registered.Proof.Trees
import Aggregate.Registered.Witness.Live
import Aggregate.Registered.Witness.Rounds
open Aggregate.Iop.Fields Aggregate.Iop.Inner.BoolProof Aggregate.Iop.Inner.Open Aggregate.Iop.WordReading Compressed

/-! # Survival run by run for the registered form -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered.Live3
open Classical Finset Polynomial Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Flat Aggregate.Flat.DigestRing Aggregate.Iop.Complete Aggregate.Hashed
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}
  {P : Pub} {L : Keys} {z : ℕ → ℕ → W}

theorem sv_drawnR {S C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {R : S → Prop} {ks : List ℚ} {g : Option ℕ}
    (hg : ∀ a ∈ g, a ≤ 26) (h : ∀ c, SurvBy R ks (k c)) : SurvBy R (passing g :: ks) (drawn g C k) := by
  cases g with
  | none => exact sv_draw le_rfl h
  | some a => exact sv_ground (by have := hg a rfl; omega) h

theorem both_sv (a : A.read.Surjective) (b : B.read.Surjective) {step Tr Tr'} (h : Meets step Tr)
    (h' : Meets (fun _ => after) Tr') : ∀ k st, st.1.1 = Tr k st.1.2 → st.2.1 = Tr' k st.2.2 →
      SurvBy (fun o => o.1.1 = Tr 0 o.1.2 ∧ o.2.1 = Tr' 0 o.2.2) (List.replicate k 1) (bothRounds A B none step (List.range k).reverse st)
  | 0, _, e, e' => ⟨rfl, e, e'⟩
  | k + 1, st, e, e' => by
    rw [List.range_succ, List.reverse_append]
    obtain ⟨m₁, m₂, hm⟩ := h k st.1.2
    obtain ⟨n₁, n₂, hn⟩ := h' k st.2.2
    obtain ⟨w₁, rfl⟩ := a m₁
    obtain ⟨w₂, rfl⟩ := a m₂
    obtain ⟨v₁, rfl⟩ := b n₁
    obtain ⟨v₂, rfl⟩ := b n₂
    exact sv_send ((w₁, w₂), v₁, v₂) (sv_draw le_rfl fun x =>
      both_sv a b h h' k _ (by rw [← hm, ← e]) (by rw [← hn, ← e']))
theorem digits_sv (b : B.read.Surjective) {Tr} (h : Meets (fun _ => after) Tr) (lo : ℕ) : ∀ k st, st.1 = Tr (lo + k) st.2 →
    SurvBy (fun o => o.1 = Tr lo o.2) (List.replicate k 1) (digitRounds B (List.range' lo k).reverse st)
  | 0, _, e => ⟨rfl, e⟩
  | k + 1, st, e => by
    rw [List.range'_concat, List.reverse_append, one_mul]
    obtain ⟨n₁, n₂, hn⟩ := h (lo + k) st.2
    obtain ⟨v₁, rfl⟩ := b n₁
    obtain ⟨v₂, rfl⟩ := b n₂
    exact sv_send (v₁, v₂) (sv_draw le_rfl fun x => digits_sv b h lo k _ (by rw [← hn]; exact congrArg (after · _ _ _) e))

theorem digits_sv0 (b : B.read.Surjective) {Tr} (h : Meets (fun _ => after) Tr) (k : ℕ) (st : G × (ℕ → G))
    (e : st.1 = Tr (0 + k) st.2) :
    SurvBy (fun o => o.1 = Tr 0 o.2) (List.replicate k 1) (digitRounds B (List.range k).reverse st) := by
  rw [List.range_eq_range']; exact digits_sv b h 0 k st e

theorem first_sv (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (dA : A.d = 9) (a : A.read.Surjective) (b : B.read.Surjective)
    (hP : P.Ok) {g : Option ℕ} (hg : ∀ a ∈ g, a ≤ 26) (h : P.Holds L z)
    (h0 : ∀ j, P.s ≤ j → ∀ u, (∀ k < 6, Decode.yv (Decode.blk (z j)) k u = 0) ∧ Decode.bits (Decode.blk (z j)) 252 4 u = 0) :
    SurvBy (P.True A B L z) (passing g :: (List.replicate P.n 1 ++ (List.replicate 8 1 ++ (List.replicate (4 + P.cut.lc) 1 ++
      (1 :: (List.replicate 4 1 ++ (List.replicate 2 1 ++ []))))))) (P.first A B g) := by
  have zero (j : ℕ) (i) : rowsR A P L z j i = 0 := by
    rcases lt_or_ge j P.s with hj | hj
    · exact (rowsR_zero L z hA hj).2 (h.1 j hj) i
    · have l (u) : (∀ k < 6, Decode.yv (Decode.blk (live P z j)) k u = 0) ∧ Decode.bits (Decode.blk (live P z j)) 252 4 u = 0 := by
        unfold live
        split_ifs
        · exact h0 j hj u
        · simp [Decode.yv, Decode.bits, Decode.plane, Decode.blk, Circuit.Compact.bit]
      have no : ¬ j < (whole P L).s := hj.not_gt
      simp [rowsR, rows, DigestRing.fac, no, hj.not_gt, Flat.transform_form, sum_range_succ, Flat.seg, fun u => (l u).2, fun u k hk => (l u).1 k hk]
  unfold Pub.first
  refine sv_drawnR hg fun d => ?_
  have start := start_eq B L z (B.draw d.2.2) hP
  have none' (v) (hv : v ∈ range 4096) : B.draw d.2.2 ^ v * ∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) *
      (algebraMap _ G (gap P L z ci 0 v) + B.x * algebraMap _ G (gap P L z ci 1 v)) = 0 :=
    mul_eq_zero_of_right _ (sum_eq_zero fun ci hc => by
      rw [(opens_iff P L z).1 h.2 ci (mem_range.1 hc) 0 v (mem_range.1 hv),
        (opens_iff P L z).1 h.2 ci (mem_range.1 hc) 1 v (mem_range.1 hv), map_zero, mul_zero, add_zero, mul_zero])
  rw [sum_eq_zero none', sub_eq_zero] at start
  dsimp only
  rw [start]
  have hΦ : Deg 2 fun xs => cube (lastR A P L z (point (A.draw ∘ d.2.1)) xs) 8 0 := Deg.sum _ fun u _ => deg_lastR_xs A P L z _ _
  refine sv_bind (fun x hx => sv_bind (fun y hy => sv_bind (fun c hc => ?_)
    (digits_sv0 b (meets_plain ((deg_yg (n := P.n) (d := 4 + P.cut.lc)
      (T := factor B P L (B.draw d.2.2)) x.2.2 y.2.2).mul (deg_yg (n := P.n) (d := 4 + P.cut.lc) (T := digits P z) x.2.2 y.2.2)))
      _ _ (by rw [zero_add]; exact hy.2.trans (cube_zero _ _))))
    (both_sv a b (meets_plain (deg_lastR_xu A P L z (point (A.draw ∘ d.2.1)) x.1.2)) (meets_plain (deg_onDigits (n := P.n)
      (d := 4 + P.cut.lc) (T := factor B P L (B.draw d.2.2)) (T' := digits P z) x.2.2)) 8 _ ?_ (hx.2.trans (cube_zero _ _))))
    (both_sv a b (meets_slots hΦ _) (meets_plain deg_onPlaces) P.n _ ?_ rfl)
  · choose m hm using fun k : Fin 7 => a (keyOf A P L (point (A.draw ∘ d.2.1)) x.1.2 y.1.2 k)
    obtain ⟨m', hm'⟩ := b (matOf B P L (B.draw d.2.2) x.2.2 y.2.2 c.2)
    have hk (k) (hk : k < 7) : point (A.read ∘ m) k = keyOf A P L (point (A.draw ∘ d.2.1)) x.1.2 y.1.2 k := by
      rw [point, dif_pos hk]; exact hm ⟨k, hk⟩
    have fit := meets_plain (deg_onHalves B P L (B.draw d.2.2) x.2.2 y.2.2 c.2)
    refine sv_send (m, m') (sv_draw le_rfl fun φ => sv_bind (fun o ho => sv_bind (ks' := []) (fun t ht => ?_)
      (both_sv a b (meets_plain (deg_onColumns A P L (point (A.draw ∘ d.2.1)) x.1.2 y.1.2 (point (A.draw ∘ φ)))) fit 2 _
        ((sum_congr rfl fun k h => congrArg _ (hk k (mem_range.1 h))).trans (cube_onColumns A P L _ _ _ _).symm) ho))
      (digits_sv b fit 2 4 _ (hm'.trans (cube_onHalves B P L _ _ _ _).symm)))
    refine sv_ret ?_
    rw [cube_zero, cube_zero] at ht
    rw [cube_zero] at hc hy
    have back (o : Mid F G) h1 h3 h4 := fun key cl a b c h => (true_iff (B := B) (L := L) (z := z) hP o).2 ⟨⟨h1,
      (target_iff (key := key) (cl := cl) hA dA hP o a b c).2 h⟩, h3, h4⟩
    have m (l) (hl : l ∈ range 64) (i : ℕ) : (l + 64 * i) / 64 = i ∧ (l + 64 * i) % 64 = l := by
      have := mem_range.1 hl; omega
    refine back _ ?_ ?_ ?_ (point (A.read ∘ _)) y.1.1 hk rfl rfl hy.1
    · rw [onKeys_sum hP.2.2.2]
      exact ht.1.trans (sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun l hl => by
        rw [foldF, (m l hl _).1, (m l hl _).2]; rfl))
    · rw [onKeys_sum hP.2.2.2]
      exact ht.2.trans (sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun l hl => by
        rw [foldG, (m l hl _).1, (m l hl _).2]; rfl))
    · rw [sums_right L z hB hP]
      rw [factor_ext B L _ hP, ← hm'] at hc
      exact hc
  · have := hx.1
    rwa [cube_zero, DigestRing.both, prod_range_zero, one_mul] at this
  · simp only [cube, both_mix]
    exact (sum_eq_zero fun j hj => by rw [← cube, lastR_bool A L z _ hP (mem_range.1 hj)]; simp [zero]).symm

theorem second_sv' (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (dA : A.d = 9) (dB : B.d = 5) (xA : A.x ^ 9 = 2) (xB : B.x ^ 5 = 2)
    (a : A.read.Surjective) (b : B.read.Surjective) (hP : P.Ok) (o : Mid F G) : ∃ c, ∀ leaf, L.Tree P.n leaf →
    P.True A B L z o → ∀ d, SurvBy (fun u => (∀ y t, u.V y t < 2 ^ P.top) ∧ (P.rows A B u).Summed z c)
      (List.replicate (P.n + 6) 1 ++ []) (P.second A B o d fun i => leaf (position (d.1 i))) := by
  let fv (x t : ℕ) : ℕ := if t < 9 then A.coord (foldF A L o x) t else B.coord (foldG B L o x) (t - 9)
  let c (x w : ℕ) : W := if w < 7 then pack (recordBit (fv x)) w else pack (recordBit (sums A B P L z o (x / 16))) (x % 16)
  have small (x t) : fv x t < if t < 9 then 8380417 else p := by
    simp only [fv]; split_ifs; exacts [hA.2.1 _ _, hB.2.1 _ _]
  have eF (x) : entry (bitF A) c x = foldF A L o x := (entry_pack (s := id) (of_record_left dA)
    (fun t ht => by rw [dA] at ht; exact ht.trans (by norm_num)) (small x) fun w hw => if_pos hw).trans
    ((sum_congr rfl fun t ht => by rw [dA, mem_range] at ht; simp only [fv, id, if_pos ht]).trans (hA.2.2.1 _))
  have eG (x) : entry (bitG B) c x = foldG B L o x := (entry_pack (s := (9 + ·)) (of_record_right dB)
    (fun t ht => by rw [dB] at ht; omega) (small x) fun w hw => if_pos hw).trans
    ((sum_congr rfl fun t _ => by simp only [fv, if_neg (show ¬ 9 + t < 9 by omega), Nat.add_sub_cancel_left]).trans (hB.2.2.1 _))
  have two (u : Out F G) (xh y t) (ht : t < 14) :
      (P.rows A B u).node z c 2 xh y t = sums A B P L z o (xh + 2 ^ (P.e - 4) * y) t := by
    rw [← record_sum ht (sums_small hA hB o _ t), show 1024 = 64 * 16 from rfl, Flat.sum_split, Rows.node,
      ← sum_subset (range_subset_range.2 (show 16 ≤ 256 by norm_num)) fun l _ hl =>
        sum_eq_zero fun b _ => by simp [Rows.bit, mt mem_range.2 hl]]
    refine sum_congr rfl fun l hl => sum_congr rfl fun b hb => ?_
    have hl := mem_range.1 hl
    simp only [Rows.bit, Rows.power, c, hl, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, and_self, lt_irrefl, if_true,
      if_false, Pub.rows, show ∀ y, (l + 16 * y) / 16 = y by omega, show ∀ y, (l + 16 * y) % 16 = l by omega,
      pack_bit _ _ (mem_range.1 hb)]
  obtain ⟨h1, h2, -, -, -, h3, -⟩ := sizes hP
  have tie (u : Out F G) (hu : u.toMid = o) (hV : ∀ y < 2 ^ P.r, ∀ t < 14,
      u.V y t = ∑ xh ∈ range (2 ^ (P.e - 4)), (P.rows A B u).node z c 1 xh y t) : (P.rows A B u).Summed z c :=
    fun y hy t ht => ⟨hV y hy t ht, fun xh _ => by rw [node_zero hP L, two u xh y t ht, hu]⟩
  clear_value c
  refine ⟨c, fun leaf hL h d => ?_⟩
  have kept' (y) : kept (bitF A) c y = A.of (sums A B P L z o y) ∧ kept (bitG B) c y = B.of fun t => sums A B P L z o y (9 + t) := by
    have u : Out F G := ⟨o, 0, 0, 0, 0, 0, 0, 0⟩
    have two' (t) (ht) := two u y 0 t ht
    have a := node_two (o := P.rows A B u) (z := z) (c := c) (s := id) (of_record_left dA) y 0
    have b := node_two (o := P.rows A B u) (z := z) (c := c) (s := (9 + ·)) (of_record_right dB) y 0
    simp only [mul_zero, add_zero] at two' a b
    rw [← a, ← b]
    exact ⟨sum_congr rfl fun t ht => by rw [dA, mem_range] at ht; beta_reduce; rw [id, two' t (by omega)],
      sum_congr rfl fun t ht => by rw [dB, mem_range] at ht; beta_reduce; rw [two' (9 + t) (by omega)]⟩
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := (true_iff hP o).1 h
  simp only [← (kept' _).1] at a2
  simp only [← (kept' _).2] at b2
  unfold Pub.second
  refine sv_bind (fun t ht => ?_) (both_sv a b
    (meets_plain (((deg_extR _ fun x => onKeys P 2 o.xs o.ph (onPlace o.ρ o.xu) x + ∑ i, A.draw d.2.1 ^ (i.val + 1) *
      algebraMap _ F (pointQ (position (d.1 i))) ^ x).mul (deg_extR _ (entry (bitF A) c))).add ((deg_extR _ fun x =>
      if x % 16 = 0 then A.draw d.2.1 ^ (P.tq + 1) * 1 * eqR (P.n + 2) (cat 4 (fun k => o.xu (4 + k)) o.xs) (x / 16) else 0).mul
      (deg_extR _ fun x => kept (bitF A) c (x / 16)))))
    (meets_plain (((deg_extR _ fun x => onKeys P 6 o.ys o.ph' (onShift o.ρ' o.yu o.yg) x + ∑ i, B.draw d.2.2 ^ (i.val + 1) *
      algebraMap _ G (pointP (position (d.1 i))) ^ x).mul (deg_extR _ (entry (bitG B) c))).add ((deg_extR _ fun x =>
      if x % 16 = 0 then B.draw d.2.2 ^ (P.tq + 1) * o.S * eqR (P.n + 2) (cat 4 (fun k => o.yu (4 + k)) o.ys) (x / 16) else 0).mul
      (deg_extR _ fun x => kept (bitG B) c (x / 16))))) (P.n + 6) _
    (by simp only [(leaf_folds (B := B) hL o _).1]; rw [funext eF]; exact start_true _ _ _ _ _ _ _ _ _ _ a1 a2)
    (by simp only [(leaf_folds (A := A) hL o _).2]; rw [funext eG]; exact start_true _ _ _ _ _ _ _ _ _ _ b1 b2))
  rw [cube_zero, cube_zero, ← entries_ext hP.2.2.2 2, ← entries_ext hP.2.2.2 6, records_ext, records_ext, mul_one] at ht
  simp only [pw, ← map_pow] at ht
  have last (b₀ b₁ : F) (b₀' b₁' : G)
      (e : t.1.1 = b₀ * extR (P.n + 6) (entry (bitF A) c) t.1.2 + b₁ * extR (P.n + 6) (fun x => kept (bitF A) c (x / 16)) t.1.2)
      (e' : t.2.1 = b₀' * extR (P.n + 6) (entry (bitG B) c) t.2.2 + b₁' * extR (P.n + 6) (fun x => kept (bitG B) c (x / 16)) t.2.2) :
      ∃ v : (Fin (2 ^ P.r) → Fin 14 → Word) × (Fin ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) → Word),
      let V (y k : ℕ) : ℕ := (point (point v.1 y) k).val + if 9 ≤ k then
        2 ^ 64 * field (fun i => (point v.2 i).val) ((P.top - 64) * (5 * y + (k - 9))) (P.top - 64) else 0
      ∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => t.1.2 (P.e + k)) y * A.of (V y) = t.1.1 ∧
      ∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => t.2.2 (P.e + k)) y * B.of (fun k => V y (9 + k)) = t.2.1 ∧
      (∀ y t, V y t < 2 ^ P.top) ∧ (P.rows A B ⟨o, V, b₀, b₁, b₀', b₁', t.1.2, t.2.2⟩).Summed z c := by
    obtain ⟨v, hv⟩ := long_onto hP fun y k => ∑ xh ∈ range (2 ^ (P.e - 4)),
      (P.rows A B ⟨o, 0, b₀, b₁, b₀', b₁', t.1.2, t.2.2⟩).node z c 1 xh y k
    have sm := tie ⟨o, _, b₀, b₁, b₀', b₁', t.1.2, t.2.2⟩ rfl fun y hy k hk => hv y hy k hk (long_small hA hB hP _ y hk)
    exact ⟨v, (summed hA hB dA dB xA xB hP sm).1.trans e.symm, (summed hA hB dA dB xA xB hP sm).2.trans e'.symm,
      long_lt hP v, sm⟩
  obtain ⟨v, e, e', hv⟩ := last _ _ _ _ ht.1 ht.2
  exact sv_send v (sv_check e (sv_check e' (sv_ret hv)))

/-! ## The trees -/

section Trees
open Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.StreamProof
variable {E : Type} [Field E] [Fintype E] [CharP E 2] {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) {η : ℕ → E} {o : Rows}
include h0 h1

theorem leaves_liveδ {w : ℕ} {H : ℕ → E} {o : BotOut E} (hp : Apart w o) (h : o.TableHolds w H) {S : Type} {R : S → Prop}
    {k : E × (ℕ → E) → Prot S} (hk : ∀ v, v.1 = ext (w + 6) H v.2 → ¬ Doomed (ENNReal.ofReal δ) R (k v)) :
    ¬ Doomed (ENNReal.ofReal δ) R
      ((overCoords (eqRound 4) (List.range (w + 4)) (merged w o)).bind fun s => (four o s).bind k) :=
  nd_bind (fun s hs => nd_bind (p := four o s) hk (nd_send (fun b : Fin 4 => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * H (4 * x + b))
    (nd_check (by rw [hs, leafQ_four]) (nd_draw Set.univ h0 (by rw [chance_univ]; exact h1) fun _ _ hn =>
      doomed_ret.1 hn (ext_cat ..).symm))))
    (over_live' (eq_live 4) (leafQ_mdeg w H o.rb) h0 h1 List.nodup_range _ ((wSum_leaf H hp).2 h))

theorem powers_liveδ (h : o.Ok) (hq : δ < 1 - 1 / Fintype.card E) (s : E × (ℕ → E))
    (hs : s.1 = ext (o.hx + 16) (o.whole η) s.2 * ext (o.hx + 16) (o.second η) s.2) :
    ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (o.powers η s) := by
  have h3 : 3 ≤ o.hx + 4 + 1 := by omega
  refine nd_send (fun a : Fin 23 => o.twisted η s.2 a) (nd_check (by rw [hs, o.ext_whole]) (nd_draw Set.univ h0 (by rw [chance_univ]; exact h1) fun lt _ => nd_bind (fun t ht hd => ?_) (over_live' plain_live
      (twistQ_mdeg (o := o) (η := η) s.2 lt) h0 h1 List.nodup_range (_, fun _ => 0) (wSum_twist ..).symm)))
  have := headed_iff.1 hd _ ht
  rw [← coords_head (by omega)] at this
  refine nd_bind (fun c hc => nd_bind (fun d hd => nd_bind (fun n hn => nd_bind (fun b hb => ?_)
    ((bottom_iff ..).not.2 (bot_live E _ 7 _ o.digit (Rows.square η) n h3 (by norm_num) h0 hq hn)))
    (layersFrom_live (T := nibbles o.digit (Rows.square η)) h3 h0 h1 [2, 2] (by simp) 7 _ (hd.trans (join_four ..).symm)))
    (end4_live h0 h1 (hc.trans (layerQ_four ..))))
    (Inner.Trees.rounds_live (a := 2) h3 h0 h1 (_, t.2) (congrArg (ext2 _ 5 · t.2) (bases_eq h))) this
  exact nd_check ⟨hb.1, hb.2.2⟩ (leaves_liveδ h0 h1 hb.2.2 hb.2.1 fun v hv => nd_check hv nd_ret_true)

theorem trees_sv (el : Decode E) (hu : el.Uniform) {z c : ℕ → ℕ → W} {g : ℕ} (h : o.Ok) (hg : g ≤ 26)
    (hq : δ < 1 - 1 / Fintype.card E) (hs : o.Summed z c) :
    SurvBy (o.Left z c) (Iop.pass g :: List.replicate (WordReading.rounds (treeSteps el o.r o.hx) - 1) δ) (o.trees (E := E) g) := by
  have hr := WordReading.follows_rounds (trees_shaped E el o g hu h)
  unfold Rows.trees at hr ⊢
  refine sv_ground (by omega) fun d => sv_of_nd h0 ?_ (Hashed.rounds_ground (by omega) hr d)
  have start := dense_live' (np := 0) (h := o.hx) (T := o.nodes z c (point d.1) 1)
    (st := (ext o.r (fun y => Rows.raise (point d.1) 0 14 (o.V y)) (point d.2), point d.2)) h.1 h0 h1
    (by
      rw [ext_root]
      show ext _ _ _ = ext _ _ (point d.2)
      refine sum_congr rfl fun i hi => congrArg (eqv o.r (point d.2) i * ·) ?_
      simp only [Rows.raise_zero]
      exact prod_congr rfl fun t ht => by rw [(hs i (mem_range.1 hi) t (mem_range.1 ht)).1])
  rw [zero_add] at start
  refine nd_bind (fun n hn => nd_send (ext2 o.r o.hx (o.nodes z c (point d.1) 0) n.2) (nd_draw Set.univ h0 (by rw [chance_univ]; exact h1) fun sg _ => ?_)) start
  have same : ext2 o.r o.hx (o.nodes z c (point d.1) 2) n.2 = ext2 o.r o.hx (o.nodes z c (point d.1) 0) n.2 :=
    sum_congr rfl fun i hi => sum_congr rfl fun x hx => by
      rw [Rows.nodes, Rows.nodes, Rows.raise_zero, Rows.raise_zero,
        prod_congr rfl fun t ht => by rw [← (hs i (mem_range.1 hi) t (mem_range.1 ht)).2 x (mem_range.1 hx)]]
  have two := dense_live' (np := o.hx + 2) (h := 12) (T := nibbles (o.data z c) fun l => Rows.raise (point d.1) 0 14 (o.leaf l))
    (st := ((eqv 2 (point sg) 0 + eqv 2 (point sg) 2) * ext2 o.r o.hx (o.nodes z c (point d.1) 0) n.2 +
      eqv 2 (point sg) 1 * n.1 + eqv 2 (point sg) 3, Flat.cat (o.r + o.hx) n.2 (point sg))) h.1 h0 h1
    (by rw [o.ext_sides, same, ← show n.1 = _ from hn, join_eq])
  rw [show o.hx + 2 + 12 = o.hx + 10 + 4 by omega] at two
  refine nd_bind (fun s hs' => nd_bind (fun b hb hd => ?_) ((bottom_iff ..).not.2 (bot_live E _ (o.hx + 10) _ (o.data z c)
    (fun l => Rows.raise (point d.1) 0 14 (o.leaf l)) s h.1 (by omega) h0 hq hs'))) two
  have := headed_iff.1 hd (_, _, _) ⟨hb.1.symm.trans (o.bits_split z c h ..), hb.2.2⟩
  rw [range_head] at this
  refine leaves_liveδ h0 h1 hb.2.2 hb.2.1 (fun t ht => nd_bind (fun u hu => fun a => powers_liveδ h0 h1 h hq u hu
    (doomed_of_map a fun _ _ => ⟨rfl, rfl, rfl⟩)) (over_live' (eq_live 2) (prod_mdeg _ _ _) h0 h1 List.nodup_range t ?_)) this
  rw [wSum_prod]
  simpa only [Rows.whole_mul] using ht

end Trees

/-! ## The Boolean half -/

section Bool
open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Iop.Front Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof
open Aggregate.Flat (cat)
open Aggregate.Iop.Fields (K)
variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1)
  {Y : E} {n s : ℕ} {w : ℕ → W} {Z : ℕ → ℕ → W}
include h0 h1

theorem closing_passesδ (hY : LinearIndependent K ![1, Y]) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (hs : s ≤ 2 ^ n) (lo : ℕ)
    (l : Link E) (p₁ : ℕ → E) (z : E) (rt zo zt zy : ℕ → E) {R : PointClaim E → Prop}
    (hR : ∀ q, R ⟨drop lo zo, drop 13 q, cat lo zo q, zh n Z zo q⟩) : ¬ Doomed (ENNReal.ofReal δ) R
    (closing Y n s lo w l p₁ z rt zo zt zy (fun k => fT (bool8 Y s w) n Z ((bool8 Y s w).lag z) zo zt zy k.castSucc)
      (cbT (bool8 Y s w) n Z ((bool8 Y s w).lag z) rt zo)
      ![mT n Z (Bool8.linkWeight 10 l) zo, mT n Z ((bool8 Y s w).sampleWeight (drop n p₁)) zo]) := by
  have hB := bool8_ok s w hY
  set B := bool8 Y s w
  refine BoolProof.nd_all h0 h1 fun a => ?_
  let D : Drawn E := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E) → E := fun p => a 6 * Bool8.linkWeight 10 l p + a 5 * B.sampleWeight (drop n p₁) p
  have hk : AffOn (Set.Iio 19) kn :=
    ((aff_link (by norm_num) l).const_mul _).add ((aff_sample B _).const_mul _)
  have tot := lin_total B n Z bool_row bool_lin hB.2.2.2.2 hB.1 hZ hs D zo (a 6) 0 (a 5)
    (Bool8.linkWeight 10 l) 0 (B.sampleWeight (drop n p₁))
  simp only [zero_mul, add_zero] at tot
  exact Flat.Zero.ending_passes hk (fun q x => by rw [mv_eq Y s w hs, mul_add]; rfl) h0 h1 hR tot

theorem boolean_liveδ (Y : E) (n s lo : ℕ) (w : ℕ → W) (l : Link E) (p₁ : ℕ → E) (v₁ : E) (Z : ℕ → ℕ → W) (R : PointClaim E → Prop)
    (hY : LinearIndependent K ![1, Y]) (hs : s ≤ 2 ^ n) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (c₀ : OnBlock n l Z)
    (c₁ : Sampled n p₁ v₁ Z) (hc : ∀ j < 2 ^ n, ((bool8 Y s w).inSlot j).check (Z j))
    (hR : ∀ zo q, R ⟨drop lo zo, drop 13 q, cat lo zo q, zh n Z zo q⟩) :
    ¬ Doomed (ENNReal.ofReal δ) R (boolean Y n s lo w l p₁ v₁) := by
  have close := fun z rt zo zt zy => closing_passesδ h0 h1 (w := w) hY hZ hs lo l p₁ z rt zo zt zy (hR zo)
  rw [onBlock_iff] at c₀
  rw [sampled_iff Y s w] at c₁
  unfold boolean
  set B := bool8 Y s w
  refine BoolProof.nd_all h0 h1 fun r => ?_
  obtain ⟨gs, hgs⟩ := Flat.Zero.skip_true (bool8_ok s w hY) hc (point r)
  refine nd_send gs (BoolProof.nd_all h0 h1 fun zu => Flat.Zero.middle_passes h0 h1
    (qh_ok n Z ![zu.2 0, zu.2 1, 0] l.pl p₁ 0 (Bool8.linkWeight 10 l) (B.sampleWeight (drop n p₁)) 0) (hgs _) ?_
    (fun zo => ![mT n Z (Bool8.linkWeight 10 l) zo, mT n Z (B.sampleWeight (drop n p₁)) zo]) (fun zo => ?_)
    fun _ _ _ => close _ _ _ _ _)
  · rw [qh_total, c₀, c₁]
    show _ = zu.2 0 * _ + zu.2 1 * _ + 0 * _
    rw [zero_mul, add_zero]
  · show zu.2 0 * _ * _ + zu.2 1 * _ * _ + 0 * _ * _ = _
    rw [zero_mul, zero_mul, add_zero]
    rfl

omit h1 in
theorem boolean_sv (h1 : δ < 1) {el : Decode E} (hel : el.Uniform) {lst : ∀ n, Decode (Fin n → E)} (hl : ∀ n, Function.Surjective (lst n).run)
    (lo : ℕ) (l : Link E) (p₁ : ℕ → E) (v₁ : E) (R : PointClaim E → Prop)
    (hY : LinearIndependent K ![1, Y]) (hs : s ≤ 2 ^ n) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (c₀ : OnBlock n l Z)
    (c₁ : Sampled n p₁ v₁ Z) (hc : ∀ j < 2 ^ n, ((bool8 Y s w).inSlot j).check (Z j))
    (hR : ∀ zo q, R ⟨drop lo zo, drop 13 q, cat lo zo q, zh n Z zo q⟩) :
    SurvBy R (List.replicate (WordReading.rounds (booleanSteps n el lst)) δ) (boolean Y n s lo w l p₁ v₁) :=
  sv_of_nd h0 (boolean_liveδ h0 h1 Y n s lo w l p₁ v₁ Z R hY hs hZ c₀ c₁ hc hR)
    (WordReading.follows_rounds (follows_boolean (Y := Y) (s := s) (w := w) hel hl lo l p₁ v₁))
end Bool

/-! ## The opening -/

section OpenRounds
open Polynomial Aggregate.Iop.Front Aggregate.Iop.Inner.Open Aggregate.Iop.Inner.Open.Live
open Aggregate.Flat3 (chance_fair')
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E]

/-- **The rounds of `bindThen`,** each passed with chance at least `δ`, as `Flat3.bind_sv` has it for `bind`. The last
round also draws a spare element. -/
theorem bindThen_sv {δ : ℚ} (hQ : δ ≤ 1 - 3 / (Fintype.card E : ℚ)) (low : ℕ) {s : Set ℕ} {w : (ℕ → E) → E}
    (hw : AffOn s w) : ∀ (m : ℕ) (pt : ℕ → E) (T : ℕ → E), Sized (low + (m + 1)) T →
    SurvBy (fun o : (E × (ℕ → E)) × E => o.1.1 = Open.val low (fun r => w (Open.mix low r o.1.2)) (foldAll low (m + 1) o.1.2 T) ∧
      (∀ b, low + (m + 1) ≤ b → o.1.2 b = pt b) ∧ (∀ b, low ≤ b → b < low + (m + 1) → o.1.2 b ≠ 0 ∧ o.1.2 b ≠ 1) ∧
      (T ≠ 0 → foldAll low (m + 1) o.1.2 T ≠ 0)) (List.replicate (m + 1) δ)
      (bindThen low m (Open.val (low + (m + 1)) (fun r => w (Open.mix (low + (m + 1)) r pt)) T) pt)
  | m, pt, T, hT => by
    obtain ⟨q, hq, hev, hsum⟩ := val_round hw (low + m) pt T
    cases m with
    | zero =>
      obtain ⟨q, hq, hev, hsum⟩ := val_round hw low pt T
      have e1 : ∀ y, foldAll low (0 + 1) (Function.update pt low y) T = foldT low y T := fun y => by
        have := foldAll_succ low 0 (Function.update pt low y) T
        simp only [Nat.add_zero, Function.update_self] at this
        rw [← this, foldAll_zero _ (sized_foldT _ _ _)]
      refine sv_send (q.coeff 0, q.coeff 2) (sv_draw_bad {y : E × E | ¬ (y.1 ≠ 0 ∧ y.1 ≠ 1 ∧ (T ≠ 0 → foldT low y.1 T ≠ 0))}
        ?_ fun y hy => ?_)
      · have e : Compressed.chance {y : E × E | ¬ (y.1 ≠ 0 ∧ y.1 ≠ 1 ∧ (T ≠ 0 → foldT low y.1 T ≠ 0))} =
            1 - Compressed.chance {y : E × E | y.1 ≠ 0 ∧ y.1 ≠ 1 ∧ (T ≠ 0 → foldT low y.1 T ≠ 0)} := Complete.chance_compl _
        rw [e]
        linarith [chance_fair (k := low) (E := E) hT]
      · simp only [Set.mem_setOf_eq, not_not] at hy
        obtain ⟨h0, h1, hz⟩ := hy
        refine sv_ret ⟨?_, fun b hb => ?_, fun b h2 h3 => ?_, fun h => ?_⟩ <;> dsimp only
        · rw [e1, ← hev y.1, ← plain_honest hq y.1, hsum]
        · rw [Function.update_of_ne (by omega)]
        · obtain rfl : b = low := by omega
          rw [Function.update_self]; exact ⟨h0, h1⟩
        · rw [e1]; exact hz h
    | succ m =>
      refine sv_send (q.coeff 0, q.coeff 2) (sv_draw_bad {y : E | ¬ (y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT (low + (m + 1)) y T ≠ 0))}
        ?_ fun y hy => ?_)
      · have e : Compressed.chance {y : E | ¬ (y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT (low + (m + 1)) y T ≠ 0))} =
            1 - Compressed.chance {y : E | y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT (low + (m + 1)) y T ≠ 0)} := Complete.chance_compl _
        rw [e]
        linarith [chance_fair' (k := low + (m + 1)) (E := E) (by rwa [add_assoc])]
      · simp only [Set.mem_setOf_eq, not_not] at hy
        obtain ⟨h0, h1, hz⟩ := hy
        have hc : q.coeff 0 + y * (Open.val (low + (m + 1 + 1)) (fun r => w (Open.mix (low + (m + 1 + 1)) r pt)) T +
            q.coeff 2 + y * q.coeff 2) = Open.val (low + (m + 1))
              (fun r => w (Open.mix (low + (m + 1)) r (Function.update pt (low + (m + 1)) y))) (foldT (low + (m + 1)) y T) := by
          rw [← hev y, ← plain_honest hq y, hsum]
          rfl
        show SurvBy _ _ (bindThen low m (q.coeff 0 + y * (_ + q.coeff 2 + y * q.coeff 2)) (Function.update pt (low + m + 1) y))
        rw [show low + m + 1 = low + (m + 1) by omega, hc]
        refine sv_mono (fun o ⟨e1, e2, e3, e4⟩ => ?_) (List.forall₂_same.2 fun _ _ => le_rfl)
          (bindThen_sv hQ low hw m _ _ (sized_foldT _ _ _))
        have hy : o.1.2 (low + (m + 1)) = y := by rw [e2 _ le_rfl, Function.update_self]
        have hf : foldAll low (m + 1) o.1.2 (foldT (low + (m + 1)) y T) = foldAll low (m + 1 + 1) o.1.2 T := by
          rw [← hy, foldAll_succ]
        rw [hf] at e1 e4
        refine ⟨e1, fun b hb' => ?_, fun b h2 h3 => ?_, fun h => e4 (hz h)⟩
        · rw [e2 b (by omega), Function.update_of_ne (by omega)]
        · by_cases hb' : b = low + (m + 1)
          · rw [hb', hy]; exact ⟨h0, h1⟩
          · exact e3 b h2 (by omega)
end OpenRounds

section Switch
open Polynomial Aggregate.Iop.Front Aggregate.Iop.Inner.Open Aggregate.Iop.Inner.Open.Live
open Aggregate.Flat3 (Word' row_flat)
open Aggregate.Iop.Fields (K)
variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2]

/-- **The ring switch and its column rounds,** each run with chance at least `δ`. They leave a word that holds a table,
not zero if the slots are not, with a true claim on it. -/
theorem switched_sv {δ : ℚ} (hQ : δ ≤ 1 - 3 / (Fintype.card E : ℚ)) (hδ : δ ≤ 1) (t : Table) (hk1 : 1 ≤ t.kappa)
    {ids : Finset ℕ} (hids : ids ⊆ range (2 ^ t.kappa)) {a f : Tab K} (ha : On t.group ids a)
    (hf : Commits cm t.group ids a f) {word : ℕ → ℕ → E} (hw : ∀ x j, word x j = algebraMap K E (f x j))
    (pr pc : ℕ → E) :
    SurvBy (fun o : Word' E × E => o.1.code = t.code ∧ ∃ T, True' o.1 word T ∧ (a ≠ 0 → T ≠ 0))
      (δ :: List.replicate (t.kappa - 1 + 1) δ) (switched β t ids pr pc (slices β t.code.n t.kappa pr pc a)) := by
  unfold switched
  refine sv_draw hδ fun ch => ?_
  have aw := aff_ringWeight (t.code.n + t.kappa) ch (Open.mix t.code.n pr fun b => pc (b - t.code.n))
  rw [ringClaim_slices, ← val_mix aw 0]
  have hk : t.kappa = t.kappa - 1 + 1 := by omega
  have hsz : Sized (t.code.n + (t.kappa - 1 + 1)) (Open.flat E t.code.n t.kappa a) := fun u hu => by
    rw [← hk] at hu; simp [Open.flat, not_lt.2 hu]
  have hb := bindThen_sv hQ t.code.n aw (t.kappa - 1) 0 _ hsz
  rw [← hk] at hb ⊢
  refine sv_map (fun o ho => ?_) hb
  obtain ⟨e1, -, -, e4⟩ := ho
  refine ⟨rfl, _, ⟨aff_mix aw _ o.1.2, sized_foldAll _ _ _ _, e1, fun r hr => ?_⟩,
    fun h0 => e4 (flat_ne_zero (g := t.group) hids ha h0)⟩
  exact (sum_congr rfl fun col _ => by rw [hw]; rfl).trans (row_flat (g := t.group) hids ha hf o.1.2 hr)
end Switch

end Aggregate.Registered.Live3
