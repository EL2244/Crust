import Refine.GlazeJoined.Proof.Steer.Parts
import Refine.GlazeJoined.Proof.Steer.Placed
/-! # The choice among the points -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

variable (S : Key) (mu : Bytes) (V : ℕ → ℕ → ℤ)
def point (ch : ℕ) : Vector R S.P.k := .ofFn fun k => .ofFn fun i =>
  ((decompose S.P (V k i : Fq)).1 + move S (fun k i => (decompose S.P (V k i : Fq)).2) ch k i) % 16
def hashed (ch : ℕ) : Bytes := commitment S mu (point S V ch)
def scored (ch : ℕ) : ℤ := hints S (fun k i => (decompose S.P (V k i : Fq)).2) ch (challenge S (hashed S mu V ch))
def admitted (n : ℕ) : List ℕ := (List.range n).filter fun ch => Admits S (challenge S (hashed S mu V ch))
def pickAt (U : List R) (ch : ℕ) : Pick := ⟨U, (point S V ch).toList, hashed S mu V ch, challenge S (hashed S mu V ch), (scored S mu V ch).toNat⟩
def chosen (first : Prop) : Option ℕ := if first then (admitted S mu V 1024).head? else (admitted S mu V 1024).argmin (scored S mu V)
theorem admitted_pre {m n : ℕ} (h : m ≤ n) : ∃ r, admitted S mu V n = admitted S mu V m ++ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [admitted, List.range_add, List.filter_append]; exact ⟨_, rfl⟩
theorem steering_eq (Φ x T) (h : x.length = S.P.k * 256) : steering S Φ mu x T = let y := placedAt S Φ (Glaze.Steering.image S x T)
    (chosen S mu y.2 (x[0]! % 256 = 0)).map fun ch => (pickAt S mu y.2 y.1 ch, y.2) := by
  unfold steering
  rw [if_neg (not_not.2 h)]
  generalize placedAt S Φ (Glaze.Steering.image S x T) = y
  obtain ⟨U, V⟩ := y
  simp only [chosen, admitted, pickAt, hashed, point]
  congr
variable {S mu V} {T : steer.Table} {Φ : File} {n : ℕ}
theorem ball_at (h : Frame T S Φ n) (a : Std.Array U8 64#usize) (b tau : Usize) (hb : b.val = S.P.lambda / 4) (ht : tau.val = S.P.tau) {β}
    (k : steer.Ball → Result β) (P : β → Prop) (hk : ∀ x, (BallIs x fun p => (challenge S (bytes a.val))[p]!) → k x ⦃ P ⦄) :
    (do let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := b }
        let x ← steer.ball s tau
        k x) ⦃ P ⦄ := by
  have r : S.P.lambda / 4 ≤ 64 ∧ S.P.tau ≤ 60 := by rw [h.format.1]; cases T.format <;> decide
  step as ⟨s, es, _⟩
  refine spec_bind (ball_spec s tau (by omega)) fun x hx => hk x ?_
  rwa [es, ht, show bytes (List.slice 0 b.val a.to_slice.val) = (bytes a.val).take (S.P.lambda / 4) by rw [← hb, ← bytes_take]; simp [List.slice]] at hx

variable {L : List ℕ} (h : TableIs T S Φ n) (low : Vec (Std.Array I16 256#usize))
  (hw : Has (·.val) low.val S.P.k fun k i => (decompose S.P (V k i : Fq)).2 / 64) (moves : Vec (Usize × I16))
  (hm : MovesAre moves.val (fun k i => (decompose S.P (V k i : Fq)).2) L) (hL : L.Nodup ∧ L.length = 10)
  (hn : near S (fun k i => (decompose S.P (V k i : Fq)).2) 10 = L.map place) (b tau : Usize) (hb : b.val = S.P.lambda / 4) (ht : tau.val = S.P.tau)
  (all : Vec (Std.Array U8 64#usize)) (ha : all.val.length = 1024 ∧ ∀ ch < 1024, bytes (all.val[ch]!).val = hashed S mu V ch)
include h hw hm hL hn hb ht ha
theorem select_spec (first : Bool) (top : Usize) (e : top.val = 1024) :
    steer.choose_loop2 T.format T.signers T.cell T.centrings T.moves T.file T.first T.second T.moved T.coarse T.t0 T.reach first low moves b tau all
      core.num.U64.MAX top 0#usize ⦃ s a => a.val = (chosen S mu V first).getD 1024 ∧ ∀ x ∈ chosen S mu V first, x < 1024 ∧ (s.val : ℤ) = scored S mu V x ⦄ := by
  have la : all.len.val = 1024 := by simpa using ha.1
  have lt {m x} (hx : x ∈ admitted S mu V m) : x < m := List.mem_range.1 (List.mem_filter.1 hx).1
  have turn (fo : Bool) (least : U64) (pos ch : Usize) (hc : ch.val < 1024)
      (g : Best (scored S mu V) (2 ^ 64 - 1) 1024 (admitted S mu V ch.val) least.val pos.val) :
      (do let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Array U8 64#usize)) all ch
          let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := b }
          let x ← steer.ball s tau
          let b1 ← steer.admissible T.format x
          let (least1, at1) ← if b1 then do
              let s3 ← steer.score T low.deref moves.deref ch x least
              if s3 < least then ok (s3, ch) else ok (least, pos)
            else ok (least, pos)
          let choice1 ← ch + 1#usize
          ok (cont (fo, least1, at1, choice1)) : Result (ControlFlow (Bool × U64 × Usize × Usize) (U64 × Usize))) ⦃ r => ∃ l a c, r = cont (fo, l, a, c) ∧
        c.val = ch.val + 1 ∧ Best (scored S mu V) (2 ^ 64 - 1) 1024 (admitted S mu V (ch.val + 1)) l.val a.val ⦄ := by
    step with vec_read all ch (by omega) as ⟨a, ea⟩
    refine ball_at h.1 a b tau hb ht _ _ fun x hx => ?_
    rw [ea, ha.2 _ hc] at hx
    step with admissible_spec T.format S h.1.format x _ hx as ⟨b1, e1⟩
    refine spec_bind (?_ : WP.spec _ fun y : U64 × Usize => Best (scored S mu V) (2 ^ 64 - 1) 1024 (admitted S mu V (ch.val + 1)) y.1.val y.2.val)
      fun ⟨l, a⟩ g' => ?_
    · rw [admitted, List.range_succ, List.filter_append, ← admitted]
      split
      · rename_i c
        rw [List.filter_cons_of_pos (by exact decide_eq_true (e1.1 c)), List.filter_nil]
        step with score_spec h low.deref (by rw [deref_val]; exact hw) moves.deref (by rw [deref_val]; exact hm) hL
          (fun _ _ => h.1.format.1 ▸ (parts_range _ _).2) ch x _ hx least as ⟨s, s1, s2⟩
        have bd := Glaze.Steer.Tab.sum_range_le S.P.k (rowCost_le (lo := fun k i => (decompose S.P (V k i : Fq)).2) (L := L) h.1 ch.val
          (challenge S (hashed S mu V ch.val)))
        have k8 := h.1.k.2
        rw [← hints_eq hn hL.2, ← scored] at s1 s2 bd
        have nx := g.snoc ch.val (by omega)
        split
        · rename_i d
          exact (spec_ok _).2 (by dsimp only; rw [s2 d]; exact nx.1 (s1.1 d))
        · rename_i d
          exact (spec_ok _).2 (nx.2 fun z => d (s1.2 z))
      · rename_i c
        rw [List.filter_cons_of_neg (by simpa [← e1] using c), List.filter_nil, List.append_nil]
        exact (spec_ok _).2 g
    step as ⟨c, ec⟩
    exact ⟨_, _, _, rfl, ec, g'⟩
  unfold steer.choose_loop2
  refine loop.spec_decr_nat (fun s => 1024 - s.2.2.2.val) (fun s => s.1 = first ∧ s.2.2.2.val ≤ 1024 ∧
    Best (scored S mu V) (2 ^ 64 - 1) 1024 (admitted S mu V s.2.2.2.val) s.2.1.val s.2.2.1.val ∧ (first → (admitted S mu V s.2.2.2.val).length ≤ 1)) _ _ _ ?_
    ⟨rfl, show 0 ≤ 1024 by decide, ⟨e, rfl⟩, fun _ => Nat.zero_le _⟩
  rintro ⟨fo, least, pos, ch⟩ ⟨rfl, a1, a2, a3⟩
  dsimp only at a1 a2 a3 ⊢
  have pre : ∃ r, admitted S mu V 1024 = admitted S mu V ch.val ++ r := admitted_pre S mu V a1
  have one (z : fo = true) (ne : admitted S mu V ch.val ≠ [] ∨ ch.val = 1024) : chosen S mu V fo = (admitted S mu V ch.val).argmin (scored S mu V) := by
    obtain ⟨r, er⟩ := pre
    rw [chosen, if_pos z]
    have le := a3 z
    obtain hx | ⟨x, hx⟩ : admitted S mu V ch.val = [] ∨ ∃ x, admitted S mu V ch.val = [x] := by
      generalize admitted S mu V ch.val = l at le
      rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
      exacts [.inl rfl, .inr ⟨x, rfl⟩, by simp at le]
    · rw [← ne.resolve_left (not_not.2 hx), hx]; rfl
    · rw [er, hx]; rfl
  have fin (z : chosen S mu V fo = (admitted S mu V ch.val).argmin (scored S mu V)) :
      pos.val = (chosen S mu V fo).getD 1024 ∧ ∀ x ∈ chosen S mu V fo, x < 1024 ∧ (least.val : ℤ) = scored S mu V x :=
    z ▸ ⟨a2.1, fun x hx => ⟨(lt (List.argmin_mem hx)).trans_le a1, by rw [a2.2, hx]; rfl⟩⟩
  simp only [steer.choose_loop2.body]
  split
  · rename_i c
    have c : ch.val < 1024 := la ▸ c
    split
    · rename_i z
      split
      · rename_i d
        have d : pos.val < 1024 := la ▸ d
        exact (spec_ok _).2 (fin (one z (.inl fun w => by have := a2.1; rw [w] at this; simp at this; omega)))
      · rename_i d
        have d : ¬ pos.val < 1024 := la ▸ d
        have nil : admitted S mu V ch.val = [] := (List.argmin_eq_none (f := scored S mu V)).1 (Option.eq_none_iff_forall_not_mem.2 fun x hx => by
          have := lt (List.argmin_mem hx)
          have := a2.1
          rw [hx, Option.getD_some] at this
          omega)
        refine spec_mono (turn true least pos ch c a2) ?_
        rintro _ ⟨l, a, c', rfl, e1, e2⟩
        refine ⟨⟨z.symm, by dsimp only; omega, e1 ▸ e2, fun _ => ?_⟩, by dsimp only; omega⟩
        dsimp only
        rw [e1, admitted, List.range_succ, List.filter_append, ← admitted, nil]
        exact List.length_filter_le _ _
    · rename_i z
      refine spec_mono (turn false least pos ch c a2) ?_
      rintro _ ⟨l, a, c', rfl, e1, e2⟩
      exact ⟨⟨by simpa using z, by dsimp only; omega, e1 ▸ e2, fun w => absurd w z⟩, by dsimp only; omega⟩
  · rename_i c
    have c : ch.val = 1024 := by have : ¬ ch.val < all.len.val := c; omega
    refine (spec_ok _).2 (fin ?_)
    by_cases z : fo = true
    · exact one z (.inr c)
    · rw [chosen, if_neg z, c]
omit hw hm hL hn hb ht ha

theorem choose_spec (m : Std.Array U8 64#usize) (v : Slice Poly) (hv : Has u32 v.val S.P.k V) (hV : ∀ k i, V k i < q) (first : Bool) (u : Vec Ints) :
    steer.choose T m v first u ⦃ r => r.map pickOf = (chosen S (bytes m.val) V first).map (pickAt S (bytes m.val) V (u.val.map ip)) ⦄ := by
  obtain ⟨k6, k8⟩ := h.1.k
  have big := usize_big
  have eP := h.1.format.1
  have lk : v.len.val = S.P.k := by simpa using hv.1
  have pr (k i) := parts_range T.format (V k i : Fq)
  have g16 : (q - 1) / (2 * (par (setOf T.format)).gamma2) = 16 := by cases T.format <;> decide
  unfold steer.choose
  simp only [format_set, bind_tc_ok]
  step with rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 v.len as ⟨w0, l1, _⟩
  step with rows_spec core.clone.CloneI32 (fun _ => rfl) 0#i32 v.len as ⟨o0, l2, _⟩
  step with rows_spec core.clone.CloneI16 (fun _ => rfl) 0#i16 v.len as ⟨s0, l3, _⟩
  step with parts_spec v V hv hV v.len lk w0 o0 s0 ⟨l1.trans lk, l2.trans lk, l3.trans lk⟩ as ⟨w, lo, low, h1, h2, h3⟩
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨inp, ein, lin⟩
  have lin : inp.val.length = 64 + 128 * S.P.k := by simp at lin; omega
  step as ⟨s, back, es, ls, eb⟩
  have lm : m.val.length = 64 := m.property
  step as ⟨s1, es1⟩
  step as ⟨s2, es2⟩
  have b1 : (back s2).val = m.val ++ inp.val.drop 64 := by rw [eb, es2, es1]; simp [List.setSlice!, lin, lm]
  step as ⟨s4, back1, es4, ls4, eb1⟩
  have ls4 : s4.val.length = 128 * S.P.k := by rw [es4, b1]; simp [lm, lin]
  step with Mldsa.w1_encode_spec (setOf T.format) w.deref s4 ⟨by rw [deref_val, h1.1, eP], fun k hk j hj => by
    have := h1.2 k (eP ▸ hk) j hj; have := pr k j; rw [g16, deref_val]; dsimp only [u32] at *; omega⟩ (by rw [g16, ls4, eP]; rfl) as ⟨s5, w1⟩
  replace w1 := w1.1
  have eW : vi w.deref.val (par (setOf T.format)).k = .ofFn fun k => .ofFn fun i => (decompose (par (setOf T.format)) (V k i : Fq)).1 := Vector.ext fun k hk => by
    rw [vi, Vector.getElem_ofFn, Vector.getElem_ofFn, deref_val]
    exact Mldsa.ri_ext fun j hj => (h1.2 k (eP ▸ hk) j hj).trans (by rw [Vector.getElem_ofFn])
  rw [eW, encode_eq _ _ fun k i => (pr k i).1.2, List.take_zero, List.nil_append, List.drop_of_length_le (by simp [bytes, ls4, eP]), List.append_nil] at w1
  have l5 : s5.val.length = 128 * S.P.k := by have := congrArg List.length w1; simpa [bytes, eP] using this
  have b2 : (back1 s5).val = m.val ++ s5.val := by rw [eb1, b1]; simp [List.setSlice!, lin, lm, l5]
  step with nearest_spec lo.deref S.P.k ⟨by omega, k8⟩ _ (by rw [deref_val]; exact h2) (fun k i => by have := (pr k i).2; omega) T.moves h.1.counts.2 as ⟨nr, tp⟩
  have lL : (nats nr.val).length = 10 := by rw [tp.length]; omega
  have nd : (nats nr.val).Nodup := tp.order.imp fun {a b} c d => by subst d; unfold Before at c; omega
  have hn := near_top S (fun k i => (decompose (par (setOf T.format)) (V k i : Fq)).2) tp 10 lL.ge
  rw [List.take_of_length_le lL.le, ← eP] at hn
  step with flips_spec k8 (fun k i => (pr k i).1) nr rfl ⟨lL, tp.below⟩ w h1 lo h2 as ⟨fl, mv, tg, f1, f2, f3, f4, f5⟩
  step as ⟨p, hp⟩
  step with Glaze.Steer.tau_spec T.format as ⟨tau, et, _⟩
  have lam : (par (setOf T.format)).lambda / 4 ≤ 64 := by cases T.format <;> decide
  have li : (back1 s5).deref.val.length = 64 + 128 * (par (setOf T.format)).k := by rw [deref_val, b2, List.length_append, lm, l5, eP]
  step with hashes_spec (flips := fl.deref) (by rw [deref_val]; exact ⟨f1, f2⟩) (back1 s5).deref (by rw [li, ← eP]; omega) (fun n hn => by
    have := tp.below (nats nr.val)[n]! (by rw [getElem!_pos _ n (by omega)]; exact List.getElem_mem _)
    rw [li, ← eP]; omega) p.hash (hp.hash ▸ lam) as ⟨all, a1, a2⟩
  have ha (ch) (hc : ch < 1024) : bytes (all.val[ch]!).val = hashed S (bytes m.val) V ch := by
    rw [a2 ch hc, li, flipped_eq _ _ ch _ T.format nd lL (fun k i => (pr k i).1) (bytes m.val) (by simp [bytes, lm]) _ (fun j hj => ?_) fun j hj => ?_,
      hp.hash, hashed, commitment, point, move_eq _ _ ch hn lL]
    · obtain ⟨P, _, _, _, _, _⟩ := S
      obtain rfl : P = _ := eP
      rfl
    · rw [deref_val, b2, getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega)]; simp [bytes, byte_val]
    · have := congrArg (fun l : Bytes => l[j]!.val) w1
      have p1 := pr (j / 128) (2 * (j % 128))
      have p2 := pr (j / 128) (2 * (j % 128) + 1)
      rw [getElem!_pos _ j (by simp [bytes, l5, eP, hj]), getElem!_pos _ j (by simpa using hj)] at this
      simp only [bytes, List.getElem_map, byte_val, List.getElem_range, Fin.val_ofNat] at this
      rw [deref_val, b2, getElem!_pos _ _ (by simp [lm, l5, eP, hj]), List.getElem_append_right (by omega)]
      simp only [lm, Nat.add_sub_cancel_left, this]
      exact Nat.mod_eq_of_lt (by simp only [pairs]; omega)
  rw [← eP] at h1 h2 h3 f3 f5 et pr
  step with select_spec h low h3 mv f3 ⟨nd, lL⟩ hn p.hash tau (eP ▸ hp.hash) et all ⟨a1, ha⟩ first all.len (by simpa using a1) as ⟨least, pos, s1', s2'⟩
  have la : all.len.val = 1024 := by simpa using a1
  cases ec : chosen S (bytes m.val) V first with
  | none =>
    rw [ec] at s1'
    rw [if_pos (UScalar.eq_of_val_eq (s1'.trans la.symm))]
    exact (spec_ok _).2 rfl
  | some ch =>
    obtain ⟨c1, c2⟩ := s2' ch ec
    obtain rfl : pos.val = ch := by rwa [ec] at s1'
    rw [if_neg fun d => by rw [d] at c1; omega]
    step with point_spec k8 (fun k i => (pr k i).1) nr rfl ⟨lL, tp.below⟩ nd w h1 tg ⟨f4, f5⟩ pos as ⟨w', hw'⟩
    step with vec_read all pos (by omega) as ⟨a, ea⟩
    refine ball_at h.1 a p.hash tau (eP ▸ hp.hash) et _ _ fun x hx => ?_
    rw [ea, ha _ c1] at hx
    unfold steer.choose_loop4
    refine spec_bind (fill_loop _ (fun i (y : I64) => y.val = (challenge S (hashed S (bytes m.val) V pos.val))[i]!) _ _ _ (by simp) (by simp) ?_ ?_) fun c hc => ?_
    · intro i it it' y _ hi e _ _
      have hi : i.val < 256 := hi
      simp only [steer.choose_loop4.body, e, bind_tc_ok, lift]
      step with read_spec x.c i (by omega : i.val < 768) as ⟨z, ez⟩
      step as ⟨y', ey⟩
      refine ⟨_, ?_, by rw [ey]⟩
      rw [show (IScalar.cast .I64 z).val = z.val by simp, ez, hx.laid _ (by omega), lay, if_pos hi, neg_neg]
    · intro it it' y e; simp [steer.choose_loop4.body, e]
    step with vec_read all pos (by omega) as ⟨a4, e4⟩
    rw [Option.map_some, Option.map_some, pickOf, pickAt, e4, ha _ c1, ← c2, Int.toNat_natCast,
      Glaze.ip_ext fun j hj => (hc.1 j (Nat.zero_le _) hj).trans (getElem!_pos _ j hj)]
    congr 2
    refine List.ext_getElem (by simp [hw'.1]) fun k k1 k2 => ?_
    have hk : k < S.P.k := by simpa using k2
    rw [List.getElem_map, Vector.getElem_toList, ← getElem!_pos w'.val k]
    unfold point
    rw [Vector.getElem_ofFn]
    exact Mldsa.ri_ext fun j hj => (hw'.2 k hk j hj).trans (by rw [Vector.getElem_ofFn, congrFun (congrFun (move_eq _ _ _ hn lL) k) j])

end Refine.GlazeJoined.Steers
