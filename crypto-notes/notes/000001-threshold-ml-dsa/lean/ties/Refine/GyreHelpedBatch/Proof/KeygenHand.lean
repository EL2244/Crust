import Refine.GyreHelpedBatch.Proof.KeygenLast
/-! # The last step of a holder in setting B -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

/-- One helper's part of the last delivery: values less masks, masks and a MAC. -/
abbrev Piece := List Fq × List Fq × Bytes
def Piece.enc (p : Piece) : Bytes := wire p.1 ++ wire p.2.1 ++ p.2.2
def Piece.Short (p : Piece) : Prop := Small p.1 ∧ Small p.2.1 ∧ p.2.2.length = 32
theorem Piece.inj {p p' : Piece} {a b} (h : p.Short) (h' : p'.Short) (e : p.enc ++ a = p'.enc ++ b) : p = p' ∧ a = b := by
  simp only [Piece.enc, List.append_assoc] at e
  obtain ⟨e1, e⟩ := wire_append_inj h.1 h'.1 e
  obtain ⟨e2, e⟩ := wire_append_inj h.2.1 h'.2.1 e
  obtain ⟨e3, e⟩ := List.append_inj e (h.2.2.trans h'.2.2.symm)
  exact ⟨Prod.ext e1 (Prod.ext e2 e3), e⟩
def pieces (k : ℕ) (xs : ℕ → Piece) : Bytes := (List.range k).flatMap fun a => (xs a).enc
theorem pieces_succ (k xs) : pieces (k + 1) xs = pieces k xs ++ (xs k).enc := by
  rw [pieces, List.range_succ, List.flatMap_append, List.flatMap_singleton, pieces]
theorem pieces_inj {xs ys : ℕ → Piece} : ∀ k a b, (∀ i < k, (xs i).Short) → (∀ i < k, (ys i).Short) →
    pieces k xs ++ a = pieces k ys ++ b → (∀ i < k, xs i = ys i) ∧ a = b
  | 0, _, _, _, _, e => ⟨by simp, e⟩
  | k + 1, a, b, h, h', e => by
    rw [pieces_succ, pieces_succ, List.append_assoc, List.append_assoc] at e
    obtain ⟨e1, e⟩ := pieces_inj k _ _ (fun i hi => h i (by omega)) (fun i hi => h' i (by omega)) e
    obtain ⟨e2, e⟩ := Piece.inj (h k (by omega)) (h' k (by omega)) e
    exact ⟨fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (e1 i) fun c => c ▸ e2, e⟩
theorem pieces_prefix (xs) {k m : ℕ} (h : k ≤ m) : ∃ t, pieces m xs = pieces k xs ++ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, by rw [pieces, List.range_add, List.flatMap_append, pieces]⟩
theorem pieces_congr {xs ys : ℕ → Piece} {k} (h : ∀ i < k, xs i = ys i) : pieces k xs = pieces k ys :=
  List.flatMap_congr fun i hi => by rw [h i (List.mem_range.1 hi)]
/-- The lengths that helper a's part has for holder i. -/
def Piece.Due (c : Committee) (i : Fin c.N) (a : ℕ) (p : Piece) : Prop :=
  p.1.length = c.handed ∧ p.2.1.length = (if i ∈ Deal.maskSeeds c.N c.T a then 0 else c.handed) ∧ p.2.2.length = 32
theorem Piece.Due.short {w : Member} {i a p} (h : Piece.Due w.c i a p) : p.Short := by
  have := handed_lt w
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, c⟩ <;> unfold GyreHelped.Small
  · omega
  · split_ifs at b <;> omega
def pieceOf {c : Committee} {i : Fin c.N} (z : Party.Handed c i) (a : ℕ) : Piece :=
  if h : a < c.M then (z.v ⟨a, h⟩, z.m ⟨a, h⟩, ofFn (z.tag ⟨a, h⟩)) else ([], [], [])
theorem pieceOf_due {c : Committee} {i : Fin c.N} (z : Party.Handed c i) (a) (h : a < c.M) : (pieceOf z a).Due c i a := by
  rw [pieceOf, dif_pos h]
  exact ⟨(z.lengths _).1, (z.lengths _).2, List.length_ofFn⟩
theorem handed_bytes {c : Committee} {i : Fin c.N} (z : Party.Handed c i) :
    z.bytes = ofFn z.rho ++ (wire (ofFn z.t) ++ (ofFn z.dg ++ pieces c.M (pieceOf z))) := by
  rw [Party.Handed.bytes, pieces, List.flatMap_def, ← ofFn_range]
  simp only [List.append_assoc, pieceOf, Fin.is_lt, _root_.dite_true, Piece.enc]
theorem small_t (t : Vec 6 Fq) : Small (ofFn t) := by rw [GyreHelped.Small, List.length_ofFn]; decide
theorem handed_inj {w : Member} {i : Fin w.c.N} (z z' : Party.Handed w.c i) {rest} (e : z'.bytes = z.bytes ++ rest) : z' = z ∧ rest = [] := by
  rw [handed_bytes, handed_bytes, List.append_assoc, List.append_assoc, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp)
  obtain ⟨e2, e⟩ := wire_append_inj (small_t _) (small_t _) e
  obtain ⟨e3, e⟩ := List.append_inj e (by simp)
  obtain ⟨e4, e6⟩ := pieces_inj _ [] rest (fun a h => (pieceOf_due z' a h).short) (fun a h => (pieceOf_due z a h).short) (by rwa [List.append_nil])
  have e5 (a : Fin w.c.M) := e4 a a.2
  simp only [pieceOf, Fin.is_lt, _root_.dite_true, Prod.mk.injEq, List.ofFn_inj] at e5
  cases z
  cases z'
  simp only [Party.Handed.mk.injEq]
  exact ⟨⟨List.ofFn_injective e1, List.ofFn_injective e2, List.ofFn_injective e3, funext fun a => (e5 a).1, funext fun a => (e5 a).2.1,
    funext fun a => (e5 a).2.2⟩, e6.symm⟩
theorem as_ofFn {α : Type} [Zero α] {n : ℕ} {l : List α} (h : l.length = n) : ∃ f : Fin n → α, ofFn f = l := ⟨_, ofFn_getD l 0 h⟩
theorem holds_drop {l : List U32} {f : ℕ → Fq} {n : ℕ} (h : Holds l ((List.range n).map f)) (a : ℕ) (ha : a ≤ n) :
    Holds (l.drop a) ((List.range (n - a)).map fun u => f (a + u)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hl := h.length
  have := h.slice a d
  rw [List.length_map, List.length_range] at hl
  rwa [List.take_of_length_le (by rw [List.length_drop]; omega), List.range_add, List.map_append, List.drop_left' (by simp),
    List.take_of_length_le (by simp), List.map_map, ← Nat.add_sub_cancel_left (n := a) (m := d)] at this
variable [Wide] [X : Streams] {O : Oracles} {w : Member} {y : Party w.c} {x : keygen.Party}
omit X in
theorem add_part {f g h : ℕ → Fq} {c : Fq} {n : ℕ} (len : Usize) (hl : len.val = n) (shares : zeroize.Zeroizing (alloc.vec.Vec U32))
    (points masks : alloc.vec.Vec U32) (weight : U32) {v} (hs : Holds shares.val.val ((List.range n).map f)) (hp : Holds points.val v)
    (vl : v.length = n) (hg : ∀ u, g u = v.getD u 0) (hm : Holds masks.val ((List.range n).map h)) (hw : Is weight c) :
    keygen.Party.handed_loop0_loop0 ⟨0#usize, len⟩ shares points masks weight ⦃ s =>
      Holds s.val.val ((List.range n).map fun u => f u + c * (g u + h u)) ⦄ := by
  have pl := hp.length
  have ml : masks.val.length = n := by simpa using hm.length
  unfold keygen.Party.handed_loop0_loop0
  refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec U32)) => s.val.val.length = n ∧
    ∀ u < n, Is s.val.val[u]! (if u < k then f u + c * (g u + h u) else f u)) _ _ _ _ (by simp)
    ⟨by simpa using hs.length, fun u hu => by simpa using range_get hs hu⟩ ?_ ?_
  · rintro u it it' s hu e ⟨g1, g2⟩
    simp only [keygen.Party.handed_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index,
      alloc.vec.Vec.index_slice_index, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    have old := g2 u.val (by omega)
    rw [if_neg (lt_irrefl _)] at old
    step with vec_get s.val u (by omega) as ⟨a, ha⟩
    step with vec_get points u (by omega) as ⟨b, hb⟩
    step with vec_get masks u (by omega) as ⟨d, hd⟩
    step with add_is (show Is b (g u.val) by rw [hb, hg]; exact hp.getD (by omega)) (hd ▸ range_get hm (i := u.val) (by omega)) as ⟨a1, k1⟩
    step with mul_is hw k1 as ⟨a2, k2⟩
    step with add_is (ha ▸ old) k2 as ⟨a3, k3⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, g1], fun t ht => ?_⟩
    dsimp only
    rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega)]
    by_cases k : t = u.val
    · rw [if_pos k, if_pos (by omega), k]; exact k3
    · rw [if_neg k, if_congr (show t < u.val + 1 ↔ t < u.val by omega) rfl rfl]; exact g2 t ht
  · rintro it it' s e ⟨g1, g2⟩
    simp only [keygen.Party.handed_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_range g1 fun v hv => by simpa only [if_pos (show v < len.val by omega)] using g2 v hv⟩
omit X in
theorem sigma_rows {f : ℕ → Fq} (n : Usize) (hn : n.val = w.c.N) (shares : zeroize.Zeroizing (alloc.vec.Vec U32))
    (hs : Holds shares.val.val ((List.range w.c.handed).map f)) (o) (ho : o.val = []) : keygen.Party.handed_loop1 ⟨0#usize, n⟩ shares o ⦃ r =>
      BySlot r.val fun (a : Fin w.c.N) p c => f (5 * 256 + (a.val * 256 + p.val) * 11 + c.val) ⦄ := by
  have := Wide.max
  have b := w.bounds
  have sl : shares.val.val.length = 1280 + w.c.N * 256 * 11 := by simpa [Committee.handed] using hs.length
  have n1 : key.N1.val = 1280 := by simp [key.N1]
  have sv : keygen.SIGMA_VALUES ⦃ r => r.val = 2816 ⦄ := by
    unfold keygen.SIGMA_VALUES
    step as ⟨r, hr⟩
    omega
  unfold keygen.Party.handed_loop1
  refine spec_mono (push_loop _ (fun a (v : alloc.vec.Vec _) =>
    HoldsF v.val (ofFn fun p : Fin 256 => elem fun c => f (5 * 256 + (a * 256 + p.val) * 11 + c.val))) _ o ho ?_ ?_)
    fun r h => forall₂_finRange.2 ⟨h.1.trans hn, fun i => h.2 i (i.2.trans_eq hn.symm)⟩
  · intro a it it' o ha e g
    simp only [keygen.Party.handed_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with sv as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e4 : i3.val = 1280 + a.val * 2816 := by rw [e3, e2, e1, n1]
    step as ⟨s, s1, _⟩
    step with elements_spec s 256#usize (s1 ▸ holds_drop hs i3.val (by unfold Committee.handed; omega))
      (by unfold Committee.handed; simp; omega) (by simp) as ⟨u, hu⟩
    step as ⟨o', ho'⟩
    refine ⟨u, o', ?_, ho', rfl⟩
    refine (congrArg (fun f : Fin 256 → F11 => HoldsF u.val (ofFn f)) (funext fun p => congrArg elem (funext fun c => congrArg f ?_))).mp hu
    show i3.val + (p.val * 11 + c.val) = _
    omega
  · intro it it' o e
    simp [keygen.Party.handed_loop1.body, e]
/-- The holder's points of helper a's masks, and the text of that helper's MAC. -/
def maskFrom (O : Oracles) (w : Member) (y : Party w.c) (i : Fin w.c.N) (a : ℕ) (m : List Fq) : ℕ → Fq :=
  Deal.maskTaken (Deal.maskSeeds w.c.N w.c.T a) (fun _ => y.stream O w a w.me) i m
def Piece.Tagged (O : Oracles) (w : Member) (y : Party w.c) (head κ : Bytes) (a : ℕ) (p : Piece) : Prop :=
  p.2.2 = y.mac O w a w.me 3 κ (head ++ three p.1 ++ three p.2.1)
omit [Wide] X in
theorem receive_some {i : Fin w.c.N} {b} {z : Party.Handed w.c i} (h : read (Party.Handed.bytes (i := i)) b = some z) {P : Prop}
    (hP : P ↔ ∀ a : Fin w.c.M, ofFn (z.tag a) = y.mac O w a w.me 3 (ofFn (w.kidOf O (ofFn z.dg) z.rho z.t))
      (keyImage z.rho z.t ++ ofFn z.rho ++ three (ofFn z.t) ++ three (z.v a) ++ three (z.m a))) (hx : expand z.rho ≠ none) :
    y.receive O w i b = if P then .ok ([], { y with
      phase := .done
      rho := z.rho
      t := z.t
      kid := w.kidOf O (ofFn z.dg) z.rho z.t
      kept := Deal.holderShare (fun a v => (z.v a).getD v 0) fun a => maskFrom O w y i a (z.m a) }) else .error .Echo := by
  unfold Party.receive
  rw [h]
  by_cases c : P
  · rw [if_pos c]; exact (if_neg hx).trans (if_pos (hP.1 c))
  · rw [if_neg c]; exact (if_neg hx).trans (if_neg fun q => c (hP.2 q))
variable (hX : Draws X O)
include hX
theorem hand_part_spec {τ rest} (i : Fin w.c.N) (hs : Unmoved O w x) (hm : ¬ w.me < w.c.M) (hi : i.val = w.me - w.c.M) (hl : Linked w y x)
    (a : Usize) (ha : a.val < w.c.M) (r : wire.Reader) (hr : At r rest) (rho) (t : Slice U32) (kid) (im : Slice U8) (ht : Holds t.val τ)
    (tl : τ.length = 1536) (il : im.val.length = 17886) : x.hand_part r a (rho, t, kid, im) ⦃ z r' => GyreHelped.Reads (fun u (p : Piece) => Holds u.1.val p.1 ∧
      Holds u.2.1.val ((List.range w.c.handed).map (maskFrom O w y i a.val p.2.1)) ∧
      (u.2.2 = true ↔ p.Tagged O w y (bytes im.val ++ bytes rho.val ++ three τ) (bytes kid.val) a.val)) (Piece.Due w.c i a.val) Piece.enc rest z r' ⦄ := by
  have := Wide.max
  have b := w.bounds
  have sz := hs.sizes
  have hd := handed_lt w
  have me := hs.me
  obtain ⟨l, el, hl⟩ := hl
  have l1 := cells_len hl.1
  have l2 := cells_len hl.2
  have sh : w.c.shared = false := Bool.eq_false_iff.2 fun c => by
    have := b.2.2.2.2.2.2.2.2.2.2.2.2 c
    have m := w.mem
    simp only [Committee.parties, c, if_true] at m
    omega
  have ne : a.val ≠ w.me := by omega
  have tail (seeded : Bool) (n : Usize) (hn : n.val = if i ∈ Deal.maskSeeds w.c.N w.c.T a.val then 0 else w.c.handed)
      (hsd : seeded = true ↔ i ∈ Deal.maskSeeds w.c.N w.c.T a.val) (len : Usize) (hlen : len.val = w.c.handed)
      (v : alloc.vec.Vec U32) (v' rest') (r2) (hv : Holds v.val v') (vl : v'.length = w.c.handed) (e : rest = wire v' ++ rest') (h2 : At r2 rest') :
      (do
        let (r3, r4) ← wire.Reader.values r2 n
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | .Continue val1 =>
          let (r5, r6) ← wire.Reader.short r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | .Continue val2 =>
            let key1 ← l.lasting.index_usize a
            let body ← keygen.hand_body im rho t v.deref val1.deref
            let a3 ← keygen.seal_mac key1 x.run (a, x.me) keygen.HAND_STAGE kid body.deref
            let holds ← wire.same val2.to_slice a3.to_slice
            let r8 ← keygen.Party.masks_from x a seeded val1 len
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | .Continue val4 => ok (core.result.Result.Ok (v, val4, holds), r6)
            | .Break res =>
              let r9 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) res
              ok (r9, r6)
          | .Break res =>
            let r7 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) res
            ok (r7, r6)
        | .Break res =>
          let r5 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) res
          ok (r5, r4)) ⦃ z r' => GyreHelped.Reads (fun (u : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) (p : Piece) => Holds u.1.val p.1 ∧
      Holds u.2.1.val ((List.range w.c.handed).map (maskFrom O w y i a.val p.2.1)) ∧
      (u.2.2 = true ↔ p.Tagged O w y (bytes im.val ++ bytes rho.val ++ three τ) (bytes kid.val) a.val)) (Piece.Due w.c i a.val) Piece.enc rest z r' ⦄ := by
    have sv : Small v' := by unfold GyreHelped.Small; omega
    have nl : n.val ≤ w.c.handed := by split_ifs at hn <;> omega
    step with values_spec r2 n h2 (by omega) as ⟨r3, r4, g⟩
    cases r3 with
    | Err e' =>
      simp only [branch_Err, bind_tc_ok, residual_Err]
      refine (spec_ok _).2 ⟨g.1, fun p rs hp q => ?_⟩
      rw [e, Piece.enc, List.append_assoc, List.append_assoc] at q
      exact g.2 p.2.1 _ (hp.2.1.trans hn.symm) (wire_append_inj sv hp.short.1 q).2
    | Ok m =>
    obtain ⟨m', rest2, hm', ml, e2, h4⟩ := g
    simp only [branch_Ok, bind_tc_ok]
    step with short_spec r4 h4 as ⟨r5, r6, g⟩
    cases r5 with
    | Err e' =>
      simp only [branch_Err, bind_tc_ok, residual_Err]
      refine (spec_ok _).2 ⟨g.1, fun p rs hp q => ?_⟩
      rw [e, e2, Piece.enc, List.append_assoc, List.append_assoc] at q
      exact g.2 p.2.2 _ hp.2.2 (wire_append_inj (by unfold GyreHelped.Small; omega) hp.short.2.1 (wire_append_inj sv hp.short.1 q).2).2
    | Ok mac =>
    obtain ⟨mac', rest3, hmac, macl, e3, h6⟩ := g
    simp only [branch_Ok, bind_tc_ok]
    step with vec_get l.lasting a (by omega) as ⟨k, hk⟩
    step with hand_body_spec im rho t v.deref m.deref il ht (by rwa [deref_val]) (by rwa [deref_val]) ⟨by omega, by omega, by omega⟩ as ⟨body, f2, f3⟩
    step with seal_mac_spec hX k x.run a x.me _ kid body.deref (by omega) (by omega) (by rwa [deref_val]) as ⟨ex, f4⟩
    step with same_spec as ⟨holds, f5⟩
    have mk : x.masks_from a seeded m len ⦃ z => ∃ u, z = .Ok u ∧ Holds u.val ((List.range w.c.handed).map (maskFrom O w y i a.val m')) ⦄ := by
      unfold keygen.Party.masks_from
      simp only [links_eq el, branch_Ok, bind_tc_ok, alloc.vec.Vec.index_slice_index, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
      step with vec_get l.run a (by omega) as ⟨k', hk'⟩
      have kv : formStream O (bytes k'.val) (bytes x.run.val) a.val x.me.val = y.stream O w a.val w.me := by
        rw [hk', cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl.2 (by omega), hs.run, me, Party.stream, if_neg ne]
      split
      · step with Forms.stream_spec hX k' x.run a x.me (by omega) (by omega) .Mask 0 as ⟨s, hs'⟩
        step with Yields.draws hs' len (by omega) as ⟨u, _, hu, _⟩
        refine ⟨u, rfl, ?_⟩
        rw [kv, hlen] at hu
        refine (congrArg (Holds _) (List.map_congr_left fun c _ => ?_)).mp hu
        rw [maskFrom, Deal.maskTaken, if_pos (hsd.1 ‹_›)]; rfl
      · have ns : i ∉ Deal.maskSeeds w.c.N w.c.T a.val := fun c => ‹¬ _› (hsd.2 c)
        rw [if_neg ns] at hn
        step with Forms.pad_spec hX k' x.run a x.me (by omega) (by omega) .MaskPad 0 _ false (show Holds _ _ from hm') as ⟨s, hs'⟩
        refine ⟨_, rfl, ?_⟩
        rw [kv] at hs'
        refine (congrArg (Holds _) (List.ext_getElem (by simp; omega) fun u h1 h2 => ?_)).mp hs'
        simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx, maskFrom, Deal.maskTaken, if_neg ns, formUse, Bool.false_eq_true, if_false]
        rw [List.getD_eq_getElem]
    step with mk as ⟨u, z, ez, hu⟩
    simp only [ez, branch_Ok, bind_tc_ok]
    refine (spec_ok _).2 ⟨(v', m', mac'), rest3, ⟨hv, hu, ?_⟩, ⟨vl, ml.trans hn, macl⟩, by rw [e, e2, e3]; simp [Piece.enc], h6⟩
    rw [f5, to_slice_val, to_slice_val, ← bytes_inj, hmac, f4, deref_val, f2, hk,
      cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl.1 (by omega), hs.run, me]
    simp only [Piece.Tagged, Party.mac, if_neg ne, keygen.HAND_STAGE]
    rfl
  unfold keygen.Party.hand_part
  simp only [Std.uncurry_apply_pair]
  step with handed_spec hs.shape as ⟨len, hlen⟩
  step with holder_of_spec hs.shape x.me (.inr (by omega)) (by omega) as ⟨j, j1, j2⟩
  have ji : j.val = i.val := by simp only [Committee.holder, sh, Bool.false_eq_true, if_false] at j2; omega
  step with values_spec r len hr (by omega) as ⟨r1, r2, g⟩
  cases r1 with
  | Err e' =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    refine (spec_ok _).2 ⟨g.1, fun p rs hp q => ?_⟩
    rw [Piece.enc, List.append_assoc, List.append_assoc] at q
    exact g.2 p.1 _ (hp.1.trans hlen.symm) q
  | Ok v =>
  obtain ⟨v', rest', hv, vl, e, h2⟩ := g
  simp only [branch_Ok, bind_tc_ok, links_eq el, alloc.vec.Vec.index_slice_index, Std.lift]
  step with Forms.mask_seeds_spec x.committee.holders x.committee.threshold a (by omega) (by omega) (by omega) (by omega) as ⟨seeds, hsd⟩
  replace hsd : nats seeds.val = (cycle w.c.N a.val w.c.T).map (·.val) := by
    rw [hsd, Forms.cycle_eq (by omega), Forms.cycle_eq (by omega), List.map_map, List.map_map, sz.2.1]
    exact List.map_congr_left fun t _ => by simp only [Function.comp, sz.1]
  step with Forms.is_seeded_spec seeds.deref (by rwa [deref_val]) i j ji as ⟨sd, hsd'⟩
  replace hsd' : sd = true ↔ i ∈ Deal.maskSeeds w.c.N w.c.T a.val := hsd'.trans (Forms.mem_cycle b.2.1 i)
  split
  · exact tail true 0#usize (by rw [if_pos (hsd'.1 ‹_›)]; rfl) (iff_of_true rfl (hsd'.1 ‹_›)) len hlen v v' rest' r2 hv (vl.trans hlen) e h2
  · have ns : i ∉ Deal.maskSeeds w.c.N w.c.T a.val := fun c => ‹¬ _› (hsd'.2 c)
    exact tail false len (by rw [if_neg ns, hlen]) (iff_of_false (by simp) ns) len hlen v v' rest' r2 hv (vl.trans hlen) e h2
/-- The loop over the helpers' parts. -/
theorem handed_loop {τ b₀} (i : Fin w.c.N) (hs : Unmoved O w x) (hm : ¬ w.me < w.c.M) (hi : i.val = w.me - w.c.M) (hl : Linked w y x)
    (len : Usize) (hlen : len.val = w.c.handed) (r : wire.Reader) (hr : At r b₀) (rho) (t : alloc.vec.Vec U32) (kid) (im : alloc.vec.Vec U8)
    (ht : Holds t.val τ) (tl : τ.length = 1536) (il : im.val.length = 17886) (shares : zeroize.Zeroizing (alloc.vec.Vec U32)) (h0 : Holds shares.val.val ((List.range w.c.handed).map fun _ => 0)) :
    keygen.Party.handed_loop0 ⟨0#usize, x.committee.helpers⟩ x.committee.holders x.committee.threshold x.committee.helpers x.committee.corrupt
      x.committee.lanes x.committee.level x.committee.shared x.geo x.me x.task x.run x.seed x.step x.linking x.links x.values x.dealt x.circuit
      x.products x.dg x.s x.rho_points x.sealed x.opened x.form_coin x.products_nonce x.products_task x.rho x.t x.sigma x.public x.kid
      x.holder_key x.helper_key len r rho t kid im shares true true .Malformed ⦃ g s n sh fine going why => g = x.geo ∧ why = .Malformed ∧
        if going then ∃ xs rest, (∀ a < w.c.M, Piece.Due w.c i a (xs a)) ∧ b₀ = pieces w.c.M xs ++ rest ∧ At ⟨s, n⟩ rest ∧
          Holds sh.val.val ((List.range w.c.handed).map (Deal.holderShare (fun (a : Fin w.c.M) v => (xs a).1.getD v 0)
            fun a => maskFrom O w y i a (xs a).2.1)) ∧
          (fine = true ↔ ∀ a < w.c.M, (xs a).Tagged O w y (bytes im.val ++ bytes rho.val ++ three τ) (bytes kid.val) a)
        else ∀ ys rest, (∀ a < w.c.M, Piece.Due w.c i a (ys a)) → b₀ ≠ pieces w.c.M ys ++ rest ⦄ := by
  have sz := hs.sizes
  have b := w.bounds
  have lanes := hs.geo.toLanes
  have l0 : x.geo.to_lanes.val.length = 1 := by simpa using lanes.length
  have row := lanes.ofFn_get (0 : Fin 1)
  have rl : x.geo.to_lanes.val[0]!.val.length = w.c.M := row.len
  let wt (a : ℕ) : Fq := if h : a < w.c.M then helperWeight univ (⟨a, h⟩ : Fin w.c.M) 0 else 0
  unfold keygen.Party.handed_loop0
  refine index_loop _ (fun k (s : wire.Reader × zeroize.Zeroizing (alloc.vec.Vec U32) × Bool × Bool × Abort) => s.2.2.2.2 = .Malformed ∧
    if s.2.2.2.1 then ∃ xs rest, (∀ a < k, Piece.Due w.c i a (xs a)) ∧ b₀ = pieces k xs ++ rest ∧ At s.1 rest ∧
      Holds s.2.1.val.val ((List.range w.c.handed).map fun v => ∑ a ∈ range k, wt a * ((xs a).1.getD v 0 + maskFrom O w y i a (xs a).2.1 v)) ∧
      (s.2.2.1 = true ↔ ∀ a < k, (xs a).Tagged O w y (bytes im.val ++ bytes rho.val ++ three τ) (bytes kid.val) a)
    else ∀ ys rest, (∀ a < w.c.M, Piece.Due w.c i a (ys a)) → b₀ ≠ pieces w.c.M ys ++ rest) _ _ _ _ (by simp)
    ⟨rfl, (if_pos rfl).mpr ⟨fun _ => ([], [], []), b₀, by simp, rfl, hr, h0, by simp⟩⟩ ?_ ?_
  · rintro a it it' ⟨u, sh, fine, going, why⟩ ha e ⟨g0, g⟩
    dsimp only at g0 g
    have aM : a.val < w.c.M := ha.trans_eq sz.2.2.1
    simp only [keygen.Party.handed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    cases going with
    | false => exact (spec_ok _).2 ⟨_, rfl, g0, g⟩
    | true =>
    obtain ⟨xs, rest, g1, g2, g3, g4, g5⟩ := (if_pos rfl).mp g
    rw [if_pos rfl]
    refine WP.spec_bind (hand_part_spec hX i hs hm hi hl a aM u g3 rho t.deref kid im.deref (by rwa [deref_val]) tl (by rwa [deref_val])) ?_
    rw [deref_val]
    rintro ⟨z, u'⟩ h
    cases z with
    | Err e' =>
      refine (spec_ok _).2 ⟨_, rfl, h.1, (if_neg Bool.false_ne_true).mpr fun ys rs hy q => ?_⟩
      obtain ⟨more, em⟩ := pieces_prefix ys (show a.val + 1 ≤ w.c.M by omega)
      rw [g2, em, pieces_succ, List.append_assoc, List.append_assoc] at q
      exact h.2 _ _ (hy a aM) (pieces_inj _ _ _ (fun j hj => (g1 j hj).short) (fun j hj => (hy j (by omega)).short) q).2
    | Ok z =>
    obtain ⟨points, masks, holds⟩ := z
    obtain ⟨p, rest', ⟨k1, k2, k3⟩, k4, k5, k6⟩ := h
    dsimp only at k1 k2 k3
    simp only [Std.uncurry_apply_pair]
    have ok2 : (if fine = true then ok holds else ok false : Result Bool) ⦃ c => c = true ↔ fine = true ∧ holds = true ⦄ := by
      cases fine <;> simp
    step with ok2 as ⟨c, hc⟩
    step with vec_get x.geo.to_lanes 0#usize (by simp [l0]) as ⟨v, hv⟩
    step with vec_get v a (by rw [hv]; exact aM.trans_eq rl.symm) as ⟨wgt, hw⟩
    have iw : Is wgt (wt a.val) := by
      have := row.ofFn_get ⟨a.val, aM⟩
      simp only [wt, dif_pos aM]
      rw [hw, hv]
      simpa [lanePt] using this
    step with add_part len hlen sh points masks wgt g4 k1 k4.1 (fun _ => rfl) k2 iw as ⟨sh', hsh⟩
    simp only [wipe32, bind_tc_ok]
    have up (j) (hj : j < a.val) : Function.update xs a.val p j = xs j := Function.update_of_ne (by omega) _ _
    refine (spec_ok _).2 ⟨_, rfl, g0, (if_pos rfl).mpr ⟨Function.update xs a.val p, rest', fun j hj => ?_, ?_, k6, ?_, ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [up j c]; exact g1 j c
      · rw [Function.update_self]; exact k4
    · rw [pieces_succ, pieces_congr up, Function.update_self, g2, k5, List.append_assoc]
    · refine (congrArg (Holds _) (List.map_congr_left fun v _ => ?_)).mp hsh
      rw [sum_range_succ, Function.update_self]
      exact congrArg (· + _) (sum_congr rfl fun j hj => by rw [up j (mem_range.1 hj)])
    · show c = true ↔ _
      rw [hc, g5, k3, Nat.forall_lt_succ_right, Function.update_self]
      exact and_congr_left' (forall₂_congr fun j hj => by rw [up j hj])
  · rintro it it' ⟨u, sh, fine, going, why⟩ e ⟨g0, g⟩
    simp only [keygen.Party.handed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, g0, ?_⟩
    cases going with
    | false => exact g
    | true =>
      obtain ⟨xs, rest, g1, g2, g3, g4, g5⟩ := (if_pos rfl).mp g
      rw [sz.2.2.1] at g1 g2 g4 g5
      refine (if_pos rfl).mpr ⟨xs, rest, g1, g2, g3, (congrArg (Holds _) (List.map_congr_left fun v _ => ?_)).mp g4, g5⟩
      rw [Deal.holderShare, ← Fin.sum_univ_eq_sum_range (fun a => wt a * ((xs a).1.getD v 0 + maskFrom O w y i a (xs a).2.1 v))]
      exact sum_congr rfl fun a _ => by simp only [wt, dif_pos a.2]
variable (hL : Levels)
include hL
theorem party_handed_spec (i : Fin w.c.N) (b : Slice U8) (hs : Unmoved O w x) (hm : ¬ w.me < w.c.M) (hi : i.val = w.me - w.c.M)
    (hl : Linked w y x) (hv : Drawn O w x) (hk : x.helper_key = none) (hb : Small b.val) :
    x.handed b ⦃ r x' => Gives (fun _ z => z.1 = [] ∧ z.2.phase = .done ∧ Keys O w z.2 x') r (y.receive O w i (bytes b.val)) ⦄ := by
  have := Wide.max
  have bd := w.bounds
  have sz := hs.sizes
  have hd := handed_lt w
  have n1 : key.N1.val = 1280 := by simp [key.N1]
  have n2 : key.N2.val = 1536 := by simp [key.N2]
  have bad (h : ∀ z : Party.Handed w.c i, z.bytes ≠ bytes b.val) (h' : ∀ (ρ : Rho) (τ : Vec 6 Fq) (d : Dig) rest,
      bytes b.val = ofFn ρ ++ (wire (ofFn τ) ++ (ofFn d ++ rest)) → expand ρ ≠ none) : y.receive O w i (bytes b.val) = .error .Malformed := by
    rw [Party.receive, read_none h]
    exact congrArg _ (if_neg fun ⟨ρ, τ, d, rest, e, n⟩ => h' ρ τ d rest e n)
  unfold keygen.Party.handed
  step with handed_spec hs.shape as ⟨len, hlen⟩
  step as ⟨r, hr⟩
  step with short_spec r hr as ⟨r1, r2, g⟩
  cases r1 with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [bad (fun z q => g.2 _ _ List.length_ofFn (q.symm.trans (handed_bytes z))) fun _ _ _ _ q => (g.2 _ _ List.length_ofFn q).elim]
    exact (spec_ok _).2 g.1
  | Ok rho =>
  obtain ⟨ρ, rest1, hρ, ρl, e1, h2⟩ := g
  obtain ⟨ρ, rfl⟩ := as_ofFn ρl
  simp only [branch_Ok, bind_tc_ok]
  step with values_spec r2 key.N2 h2 (by omega) as ⟨r3, r4, g⟩
  cases r3 with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [bad (fun z q => g.2 _ _ (List.length_ofFn.trans n2.symm) (List.append_inj (e1.symm.trans (q.symm.trans (handed_bytes z))) (by simp)).2)
      fun _ _ _ _ q => (g.2 _ _ (List.length_ofFn.trans n2.symm) (List.append_inj (e1.symm.trans q) (by simp)).2).elim]
    exact (spec_ok _).2 g.1
  | Ok t =>
  obtain ⟨τ, rest2, hτ, τl, e2, h4⟩ := g
  obtain ⟨τ, rfl⟩ := as_ofFn (n := 6 * 256) (τl.trans n2)
  have two (z : Party.Handed w.c i) (q : z.bytes = bytes b.val) : rest2 = ofFn z.dg ++ pieces w.c.M (pieceOf z) :=
    (wire_append_inj (small_t _) (small_t _) (e2.symm.trans (List.append_inj (e1.symm.trans (q.symm.trans (handed_bytes z))) (by simp)).2)).2
  simp only [branch_Ok, bind_tc_ok]
  step with digest_spec r4 h4 as ⟨r5, r6, g⟩
  cases r5 with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [bad (fun z q => g.2 _ _ List.length_ofFn (two z q)) fun _ _ _ _ q => (g.2 _ _ List.length_ofFn
      (wire_append_inj (small_t _) (small_t _) (e2.symm.trans (List.append_inj (e1.symm.trans q) (by simp)).2)).2).elim]
    exact (spec_ok _).2 g.1
  | Ok dg =>
  obtain ⟨κ, rest3, hκ, κl, e3, h6⟩ := g
  obtain ⟨κ, rfl⟩ := as_ofFn κl
  have same (ρ' : Rho) {l} (q : bytes b.val = ofFn ρ' ++ l) : ρ' = ρ := List.ofFn_injective (List.append_inj (q.symm.trans e1) (by simp)).1
  simp only [branch_Ok, bind_tc_ok]
  step with public_of_spec (ρ := ρ) (τ := τ) (κ := fun _ => 0) hs.shape rho t.deref (Array.repeat 64#usize 0#u8) hρ (by rw [deref_val]; exact hτ)
    (by simp [Std.Array.repeat, bytes]; rfl) as ⟨o₀, ho₀⟩
  cases o₀ with
  | Err e' =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    have : y.receive O w i (bytes b.val) = .error .Rule := by
      unfold Party.receive
      cases rd : read (Party.Handed.bytes (i := i)) (bytes b.val) with
      | none => exact congrArg _ (if_pos ⟨ρ, τ, κ, rest3, by rw [e1, e2, e3]; rfl, ho₀.2⟩)
      | some z => exact if_pos (by rw [same z.rho ((read_some rd).symm.trans (handed_bytes z))]; exact ho₀.2)
    rw [this]
    exact (spec_ok _).2 ho₀.1
  | Ok p₀ =>
  have bad (h : ∀ z : Party.Handed w.c i, z.bytes ≠ bytes b.val) := bad h fun ρ' _ _ _ q => same ρ' q ▸ ho₀.1
  have pk := ho₀.2.pk
  simp only [branch_Ok, bind_tc_ok, Std.lift]
  refine WP.spec_bind (committee_bytes hs.shape) fun cb hcb => ?_
  have cl : cb.val.length = 25 := by rw [← bytes_length, hcb]; simp [Committee.bytes]
  have pl : p₀.pk.val.length = 1952 := by rw [← bytes_length, pk]; exact (decode_of _ _).1
  refine WP.spec_bind (hX.digest _ _ ⟨(named "kid" rfl (by simp)).1, by simp [GyreHelped.Small, Array.make, cl, pl]⟩) fun kid hkid => ?_
  rw [(named "kid" rfl (by simp)).2] at hkid
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, deref_val, hcb, pk, hκ, hs.run] at hkid
  replace hkid : bytes kid.val = ofFn (w.kidOf O (ofFn κ) ρ τ) := hkid
  refine WP.spec_bind (image_spec ho₀.2) fun im him => ?_
  replace him : bytes im.val = keyImage ρ τ := him
  step as ⟨v, v1, _⟩
  step as ⟨shares, hsh⟩
  step with handed_loop hX i hs hm hi hl len hlen r6 h6 rho t kid im hτ List.length_ofFn (by rw [← bytes_length, him, keyImage_length]) shares
    (by rw [hsh, v1, hlen]; exact holds_range (by simp) fun u hu => by rw [getElem!_pos _ _ (by simpa using hu), List.getElem_replicate]; rfl)
    as ⟨g, s, n, sh, fine, going, why, eg, ew, h⟩
  subst eg ew
  cases going with
  | false =>
    rw [if_neg Bool.false_ne_true, bad fun z q => (if_neg Bool.false_ne_true).mp h (pieceOf z) [] (pieceOf_due z)
      ((List.append_inj (e3.symm.trans (two z q)) (by simp)).2.trans (List.append_nil _).symm)]
    exact (spec_ok _).2 rfl
  | true =>
  obtain ⟨xs, rest, g1, g2, g3, g4, g5⟩ := (if_pos rfl).mp h
  choose tag htag using fun a : Fin w.c.M => as_ofFn (g1 a a.2).2.2
  let z : Party.Handed w.c i := ⟨ρ, τ, κ, fun a => (xs a).1, fun a => (xs a).2.1, tag, fun a => ⟨(g1 a a.2).1, (g1 a a.2).2.1⟩⟩
  have ez : bytes b.val = z.bytes ++ rest := by
    rw [handed_bytes, e1, e2, e3, g2, pieces_congr (ys := pieceOf z) fun a ha => by rw [pieceOf, dif_pos ha, htag]]
    simp only [id, List.append_assoc, z]
  rw [if_pos rfl]
  step with end_spec _ g3 as ⟨e, he⟩
  by_cases c : rest = []
  swap
  · simp only [he, if_neg c, branch_Err, bind_tc_ok, residual_Err]
    rw [bad fun z' q => c (handed_inj z z' (q.trans ez)).2]
    exact (spec_ok _).2 rfl
  rw [c, List.append_nil] at ez
  simp only [he, if_pos c, branch_Ok, bind_tc_ok]
  have rd : read (Party.Handed.bytes (i := i)) (bytes b.val) = some z := by
    rw [ez, read_enc fun z' q => (handed_inj z z' (q.trans (List.append_nil _).symm)).1]
  have tags : fine = true ↔ ∀ a : Fin w.c.M, ofFn (z.tag a) = y.mac O w a w.me 3 (ofFn (w.kidOf O (ofFn z.dg) z.rho z.t))
      (keyImage z.rho z.t ++ ofFn z.rho ++ three (ofFn z.t) ++ three (z.v a) ++ three (z.m a)) := by
    rw [g5, hρ, hkid, him, Fin.forall_iff]
    exact forall₂_congr fun a ha => by rw [show ofFn (z.tag ⟨a, ha⟩) = _ from htag ⟨a, ha⟩]; rfl
  obtain ⟨y', hy⟩ : ∃ y' : Party w.c, { y with
      phase := .done
      rho := ρ
      t := τ
      kid := w.kidOf O (ofFn κ) ρ τ
      kept := Deal.holderShare (fun (a : Fin w.c.M) v => (xs a).1.getD v 0) fun a => maskFrom O w y i a (xs a).2.1 } = y' := ⟨_, rfl⟩
  by_cases f : fine = true
  swap
  · rw [if_neg f, receive_some rd tags ho₀.1, if_neg f]
    exact (spec_ok _).2 rfl
  rw [if_pos f, receive_some rd tags ho₀.1, if_pos f, show ({ y with phase := .done, rho := _, t := _, kid := _, kept := _ } : Party w.c) = y' from hy]
  step with public_of_spec (ρ := z.rho) (τ := z.t) (κ := w.kidOf O (ofFn κ) ρ τ) hs.shape rho t.deref kid hρ (by rw [deref_val]; exact hτ) hkid as ⟨o, ho⟩
  cases o with
  | Err e' => exact absurd ho.2 ho₀.1
  | Ok p =>
  simp only [branch_Ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with sigma_rows _ sz.1 sh g4 _ (with_capacity_val _) as ⟨σ, hσ⟩
  have shl : sh.val.val.length = 1280 + w.c.N * 256 * 11 := by rw [g4.length, List.length_map, List.length_range]; rfl
  step as ⟨s2, s3, _⟩
  step with to_vec32 as ⟨s1, s4⟩
  have hh : w.c.IsHolder w.me := .inr (by omega)
  have hp : IsPublic p (y'.setting w) := hy ▸ ho.2
  step with make_holder_key_spec (y := y') p s1 σ hs hh (hy ▸ hl.lasts) hv hp (by
    subst hy
    have := g4.slice 0 1280
    rw [List.drop_zero, List.drop_zero, ← List.map_take, List.take_range, Nat.min_eq_left (by unfold Committee.handed; omega), ← ofFn_range] at this
    rw [s4, show s2.val = sh.val.val.take 1280 by rw [s3, ← n1]; simp [List.slice]]
    exact this) (hy ▸ hσ) as ⟨k, o, eo, i', hi', hk'⟩
  simp only [eo, branch_Ok, bind_tc_ok]
  refine (spec_ok _).2 ⟨rfl, hy ▸ rfl, ⟨trivial, hp⟩, ⟨hh, i', hi', hk'⟩, ?_⟩
  show Out _ _ x.helper_key
  rw [hk]
  exact hm
end Refine.GyreHelpedBatch
