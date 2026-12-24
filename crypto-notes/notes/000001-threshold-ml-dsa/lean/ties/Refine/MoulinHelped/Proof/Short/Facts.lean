import Refine.MoulinHelped.Proof.Short.Values
open Common Refine.Moulin Shared.Gauss MoulinMajority MoulinHelped
/-! # The public values that the contexts of the pads read -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
open Refine.Helped.Sign (chosen)
variable {G : Setup} {role : Role} {b : deposit.Ready} {H0 : Here G} {keep o : OutputShares} {p : ReadyBatch} {pub : ℕ → ℕ → Fq}
  {ts l : List ℕ} {w : Vals} {pick : ℕ → Option Pick} {s : short.Short} {n : ℕ}

theorem write_p (hw : Usize.max = 2 ^ 64 - 1) {v : Slice U64} {z : Vals} (h : Tags.Holds fpLaws v.val n fun i => (z i).1) (hn : n ≤ 2 ^ 20) :
    pack.write_values field.Fp.Insts.Moulin_coreFieldScalar v ⦃ r => bytes r.val = MoulinHelped.pack [(false, n)] z ∧ r.val.length ≤ 6 * n + 1 ⦄ :=
  spec_mono (Side.write_spec (h := false) side_p (z := z) ((holds_in (b := false) (L := fpLaws)).1 h) (by omega)) fun r e => ⟨e, by
    have := (Bits.packs_iff.1 ⟨_, e⟩).1
    simp only [bytes_length, Bits.size_one, width, Bool.false_eq_true, if_false] at this; omega⟩
theorem write_q (hw : Usize.max = 2 ^ 64 - 1) {v : Slice U32} {z : Vals} (h : Tags.Holds fqLaws v.val n fun i => (z i).2) (hn : n ≤ 2 ^ 20) :
    pack.write_values field.Fq.Insts.Moulin_coreFieldScalar v ⦃ r => bytes r.val = MoulinHelped.pack [(true, n)] z ∧ r.val.length ≤ 6 * n + 1 ⦄ :=
  spec_mono (Side.write_spec (h := true) side_q (z := z) ((holds_in (b := true) (L := fqLaws)).1 h) (by omega)) fun r e => ⟨e, by
    have := (Bits.packs_iff.1 ⟨_, e⟩).1
    simp only [bytes_length, Bits.size_one, width, if_true] at this; omega⟩
theorem more (hw : Usize.max = 2 ^ 64 - 1) {a c : alloc.vec.Vec U8} {u v : Bytes} {x y : ℕ} (ha : bytes a.val = u ∧ a.val.length ≤ x)
    (hc : bytes c.val = v ∧ c.val.length ≤ y) (h : x + y ≤ 2 ^ 30) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 a c.deref ⦃ r => bytes r.val = u ++ v ∧ r.val.length ≤ x + y ⦄ :=
  spec_mono (extend_spec' _ (fun _ => rfl) a c.deref (by rw [deref_val]; omega)) fun r e => by
    rw [e, deref_val, bytes_append, ha.1, hc.1, List.length_append]; exact ⟨rfl, by omega⟩
/-- What the context of round 2 reads of attempt τ, which stands at place i of the opened w and has the challenge c. -/
def noteOf (w : Vals) (i τ : ℕ) (c : Chal) : Bytes := le 1 τ ++ (List.ofFn fun e => .ofNat 256 (c e % 3).toNat) ++
  MoulinHelped.pack [(false, 128)] (ofP fun n => (nth (times c (conj c)) n : ℤ)) ++ MoulinHelped.pack [(true, 1536)] (skip (0, 1536 * i) w)
theorem challenge_loop (k : moulin_core.pick.Pick) {c : Fin 256 → ℤ} (hc : IntsAre k.c.val c) (h1 : ∀ k, |c k| ≤ 1) (v : alloc.vec.Vec U8) (n : Usize)
    (hn : n.val = 256) (hv : v.val.length + 256 ≤ Usize.max) : short.picked_loop0 ⟨0#usize, n⟩ k v ⦃ r => r.1 = k ∧
      bytes r.2.val = bytes v.val ++ (List.ofFn fun e => .ofNat 256 (c e % 3).toNat) ∧ r.2.val.length ≤ v.val.length + 256 ⦄ := by
  unfold short.picked_loop0
  refine Rust.range_loop _ 256 (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes v.val ++
    (List.ofFn fun e => (.ofNat 256 (c e % 3).toNat : Fin 256)).take k ∧ r.val.length = v.val.length + k) _ _ _ hn (by simp) ⟨(List.append_nil _).symm, rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨hr, hl⟩
    simp only [short.picked_loop0.body, e, bind_tc_ok]
    refine spec_bind (Steer.array_get k.c i hi) fun x ex => ?_
    replace ex : x.val = c ⟨i, hi⟩ := ex ▸ ((Steer.map_ofFn _ _ _).1 hc).2 ⟨i, hi⟩
    have := abs_le.1 (h1 ⟨i, hi⟩)
    step as ⟨y, ey⟩
    simp only [Std.lift, bind_tc_ok]
    have cy : (IScalar.hcast .U8 y).val = y.val := by
      simpa only [Std.lift, spec_ok] using IScalar.hcast_inBounds_spec .U8 y (by scalar_tac)
    step as ⟨z, ez⟩
    step as ⟨r', er⟩
    refine ⟨r', rfl, ?_, by simp [er, hl]; omega⟩
    rw [er, bytes_append, hr, List.take_add_one, List.append_assoc, List.getElem?_ofFn, dif_pos hi]
    congr 2
    simp only [bytes_cons, bytes_nil, Option.toList_some, List.cons.injEq, and_true]
    refine Fin.ext ?_
    rw [byte_val, ez, Fin.val_ofNat]; omega
  · rintro it r e ⟨hr, hl⟩
    simp only [short.picked_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [hr, List.take_of_length_le (by rw [List.length_ofFn])], hl.le⟩
theorem half_loop (k : moulin_core.pick.Pick) {c : Fin 256 → ℤ} (hc : IntsAre k.cc.val c) (v : alloc.vec.Vec U64) (hv : v.val = []) (n : Usize)
    (hn : n.val = 128) : short.picked_loop1 ⟨0#usize, n⟩ k v ⦃ r => Sign.Tab r.val 128 fun k => ((nth c k : ℤ) : Moulin.Fp) ⦄ := by
  unfold short.picked_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => Sign.Tab r.val k fun k => ((nth c k : ℤ) : Moulin.Fp)) _ _ _ _ (by simp) (hv ▸ Sign.tab_nil _) ?_ ?_
  · intro i it it' r hi e J
    have hi' : i.val < 256 := by omega
    simp only [short.picked_loop1.body, e, bind_tc_ok]
    refine spec_bind (Steer.array_get k.cc i hi') fun x ex => ?_
    replace ex : x.val = c ⟨i, hi'⟩ := ex ▸ ((Steer.map_ofFn _ _ _).1 hc).2 ⟨i, hi'⟩
    refine spec_bind (fp_from_i64_spec x) fun f ef => spec_bind (alloc.vec.Vec.push_spec r f (by rw [J.1]; scalar_tac)) fun r' er =>
      (spec_ok _).2 ⟨_, rfl, er ▸ J.push (Fips.of_okp (by rw [nth, dif_pos hi', ← ex]; exact ef))⟩
  · intro it it' r e J
    simp only [short.picked_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ J⟩
theorem picked_spec (hw : Usize.max = 2 ^ 64 - 1) {x : short.Live} {τ} (hx : LiveOne role H0.l.task keep o pub p ts w pick x τ) :
    short.picked x ⦃ r => bytes r.val = (chosen pick τ).elim [] (noteOf w (ts.idxOf τ) τ) ∧ r.val.length ≤ 1 + 256 + (6 * 128 + 1) + (6 * 1536 + 1) ⦄ := by
  obtain ⟨y, P, -, ey, hp, small⟩ := hx.pick
  have N : ntt.N.val = 256 := by simp [ntt.N]
  unfold short.picked
  step as ⟨i, _⟩
  step as ⟨u, eu⟩
  refine spec_bind (challenge_loop _ hp.2.2.2.1 small u _ N (by rw [eu]; simp; omega)) ?_
  rintro ⟨_, u1⟩ ⟨rfl, e1, l1⟩
  simp only [unc]
  step as ⟨i1, e2⟩
  have eu' : bytes u.val = le 1 τ := by
    rw [eu, ← hx.number]; simp [le, bytes]; exact Fin.ext (by simp)
  rw [show chosen pick τ = some y.c by rw [chosen, ey]; rfl]
  exact spec_bind (half_loop _ hp.2.2.2.2 _ rfl i1 (by rw [e2, N])) fun h hf =>
    spec_bind (write_p hw (z := ofP fun n => (nth (times y.c (conj y.c)) n : ℤ)) (deref (holds_p.2 hf)) (by norm_num)) fun v hv =>
    spec_bind (more hw (x := 1 + 256) ⟨eu' ▸ e1, by simpa [eu] using l1⟩ hv (by norm_num)) fun u2 h2 =>
    spec_bind (write_q hw (deref hx.w) (by norm_num)) fun v1 h1 => more hw h2 h1 (by norm_num)
/-- The cells that the value v admits. -/
def cellRow (r : Row) (v : Moulin.Fp) : Bytes := (List.range 120).map fun j => if Admitted r v j then 1 else 0
theorem cells_spec (mx : Usize.max = 2 ^ 64 - 1) {r v} {adm : Array Bool 120#usize} (h : ∀ j < 120, (adm.val[j]! = true ↔ Admitted r v j))
    (cells : alloc.vec.Vec U8) (hc : cells.val.length ≤ 2 ^ 32) {n : Usize} (hn : n.val = 120) :
    short.reported_loop0_loop0 ⟨0#usize, n⟩ cells adm ⦃ y => bytes y.val = bytes cells.val ++ cellRow r v ⦄ := by
  unfold short.reported_loop0_loop0
  refine Rust.range_loop _ 120 (fun i (y : alloc.vec.Vec U8) => bytes y.val = bytes cells.val ++ (List.range i).map fun j => if Admitted r v j then 1 else 0)
    _ _ _ hn (by simp) (by simp) ?_ ?_
  · intro i it it' y hi e hy
    simp only [short.reported_loop0_loop0.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (Steer.array_get adm i (by simpa using hi)) fun z ez => ?_
    have := congrArg List.length hy
    simp only [bytes_length, List.length_append, List.length_map, List.length_range] at this
    step as ⟨y', ey⟩
    refine ⟨_, rfl, ?_⟩
    rw [ey, List.range_succ, List.map_append, ← List.append_assoc, ← hy, ez]
    by_cases u : Admitted r v i.val
    · simp [bytes, (h i hi).2 u, u]; rfl
    · simp [bytes, Bool.eq_false_iff.2 (mt (h i hi).1 u), u]; rfl
  · intro it y e hy
    simp only [short.reported_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem flatMap_some {α β γ : Type} (c : α → Option β) (f : α → β → List γ) (l : List α) :
    (l.filter fun a => c a ≠ none).flatMap (fun a => (c a).elim [] (f a)) = l.flatMap fun a => (c a).elim [] (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : c a <;> simp [List.filter_cons, h] <;> simpa using ih
/-- The notes of the attempts with a challenge, and then the masked key, are the facts of round 2. -/
theorem facts_eq {c : ℕ → Option Chal} (hl : l = (List.range 32).filter fun τ => c τ ≠ none) {a : Bytes} (ha : a.map (·.val) = ts) (d : ℕ → Moulin.Fp) :
    (l.flatMap fun τ => (c τ).elim [] (noteOf w (ts.idxOf τ) τ)) ++ MoulinHelped.pack [(false, 2816)] (ofP fun n => slot d (n / 256) (n % 256)) =
      factsOf (ofP d) a w (.testValue c) := by
  rw [hl, flatMap_some c fun τ => noteOf w (ts.idxOf τ) τ, ← ha]; rfl
theorem cells_eq {n m : ℕ} {by'} {l₀ : Link G} {d x common} (hd : LandedIs role l₀ d x common) (hf : l₀.fields = [.sum by' [(false, n), (true, m)]])
    (l' : Link G) (s a) (t : MoulinHelped.Task G) {picks : Bytes} (hp : picks.length / 256 = n) :
    (List.range n).flatMap (fun i => cellRow t.row ((l'.common x s a common).sum i).1) = cellsOf t picks common := by
  obtain ⟨q, hc, -⟩ := hd.cut
  rw [(sum_eq hd.ok hc l' _ _ _ (n := 0) (by rw [hf]; rfl)).1, cellsOf, hp]
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.1 hi
  have : (MoulinHelped.unpack [(false, n), (true, m)] (sliceAt (commonSizes l₀) 0 common) i).1 = (MoulinHelped.unpack [(false, n)] common i).1 := by
    simp only [MoulinHelped.unpack, cat, span, sliceAt, commonSizes, hf, Field.common, sizeOf', List.map_cons, List.map_nil, List.take_zero, List.sum_nil,
      List.drop_zero, List.getD_cons_zero, Bool.false_eq_true, if_false, if_pos hi, List.take_take]
    rw [min_eq_left (by simp [Form.size])]
  rw [this]; rfl
theorem label_mask : Labels deposit.MASK "mask" := by unfold deposit.MASK; exact names_toStr _ _
/-- turn hashes the last context, the facts and the reply. -/
theorem turn_spec {X : Tables} {l₀ : Link G} {d x common} (hd : LandedIs role l₀ d x common) (f : Slice U8) :
    short.Short.turn (X := X.ext) s f d ⦃ r => ∃ cx, r = { s with context := cx } ∧
      bytes cx.val = hashed X "mask" [bytes s.context.val, bytes f.val, common] ⦄ := by
  unfold short.Short.turn
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind hd.all_spec fun c ec => spec_bind (hash_hashed (X := X) label_mask _) fun a ea => (spec_ok _).2 ⟨a, rfl, ?_⟩
  rw [ea]; simp [Rust.parts, ec]
variable (hb : Signer role b H0 keep o p)
include hb
theorem picks_spec (hl : List.Forall₂ (LiveOne role H0.l.task keep o pub p ts w pick) s.live.val l) (h32 : l.length ≤ 32) :
    short.Short.picks s b ⦃ r => bytes r.val = (l.flatMap fun τ => (chosen pick τ).elim [] (noteOf w (ts.idxOf τ) τ)) ++
      MoulinHelped.pack [(false, 2816)] (ofP fun n => slot p.maskedKey (n / 256) (n % 256)) ⦄ := by
  have ll : s.live.len.val = l.length := by simpa using hl.length_eq
  unfold short.Short.picks short.Short.picks_loop
  refine spec_bind (index_loop (post := fun r : alloc.vec.Vec U8 => bytes r.val = (l.flatMap fun τ => (chosen pick τ).elim [] (noteOf w (ts.idxOf τ) τ)) ∧
      r.val.length ≤ 20000 * 32) _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = ((l.take k).flatMap fun τ => (chosen pick τ).elim [] (noteOf w (ts.idxOf τ) τ)) ∧
      r.val.length ≤ 20000 * k) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr =>
    spec_bind (write_p hb.wide (z := ofP fun n => slot p.maskedKey (n / 256) (n % 256))
      (deref (holds_p.2 ((Sign.below_tab.1 hb.difference).congr fun i hi => dif_pos hi))) (by norm_num)) fun v hv =>
      spec_mono (more hb.wide hr hv (by norm_num)) fun _ e => e.1
  · intro k it it' r hk e J
    have hk : k.val < l.length := by omega
    simp only [short.Short.picks_loop.body, e, bind_tc_ok, unc]
    exact spec_bind (live_at hl k hk) fun x hx => spec_bind (picked_spec hb.wide hx) fun v hv =>
      spec_bind (more hb.wide J hv (by omega)) fun r' h => (spec_ok _).2 ⟨_, rfl, by
        rw [h.1, List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_singleton], by omega⟩
  · intro it it' r e J
    simp only [short.Short.picks_loop.body, e, bind_tc_ok, unc]
    exact (spec_ok _).2 ⟨_, rfl, by rw [J.1, ll, List.take_length], by omega⟩
theorem reported_spec {v : Slice U64} {u : Slice U32} {z : Vals} (hv : Tags.Holds fpLaws v.val n fun k => (z k).1)
    (hu : Tags.Holds fqLaws u.val (8 * n) fun k => (z k).2) (h32 : n ≤ 32) : short.reported b v u ⦃ r => bytes r.val =
      MoulinHelped.pack [(false, n)] z ++ ((List.range n).flatMap fun i => cellRow H0.l.task.row (z i).1) ++ MoulinHelped.pack [(true, 8 * n)] z ⦄ := by
  have lv : v.len.val = n := by simpa using hv.1
  have mx := hb.wide
  unfold short.reported short.reported_loop0
  refine spec_bind (write_p mx hv (by omega)) fun a ha => spec_bind (index_loop (post := fun r : alloc.vec.Vec U8 =>
      bytes r.val = MoulinHelped.pack [(false, n)] z ++ ((List.range n).flatMap fun i => cellRow H0.l.task.row (z i).1) ∧ r.val.length ≤ 200 + 120 * 32) _
    (fun k (r : alloc.vec.Vec U8) => bytes r.val = MoulinHelped.pack [(false, n)] z ++ ((List.range k).flatMap fun i => cellRow H0.l.task.row (z i).1) ∧
      r.val.length ≤ 200 + 120 * k) _ _ _ (by simp) ⟨by simpa using ha.1, by simp; omega⟩ ?_ ?_) fun r hr =>
    spec_bind (write_q mx hu (by omega)) fun z hz => spec_mono (more mx hr hz (by omega)) fun _ e => e.1
  · intro k it it' r hk e J
    simp only [short.reported_loop0.body, e, bind_tc_ok, unc, Std.lift]
    refine spec_bind (slice_at hv k (by omega)) fun f hf => spec_bind (Gate.admitted_spec (Gate.rowIs_of hb.params)
      (x := fpOf f) (ZMod.val_natCast_of_lt hf.1).symm) fun cells hc => spec_bind (cells_spec mx hc r (by omega) (by simp)) fun y ey => ?_
    have := congrArg List.length ey
    simp only [bytes_length, List.length_append, cellRow, List.length_map, List.length_range] at this
    exact (spec_ok _).2 ⟨_, rfl, by
      rw [ey, J.1, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, ← hf.2]; rfl, by omega⟩
  · intro it it' r e J
    simp only [short.reported_loop0.body, e, bind_tc_ok, unc]
    exact (spec_ok _).2 ⟨_, rfl, lv ▸ J.1, by omega⟩
end Refine.Helped.Short
