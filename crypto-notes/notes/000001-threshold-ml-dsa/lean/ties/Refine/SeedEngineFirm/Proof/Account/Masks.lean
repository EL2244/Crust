import Refine.SeedEngineFirm.Proof.Account.Parts
/-! # Masks, the statement and the first claims -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend)
open Refine.Mldsa (Gives)
variable {v : firm.account.shape.Shape} {s : Shape}

/-- The vectors d hold the masks μ of an account. -/
def Fresh (s : Shape) (d : List store.Data) (μ : ℕ → Vec) : Prop := d.length = 7 ∧ ∀ i < 7, ∃ m,
  IsVec m m (widened s.asks[i]!.1) s.asks[i]!.2 d[i]! (μ i) ∧ (s.asks[i]!.2 ≠ 0 → (μ i).There)
theorem ask_succ (s : Shape) {i : ℕ} (hi : i < 6) :
    s.asks[1 + i]! = (accountRings[i]!, s.at' i s.blocks[i]!.length + if s.blocks[i]! = [] then 0 else 1) := by
  interval_cases i <;> rfl
theorem as_word {n : ℕ} (h : n < 2 ^ 32) : ∃ i : Usize, i.val = n := ⟨_, usize_mk_val n (by have := usize_big; omega)⟩
theorem combine_there {ι : Type} {r c} {I : Finset ι} {w y} : (combine r c I w y).There := by cases r <;> exact nofun
theorem masks_spec (W : Words64) (M : Masks) (X : Ext) {aes} (hX : Aes X aes) (h : IsShape v s) {k} (hk : Seeded k) (j : Usize) (g : Array U8 64#usize) :
    firm.account.shape.Shape.masks v k j g ⦃ r => Fresh s r.val (maskOf aes k j.val (bytes g.val) s.asks) ⦄ := by
  have l : s.asks.length = 7 := rfl
  unfold firm.account.shape.Shape.masks
  refine spec_bind (asks_spec W h) fun a ha => ?_
  have := (M W X aes hX k j g hk).1 a.deref
  simp only [deref_val, ha] at this
  refine spec_mono (this (fun x hx => ?_) ?_) fun r hr => ⟨hr.1, fun i hi => ⟨_, get_eq (hi.trans_eq (hr.1.trans l).symm) ▸
    hr.2 i (hi.trans_eq (hr.1.trans l).symm), fun c => ?_⟩⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨nofun, nofun⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact (account_ok (List.mem_range.1 hi)).2.1
  · have a (i) (hi : i < 6) : s.at' i s.blocks[i]!.length + (if s.blocks[i]! = [] then 0 else 1) ≤ s.inputs[1 + i]! + 421 := by
      have := h.at_le hi s.blocks[i]!.length; split_ifs <;> omega
    have b := h.small.1
    have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega); have a3 := a 3 (by omega); have a4 := a 4 (by omega)
    have a5 := a 5 (by omega)
    obtain ⟨_, _, _, _, _, _, _, e⟩ : ∃ a b c d e f g, s.inputs = [a, b, c, d, e, f, g] := by
      match s.inputs, h.seven with
      | [a, b, c, d, e, f, g], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
    simp only [Shape.asks, six_range, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cap_eq]
    rw [e] at b a0 a1 a2 a3 a4 a5 ⊢
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.sum_cons, List.sum_nil, Nat.reduceAdd] at *
    omega
  · simp only [maskOf, freshOf, if_neg c]; exact combine_there

section Lane
variable {i : Usize} {R T : Type} [CommRing R] {C : Field R T} {get set see put} (L : Lane i C get set @see @put) (hi : i.val < 6)
variable (W : Words64) (h : IsShape v s) (d : Slice store.Data) {μ} (hd : Fresh s d.val μ)
include L hi hd
theorem Lane.mask : Prove.Given C d.val[1 + i.val]! (C.values (μ (1 + i.val))) ∧ s.at' i.val s.blocks[i.val]!.length ≤ (C.values (μ (1 + i.val))).length ∧
    (s.blocks[i.val]! ≠ [] → C.Holds d.val[1 + i.val]! (C.values (μ (1 + i.val))) ∧
      (C.values (μ (1 + i.val))).length = s.at' i.val s.blocks[i.val]!.length + 1) := by
  obtain ⟨m, h1, h2⟩ := hd.2 (1 + i.val) (by omega)
  rw [ask_succ s hi, L.ring] at h1 h2
  refine ⟨L.carries.given (.inr rfl) h1, ?_, fun c => ?_⟩
  · by_cases c : s.at' i.val s.blocks[i.val]!.length = 0
    · omega
    · have := (L.carries.read (.inr rfl) h1 (h2 (by dsimp only; omega))).2.1; omega
  · simp only [if_neg c] at h1 h2
    exact (L.carries.read (.inr rfl) h1 (h2 (by omega))).imp_right And.left
omit L in
theorem mask_at {β} {f : store.Data → Result β} {post} (hf : f d.val[1 + i.val]! ⦃ post ⦄) :
    (do let j ← 1#usize + i; let x ← Slice.index_usize d j; f x) ⦃ post ⦄ :=
  spec_bind (Usize.add_spec (by have := usize_big; simp; omega)) fun j e => spec_bind (Residue.slice_at_spec d j (by rw [hd.1]; simp at e; omega))
    fun _ e' => by rw [e', e]; exact hf
include W h
theorem Lane.kept (l : Usize) (hl : l.val < s.blocks[i.val]!.length) : firm.account.shape.Shape.kept v d i l ⦃ x =>
    C.Holds x (C.values (s.kept μ l.val i.val)) ∧ (C.values (s.kept μ l.val i.val)).length = 2 * (s.blocks[i.val]!)[l.val]! - 2 ⦄ := by
  have := umax W
  obtain ⟨c1, c2⟩ := (L.mask hi d hd).2.2 (List.length_pos_iff.1 (by omega))
  have := h.entry hi hl
  have le := at_mono s i.val (show l.val + 1 ≤ _ from hl)
  rw [at_succ s _ hl] at le
  unfold firm.account.shape.Shape.kept
  refine mask_at hi d hd (spec_bind (at_spec W h i l hi hl.le) fun a ha => spec_bind (h.block_at i hi) fun b hb => spec_bind (nats_at hb l hl) fun n hn => ?_)
  rw [← get_eq] at hn
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have e : y.val = 2 * (s.blocks[i.val]!)[l.val]! - 2 := by omega
  refine spec_mono (L.carries.cut _ _ a y c1 (by omega)) fun r hr => ?_
  rw [Shape.kept, L.carries.lanes, ← ha, ← e]
  exact ⟨hr, by simp; omega⟩
theorem Lane.last : firm.account.shape.Shape.last v d i ⦃ x => Prove.Given C x (C.values (s.last μ i.val)) ∧
    (s.blocks[i.val]! ≠ [] → (C.values (s.last μ i.val)).length ≠ 0) ⦄ := by
  unfold firm.account.shape.Shape.last Shape.last
  refine spec_bind (h.block_at i hi) fun b hb => ?_
  step as ⟨e, he⟩
  have z : e = true ↔ s.blocks[i.val]! = [] := by rw [he, ← hb]; simp [nats]
  split
  · rw [if_pos (z.1 ‹_›)]
    exact (spec_ok _).2 ⟨.inr ⟨rfl, L.carries.zero.1⟩, fun c => (c (z.1 ‹_›)).elim⟩
  obtain ⟨c1, c2⟩ := (L.mask hi d hd).2.2 (mt z.2 ‹_›)
  rw [if_neg (mt z.2 ‹_›), L.carries.lanes]
  refine mask_at hi d hd (spec_bind (h.block_at i hi) fun b hb => spec_bind (at_spec W h i _ hi (len_nats hb).le) fun a ha => ?_)
  rw [len_nats hb] at ha
  exact spec_mono (L.carries.cut _ _ a 1#usize c1 (by simp; omega)) fun r hr => ⟨.inl (ha ▸ hr), fun _ => by rw [List.length_take, List.length_drop]; omega⟩
end Lane

/-- Six vectors that end the claims of the rings with a level. -/
def Ends (s : Shape) (d : List store.Data) (x : ℕ → Vec) : Prop := Each Prove.Given d (sixOf x) ∧
  ∀ i < 6, s.blocks[i]! ≠ [] → pick (fun _ _ l => l.length) (sixOf x) i ≠ 0
variable (W : Words64) (H : Prove.Piled)
include W H
theorem lasts_spec (h : IsShape v s) (d : Slice store.Data) {μ} (hd : Fresh s d.val μ) :
    firm.account.shape.lasts v d ⦃ a => Ends s a.val (s.last μ) ⦄ := by
  unfold firm.account.shape.lasts
  refine spec_bind ((laneK W H).last (by simp) W h d hd) fun _ e0 => spec_bind ((laneF W H).last (by simp) W h d hd) fun _ e1 =>
    spec_bind ((laneP W H).last (by simp) W h d hd) fun _ e2 => spec_bind ((laneA W H).last (by simp) W h d hd) fun _ e3 =>
    spec_bind ((laneB W H).last (by simp) W h d hd) fun _ e4 => spec_bind ((laneG W H).last (by simp) W h d hd) fun _ e5 =>
    (spec_ok _).2 ⟨⟨_, _, _, _, _, _, rfl, e0.1, e1.1, e2.1, e3.1, e4.1, e5.1⟩, fun i hi => ?_⟩
  interval_cases i
  exacts [e0.2, e1.2, e2.2, e3.2, e4.2, e5.2]
omit H in
theorem noughts_spec (s : Shape) : firm.account.shape.noughts ⦃ a => Ends s a.val fun i => .zero accountRings[i]! 1 ⦄ := by
  have one (i : Usize) (hi : i.val < 6) {β} {f : store.Data → Result β} {post}
      (hf : ∀ d, IsVec 2 1 accountRings[i.val]! 1 d (.zero accountRings[i.val]! 1) → f d ⦃ post ⦄) :
      (do let r ← Array.index_usize check.prove.RINGS i; let d ← firm.mirror.zeros r 1#usize 1#usize; f d) ⦃ post ⦄ :=
    spec_bind (rings_at i hi) fun r e => spec_bind (Mirror.zeros_spec W r _ _ 2 (by simp) (e ▸ (account_ok hi).1.ok) (e ▸ (account_ok hi).2.1)
      (by simp)) fun d hd => hf d (e ▸ hd.1)
  unfold firm.account.shape.noughts
  refine one _ (by simp) fun _ e0 => one _ (by simp) fun _ e1 => one _ (by simp) fun _ e2 => one _ (by simp) fun _ e3 => one _ (by simp) fun _ e4 =>
    one _ (by simp) fun _ e5 => (spec_ok _).2 ⟨each_given W rfl fun i hi => ⟨2, 1, 1, _, .inl rfl, ?_⟩, fun i hi _ => ?_⟩
  · interval_cases i
    exacts [e0, e1, e2, e3, e4, e5]
  · interval_cases i <;> simp [pick, sixOf, accountRings, Vec.zero, Vec.ks, Vec.fs, Vec.ts, Vec.ls, Vec.large6s]
omit H in
theorem weigh_spec (B : Prove.Books) {b y} (hb : IsBook b y) (o : y.Ok) (c : y.Closed) (hs : s.blocks = y.blocks) {st g} (hg : Gives st (coinsAfter g) 0)
    (last : Array store.Data 6#usize) {x} (hl : Ends s last.val x) (without) {z} (hz : (weighed y g x).run = some z) :
    ∃ p, z = .ok p ∧ check.prove.Book.weigh b st last without ⦃ r _ => ArePiles r p ∧ Busy s p ⦄ := by
  obtain ⟨p, e0, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨⟨p, j, ζ⟩, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  refine ⟨p, rfl, spec_mono (((B W).2 b y hb o).2.2.2.2.2.2.2 st _ 0 last _ without p j ζ c hg hl.1 (fun n hn c => ?_) e)
    fun ⟨_, _⟩ hr => ⟨hr.1, weigh_busy o hs e hr.1⟩⟩
  have k (i) (hi : i < 6) : (y.sizes[i]!)[1]! ≠ 0 → pick (fun _ _ l => l.length) (sixOf x) i ≠ 0 := fun c =>
    hl.2 i hi (by rw [hs]; exact mt (blocks_nil y hi).1 c)
  simp only [Book.sizes, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [k 0 (by omega) c, k 1 (by omega) c, k 2 (by omega) c, k 3 (by omega) c, k 4 (by omega) c, k 5 (by omega) c]
/-- The inputs enter from vectors in the rings of accounts or their wider forms. -/
theorem enter_spec (B : Prove.Books) {b y} (hb : IsBook b y) (o : y.Ok) (hs : s.inputs = y.shorts :: y.sizes.map (·[2]!)) (d : Slice store.Data)
    {x : ℕ → Vec} (hl : d.val.length = 7) (hd : ∀ i < 7, ∃ m p c ring, (ring = inputRings[i]! ∨ ring = widened inputRings[i]!) ∧
      IsVec m p ring c d.val[i]! (x i) ∧ s.inputs[i]! ≤ c ∧ (i = 0 → c = s.inputs[0]!) ∧ (c ≠ 0 → (x i).There)) :
    (x 0).ss.length = y.shorts ∧ check.prove.Book.enter b d ⦃ r => IsBook r (y.enter (x 0).ss (sixOf fun i => x (1 + i))) ⦄ := by
  obtain ⟨a, l, e⟩ := List.exists_cons_of_length_pos (l := d.val) (by omega)
  obtain ⟨m, p, c, ring, r0, v0, -, c0, t0⟩ := hd 0 (by omega)
  obtain rfl : ring = .Short := r0.elim id id
  rw [e] at v0 hl hd
  obtain rfl : c = y.shorts := (c0 rfl).trans (by rw [hs]; rfl)
  have q := IsVec.tenIn v0
  have len : (x 0).ss.length = y.shorts := by
    by_cases t : (x 0).There
    · rw [← q.1, List.length_map, q.2.2 t]
    · rw [(Terms.none_of v0 t).2, not_not.1 (mt t0 t)]; rfl
  refine ⟨len, ((B W).2 b y hb o).2.2.2.2.2.1 d a l _ _ e ?_ len (each_given W (by simpa using hl) fun i hi => ?_) ?_⟩
  · by_cases t : (x 0).There
    · obtain ⟨u, e1, e2, -, g⟩ := IsVec.ten v0 t
      exact .inl ⟨u, e1, g, by rw [e2]; rfl⟩
    · exact .inr ⟨(Terms.none_of v0 t).1, by rw [(Terms.none_of v0 t).2]; rfl⟩
  · obtain ⟨m, p, c, ring, r, u, -⟩ := hd (1 + i) (by omega)
    exact ⟨m, p, c, ring, by rwa [Nat.add_comm] at r, by rwa [Nat.add_comm 1 i, List.getElem!_cons_succ, Nat.add_comm i 1] at u⟩
  · have k (i : ℕ) (hi : i < 6) : (y.sizes[i]!)[2]! ≤ pick (fun _ _ l => l.length) (sixOf fun i => x (1 + i)) i := by
      obtain ⟨i, rfl⟩ := as_word (hi.trans (by norm_num))
      obtain ⟨R, T, _, C, get, set, see, put, L⟩ := lanes W H i hi
      obtain ⟨m, p, c, ring, r, u, le, -, t⟩ := hd (1 + i.val) (by omega)
      rw [show inputRings[1 + i.val]! = C.whole by rw [Nat.add_comm, ← L.ring]; rfl] at r
      rw [show s.inputs[1 + i.val]! = (y.sizes[i.val]!)[2]! by rw [hs]; interval_cases i.val <;> rfl] at le
      rw [L.pick, L.six]
      by_cases z : c = 0
      · omega
      · exact le.trans (L.carries.read r u (t z)).2.1.ge
    exact .cons (k 0 (by omega)) (.cons (k 1 (by omega)) (.cons (k 2 (by omega)) (.cons (k 3 (by omega)) (.cons (k 4 (by omega))
      (.cons (k 5 (by omega)) .nil)))))

end Refine.SeedEngineFirm.Proof.Account
