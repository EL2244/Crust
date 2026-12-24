import Refine.Frazil.Statement.KeyMet
import Refine.Frazil.Proof.Batch
import Refine.Frazil.Proof.Draw
import Refine.Frazil.Witness.Keys
/-! # A layout, a plan and a run that meet the premises on batches

The row (3, 4) in both forms, with one attempt and one kit, both due in round 5. -/
noncomputable section
namespace Refine.Frazil.Batch.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine
open frazil.profile (Profile Form)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Node)
open seed_engine.run (Run)
open Script (vec word)
set_option maxRecDepth 100000

variable (f : Form)
def row : Profile := match f with
  | .Three => ⟨.Three, 3#usize, 4#usize, 1#usize, 2#usize, .make 2#usize [2#usize, 3#usize], 11#usize, .Three, 0#u32, 392718184876#u64, false, .All, 1#usize, 0#u32, false, .None, 0#u8⟩
  | .Two => ⟨.Two, 3#usize, 4#usize, 1#usize, 2#usize, .make 2#usize [2#usize, 3#usize], 11#usize, .Small, 151#u32, 362487260375#u64, false, .All, 1#usize, 0#u32, false, .None, 0#u8⟩
def order : Order := match f with | .Three => ⟨1#usize, 1#usize, 0#usize, false, 0#usize⟩ | .Two => ⟨1#usize, 0#usize, 0#usize, false, 0#usize⟩
def gaps : List (Usize × Usize) := match f with | .Three => [] | .Two => [(8#usize, 4#usize)]
def lifts (n : ℕ) (i : Usize) : alloc.vec.Vec Lift := vec (List.replicate n ⟨i, some i, none⟩)
def nonces : Nonces := ⟨.make 2#usize [lifts 5 0#usize, lifts 6 1#usize], 3#usize, 4#usize, 5#usize, 3#usize,
  .make 2#usize [⟨vec [], vec []⟩, ⟨vec [], vec []⟩]⟩
def kits : Kits := ⟨lifts 22 2#usize, lifts 15 2#usize, 6#usize, 2#usize, vec (List.replicate (cells (row f)) 7#usize), vec []⟩
def layout : Layout := ⟨vec [nonces], vec [kits f], vec (gaps f)⟩
def wire (n count : ℕ) (op : seed_engine.program.Op) : Node := ⟨.Z (word n), word count, 5#usize, 0#u32, false, 0#usize, false, op⟩
def zero : Array U8 64#usize := .repeat 64#usize 0#u8
def plan : Plan := ⟨⟨4#usize, 1#usize, zero, .Aes, 2#usize⟩, ⟨15#u32, 0#u32, 15#u32, 3#u32, false⟩,
  vec [wire 17 1280 .Zero, wire 16 1536 .Zero, wire 22 1 .Zero, wire 17 2816 .Given, wire 17 2816 .Given, wire 17 256 .Given, wire 22 1 .Given,
    wire 1 1 .Zero, { wire 1 128 .Given with ring := .Large }], vec [], vec (List.replicate 5 ⟨.Bit, 1#usize, 1#usize, false⟩), vec [], vec [], vec [], vec [], vec [], 0#usize, 0#usize,
  none, 0#usize, vec [], false, vec [], false, vec [], none, none⟩
def zeros (n : ℕ) : alloc.vec.Vec U64 := vec (List.replicate n 0#u64)
def run : Run := ⟨plan, 0#usize, zero, ⟨4#usize, 3#u8⟩, zero, zero, .Ready, 5#usize,
  ⟨vec [.Wide (zeros 5120), .Wide (zeros 6144), .Wide (zeros 4), .None, .None, .None, .None, .Words (zeros 4), .None], vec [],
    vec [.Wide (zeros 1280), .Wide (zeros 1536), .Wide (zeros 1), .Wide (zeros 256), .Wide (zeros 128)], vec [], vec []⟩,
  none, vec [], none, vec [], vec [], vec [], vec [], vec [], vec [], vec [], vec [], vec [], 0#u64,
  none, none, none, ⟨.repeat 32#usize 0#u8⟩⟩

theorem short {α : Type} (n : ℕ) (x : α) (h : n < 2 ^ 32 := by norm_num) : (vec (List.replicate n x)).val = List.replicate n x :=
  toVec_val (by simpa using h)
theorem listed : Listed (row f) := by
  cases f
  · exact ⟨⟨⟨⟨_, rfl, rfl, by rw [if_pos (show Three (row .Three) from rfl)]; decide⟩, by rw [if_pos (show Three (row .Three) from rfl)]; rfl,
      rfl, .inl rfl, fun _ => rfl, nofun, fun c => absurd rfl c, fun c => absurd rfl c⟩, nofun⟩, rfl, by unfold Spreads Folds; decide, rfl, rfl, rfl⟩
  · have n : ¬ Three (row .Two) := fun c => nomatch c
    exact ⟨⟨⟨⟨_, rfl, rfl, by rw [if_neg n]; decide⟩, by rw [if_neg n, if_neg (by decide)]; rfl, rfl, .inl rfl, fun _ => rfl, nofun, fun c => absurd rfl c, fun c => absurd rfl c⟩, nofun⟩, rfl,
      by unfold Spreads Folds; decide, rfl, rfl, rfl⟩
theorem numbers' : deg (row f) = 4 ∧ ringBits (row f) 0 = 17 ∧ cells (row f) ≤ 128 ∧ madeKits (row f) (order f) = 1 ∧ tries (row f) (order f) 0 = 1 ∧
    kitsIn (row f) (order f) 0 = 1 ∧ ¬ Folds (row f) ∧ Admits (row f) (order f) ∧ (row f).slots.val = 2 ∧ (order f).attempts.val = 1 ∧
    (gaps f).length = ifTwo (row f) 1 ∧ ∀ g ∈ gaps f, g = (8#usize, 4#usize) := by
  cases f
  · have t : Three (row .Three) := rfl
    have k : madeKits (row .Three) (order .Three) = 1 := if_pos t
    exact ⟨by decide, (listed _).bare.ringBits 0, le_refl _, k, by decide, by rw [kitsIn, k]; decide, by unfold Folds; decide, by unfold Admits; rw [if_pos t, if_neg (listed _).flat]; decide,
      rfl, rfl, by rw [ifTwo, if_pos t]; rfl, by simp [gaps]⟩
  · have t : ¬ Three (row .Two) := fun c => nomatch c
    have k : madeKits (row .Two) (order .Two) = 1 := if_neg t
    exact ⟨by decide, (listed _).bare.ringBits 0, by decide, k, by decide, by rw [kitsIn, k]; decide, by unfold Folds; decide, by unfold Admits; rw [if_neg t]; decide,
      rfl, rfl, by rw [ifTwo, if_neg t]; rfl, by simp [gaps]⟩
theorem parts : ofNonces nonces 0 = List.replicate 5 ⟨0#usize, some 0#usize, none⟩ ∧ ofNonces nonces 1 = List.replicate 6 ⟨1#usize, some 1#usize, none⟩ ∧
    (kits f).circle.val = List.replicate 22 ⟨2#usize, some 2#usize, none⟩ ∧ (kits f).low.val = List.replicate 15 ⟨2#usize, some 2#usize, none⟩ ∧
    (kits f).verdicts.val = List.replicate (cells (row f)) 7#usize :=
  ⟨short _ _, short _ _, short _ _, short _ _, short _ _ (by have := (numbers' f).2.2.1; omega)⟩
theorem lists : (layout f).nonces.val = [nonces] ∧ (layout f).kits.val = [kits f] ∧ (layout f).gammas.val = gaps f :=
  ⟨toVec_val (by simp), toVec_val (by simp), toVec_val (by cases f <;> simp [gaps])⟩
theorem unadded (a : ℕ) (ha : a < 2) : shownOf nonces a = [] ∧ piecesOf nonces a = [] := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals exact ⟨toVec_val (l := []) (by simp), toVec_val (l := []) (by simp)⟩
theorem larger_zero (n : Usize) : seed_engine.program.larger n 0#usize = ok n := by
  unfold seed_engine.program.larger; rw [if_neg (by scalar_tac)]

/-- **The premises hold together,** with the nonces and the kits due. -/
theorem premises_met : Laid (row f) (order f) (layout f) run.plan ∧ Took (row f) (order f) (layout f) run ∧
    Passed (row f) (order f) (layout f) run ∧ dueNonces (layout f) run ≠ [] ∧ dueKits (layout f) run ≠ [] := by
  obtain ⟨d, rb, ce, mk, tr, ki, nf, -, sl, att, gl, gs⟩ := numbers' f
  obtain ⟨p0, p1, p2, p3, p4⟩ := parts f
  obtain ⟨l0, l1, l2⟩ := lists f
  have nodes : run.plan.nodes.val = _ := toVec_val (by simp)
  have pubs : run.plan.publics.val = _ := short _ _
  have pts : run.store.points.val = _ := toVec_val (by simp)
  have shown : run.store.publics.val = _ := toVec_val (by simp)
  have z n (h : n < 2 ^ 32 := by norm_num) : (zeros n).val = List.replicate n 0#u64 := short _ _ h
  have y n (h : n < 2 ^ 32 := by norm_num) : (zeros n).val.length = n := by rw [z n h, List.length_replicate]
  have w n (h : n < 2 ^ 32 := by norm_num) : (word n).val = n := word_val h
  have dn : dueNonces (layout f) run = [(nonces, 0)] := by simp [dueNonces, l0, node, nodes, nonces, wire]; rfl
  have dk : dueKits (layout f) run = [(kits f, 0)] := by simp [dueKits, l1, node, nodes, kits, wire]; rfl
  have shaped : Shaped (row f) (order f) (layout f) :=
    ⟨by rw [l0, l1, l2, mk, sl, att, gl]; exact ⟨rfl, rfl, rfl⟩, by simp [l0, p0, p1], fun l hl a ha => by
      rw [if_neg fun c => (listed f).bare.pulls 2 c.1, show l = nonces by simpa [l0] using hl]; exact unadded a ha, by simp [l1, p2, p3, p4]⟩
  refine ⟨⟨shaped, ?_, ?_, fun g hg => ?_, ?_, fun l hl a ha => by simp [show l = nonces by simpa [l0] using hl, (unadded a ha).1], by simp [l0], fun n => ?_⟩,
    ⟨⟨rfl, d.symm⟩, rfl, by simp [nodes, pubs, pts, shown], ?_, ?_, fun x hx a ha => by simp [show x = (nonces, 0) by simpa [dn] using hx, unadded a ha]⟩,
    ⟨?_, fun g hg => ?_, ?_⟩, by simp [dn], by simp [dk]⟩
  · simp [l0, Given, nodes, nonces, wire, rb, tr, w 2816, w 256]
  · simp [l1, Given, nodes, kits, wire, ki, w 1, word_of (x := 22#usize) (n := 22) (by simp)]
  · rw [gs g (l2 ▸ hg)]
    simp [Given, nodes, wire, w 128]
  · simp [allLifts, l0, l1, p0, p1, ofKits, p2, p3, nodes, pubs, wire]
  · rw [heldAt, if_neg nf]
    unfold Plan.held Plan.held_loop
    rw [show seed_engine.program.firm.Plan.folded_bits run.plan = ok 0#usize from rfl, bind_tc_ok, larger_zero, bind_tc_ok]
    refine index_loop _ (fun _ x => x = n) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => ?_) fun it it' s e h => ?_
    · have : run.plan.folds.val = [] := toVec_val (by simp)
      simp [this] at hi
    · simp [Plan.held_loop.body, e, h]
  · intro x hx a ha l hl
    obtain rfl : x = (nonces, 0) := by simpa [dn] using hx
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [p0] at hl; simp [List.eq_of_mem_replicate hl, Holds, numbers, pts, shown, y 5120, y 1280, d, tr, places]
    · rw [p1] at hl; simp [List.eq_of_mem_replicate hl, Holds, numbers, pts, shown, y 6144, y 1536, d, tr, places]
  · simp [dk, ofKits, p2, p3, Holds, numbers, pts, shown, z 4, z 1, d, ki]
  · simp only [l0, List.zipIdx_singleton, List.mem_singleton, forall_eq, tr]
    rw [show numbers run.store.publics nonces.shown = (zeros 256).val by simp [numbers, shown, nonces], z 256]
    exact ⟨List.length_replicate, fun x hx => by simp [List.eq_of_mem_replicate hx]⟩
  · rw [gs g (l2 ▸ hg), show numbers run.store.publics (8#usize, 4#usize).2 = (zeros 128).val by simp [numbers, shown], z 128]
    exact ⟨List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
  · simp [l1, p4, Sized, numbers, packedBits, shown, pts, show (kits f).shown = 2#usize from rfl, z 4, z 1, d, ki]

/-- What Met asks of one form and one kind of check. -/
def MetAt [X : Ext] (folds : Bool) : Prop := ∃ p j, ∃ (B : batch.Batch) (r : Run), p.form = f ∧ (Folds p ↔ folds) ∧ Listed p ∧ Admits p B.order ∧
  Laid p B.order B.layout r.plan ∧ Took p B.order B.layout r ∧ Passed p B.order B.layout r ∧ Drawn p j B ∧ Formed p B ∧
  dueNonces B.layout r ≠ [] ∧ dueKits B.layout r ≠ []
theorem slots_met [X : Ext] (aes : Cipher) (hX : Real X aes) : MetAt f false := by
  obtain ⟨d, -, -, -, tr, -, nf, ad, -⟩ := numbers' f
  obtain ⟨a, b, c, e, g⟩ := premises_met f
  obtain ⟨sh, k, -, hk, on, e1, -⟩ := Frazil.Witness.shares_met hX.words (row f) (listed f) 0#usize (by cases f <;> decide)
  have sv : Serves k.terms (row f) := e1 ▸ on.1
  obtain ⟨x, -, hx⟩ := spec_imp_exists (Proof.draws_holds X aes hX k (row f) (order f) zero 0#u64 hk (listed f) sv ad)
  refine ⟨row f, k.me.val, ⟨run, layout f, order f, x, ⟨vec [.make 2#usize [zeros 5120, zeros 6144]]⟩, ⟨vec []⟩, 0#u64⟩, run, by cases f <;> rfl, by simpa using nf, listed f,
    ad, a, b, c, ⟨_, ?_, rfl, hx⟩, ?_, e, g⟩
  · show degreeOf k.terms = deg (row f)
    rw [degreeOf, deg, sv.1, sv.2.2]
  · have v : (vec [(.make 2#usize [zeros 5120, zeros 6144] : Array (alloc.vec.Vec U64) 2#usize)]).val = _ := toVec_val (by simp)
    refine ⟨by simp [v, (lists f).1], fun y hy i hi => ?_⟩
    obtain rfl : y = (.make 2#usize [zeros 5120, zeros 6144], 0) := by simpa [v] using hy
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · show (zeros 5120).val.length = _
      rw [zeros, short 5120, List.length_replicate, d, tr]; rfl
    · show (zeros 6144).val.length = _
      rw [zeros, short 6144, List.length_replicate, d, tr]; rfl

end Refine.Frazil.Batch.Witness
