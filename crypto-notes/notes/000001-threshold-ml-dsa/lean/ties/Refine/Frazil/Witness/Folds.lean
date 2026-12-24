import Refine.Frazil.Witness.Batch
/-! # The same on the row (3, 3), where the check folds -/
noncomputable section
namespace Refine.Frazil.Batch.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine
open frazil.profile (Profile Form)
open seed_engine.program (Plan)
open seed_engine.run (Run)
open Script (vec word)
set_option maxRecDepth 100000

variable (f : Form)
def row₁ : Profile := match f with
  | .Three => ⟨.Three, 3#usize, 3#usize, 1#usize, 1#usize, .make 2#usize [2#usize, 3#usize], 11#usize, .Three, 0#u32, 392717419247#u64, false, .All, 1#usize, 0#u32, false, .None, 0#u8⟩
  | .Two => ⟨.Two, 3#usize, 3#usize, 1#usize, 1#usize, .make 2#usize [2#usize, 3#usize], 11#usize, .Small, 151#u32, 362484245176#u64, false, .All, 1#usize, 0#u32, false, .None, 0#u8⟩
def fold : seed_engine.program.Folds := ⟨.L 22#usize, vec [], vec [], 0#usize, vec [], vec [], false, none, 0#usize, 0#usize, vec [], vec [], false⟩
def run₁ : Run := { run with
  plan := { plan with terms := ⟨3#usize, 1#usize, zero, .Aes, 1#usize⟩, parties := ⟨7#u32, 0#u32, 7#u32, 3#u32, true⟩, folds := vec [fold] }
  small := ⟨2#usize, 3#u8⟩
  store.points := vec [.Wide (zeros 2560), .Wide (zeros 3072), .Wide (zeros 2), .None, .None, .None, .None, .Words (zeros 2), .None] }

theorem listed₁ : Listed (row₁ f) := by
  cases f
  · exact ⟨⟨⟨⟨_, rfl, rfl, by rw [if_pos (show Three (row₁ .Three) from rfl)]; decide⟩, by rw [if_pos (show Three (row₁ .Three) from rfl)]; rfl,
      rfl, .inl rfl, fun _ => rfl, nofun, fun c => absurd rfl c, fun c => absurd rfl c⟩, nofun⟩, rfl, by unfold Spreads Folds; decide, rfl, rfl, rfl⟩
  · have n : ¬ Three (row₁ .Two) := fun c => nomatch c
    exact ⟨⟨⟨⟨_, rfl, rfl, by rw [if_neg n]; decide⟩, by rw [if_neg n, if_neg (by decide)]; rfl, rfl, .inl rfl, fun _ => rfl, nofun, fun c => absurd rfl c, fun c => absurd rfl c⟩, nofun⟩, rfl,
      by unfold Spreads Folds; decide, rfl, rfl, rfl⟩
theorem numbers₁ : deg (row₁ f) = 2 ∧ ringBits (row₁ f) 0 = 17 ∧ cells (row f) = cells (row₁ f) ∧ madeKits (row₁ f) (order f) = 1 ∧
    tries (row₁ f) (order f) 0 = 1 ∧ kitsIn (row₁ f) (order f) 0 = 1 ∧ Folds (row₁ f) ∧ Admits (row₁ f) (order f) ∧ (row₁ f).slots.val = 1 ∧
    (order f).attempts.val = 1 ∧ (gaps f).length = ifTwo (row₁ f) 1 ∧ ∀ g ∈ gaps f, g = (8#usize, 4#usize) := by
  cases f
  · have t : Three (row₁ .Three) := rfl
    have k : madeKits (row₁ .Three) (order .Three) = 1 := if_pos t
    exact ⟨by decide, (listed₁ _).bare.ringBits 0, rfl, k, by decide, by rw [kitsIn, k]; decide, by unfold Folds; decide, by unfold Admits; rw [if_pos t, if_neg (listed₁ _).flat]; decide,
      rfl, rfl, by rw [ifTwo, if_pos t]; rfl, by simp [gaps]⟩
  · have t : ¬ Three (row₁ .Two) := fun c => nomatch c
    have k : madeKits (row₁ .Two) (order .Two) = 1 := if_neg t
    exact ⟨by decide, (listed₁ _).bare.ringBits 0, rfl, k, by decide, by rw [kitsIn, k]; decide, by unfold Folds; decide, by unfold Admits; rw [if_neg t]; decide,
      rfl, rfl, by rw [ifTwo, if_neg t]; rfl, by simp [gaps]⟩

theorem premises₁ : Laid (row₁ f) (order f) (layout f) run₁.plan ∧ Took (row₁ f) (order f) (layout f) run₁ ∧
    Passed (row₁ f) (order f) (layout f) run₁ ∧ dueNonces (layout f) run₁ ≠ [] ∧ dueKits (layout f) run₁ ≠ [] := by
  obtain ⟨d, rb, ce, mk, tr, ki, nf, -, sl, att, gl, gs⟩ := numbers₁ f
  obtain ⟨p0, p1, p2, p3, p4⟩ := parts f
  obtain ⟨l0, l1, l2⟩ := lists f
  have nodes : run₁.plan.nodes.val = _ := toVec_val (by simp)
  have pubs : run₁.plan.publics.val = _ := short _ _
  have pts : run₁.store.points.val = _ := toVec_val (by simp)
  have shown : run₁.store.publics.val = _ := toVec_val (by simp)
  have z n (h : n < 2 ^ 32 := by norm_num) : (zeros n).val = List.replicate n 0#u64 := short _ _ h
  have y n (h : n < 2 ^ 32 := by norm_num) : (zeros n).val.length = n := by rw [z n h, List.length_replicate]
  have w n (h : n < 2 ^ 32 := by norm_num) : (word n).val = n := word_val h
  have dn : dueNonces (layout f) run₁ = [(nonces, 0)] := by simp [dueNonces, l0, node, nodes, nonces, wire]; rfl
  have dk : dueKits (layout f) run₁ = [(kits f, 0)] := by simp [dueKits, l1, node, nodes, kits, wire]; rfl
  have shaped : Shaped (row₁ f) (order f) (layout f) :=
    ⟨by rw [l0, l1, l2, mk, sl, att, gl]; exact ⟨rfl, rfl, rfl⟩, by simp [l0, p0, p1], fun l hl a ha => by
      rw [if_neg fun c => (listed₁ f).bare.pulls 2 c.1, show l = nonces by simpa [l0] using hl]; exact unadded a ha, by simp [l1, p2, p3, p4, ce]⟩
  refine ⟨⟨shaped, ?_, ?_, fun g hg => ?_, ?_, fun l hl a ha => by simp [show l = nonces by simpa [l0] using hl, (unadded a ha).1], by simp [l0], fun n => ?_⟩,
    ⟨⟨rfl, d.symm⟩, rfl, by simp [nodes, pubs, pts, shown], ?_, ?_, fun x hx a ha => by simp [show x = (nonces, 0) by simpa [dn] using hx, unadded a ha]⟩,
    ⟨?_, fun g hg => ?_, ?_⟩, by simp [dn], by simp [dk]⟩
  · simp [l0, Given, nodes, nonces, wire, rb, tr, w 2816, w 256]
  · simp [l1, Given, nodes, kits, wire, ki, w 1, word_of (x := 22#usize) (n := 22) (by simp)]
  · rw [gs g (l2 ▸ hg)]
    simp [Given, nodes, wire, w 128]
  · simp [allLifts, l0, l1, p0, p1, ofKits, p2, p3, nodes, pubs, wire]
  · rw [heldAt, if_pos nf, mk, if_pos one_pos]
    have fo : run₁.plan.folds.val = [fold] := toVec_val (by simp)
    unfold Plan.held Plan.held_loop
    rw [show seed_engine.program.firm.Plan.folded_bits run₁.plan = ok 0#usize from rfl, bind_tc_ok, larger_zero, bind_tc_ok]
    refine index_loop _ (fun i x => x.val = if i = 0 then n.val else max n.val 22) _ _ _ _ (by simp) rfl (fun i _ _ _ hi e _ => ?_) fun it it' s e h => ?_
    · have i0 : i.val = 0 := by simpa [fo] using hi
      simp only [Plan.held_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      have : x = fold := by simpa [fo, i0] using hx
      simp only [this, fold, show run₁.plan.parties.folds = true from rfl, if_true, seed_engine.program.larger]
      have c : (22#usize : Usize).val = 22 := rfl
      split <;> rw [bind_tc_ok, spec_ok] <;> refine ⟨_, rfl, ?_⟩ <;> rw [if_neg (by omega)] <;> rename_i lt <;>
        simp only [UScalar.lt_equiv] at lt <;> omega
    · simpa [Plan.held_loop.body, e, fo] using h
  · intro x hx a ha l hl
    obtain rfl : x = (nonces, 0) := by simpa [dn] using hx
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [p0] at hl; simp [List.eq_of_mem_replicate hl, Holds, numbers, pts, shown, y 2560, y 1280, d, tr, places]
    · rw [p1] at hl; simp [List.eq_of_mem_replicate hl, Holds, numbers, pts, shown, y 3072, y 1536, d, tr, places]
  · simp [dk, ofKits, p2, p3, Holds, numbers, pts, shown, z 2, z 1, d, ki]
  · simp only [l0, List.zipIdx_singleton, List.mem_singleton, forall_eq, tr]
    rw [show numbers run₁.store.publics nonces.shown = (zeros 256).val by simp [numbers, shown, nonces], z 256]
    exact ⟨List.length_replicate, fun x hx => by simp [List.eq_of_mem_replicate hx]⟩
  · rw [gs g (l2 ▸ hg), show numbers run₁.store.publics (8#usize, 4#usize).2 = (zeros 128).val by simp [numbers, shown], z 128]
    exact ⟨List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
  · simp [l1, p4, Sized, numbers, packedBits, shown, pts, show (kits f).shown = 2#usize from rfl, z 2, z 1, d, ki]

theorem folds_met [X : Ext] (aes : Cipher) (hX : Real X aes) : MetAt f true := by
  obtain ⟨d, -, -, -, tr, -, nf, ad, -⟩ := numbers₁ f
  obtain ⟨a, b, c, e, g⟩ := premises₁ f
  obtain ⟨sh, k, -, hk, on, e1, -⟩ := Frazil.Witness.shares_met hX.words (row₁ f) (listed₁ f) 0#usize (by cases f <;> decide)
  have sv : Serves k.terms (row₁ f) := e1 ▸ on.1
  obtain ⟨x, -, hx⟩ := spec_imp_exists (Proof.draws_holds X aes hX k (row₁ f) (order f) zero 0#u64 hk (listed₁ f) sv ad)
  refine ⟨row₁ f, k.me.val, ⟨run₁, layout f, order f, x, ⟨vec [.make 2#usize [zeros 2560, zeros 3072]]⟩, ⟨vec []⟩, 0#u64⟩, run₁, by cases f <;> rfl, by simpa using nf, listed₁ f,
    ad, a, b, c, ⟨_, ?_, rfl, hx⟩, ?_, e, g⟩
  · show degreeOf k.terms = deg (row₁ f)
    rw [degreeOf, deg, sv.1, sv.2.2]
  · have v : (vec [(.make 2#usize [zeros 2560, zeros 3072] : Array (alloc.vec.Vec U64) 2#usize)]).val = _ := toVec_val (by simp)
    refine ⟨by simp [v, (lists f).1], fun y hy i hi => ?_⟩
    obtain rfl : y = (.make 2#usize [zeros 2560, zeros 3072], 0) := by simpa [v] using hy
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · show (zeros 2560).val.length = _
      rw [zeros, short 2560, List.length_replicate, d, tr]; rfl
    · show (zeros 3072).val.length = _
      rw [zeros, short 3072, List.length_replicate, d, tr]; rfl

theorem met_holds [X : Ext] : Met := fun aes hX f folds => by
  cases folds
  exacts [slots_met f aes hX, folds_met f aes hX]

end Refine.Frazil.Batch.Witness
