import Refine.SeedEngine.Proof.Full.Rules.Rows
import Refine.SeedEngine.Proof.Full.Placed
import Refine.SeedEngine.Proof.Full.Even
/-! # The rules on plans from the rules on programs -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec most Within card word_val vec_val)
open Refine.SeedEngine.Proof (mem_members)
variable {c : Program} {n : ℕ} {P : Plan}

theorem full_set {U k : ℕ} (hU : U < 2 ^ k) (h : (members U).card = k) : U = 2 ^ k - 1 := by
  have sub : members U ⊆ Finset.range k := fun j hj => by
    by_contra a
    have := Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 (by simpa using a))))
    rw [(mem_members.1 hj).2] at this; cases this
  have e := Finset.eq_of_subset_of_card_le sub (by simp [h])
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hj : j < k
  · simpa [hj] using (mem_members.1 (e ▸ Finset.mem_range.2 hj)).2
  · simpa [hj] using Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
theorem within_card {U V : U32} (h : Within U V) : card U ≤ card V := Finset.card_le_card fun j hj => by
  rw [mem_members] at hj ⊢
  have := congrArg (·.testBit j) h
  simp only [Nat.testBit_and, hj.2, Bool.true_and] at this
  exact ⟨hj.1, this⟩
theorem filed_val (P : Plan) {R : ℕ} (hR : R < 2 ^ 32) : (filed P R).val = (List.range' 1 R).map fun r =>
    vec (((List.range P.steps.val.length).filter fun p => (step P p).round.val = r).map word) := vec_val (by simpa using hR)

/-- P is the plan of c with its regions placed and its rounds filed. -/
structure Settles (c : Program) (P : Plan) : Prop where
  wider : Wider c.plan P
  same : P.nodes = c.plan.nodes ∧ P.steps = c.plan.steps ∧ P.publics = c.plan.publics ∧ P.lines.val.length = c.plan.lines.val.length ∧
    P.regions.val.length = c.plan.regions.val.length
  lens : ∀ r < c.plan.regions.val.length, (region P r).len = (region c.plan r).len
theorem Settles.node (s : Settles c P) : node P = node c.plan := funext fun w => by unfold Batch.node; rw [s.same.1]
theorem Settles.step (s : Settles c P) : step P = step c.plan := funext fun w => by unfold Batch.step; rw [s.same.2.1]

theorem placed_spec (l : List Region) (hc : ∀ r < l.length, ∀ i ∈ l[r]!.copy, i.val < r) : ∀ r < l.length,
    (placed l)[r]! = { l[r]! with start := (placed l)[r]!.start } ∧ (placed l)[r]!.start.val ≤ ((l.take r).map fun G => G.len.val + 1).sum :=
  fun r hr => let y := placedBy_spec blocks l (fun _ _ => blocks_le ..) hc r hr; ⟨y.1, y.2.1⟩
/-- The last stage of finish. -/
theorem ending_settles [Mode] (h : Firm c n) : Settles c (ending c).plan ∧ ∀ G ∈ (ending c).plan.regions.val, G.start.val + G.len.val < cap := by
  have := h.room; have := h.small
  have e : (ending c).plan.regions.val = placed c.plan.regions.val := vec_val (by rw [placed_by, placedBy_length]; omega)
  have l : (ending c).plan.regions.val.length = c.plan.regions.val.length := by rw [e, placed_by, placedBy_length]
  have p := placed_spec c.plan.regions.val fun r hr => (h.regions r hr).2.2.1
  have q (r) (hr : r < c.plan.regions.val.length) : region (ending c).plan r = { region c.plan r with start := (region (ending c).plan r).start } := by
    unfold region; rw [e]; exact (p r hr).1
  refine ⟨⟨⟨rfl, rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, l.ge, fun r hr => by rw [q r hr]; exact ⟨rfl, le_rfl, rfl⟩, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, l⟩, fun r hr => by rw [q r hr]⟩, fun G hG => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hG
  rw [← getElem!_pos _ r hr, e]
  rw [l] at hr
  have a := (p r hr).2
  have b := ((List.take_sublist (r + 1) c.plan.regions.val).map fun G => G.len.val + 1).sum_le_sum (by simp)
  rw [List.take_succ_eq_append_getElem hr, List.map_append, List.sum_append, ← getElem!_pos _ r hr] at b
  have := h.sums.2.1
  rw [(p r hr).1, Proof.cap_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b ⊢
  omega
theorem ending_stream [Mode] (h : Firm c n) {r : ℕ} (hr : r < c.plan.regions.val.length) :
    (region (ending c).plan r).stream = (region c.plan r).stream := by
  have := h.room
  unfold region
  rw [show (ending c).plan.regions.val = placed c.plan.regions.val from vec_val (by rw [placed_by, placedBy_length]; omega),
    (placed_spec _ (fun r hr => (h.regions r hr).2.2.1) r hr).1]

variable (h : Firm c n) (g : Core c) (s : Settles c P)
include h g s
omit g in
theorem settled_plain : P.firm = none := by simpa [h.plain] using s.wider.isSome
theorem Core.plain {R : ℕ} (hr : P.rounds = filed c.plan R) (hR : R < 2 ^ 32 ∧ ∀ t ∈ c.plan.steps.val, t.round.val ≤ R)
    (batch : if P.run then P.folds.val = [] ∧ P.link = none ∧ P.parties.outsiders.val = 0 ∧ P.checks.val.length < cap
      else P.checks.val = [] ∧ P.folds.val ≠ [])
    (rings : (∀ k ∈ P.checks.val, (k.folds.val.map (·.ring)).Sublist [.K, .F, .P26]) ∧ (P.folds.val.map (·.ring)).Sublist [.K, .F, .P26])
    {d : Program} {K} (ev : Even K d) (ed : d.plan = P) (gd : guards P &&& preparers P = guards P) : Plain P := by
  have hs := h.small
  have W := s.wider
  obtain ⟨e1, e2, e3, e4, e5⟩ := s.same
  have eR : rounds P = R := by rw [rounds, hr, filed_val _ hR.1]; simp
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := g.parties
  refine ⟨⟨⟨W.terms ▸ h.terms, ?_, ?_, fun w hw => W.nodeOk (e1 ▸ hw) (g.nodes w (e1 ▸ hw)), fun p hp => ?_, fun p hp => ?_,
    fun r h1 h2 => ?_⟩, batch, ⟨rings.1, 1#usize, by simp, by simp,
      rings.2.trans (.cons₂ _ (.cons₂ _ (.cons _ (.cons _ (.cons₂ _ (List.nil_sublist _))))))⟩, settled_plain h s, gd⟩,
    ed ▸ ⟨ev.covered, ev.steps, ev.folds, ev.checks⟩⟩
  · rw [W.preparers, W.parties, W.terms]
    refine ⟨p1, p2, p5.trans_le (within_card p3), fun a _ => ?_⟩
    rcases p7 with e | e | e
    · omega
    · exact full_set (Nat.left_le_or.trans_lt p1) e.2
    · cases e
  · have := h.room
    have : (c.plan.steps.val.map fun s => s.count.val).sum ≤ n := le_trans (List.sum_le_sum fun s _ => Nat.le_succ _) h.sums.1
    rw [eR, e1, e2, e3, e4, e5, Proof.cap_eq]
    omega
  · rw [e2] at hp
    have W' : Wider (tuned c.plan P.rounds 0#usize) P := { W with firm := by rw [fixed_tuned, W.firm] }
    have z := (g.steps p hp).1.served.form.small
    exact W'.stepOk le_rfl hp (fun k e => absurd e (z k)) Build.vec_nil g.nodes
      ((g.steps p hp).2.1 P.rounds _ (le_of_le_of_eq (hR.2 _ (mem_get hp)) eR.symm) fun k e => absurd e (z k))
  · rw [e3] at hp
    rw [W.shown hp]
    exact ⟨(g.publics _ (mem_get hp)).ok, by have := (h.shown hp).1; rw [Proof.cap_eq]; omega⟩
  · rw [eR] at h2
    have hl := h.steps_le
    rw [places, hr, filed_val _ hR.1, getElem!_pos _ _ (by simp; omega), s.step, e2]
    simp only [List.getElem_map, List.getElem_range']
    rw [vec_val (by rw [List.length_map]; exact (List.length_filter_le ..).trans_lt (by simp; omega)),
      show 1 + 1 * (r - 1) = r by omega]
    refine (List.map_map ..).trans ((List.map_congr_left fun p hp => ?_).trans (List.map_id _))
    exact word_val (by have := List.mem_range.1 (List.mem_of_mem_filter hp); omega)
omit g in
theorem settled_units : ∀ r < P.regions.val.length, (region P r).unit = .Word ∨ (region P r).unit = .String ∨ (region P r).unit = .Short :=
  fun r hr => by
    rw [s.same.2.2.2.2] at hr
    rw [(s.wider.parts hr).2.2.1]; exact (h.regions r hr).1.imp id (.imp id (·.resolve_right (nomatch ·.1)))
theorem settled_regions : ∀ G ∈ P.regions.val, G.slot.val < P.terms.slots.val ∧ G.len.val < n ∧ (∀ p V, G.family = .Known p V → p.val < 32) ∧
    (∀ i ∈ G.copy, (region P i.val).unit = G.unit) ∧ (P.run = false → G.«name».1.val = 0) := fun G hG => by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hG
  rw [Proof.region_eq hr]
  rw [s.same.2.2.2.2] at hr
  obtain ⟨y1, y2, y3, y4⟩ := g.regions.regions r hr
  obtain ⟨-, z1, z2, z3, -, z4, z5, -⟩ := s.wider.parts hr
  rw [z1, z2, z3, z4, z5, s.lens r hr, s.wider.terms, s.wider.run]
  exact ⟨y1, h.region_len (mem_get hr), y2, fun j hj => (s.wider.parts (((h.regions r hr).2.2.1 j hj).trans hr)).2.2.1.trans (y3 j hj),
    fun x => by rw [y4 x]; rfl⟩
omit g in
theorem no_second {w r a} (hw : w < P.nodes.val.length) : (node P w).op ≠ .Second r a := by
  rw [s.node]; exact h.secondless (mem_get (s.same.1 ▸ hw)) r a
theorem Core.drawable (hf : (P.folds.val.map (·.ring)).Sublist [.K, .F, .P26]) (hs : ∀ G ∈ P.regions.val, G.start.val < 2 ^ 50) :
    Drawable P := by
  have := h.room; have := h.small
  have u := settled_units h s
  have none : ∀ f ∈ P.folds.val, ∀ k, f.ring ≠ .L k := fun f m k e => by simpa [e] using hf.subset (List.mem_map_of_mem m)
  refine ⟨s.wider.terms ▸ h.terms, ?_, fun w hw => ?_, ⟨?_, ?_⟩, fun r hr => (u r hr).imp id (.imp id .inl), fun G hG => ?_,
    fun G hG => (settled_regions h g s G hG).2.2.2.1, fun r hr _ _ _ e => ?_, ?_, fun w w' _ _ _ _ hw _ e => absurd e (no_second h s hw)⟩
  · have := hf.length_le
    rw [s.same.1, s.same.2.2.2.2, Proof.cap_eq]
    simp only [List.length_map, List.length_cons, List.length_nil] at this
    omega
  · have x := s.wider.nodeOk (s.same.1 ▸ hw) (g.nodes w (s.same.1 ▸ hw))
    unfold PieceOk
    unfold NodeOk at x
    have z := fun r a => no_second h s (r := r) (a := a) hw
    cases e : (node P w).op <;> simp only [e] at x z ⊢
    · exact ⟨⟨x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩, x.1, x.2.2.2.2.2.2.2.2⟩
    · exact absurd rfl (z _ _)
  · rw [checkBits, settled_plain h s]
    refine Build.most_le fun x hx => ?_
    obtain ⟨f, m, rfl⟩ := List.mem_map.1 hx
    split
    · exact absurd ‹_› (none f m _)
    · omega
  · exact fun f m n e => absurd e (none f m n)
  · have x := settled_regions h g s G hG
    exact ⟨x.1, ⟨hs G hG, by rw [Proof.cap_eq]; omega⟩, x.2.2.1⟩
  · rcases u r hr with x | x | x <;> rw [x] at e <;> cases e
  · rw [s.node, s.same.1]; exact g.order
theorem Core.drawOk (hb : P.run = false) (hs : ∀ G ∈ P.regions.val, G.start.val + G.len.val < cap) : DrawOk P := by
  have u := settled_units h s
  refine ⟨fun r hr => (u r hr).imp id (.imp id .inl), fun G hG => ?_, fun G hG => (settled_regions h g s G hG).2.2.2.1,
    fun r hr _ _ _ e => ?_, ?_, fun w w' _ _ _ _ hw _ e => absurd e (no_second h s hw)⟩
  · have x := settled_regions h g s G hG
    exact ⟨x.2.2.2.2 hb, x.1, hs G hG, x.2.2.1⟩
  · rcases u r hr with x | x | x <;> rw [x] at e <;> cases e
  · rw [s.node, s.same.1]; exact g.order

end Refine.SeedEngine.Batch.Full
