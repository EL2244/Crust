import Refine.SeedEngine.Proof.Program.Closed.Link
import Refine.SeedEngine.Proof.Program.Closed.Check
import Refine.SeedEngine.Proof.Program.Kinds
/-! # The stages of finish up to the check -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' c'' : Program} {n : ℕ}

/-- The same program with another slot, first own wire, round of weights and mark. -/
def retag (c : Program) (s x y : Usize) (b : Bool) : Program := { c with slot := s, plan.own_wires := x, plan.weighed := y, refused := b }
theorem Sound.retag (h : Sound c n) {s} (x y b) (hs : s.val < c.plan.terms.slots.val) : Sound (retag c s x y b) n :=
  ⟨h.small, h.terms, h.modes, hs, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions,
    h.stars, h.wide, h.picks, h.kind⟩
theorem Core.retag (g : Core c) (s x y b) : Core (retag c s x y b) :=
  ⟨g.parties, g.nodes, g.steps, g.regions, g.order, g.owned, g.shown, g.masks, g.second⟩
theorem Rest.retag (g : Rest c) (s x y b) : Rest (retag c s x y b) := ⟨g.lines, g.forms, g.ties, g.numbers⟩
theorem Inv.retag (h : Inv c n) {s} (x y) {b} (hs : s.val < c.plan.terms.slots.val) (hb : b = false → c.refused = false) :
    Inv (retag c s x y b) n := ⟨h.1.retag x y b hs, fun ok => ⟨(h.2 (hb ok)).1.retag .., (h.2 (hb ok)).2.retag ..⟩⟩
theorem Tied.retag (h : Tied c) (s x y b) : Tied (retag c s x y b) :=
  ⟨⟨h.ok.link, h.ok.lengths, h.ok.ties, h.ok.numbers, fun d hd => let e := h.ok.dealers d hd
    ⟨e.numbers, e.moduli, e.sums, e.depth, e.list, e.rows⟩⟩, h.flow, h.dealt⟩

/-- What finish keeps of the caller's program. -/
structure Kept (c c' : Program) : Prop where
  ext : Extends c c'
  nodes : c.plan.nodes.val <+: c'.plan.nodes.val
  same : c'.plan.ties = c.plan.ties ∧ c'.plan.numbers = c.plan.numbers ∧ c'.plan.factors = c.plan.factors
  later : ∀ s ∈ c'.plan.steps.val.drop c.plan.steps.val.length, (∀ w ∈ s.mask.toList ++ s.out.toList, c.plan.nodes.val.length ≤ w.val) ∧
    ∀ u ∈ s.public.toList ++ s.voids.toList, c.plan.publics.val.length ≤ u.val
theorem Grown.kept (h : Grown c c') : Kept c c' := ⟨h.ext, h.nodes, ⟨h.same.1, h.same.2.1, h.same.2.2.1⟩, h.later⟩
theorem Kept.retag (c : Program) (s x y) {b} (hb : b = false → c.refused = false) : Kept c (retag c s x y b) :=
  let e := Extends.refl c
  ⟨⟨e.fixed, e.nodes, e.has, e.lists, e.regions, hb⟩, List.prefix_rfl, ⟨rfl, rfl, rfl⟩, by simp [Build.retag]⟩
theorem Kept.trans (h : Kept c c') (h' : Kept c' c'') : Kept c c'' := by
  refine ⟨h.ext.trans h'.ext, h.nodes.trans h'.nodes, ⟨h'.same.1.trans h.same.1, h'.same.2.1.trans h.same.2.1,
    h'.same.2.2.trans h.same.2.2⟩, fun s hs => ?_⟩
  obtain ⟨t, ht⟩ := h'.ext.lists.1
  have l1 := h.ext.lists.1.length_le
  have l2 := h.nodes.length_le
  have l3 := h.ext.lists.2.1.length_le
  rw [← ht, List.drop_append_of_le_length l1, List.mem_append] at hs
  rcases hs with hs | hs
  · exact h.later s hs
  · have := h'.later s (by rw [← ht]; simpa using hs)
    exact ⟨fun w hw => l2.trans (this.1 w hw), fun u hu => l3.trans (this.2 u hu)⟩

theorem opening_eq (c : Program) : opening c = retag c 0#usize (word c.plan.nodes.val.length) c.plan.weighed c.refused := rfl
theorem weigh_eq (c : Program) : weigh c = retag c c.slot c.plan.own_wires (word (weighedOf c)) (weigh c).refused := rfl
theorem weigh_ok (h : (weigh c).refused = false) : c.refused = false := ((need_refused ..).1 h).1
theorem opening_inv (h : Inv c n) : Inv (opening c) n := h.retag _ _ (by have := h.1.terms.2.2.2.2.1; exact this) id
theorem weigh_inv (h : Inv c n) : Inv (weigh c) n := h.retag _ _ h.1.slot weigh_ok

theorem readyOf_le (h : Sound c n) {f : Form} (hf : ∀ w ∈ reads f, w < c.plan.nodes.val.length) : readyOf c f ≤ n :=
  most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hf w hw)).2.2.1
theorem weighedOf_le (h : Sound c n) : weighedOf c ≤ n + 1 := by
  refine max_le (max_le (by omega) (most_le fun x hx => ?_)) (most_le fun x hx => ?_)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact (h.steps s (List.mem_of_mem_filter hs)).1.trans (Nat.le_succ _)
  · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
    exact (readyOf_le h (h.lines L hL).2.2.2.2.1).trans (Nat.le_succ _)
theorem round_le_weighed {s : Step} (hs : s ∈ c.plan.steps.val) (hk : ∀ v, s.kind ≠ .Loose v) : s.round.val ≤ weighedOf c :=
  le_max_of_le_left (le_max_of_le_right (le_most (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, by simpa using hk⟩, rfl⟩)))
theorem ready_le_weighed {L : Line} (hL : L ∈ c.plan.lines.val) {w : ℕ} (hw : w ∈ reads L.form) :
    (node c.plan w).ready.val ≤ weighedOf c :=
  le_max_of_le_right ((show _ ≤ readyOf c L.form from le_most (List.mem_map.2 ⟨w, hw, rfl⟩)).trans
    (le_most (List.mem_map.2 ⟨L, hL, rfl⟩)))
/-- No place that the caller or the link adds lies in a ring that serves checks alone. -/
def Outer (c : Program) : Prop := ∀ s ∈ c.plan.steps.val, ¬ Inner s.ring
theorem Built.outer (h : Built c n) (ok : c.refused = false) : Outer c := by
  induction h with
  | new t p m => intro s hs; rw [show (Build.new t p).plan.steps.val = [] from vec_nil] at hs; cases hs
  | pack _ _ ih => exact ih ok
  | @call c n m x h hx h1 h2 ih =>
    have may : May c x := ⟨n, h, hx, by omega⟩
    have old := ih (may.extends.refused ok)
    have new {d : Program} {p s} (a : Placed c d p s) (b : ¬ Inner s.ring) : Outer d := fun t ht => (a.mem ht).elim (old t) (· ▸ b)
    have same := may.steps
    have r : ¬ Inner .Residue := by simp [Inner]
    cases x <;> simp only [Call.next] at *
    case input j ring k t =>
      obtain ⟨-, ⟨_, _, a⟩, b⟩ := input_effect may
      exact new a (not_inner ((b.1 ok).2.1.imp id .inl))
    case keep f U t => obtain ⟨-, ⟨_, _, a⟩, b⟩ := keep_effect may; exact new a (b.1 ok).2.1.2.2.2.1
    case «open» f U t => obtain ⟨-, a, b⟩ := open_effect may; exact new a (b.1 ok).2.1.2.2.2.1
    case loose ring k v U t => obtain ⟨_, -, -, a, b⟩ := loose_effect may; exact new a (not_inner (.inr (.inr (b.1 ok).2.1)))
    case sum U k t => exact new (placed_last h.sound (told_steps ..)) r
    case cut U k y t => exact new (placed_last h.sound rfl) r
    case note j k t => exact new (placed_last h.sound rfl) r
    case keepUnder f U t w => obtain ⟨-, -, -, a, b⟩ := keepUnder_effect may; exact new a (b.1 ok).2.1.1.2.2.2.1
    all_goals exact fun s hs => old s (same ▸ hs)
/-- A place with a form is no loose place. -/
theorem Core.not_loose (g : Core c) (h : Sound c n) {s : Step} (hs : s ∈ c.plan.steps.val) (hr : ¬ Inner s.ring) {f} (hf : f ∈ s.form) (v) :
    s.kind ≠ .Loose v := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  have hr' := (h.steps _ hs).1
  have hm := h.small
  have := g.steps p hp (vec (List.replicate n (vec []))) c.plan.folds (by
    rw [vec_val (by simp; omega), List.length_replicate, ← Proof.step_eq hp]; exact hr') fun k e => absurd (.inl ⟨k, Proof.step_eq hp ▸ e⟩) hr
  intro e
  rw [Proof.step_eq hp] at e hf
  have k := this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  change match (step c.plan p).kind with
    | .Input j => _ | .Note j => _ | .Kept => _ | .Open => _ | .Loose t => _ ∧ _ ∧ (step c.plan p).form = none ∧ _ | .Sum => _ | .Cut k => _ at k
  rw [e] at k
  rw [k.2.2.1] at hf
  cases hf

theorem mapM_wide {α β : Type} (f : α → Makes β) (hf : ∀ x c, (f x c).2.wide = c.wide) (l : List α) (c : Program) :
    (l.mapM f c).2.wide = c.wide := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => rw [mapM_cons_run]; exact (ih _).trans (hf x c)
theorem link_wide (c : Program) : (link c).2.wide = c.wide := by
  have coin (t c) : (coin t c).2.wide = c.wide := rfl
  rw [link_eq]
  dsimp only
  rw [mapM_wide, coin, mapM_wide, coin, mapM_wide]
  · exact fun _ _ => by simp only [nuOf, run_bind, run_pure, input, listed', masked_wide, need_wide, source, drawn_wide]
  · exact fun _ _ => by simp only [sumsOf, run_bind, run_pure, input, listed', masked_wide, need_wide, told_wide]
  · exact fun _ _ => by
      rw [dealer_eq]
      simp only [listed', given, newNode_eq, addLine_wide, addNode_wide, masked_wide, need_wide]
/-- After the link. -/
theorem linked_of (h : Inv c n) (hn : n < 2 ^ 31) (u : Unclosed c) (ho : c.refused = false → Outer c ∧ Zoned c.plan) : let d := linked (opening c)
    Inv d (n + 2 ^ 20) ∧ Kept c d ∧ d.slot.val = 0 ∧ d.plan.own_wires.val = c.plan.nodes.val.length ∧ d.plan.folds.val = [] ∧ NoBlind d ∧
      d.plan.link.map (·.after.val) = (if c.plan.ties.val = [] then none else some (afterOf c.plan)) ∧
      (d.refused = false → c.plan.ties.val ≠ [] → c.plan.numbers.val ≠ [] → Tied d ∧ afterOf c.plan + 4 ≤ weighedOf d) ∧
      (c.plan.ties.val = [] → d = opening c) ∧ (d.refused = false → Outer d ∧ Zones (fun _ => False) d) ∧ d.wide = c.wide := by
  have i0 := opening_inv h
  have k0 : Kept c (opening c) := Kept.retag c _ _ _ id
  have ow : (opening c).plan.own_wires.val = c.plan.nodes.val.length := word_val (by have := h.1.lengths.1; omega)
  have z0 (ok : c.refused = false) : Outer (opening c) ∧ Zones (fun _ => False) (opening c) :=
    ⟨(ho ok).1, (ho ok).2.of_eq rfl rfl, fun G a b => by rcases u.2.2 G a with e | e <;> rw [e] at b <;> cases b⟩
  unfold linked
  by_cases e : c.plan.ties.val = []
  · rw [if_neg (show ¬ (opening c).plan.ties.val ≠ [] from not_not.2 e)]
    exact ⟨i0.mono (by omega) (by omega), k0, rfl, ow, u.2.1, u.2.2, by rw [if_pos e]; exact congrArg _ u.1, fun _ a => absurd e a,
      fun _ => rfl, z0, rfl⟩
  · rw [if_pos (show (opening c).plan.ties.val ≠ [] from e)]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := link_spec i0 hn.le u.2.2 rfl
    exact ⟨a1, k0.trans a2.kept, by rw [a2.same.2.2.2.2.2.2]; rfl, by rw [a2.same.2.2.2.2.1]; exact ow, by rw [a3]; exact u.2.1, a4,
      by rw [if_neg e]; exact a5, fun ok _ hn => a6 ok hn, fun a => absurd a e,
      fun ok => let z := z0 (a2.ext.refused ok); ⟨fun s hs => (a8 s hs).elim (z.1 s) not_inner, a7 _ z.2⟩, link_wide _⟩
theorem linked_spec (h : Built c n) : type_of% (linked_of h.inv h.lt h.unclosed fun ok => ⟨h.outer ok, h.zoned ok⟩) :=
  linked_of h.inv h.lt h.unclosed fun ok => ⟨h.outer ok, h.zoned ok⟩

/-- The program e after the checks on d in the rings of D, each with its ring of small values. -/
structure Sofar (d e : Program) (m top : ℕ) (D : List (Ring × Ring)) : Prop where
  inv : Inv e m
  grown : Grown d e
  link : e.plan.link = d.plan.link
  lines : e.plan.lines = d.plan.lines
  steps : ∀ s ∈ e.plan.steps.val, s ∈ d.plan.steps.val ∨ s.form = none ∧ s.round.val ≤ top ∧ ∃ f ∈ e.plan.folds.val, f.ring = s.ring
  folds : ∃ F, e.plan.folds.val = d.plan.folds.val ++ F ∧ (F.map (·.ring)).Sublist (D.map (·.2)) ∧ (e.refused = false → ∀ f ∈ F, Folded e f)
  passes : d.refused = false → e.refused = false
  covers : ∀ p ∈ D, linesIn d.plan p.1 ++ linesIn d.plan p.2 ≠ [] → ∃ f ∈ e.plan.folds.val, f.ring = p.2
  zones : Zones (fun _ => False) d → Zones (· ∈ D.map fun p => unitOf p.2) e
theorem Sofar.refl (h : Inv c n) (top : ℕ) : Sofar c c n top [] :=
  ⟨h, .refl c, rfl, rfl, fun _ => .inl, ⟨[], by simp, by simp, by simp⟩, id, nofun, fun z => z.mono fun _ => False.elim⟩
theorem Sofar.check {d e : Program} {m k levels : ℕ} {D} (s : Sound d k) (x : Sofar d e m (d.plan.weighed.val + levels + 1) D) {small whole pack}
    (hw : Pair small whole pack) (hm : m ≤ 2 ^ 31 + 2 ^ 23) (h1 : d.plan.weighed.val ≤ m)
    (h2 : (blocksIn d.plan small whole pack 0).length ≤ levels) (h3 : levels ≤ 66) (hu : unitOf whole ∉ D.map fun p => unitOf p.2) :
    Sofar d (check small whole pack levels e) (m + 2 ^ 20) (d.plan.weighed.val + levels + 1) (D ++ [(small, whole)]) := by
  have w : e.plan.weighed = d.plan.weighed := x.grown.same.2.2.2.2.2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := check_spec hw x.inv hm (w ▸ h1) (by rw [blocksIn_same s x.grown.ext x.lines]; exact h2) h3
  rw [w] at a5
  rw [linesIn_same x.lines, linesIn_same x.lines] at a6
  generalize Build.check small whole pack levels e = y at *
  obtain ⟨F, f1, f2, f3⟩ := x.folds
  have sub : e.plan.folds.val ⊆ y.plan.folds.val := by rcases a6 with ⟨rfl, -⟩ | ⟨f, q, -⟩ <;> simp [*]
  refine ⟨a1, x.grown.trans a2, a3.trans x.link, a4.trans x.lines, fun t ht => ?_, ?_, fun ok => a7 (x.passes ok), fun p hp o => ?_,
    fun z => (a8 _ (x.zones z) hu).mono fun u q => by simpa using q⟩
  · rcases a5 t ht with o | o
    · exact (x.steps t o).imp_right fun ⟨p, q, f, r, v⟩ => ⟨p, q, f, sub r, v⟩
    · rcases a6 with ⟨rfl, -⟩ | ⟨f, q, r, -⟩
      · exact x.steps t ht
      · exact .inr ⟨o.1, o.2.1, f, by simp [q], r.trans o.2.2.symm⟩
  · rcases a6 with ⟨rfl, -⟩ | ⟨f, q, r, v⟩
    · exact ⟨F, f1, f2.trans (by simp), f3⟩
    · refine ⟨F ++ [f], by rw [q, f1, List.append_assoc], by simpa [r] using f2.append_right [whole], fun ok g hg => ?_⟩
      rcases List.mem_append.1 hg with o | o
      · exact (f3 (a2.ext.refused ok) g o).mono x.inv.1 (x.inv.2 (a2.ext.refused ok)).1 a2 a4
      · exact List.mem_singleton.1 o ▸ v ok
  · rcases List.mem_append.1 hp with q | q
    · exact (x.covers p q o).imp fun f a => ⟨sub a.1, a.2⟩
    · obtain rfl := List.mem_singleton.1 q
      rcases a6 with ⟨-, q⟩ | ⟨f, q, r, -⟩
      · exact absurd q o
      · exact ⟨f, by simp [q], r⟩
theorem levelsOf_le (c : Program) : levelsOf c ≤ 66 :=
  max_le (max_le (max_le (blocksIn_le ..) (blocksIn_le ..)) (max_le (blocksIn_le ..) (blocksIn_le ..))) (blocksIn_le ..)
theorem bitsOf_ok (h : Sound c n) : 1 ≤ (bitsOf c).val ∧ (bitsOf c).val ≤ 41 := by
  unfold bitsOf
  cases e : c.wide with
  | none => simp only [Option.getD_none]; split <;> simp
  | some b => exact h.wide b e
theorem checked_spec (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 21) (hw : c.plan.weighed.val ≤ n) :
    Sofar c (checked c) (n + 5 * 2 ^ 20) (c.plan.weighed.val + levelsOf c + 1)
      [(.Bit, .K), (.Residue, .F), (.Z (bitsOf c), .L (bitsOf c)), (.P, .Six), (.Large, .Large6)] := by
  have l := levelsOf_le c
  have a := (Sofar.refl h _).check h.1 (.inl ⟨rfl, rfl, rfl⟩) (by omega) hw (((le_max_left ..).trans (le_max_left ..)).trans (le_max_left ..)) l nofun
  have b := a.check h.1 (.inr (.inl ⟨rfl, rfl, rfl⟩)) (by omega) (by omega)
    (((le_max_right ..).trans (le_max_left ..)).trans (le_max_left ..)) l (by simp [unitOf])
  have d := b.check h.1 (.inr (.inr (.inl ⟨_, rfl, rfl, rfl, bitsOf_ok h.1⟩))) (by omega) (by omega)
    (((le_max_left ..).trans (le_max_right ..)).trans (le_max_left ..)) l
    (by simp [unitOf])
  have e := d.check h.1 (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))) (by omega) (by omega)
    (((le_max_right ..).trans (le_max_right ..)).trans (le_max_left ..)) l (by simp [unitOf])
  have g := e.check h.1 (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))) (by omega) (by omega) (le_max_right ..) l (by simp [unitOf])
  exact (show n + 2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 20 = n + 5 * 2 ^ 20 by omega) ▸ g

/-- After the weights are fixed no line lies in a ring that serves checks alone, and the check ring over 2^n is wide enough. -/
theorem weigh_lines (h : Inv c n) (ok : (weigh c).refused = false) {L : Line} (hL : L ∈ c.plan.lines.val) :
    ¬ Inner L.ring ∧ ∀ k, L.ring = .Z k → k.val ≤ (bitsOf (weigh c)).val := by
  have y := ((need_refused ..).1 ok).2 L hL
  have F := ((h.2 (weigh_ok ok)).2.lines L hL).2
  refine ⟨?_, fun k e => ?_⟩
  · split at F
    · have := (F.2.1.2.2 _ (get_mem (List.length_pos_iff.2 (h.1.lines L hL).2.2.2.1))).2.1
      exact this ▸ y.1.2.1
    · rw [F.1]; simp [Inner]
  · have r := (h.1.lines L hL).1
    rw [e] at r
    have : k.val ≤ 41 := by rcases r with a | ⟨j, a | a, d⟩ | a | a | a | a <;> first | (cases a; exact d.2) | (simp [PlainRing] at a; done)
    unfold bitsOf
    cases w : (weigh c).wide with
    | some b => exact y.2 k e b w
    | none =>
      simp only [Option.getD_none]
      split <;> rename_i x
      · exact this
      · exact not_lt.1 fun q => x ⟨L, hL, k, e, q⟩
theorem checkBits_eq {P : Plan} (hn : P.firm = none) {b : Usize} (h : (P.folds.val.map (·.ring)).Sublist [.K, .F, .L b, .Six, .Large6]) {f} (hf : f ∈ P.folds.val) {k}
    (e : f.ring = .L k) : k = b ∧ k.val = checkBits P := by
  have all : ∀ g ∈ P.folds.val, ∀ j, g.ring = .L j → j = b := fun g hg j q => by
    simpa [q] using h.subset (List.mem_map_of_mem (f := (·.ring)) hg)
  obtain rfl := all f hf k e
  rw [checkBits, hn]
  refine ⟨rfl, le_antisymm (le_most (List.mem_map.2 ⟨f, hf, by rw [e]⟩)) (most_le fun x hx => ?_)⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  split
  · rename_i j q; exact (congrArg (·.val) (all g hg j q)).le
  · exact Nat.zero_le _

/-- Places with forms and the wires of lines stand when the rows are weighed. -/
theorem stand_weighed {d e : Program} (i1 : Inv d n) (hn : n < 2 ^ 31 + 2 ^ 21) (b1 : NoBlind d) (z1 : Outer d) (ok : (weigh d).refused = false)
    (g : Grown (weigh d) e) (n4 : e.plan.lines = d.plan.lines) (p4 : ∀ s ∈ e.plan.steps.val, s ∈ d.plan.steps.val ∨ s.form = none) :
    (∀ s ∈ e.plan.steps.val, ∀ f ∈ s.form, s.round.val ≤ e.plan.weighed.val) ∧
    ∀ L ∈ e.plan.lines.val, (∀ w ∈ reads L.form ++ L.wire.toList.map (·.val), Stays e w e.plan.weighed.val) ∧
      ∀ u ∈ L.public, ∃ s ∈ e.plan.steps.val, s.kind = .Open ∧ s.public = some u ∧ s.round.val ≤ e.plan.weighed.val := by
  have w1 := weighedOf_le i1.1
  have w4 : e.plan.weighed.val = weighedOf d := by rw [g.same.2.2.2.2.2.1]; exact word_val (by omega)
  rw [w4]
  refine ⟨fun s hs f hf => ?_, fun L hL => ?_⟩
  · rcases p4 s hs with hs | e
    · exact round_le_weighed (c := d) hs ((i1.2 (weigh_ok ok)).1.not_loose i1.1 hs (z1 s hs) hf)
    · rw [e] at hf; cases hf
  · rw [n4] at hL
    obtain ⟨c2, r2⟩ := (weigh_inv i1).2 ok
    have F := r2.lines L hL
    refine ⟨fun w hw => Stays.mono c2 g (Stays.of c2 b1 (F.1 w hw) ?_), fun u hu => ?_⟩
    · rcases List.mem_append.1 hw with hw | hw
      · exact ready_le_weighed (c := d) hL hw
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
        have ha : a ∈ L.wire := by simpa using ha
        have := F.2
        split at this
        · exact (this.2.2.1 a ha).2
        · rw [this.2.2.2.1] at ha; cases ha
    · have := F.2
      split at this
      · obtain ⟨s, hs, e1, e2⟩ := (this.2.2.2 u hu).2
        exact ⟨s, g.ext.lists.1.subset hs, e1, e2, round_le_weighed (c := d) hs (by simp [e1])⟩
      · rw [this.2.2.2.2.1] at hu; cases hu

/-- What stands after the checks. -/
structure Staged (c d : Program) : Prop where
  inv : Inv d (2 ^ 31 + 2 ^ 23)
  kept : Kept c d
  own : d.plan.own_wires.val = c.plan.nodes.val.length
  link : d.plan.link.map (·.after.val) = if c.plan.ties.val = [] then none else some (afterOf c.plan)
  weighed : 1 ≤ d.plan.weighed.val ∧ d.plan.weighed.val < 2 ^ 31 + 2 ^ 22
  rings : ∃ n : Usize, 1 ≤ n.val ∧ n.val ≤ 41 ∧ (d.plan.folds.val.map (·.ring)).Sublist [.K, .F, .L n, .Six, .Large6]
  covers : d.refused = false → ∀ L ∈ d.plan.lines.val, ∃ f ∈ d.plan.folds.val, match L.ring with
    | .Bit | .K => f.ring = .K
    | .Z n => ∃ b, f.ring = .L b ∧ n.val ≤ b.val
    | .P => f.ring = .Six
    | .Large => f.ring = .Large6
    | _ => f.ring = .F
  tied : d.refused = false → c.plan.ties.val ≠ [] → c.plan.numbers.val ≠ [] → Tied d ∧ afterOf c.plan + 4 ≤ d.plan.weighed.val
  folded : d.refused = false → ∀ f ∈ d.plan.folds.val, Folded d f
  checks : d.refused = false → ∀ f ∈ d.plan.folds.val, match f.ring with
    | .K => Check.FoldsOk Check.checkK d.plan f
    | .L n => Check.WideOk d.plan f n.val
    | .Six => Check.FoldsOk Check.checkSix d.plan f ∧ f.further.val = []
    | .Large6 => Check.FoldsOk Check.checkLarge d.plan f ∧ f.further.val = [] ∧ f.whole.val = []
    | _ => Check.FoldsOk Check.checkF d.plan f
  forms : d.refused = false → ∀ s ∈ d.plan.steps.val, ∀ f ∈ s.form, s.round.val ≤ d.plan.weighed.val
  lines : d.refused = false → ∀ L ∈ d.plan.lines.val, (∀ w ∈ reads L.form ++ L.wire.toList.map (·.val), Stays d w d.plan.weighed.val) ∧
    ∀ u ∈ L.public, ∃ s ∈ d.plan.steps.val, s.kind = .Open ∧ s.public = some u ∧ s.round.val ≤ d.plan.weighed.val
  zoned : d.refused = false → Zoned d.plan
  bits : d.refused = false → ∀ s ∈ d.plan.steps.val, ∀ n, s.ring = .L n → n.val = checkBits d.plan ∧
    (s.slot.val ≠ 0 → ∃ F ∈ d.plan.folds.val, F.by_slot.val ≠ [])
  even : Code.Even false false True d
  kind : kindOf d.plan = kindOf c.plan ∧ (d.refused = false → Watched d.plan)

theorem staged (h : Built c n) : Staged c (checked (weigh (linked (opening c)))) := by
  have hn := h.lt
  obtain ⟨i1, k1, s1, o1, f1, b1, l1, t1, -, z1, -⟩ := linked_spec h
  have ew := (Code.even_of h).weighed
  have ec := ew.checked
  have kd : kindOf _ = _ := (OfKind.refl c).weighed.checked.2
  generalize linked (opening c) = d at *
  have w1 := weighedOf_le i1.1
  have wv : (weigh d).plan.weighed.val = weighedOf d := word_val (by omega)
  have i2 : Inv (weigh d) (n + 2 ^ 20 + 1) := (weigh_inv i1).mono (by omega) (by omega)
  have k2 : Kept d (weigh d) := Kept.retag d _ _ _ weigh_ok
  obtain ⟨i4, g, l4, n4, p4, ⟨F, e4, r4, q4⟩, -, c4, z4⟩ := checked_spec i2 (by omega) (by omega)
  have bo := bitsOf_ok i2.1
  have wl := fun ok L => @weigh_lines d _ i1 ok L
  generalize bitsOf (weigh d) = b at *
  generalize checked (weigh d) = d4 at *
  obtain rfl : F = d4.plan.folds.val := by rw [e4, show (weigh d).plan.folds.val = [] from f1]; rfl
  have w4 : d4.plan.weighed.val = weighedOf d := by rw [g.same.2.2.2.2.2.1, wv]
  have ok2 (ok : d4.refused = false) : (weigh d).refused = false := g.ext.refused ok
  have n5 : d4.plan.lines = d.plan.lines := n4
  have sw (ok) := stand_weighed i1 (by omega) b1 (z1 (weigh_ok (ok2 ok))).1 (ok2 ok) g n5 fun s hs => (p4 s hs).imp_right And.left
  refine ⟨i4.mono (by omega) (by omega), (k1.trans k2).trans g.kept, by rw [g.same.2.2.2.2.1]; exact o1, by rw [l4]; exact l1,
    by rw [w4]; exact ⟨le_max_of_le_left (le_max_left ..), by omega⟩, ⟨b, bo.1, bo.2, r4⟩, fun ok L hL => ?_, fun ok a b => ?_, q4,
    fun ok f hf => ?_, fun ok s hs f hf => ?_, fun ok L hL => ?_, fun ok => 
      let z := (z1 (weigh_ok (ok2 ok))).2; (z4 ⟨z.1.of_eq rfl rfl, z.2⟩).1,
    fun ok s hs k e => ?_, ec, kd, fun ok => let x := ((k1.trans k2).trans g.kept).ext; (h.watched (x.refused ok)).of kd x.fixed.2⟩
  · rw [n5] at hL
    have y := wl (ok2 ok) L hL
    have pr := (i1.1.lines L hL).1
    obtain ⟨i, hi, rfl⟩ := mem_get hL
    have mem {p : Ring × Ring} (hp : p ∈ [(Ring.Bit, Ring.K), (.Residue, .F), (.Z b, .L b), (.P, .Six), (.Large, .Large6)])
        (m : i ∈ linesIn d.plan p.1 ∨ i ∈ linesIn d.plan p.2) := c4 p hp (List.ne_nil_of_mem (List.mem_append.2 m))
    change ¬ Inner (line d.plan i).ring ∧ ∀ k, (line d.plan i).ring = _ → _ at y
    change RingOk (line d.plan i).ring at pr
    change ∃ f ∈ _, match (line d.plan i).ring with | .Bit | .K => _ | .Z n => _ | .P => _ | .Large => _ | _ => _
    have self := (mem_linesIn' (a := (line d.plan i).ring)).2 ⟨hi, .inl rfl⟩
    rcases pr with (e | e | e | e) | ⟨k, e | e, -⟩ | e | e | e | e <;> rw [e] at self ⊢
    · exact mem (p := (.Bit, .K)) (by simp) (.inl self)
    · exact mem (p := (.Residue, .F)) (by simp) (.inl self)
    · exact mem (p := (.Bit, .K)) (by simp) (.inr self)
    · exact mem (p := (.Residue, .F)) (by simp) (.inr self)
    · obtain ⟨f, a, q⟩ := mem (p := (.Z b, .L b)) (by simp) (.inl (mem_linesIn'.2 ⟨hi, .inr ⟨⟨k, e⟩, b, rfl⟩⟩))
      exact ⟨f, a, b, q, y.2 k e⟩
    · exact absurd (.inl ⟨k, e⟩) y.1
    · exact mem (p := (.P, .Six)) (by simp) (.inl self)
    · exact absurd (.inr (.inl e)) y.1
    · exact mem (p := (.Large, .Large6)) (by simp) (.inl self)
    · exact absurd (.inr (.inr e)) y.1
  · obtain ⟨t, a⟩ := t1 (weigh_ok (ok2 ok)) a b
    exact ⟨Tied.mono (i2.2 (ok2 ok)).1 g l4 (t.retag ..), by rw [w4]; exact a⟩
  · obtain ⟨small, pack, lv, p, x⟩ := (q4 ok f hf).ok
    obtain ⟨c5, r5⟩ := i4.2 ok
    have hi : ∀ L ∈ d4.plan.lines.val, ¬ Inner L.ring := fun L hL => (wl (ok2 ok) L (n5 ▸ hL)).1
    rcases p with ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨k, rfl, e, rfl, a⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ <;> rw [e]
    · exact Laid.foldsOk (C := Check.checkK) i4.1 (fun _ _ => .inl (ec.flat trivial)) r5 hi (.inl ⟨rfl, rfl⟩) (by decide) e x
    · exact Laid.foldsOk (C := Check.checkF) i4.1 (fun _ _ => .inl (ec.flat trivial)) r5 hi (.inr (.inl ⟨rfl, rfl⟩)) (by decide) e x
    · obtain ⟨rfl, -⟩ := checkBits_eq i4.1.kind.1 r4 hf e
      exact x.wideOk i4.1 (ec.flat trivial) c5 r5 hi a.1 (fun L hL => (wl (ok2 ok) L (n5 ▸ hL)).2) e
    · exact ⟨Laid.foldsOk (C := Check.checkSix) i4.1 (fun _ _ => .inl (ec.flat trivial)) r5 hi (.inr (.inr (.inl ⟨rfl, rfl⟩))) (by decide) e x, x.further.2.1 (.inl e)⟩
    · refine ⟨Laid.foldsOk (C := Check.checkLarge) i4.1 (fun _ _ => .inl (ec.flat trivial)) r5 hi (.inr (.inr (.inr ⟨rfl, rfl⟩))) (by decide) e x, x.further.2.1 (.inr e), ?_⟩
      have none : linesIn d4.plan .Large6 = [] := List.eq_nil_iff_forall_not_mem.2 fun i m =>
        let y := (mem_linesIn (by simp [Binary])).1 m; hi _ (line_mem y.1) (.inr (.inr y.2))
      simpa [nats, e, none] using x.lines.2
  · exact (sw ok).1 s hs f hf
  · exact (sw ok).2 L hL
  · rcases p4 s hs with hs' | ⟨o, -, f, hf, q⟩
    · exact absurd (.inl ⟨k, e⟩) ((z1 (weigh_ok (ok2 ok))).1 s hs')
    · exact ⟨(checkBits_eq i4.1.kind.1 r4 hf (q.trans e)).2, fun a => absurd (congrArg (·.val) ((ec.steps s hs).2.2 trivial o)) a⟩

end Refine.SeedEngine.Batch.Build
