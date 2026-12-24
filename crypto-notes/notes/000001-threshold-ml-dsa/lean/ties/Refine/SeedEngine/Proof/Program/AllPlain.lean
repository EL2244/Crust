import Refine.SeedEngine.Proof.Program.Good
import Refine.SeedEngine.Proof.Program.Turns
/-! # A program whose wires lie on fields has all its parts on fields -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

structure AllPlain (c : Program) : Prop where
  nodes : ∀ x ∈ c.plan.nodes.val, PlainRing x.ring
  steps : ∀ x ∈ c.plan.steps.val, PlainRing x.ring
  publics : ∀ x ∈ c.plan.publics.val, PlainRing x.ring
  lines : ∀ x ∈ c.plan.lines.val, PlainRing x.ring
  regions : ∀ G ∈ c.plan.regions.val, G.unit = .Word ∨ G.unit = .String

variable {c : Program} {ring : Ring}
theorem mem_vec {α : Type} {l : List α} {x : α} (h : x ∈ (vec l).val) : x ∈ l := by
  unfold vec at h
  split at h
  · rwa [alloc.vec.Vec.from_val] at h
  · cases h
theorem all_snoc {α : Type} {v : alloc.vec.Vec α} {y : α} {p : α → Prop} (h : ∀ x ∈ v.val, p x) (hy : p y) : ∀ x ∈ (snoc v y).val, p x :=
  fun x hx => (List.mem_append.1 (mem_vec hx)).elim (h x) fun o => List.mem_singleton.1 o ▸ hy
namespace AllPlain
variable (a : AllPlain c)
include a
theorem need (p : Prop) : AllPlain (need c p) := ⟨a.1, a.2, a.3, a.4, a.5⟩
theorem addNode {x : Node} (h : PlainRing x.ring) : AllPlain (addNode x c).2 := ⟨all_snoc a.1 h, a.2, a.3, a.4, a.5⟩
theorem addShown (h : PlainRing ring) (k r b) : AllPlain (addShown ring k r b c).2 := ⟨a.1, a.2, all_snoc a.3 h, a.4, a.5⟩
theorem addStep {s : Step} (h : PlainRing s.ring) : AllPlain (addStep s c).2 := ⟨a.1, all_snoc a.2 h, a.3, a.4, a.5⟩
theorem addLine (h : PlainRing ring) (k f w u s r) : AllPlain (addLine ring k f w u s r c) := ⟨a.1, a.2, a.3, all_snoc a.4 h, a.5⟩
theorem drawn (h : PlainRing ring) (u y k s) : AllPlain (drawn u y ring k s c).2 := by
  refine ⟨all_snoc a.1 h, a.2, a.3, a.4, fun G hG => ?_⟩
  rcases List.mem_or_eq_of_mem_set (mem_vec hG) with o | rfl
  · rcases List.mem_append.1 o with o | o
    · exact a.5 G o
    · split at o
      · cases o
      · rw [List.mem_singleton.1 o]; exact unitOf_plain h
  · exact (before_fields c u y ring).2.2.1.symm ▸ unitOf_plain h
theorem apart (h : PlainRing ring) (u k s i) : AllPlain (apart u ring k s i c).2 := ⟨all_snoc a.1 h, a.2, a.3, a.4, all_snoc a.5 (unitOf_plain h)⟩
theorem told {s : Step} (h : PlainRing s.ring) : AllPlain (told s c).2 := (a.addShown h ..).addStep h
theorem masked {s : Step} (h : PlainRing s.ring) (y k) : AllPlain (masked s y k c).2 := by
  rw [masked_eq]; exact (((a.drawn h ..).addShown h ..).addNode h).addStep h
theorem opened {f : Form} (h : PlainRing (head c f).ring) (U t r) : AllPlain (opened f U t r c).2 := ((a.need _).told h).addLine h ..
omit a in
theorem mapM {α β : Type} (f : α → Makes β) (hf : ∀ x c, AllPlain c → AllPlain (f x c).2) (l : List α) :
    ∀ c, AllPlain c → AllPlain (l.mapM f c).2 := by
  induction l with
  | nil => exact fun _ => id
  | cons x l ih => exact fun c a => by rw [List.mapM_cons]; exact ih _ (hf x c a)
end AllPlain
theorem p_bit : PlainRing .Bit := .inl rfl
theorem p_res : PlainRing .Residue := .inr (.inl rfl)
theorem p_k : PlainRing .K := .inr (.inr (.inl rfl))

theorem Built.allPlain {n} (h : Built c n) (hp : ∀ x ∈ c.plan.nodes.val, PlainRing x.ring) : AllPlain c := by
  induction h with
  | new t p m _ _ _ => refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Build.new]
  | pack _ _ ih => exact let a := ih hp; ⟨a.1, a.2, a.3, a.4, a.5⟩
  | @call c n m x b hx h1 h2 ih =>
    have may : May c x := ⟨n, b, hx, by omega⟩
    have e := may.extends
    have s := b.sound
    have a := ih fun y hy => by
      obtain ⟨w, hw, rfl⟩ := mem_get hy
      have := e.node hw
      exact this.2.1 ▸ hp _ (get_mem this.1)
    have made {w y} (m : Made c (x.next c) w y) : PlainRing y.ring := m.node ▸ hp _ (get_mem m.has.1)
    have hd {f} (hf : Named c f) : PlainRing (head c f).ring := a.1 _ (get_mem (hf.2 _ (mem_reads (head_mem hf))).1)
    cases x <;> simp only [Call.next] at *
    case output w =>
      refine ⟨fun y hy => ?_, a.2, a.3, a.4, a.5⟩
      rcases List.mem_or_eq_of_mem_set (mem_vec hy) with o | rfl
      exacts [a.1 y o, (a.1 _ (get_mem hx.1) :)]
    case source y r k => obtain ⟨_, m, -⟩ := source_effect' may; exact (a.need _).drawn (made m) ..
    case paired k =>
      unfold paired; dsimp only
      split
      exacts [a.apart p_res .., (a.apart p_res ..).apart p_res ..]
    case given r k t U => exact (a.need _).addNode (made (given_effect' may).1)
    case givenPublic k t => exact a.addShown p_bit ..
    case input j r k t => exact (a.need _).masked (s := bare t (.Input j) r k (one j)) (made (input_effect may).1) ..
    case keep f U t => simp only [keep]; exact ((a.need _).masked (hd hx) ..).addLine (hd hx) ..
    case «open» f U t => exact a.opened (hd hx) ..
    case loose r k v U t => obtain ⟨_, m, -⟩ := loose_effect may; exact ((a.need _).drawn (made m) ..).addStep (made m)
    case sum U k t => exact a.told p_res
    case cut U k y t => exact (((a.need _).addShown p_res ..).addShown p_bit ..).addStep p_res
    case claim f => exact (a.need _).addLine (hd hx) ..
    case sourceInAll k => exact AllPlain.mapM _ (fun _ _ a => a.apart p_k ..) _ _ a
    case zeros k => exact a.addNode p_bit
    case note j k t => exact (a.need _).told p_res
    case sourceUp k => obtain ⟨_, _, -, m, -⟩ := sourceUp_effect may; exact absurd (made m) (by simp [PlainRing])
    case sourceDown k => obtain ⟨_, _, m, -⟩ := sourceDown_effect may; exact absurd (made m) (by simp [PlainRing])
    case sourceSmall k => exact absurd (made (sourceSmall_effect may).1) (by simp [PlainRing])
    case keepUnder f U t w =>
      simp only [keepUnder]
      refine AllPlain.addLine (AllPlain.addStep (AllPlain.addNode (AllPlain.addShown (AllPlain.addNode ((a.need _).need _) p_bit) ?_ ..) ?_) ?_) ?_ ..
      all_goals exact hd hx.1
    all_goals first | exact (a.need _).addNode p_bit | exact ⟨a.1, a.2, a.3, a.4, a.5⟩

/-! ## finish -/
theorem AllPlain.node (a : AllPlain c) (w : ℕ) : PlainRing (node c.plan w).ring := by
  by_cases h : w < c.plan.nodes.val.length
  · exact a.1 _ (get_mem h)
  · rw [Batch.node, getElem!_neg c.plan.nodes.val w h]; exact p_bit
theorem AllPlain.input (a : AllPlain c) (j k t) : AllPlain (input j .Bit k t c).2 := (a.need _).masked (s := bare t (.Input j) .Bit k (one j)) p_bit ..
theorem AllPlain.given (a : AllPlain c) (k t U) : AllPlain (given .K k t U c).2 := (a.need _).addNode p_k
theorem AllPlain.coin (a : AllPlain c) (t : ℕ) : AllPlain (coin t c).2 :=
  let b : AllPlain (source .All .K 1#usize c).2 := (a.need _).drawn p_k ..
  b.opened (b.node _) ..
theorem AllPlain.dealer (a : AllPlain c) (t j s) : AllPlain (dealer t j s c).2 := by
  simp only [Build.dealer, run_bind, run_get, run_modify, run_pure]
  exact ((((((((a.need _).masked (s := bare _ (.Input _) .K _ _) p_k ..).given ..).given ..).given ..).given ..).addLine p_k ..).addLine p_k ..)
/-- The stages of the link. -/
def firstStage (j : ℕ) : Makes (ℕ × Wire × Wire) := do
  let v ← source (.Known (word j) 0#u32) .Residue 9#usize
  let b ← input (word j) .Bit 207#usize 1#usize
  pure (j, v, b)
def secondStage (after : ℕ) (x : ℕ × Wire × Wire) : Makes (ℕ × Sums) := do
  let note ← told (bare (word (after + 2)) (.Note (word x.1)) .Residue 9#usize (one (word x.1)))
  let k ← input (word x.1) .Bit 387#usize (word (after + 2))
  pure (x.1, (⟨0#usize, x.2.1, x.2.2, note.1, k⟩ : Sums))
theorem link_stages (c : Program) : (link c).2 =
    let after := afterOf c.plan
    let a := (ownersOf c.plan).mapM firstStage c
    let b := coin after a.2
    let s := a.1.mapM (secondStage after) b.2
    let e := coin (after + 2) s.2
    let d := s.1.mapM (fun x => dealer after x.1 x.2) e.2
    { d.2 with plan.link := some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩ } := rfl
/-- The link keeps each property that its parts keep. -/
theorem link_keeps (I : Program → Prop) (h1 : ∀ j d, I d → I (firstStage j d).2) (h2 : ∀ t x d, I d → I (secondStage t x d).2)
    (h3 : ∀ t d, I d → I (coin t d).2) (h4 : ∀ t j s d, I d → I (dealer t j s d).2) (h5 : ∀ d l, I d → I { d with plan.link := l }) (i : I c) :
    I (link c).2 := by
  have loop {α β : Type} (f : α → Makes β) (hf : ∀ x d, I d → I (f x d).2) (l : List α) (d) (i : I d) : I (l.mapM f d).2 :=
    (mapM_inv f l (fun _ _ d => I d) d i fun _ _ _ _ _ e => hf _ _ e).1
  rw [link_stages]
  dsimp only
  generalize afterOf c.plan = t
  have x := loop _ h1 (ownersOf c.plan) c i
  generalize (ownersOf c.plan).mapM firstStage c = u at *
  have x := h3 t _ x
  generalize coin t u.2 = v at *
  have y := loop _ (h2 t) u.1 _ x
  generalize u.1.mapM (secondStage t) v.2 = s at *
  have y := h3 (t + 2) _ y
  generalize coin (t + 2) s.2 = e at *
  exact h5 _ _ (loop (fun x : ℕ × Sums => dealer t x.1 x.2) (fun _ _ => h4 _ _ _ _) s.1 _ y)
theorem AllPlain.link (a : AllPlain c) (hf : c.plan.folds.val = []) : AllPlain (link c).2 ∧ (link c).2.plan.folds.val = [] := by
  refine link_keeps (fun d => AllPlain d ∧ d.plan.folds.val = []) (fun j d b => ?_) (fun t x d b => ?_) (fun t d b => ⟨b.1.coin t, b.2⟩)
    (fun t j s d b => ⟨b.1.dealer .., ?_⟩) (fun d l b => ⟨⟨b.1.1, b.1.2, b.1.3, b.1.4, b.1.5⟩, b.2⟩) ⟨a, hf⟩
  · simp only [firstStage, run_bind, run_pure]
    exact ⟨AllPlain.input ((b.1.need _).drawn p_res ..) .., by simpa [Build.input, listed', source] using b.2⟩
  · simp only [secondStage, run_bind, run_pure]
    exact ⟨(b.1.told (s := bare _ (.Note _) .Residue _ _) p_res).input .., by simpa [Build.input, listed'] using b.2⟩
  · simp only [Build.dealer, run_bind, run_get, run_modify, run_pure]
    simpa [Build.given, newNode_eq, listed'] using b.2
/-- A check in K or in F, with its new ring if it adds one. -/
theorem AllPlain.check (a : AllPlain c) (small : Ring) {whole : Ring} (h : PlainRing whole) (pack levels : ℕ) :
    let d := check small whole pack levels c
    AllPlain d ∧ d.plan.lines = c.plan.lines ∧ (d.plan.folds = c.plan.folds ∨ ∃ f, f.ring = whole ∧ d.plan.folds = snoc c.plan.folds f) := by
  let I (d : Program) := AllPlain d ∧ d.plan.lines = c.plan.lines ∧ d.plan.folds = c.plan.folds
  have loop {α β : Type} (f : α → Makes β) (hf : ∀ x d, I d → I (f x d).2) (l : List α) (d) (i : I d) : I (l.mapM f d).2 :=
    (mapM_inv f l (fun _ _ d => I d) d i fun _ _ _ _ _ e => hf _ _ e).1
  simp only [Build.check, Build.checkWith]
  generalize blocksIn c.plan small whole pack _ = blocks
  have x := loop (fun b : ℕ × ℕ => level whole b.1 b.2) (fun b d i => ⟨i.1.masked (s := bare _ .Kept whole _ _) h .., i.2⟩) blocks.zipIdx c ⟨a, rfl, rfl⟩
  generalize blocks.zipIdx.mapM (fun b => level whole b.1 b.2) c = places at x ⊢
  obtain ⟨last, e, y⟩ : ∃ last : Option (Wire × Place) × Program, (if blocks = [] then (none, places.2) else
      (some (lastMask whole levels places.2).1, (lastMask whole levels places.2).2)) = last ∧ I last.2 := by
    refine ⟨_, rfl, ?_⟩
    split
    exacts [x, ⟨(x.1.drawn h ..).told (s := bare _ .Open whole _ _) h, x.2⟩]
  rw [e]
  generalize (if blocks ≠ [] then 2 else if linesIn c.plan small ++ linesIn c.plan whole = [] then 0 else 1) = rows
  generalize (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested
  split
  · exact ⟨y.1, y.2.1, .inl y.2.2⟩
  · generalize (if rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (Batch.node c.plan w.val).slot.val
      then c.plan.terms.slots.val - 1 else 0) = slots
    generalize word (tested * (allTargets c.plan).length) = k
    have z : I (blinded whole k slots last.2).2 :=
      loop _ (fun s d i => ⟨i.1.apart h .., i.2⟩) _ (Build.drawn .Blind .All whole k false last.2).2 ⟨y.1.drawn h .., y.2⟩
    exact ⟨⟨z.1.1, z.1.2, z.1.3, z.1.4, z.1.5⟩, z.2.1, .inr ⟨_, rfl, by rw [← z.2.2]⟩⟩
/-- A ring with no lines has no check. -/
theorem check_none (a : AllPlain c) {small whole : Ring} (h1 : ¬ PlainRing small) (h2 : ¬ PlainRing whole) (pack levels : ℕ) :
    check small whole pack levels c = c := by
  have none : ∀ r, ¬ PlainRing r → linesIn c.plan r = [] := fun r hr => List.filter_eq_nil_iff.2 fun i hi => by
    have := a.4 _ (get_mem (List.mem_range.1 hi))
    simp only [decide_eq_true_eq, not_or, not_and]
    exact ⟨fun e => hr (e ▸ this), fun e => absurd e (not_binary this)⟩
  have b : ∀ l, blocksIn c.plan small whole pack l = [] := fun l => by simp [blocksIn, productsIn, starsIn, none _ h1, none _ h2]
  have f : whole ≠ .F := fun e => h2 (e ▸ .inr (.inr (.inr rfl)))
  simp only [check, checkWith, b, none _ h1, none _ h2, f]
  rfl
theorem AllPlain.checked (a : AllPlain c) (hf : c.plan.folds.val = []) :
    AllPlain (checked c) ∧ ((checked c).plan.folds.val.map (·.ring)).Sublist [.K, .F] := by
  unfold Build.checked
  obtain ⟨x1, -, x2⟩ := a.check .Bit p_k 256 (levelsOf c)
  generalize Build.check .Bit .K 256 (levelsOf c) c = d at *
  obtain ⟨y1, -, y2⟩ := x1.check .Residue (.inr (.inr (.inr rfl))) 11 (levelsOf c)
  generalize Build.check .Residue .F 11 (levelsOf c) d = e at *
  iterate 3 rw [check_none y1 (by simp [PlainRing]) (by simp [PlainRing])]
  refine ⟨y1, ?_⟩
  have v : d.plan.folds.val.map (·.ring) = [] ∨ d.plan.folds.val.map (·.ring) = [.K] := x2.imp (fun q => by rw [q, hf]; rfl)
    fun ⟨f, r, q⟩ => by rw [q, snoc_val _ (by simp [hf]), hf]; simp [r]
  have l : d.plan.folds.val.length ≤ 1 := by rcases v with q | q <;> simpa using (congrArg List.length q).le.trans (by simp)
  rcases y2 with q | ⟨f, r, q⟩
  · rw [q]; rcases v with v | v <;> simp [v]
  · rw [q, snoc_val _ (by omega), List.map_append]; rcases v with v | v <;> simp [v, r]
/-- All parts of the plan before its regions and rounds are placed lie on fields. -/
theorem Built.plainClosed {n} (h : Built c n) (hp : ∀ x ∈ c.plan.nodes.val, PlainRing x.ring) : let d := checked (weigh (linked (opening c)))
    AllPlain d ∧ (d.plan.folds.val.map (·.ring)).Sublist [.K, .F] := by
  have a := h.allPlain hp
  have o : AllPlain (opening c) := ⟨a.1, a.2, a.3, a.4, a.5⟩
  have l : AllPlain (linked (opening c)) ∧ (linked (opening c)).plan.folds.val = [] := by
    unfold linked; split
    exacts [o.link h.unclosed.2.1, ⟨o, h.unclosed.2.1⟩]
  exact AllPlain.checked (c := weigh _) ⟨l.1.1, l.1.2, l.1.3, l.1.4, l.1.5⟩ l.2

end Refine.SeedEngine.Batch.Build
