import Refine.SeedEngine.Proof.Full.Fine
/-! # Programs of these calls have no parts, no covering and no claims by slot -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes most need wire addNode addShown bare addStep addLine told opening)

/-- The check has no claims by slot. -/
def Unspread (F : Folds) : Prop := F.by_slot.val = [] ∧ F.alone = false
/-- The guards and their kind. -/
def guarding (P : Plan) : Option (U32 × Bool) := P.seals.map fun S => (S.guards, S.lean)
structure Even (k : Option (U32 × Bool)) (c : Program) : Prop where
  hides : c.hides = false
  covered : c.plan.covered = false
  steps : ∀ s ∈ c.plan.steps.val, s.unseen.val = 0
  folds : ∀ F ∈ c.plan.folds.val, Unspread F
  checks : ∀ k ∈ c.plan.checks.val, ∀ F ∈ k.folds.val, Unspread F
  kind : guarding c.plan = k
theorem mem_vec {α : Type} {l : List α} {x : α} (h : x ∈ (vec l).val) : x ∈ l := by
  unfold vec at h
  split at h
  · simpa using h
  · simp at h
theorem of_snoc {α : Type} {v : alloc.vec.Vec α} {x y : α} (h : y ∈ (snoc v x).val) : y ∈ v.val ∨ y = x := by
  simpa using mem_vec h
variable {c d : Program} {n : ℕ} {K : Option (U32 × Bool)}
theorem mapM_even {α β : Type} (f : α → Makes β) (p : β → Prop) (hf : ∀ x d, Even K d → Even K (f x d).2 ∧ p (f x d).1) :
    ∀ (l : List α) d, Even K d → Even K (l.mapM (m := Makes) f d).2 ∧ ∀ y ∈ (l.mapM (m := Makes) f d).1, p y
  | [], _, h => ⟨h, fun _ hy => absurd hy List.not_mem_nil⟩
  | x :: l, d, h => by
    rw [List.mapM_cons]
    obtain ⟨a, b⟩ := mapM_even f p hf l _ (hf x d h).1
    exact ⟨a, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ (hf x d h).2) (b y)⟩
namespace Even
variable (h : Even K c)
include h
theorem same (e1 : d.hides = c.hides := by rfl) (e2 : d.plan.covered = c.plan.covered := by rfl) (e3 : d.plan.steps = c.plan.steps := by rfl)
    (e4 : d.plan.folds = c.plan.folds := by rfl) (e5 : d.plan.checks = c.plan.checks := by rfl)
    (e6 : d.plan.seals = c.plan.seals := by rfl) : Even K d :=
  ⟨e1.trans h.hides, e2.trans h.covered, e3 ▸ h.steps, e4 ▸ h.folds, e5 ▸ h.checks, by rw [guarding, e6]; exact h.kind⟩
theorem mapM {α β : Type} (f : α → Makes β) (hf : ∀ x d, Even K d → Even K (f x d).2) (l : List α) : Even K (l.mapM (m := Makes) f c).2 :=
  (mapM_even f (fun _ => True) (fun x d e => ⟨hf x d e, trivial⟩) l c h).1
theorem need (p : Prop) : Even K (need c p) := h.same
theorem addNode (x : Node) : Even K (addNode x c).2 := h.same
theorem addShown (r k t b) : Even K (addShown r k t b c).2 := h.same
theorem addLine (r k f w u s i) : Even K (addLine r k f w u s i c) := h.same
theorem addRow (L : Line) : Even K (addRow L c) := h.same
theorem addStep {s : Step} (hs : s.unseen.val = 0) : Even K (addStep s c).2 :=
  ⟨h.hides, h.covered, fun t ht => (of_snoc ht).elim (h.steps t) fun e => e ▸ hs, h.folds, h.checks, by
    refine Eq.trans ?_ h.kind
    show (Build.enrolled c.plan).map _ = _
    rw [Build.enrolled, Option.map_map, guarding]
    exact congrArg (Option.map · _) (funext fun S => by simp only [Function.comp]; split <;> rfl)⟩
theorem told {s : Step} (hs : s.unseen.val = 0) : Even K (told s c).2 := (h.addShown ..).addStep hs
theorem drawnIn (u y r k a b) : Even K (drawnIn u y r k a b c).2 := h.same
theorem drawn (u y r k b) : Even K (drawn u y r k b c).2 := h.same
theorem apart (u r k s o) : Even K (apart u r k s o c).2 := h.same
theorem maskedIn {s : Step} (hs : s.unseen.val = 0) (y k a) : Even K (maskedIn s y k a c).2 :=
  addStep (c := (addNodes _ (Build.addShown _ _ _ _ (Full.drawnIn _ _ _ _ _ _ c).2).2).2) h.same hs
theorem masked {s : Step} (hs : s.unseen.val = 0) (y k) : Even K (masked s y k c).2 := h.maskedIn hs ..
theorem opened (f U t i) : Even K (opened f U t i c).2 := ((h.need _).told rfl).addLine ..
theorem given (r k t U) : Even K (given r k t U c).2 := h.same
theorem input (j r k t) : Even K (input j r k t c).2 := (h.need _).masked rfl ..
theorem keepIn (f U t a) : Even K (keepIn f U t a c).2 := ((h.need _).maskedIn rfl ..).addLine ..
theorem keepDot (x U t) : Even K (keepDot x U t c).2 := ((h.need _).masked rfl ..).addRow _
theorem settle : Even K (settle c) := h.same
theorem level (r U b k) : Even K (level r U b k c).2 := h.masked rfl ..
theorem levels (r U l w) : Even K (levels r U l w c).2 := h.mapM (fun b : ℕ × ℕ => Full.level r U b.1 (w + 1 + b.2)) (fun _ _ e => e.level ..) _
theorem lastMask (r U l w) : Even K (lastMask r U l w c).2 := by
  unfold Full.lastMask
  split
  · exact h
  · exact (h.drawn ..).told rfl
theorem runFolds (P among after R) : Even K (Full.folds P among after R c).2 ∧ Unspread (Full.folds P among after R c).1 := by
  refine ⟨mapM (((h.levels ..).lastMask ..).apart ..) _ (fun s d e => ?_) _, Build.vec_nil, rfl⟩
  split
  · exact e.apart ..
  · exact e
theorem closeCheck (k : runs.Checked) (hk : ∀ F ∈ k.folds.val, Unspread F) (e : Even K d) (s : Usize) :
    Even K { d with slot := s, plan.checks := snoc c.plan.checks k } :=
  ⟨e.hides, e.covered, e.steps, e.folds, fun x hx => (of_snoc hx).elim (h.checks x) fun y => y ▸ hk, e.kind⟩
theorem runCheck (r : Usize) : Even K (runCheck r c).2 := by
  have s := h.settle
  unfold Full.runCheck
  dsimp only
  generalize Full.settle c = d at *
  have a (l : List (Ring × Ring × ℕ)) (x : Program) (hx : Even K x) :=
    mapM_even (Full.folds d.plan (uncovered d) r.val) Unspread (fun R d e => e.runFolds ..) l x hx
  exact s.closeCheck _ (fun F hF => (a _ _ (need (c := { d with slot := _, growth.covered := _ }) s.same _)).2 F (mem_vec hF))
    (a _ _ (need (c := { d with slot := _, growth.covered := _ }) s.same _)).1 _
theorem grow : Even K (grow c).2 := by
  unfold Full.grow
  dsimp only
  split <;> exact h.same
omit h in
/-- The calls that plain programs leave out. -/
def Wide (x : Call) : Prop := ∃ a f U t w, x ∈ [Call.first (.checkRing a), .first (.sourceUp a), .first (.sourceDown a), .first (.sourceSmall a),
  .first (.low a), .first (.keepUnder f U t w)]
theorem first (x : Build.Call) (hx : ¬ Wide (.first x)) (hg : ∀ U l, x ≠ .guard U l) : Even K ((Call.first x).next c) := by
  cases x <;> simp only [Call.next, Build.Call.next]
  case guard U l => exact absurd rfl (hg U l)
  case «seal» on => exact ⟨h.hides, h.covered, h.steps, h.folds, h.checks, (Option.map_map ..).trans h.kind⟩
  case checkRing a | sourceUp a | sourceDown a | sourceSmall a | low a => exact absurd ⟨a, default, default, a, a, by simp⟩ hx
  case keepUnder f U t w => exact absurd ⟨w, f, U, t, w, by simp⟩ hx
  case paired =>
    unfold Full.paired; dsimp only; split
    exacts [h.apart .., (h.apart ..).apart ..]
  case sourceInAll => exact h.mapM _ (fun _ _ e => e.apart ..) _
  case input => exact h.input ..
  case keep => exact h.keepIn ..
  case «open» => exact h.opened ..
  case loose => exact ((h.need _).drawn ..).addStep rfl
  case sum => exact h.told rfl
  case cut => exact (((h.need _).addShown ..).addShown ..).addStep rfl
  case note => exact (h.need _).told rfl
  all_goals exact h.same
theorem late (e r) : Even K (late e r c).2 := by
  unfold Full.late
  dsimp only
  have a (x U t) (y : Program) (hy : Even K y) (s : Usize) (L : Line) : Even K (Full.addRow L { (Full.keepDot x U t y).2 with slot := s }) := by
    have := hy.keepDot x U t
    generalize Full.keepDot x U t y = z at *
    exact this.same
  exact a _ _ _ _ (need (c := { c with slot := _, growth.ahead := _ }) h.same _) _ _
theorem free (x : Call) (hx : ¬ Wide x) (hg : ∀ U l, x ≠ .first (.guard U l)) : Even K (x.next c) := by
  cases x
  case first x => exact h.first x hx fun U l e => hg U l (congrArg _ e)
  all_goals simp only [Call.next]
  case keepIn => exact h.keepIn ..
  case openParts => exact ((h.need _).told rfl).addRow _
  case keepDot => exact h.keepDot ..
  case openDot => exact ((h.need _).told rfl).addRow _
  case tag r =>
    refine ⟨h.hides, h.covered, h.steps, h.folds, fun k hk => ?_, h.kind⟩
    obtain ⟨i, y, hy, rfl⟩ := of_mapIdx (mem_vec hk)
    split <;> exact h.checks y hy
  case early => exact ((h.need _).told rfl).same
  case late e r => exact h.late e r
  case check r => exact h.runCheck r
  case grow => exact h.grow
  all_goals exact h.same
theorem coin (a : ℕ) : Even K (coin a c).2 := (h.drawn ..).opened ..
theorem firstSums (j m) : Even K (firstSums j m c).2 := (h.drawn ..).input ..
theorem secondSums (a x) : Even K (secondSums a x c).2 := (h.told rfl).input ..
theorem dealer (a l j) : Even K (dealer a l j c).2 :=
  (((((((h.need _).masked rfl ..).given ..).given ..).given ..).given ..).addLine ..).addLine ..
theorem link : Even K (link c) := by
  unfold Full.link
  dsimp only
  have a (l) := h.mapM (fun x : ℕ × ℕ => Full.firstSums x.1 x.2) (fun _ _ e => e.firstSums ..) l
  have b (x : Program) (hx : Even K x) (t l) := hx.mapM (Full.secondSums t) (fun _ _ e => e.secondSums ..) l
  have d (x : Program) (hx : Even K x) (t s l) := hx.mapM (Full.dealer t s) (fun _ _ e => e.dealer ..) l
  have z (x : Program) (hx : Even K x) (k) : Even K { x with plan.link := k } := hx.same
  exact z _ (d _ ((b _ ((a _).coin _) _ _).coin _) ..) _
theorem call (x : Call) (hx : x.Ok c) (hg : ∀ U l, x ≠ .first (.guard U l)) : Even K (x.next c) :=
  h.free x (by rintro ⟨_, _, _, _, _, y⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at y; rcases y with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hx) hg
theorem lateAt (e t on) : Even K (lateAt e t on c).2 := by
  have a (x U t) (y : Program) (hy : Even K y) (s : Usize) (b : Bool) (L : Line) :
      Even K (Full.addRow L { (Full.keepDot x U t y).2 with slot := s, packs := b }) := by
    have := hy.keepDot x U t
    generalize (Full.keepDot x U t y).2 = z at *
    exact this.same
  exact a _ _ _ _ (need (c := { c with slot := _, packs := _, growth.ahead := _ }) h.same _) _ _ _
theorem fine [M : Mode] (x : Call) (hx : Fine c x) (hg : ∀ U l, x ≠ .first (.guard U l)) : Even K (x.next c) := by
  cases x
  case first x =>
    cases x
    case low | checkRing => exact h.same
    case sourceUp | sourceDown | sourceSmall | keepUnder => exact hx.elim
    all_goals exact h.free _ (by simp [Wide]) hg
  all_goals exact h.free _ (by simp [Wide]) hg
theorem linked : Even K (if c.plan.ties.val ≠ [] then Full.link (opening c) else opening c) := by
  have o : Even K (opening c) := h.same
  split
  exacts [o.link, o]
theorem weigh : Even K (weigh c) := h.same
theorem check (k R) : Even K (check k c R) := by
  unfold Full.check
  dsimp only
  refine iteInduction (motive := Even K) (fun _ => (h.levels ..).lastMask ..) fun _ => ?_
  have a (l) (f : ℕ → Makes Wire) (hf : ∀ x d, Even K d → Even K (f x d).2) (u y r x b q w U V l' l'') :=
    mapM (((h.levels r U l' w).lastMask r V l'' q).drawn u y r x b) f hf l
  exact (fun (e : Even K _) => ⟨e.hides, e.covered, e.steps, fun F hF => (of_snoc hF).elim (e.folds F) fun x => x ▸ ⟨Build.vec_nil, rfl⟩, e.checks, e.kind⟩)
    (a _ _ (fun _ _ e => e.apart ..) ..)
theorem checked : Even K (checked c) := ((h.check ..).check ..).check ..
theorem ending : Even K (ending c) := h.same
end Even
theorem even_new (t : keys.Terms) (p : Parties) : Even none (Build.new t p) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩ <;> simp [Build.new]
theorem Built.even (h : Built c n) : Even (guarding c.plan) c := by
  induction h with
  | new => exact even_new ..
  | run t U fixed folds => exact (even_new t ⟨U, 0#u32, U, U, folds⟩).same
  | call x _ a _ _ ih | within x _ a _ _ _ _ ih =>
    by_cases g : ∃ U l, x = .first (.guard U l)
    · obtain ⟨U, l, rfl⟩ := g
      exact ⟨ih.hides, ih.covered, ih.steps, ih.folds, ih.checks, rfl⟩
    · have := ih.call x a fun U l e => g ⟨U, l, e⟩
      exact this.kind ▸ this

end Refine.SeedEngine.Batch.Full
