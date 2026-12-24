import Refine.Frazil.Statement.Gates
import Refine.SeedEngine.Proof.Program.Spread
/-! # Sums and rows name what exists, and records go on -/
noncomputable section
namespace Refine.Frazil.Tables.Proof.Gates
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Build hiding Built May
open Refine.SeedEngine.Batch.Build.Code (mem_snoc)
open _root_.MoulinCores.Circuits (Bit)
variable {c d : Program} {n s₀ a p k : ℕ} {x u : ℕ → Bit}

/-- Sums read wires under s₀, and rows name wires under a and public vectors under p. -/
structure Under (s₀ a p : ℕ) (c : Program) : Prop where
  sums : ∀ y ∈ c.plan.nodes.val, ∀ l one, y.op = .Sum l one → ∀ w ∈ l.val, w.val < s₀
  rows : ∀ L ∈ c.plan.lines.val, (∀ w ∈ L.wire, w.val < a) ∧ ∀ v ∈ L.public, v.val < p
namespace Under
variable (h : Under s₀ a p c)
include h
theorem mono {s' a' p'} (hs : s₀ ≤ s') (ha : a ≤ a') (hp : p ≤ p') : Under s' a' p' c :=
  ⟨fun y m l o e w hw => (h.1 y m l o e w hw).trans_le hs, fun L m => ⟨fun w e => ((h.2 L m).1 w e).trans_le ha, fun w e => ((h.2 L m).2 w e).trans_le hp⟩⟩
theorem need (q : Prop) : Under s₀ a p (Build.need c q) := ⟨h.1, h.2⟩
theorem addNode (y : Node) (hy : ∀ l one, y.op = .Sum l one → ∀ w ∈ l.val, w.val < s₀ := by exact nofun) : Under s₀ a p (addNode y c).2 :=
  ⟨fun z hz => (mem_snoc hz).elim (h.1 z) fun e => e ▸ hy, h.2⟩
theorem addShown (r k t b) : Under s₀ a p (addShown r k t b c).2 := ⟨h.1, h.2⟩
theorem addStep (s : Step) : Under s₀ a p (addStep s c).2 := ⟨h.1, h.2⟩
theorem addLine (r k f w v s i) (hw : ∀ y ∈ w, y.val < a) (hv : ∀ y ∈ v, y.val < p) : Under s₀ a p (addLine r k f w v s i c) :=
  ⟨h.1, fun L hL => (mem_snoc hL).elim (h.2 L) fun e => e ▸ ⟨hw, hv⟩⟩
theorem drawnAs (u y r k t s b) : Under s₀ a p (drawnAs u y r k t s b c).2 :=
  ⟨fun z hz => (mem_snoc hz).elim (h.1 z) fun e => e ▸ nofun, h.2⟩
theorem apartAs (u r k s o t b) : Under s₀ a p (apartAs u r k s o t b c).2 :=
  ⟨fun z hz => (mem_snoc hz).elim (h.1 z) fun e => e ▸ nofun, h.2⟩
theorem second (w r b) : Under s₀ a p (second w r b c).2 := by
  unfold Build.second; split
  exacts [h.addNode _, h]
theorem told (s : Step) : Under s₀ a p (told s c).2 := (h.addShown ..).addStep _
theorem masked (s : Step) (y k) : Under s₀ a p (Build.masked s y k c).2 := by
  rw [Build.masked_eq]
  have a : Under s₀ a p (Build.drawn .Mask y s.ring s.count false c).2 := h.drawnAs ..
  generalize Build.drawn .Mask y s.ring s.count false c = x at *
  exact ((a.addShown ..).addNode _).addStep _
theorem inSlotsAs (r k t b) (i : ℕ) : Under s₀ a p (inSlotsAs c r k t b i).2 := by
  induction i with
  | zero => exact h
  | succ i ih => rw [inSlotsAs_succ]; exact ih.apartAs ..
theorem call (x : Call) (h1 : ∀ f U t, x = .keep f U t → (Build.keep f U t c).1.val < a)
    (h2 : ∀ f U t, x = .open f U t → (Build.open f U t c).1.val < p)
    (h3 : ∀ f U t w, x = .keepUnder f U t w → (Build.keepUnder f U t w c).1.1.val < a)
    (h4 : ∀ l b, x = .sumOf l b → ∀ w ∈ l, w.val < s₀) : Under s₀ a p (x.next c) := by
  cases x <;> simp only [Call.next]
  case source => exact (h.need _).drawnAs ..
  case paired =>
    unfold Build.paired; dsimp only; split
    exacts [h.apartAs .., (h.apartAs ..).apartAs ..]
  case input => exact (h.need _).masked ..
  case keep f U t =>
    have := h1 f U t rfl
    simp only [Build.keep] at this ⊢
    exact ((h.need _).masked ..).addLine _ _ _ _ _ _ _ (fun y e => by cases e; exact this) nofun
  case «open» f U t => exact ((h.need _).told _).addLine _ _ _ _ _ _ _ nofun fun y e => by cases e; exact h2 f U t rfl
  case keepUnder f U t w =>
    exact ((((((h.need (UnderOk c f U t w)).need _).addNode _).addShown ..).addNode _).addStep _).addLine _ _ _ _ _ _ _
      (fun y e => by cases e; exact h3 f U t w rfl) nofun
  case loose => exact ((h.need _).drawnAs ..).addStep _
  case sum => exact h.told _
  case cut => exact (((h.need _).addShown ..).addShown ..).addStep _
  case claim f => exact (h.need _).addLine _ _ _ _ _ _ _ nofun nofun
  case note => exact (h.need _).told _
  case sourceInAll => exact h.inSlotsAs ..
  case zeros => exact h.addNode _
  case sourceUp => exact (h.drawnAs ..).second ..
  case sourceDown => exact (h.drawnAs ..).second ..
  case sourceSmall => exact ((h.inSlotsAs ..).second ..).second ..
  case sumOf l b =>
    refine (h.need _).addNode _ fun l' o e w hw => h4 l b rfl w ?_
    cases e
    unfold Build.vec at hw; split at hw <;> simp_all
  case output w =>
    refine ⟨fun y hy => ?_, h.2⟩
    have hy : y ∈ c.plan.nodes.val.set w.val { wire c w with output := true } := by
      unfold Build.output Build.vec at hy; dsimp only at hy; split at hy <;> simp_all
    by_cases q : w.val < c.plan.nodes.val.length
    · rcases List.mem_or_eq_of_mem_set hy with m | rfl
      exacts [h.1 y m, h.1 (wire c w) (get_mem q)]
    · rw [List.set_eq_of_length_le (by omega)] at hy
      exact h.1 y hy
  case given | ofSet | xor | not | and | flip | concat | low => exact (h.need _).addNode _
  all_goals exact ⟨h.1, h.2⟩
end Under

/-- What a kept place adds. -/
theorem keep_facts (h : Sound c n) {f : program.Form} (hf : Named c f) (U t) (h1 : n + (Call.keep f U t).cost c < 2 ^ 31) :
    let r := keep f U t c; let i := c.plan.nodes.val.length; let y := head c f
    r.1.val = i + 1 ∧ r.2.plan.nodes.val.length = i + 2 ∧ (∃ g j, (node r.2.plan i).op = .Drawn g j) ∧ (node r.2.plan (i + 1)).op = .Shown ∧
      (node r.2.plan (i + 1)).ring = y.ring ∧ (node r.2.plan (i + 1)).count = y.count ∧ Build.Has r.2 (i + 1) ∧
      ∃ s i, r.2.plan.lines.val = c.plan.lines.val ++ [⟨y.ring, y.count, f, some r.1, none, some s, i, none, Build.vec [], 0#usize⟩] := by
  have hh := h.head hf
  have hr := h.readyOf_le fun w hw => (hf.2 w hw).1
  simp only [Call.cost] at h1
  have c1 : (head c f).count.val + 1 ≤ (f.products.val.length + 2) * ((head c f).count.val + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have e := h.sends_round hf .Kept U (after := t) (by omega)
  obtain ⟨m, v, -, -, a1, a2, a3, -, a4, -, -, -, ⟨g, j, a5, -⟩, -, a6, -⟩ := masked_facts
    (h.need (Sendable c .Kept f U t ∧ slotOf c (sends c .Kept f U t).ring = (sends c .Kept f U t).slot)) (sends c .Kept f U t) .All 0#u32 hh.1
    (by show n + room (head c f).ring (head c f).count.val + (head c f).count.val + 4 < _; omega) (by omega)
  have a7 : (Build.masked (sends c .Kept f U t) .All 0#u32 (Build.need c
      (Sendable c .Kept f U t ∧ slotOf c (sends c .Kept f U t).ring = (sends c .Kept f U t).slot))).2.plan.lines = c.plan.lines := by
    rw [Build.masked_eq]; rfl
  simp only [keep]
  generalize Build.masked _ _ _ _ = z at *
  refine ⟨a2, a3, ⟨g, j, congrArg (·.op) a5⟩, congrArg (·.op) a6, congrArg (·.ring) a6, congrArg (·.count) a6,
    ⟨by show _ < z.2.plan.nodes.val.length; rw [a3]; exact Nat.lt_succ_self _, fun s hs _ q => ?_⟩, (sends c .Kept f U t).slot, ruled 0, ?_⟩
  · obtain ⟨b, hb, q⟩ := Option.map_eq_some_iff.1 q
    change s ∈ z.2.plan.steps.val at hs
    rw [a4] at hs
    rcases List.mem_append.1 hs with hs | hs
    · have := (h.steps s hs).2.2.2.2 b hb; omega
    · obtain rfl := List.mem_singleton.1 hs
      cases hb
      change _ = c.plan.nodes.val.length at a1
      omega
  · show (snoc z.2.plan.lines _).val = _
    rw [a7, h.snoc_lines]; rfl
/-- What an open place adds. -/
theorem open_facts (h : Sound c n) (f : program.Form) (U t) :
    let r := «open» f U t c; let y := head c f
    r.1.val = c.plan.publics.val.length ∧ r.2.plan.publics.val.length = c.plan.publics.val.length + 1 ∧ r.2.plan.nodes = c.plan.nodes ∧
      ∃ s i, r.2.plan.lines.val = c.plan.lines.val ++ [⟨y.ring, y.count, f, none, some r.1, some s, i, none, Build.vec [], 0#usize⟩] :=
  ⟨h.word_publics, by show (snoc c.plan.publics _).val.length = _; rw [h.snoc_publics]; simp, rfl, _, _, h.snoc_lines _⟩

theorem under_next (b : Spread.Built c n) (ih : Under c.plan.nodes.val.length c.plan.nodes.val.length c.plan.publics.val.length c) (x : Call)
    (hx : x.Ok c) (h1 : n + x.cost c < 2 ^ 31) :
    Under c.plan.nodes.val.length (x.next c).plan.nodes.val.length (x.next c).plan.publics.val.length (x.next c) := by
  have S := b.sound
  have e := S.extends x hx (by omega)
  refine (ih.mono le_rfl e.nodes.1 e.lists.2.1.length_le).call x ?_ ?_ ?_ ?_
  · rintro f U t rfl
    obtain ⟨a1, a2, -⟩ := keep_facts S hx U t (by omega)
    show _ < (keep f U t c).2.plan.nodes.val.length
    omega
  · rintro f U t rfl
    obtain ⟨a1, a2, -⟩ := open_facts S f U t
    show _ < («open» f U t c).2.plan.publics.val.length
    omega
  · rintro f U t w rfl
    obtain ⟨a1, a2, -⟩ := keepUnder_facts S f U t w
    have := S.lengths.1; have := S.small
    show _ < (keepUnder f U t w c).2.plan.nodes.val.length
    rw [a1, a2, word_val (by omega)]; simp
  · rintro l b rfl w hw
    exact (hx.2 w hw).1
theorem under_of (h : Spread.Built c n) : Under c.plan.nodes.val.length c.plan.nodes.val.length c.plan.publics.val.length c := by
  induction h with
  | new => exact ⟨by simp [Build.new], by simp [Build.new]⟩
  | @call c n m x b hx h1 h2 ih => exact (under_next b ih x hx (by omega)).mono (b.sound.extends x hx (by omega)).nodes.1 le_rfl le_rfl
  | onCovering _ ih | inParts _ ih | pack _ _ ih => exact ⟨ih.1, ih.2⟩

theorem isWire_up (e : Extends c d) {w r} (h : IsWire c.plan w r k) : IsWire d.plan w r k ∧ (node d.plan w).op = (node c.plan w).op := by
  have q := (e.nodes.2 w h.1).1
  exact ⟨⟨h.1.trans_le e.nodes.1, by rw [q]; exact h.2.1, by rw [q]; exact h.2.2⟩, by rw [q]⟩
/-- A true record of a later program is true of an earlier one. -/
theorem clear_back (e : Extends c d) (h : Clear k d.plan x u) : Clear k c.plan x u :=
  ⟨fun w l one a b => h.sums w l one (isWire_up e a).1 ((isWire_up e a).2.trans b), fun L m => h.rows L (e.lists.2.2.1.subset m)⟩
/-- The value of a form. -/
abbrev worth (x : ℕ → Bit) (f : program.Form) : Bit := (f.products.val.map fun a => x a.1.val * x a.2.val).sum + f.linear.elim 0 (x ·.val)
theorem worth_congr {x' : ℕ → Bit} {f : program.Form} (h : ∀ w ∈ formWires f, x' w = x w) : worth x' f = worth x f := by
  unfold worth
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    rw [h a.1.val, h a.2.val] <;> exact List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩)
  · cases e : f.linear with
    | none => rfl
    | some w => exact h w.val (by simp [formWires, e])
/-- A record goes on if it is true of the new sums and rows. -/
theorem clear_on (b : Spread.Built c n) (e : Extends c d) {ls} (hl : d.plan.lines.val = c.plan.lines.val ++ ls) (h : Clear k c.plan x u)
    {x' u' : ℕ → Bit} (hx : ∀ w < c.plan.nodes.val.length, x' w = x w) (hu : ∀ v < c.plan.publics.val.length, u' v = u v)
    (sums : ∀ w l one, c.plan.nodes.val.length ≤ w → w < d.plan.nodes.val.length → (node d.plan w).op = .Sum l one →
      x' w = (l.val.map (x' ·.val)).sum + bit one)
    (rows : ∀ L ∈ ls, worth x' L.form = L.wire.elim 0 (x' ·.val) + L.public.elim 0 (u' ·.val)) : Clear k d.plan x' u' := by
  have U := under_of b
  refine ⟨fun w l one a o => ?_, fun L m a1 a2 a3 a4 a5 a6 => ?_⟩
  · by_cases q : w < c.plan.nodes.val.length
    · have z := (e.nodes.2 w q).1
      have o' : (node c.plan w).op = .Sum l one := by rw [z] at o; exact o
      rw [hx w q, h.sums w l one ⟨q, by have := a.2.1; rwa [z] at this, by have := a.2.2; rwa [z] at this⟩ o',
        List.map_congr_left fun y hy => hx _ (U.sums _ (get_mem q) l one o' y hy)]
    · exact sums w l one (by omega) a.1 o
  · rw [hl] at m
    rcases List.mem_append.1 m with m | m
    · have := h.rows L m a1 a2 a3 a4 a5 a6
      have w := worth_congr (x := x) (x' := x') (f := L.form) fun w hw => hx w ((b.sound.lines L m).2.2.2.2.1 w (mem_reads hw))
      refine w.trans (this.trans ?_)
      congr 1
      · cases q : L.wire with
        | none => rfl
        | some y => exact (hx _ ((U.rows L m).1 y q)).symm
      · cases q : L.public with
        | none => rfl
        | some y => exact (hu _ ((U.rows L m).2 y q)).symm
    · exact rows L m

/-- d keeps what stood in c, and each record goes on. -/
structure Go (c d : Program) : Prop where
  ext : Extends c d
  on : ∀ (k : ℕ) (x u z : ℕ → Bit), Clear k c.plan x u → ∃ x' u', Clear k d.plan x' u' ∧ (∀ w < c.plan.nodes.val.length, x' w = x w) ∧
    (∀ p < c.plan.publics.val.length, u' p = u p) ∧ ∀ w, c.plan.nodes.val.length ≤ w → w < d.plan.nodes.val.length →
      (node d.plan w).op ≠ .Shown → (∀ l one, (node d.plan w).op ≠ .Sum l one) → x' w = z w
theorem Go.refl (c : Program) : Go c c := ⟨.refl _, fun _ x u _ t => ⟨x, u, t, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => by omega⟩⟩
/-- A call that adds at most one row, on old wires, for a new wire of a place or a new public vector. -/
theorem go_of (b : Spread.Built c n) (e : Extends c d) (U : ∀ y ∈ d.plan.nodes.val, ∀ l one, y.op = .Sum l one → ∀ w ∈ l.val, w.val < c.plan.nodes.val.length)
    {ls} (hl : d.plan.lines.val = c.plan.lines.val ++ ls) (f : program.Form) (hf : ∀ L ∈ ls, L.form = f ∧ (∀ w ∈ formWires f, w < c.plan.nodes.val.length) ∧
      ((∃ o, L.wire = some o ∧ L.public = none ∧ c.plan.nodes.val.length ≤ o.val ∧ (node d.plan o.val).op = .Shown) ∨
        ∃ v, L.wire = none ∧ L.public = some v ∧ c.plan.publics.val.length ≤ v.val)) : Go c d := by
  refine ⟨e, fun k x u z h => ?_⟩
  let x' (w : ℕ) : Bit := if w < c.plan.nodes.val.length then x w else match (node d.plan w).op with
    | .Sum l one => (l.val.map (x ·.val)).sum + bit one
    | .Shown => worth x f
    | _ => z w
  let u' (v : ℕ) : Bit := if v < c.plan.publics.val.length then u v else worth x f
  have old : ∀ w < c.plan.nodes.val.length, x' w = x w := fun w hw => if_pos hw
  refine ⟨x', u', clear_on b e hl h old (fun v hv => if_pos hv) (fun w l one h1 h2 o => ?_) fun L hL => ?_, old, fun v hv => if_pos hv,
    fun w h1 _ o o' => ?_⟩
  · rw [List.map_congr_left fun y hy => old _ (U _ (get_mem h2) l one o y hy)]
    simp only [x', if_neg (not_lt.2 h1), o]
  · obtain ⟨rfl, a, ⟨o, q1, q2, q3, q4⟩ | ⟨v, q1, q2, q3⟩⟩ := hf L hL
    · rw [worth_congr fun w hw => old w (a w hw), q1, q2]
      simp only [x', if_neg (not_lt.2 q3), q4, Option.elim, add_zero]
    · rw [worth_congr fun w hw => old w (a w hw), q1, q2]
      simp only [u', if_neg (not_lt.2 q3), Option.elim, zero_add]
  · simp only [x', if_neg (not_lt.2 h1)]
section
variable (b : Spread.Built c n)
include b
theorem go_keep {f V t} (ok : (Call.keep f V t).Ok c) (h1 : n + (Call.keep f V t).cost c < 2 ^ 31) : Go c (keep f V t c).2 := by
  have e : Extends c (keep f V t c).2 := b.sound.extends (.keep f V t) ok (by omega)
  have U : Under _ _ _ (keep f V t c).2 := under_next b (under_of b) (.keep f V t) ok h1
  obtain ⟨a1, -, -, a4, -, -, -, s, i, a8⟩ := keep_facts b.sound ok V t h1
  generalize keep f V t c = r at *
  refine go_of b e U.sums a8 f fun L hL => ?_
  obtain rfl := List.mem_singleton.1 hL
  exact ⟨rfl, fun w hw => (ok.2 w (mem_reads hw)).1, .inl ⟨_, rfl, rfl, by omega, by rw [a1]; exact a4⟩⟩
theorem go_open {f V t} (ok : (Call.open f V t).Ok c) (h1 : n + (Call.open f V t).cost c < 2 ^ 31) : Go c («open» f V t c).2 := by
  have e : Extends c («open» f V t c).2 := b.sound.extends (.open f V t) ok (by omega)
  have U : Under _ _ _ («open» f V t c).2 := under_next b (under_of b) (.open f V t) ok h1
  obtain ⟨a1, -, -, s, i, a8⟩ := open_facts b.sound f V t
  generalize «open» f V t c = r at *
  refine go_of b e U.sums a8 f fun L hL => ?_
  obtain rfl := List.mem_singleton.1 hL
  exact ⟨rfl, fun w hw => (ok.2 w (mem_reads hw)).1, .inr ⟨_, rfl, rfl, a1.ge⟩⟩
theorem go_under {f V t w} (ok : (Call.keepUnder f V t w).Ok c) (h1 : n + (Call.keepUnder f V t w).cost c < 2 ^ 31) : Go c (keepUnder f V t w c).2 := by
  have e : Extends c (keepUnder f V t w c).2 := b.sound.extends (.keepUnder f V t w) ok (by omega)
  have U : Under _ _ _ (keepUnder f V t w c).2 := under_next b (under_of b) (.keepUnder f V t w) ok h1
  obtain ⟨-, a2, -, -, a5, -⟩ := keepUnder_facts b.sound f V t w
  have := b.sound.lengths.1; have := b.sound.small
  have v : (word (c.plan.nodes.val.length + 1)).val = c.plan.nodes.val.length + 1 := word_val (by omega)
  generalize keepUnder f V t w c = r at *
  refine go_of b e U.sums a5 f fun L hL => ?_
  obtain rfl := List.mem_singleton.1 hL
  refine ⟨rfl, fun w hw => (ok.1.2 w (mem_reads hw)).1, .inl ⟨_, rfl, rfl, by omega, ?_⟩⟩
  rw [node, a2, v]; simp
theorem go_plain (y : Call) (ok : y.Ok c) (h1 : n + y.cost c < 2 ^ 31) (hl : (y.next c).plan.lines = c.plan.lines) : Go c (y.next c) :=
  go_of b (b.sound.extends y ok (by omega)) (under_next b (under_of b) y ok h1).sums (ls := []) (by rw [hl, List.append_nil]) ⟨vec [], none, none⟩ fun _ h => absurd h List.not_mem_nil
theorem go_call (y : Call) (hy : Lays y) (ok : y.Ok c) (h1 : n + y.cost c < 2 ^ 31) : Go c (y.next c) := by
  cases y
  case keep => exact go_keep b ok h1
  case «open» => exact go_open b ok h1
  case keepUnder => exact go_under b ok h1
  case turnTo | output | source | given | and | concat | sumOf | checkRing | low | guard => exact go_plain b _ ok h1 rfl
  all_goals exact hy.elim
end
theorem Go.trans {e : Program} (a : Go c d) (b : Go d e) : Go c e := ⟨a.ext.trans b.ext, fun k x u z h =>
  let ⟨x1, u1, h1, p1, q1, r1⟩ := a.on k x u z h
  let ⟨x2, u2, h2, p2, q2, r2⟩ := b.on k x1 u1 z h1
  ⟨x2, u2, h2, fun w hw => (p2 w (hw.trans_le a.ext.nodes.1)).trans (p1 w hw),
    fun w hw => (q2 w (hw.trans_le a.ext.lists.2.1.length_le)).trans (q1 w hw), fun w g1 g2 o o' => by
      rcases lt_or_ge w d.plan.nodes.val.length with g | g
      · rw [(b.ext.nodes.2 w g).1] at o o'
        exact (p2 w g).trans (r1 w g1 g o o')
      · exact r2 w g g2 o o'⟩⟩

end Refine.Frazil.Tables.Proof.Gates
