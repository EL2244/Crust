import Refine.Frazil.Proof.Joined.Lays
import Refine.SeedEngine.Proof.Program.Kinds
/-! # A program while it grows -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
variable {c c' c'' : Program} {n m : ℕ}

theorem vec_val {α : Type} {l : List α} (h : l.length < 2 ^ 32) : (vec l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [Build.vec, this]
theorem snoc_val {α : Type} {v : alloc.vec.Vec α} {x : α} (h : v.val.length + 1 < 2 ^ 32) : (snoc v x).val = v.val ++ [x] :=
  vec_val (by simpa using h)
theorem wval {n : ℕ} (h : n < 2 ^ 32) : (word n).val = n := by
  have := System.Platform.numBits_eq
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  show 32 ≤ System.Platform.numBits
  omega
theorem mem_vec {α : Type} {l : List α} {x} (h : x ∈ (vec l).val) : x ∈ l := by
  unfold Build.vec at h; split at h <;> simp_all
theorem get_snoc {α : Type} [Inhabited α] (l t : List α) (x : α) : (l ++ (t ++ [x]))[l.length + t.length]! = x := by
  rw [← List.append_assoc, ← List.length_append]; simp
theorem prefix_get {α : Type} [Inhabited α] {a b : List α} (h : a <+: b) {i : ℕ} (hi : i < a.length) : i < b.length ∧ b[i]! = a[i]! := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨by simp; omega, by simp [List.getElem?_append_left hi]⟩
theorem bang_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem most_le {l : List ℕ} {t : ℕ} (h : ∀ x ∈ l, x ≤ t) : Build.most l ≤ t := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- The program is built, at a size of n at most, where each round counts 512. -/
structure St (c : Program) (n : ℕ) : Prop where
  built : ∃ k ≤ n, Built c k
  lengths : c.plan.nodes.val.length ≤ n ∧ c.plan.steps.val.length ≤ n ∧ c.plan.publics.val.length ≤ n ∧ c.plan.regions.val.length ≤ n
  rounds : (∀ x ∈ c.plan.nodes.val, x.ready.val * 512 ≤ n) ∧ ∀ u ∈ c.plan.publics.val, u.ready.val * 512 ≤ n
  masks : ∀ s ∈ c.plan.steps.val, ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length
  bare : c.plan.folds.val = [] ∧ c.plan.ties.val = []
def Goes (c c' : Program) : Prop := Extends c c' ∧ c'.wide = c.wide ∧ Build.kindOf c'.plan = Build.kindOf c.plan ∧ c'.packs = c.packs
theorem St.mono (h : St c n) (hm : n ≤ m) : St c m :=
  ⟨let ⟨k, a, b⟩ := h.built; ⟨k, a.trans hm, b⟩, by have := h.lengths; omega,
    ⟨fun x hx => (h.rounds.1 x hx).trans hm, fun x hx => (h.rounds.2 x hx).trans hm⟩, h.masks, h.bare⟩
theorem Goes.refl (c : Program) : Goes c c :=
  ⟨⟨⟨rfl, rfl⟩, ⟨le_rfl, fun _ _ => ⟨rfl, id⟩⟩, fun _ h => h, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
    List.prefix_rfl, List.prefix_rfl⟩, ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩, id⟩, rfl, rfl, rfl⟩
theorem Goes.trans (a : Goes c c') (b : Goes c' c'') : Goes c c'' := by
  obtain ⟨a, e⟩ := a; obtain ⟨b, e'⟩ := b
  refine ⟨⟨⟨b.fixed.1.trans a.fixed.1, b.fixed.2.trans a.fixed.2⟩, ⟨a.nodes.1.trans b.nodes.1, fun w hw => ?_⟩, fun w h => b.has w (a.has w h),
    ⟨a.lists.1.trans b.lists.1, a.lists.2.1.trans b.lists.2.1, a.lists.2.2.1.trans b.lists.2.2.1, a.lists.2.2.2.1.trans b.lists.2.2.2.1,
      a.lists.2.2.2.2.1.trans b.lists.2.2.2.2.1, a.lists.2.2.2.2.2.trans b.lists.2.2.2.2.2⟩,
    ⟨a.regions.1.trans b.regions.1, fun r hr => ?_⟩, fun h => a.refused (b.refused h)⟩, e'.1.trans e.1, e'.2.1.trans e.2.1, e'.2.2.trans e.2.2⟩
  · obtain ⟨x, y⟩ := a.nodes.2 w hw
    obtain ⟨z, u⟩ := b.nodes.2 w (hw.trans_le a.nodes.1)
    exact ⟨by rw [z, x], fun h => u (y h)⟩
  · obtain ⟨x, y⟩ := a.regions.2 r hr
    obtain ⟨z, u⟩ := b.regions.2 r (hr.trans_le a.regions.1)
    exact ⟨z.trans x, u.trans y⟩

/-- P' keeps the parts of P. -/
structure Grows (P P' : Plan) : Prop where
  node : ∀ w < P.nodes.val.length, w < P'.nodes.val.length ∧ node P' w = { node P w with output := (node P' w).output } ∧
    ((node P w).output → (node P' w).output)
  steps : P.steps.val <+: P'.steps.val
  publics : P.publics.val <+: P'.publics.val
  region : ∀ r < P.regions.val.length, r < P'.regions.val.length ∧ (region P' r).stream = (region P r).stream
theorem Goes.grows (h : Goes c c') : Grows c.plan c'.plan :=
  ⟨fun w hw => ⟨hw.trans_le h.1.nodes.1, h.1.nodes.2 w hw⟩, h.1.lists.1, h.1.lists.2.1, fun r hr => ⟨hr.trans_le h.1.regions.1, (h.1.regions.2 r hr).1⟩⟩
theorem grows_of_keeps {P : Plan} (h : Build.Keeps c P) : Grows c.plan P :=
  ⟨fun w hw => by obtain ⟨a, b⟩ := prefix_get h.lists.1 hw; exact ⟨a, by simp only [node, b], by simp only [node, b]; exact id⟩, h.lists.2.1,
    h.lists.2.2.1, fun r hr => ⟨hr.trans_le h.regions.1, (h.regions.2 r hr).1⟩⟩

/-- A wire with its ring, count and round; one that is drawn from the sources; one that a place keeps; and one that a place reads. -/
def Wired (P : Plan) (w : Wire) (ring : Ring) (count r : ℕ) : Prop := IsWire P w.val ring count ∧ (node P w.val).ready.val = r
def Sourced (P : Plan) (w : Wire) : Prop := w.val < P.nodes.val.length ∧
  ∃ r a, (node P w.val).op = .Drawn r a ∧ r.val < P.regions.val.length ∧ (region P r.val).stream = .Source
def IsOp (P : Plan) (w : Wire) (op : seed_engine.program.Op) : Prop := w.val < P.nodes.val.length ∧ (node P w.val).op = op
def Read (P : Plan) (w : ℕ) : Prop := ∃ s ∈ P.steps.val, ∃ f ∈ s.form, w ∈ reads f
def Marked (P : Plan) (w : Wire) : Prop := w.val < P.nodes.val.length ∧ (node P w.val).output = true
section
variable {P P' : Plan} (g : Grows P P')
include g
theorem Grows.isWire {w r k} (h : IsWire P w r k) : IsWire P' w r k := by
  obtain ⟨a, b, d⟩ := h; obtain ⟨x, y, -⟩ := g.node w a; exact ⟨x, by rw [y]; exact b, by rw [y]; exact d⟩
theorem Grows.wired {w r k t} (h : Wired P w r k t) : Wired P' w r k t := ⟨g.isWire h.1, by rw [(g.node _ h.1.1).2.1]; exact h.2⟩
theorem Grows.isOp {w op} (h : IsOp P w op) : IsOp P' w op := ⟨(g.node _ h.1).1, by rw [(g.node _ h.1).2.1]; exact h.2⟩
theorem Grows.sourced {w} (h : Sourced P w) : Sourced P' w := by
  obtain ⟨a, r, i, b, d, e⟩ := h
  exact ⟨(g.node _ a).1, r, i, by rw [(g.node _ a).2.1]; exact b, (g.region _ d).1, (g.region _ d).2.trans e⟩
theorem Grows.read {w} (h : Read P w) : Read P' w := let ⟨s, a, b⟩ := h; ⟨s, g.steps.subset a, b⟩
theorem Grows.marked {w} (h : Marked P w) : Marked P' w := ⟨(g.node _ h.1).1, (g.node _ h.1).2.2 h.2⟩
theorem Grows.told {u r k t} (h : Told P u r k t) : Told P' u r k t := by
  obtain ⟨⟨a, b, d⟩, p, hp, e⟩ := h
  obtain ⟨x, y⟩ := prefix_get g.publics a
  obtain ⟨z, v⟩ := prefix_get g.steps hp
  exact ⟨⟨x, by simp only [shown, y]; exact b, by simp only [shown, y]; exact d⟩, p, z, by simp only [step, v]; exact e⟩
end
theorem Told.mono {P : Plan} {u r k t t'} (h : Told P u r k t) (e : t ≤ t') : Told P u r k t' :=
  let ⟨a, p, b, d, f, g⟩ := h; ⟨a, p, b, d, f.trans e, g⟩

/-- c' has these wires, public vectors and places more. -/
structure Adds (c c' : Program) (ns : List Node) (us : List Shown) (ss : List Step) : Prop where
  nodes : c'.plan.nodes.val = c.plan.nodes.val ++ ns
  publics : c'.plan.publics.val = c.plan.publics.val ++ us
  steps : c'.plan.steps.val = c.plan.steps.val ++ ss
  regions : c'.plan.regions.val.length ≤ c.plan.regions.val.length + 1
  same : c'.plan.folds = c.plan.folds ∧ c'.plan.ties = c.plan.ties ∧ c'.wide = c.wide
theorem St.may (h : St c n) {x : Call} {K} (ok : x.Ok c) (hk : x.cost c ≤ K) (hn : n + K < 2 ^ 31) : May c x :=
  let ⟨k, a, b⟩ := h.built; ⟨k, b, ok, by omega⟩
theorem St.next (E : Engine) (h : St c n) {x : Call} {K ns us ss} (ok : x.Ok c) (hk : x.cost c ≤ K) (hn : n + K < 2 ^ 31)
    (A : Adds c (x.next c) ns us ss) (hl : ns.length ≤ K ∧ us.length ≤ K ∧ ss.length ≤ K ∧ 1 ≤ K)
    (hr : (∀ y ∈ ns, y.ready.val * 512 ≤ n + K) ∧ ∀ y ∈ us, y.ready.val * 512 ≤ n + K)
    (hm : ∀ s ∈ ss, ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length + ns.length)
    (hx : (∀ U b, x ≠ .guard U b) ∧ ∀ b, x ≠ .seal b := by exact ⟨nofun, nofun⟩) : St (x.next c) (n + K) ∧ Goes c (x.next c) := by
  obtain ⟨k, a, b⟩ := h.built
  have := h.lengths; have := A.regions
  refine ⟨⟨⟨n + K, le_rfl, .call x b ok (by omega) hn⟩, by simp only [A.nodes, A.publics, A.steps, List.length_append]; omega,
    ⟨fun y hy => ?_, fun y hy => ?_⟩, fun s hs a ha => ?_, by rw [A.same.1, A.same.2.1]; exact h.bare⟩,
    E.grows _ _ (h.may ok hk hn), A.same.2.2, ((Build.OfKind.refl c).call x hx.1 hx.2).2, x.next_packs c⟩
  · rw [A.nodes] at hy
    exact (List.mem_append.1 hy).elim (fun t => (h.rounds.1 y t).trans (by omega)) (hr.1 y)
  · rw [A.publics] at hy
    exact (List.mem_append.1 hy).elim (fun t => (h.rounds.2 y t).trans (by omega)) (hr.2 y)
  · rw [A.steps] at hs; rw [A.nodes, List.length_append]
    exact (List.mem_append.1 hs).elim (fun t => (h.masks s t a ha).trans_le (by omega)) fun t => hm s t a ha
/-- Each given wire is known to no holder and meets S. -/
def Only (S : ℕ → Prop) (P : Plan) : Prop := ∀ w < P.nodes.val.length, (node P w).op = .Given → (node P w).known.val = 0 ∧ S w
/-- c' grows from c, and its new given wires lie in l. -/
structure Go (l : List ℕ) (c c' : Program) : Prop where
  goes : Goes c c'
  frame : ∀ S, Only S c.plan → Only (fun w => S w ∨ w ∈ l) c'.plan
theorem Go.refl (c : Program) : Go [] c c := ⟨.refl c, fun _ h w a b => ⟨(h w a b).1, .inl (h w a b).2⟩⟩
theorem Go.trans {l l'} (a : Go l c c') (b : Go l' c' c'') : Go (l ++ l') c c'' := ⟨a.goes.trans b.goes, fun S h w x y =>
  let ⟨u, v⟩ := b.frame _ (a.frame S h) w x y; ⟨u, (or_assoc.1 v).imp_right List.mem_append.2⟩⟩
theorem Go.mono {l l'} (a : Go l c c') (h : ∀ w ∈ l, w ∈ l') : Go l' c c' := ⟨a.goes, fun S o w x y =>
  let ⟨u, v⟩ := a.frame S o w x y; ⟨u, v.imp_right (h w)⟩⟩
theorem Go.grows {l} (h : Go l c c') : Grows c.plan c'.plan := h.goes.grows
instance {l} : CoeOut (Go l c c') (Goes c c') := ⟨Go.goes⟩
theorem Adds.go {ns us ss l} (A : Adds c c' ns us ss) (g : Goes c c') (h : ∀ i < ns.length, ns[i]!.op = .Given →
    ns[i]!.known.val = 0 ∧ c.plan.nodes.val.length + i ∈ l) : Go l c c' := by
  refine ⟨g, fun S o w x y => ?_⟩
  by_cases a : w < c.plan.nodes.val.length
  · have e : node c'.plan w = node c.plan w := by simp [node, A.nodes, List.getElem?_append_left a]
    rw [e] at y ⊢
    exact ⟨(o w a y).1, .inl (o w a y).2⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 a)
    have e : node c'.plan (c.plan.nodes.val.length + i) = ns[i]! := by simp [node, A.nodes, List.getElem?_append_right]
    rw [e] at y ⊢
    rw [A.nodes, List.length_append] at x
    exact ⟨(h i (by omega) y).1, .inr (h i (by omega) y).2⟩
theorem Adds.pure {ns us ss} (A : Adds c c' ns us ss) (g : Goes c c') (h : ∀ y ∈ ns, y.op ≠ .Given) : Go [] c c' :=
  A.go g fun _ a b => absurd b (h _ (bang_mem a))
/-- The last of the new wires. -/
theorem Adds.last (h : St c n) (hn : n + 4 < 2 ^ 31) {t x us ss} (A : Adds c c' (t ++ [x]) us ss) (ht : t.length ≤ 2)
    (hs : ∀ s ∈ ss, ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length + t.length) {w : Wire} (hw : w = word (c.plan.nodes.val.length + t.length)) :
    Has c' w.val ∧ node c'.plan w.val = x := by
  have := h.lengths
  have e : w.val = c.plan.nodes.val.length + t.length := by rw [hw, wval (by omega)]
  rw [e]
  refine ⟨⟨by simp [A.nodes], fun s m _ q => ?_⟩, by simp only [node, A.nodes, get_snoc]⟩
  obtain ⟨a, ha, q⟩ := Option.map_eq_some_iff.1 q
  rw [A.steps] at m
  rcases List.mem_append.1 m with m | m
  · have := h.masks s m a ha; omega
  · have := hs s m a ha; omega
theorem Adds.told (h : St c n) (hn : n + 4 < 2 ^ 31) {ns y s} (A : Adds c c' ns [y] [s]) {u : Public} (hu : u = word c.plan.publics.val.length)
    (e : s.public = some u) (m : s.mask = none ∨ s.read = true) (g : y.given = false := by rfl) :
    Told c'.plan u y.ring y.count.val s.round.val ∧ shown c'.plan u.val = y ∧ s ∈ c'.plan.steps.val := by
  have := h.lengths
  have v : u.val = c.plan.publics.val.length := by rw [hu, wval (by omega)]
  have a : shown c'.plan u.val = y := by simp [shown, v, A.publics]
  have b : step c'.plan c.plan.steps.val.length = s := by simp [step, A.steps]
  exact ⟨⟨⟨by simp [v, A.publics], by rw [a], by rw [a], by simp [IsPicks, a, g]⟩, c.plan.steps.val.length, by simp [A.steps], by rw [b]; exact ⟨e, le_rfl, m⟩⟩, a, by simp [A.steps]⟩

/-- A source or a kept wire is no mask of a further slot. -/
theorem not_also {G : Plan} (F : FlowOk G) {w : ℕ} (h : (∃ r a, (node G w).op = .Drawn r a ∧ (region G r.val).stream = .Source) ∨ (node G w).op = .Shown) :
    ∀ s ∈ G.steps.val, ∀ a ∈ s.also.val, a.1.val ≠ w := by
  rintro s hs a ha rfl
  obtain ⟨r, i, e, u⟩ := F.also.2 s hs a ha
  rcases h with ⟨r', i', e', u'⟩ | e' <;> rw [e'] at e <;> rcases e with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  cases u.symm.trans u'

end Refine.Frazil.Joined
