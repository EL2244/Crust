import Aggregate.Outer.Proof.Compile
import Aggregate.Outer.Statement.Named
open Aggregate.Iop.Compile

/-! # Named lists: proofs -/

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Chains
open Compressed (DB)
variable {T : Sorts} {I : Type}

/-- A chain, a round and a cell, with the key added or dropped. -/
def upChain : Chain T → Chain (Named T I)
  | .first c m => .first c m
  | .next ch i v m => .next (upChain ch) i v m
@[inherit_doc upChain] def downFlat (f : Compile.Flat (Named T I)) : Compile.Flat T := ⟨f.msg, f.words⟩
@[inherit_doc upChain] def downRound (a : Compile.Flat (Named T I) × T.Y) : Compile.Flat T × T.Y := (downFlat a.1, a.2)
@[inherit_doc upChain] def downCell : Cell (Named T I) → Cell T
  | .leaf t x r => .leaf t x r
  | .node p a b => .node p a b
  | .keys l => .keys l.2
  | .round c i v m => .round c i v m
/-- The verifier and the game that drop the key of a list. -/
def dropName (V : Verifier T) : Verifier (Named T I) where
  rounds := V.rounds
  line := V.line
  commits := V.commits
  depth := V.depth
  rowLen := V.rowLen
  root := V.root
  kd := V.kd
  accepts l tr m := V.accepts l.2 (tr.map downRound) m
  checks l := V.checks l.2
  wit l := V.wit l.2
  doomed l tr := V.doomed l.2 (tr.map downRound)
  ext l := V.ext l.2
  finds l m := V.finds l.2 (downFlat m)
  witnessed l _ h := V.witnessed l.2 _ h
@[inherit_doc dropName] def namedGame (G : Game T) (I : Type) : Game (Named T I) :=
  ⟨G.dig, G.cv, G.stream, G.len, G.fill, fun c => dropName (G.V c)⟩

theorem named_rules [Fintype T.Val] [Fintype T.Y] {G : Game T} {N : NumsFR} (h : Rules G N) : Rules (namedGame G I) N where
  digs := h.digs
  cvs := h.cvs
  streams := h.streams
  rb c := ⟨fun l => (h.rb c).init l.2, fun l tr m h1 h2 h3 => by
      have := (h.rb c).step l.2 (tr.map downRound) (downFlat m) (by rw [List.length_map]; exact h1) h2 (by
        cases tr <;> exact h3)
      simpa only [namedGame, dropName, List.map_append, List.map_cons, List.map_nil, List.length_map, downRound] using this,
    fun l tr m h1 h2 => (h.rb c).final l.2 _ m (by rw [List.length_map]; exact h1) h2⟩
  exact c l tr m rows h1 h2 := h.exact c l.2 (tr.map downRound) m rows (by rw [List.map_map]; exact h1) fun t x row e =>
    let ⟨i, a, e1, e2, e3⟩ := h2 t x row e
    ⟨i, downRound a, e1, by rw [List.getElem?_map, e2]; rfl, e3⟩
  roots := h.roots
  lines := h.lines
  rounds := h.rounds
  places := h.places

section Views
variable {G : Game T} (j : I) {D : DB (Cell (Named T I)) T.Val}
@[simp] theorem up_cls (ch : Chain T) : (upChain (I := I) ch).cls = ch.cls := by induction ch <;> simp_all [upChain, Chain.cls]
@[simp] theorem up_num (ch : Chain T) : (upChain (I := I) ch).num = ch.num := by cases ch <;> rfl
@[simp] theorem up_msg (ch : Chain T) : (upChain (I := I) ch).msg = ch.msg := by cases ch <;> rfl
theorem up_start (ch : Chain T) : (upChain (I := I) ch).start = upChain ch.start := by
  induction ch <;> simp_all [upChain, Chain.start]
theorem up_last (ch : Chain T) : (upChain ch).last = nameCell j ch.last := by
  cases ch <;> simp [upChain, Chain.last, nameCell]
theorem up_cells (ch : Chain T) : (upChain ch).cells = ch.cells.map (nameCell j) := by
  induction ch with
  | first c m => rfl
  | next ch i v m ih => simp only [upChain, Chain.cells, List.map_cons, ih, ← up_last j]
theorem down_name (c : Cell T) : downCell (nameCell j c) = c := by cases c <;> rfl
theorem name_label (c : Cell T) : (nameCell j c).label = c.label := by cases c <;> rfl
theorem name_key (c : Cell T) (u) : (namedGame G I).key (nameCell j c) u = G.key c u := by cases c <;> rfl
theorem name_field (c : Cell T) (p) : (namedGame G I).field (nameCell j c) p = G.field c p := by
  cases c <;> cases p <;> rfl
theorem name_fits (ch : Chain T) (c : Cell T) : (namedGame G I).Fits (upChain ch) (nameCell j c) ↔ G.Fits ch c := by
  cases c <;> simp [Game.Fits, nameCell, namedGame, dropName, up_start]
theorem up_linked (ch : Chain T) : (namedGame G I).Linked D (upChain ch) ↔ G.Linked (D ∘ nameCell j) ch := by
  induction ch with
  | first c m => rfl
  | next ch i v m ih => simp only [upChain, Game.Linked, ih, up_num, up_last j]; rfl
theorem reads_up {ch : Chain T} {c} (h : G.Reads (D ∘ nameCell j) ch c) : (namedGame G I).Reads D (upChain ch) (nameCell j c) := by
  induction h with
  | own h => exact .own (up_cells j ch ▸ List.mem_map_of_mem h)
  | down _ h2 h3 h4 ih => exact .down ih ((name_fits j _ _).2 h2) h3 (by rw [name_field, name_label, name_key, h4])
theorem reads_down {ch : Chain T} {c} (h : (namedGame G I).Reads D (upChain ch) c) (hc : c.label ≠ .keys) :
    G.Reads (D ∘ nameCell j) ch (downCell c) := by
  have back : ∀ c : Cell (Named T I), c.label ≠ .keys → nameCell j (downCell c) = c := fun c hc => by
    cases c <;> first | rfl | exact absurd rfl hc
  induction h with
  | own h =>
    obtain ⟨c, h1, rfl⟩ := List.mem_map.1 (up_cells j ch ▸ h)
    rw [down_name]
    exact .own h1
  | @down c' c u _ h2 h3 h4 ih =>
    have hc' : c'.label ≠ .keys := by
      intro e
      cases c' with
      | keys l => cases h4
      | _ => cases e
    rw [← back c hc] at h2 h3
    rw [← back c hc, ← back c' hc', name_field, name_label, name_key] at h4
    exact .down (ih hc') ((name_fits j _ _).1 h2) h3 h4
theorem flat_up (ch : Chain T) : downFlat ((namedGame G I).flat D (upChain ch)) = G.flat (D ∘ nameCell j) ch := by
  have e (t x) : (fun row => (namedGame G I).Reads D (upChain ch) (.leaf t x row)) =
      fun row => G.Reads (D ∘ nameCell j) ch (.leaf t x row) :=
    funext fun row => propext ⟨fun h => reads_down j h nofun, fun h => reads_up j h⟩
  simp only [downFlat, Game.flat, up_msg, up_cls, up_num, Flat.mk.injEq, true_and]
  funext t x
  have same {A : Prop} [Decidable A] {P Q : T.Row → Prop} (h : P = Q) : (if h : A ∧ ∃ r, P r then h.2.choose else G.fill) =
      if h : A ∧ ∃ r, Q r then h.2.choose else G.fill := by subst h; rfl
  exact same (e t x)
theorem past_up (ch : Chain T) : ((namedGame G I).past D (upChain ch)).map (fun a => (a.1.msg, a.2)) =
    (G.past (D ∘ nameCell j) ch).map fun a => (a.1.msg, a.2) := by
  induction ch with
  | first c m => rfl
  | next ch i v m ih =>
    simp only [upChain, Game.past, List.map_append, ih, up_last j, Function.comp]
    cases D (nameCell j ch.last) <;> simp [Game.flat, namedGame]
theorem err_up {R} (h : G.Err (R ∘ nameCell j) (D ∘ nameCell j)) : (namedGame G I).Err R D := by
  obtain ⟨r, ⟨⟨h1, h2, h3⟩, u, h4, h5⟩, h6⟩ := h
  let r' : Run (Named T I) := ⟨upChain r.chain, r.rest, (some j, r.list), r.rows, r.nodes⟩
  have hash (c : Cell T) : r'.Hashes (nameCell j c) ↔ r.Hashes c := by cases c <;> simp [Run.Hashes, nameCell, r']
  refine ⟨r', ⟨⟨(up_linked j _).2 h1, by simpa [r', namedGame, dropName] using h2, fun c hc => ?_⟩, u,
    (up_last j _).symm ▸ h4, ?_⟩, ?_⟩
  · obtain ⟨c, rfl⟩ : ∃ c', c = nameCell j c' := ⟨downCell c, by cases c <;> first | rfl | (cases hc; rfl)⟩
    obtain ⟨a, u, c', b1, b2, b3⟩ := h3 c ((hash c).1 hc)
    exact ⟨(name_fits j _ _).2 a, u, nameCell j c', b1, b2.imp (hash c').2 fun h => up_cells j r.chain ▸ List.mem_map_of_mem h,
      by rw [name_field, name_label, name_key, b3]⟩
  · simp only [r', past_up j, up_cls, up_msg]
    exact h5
  · simp only [Game.Finds, Verifier.Finds, r', up_cls, up_start] at h6 ⊢
    rw [← flat_up j] at h6
    exact h6
theorem st_up (h : G.system.sys.ST (D ∘ nameCell j)) : (namedGame G I).system.sys.ST D :=
  let ⟨c, c', u, u', h1, h2, h3, h4, h5⟩ := h
  ⟨nameCell j c, nameCell j c', u, u', fun e => h1 (by rw [← down_name j c, e, down_name]), h2, h3,
    (name_label j c).trans (h4.trans (name_label j c').symm), (name_key j c u).trans (h5.trans (name_key j c' u').symm)⟩
end Views

theorem under_fails {Stmt : Type} {G : Game T} {X : Check T Stmt} {c : ℕ}
    (h : X.plain.Fails c fun R D => G.Err R D ∨ G.system.sys.ST D) (j : I) :
    (X.under j).plain.Fails c fun R D => (namedGame G I).Err R D ∨ (namedGame G I).system.sys.ST D :=
  ⟨fun x π => ⟨(h.1 x π).1, fun u => calls_via _ ((h.1 x π).2 u)⟩, fun x π R D ⟨u, hu, h1⟩ hw h2 =>
    (h.2 x π (R ∘ nameCell j) (D ∘ nameCell j) ⟨u, hu, ends_via _ h1⟩ (fun _ _ e => hw _ _ e) h2).imp (err_up j) (st_up j)⟩

theorem Proof.compileNamed : CompileNamed := by
  intro T I _ _ _ _ _ G N Stmt X names key c hR hN hX
  have hR' := named_rules (I := I) hR
  obtain ⟨hM, hP⟩ := keyedCalls _ _ I (namedGame G I).system (· = Label.keys) N hN (by rintro _ rfl h; cases h)
    (fun c p h => by cases c <;> first | (cases p <;> rfl) | cases h) (root_step _ _ N hR' hN).1
  have view_eq (k : I) (D : DB (Option I × Cell (Named T I)) T.Val) :
      view (S := (namedGame G I).system) (· = Label.keys) k D = D ∘ keyCell k := funext fun c => by
    cases c <;> simp [view, place, tag, keyCell, Game.system, Cell.label]
  refine compile_chains _ _ _ N _ (X.named names key) (c + 2) hM hN ⟨fun x π => ⟨Nat.le_add_left _ _, fun v =>
    ⟨Nat.le_add_left _ _, fun u => ⟨(hX.1 x π).1, fun w => calls_via _ (calls_via _ ((hX.1 x π).2 u))⟩⟩⟩, ?_⟩
  rintro x π R D ⟨v, hn, u, hu, w, hv, h1⟩ hw h2
  have hw' : DB.Within (R ∘ keyCell (key w)) (D ∘ keyCell (key w)) := fun c v h => hw _ v h
  refine hP (key w) D ?_
  rw [view_eq]
  refine ((under_fails hX (key v)).2 x π _ _ ⟨u, hu, ends_via _ h1⟩ hw' ?_).elim (root_accept _ _ N _ _ hR' hw').1 Or.inl
  simpa only [hn, hu, hv, Option.bind_some, Option.elim_some] using h2

/-! ## The named check runs the keyed check on a copy of the cells -/
section Copy
variable {Stmt : Type} (X : Check T Stmt) (names : Stmt → T.Keys) (key : T.Val → I)
/-- The copy for the name j. -/
def copyCell (j : I) (c : Option I × Cell T) : Option I × Cell (Named T I) := (c.1, nameCell j c.2)
theorem copy_injective (j : I) : Function.Injective (copyCell (T := T) j) := fun a b h =>
  Prod.ext (congrArg (·.1) h :) (by rw [← down_name j a.2, ← down_name j b.2]; exact congrArg (downCell ·.2) h)
theorem copy_ne (j : I) (l : T.Keys) (c) : copyCell j c ≠ (none, .keys (none, l)) := by
  obtain ⟨k, c⟩ := c
  cases c <;> simp [copyCell, nameCell]
theorem via_calls {C C' C'' V α : Type} (φ : C → C') (ψ : C' → C'') (p : Common.Prog C (fun _ => V) α) :
    ((p.via fun c => Common.call (R := fun _ => V) (φ c)).via fun c => Common.call (R := fun _ => V) (ψ c)) =
      p.via fun c => Common.call (R := fun _ => V) (ψ (φ c)) := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Common.Prog.draw μ) (funext ih)
  | ask c k ih => exact congrArg (Common.Prog.ask _) (funext ih)
theorem under_verify (j : I) (x π) : ((X.under j).keyed key).verify x π =
    ((X.keyed key).verify x π).via fun c => Common.call (copyCell j c) := by
  refine congrArg (Common.Prog.ask _) (funext fun u => congrArg (Common.Prog.ask _) (funext fun w => ?_))
  show _ = Common.Prog.via _ (Common.Prog.via _ _)
  rw [via_calls, via_calls]
  exact congrArg (Common.Prog.via · _) (funext fun c => by cases c <;> rfl)
theorem copy_ends {C C' V α : Type} (φ : C → C') {R : DB C' V} {a : α} : ∀ {p : Common.Prog C (fun _ => V) α},
    Ends (R ∘ φ) p a → Ends R (p.via fun c => Common.call (R := fun _ => V) (φ c)) a
  | .ret _, h => h
  | .draw _ _, ⟨x, h⟩ => ⟨x, copy_ends φ h⟩
  | .ask _ _, ⟨v, hv, h⟩ => ⟨v, hv, copy_ends φ h⟩
theorem ends_named {x π} (h : ∃ R, Ends R ((X.keyed key).verify x π) True) :
    ∃ R, Ends R ((X.named names key).verify x π) True := by
  obtain ⟨R, u, hu, h⟩ := h
  refine ⟨fun c => if c = (none, .keys (none, names x)) then some u else R (c.1, downCell c.2), u, if_pos rfl, ?_⟩
  beta_reduce
  rw [under_verify]
  refine copy_ends _ ?_
  rw [show (_ ∘ copyCell (key u) : DB _ _) = R from funext fun c => by
    simp only [Function.comp, if_neg (copy_ne (key u) _ c)]; simp only [copyCell, down_name]]
  exact ⟨u, hu, h⟩
theorem named_calls {c : ℕ} (h : ∀ x π, (X.plain.verify x π).Calls (fun _ => true) c) (x π) :
    ((X.named names key).verify x π).Calls (fun _ => true) (c + 2) :=
  ⟨Nat.le_add_left _ _, fun _ => ⟨Nat.le_add_left _ _, fun u => ⟨(h x π).1, fun _ => calls_via _ (calls_via _ ((h x π).2 u))⟩⟩⟩
end Copy

end Aggregate.Outer
