import Refine.RimeOpen.Proof.FramedMoves
import Refine.RimeOpen.Proof.FramedHash
import Refine.RimeOpen.Proof.FramedCounts
/-! # Heads add no term: the whole game and the bounds -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Frames
attribute [local instance] plainForm
open Classical Function Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α β : Type}

theorem law_bind {Q σ : Type} {V : Q → Type} (h : (x : Q) → σ → PMF (V x × σ)) (p : Prog Q V α) (f : α → Prog Q V β) :
    ∀ s, lawWith h (p.bind f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p with
  | ret a => exact fun s => (PMF.pure_bind (a, s) fun r => lawWith h (f r.1) r.2).symm
  | draw l k ih => exact fun s => (congrArg l.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact fun s => (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
/-- What the player notes of a state of the game. -/
def noteOf (s : State φ κ) : Noted φ κ := ⟨s.description, s.processes.map fun z => (z.2.1, z.2.2.gid)⟩
section
variable (code : Tables φ κ → rime.Ext) (g : Tables φ κ)
theorem law_hash (y : Bytes) (k : B (coding φ κ).L → Bare φ κ α) (s) : lawWith (host code g) (.ask (.inl (.inr y)) k) s =
    lawWith (host code g) (k (Whole.shown (coding φ κ) false y (g (.inr (.o y))))) s := by
  exact (congrArg (PMF.bind · _) (show host code g (.inl (.inr y)) s = .pure (Whole.shown _ false y (g (.inr (.o y))), s) from
    PMF.pure_map _ _)).trans (PMF.pure_bind ..)
theorem law_send {y s} (hs : s.void = false) {w : Key × Seed → Option Bytes × State φ κ}
    (h : ∀ τ, serve (X := code g) g.oracles τ.1 τ.2 y s = ok (w τ)) (k : Option Bytes → Bare φ κ α) {F : Key × Seed → α × State φ κ}
    (hk : ∀ τ, lawWith (host code g) (k (w τ).1) (w τ).2 = .pure (F τ)) : lawWith (host code g) (.ask (.inr y) k) s = (unif _).map F := by
  rw [lawWith, host, if_neg (by simp [hs]), PMF.monad_map_eq_map, PMF.bind_map]
  simp only [comp_def, h, returned_ok, Option.getD_some, hk]
  rfl
theorem law_void {y s} (hs : s.void = true) (k : Option Bytes → Bare φ κ α) :
    lawWith (host code g) (.ask (.inr y) k) s = lawWith (host code g) (k none) s := by
  rw [lawWith, host, if_pos hs, PMF.pure_bind]
/-- In a void game the player gives no reply. -/
theorem unframe_void (vk y t) {s : State φ κ} (hs : s.void = true) : ∃ t', lawWith (host code g) (unframe vk (.inr y) t) s = .pure ((none, t'), s) := by
  obtain ⟨y, q⟩ := y
  cases y <;> simp only [unframe] <;> (try split_ifs) <;> first | exact ⟨_, rfl⟩ | exact ⟨_, (law_void code g hs _).trans rfl⟩
variable (hℓ : ℓ ∈ lines) {vk : Outer.Keys ℓ (φ.world κ)} {s : State φ κ} {w : Key × Seed → Option Bytes × State φ κ} (hs : s.void = false)
include hℓ hs
theorem law_headed {y q m step b} (e : stepOf (y, q) = some (m, step, b)) (h : ∀ τ, serve (X := code g) g.oracles τ.1 τ.2 y s = ok (w τ)) :
    lawWith (host code g) (headed (noteOf s) m step b y) s = (unif _).map fun τ => ((tag g.oracles s (y, q) (w τ).1, noteOf (w τ).2), (w τ).2) := by
  refine law_send code g hs h _ fun τ => ?_
  obtain ⟨e1, e2, -⟩ := serve_same (X := code g) (by rintro p rfl; cases e) (by rintro i b rfl; cases e) (h τ)
  rw [show noteOf (w τ).2 = noteOf s by rw [noteOf, e1, e2]; rfl, tag, e]
  simp only [noteOf, List.getElem?_map, Prog.bind]
  rcases (w τ).1 with _ | v
  · rfl
  rcases s.processes[m]? with _ | z
  · rfl
  refine (law_hash code g _ _ _).trans ?_
  exact congrArg (fun a => PMF.pure ((some (a ++ v), _), _)) (seen_head hℓ g ..)
theorem law_unframe (hk : s.vk = vk) (names : ∀ p ∈ s.description, Names p) {y} (hy : Passes y)
    (h : ∀ τ, serve (X := code g) g.oracles τ.1 τ.2 y.1 s = ok (w τ)) :
    lawWith (host code g) (unframe vk (.inr y) (noteOf s)) s = (unif _).map fun τ => ((tag g.oracles s y (w τ).1, noteOf (w τ).2), (w τ).2) := by
  obtain ⟨y, q⟩ := y
  have plain (h1 : ∀ p, y ≠ .name p) (h2 : ∀ i b, y ≠ .recover i b) : lawWith (host code g) ((·, noteOf s) <$> send y) s =
      (unif _).map fun τ => (((w τ).1, noteOf (w τ).2), (w τ).2) := law_send code g hs h _ fun τ => by
    obtain ⟨e1, e2, -⟩ := serve_same (X := code g) h1 h2 (h τ)
    rw [show noteOf (w τ).2 = noteOf s by rw [noteOf, e1, e2]; rfl]; rfl
  rcases y with p | i | ⟨n, b⟩ | ⟨i, b⟩ | ⟨i, gid⟩ | n | ⟨n, b⟩ | ⟨n, b, u, c, e⟩ | ⟨n, b⟩ | ⟨n, b, u, c, e⟩
  · refine law_send code g hs h _ fun τ => ?_
    rw [← Result.ok_injective (h τ), ← hk]
    by_cases c : s.description = none ∧ Names p ∧ ∀ j ∉ κ.C, s.vk j = some (p.keys j)
    · rw [if_pos c, if_pos (show (noteOf s).description = none ∧ _ from c)]; rfl
    · rw [if_neg c, if_neg (show ¬ ((noteOf s).description = none ∧ _) from c)]; rfl
  · exact plain nofun nofun
  · exact plain nofun nofun
  · refine law_send code g hs h _ fun τ => ?_
    obtain ⟨e1, -, ⟨e2, e3⟩ | ⟨e2, p, y, x, G', e3, e4, e5, e6⟩⟩ := serve_recover (X := code g) (h τ)
    · rw [show noteOf (w τ).2 = noteOf s by rw [noteOf, e1, e3]; rfl, e2]; rfl
    have gid : G'.gid = gidAt g.oracles p y := by
      rw [run_check _ _ _ _ (decode_some e4)] at e5
      split at e5 <;> cases e5; rfl
    simp only [e2, noteOf, e1, e6, e3, Option.bind_some, e4, Prog.bind, Option.map_eq_map, Option.map_some, List.map_append, List.map_cons,
      List.map_nil, gid, ← seen_name hℓ g (names p e3) (decode_some e4)]
    exact (law_hash code g _ _ _).trans ((law_hash code g _ _ _).trans ((law_hash code g _ _ _).trans rfl))
  · exact plain nofun nofun
  · exact (congrArg (lawWith _ · s) (if_neg (not_not.2 hy))).trans (law_headed code g hℓ hs rfl h)
  · exact law_headed code g hℓ hs rfl h
  · exact (congrArg (lawWith _ · s) (if_neg (not_not.2 hy))).trans (law_headed code g hℓ hs rfl h)
  · exact law_headed code g hℓ hs rfl h
  · exact (congrArg (lawWith _ · s) (if_neg (not_not.2 hy))).trans (law_headed code g hℓ hs rfl h)
omit hℓ hs in
theorem unframe_held (t) {y : Call φ κ × Slice U8} (hy : ¬ Passes y) : unframe vk (.inr y) t = pure (none, t) := by
  obtain ⟨y, q⟩ := y
  cases y <;> first | exact (hy trivial).elim | exact if_pos hy
end

variable {D : Description (G φ κ) → Slice U8} {L : Description (G φ κ) → KeyLinks φ κ × Links φ κ}
/-- The game is void, or it follows the model. -/
def Runs (O : Oracles φ κ) (L : Description (G φ κ) → KeyLinks φ κ × Links φ κ) (vk : Outer.Keys ℓ (φ.world κ)) (s : State φ κ) : Prop :=
  s.void = true ∨ ∃ f m, Sim O L vk s f m
/-- One call of the game without heads returns, and the game runs on. -/
theorem served [rime.Ext] {O : Oracles φ κ} (M : Meets O D L) (A : Acknowledges O) {vk s f m} (h : Sim O L vk s f m) (y) :
    ∃ w : Key × Seed → Option Bytes × State φ κ, ∀ τ, serve O τ.1 τ.2 y s = ok (w τ) ∧ Runs O L vk (w τ).2 := by
  choose r s' e k using fun τ => keeps M A h τ y
  exact ⟨fun τ => (r τ, s' τ), fun τ => ⟨e τ, (k τ).symm.imp (·.1) fun a => ⟨_, _, a.2⟩⟩⟩
theorem run_same (hℓ : ℓ ∈ lines) (code : Tables φ κ → rime.Ext) (g : Tables φ κ) (hc : Computes (X := code g) φ g.oracles)
    (M : Meets (X := code g) g.oracles D L) (A : @Acknowledges _ _ _ (code g) g.oracles) (vk) (F : α → State φ κ → β)
    (p : Prog (Sent φ κ) (Heard φ κ) α) : ∀ s t, Runs g.oracles L vk s → (s.void = false → t = noteOf s) →
      (lawWith (hostFramed code g) p s).map (fun z => F z.1 z.2) = (lawWith (host code g) (p.serve (unframe vk) t) s).map fun z => F z.1.1 z.2 := by
  let _ := code g
  induction p with
  | ret a => exact fun s t _ _ => (PMF.pure_map _ _).trans (PMF.pure_map (fun z : (α × Noted φ κ) × State φ κ => F z.1.1 z.2) ((a, t), s)).symm
  | draw l k ih =>
    exact fun s t h h' => (PMF.map_bind _ _ _).trans ((congrArg l.bind (funext fun b => ih b s t h h')).trans (PMF.map_bind _ _ _).symm)
  | ask x k ih =>
    intro s t h ht
    rw [lawWith, Prog.serve, law_bind, PMF.map_bind, PMF.map_bind]
    cases x with
    | inl o =>
      obtain ⟨z, m, e⟩ := (lifts φ κ).2.1 o
      rw [show hostFramed code g (.inl o) s = _ from e code g s, PMF.pure_bind,
        show lawWith (host code g) (unframe vk (.inl o) t) s = .pure ((m (g z), t), s) from
          (congrArg (PMF.bind · _) (e code g s)).trans (PMF.pure_bind ..), PMF.pure_bind]
      exact ih _ s t h ht
    | inr y =>
      cases hv : s.void with
      | true =>
        obtain ⟨t', e⟩ := unframe_void code g vk y t hv
        rw [e, hostFramed, if_pos hv, PMF.pure_bind, PMF.pure_bind]
        exact ih _ s t' h fun a => by rw [hv] at a; cases a
      | false =>
        obtain ⟨f, m, sim⟩ := h.resolve_left (by simp [hv])
        obtain rfl := ht hv
        rw [hostFramed, if_neg (by simp [hv]), PMF.monad_map_eq_map, PMF.bind_map]
        by_cases hy : Passes y
        · obtain ⟨w, hw⟩ := served M A sim y.1
          rw [law_unframe code g hℓ hv sim.vk1 (fun p a => (sim.names p (sim.desc ▸ a)).1) hy fun τ => (hw τ).1, PMF.bind_map]
          refine congrArg _ (funext fun τ => ?_)
          simp only [comp_def, framed_call hℓ hc M sim hy (hw τ).1, returned_ok, Option.getD_some]
          exact ih _ _ _ (hw τ).2 fun _ => rfl
        · simp only [comp_def, held_back (faces hℓ hc M sim) hy, returned_ok, Option.getD_some, unframe_held _ hy]
          rw [PMF.bind_const, show lawWith (host code g) (pure (none, noteOf s)) s = .pure ((none, noteOf s), s) from rfl, PMF.pure_bind]
          exact ih _ s _ h ht
theorem keys_made (I : Identifies) [rime.Ext] {O : Oracles φ κ} (hc : Computes φ O) (seed) : identities (κ := κ) seed = ok fun j =>
    if j ∈ κ.C then none else if φ.made (hk O (.identity (seed j))) then some (φ.pub (hk O (.identity (seed j)))) else none :=
  each_ok _ _ fun j => by
    split
    · rfl
    · obtain ⟨r, e, hr⟩ := spec_imp_exists ((I φ κ O hc).2 (arr 32#usize (seed j)))
      rw [key_arr] at hr; dsimp only at hr
      rw [e, bind_tc_ok]; split at hr
      · obtain ⟨y, rfl, a⟩ := hr; simp only [*, if_true, fixed, fix_B]
      · obtain ⟨y, rfl, -⟩ := hr; simp only [*, if_false, Bool.false_eq_true]
/-- The first state follows the model, if each honest seed gives a key. -/
theorem started (I : Identifies) [rime.Ext] {O : Oracles φ κ} (hc : Computes φ O) {seed vk} (e : identities (κ := κ) seed = ok vk)
    (good : ¬ ∃ j ∉ κ.C, vk j = none) :
    Runs O L vk ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, [], false, false⟩ := by
  obtain rfl := Result.ok_injective ((keys_made I hc seed).symm.trans e)
  have made (j) (hj : j ∉ κ.C) : φ.made (hk O (.identity (seed j))) = true := by
    by_contra a; exact good ⟨j, hj, by simp [hj, a]⟩
  exact .inr ⟨Front.start, ⟨seed, _, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, []⟩,
    rfl, rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, by simp [hj, made j hj]⟩, rfl, rfl, fun _ a => by simp at a, rfl,
    ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
    fun _ => ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩⟩
theorem wins_same (R : Refines) (I : Identifies) (hℓ : ℓ ∈ lines) (code : Tables φ κ → rime.Ext)
    (hc : ∀ g, Computes (X := code g) φ g.oracles) (k least win) (A : Framed φ κ (Forgery (G φ κ))) :
    winsFramed code k least win A = wins code k least win A.bare := funext fun g => by
  let _ := code g
  obtain ⟨D, L, M⟩ := meets R hℓ (hc g)
  refine congrArg (fun p : PMF Bool => p true) (congrArg (unif _).bind (funext fun seed => ?_))
  cases e : returned (identities (κ := κ) seed) with
  | none => rfl
  | some vk =>
    refine ite_congr rfl (fun _ => rfl) fun good => ?_
    refine (run_same hℓ code g (hc g) M (I φ κ _ (hc g)).1 vk
      (fun a s => s.crashed || !s.void && value (oracle g.oracles) () (Outer.final k least win a s.judged)) _ _ ⟨none, []⟩
      (started I (hc g) (decode_some (P := fun y => _ = ok y) e) good) fun _ => rfl).trans ?_
    symm
    show PMF.map _ (lawWith _ (Prog.bind _ _) _) = _
    rw [law_bind, PMF.map_bind]
    exact congrArg _ (funext fun _ => PMF.pure_map _ _)

theorem unframed_of (R : Refines) (I : Identifies) : Unframed := fun φ ℓ hℓ κ =>
  ⟨fun code hc k least win A => ⟨wins_same R I hℓ code hc k least win A, by rw [chanceFramed, wins_same R I hℓ code hc]; rfl⟩,
    fun _ _ _ h => ⟨sends h, fun _ => counts h, gains h⟩, fun vk => Model.Hosted.pointwise_one _ (one vk), fun _ _ _ _ => rfl,
    fun F q d h N => ⟨funext fun _ => Model.Hosted.tree_shadow .., lifted F q d h N⟩⟩
theorem boundedFramed_of (u : Unframed) (b : Bounded) : BoundedFramed := by
  intro φ ℓ hl κ code hc U i y hf hy k hk win N A v' hs hv
  obtain ⟨e, c, -, -, qq⟩ := u φ ℓ hl κ
  obtain ⟨s, cc, g⟩ := c _ A N hs
  rw [(e code hc k False win A).2, (e code hc k True win A).2]
  refine b φ ℓ hl κ code hc U i y hf hy k hk win N A.bare v' s ?_
  rcases hv with ⟨v, rfl, p, hb⟩ | ⟨q, rfl, hq⟩ | ⟨F, q, d, h, rfl, rfl, c1, c2⟩
  · exact .inl ⟨fun k n => p _ _, g v hb⟩
  · exact .inr (.inl ⟨_, rfl, cc q hq⟩)
  · exact .inr (.inr ⟨F.bare, q, d, _, rfl, (qq F q d h N).1.symm, ((qq F q d h N).2 c2).1 c1⟩)
theorem numbersFramed_of (u : Unframed) (b : Numbers) : NumbersFramed := by
  intro φ ℓ hl κ code hc U i k hp hcap win A qH N hq hs
  obtain ⟨e, c, -⟩ := u φ ℓ hl κ
  obtain ⟨s, cc, -⟩ := c _ A N hs
  rw [(e code hc k False win A).2, (e code hc k True win A).2]
  exact b φ ℓ hl κ code hc U i k hp hcap win A.bare _ N (cc qH hq) s
end Rime.Tie.OpenTie.Code.Frames
