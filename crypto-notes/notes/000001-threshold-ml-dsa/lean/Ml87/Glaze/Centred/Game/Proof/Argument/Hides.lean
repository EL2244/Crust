import Ml87.Glaze.Centred.Game.Proof.Argument.HidesPool
import Ml87.Glaze.Centred.Game.Proof.Argument.Top
-- A copy of `Glaze.Centred.Game.Proof.Argument.Hides` at the constants of ML-DSA-87.
/-! # Openings are simulated, and the root is written -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Function Classical JointTest.Store
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (g : (z : Ora₃ Γ) → z.Ans)

/-! ## The flags stay -/
/-- Each result of the program has the property. -/
def Ends (P : α → Prop) (p : Code₃ Γ α) : Prop := ∀ r ∈ (fixed g p).support, P r
variable {g}
theorem Ends.pure {P : α → Prop} {a : α} (h : P a) : Ends g P (pure a) := fun r hr => by rwa [(PMF.mem_support_pure_iff ..).1 hr]
theorem Ends.seq {P : α → Prop} {P' : β → Prop} {p : Code₃ Γ α} {f : α → Code₃ Γ β} (h : Ends g P p) (h' : ∀ a, P a → Ends g P' (f a)) :
    Ends g P' (p >>= f) := fun r hr => by
  rw [fixed_seq] at hr
  obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact h' a (h a ha) r hr
theorem Ends.any (p : Code₃ Γ α) : Ends g (fun _ => True) p := fun _ _ => trivial
theorem Ends.map {P' : β → Prop} {p : Code₃ Γ α} {f : α → β} (h : Ends g (fun a => P' (f a)) p) : Ends g P' (f <$> p) :=
  h.seq fun _ ha => .pure ha
/-- A property of the flags that each write keeps. -/
def Lasting (P : Book Γ → Prop) : Prop := (∀ k T, P k → P { k with table := T }) ∧ ∀ k z v, P k → P (wrote k z v)
theorem Lasting.book {P : Book Γ → Prop} (h : Lasting P) (p : Pen Γ α) {k} (hk : P k) : Ends g (fun r => P r.2) (book p k) := by
  refine (run_eq g k p ▸ lawWith_inv (fun x k hk => ?_) p hk :)
  rcases x with z | ⟨z, v⟩
  · show Ends g (fun r => P r.2) (booking (.inl z) k)
    rw [booking]
    split_ifs
    · exact .map fun _ _ => hk
    · rcases k.table z with _ | v
      · exact .map fun _ _ => h.1 _ _ hk
      · exact .pure hk
  · have : booking (.inr ⟨z, v⟩) k = Pure.pure ((), wrote k z v) := by cases z <;> rfl
    rw [this]
    exact Ends.pure (h.2 _ _ _ hk)
theorem stays_leaf : Lasting fun k : Book Γ => k.overLeaf := ⟨fun _ _ => id, fun _ _ _ => .inl⟩
theorem stays_top : Lasting fun k : Book Γ => k.overTop ∧ ¬ k.overLeaf :=
  ⟨fun _ _ => id, fun _ _ _ h => ⟨.inl h.1, fun c => c.elim h.2 fun c => c.1 h.1⟩⟩
theorem Lasting.serving {P : Book Γ → Prop} (h : Lasting P) {σ : Type} {C : Finset (Party Γ.ρ)} {cap : ℕ}
    {run : Noted Γ → (x : Use Γ) → Book Γ × σ → Code₃ Γ (x.Ans × Book Γ × σ)} (hr : ∀ n x s, P s.1 → Ends g (fun r => P r.2.1) (run n x s)) (x s)
    (hs : P s.2.1) : Ends g (fun r => P r.2.2.1) (serving C cap readOne run x s) := by
  rcases x with z | x
  · exact .map (.map (h.book _ hs))
  · rw [Game.serving]
    split_ifs
    · exact .map (hr _ _ _ hs)
    · exact .pure hs
theorem Lasting.one {P : Book Γ → Prop} (h : Lasting P) (n x) (s : One Γ) (hs : P s.1) : Ends g (fun r => P r.2.1) (runOne n x s) := by
  rcases x with ⟨id, i, B, e⟩ | ⟨r, B⟩ | ⟨id, i, c, r⟩ | ⟨r, c, o⟩
  · exact .map (h.book _ hs)
  · exact .pure hs
  · rw [runOne]
    rcases s.2 (id, i) with _ | m
    · exact .pure hs
    · exact .map (h.book _ hs)
  · exact .map (h.book _ hs)
theorem Lasting.two {P : Book Γ → Prop} (h : Lasting P) (C n x) (s : Two' Γ) (hs : P s.1) : Ends g (fun r => P r.2.1) (runTwo C n x s) := by
  obtain ⟨k, u⟩ := s
  rcases x with ⟨id, i, B, e⟩ | ⟨r, B⟩ | ⟨id, i, c, r⟩ | ⟨r, c, o⟩
  · exact (Ends.any _).seq fun _ _ => (h.book _ hs).seq fun _ ha => .pure ha
  · exact (Ends.any _).seq fun _ _ => (Ends.any _).seq fun _ _ => .pure hs
  · simp only [runTwo]
    rcases u.faked (id, i) with _ | m
    · exact .pure hs
    · refine (Ends.any _).seq fun _ _ => ?_
      split_ifs
      · exact (h.book _ hs).seq fun _ ha => .pure ha
      · exact .pure hs
  · refine (h.book _ hs).seq fun y ha => ?_
    dsimp only
    split_ifs
    · exact (Ends.any _).seq fun _ _ => (Ends.any _).seq fun _ _ => .pure ha
    · exact .pure ha

/-! ## The secrets of unproved blocks stay hidden -/
abbrev Fakes (Γ : Setting) := B32 × Party Γ.ρ → Option (Faked × (ℕ → Leaf))
/-- The pools of world one, from those of world two and the secrets of the blocks. -/
def glue (u : Fakes Γ) (τ : Name Γ → Option Sealed) (x : B32 × Party Γ.ρ) : Option Half := (u x).map fun y =>
  ⟨y.1.B, y.2, fun b => (y.1.block b).bind fun d => (τ (x.1, x.2, b)).map (·, d), y.1.leaf, y.1.tree⟩
def joined (s : Noted Γ × Two' Γ) (τ : Name Γ → Option Sealed) : Noted Γ × One Γ := (s.1, s.2.1, glue s.2.2.faked τ)
variable (g) in
/-- The secrets of each unproved block have the distribution that its tree and test give. -/
def Waits (done : Set (Name Γ)) (u : Fakes Γ) (st : Name Γ → Option (PMF Sealed)) : Prop := ∀ id i, ∀ y ∈ u (id, i),
  (∀ n < y.1.B.size, (y.2 n).1.κ = (y.2 0).1.κ) ∧
  ∀ b, ∀ d ∈ y.1.block b, (id, i, b) ∉ done → st (id, i, b) = some (sealedBy g (y.2 0).1.κ (id, i, b) d.2)
variable (g) in
def Spreads (s : Noted Γ × Two' Γ) (μ : PMF (Name Γ → Option Sealed)) : Prop :=
  (∀ x, ∀ y ∈ s.2.2.faked x, s.1.size x.1 = some y.1.B) ∧ ∃ st, Fills st μ ∧ Waits g s.1.proved s.2.2.faked st
/-- Proved blocks stay proved, and each pool keeps its shape. -/
def Follows (n n' : Noted Γ) : Prop := n.proved ⊆ n'.proved ∧ ∀ id B, n.size id = some B → n'.size id = some B
abbrev Left (g : (z : Ora₃ Γ) → z.Ans) (F₁ : α × Noted Γ × One Γ → ℝ≥0∞) (F₂ : α × Noted Γ × Two' Γ → ℝ≥0∞) : Prop :=
  Rest (Spreads g) joined (fun s => s.2.1.overTop ∧ ¬ s.2.1.overLeaf) (fun s => s.2.1.overLeaf) F₁ F₂
variable {n n' : Noted Γ} {k : Book Γ} {u : Ghost Γ} {μ : PMF (Name Γ → Option Sealed)} {C : Finset (Party Γ.ρ)}
theorem Rest.same {F₁ F₂} (rest : Left (α := α) g F₁ F₂) (h : Spreads g (n, k, u) μ) (a : α) (k' : Book Γ) {u' : Ghost Γ} (sub : Follows n n')
    (e : u'.faked = u.faked) : mean μ (fun τ => F₁ (a, n', k', glue u.faked τ)) ≤ F₂ (a, n', k', u') := by
  obtain ⟨size, st, fill, w⟩ := h
  rw [← e] at w size ⊢
  exact rest.rel a (n', k', u') μ ⟨fun x y hy => sub.2 _ _ (size x y hy), st, fill,
    fun id i y hy => ⟨(w id i y hy).1, fun b d hd c => (w id i y hy).2 b d hd fun c' => c (sub.1 c')⟩⟩

theorem step_accept {r B F₁ F₂} (rest : Left g F₁ F₂) (h : Spreads g (n, k, u) μ) (sub : Follows n n') :
    mean μ (fun τ => mean (fixed g (runOne n (.accept r B) (k, glue u.faked τ))) fun y => F₁ (y.1, n', y.2)) ≤
      mean (fixed g (runTwo C n (.accept r B) (k, u))) fun y => F₂ (y.1, n', y.2) := by
  simp only [runOne, runTwo, fixed_seq, fixed_pure, mean_pure, mean_bind]
  exact le_mean _ fun _ _ => le_mean _ fun _ _ => rest.same h () k sub rfl
theorem step_verify {r c o F₁ F₂} (rest : Left g F₁ F₂) (h : Spreads g (n, k, u) μ) (sub : Follows n n') :
    mean μ (fun τ => mean (fixed g (runOne n (.verify r c o) (k, glue u.faked τ))) fun y => F₁ (y.1, n', y.2)) ≤
      mean (fixed g (runTwo C n (.verify r c o) (k, u))) fun y => F₂ (y.1, n', y.2) := by
  simp only [runOne, runTwo, fixed_seq, fixed_map, mean_map, mean_bind]
  rw [mean_comm]
  refine mean_mono _ fun y _ => ?_
  by_cases c : y.1
  · simp only [c, if_true, decide_true, fixed_seq, fixed_pure, mean_bind, mean_pure]
    exact le_mean _ fun _ _ => le_mean _ fun _ _ => rest.same h true y.2 sub rfl
  · simp only [c, if_false, decide_false, fixed_pure, mean_pure]
    exact rest.same h false y.2 sub rfl
theorem names_inj (id : B32) (i : Party Γ.ρ) (B : Shape) : Injective fun b : Fin B.blocks => ((id, i, b) : Name Γ) :=
  fun _ _ h => Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2
theorem names_off {id id' : B32} {i i' : Party Γ.ρ} (ne : (id', i') ≠ (id, i)) (b : ℕ) {B : Shape} (j : Fin B.blocks) : ((id', i', b) : Name Γ) ≠ (id, i, j.val) :=
  fun h => ne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
theorem glue_commit (f : Fakes Γ) (τ id i) {B} (y : Under Γ B) (e zs root) :
    glue (update f (id, i) (some (y.faked root, e))) (setAll (fun b : Fin B.blocks => (id, i, b)) (fun b => some (zs b)) τ) =
      update (glue f τ) (id, i) (some (y.half e zs root)) := by
  funext ⟨id', i'⟩
  by_cases c : (id', i') = (id, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
    simp only [glue, update_self, Option.map_some, Under.faked, Under.half]
    congr 2
    funext b
    split_ifs with c
    · rw [Option.bind_some, setAll_on (names_inj id' i' B) _ τ ⟨b, c⟩]; rfl
    · rfl
  · simp only [glue, update_of_ne c, setAll_off _ τ (names_off c _)]
theorem Waits.commit {done f st} (w : Waits g done f st) (id i) {B} (y : Under Γ B) {e : ℕ → Leaf} (root)
    (key : ∀ m < B.size, (e m).1.κ = (e 0).1.κ) : Waits g done (update f (id, i) (some (y.faked root, e)))
      (setAll (fun b : Fin B.blocks => (id, i, b)) (fun b => some (sealedBy g (e 0).1.κ (id, i, b) (y.blocks b).2)) st) := fun id' i' x hx => by
  by_cases c : (id', i') = (id, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
    rw [update_self, Option.mem_def, Option.some.injEq] at hx
    subst hx
    refine ⟨key, fun b d hd _ => ?_⟩
    by_cases c : b < B.blocks
    · rw [Under.faked, Option.mem_def] at hd
      obtain rfl := Option.some.inj ((dif_pos c).symm.trans hd)
      exact setAll_on (names_inj id' i' B) _ st ⟨b, c⟩
    · cases (dif_neg c).symm.trans hd
  · rw [update_of_ne c] at hx
    exact ⟨(w _ _ x hx).1, fun b d hd fresh => (setAll_off _ st (names_off c _)).trans ((w _ _ x hx).2 b d hd fresh)⟩
theorem step_commit {id i B e F₁ F₂} (rest : Left g F₁ F₂) (h : Spreads g (n, k, u) μ) (sub : Follows n n') (pos : 0 < depth B)
    (key : ∀ m < B.size, (e m).1.κ = (e 0).1.κ) (now : n'.size id = some B) :
    mean μ (fun τ => mean (fixed g (runOne n (.commit id i B e) (k, glue u.faked τ))) fun y => F₁ (y.1, n', y.2)) ≤
      mean (fixed g (runTwo C n (.commit id i B e) (k, u))) fun y => F₂ (y.1, n', y.2) := by
  simp only [runOne, runTwo, fixed_seq, fixed_map, fixed_sample, fixed_pure, mean_map, mean_bind, mean_pure, ideal₂, Option.elim_some]
  change mean μ (fun τ => mean (run g (halfPool id i B e) k) _) ≤ mean _ fun a => mean (run g (fakePool (id, i, a) B) k) _
  simp only [mean_halfPool g k pos, mean_fakePool]
  rw [mean_comm, mean_comm (Common.unif Dig)]
  refine mean_mono _ fun y _ => ?_
  rw [run_top g y.2 _ _ _ rfl]
  rcases ht : y.2.table y.1.top with _ | v
  · simp only [Option.elim_none, mean_map]
    refine (le_of_eq ((mean_congr _ fun τ _ => mean_comm ..).trans (mean_comm ..))).trans (mean_mono _ fun root _ => ?_)
    obtain ⟨size, st, fill, w⟩ := h
    refine le_trans (le_of_eq ?_) (rest.rel root (n', wrote y.2 y.1.top root, _) _
      ⟨fun x z hz => ?_, _, fills_all fill (fun b : Fin B.blocks => (id, i, b)) _, Waits.commit (fun id i y hy => ⟨(w id i y hy).1, fun b d hd c =>
        (w id i y hy).2 b d hd fun c' => c (sub.1 c')⟩) id i y.1 root key⟩)
    · simp only [mean_bind, mean_map, joined, glue_commit]
      exact mean_comm ..
    by_cases same : x = (id, i)
    · subst same
      simp only [update_self, Option.mem_def, Option.some.injEq] at hz
      subst hz
      exact now
    · exact sub.2 _ _ (size x z ((update_of_ne same ..).symm.trans hz))
  · simp only [Option.elim_some, mean_pure]
    by_cases o : y.2.overLeaf
    · exact mean_le _ fun τ _ => mean_le _ fun zs _ => (rest.lost _ o).le.trans zero_le
    · refine (mean_le_one _ fun τ => mean_le_one _ fun zs => rest.le_one _).trans (le_mean _ fun root _ => rest.won _ ⟨.inr ⟨rfl, ?_⟩, ?_⟩)
      · rw [ht]; exact Option.some_ne_none v
      · exact fun c => c.elim o fun c => c.2.1 rfl
theorem shown_fst (c : FullClaim Γ) : c.shown.1 = c.n := by cases c; rfl
theorem faked_prove {m : Faked} {s : Shown} {n d} (hn : s.1 = n) (hb : m.block (n / m.B.K) = some d) (id : B32) (i : Party Γ.ρ) : m.prove id i s =
    (fun o => some ⟨o.1, o.2.1, m.tree.path (depth m.B) (m.B.blocks + n), widen d.2.digest, m.tree.path (depth m.B) (n / m.B.K), o.2.2⟩) <$>
      fakeOpen m.B.K d.1 d.2 (m.leaf n) (id, i, n / m.B.K) s := by
  subst hn
  simp only [Faked.prove, fakeOpen, hb, Option.elim_some, map_bind, map_pure]
theorem faked_none {m : Faked} {s : Shown} {n} (hn : s.1 = n) (hb : m.block (n / m.B.K) = none) (id : B32) (i : Party Γ.ρ) :
    m.prove id i s = pure none := by
  subst hn
  simp only [Faked.prove, hb, Option.elim_none]
theorem mean_blind (blind : Blind) (hg : ∀ z, g z ∈ z.law.support) (K ds f d) {b : Name Γ} {s : Shown} {x : Leaf} {y κ} (k) (hb : b.2.2 = s.1 / K)
    (hw : Solves (Γ.row s.size) s (x.witness y)) (hκ : x.1.κ = κ) (φ) : mean (run g (fakeOpen K ds f d b s) k) φ =
      mean (sealedBy g κ b f) fun z => mean (run g (halfOpen K z ds f d b s x.entries (x.witness y)) k) φ := by
  subst hκ
  unfold sealedBy remask run
  rw [← blind Γ g K ds f d b s x y k hg hb hw, mean_bind, mean_map]
theorem elim_pair {δ : Type 1} (d : β) (z : α) (a : δ) (f : α × β → δ) :
    ((some d).bind fun x => (some z).map (·, x)).elim a f = f (z, d) := (rfl)
theorem step_prove (blind : Blind) (hg : ∀ z, g z ∈ z.law.support) {id i c r F₁ F₂} (rest : Left g F₁ F₂) (h : Spreads g (n, k, u) μ)
    (fresh : (id, i, c.n / ((n.size id).getD 0).K) ∉ n.proved) (now : (id, i, c.n / ((n.size id).getD 0).K) ∈ n'.proved) (sub' : Follows n n') :
    mean μ (fun τ => mean (fixed g (runOne n (.prove id i c r) (k, glue u.faked τ))) fun y => F₁ (y.1, n', y.2)) ≤
      mean (fixed g (runTwo C n (.prove id i c r) (k, u))) fun y => F₂ (y.1, n', y.2) := by
  simp only [runOne, runTwo, glue]
  rcases hu : u.faked (id, i) with _ | ⟨m, e⟩
  · simp only [Option.map_none, Option.elim_none, fixed_pure, mean_pure]
    exact rest.same h none k sub' rfl
  rw [h.1 (id, i) _ hu, Option.getD_some] at fresh now
  simp only [Option.map_some, Option.elim_some, fixed_seq, fixed_map, mean_map, mean_bind, Half.prove]
  refine le_mean _ fun a _ => ?_
  by_cases able : Able m.B (e c.n) c r
  swap
  · simp only [dif_neg able, if_neg able, book, serve_pure, pure_bind, fixed_pure, mean_pure]
    exact rest.same h none k sub' rfl
  simp only [dif_pos able, if_pos able, fixed_seq, fixed_pure, mean_bind, mean_pure]
  rcases hb : m.block (c.n / m.B.K) with _ | d
  · simp only [faked_none (shown_fst c) hb, Option.bind_none, Option.elim_none, book, serve_pure, fixed_pure, mean_pure]
    exact rest.same h none k sub' rfl
  obtain ⟨size, st, fill, w⟩ := h
  obtain ⟨μ', fill', rfl⟩ := fill.pull ((w id i _ hu).2 _ d hb fresh)
  rw [faked_prove (shown_fst c) hb]
  change _ ≤ mean (run g _ k) _
  rw [run_map, mean_map, mean_blind (s := c.shown) blind hg _ _ _ _ k (by rw [shown_fst]) able.2.2.choose_spec.1 ((w id i _ hu).1 c.n able.1)]
  simp only [mean_bind, mean_map, update_self, elim_pair]
  refine mean_mono _ fun z _ => ?_
  change mean μ' (fun τ => mean (run g _ k) _) ≤ _
  simp only [run_seq, run_pure, mean_bind, mean_pure]
  refine le_trans (le_of_eq_of_le (by rfl) (mean_comm μ' _ _).le) (mean_mono _ fun o _ => le_trans (le_of_eq ?_) (rest.same (n := n') (k := k) (u := u)
    ⟨fun x y hy => sub'.2 _ _ (size x y hy), _, fill'.put (id, i, c.n / m.B.K) (.pure z),
      fun id' i' y hy => ⟨(w id' i' y hy).1, fun b d hd c' => ?_⟩⟩ _ o.2 ⟨subset_rfl, fun _ _ h => h⟩ (by rfl)))
  · rw [PMF.pure_bind, mean_map]
  · have ne : (id', i', b) ≠ (id, i, c.n / m.B.K) := fun x => c' (x ▸ now)
    rw [@update_of_ne _ _ (_) _ _ ne, @update_of_ne _ _ (_) _ _ ne]
    exact (w id' i' y hy).2 b d hd fun x => c' (sub'.1 x)

theorem depth_pos {B : Shape} (pos : 0 < B.blocks) (five : 5 ≤ B.K) : 0 < depth B :=
  Nat.clog_pos (by norm_num) (by unfold Shape.size; nlinarith)
theorem step (blind : Blind) (hg : ∀ z, g z ∈ z.law.support) (cap x s μ F₁ F₂) (h : Spreads g s μ) (rest : Left g F₁ F₂) :
    mean μ (fun τ => mean (fixed g (serving C cap readOne runOne x (joined s τ))) F₁) ≤ mean (fixed g (serving C cap readOne (runTwo C) x s)) F₂ := by
  obtain ⟨n, k, u⟩ := s
  show mean μ (fun τ => mean (fixed g (serving C cap readOne runOne x (n, k, glue u.faked τ))) F₁) ≤ _
  rcases x with z | x
  · simp only [serving, readOne, fixed_map, mean_map]
    rw [mean_comm]
    exact mean_mono _ fun y _ => rest.same h y.1 y.2 ⟨subset_rfl, fun _ _ h => h⟩ rfl
  simp only [serving]
  by_cases ok : n.Allows C cap x
  swap
  · simp only [if_neg ok, fixed_pure, mean_pure]
    exact rest.same h _ k ⟨subset_rfl, fun _ _ h => h⟩ rfl
  simp only [if_pos ok, fixed_map, mean_map]
  rcases x with ⟨id, i, B, e⟩ | ⟨r, B⟩ | ⟨id, i, c, r⟩ | ⟨r, c, o⟩
  · exact step_commit (n' := n.after _) rest h ⟨subset_rfl, fun _ _ => size_after ok⟩ (depth_pos ok.2.2.1 ok.2.2.2.1) ok.2.2.2.2.2.2.2
      (update_self ..)
  · exact step_accept (n' := n.after _) rest h ⟨subset_rfl, fun _ _ => size_after ok⟩
  · exact step_prove (n' := n.after _) blind hg rest h ok.2.1 (Set.mem_insert ..) ⟨Set.subset_insert .., fun _ _ => size_after ok⟩
  · exact step_verify (n' := n.after _) rest h ⟨subset_rfl, fun _ _ => size_after ok⟩

instance (z : Ora₃ Γ) : Countable z.Ans := by cases z <;> infer_instance
theorem hides_of (blind : Blind) : Hides := by
  intro Γ C cap q m D _ _ _
  refine le_trans ?_ (two_split C cap D (E := fun a s => (a ∨ s.1.overTop) ∧ ¬ s.1.overLeaf) fun _ _ => by tauto)
  unfold one two chance Env.Pr
  simp only [Env.law_random, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (lazy_le_of_support _ _ _ _ _ fun g hg => ?_)
  simp only [fixed_map, mean_map, fixed_serve]
  refine le_trans (le_of_eq ?_) (hidden_run (Rel := Spreads g) (abs := joined) (φ₁ := fun a => ind (a.1 ∧ ¬ a.2.2.1.overLeaf))
    (stays_top.serving (stays_top.two C)) (stays_leaf.serving stays_leaf.one)
    (step blind hg cap) ⟨fun _ => ind_le_one _, fun r h => (ind_pos ⟨.inr h.1, h.2⟩).ge, fun r h => ind_neg fun c => c.2 h,
      fun a s μ _ => mean_le _ fun _ _ => ind_mono fun c => ⟨.inl c.1, c.2⟩⟩ D (s := ({}, {}, {})) (μ := .pure fun _ => none)
    ⟨fun _ _ h => (nomatch h), _, .none, fun _ _ _ h => nomatch h⟩)
  rw [mean_pure]; rfl

end Glaze.Game.Argument
