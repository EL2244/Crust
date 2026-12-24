import Resets.Proof.PadGame
import Resets.Proof.Sealed
/-! # The relation between the game with private pads and the reduction's game -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Keyed
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {τ : Types} {O α β : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {K T : Type}
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  {lead : U.Head → Option P.Round} {tell : τ.Id → P.Node U → List τ.Mark} (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id)

/-- What an event of the ideal log has in the real log. -/
def Shown (w : Log (P.padded U K T lead tell)) (i : τ.Id) (r : ℕ) (x : Command τ ⊕ (P.Order U ⊕ P.Node U)) (a : P.Said U)
    (ns : List (Note τ)) : Prop :=
  (∀ k, .key k ∉ ns) ∧ (∀ m, .release m ∈ ns → w.Noted i r (.release m)) ∧
  (∀ H y, a = .ran H y → ∃ r x y n, .step i r x (.ran H y) n ∈ (unpadded w).events) ∧
  (∀ p u, a = .holds p u → ∃ r x n, .step i r x (.holds p u) n ∈ (unpadded w).events) ∧ ∀ t, x = .inl t → w.Started i r t
theorem unpadded_add (w : Log (P.padded U K T lead tell)) (e) : ∀ y ∈ (unpadded w).events, y ∈ (unpadded (w.add e)).events :=
  fun _ hy => let ⟨a, h1, h2⟩ := List.mem_filterMap.1 hy; List.mem_filterMap.2 ⟨a, List.mem_cons_of_mem _ h1, h2⟩
theorem Shown.add {w : Log (P.padded U K T lead tell)} {i r x a ns} (s : Shown w i r x a ns) (e) : Shown (w.add e) i r x a ns :=
  ⟨s.1, fun m y => let ⟨x, o, n, h1, h2⟩ := s.2.1 m y; ⟨x, o, n, List.mem_cons_of_mem _ h1, h2⟩,
    fun H y c => let ⟨r, x, y, n, h⟩ := s.2.2.1 H y c; ⟨r, x, y, n, unpadded_add _ _ _ h⟩,
    fun p u c => let ⟨r, x, n, h⟩ := s.2.2.2.1 p u c; ⟨r, x, n, unpadded_add _ _ _ h⟩,
    fun t c => let ⟨o, n, h⟩ := s.2.2.2.2 t c; ⟨o, n, List.mem_cons_of_mem _ h⟩⟩
/-- A machine computes one value at each transcript. -/
def Det (i : τ.Id) (s : P.Sealer U) (W : Tab (P.Wide U)) : Prop := ∃ μ, Early (ro (wide ν P U)) i { s with opened := ∅ }
  (fun n => s.vault n ≠ none) (fun _ => none) (fun _ => P.fresh) W μ
def Known (ps : Set (τ.Id × P.Node U)) (i : τ.Id) (n : P.Node U) : Prop := ∀ j ∈ others i n, j ∉ C → (j, n) ∈ ps
structure Own (w : Log (P.padded U K T lead tell)) (i : τ.Id) (s : P.Sealer U) (ps : Set (τ.Id × P.Node U))
    (pad sent cellv : P.Node U → Option P.Out) (W : Tab (P.Wide U)) : Prop where
  det : Det ν i s W
  proc : ∀ p v, s.desk.procs p = some v → i ∈ U.signers v.head ∧ (v.full = [] ∨ (i, v.head, v.full) ∈ ps)
  vault : ∀ H X past y, s.vault (H, X :: past) = some y → (i, H, X :: past) ∈ ps ∧
    Shown w i (X i).1 (.inr (.inr (H, X :: past))) (.ran H y.1) y.2
  fixed : ∀ n p, pad n = some p → cellv n = some p ∧ Known C ps i n
  masked : ∀ n a, pad n = none → sent n = some a → ∃ y, s.vault n = some y ∧ cellv n = some (a - y.1)
  blank : ∀ n, pad n = none → sent n = none → cellv n = none
structure Laced (u : (Log (P.padded U K T lead tell) × (τ.Id → P.Padder U)) × Tb P U K T × Cells P U T × Tab RO)
    (v : Pads P U K T × Config (P.sealed U lead) × Tab (P.Wide U)) : Prop where
  tab : ∀ o, v.2.2 (.inl o) = u.2.2.2 o
  coins : ∀ i ∉ C, ∀ n, v.2.2 (.inr (i, n)) = u.2.1 ((i, none), none, n)
  table : ∀ z, z.1.2 ≠ none ∨ z.2.1 ≠ none → u.2.1 z = v.1.table z
  hash : ∀ i n k, u.2.2.1 (i, n, some k) = v.1.hash (i, n, k)
  pub : v.2.1.log.pub = u.1.1.pub
  cor : ∀ i, u.1.1.Corrupt i ↔ i ∈ C
  cor' : ∀ i, v.2.1.log.Corrupt i ↔ i ∈ C
  core : ∀ i ∉ C, u.1.2 i = ⟨(v.2.1.state i).store, (v.2.1.state i).desk, (v.2.1.state i).mem, {n | (i, n) ∈ v.1.posted}⟩ ∧
    v.1.desk i = (v.2.1.state i).desk
  begun : ∀ i r, (i, r) ∈ v.1.begun ↔ ∃ t, u.1.1.Started i r t
  posted : v.1.posted ⊆ v.2.1.shared
  chain : ∀ j H X past, (j, H, X :: past) ∈ v.1.posted → (past = [] ∨ (j, H, past) ∈ v.1.posted) ∧ ¬ Astray lead (H, X :: past)
  given : ∀ j i n, v.1.table ((j, some i), none, n) ≠ none → (j, n) ∈ v.1.posted
  own : ∀ i ∉ C, Own ν C u.1.1 i (v.2.1.state i) v.1.posted (fun n => v.1.pad (i, n)) (fun n => v.1.sent (i, n))
    (fun n => u.2.2.1 (i, n, none)) v.2.2
  shown : ∀ i r x a ns, .step i r x a ns ∈ v.2.1.log.events → Shown u.1.1 i r x a ns
  quiet : ∀ i r y, u.1.1.Noted i r y → (∃ m, y = .release m) ∨ (∃ x, y = .token x) ∧ ∃ k, v.2.1.log.Noted i k y

variable {ν C}
theorem Det.keeps {i s W W'} (d : Det (P := P) (U := U) ν i s W) (k : Keeps (ro (wide ν P U)) W W') : Det ν i s W' :=
  let ⟨μ, d⟩ := d; ⟨μ, d.keeps k⟩
theorem Own.later {w : Log (P.padded U K T lead tell)} {i s ps pad sent cv W} (I : Own ν C w i s ps pad sent cv W) (e) {ps' W'}
    (h : ps ⊆ ps') (k : Keeps (ro (wide ν P U)) W W') : Own ν C (w.add e) i s ps' pad sent cv W' :=
  ⟨I.det.keeps k, fun p v x => (I.proc p v x).imp_right (·.imp_right (h ·)), fun H X past y x =>
    ⟨h (I.vault H X past y x).1, (I.vault H X past y x).2.add e⟩, fun n p x => ⟨(I.fixed n p x).1, fun j a b =>
      h ((I.fixed n p x).2 j a b)⟩, I.masked, I.blank⟩

/-- Openings change the echoes, the marks of opened seals and the log. -/
structure Opened (i : τ.Id) (g g' : Config (P.sealed U lead)) : Prop where
  pub : g'.log.pub = g.log.pub
  state : ∀ j, g'.state j = { g.state j with opened := (g'.state j).opened }
  shared : g.shared ⊆ g'.shared
  cor : ∀ j, g'.log.Corrupt j ↔ g.log.Corrupt j
  log : ∀ e ∈ g'.log.events, e ∈ g.log.events ∨ ∃ H X past y, (g.state i).vault (H, X :: past) = some y ∧
    e = .step i (X i).1 (.inr (.inr (H, X :: past))) (.ran H y.1) y.2
  old : ∀ e ∈ g.log.events, e ∈ g'.log.events
theorem Opened.refl (i) (g : Config (P.sealed U lead)) : Opened i g g :=
  ⟨rfl, fun _ => rfl, subset_rfl, fun _ => .rfl, fun _ => .inl, fun _ y => y⟩
theorem Laced.opened {w c t X s} {b : Pads P U K T} {g g' : Config (P.sealed U lead)} {W i}
    (J : Laced (tell := tell) ν C ((w, c), t, X, s) (b, g, W)) (hi : i ∉ C) (o : Opened i g g') :
    Laced ν C ((w, c), t, X, s) (b, g', W) :=
  { J with
    pub := o.pub.trans J.pub
    cor' := fun j => (o.cor j).trans (J.cor' j)
    core := fun j hj => by have := J.core j hj; dsimp only at this ⊢; rw [o.state j]; exact this
    posted := J.posted.trans o.shared
    own := fun j hj => by have := J.own j hj; dsimp only at this ⊢; rw [o.state j]; exact { this with }
    shown := fun j r x a ns e => by
      rcases o.log _ e with e | ⟨H, Y, past, y, h1, h2⟩
      · exact J.shown j r x a ns e
      · cases h2; exact ((J.own i hi).vault H Y past y h1).2
    quiet := fun j r y e => (J.quiet j r y e).imp_right (·.imp_right fun ⟨k, x, a, n, h1, h2⟩ => ⟨k, x, a, n, o.old _ h1, h2⟩) }
theorem post_all (f) {σ : Type} (h : (x : O ⊕ τ.Id × P.Node U) → σ → PMF (P.Wide U x × σ)) (n : P.Node U) (l : List τ.Id)
    (g : Config (P.sealed U lead)) (hl : ∀ j ∈ l, g.log.Corrupt j) (W : σ) : ∃ z, g.shared ⊆ z ∧ (∀ j ∈ l, (j, n) ∈ z) ∧
    lawWith (under h (Model.static f : Model (P.sealed U lead)).answer) (l.forM fun j => do
      let _ ← call (R := Move.Reply) (Move.ideal (S := P.sealed U lead) (some j) (.post n))) (g, W) =
      .pure ((), { g with shared := z }, W) := by
  induction l generalizing g with
  | nil => exact ⟨g.shared, subset_rfl, by simp, rfl⟩
  | cons j l ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih { g with shared := insert (j, n) g.shared } fun j' y => hl j' (List.mem_cons_of_mem _ y)
    refine ⟨z, (Set.subset_insert _ _).trans h1, fun j' y => (List.mem_cons.1 y).elim
      (fun e => e ▸ h1 (Set.mem_insert _ _)) (h2 j'), ?_⟩
    have post := under_ret (h := h) (k := (Model.static f : Model (P.sealed U lead)).answer) (x := .ideal (some j) (.post n))
      (s := g) (e := W) (a := (some (), { g with shared := insert (j, n) g.shared })) (by
        simp only [Model.answer]; rw [if_pos fun _ y => by cases y; exact hl j List.mem_cons_self]; rfl)
    rw [List.forM, lawWith_seq, lawWith_seq, lawWith_call, post]
    simp only [PMF.pure_bind, lawWith_pure]
    exact h3
theorem open_step (f) (hq : ∀ H, U.quorum H ≤ #(U.signers H)) {w c t X₀ s} {b : Pads P U K T} {g : Config (P.sealed U lead)} {W i}
    (J : Laced (tell := tell) ν C ((w, c), t, X₀, s) (b, g, W)) (hi : i ∉ C) (H : U.Head) (X) (past) {y}
    (hv : (g.state i).vault (H, X :: past) = some y) (hk : past = [] ∧ lead H = some X ∨ Known C b.posted i (H, X :: past))
    {g₁ a} (o₁ : Opened i g g₁) (h1 : past = [] ∨ (H, past) ∈ (g₁.state i).opened)
    (e1 : lawWith (under (ro (wide ν P U)) (Model.static f : Model (P.sealed U lead)).answer) (openTo C i H past) (g, W) =
      .pure (a, g₁, W)) :
    ∃ g', Opened i g g' ∧ ((H, X :: past) ∈ (g'.state i).opened ∧ ∀ x ∈ y.2, ∃ k, g'.log.Noted i k x) ∧
      lawWith (under (ro (wide ν P U)) (Model.static f : Model (P.sealed U lead)).answer) (openTo C i H (X :: past)) (g, W) =
        .pure (y, g', W) := by
  obtain ⟨z, z1, z2, e2⟩ := post_all f (ro (wide ν P U)) (H, X :: past) C.toList g₁
    (fun j a => (o₁.cor j).2 ((J.cor' j).2 (mem_toList.1 a))) W
  have mine := ((J.own i hi).vault H X past y hv).1
  have hv₁ : (g₁.state i).vault (H, X :: past) = some y := by rw [o₁.state i]; exact hv
  have ready : Ready P U lead H X past #{j ∈ U.signers H | (j, H, X :: past) ∈ z} ((H, past) ∈ (g₁.state i).opened) := by
    refine hk.elim .inl fun hk => ?_
    by_cases l : lead H = some X ∧ past = []
    · exact .inl ⟨l.2, l.1⟩
    refine .inr ⟨(hq H).trans (card_le_card fun j hj => mem_filter.2 ⟨hj, ?_⟩), h1.imp_left fun e => ⟨e, ?_⟩⟩
    · by_cases a : j ∈ C
      · exact z2 j (mem_toList.2 a)
      · refine z1 (o₁.shared (J.posted ?_))
        by_cases e : j = i
        exacts [e ▸ mine, hk j (mem_toList.2 (mem_erase.2 ⟨e, hj⟩)) a]
    · rcases c : lead H with _ | X'
      · rfl
      · exact ((J.chain i H X past mine).2 ⟨X, X', by rw [e], c, fun d => l ⟨d ▸ c, e⟩⟩).elim
  have go := answer_step f (g := { g₁ with shared := z }) (i := i) (run := (X i).1) (x := .inr (.inr (H, X :: past)))
    ⟨fun c => hi ((J.cor' i).1 ((o₁.cor i).1 c)), fun l => by cases l⟩
  have go' : (Model.static f : Model (P.sealed U lead)).answer (.step i (X i).1 (.inr (.inr (H, X :: past)))) { g₁ with shared := z } =
      .draw (.pure ()) fun _ => .ret (some (.ran H y.1, y.2), ⟨g₁.log.add (.step i (X i).1 (.inr (.inr (H, X :: past)))
        (.ran H y.1) y.2), update g₁.state i { g₁.state i with opened := insert (H, X :: past) (g₁.state i).opened }, z⟩) := by
    refine go.trans (congrArg _ (funext fun _ => ?_))
    change Prog.ret (some (Prod.fst (match (g₁.state i).vault _ with | some y => _ | none => _)), _) = _
    simp only [hv₁]; rw [if_pos ⟨trivial, ready⟩]; rfl
  refine ⟨⟨g₁.log.add (.step i (X i).1 (.inr (.inr (H, X :: past))) (.ran H y.1) y.2), update g₁.state i { g₁.state i with
    opened := insert (H, X :: past) (g₁.state i).opened }, z⟩, ⟨o₁.pub, fun j => ?_, o₁.shared.trans z1, fun j => (corrupt_add ..).trans (o₁.cor j), fun e he => ?_,
      fun e he => List.mem_cons_of_mem _ (o₁.old e he)⟩, ⟨?_, fun x hx => ⟨_, _, _, _, List.mem_cons_self, hx⟩⟩, by
    rw [openTo, lawWith_seq, e1, PMF.pure_bind, lawWith_seq, e2, PMF.pure_bind, lawWith_seq, lawWith_call, under_draw go',
      PMF.pure_bind]; rfl⟩
  · by_cases e : j = i
    · subst e; simp only [update_self]; rw [o₁.state j]
    · simp only [update_of_ne e]; exact o₁.state j
  · exact (List.mem_cons.1 he).elim (fun e => .inr ⟨H, X, past, y, hv, e⟩) (o₁.log e)
  · simp
theorem open_to (f) (hq : ∀ H, U.quorum H ≤ #(U.signers H)) {w c t X₀ s} {b : Pads P U K T} {g : Config (P.sealed U lead)} {W i}
    (J : Laced (tell := tell) ν C ((w, c), t, X₀, s) (b, g, W)) (hi : i ∉ C) (H : U.Head) (X) (past) {y}
    (hv : (g.state i).vault (H, X :: past) = some y) (hk : past = [] ∧ lead H = some X ∨ Known C b.posted i (H, X :: past)) :
    ∃ g', Opened i g g' ∧ ((H, X :: past) ∈ (g'.state i).opened ∧ ∀ x ∈ y.2, ∃ k, g'.log.Noted i k x) ∧
      lawWith (under (ro (wide ν P U)) (Model.static f : Model (P.sealed U lead)).answer) (openTo C i H (X :: past)) (g, W) =
        .pure (y, g', W) := by
  induction past generalizing X y with
  | nil => exact open_step f hq J hi H X [] hv hk (.refl i g) (.inl rfl) rfl
  | cons Y past ih =>
    obtain ⟨μ, d⟩ := (J.own i hi).det
    obtain ⟨_, _, e, d1, -⟩ := d.vault H _ y hv
    cases e
    obtain ⟨y', hv'⟩ := Option.ne_none_iff_exists'.1 (d1.resolve_left (by simp))
    obtain ⟨g₁, o₁, h1, e1⟩ := ih Y hv' (.inr fun j a b =>
      ((J.chain j H X _ ((hk.resolve_left (by simp)) j a b)).1).resolve_left (by simp))
    exact open_step f hq J hi H X _ hv hk o₁ (.inr h1.1) e1
end Resets
