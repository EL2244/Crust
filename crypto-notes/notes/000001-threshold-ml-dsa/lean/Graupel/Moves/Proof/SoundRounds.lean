import Graupel.Moves.Proof.SoundSign
import Graupel.Moves.Proof.SoundLoops
import Graupel.Moves.Proof.SoundKeep
/-! # One step of a machine -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-- The machine keeps no share in the step. -/
def Holding (w w' : World E L kem) (s : Seat L) (c c' : Core E L) : Prop :=
  w'.v.origin s = w.v.origin s ∧ c'.held.isSome = c.held.isSome
/-- What a step of machine s in run r did, by its input and its output. b says whether s holds a share of the key. -/
inductive Did (C : Scene E L kem) (b : Bool) (w w' : World E L kem) (s : Seat L) (r : ℕ) (c c' : Core E L) :
    Input' L kem → Output ⊕ Reply kem.CT → Prop
  | signed {x y} : Holding w w' s c c' → w'.v.inner = w.v.inner → w'.g s r = w.g s r → c'.runs r = c.runs r →
      (∀ v m g, y = .openers v m g → ∃ q, x = .inl (.sign q) ∧ s ∈ q.signers) → Did C b w w' s r c c' x (.inl y)
  | refused {x} : Holding w w' s c c' → w'.v.inner = w.v.inner → w'.g s r = w.g s r → c'.runs r = c.runs r →
      Did C b w w' s r c c' x (.inr .refused)
  | dropped {x} : Holding w w' s c c' → w'.v.inner = w.v.inner → w'.g s r = w.g s r → c'.runs r = .idle →
      Did C b w w' s r c c' x (.inr .dropped)
  | greeted {o tid n cap caps} : Holding w w' s c c' → w'.v.inner = w.v.inner → w.g s r = none →
      w'.g s r = some ⟨o, tid, n, cap, none, none, false⟩ → c'.runs r = .greeted o tid n → (o.me.val < 128 → c.held.isSome) →
      Did C b w w' s r c c' (.inl (.reshare ⟨C.table.pk, committee o.q.old⟩ (committee o.q.new) (.inr (o.q.signers, o.q.handle))))
        (.inr (.greeting n caps))
  | joined {o tid n u caps t} : Holding w w' s c c' → w'.v.inner = w.v.inner → c.runs r = .greeted o tid n →
      c'.runs r = .joined o (C.F.hash (.inr (.run tid u))) → .inr (.run tid u) ∈ w'.tr.hashed →
      w'.g s r = (w.g s r).map (fun y => { y with rid := some (C.F.hash (.inr (.run tid u))) }) →
      Did C b w w' s r c c' (.inr (.inr (.greetings u caps))) (.inr (.tags t))
  | dealt {o rid t x d e} : Holding w w' s c c' → c.runs r = .joined o rid → o.me.val < 128 → c'.runs r = .idle →
      w'.v.inner = (w.v.join rid b).inner → w'.g s r = (w.g s r).map (fun y => { y with dealt := e }) →
      (∀ k, o.q.Old k ∨ o.q.New k → k ≠ o.me → o.q.seat k ∉ w.v.fallen → ∃ s' r' y, At w' rid k s' r' y) →
      Did C b w w' s r c c' (.inr (.inr (.tags t))) (.inr (.points x d))
  | added {o rid x t p e} : Holding w w' s c c' → c.runs r = .joined o rid → 128 ≤ o.me.val → c'.runs r = .added o rid p e →
      w'.v.inner = (w.v.join rid false).inner → w'.g s r = w.g s r →
      (∀ k, o.q.Old k → o.q.seat k ∉ w.v.fallen → ∃ s' r' y, At w' rid k s' r' y ∧ y.dealt) →
      Did C b w w' s r c c' (.inr (.inr (.points x t))) (.inr (.bytes e))
  | weighed {o rid p e x view u t} : Holding w w' s c c' → w'.v.inner = w.v.inner → c.runs r = .added o rid p e →
      c'.runs r = .weighed o rid view p u → w'.g s r = (w.g s r).map (fun y => { y with view := some view }) →
      Did C b w w' s r c c' (.inr (.inr (.bytes x))) (.inr (.tags t))
  | listed {o rid view p u t v} : Holding w w' s c c' → w'.v.inner = w.v.inner → c.runs r = .weighed o rid view p u →
      c'.runs r = .listed o rid view p.1 v → w'.g s r = w.g s r →
      (∀ k, o.q.New k → k ≠ o.me → o.q.seat k ∉ w.v.fallen → ∃ s' r' y, At w' rid k s' r' y ∧ y.view = some view) →
      Did C b w w' s r c c' (.inr (.inr (.tags t))) (.inr (.list v))
  | stored {o rid view share v l t handle N} : c.held = none → c'.held.isSome → w'.v.origin s = some (rid, handle, N) →
      w'.v.inner = w.v.inner → c.runs r = .listed o rid view share v → c'.runs r = .idle → w'.g s r = w.g s r →
      Did C b w w' s r c c' (.inr (.inr (.lists l))) (.inr (.stored t))
/-- What holds after a step from the core c on the input x, with the output and the new core y. -/
def Post (C : Scene E L kem) (b : Bool) (w : World E L kem) (s : Seat L) (r : ℕ) (c : Core E L) (x : Input' L kem)
    (y : (Output ⊕ Reply kem.CT) × Core E L) (w' : World E L kem) : Prop :=
  Inv C w' ∧ Step C s r w w' ∧ y.2.seat = c.seat ∧ y.2.table = c.table ∧ Kept C w' s y.2 ∧
    (Fine C w' → Sits C w' s y.2 ∧ (∀ r' ≠ r, y.2.runs r' = c.runs r') ∧ Did C b w w' s r c y.2 x y.1)
variable {q : Request L} {ek : Seat L → kem.EK} {b : Bool} {c : Core E L} {x : Input' L kem}
theorem Sits.stages (h : Sits C w s c) (m : Step C s r w w') (f : Fine C w') :
    (∀ r' ≠ r, Stands w' s r' (c.runs r')) ∧ ∀ r' ≠ r, ∀ y ∈ w'.g s r', y.rid.isSome → Tied w' s r' y.o :=
  have a (r') (n : r' ≠ r) := m.apart s r' fun e => n (Prod.ext_iff.1 e).2
  ⟨fun r' n => (h.stage r').mono (m.le f) (a r' n).1 (a r' n).2.1 (a r' n).2.2.1 (a r' n).2.2.2,
    fun r' n y e d => (h.tied r' y ((a r' n).1 ▸ e) d).mono (m.le f)⟩
/-- A step that keeps no share and sets the stage of its run. -/
theorem Post.put {y} {X : Stage L} (i : Inv C w') (m : Soft C s r w w') (kept : Kept C w s c) (sits : Fine C w → Sits C w s c)
    (last : Fine C w' → Stands w' s r X ∧ (∀ z ∈ w'.g s r, z.rid.isSome → Tied w' s r z.o) ∧
      (Holding w w' s c (c.put r X) → (c.put r X).runs r = X → Did C b w w' s r c (c.put r X) x y)) : Post C b w s r c x (y, c.put r X) w' := by
  refine ⟨i, m.toStep, rfl, rfl, kept.soft m ⟨rfl, id⟩, fun f => ?_⟩
  have h := sits (f.anti m.toGrows); have a := h.stages m.toStep f
  have e : (c.put r X).runs r = X := update_self ..
  have e' (r') (n : r' ≠ r) : (c.put r X).runs r' = c.runs r' := update_of_ne n ..
  refine ⟨⟨fun d => m.origin ▸ h.bare d, fun st d => ⟨?_, (h.held st d).2.mono (m.le f)⟩, fun r' => ?_, fun r' => ?_⟩, e',
    (last f).2.2 ⟨m.origin, rfl⟩ e⟩
  · obtain ⟨name, x, u, t⟩ := (h.held st d).1
    exact ⟨name, x, u, m.origin ▸ t.mono m.hashed⟩
  · by_cases n : r' = r
    · subst n; exact e.symm ▸ (last f).1
    · exact (e' r' n).symm ▸ a.1 r' n
  · by_cases n : r' = r
    · subst n; exact (last f).2.1
    · exact a.2 r' n
/-- The keys of a named run stay while the entry keeps its role and its name. -/
theorem Sits.tied' (h : Sits C w s c) (m : Le w w') {f : Entry L kem.CT → Entry L kem.CT} (g : w'.g s r = (w.g s r).map f)
    (e : ∀ z, (f z).rid = z.rid ∧ (f z).o = z.o) : ∀ z ∈ w'.g s r, z.rid.isSome → Tied w' s r z.o := by
  intro z a d
  obtain ⟨z', a', rfl⟩ := Option.mem_map.1 (g ▸ a)
  exact (e z').2 ▸ (h.tied r z' a' ((e z').1 ▸ d)).mono m
theorem Post.stop (i : Inv C w') (m : Quiet w w') (kept : Kept C w s c) (sits : Fine C w → Sits C w s c) :
    Post C b w s r c x (.inr .dropped, c.put r .idle) w' :=
  .put i (m.even s r).toSoft kept sits fun f => ⟨trivial, (sits (f.anti m.toGrows)).tied' m.le (f := id) (by simp [m.g]) fun _ => ⟨rfl, rfl⟩,
    fun h e => .dropped h m.inner (m.g ▸ rfl) e⟩
theorem Post.refuse (i : Inv C w) (kept : Kept C w s c) (sits : Fine C w → Sits C w s c) : Post C b w s r c x (.inr .refused, c) w :=
  ⟨i, .refl w, rfl, rfl, kept, fun f => ⟨sits f, fun _ _ => rfl, .refused ⟨rfl, rfl⟩ rfl rfl rfl⟩⟩
theorem Named.quiet {o rid view} (h : Named w s r o rid view) (m : Le w w') (g : w'.g s r = w.g s r) : Named w' s r o rid view :=
  let ⟨y, a, e⟩ := h; ⟨y, ⟨g ▸ a.1, a.2⟩, e.1, e.2.1, e.2.2.1, e.2.2.2.mono m⟩
theorem slot_made {me k : Number} (h : 128 ≤ me.val ∨ 128 ≤ k.val) : (slot r me k : Under CT) = .made r k := if_neg (by omega)
theorem new_new {q : Request L} {j : Party} (h : j.val < L.n q.new) : q.New (newNo j) := ⟨le_new j, (party_new j).symm ▸ h⟩
/-- A new party sits in the new committee. -/
theorem Began.new {y} (h : Began C w s r y) (n : 128 ≤ y.o.me.val) : s.1 = y.o.q.new ∧ s.2 = y.o.me.party ∧ y.o.me = newNo s.2 := by
  have e := h.seat; rw [Request.seat, if_neg (by omega)] at e
  exact ⟨congrArg (·.1) e, congrArg (·.2) e, by rw [e, new_party n]⟩
variable (i : Inv C w) (hs : s ∉ w.v.fallen) (kept : Kept C w s c) (sits : Fine C w → Sits C w s c)
include i hs kept sits
/-- Rounds 2 to 7. -/
theorem advances (hL : Sized L) (table : c.table = C.table) (m : Msg kem.CT) :
    Must (serves C s r q ek b) (advance c r m) (fun y => Post C b w s r c (.inr (.inr m)) (.inr y.1, y.2)) w := by
  have stop : Post C b w s r c (.inr (.inr m)) (.inr .dropped, c.put r .idle) w := .stop i (.refl w) kept sits
  have stage (f : Fine C w) := (sits f).stage r
  unfold advance; dsimp only
  split
  · rename_i o tid nonce u caps e
    rw [e] at stage
    refine Must.cond (fun p => (Must.bind_iff ..).2 fun y w₁ h => ?_) fun _ => stop
    obtain ⟨rfl, i₁, s₁, e₁, g₁⟩ := call_run i h fun f =>
      let ⟨⟨z, a, z₁, z₂, z₃, z₄, z₅, _⟩, _⟩ := stage f; ⟨z, a, z₂, z₄, z₅, z₁ ▸ z₃ ▸ p.2.1⟩
    have mem : .inr (.run tid u) ∈ w₁.tr.hashed := h.2 ▸ List.mem_cons_self
    have entry (f : Fine C w) : ∃ z ∈ w.g s r, z.o = o ∧ z.tid = tid ∧ z.view = none ∧ z.dealt = false ∧
        w₁.g s r = some { z with rid := some (C.F.hash (.inr (.run tid u))) } := by
      obtain ⟨⟨z, a, z₁, z₂, _, z₄, z₅, z₆⟩, _⟩ := stage f
      exact ⟨z, a, z₁, z₂, z₅, z₆, by rw [g₁, a]; simp [z₄]⟩
    refine (links_must i₁ (s₁.still ▸ hs) p.2.2 fun f => ?_).bind fun _ w₂ ⟨i₂, e₂, g₂, t₂⟩ => ?_
    · obtain ⟨z, -, z₁, z₂, -, -, a⟩ := entry (f.anti s₁.toGrows)
      refine ⟨⟨_, a, z₁, z₂⟩, ?_⟩
      rw [s₁.link, s₁.ring, s₁.dest, s₁.still]; exact (stage (f.anti s₁.toGrows)).2
    have ev := e₁.trans e₂
    refine (tags_must i₂ (fun _ => .inl) fun f => ?_).map fun t w₃ ⟨i₃, s₃, e₃, d, g₃, n⟩ => ?_
    · obtain ⟨z, -, z₁, -, -, -, a⟩ := entry (f.anti ev.toGrows)
      exact ⟨{ z with rid := some _ }, ⟨g₂ ▸ a, rfl, z₁ ▸ rfl⟩, z₁, fun e => by cases e⟩
    obtain rfl := n (by simp)
    refine .put i₃ (ev.trans e₃).toSoft kept sits fun f => ?_
    obtain ⟨z, a₀, z₁, -, z₃, z₄, a⟩ := entry (f.anti (ev.trans e₃).toGrows)
    have a' : w₃.g s r = some { z with rid := some (C.F.hash (.inr (.run tid u))) } := by rw [g₃, g₂, a]; simp
    have tied := (t₂ (f.anti s₃.toGrows)).mono (e₃.le f)
    exact ⟨⟨_, ⟨a', rfl, z₁ ▸ rfl⟩, z₁, z₃, z₄, tied⟩, fun z' d _ => by cases a'.symm.trans d; exact z₁ ▸ tied,
      fun h e' => .joined h (ev.trans e₃).inner e e' ((e₂.trans e₃).hashed mem) (by rw [a', a₀]; rfl)⟩
  · rename_i o rid t e
    rw [e] at stage
    refine Must.cond (fun _ => stop) fun old => ?_
    refine (heard_must i hs (fun _ => id) (fun f => let ⟨z, a, z₁, _, _, t⟩ := stage f; ⟨z, a, z₁, t⟩) t).bind fun ok w₁ ⟨i₁, q₁, hd⟩ => ?_
    refine Must.cond (fun ok => (Must.bind_iff ..).2 fun y w₂ h => ?_) fun _ => .stop i₁ q₁ kept sits
    obtain ⟨i₂, q₂⟩ := call_draw i₁ h (by simp) fun f =>
      let ⟨z, a, z₁, _⟩ := stage (f.anti q₁.toGrows); ⟨z, q₁.g ▸ a.1, a.2.2, z₁ ▸ rfl⟩
    have q' := q₁.trans q₂
    refine (points_must (j₀ := 0) i₂ ((hL _).1.trans_le (hL _).2.1) fun f => ?_).bind fun v w₃ ⟨i₃, s₃, g₃, l₃, n₃⟩ => ?_
    · obtain ⟨z, a, z₁, -⟩ := stage (f.anti q'.toGrows)
      refine ⟨z, ⟨q'.g ▸ a.1, a.2⟩, z₁, fun j p => .inl ⟨by omega, new_new p, by rw [party_new], fun d => ?_⟩⟩
      obtain ⟨h, l, t⟩ := hd (f.anti q₂.toGrows) ok _ (.inr (new_new p)) (fun e => by have := le_new j; rw [e] at this; omega) (q₂.still ▸ d)
      rw [slot_made (.inr (le_new j))] at l
      exact ⟨h, q₂.link ▸ l, t.toward.mono q₂.le⟩
    have s' := (q'.even s r).toSoft.trans s₃
    have g' : w₃.g = w.g := g₃.trans q'.g
    refine (tags_must i₃ (fun _ => .inr) fun f => ?_).map fun d w₄ ⟨i₄, s₄, e₄, d', g₄, _⟩ => ?_
    · obtain ⟨z, a, z₁, -⟩ := stage (f.anti s'.toGrows)
      exact ⟨z, ⟨g' ▸ a.1, a.2⟩, z₁, fun e => by cases e⟩
    have s'' := s'.trans e₄.toSoft
    refine .put i₄ s'' kept sits fun f => ?_
    have f₃ := f.anti s₄.toGrows; have f₀ := f.anti s''.toGrows
    obtain ⟨z, a, -⟩ := stage f₀
    refine ⟨trivial, (sits f₀).tied' (s''.le f) (f := fun z => { z with dealt := z.dealt || d' }) (g' ▸ g₄) fun _ => ⟨rfl, rfl⟩, fun h e' => .dealt (e := z.dealt || d') h e (by omega) e' ?_
      (by rw [g₄, g', a.1]; rfl) fun k p n d => ?_⟩
    · rw [s₄.inner, (n₃ f₃).2]; simp only [Vault.join, q'.inner]; congr; simp; omega
    · obtain ⟨h, -, t⟩ := hd (f₃.anti (q₂.toGrows.trans s₃.toGrows)) ok k p n (q₁.still ▸ d)
      obtain ⟨s', r', y', a', -⟩ := t.mono ((q₂.le.trans (s₃.le f₃)).trans (e₄.le f))
      exact ⟨s', r', y', a'⟩
  · rename_i o rid x t e
    rw [e] at stage
    refine Must.cond (fun p => ?_) fun _ => stop
    refine (heard_must i hs (fun _ => .inl) (fun f => let ⟨z, a, z₁, _, _, t⟩ := stage f; ⟨z, a, z₁, t⟩) t).bind fun ok w₁ ⟨i₁, q₁, hd⟩ => ?_
    refine Must.cond (fun ok => ?_) fun _ => .stop i₁ q₁ kept sits
    have full (f : Fine C w) : o.q.signers.Nonempty := by
      obtain ⟨z, a, z₁, -⟩ := stage f
      exact card_pos.1 ((hL _).1.trans_le (z₁ ▸ ((i.base f).runs s r z a.1).admits).2.1)
    by_cases ne : o.q.signers.Nonempty
    swap
    · refine Must.bind (M := fun _ u => u = w₁) ?_ fun v u e => e ▸ (Must.bind_iff ..).2 fun y w₂ h => ?_
      · exact Must.each' rfl fun j u e => Must.cond (fun m => (ne ⟨j, m⟩).elim) fun _ => e
      obtain ⟨i₂, q₂⟩ := call_draw i₁ h (by simp) fun f => (ne (full (f.anti q₁.toGrows))).elim
      exact .put i₂ ((q₁.trans q₂).even s r).toSoft kept sits fun f => (ne (full (f.anti (q₁.trans q₂).toGrows))).elim
    obtain ⟨j₀, h₀⟩ := ne
    refine (points_must (j₀ := j₀) i₁ h₀ fun f => ?_).bind fun v w₂ ⟨i₂, s₂, g₂, l₂, n₂⟩ => (Must.bind_iff ..).2 fun y w₃ h => ?_
    · obtain ⟨z, a, z₁, -⟩ := stage (f.anti q₁.toGrows)
      exact ⟨z, ⟨q₁.g ▸ a.1, a.2⟩, z₁, fun j m => .inr ⟨p.1, ⟨old_lt j, (party_old j).symm ▸ m⟩, by simp⟩⟩
    have s' := (q₁.even s r).toSoft.trans s₂
    have g' : w₂.g = w.g := g₂.trans q₁.g
    obtain ⟨i₃, q₃⟩ := call_draw i₂ h (by simp) fun f =>
      let ⟨z, a, z₁, _⟩ := stage (f.anti s'.toGrows); ⟨z, g' ▸ a.1, a.2.2, z₁ ▸ rfl⟩
    have s'' := s'.trans (q₃.even s r).toSoft
    have g'' : w₃.g s r = w.g s r := by rw [q₃.g, g']
    refine .put i₃ s'' kept sits fun f => ?_
    have f₂ := f.anti q₃.toGrows; have f₀ := f.anti s''.toGrows
    refine ⟨⟨(stage f₀).quiet (s''.le f) g'', p.1, q₃.l.subset (n₂ f₂).1⟩, (sits f₀).tied' (s''.le f) (f := id) (by simp [g'']) fun _ => ⟨rfl, rfl⟩,
      fun h e' => .added h e p.1 e' ?_ g'' fun k m d => ?_⟩
    · rw [q₃.inner, (n₂ f₂).2]; simp only [Vault.join, q₁.inner]; congr; simp; omega
    · obtain ⟨h, -, t⟩ := hd (f₂.anti s₂.toGrows) ok k m (fun e => by have := m.1; rw [e] at this; omega) (q₁.still ▸ d)
      obtain ⟨s', r', y', a', -, -, -, z⟩ := t.mono ((s₂.le f₂).trans q₃.le)
      exact ⟨s', r', y', a', z rfl⟩
  · rename_i o rid p d x e
    rw [e] at stage
    refine Must.cond (fun _ => (Must.bind_iff ..).2 fun y w₁ h => (Must.bind_iff ..).2 fun u w₂ h' => ?_) fun _ => stop
    obtain rfl : w₂ = w₁ := h'
    obtain ⟨-, i₁, s₁, e₁, g₁⟩ := call_view i h fun f => let ⟨⟨z, a, _⟩, _⟩ := stage f; ⟨z, a.1, a.2.1⟩
    have entry (f : Fine C w) : ∃ z, At w rid o.me s r z ∧ z.o = o ∧ z.dealt = false ∧ w₂.g s r = some { z with view := some y } := by
      obtain ⟨⟨z, a, z₁, z₂, z₃, _⟩, _⟩ := stage f
      exact ⟨z, a, z₁, z₃, by rw [g₁, a.1]; simp [z₂]⟩
    refine (tags_must i₁ (fun _ => .inr) fun f => ?_).map fun t w₃ ⟨i₃, s₃, e₃, d, g₃, n⟩ => ?_
    · obtain ⟨z, a, z₁, -, a'⟩ := entry (f.anti s₁.toGrows)
      exact ⟨{ z with view := some y }, ⟨a', a.2⟩, z₁, fun _ => rfl⟩
    obtain rfl := n (by simp)
    have ev := e₁.trans e₃
    refine .put i₃ ev.toSoft kept sits fun f => ?_
    have f₀ := f.anti ev.toGrows
    obtain ⟨z, a, z₁, z₂, a'⟩ := entry f₀
    have a'' : w₃.g s r = some { z with view := some y } := by rw [g₃, a']; simp
    have g : w₃.g s r = (w.g s r).map fun z => { z with view := some y } := by rw [a'', a.1]; rfl
    obtain ⟨⟨_, -, -, -, -, tied⟩, new, j⟩ := stage f₀
    exact ⟨⟨⟨_, ⟨a'', a.2⟩, z₁, rfl, z₂, tied.mono (ev.le f)⟩, new, ev.l.subset j⟩, (sits f₀).tied' (ev.le f) g fun _ => ⟨rfl, rfl⟩,
      fun h e' => .weighed h ev.inner e e' g⟩
  · rename_i o rid view p u t e
    rw [e] at stage
    refine (heard_must i hs (fun _ => .inr) (fun f => let ⟨⟨z, a, z₁, _, _, t⟩, _⟩ := stage f; ⟨z, a, z₁, t⟩) t).bind
      fun ok w₁ ⟨i₁, q₁, hd⟩ => Must.cond (fun ok => ?_) fun _ => .stop i₁ q₁ kept sits
    refine .put i₁ (q₁.even s r).toSoft kept sits fun f => ?_
    have f₀ := f.anti q₁.toGrows; have g : w₁.g s r = w.g s r := by rw [q₁.g]
    obtain ⟨nm, new, j⟩ := stage f₀
    refine ⟨⟨nm.quiet q₁.le g, new, q₁.l.subset j, fun k m n d => ?_⟩, (sits f₀).tied' q₁.le (f := id) (by simp [g]) fun _ => ⟨rfl, rfl⟩,
      fun h e' => .listed h q₁.inner e e' g fun k m n d => ?_⟩
    · obtain ⟨h, l, t⟩ := hd f ok k m n d
      rw [slot_made (.inl new)] at l
      exact ⟨h, l, t.toward⟩
    · obtain ⟨h, -, s', r', y', a', -, -, z, -⟩ := hd f ok k m n (q₁.still ▸ d)
      exact ⟨s', r', y', a', z rfl⟩
  · rename_i o rid view share v l e
    rw [e] at stage
    refine Must.cond (fun p => (Must.bind_iff ..).2 fun hd w₁ h₁ => (Must.bind_iff ..).2 fun _ w₂ h₂ => (Must.bind_iff ..).2
      fun name w₃ h₃ => ?_) fun _ => stop
    have free : c.held = none := Option.isNone_iff_eq_none.1 p.2.2.2
    have bare : w.v.origin s = none := Option.eq_none_iff_forall_not_mem.2 fun o m => by simpa [free] using kept o m
    obtain ⟨rfl, i₁, q₁, m₁⟩ := call_hash i h₁ (by simp)
    have entry (f : Fine C w) : ∃ z, At w rid o.me s r z ∧ z.o = o ∧ z.view = some view ∧ s.1 = o.q.new ∧ s.2 = o.me.party ∧
        o.me = newNo s.2 ∧ Hands C w₁.tr.hashed (C.F.hash (.inr (.handle view l))) rid := by
      obtain ⟨⟨z, a, rfl, z₂, -⟩, new, -⟩ := stage f
      have b := (i.base f).runs s r z a.1
      obtain ⟨d, e, t⟩ := b.view view z₂
      cases a.2.1.symm.trans e
      exact ⟨z, a, rfl, z₂, (b.new new).1, (b.new new).2.1, (b.new new).2.2, view, l, t.mono q₁.hashed, m₁, rfl⟩
    obtain ⟨i₂, s₂, g₂, -, n₂, k₂, o₂⟩ := call_keep i₁ (q₁.still ▸ hs) h₂ (q₁.origin ▸ bare) fun f => by
      have f₀ := f.anti q₁.toGrows
      obtain ⟨z, a, -, -, c₁, c₂, c₃, hands⟩ := entry f₀
      obtain ⟨-, -, j, all⟩ := stage f₀
      refine ⟨((sits f₀).bare free).2, by rw [c₁], q₁.l.subset j, hands, ⟨z, q₁.g ▸ a.1, a.2.1, c₃ ▸ a.2.2⟩, fun j lt n d => ?_⟩
      obtain ⟨h, u, t⟩ := all (newNo j) (new_new lt) (fun e => n (by rw [c₂, ← e, party_new]))
        (by rw [Request.seat, if_neg (by have := le_new j; omega), party_new, ← c₁]; exact q₁.still ▸ d)
      exact ⟨h, q₁.link ▸ u, c₃ ▸ t.mono q₁.le⟩
    have s' := (q₁.even s r).toStep.trans s₂
    obtain ⟨rfl, i₃, q₃, m₃⟩ := call_hash i₂ h₃ (by simp)
    have s'' := s'.trans (q₃.even s r).toStep
    have g₃ : w₃.g = w.g := q₃.g.trans (g₂.trans q₁.g)
    refine (tags_must i₃ (fun _ => .inr) fun f => ?_).map fun t w₄ ⟨i₄, s₄, e₄, d, g₄, n⟩ => ?_
    · obtain ⟨z, a, z₁, -⟩ := entry (f.anti s''.toGrows)
      exact ⟨z, ⟨g₃ ▸ a.1, a.2⟩, z₁, fun e => by cases e⟩
    obtain rfl := n (by simp)
    have st := s''.trans e₄.toStep
    have soft := (q₃.even s r).toSoft.trans e₄.toSoft
    have g : w₄.g s r = w.g s r := by rw [g₄, g₃]; simp
    refine ⟨i₄, st, rfl, rfl, Kept.soft (fun o m => ⟨_, rfl, k₂ o m⟩) soft ⟨rfl, id⟩, fun f => ?_⟩
    have f₀ := f.anti st.toGrows
    obtain ⟨z, a, z₁, -, c₁, c₂, c₃, hands⟩ := entry f₀
    have origin := soft.origin.trans (o₂ (f.anti soft.toGrows))
    have other := (sits f₀).stages st f
    have e₁ : (c.put r .idle).runs r = .idle := update_self ..
    have e₂ (r') (n : r' ≠ r) : (c.put r .idle).runs r' = c.runs r' := update_of_ne n ..
    obtain ⟨u, runs, -⟩ := a.runs (i.base f₀)
    have titled : Titled C w₄.tr.hashed (C.F.hash (.inr (.group c.table.toPublished (L.t o.q.new) (L.n o.q.new)
        (C.F.hash (.inr (.handle view l)))))) s.1 (some rid) := ⟨_, _, _, _, _, u, s₄.hashed m₃,
      hands.mono (s₂.toGrows.trans soft.toGrows).hashed, runs.mono st.hashed, z₁ ▸ c₁.symm, rfl⟩
    refine ⟨⟨fun d => (by cases d), fun st d => ?_, fun r' => ?_, fun r' => ?_⟩, e₂,
      .stored free rfl origin (s₄.inner.trans (q₃.inner.trans (n₂.trans q₁.inner))) e e₁ g⟩
    · cases d
      exact ⟨⟨_, share, by rw [c₁, c₂, ← table], by rw [origin]; exact titled⟩, some rid, ⟨by rw [origin]; rfl, fun d => by rw [origin] at d; cases d⟩,
        .base titled, fun _ => trivial, fun _ _ d => by cases d⟩
    · by_cases n : r' = r
      · subst n; show Stands _ _ _ ((c.put r' .idle).runs r'); rw [e₁]; trivial
      · show Stands _ _ _ ((c.put r .idle).runs r'); rw [e₂ r' n]; exact other.1 r' n
    · by_cases n : r' = r
      · subst n; exact (sits f₀).tied' (st.le f) (f := id) (by simp [g]) fun _ => ⟨rfl, rfl⟩
      · exact other.2 r' n
  · exact .refuse i kept sits
/-- Round 1. -/
theorem greets {h aux} {me : Number} (seat : c.seat = s) (names : c.names = fun p => C.F.hash (.inr (roster ek p))) (ad : q.Admits)
    (role : c.role q = some me) (form : h = ⟨C.table.pk, committee q.old⟩ ∧ aux = .inr (q.signers, q.handle))
    (pre : Fine C w → w.g s r = none ∧ .inr (roster ek q.old) ∈ w.tr.hashed ∧ .inr (roster ek q.new) ∈ w.tr.hashed) :
    Must (serves C s r q ek b) (greet c r q me) (fun y => Post C b w s r c (.inl (.reshare h (committee q.new) aux)) (.inr y.1, y.2)) w := by
  obtain ⟨rfl, rfl⟩ := form
  have part : s = q.seat me ∧ (q.Old me ∨ q.New me) ∧ (me.val < 128 → s.1 = q.old ∧ c.held.map (·.secrets.handle) = some q.handle) := by
    unfold Core.role at role; rw [seat] at role
    split_ifs at role with a a' <;> cases role
    · exact ⟨by rw [Request.seat, if_pos (old_lt _), party_old, ← a.1], .inl ⟨old_lt _, (party_old _).symm ▸ a.2.1⟩, fun _ => ⟨a.1, a.2.2⟩⟩
    · have := le_new s.2
      exact ⟨by rw [Request.seat, if_neg (by omega), party_new, ← a'.1], .inr (new_new a'.2.1), fun _ => by omega⟩
  refine fun string tid w₁ h₁ => (Must.bind_iff ..).2 fun n w₂ h₂ => ?_
  obtain ⟨rfl, i₁, q₁, m₁⟩ := call_hash i h₁ (by simp [Request.task])
  obtain ⟨i₂, s₂, e₂, n₂⟩ := call_nonce i₁ (q₁.still ▸ hs) h₂ fun f => by
    have f₀ := f.anti q₁.toGrows
    refine ⟨q₁.g ▸ (pre f₀).1, ⟨ek, ek, q₁.hashed (pre f₀).2.1, q₁.hashed (pre f₀).2.2, ?_⟩, ad, part.1, part.2.1, fun old => ?_⟩
    · simpa only [Request.task, names, and_true] using m₁
    · obtain ⟨st, a, e⟩ := Option.map_eq_some_iff.1 (part.2.2 old).2
      obtain ⟨o, k, d, -⟩ := (((sits f₀).held st a).2.mono q₁.le)
      exact ⟨o, k, e ▸ d⟩
  have ev := (q₁.even s r).trans e₂
  refine (sends_must (o := ⟨q, me, string⟩) i₂ (ev.still ▸ hs) fun f => ⟨⟨_, (n₂ f).1, rfl, rfl⟩, (n₂ f).2⟩).bind
    fun caps w₃ ⟨i₃, e₃, l₃, ⟨cap, g₃⟩, sent⟩ => .put i₃ (ev.trans e₃).toSoft kept sits fun f => ?_
  have f₂ := f.anti e₃.toGrows
  rw [(n₂ f₂).1, Option.map_some] at g₃
  exact ⟨⟨⟨_, g₃, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun k => ⟨l₃ ▸ ((n₂ f₂).2 k).2, sent f k⟩⟩, fun z a d => (by cases g₃.symm.trans a; cases d),
    fun h e => .greeted (o := ⟨q, me, string⟩) h (ev.trans e₃).inner (pre (f.anti (ev.trans e₃).toGrows)).1 g₃ e fun old =>
      Option.isSome_of_mem (Option.map_eq_some_iff.1 (part.2.2 old).2).choose_spec.1⟩
omit kept sits in
/-- One step of an honest machine on a fresh string. -/
theorem steps (hL : Sized L) {c : Core E L} {x : Input' L kem} (seat : c.seat = s) (table : c.table = C.table)
    (names : c.names = fun p => C.F.hash (.inr (roster ek p))) (hq : ∀ q', action c x = some (.start q') → q = q') (kept : Kept C w s c)
    (pre : Fine C w → Sits C w s c ∧ (x.isLeft → w.g s r = none) ∧ ∀ p ∈ told x, .inr (roster ek p) ∈ w.tr.hashed) (string : Seed) :
    Must (serves C s r q ek b) (fed string (c.step r x)) (fun y w' => Inv C w' ∧ Step C s r w w' ∧ y.2.seat = s ∧ y.2.table = C.table ∧
      Kept C w' s y.2 ∧ (Fine C w' → Sits C w' s y.2 ∧ (∀ r' ≠ r, y.2.runs r' = c.runs r') ∧ Did C b w w' s r c y.2 x y.1)) w := by
  have sits (f : Fine C w) := (pre f).1
  refine Must.mono (P := Post C b w s r c x) ?_ fun y w' h => ⟨h.1, h.2.1, h.2.2.1.trans seat, h.2.2.2.1.trans table, h.2.2.2.2⟩
  have refuse : Must (serves C s r q ek b) (fed string (pure (.inr .refused, c))) (Post C b w s r c x) w := Post.refuse i kept sits
  unfold Core.step; dsimp only
  split
  · exact refuse
  · rename_i m e
    rcases held : c.held with _ | st
    · exact refuse
    rw [Option.elim_some, fed_map]
    refine (signs i hs (fun f => ?_) m string).map fun y w' ⟨i', q', same, last⟩ => ?_
    · obtain ⟨⟨name, v, a, -⟩, t⟩ := (sits f).held st held
      exact ⟨by rw [a], by rw [a], t⟩
    have soft : Soft C s r w w' := (q'.even s r).toSoft
    refine ⟨i', soft.toStep, rfl, rfl, kept.soft soft ⟨by simp [shareOf, held, same], fun _ => rfl⟩, fun f => ?_⟩
    have h := sits (f.anti q'.toGrows)
    refine ⟨⟨fun d => (by cases d), fun st' d => ?_, fun r' => (h.stage r').mono q'.le (by rw [q'.g]) (by rw [q'.ring]) (by rw [q'.dest])
      (by rw [q'.link]), fun r' z a d => (h.tied r' z (q'.g ▸ a) d).mono q'.le⟩, fun _ _ => rfl,
      .signed ⟨soft.origin, by simp [held]⟩ q'.inner (by rw [q'.g]) rfl fun v u g o => ?_⟩
    · cases d
      obtain ⟨name, v, a, t⟩ := (h.held st held).1
      exact ⟨⟨name, v, same.trans a, soft.origin ▸ t.mono q'.hashed⟩, (last f).1⟩
    · obtain ⟨S, rid, I, msg, rfl, mem⟩ := (last f).2 v u g o
      unfold action at e; split at e <;> simp only [reduceCtorEq, Option.some.injEq, Action.sign.injEq, Option.ite_none_right_eq_some,
        Input.sign.injEq, and_false] at e
      · obtain ⟨a, rfl, -⟩ := e
        obtain ⟨s', m, d⟩ := mem_image.1 mem
        exact ⟨_, rfl, (Prod.ext ((a.2 s' m).trans (congrArg _ seat)) d : s' = s) ▸ m⟩
      · rename_i n; exact (n _ _ _ _ e).elim
  · rename_i q' e
    obtain rfl := hq q' e
    refine Must.fed string (Must.cond (fun ad => ?_) fun _ => Post.refuse i kept sits)
    rcases role : c.role q with _ | me
    · exact Post.refuse i kept sits
    unfold action at e; split at e <;>
      simp only [reduceCtorEq, Option.some.injEq, Action.start.injEq, Option.ite_none_right_eq_some, and_false] at e
    rename_i h new S d
    obtain ⟨⟨a, a'⟩, e⟩ := e
    have old : q.old = .ofNat _ h.com.label := e ▸ rfl
    have new' : q.new = .ofNat _ new.label := e ▸ rfl
    rw [← new'] at a'; rw [← old, table] at a
    have := greets (b := b) (r := r) (aux := .inr (S, d)) i hs kept sits seat names ad role ⟨a, e ▸ rfl⟩ fun f =>
      ⟨(pre f).2.1 rfl, (pre f).2.2 _ (by simp [told, old]), (pre f).2.2 _ (by simp [told, new'])⟩
    rw [← a'] at this
    exact this.map fun _ _ => id
  · rename_i m e
    obtain rfl : x = .inr (.inr m) := by
      unfold action at e; split at e <;>
        simp only [reduceCtorEq, Option.some.injEq, Action.msg.injEq, Option.ite_none_right_eq_some, and_false] at e
      rw [e]
    exact Must.fed string ((advances i hs kept sits hL table m).map fun _ _ => id)
end Graupel.Reshare.Moves.Sound
