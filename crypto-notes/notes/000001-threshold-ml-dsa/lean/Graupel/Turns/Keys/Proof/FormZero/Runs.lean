import Graupel.Proof.Top.OutHash
import Graupel.Turns.Keys.Proof.FormZero.Plan
open Common.Hop
/-! # After key generation: runs of games with stages, and simulations between them -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Runs
open Classical Function Common Common.Threshold
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc serve_then serve_kept leaves_then leaves_via)
open scoped ENNReal
attribute [local irreducible] Tamper.Short
section
variable {Aux Mark O D N α β Q σ τ Z Z' : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} (K : Dealt S D) (o : Origin)
  (C : Finset Party) {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
abbrev Host (S : Scheme (terms Aux Mark) O RO) (V : Z → Type) (σ : Type) :=
  (x : Move S) → Config S × σ → Prog Z V (x.Reply × Config S × σ)
def closing (lost : β) (last : α → List N → Config S × σ → Prog Z V β) : α → Staged (Dealt.Held S σ N) → Prog Z V β :=
  ended lost fun a s => last a s.2 s.1.2
/-- The run of a game with stages, as code on its oracles. -/
def run (ora : (z : O) → Prog Z V (RO z)) (u : σ) (host : Host S V σ) (note : Noting S N)
    (last : α → List N → Config S × σ → Prog Z V β) (lost : β) (turn : Config S → σ → σ) (A : Player o S D α) : Prog Z V β :=
  play (K.begun C ora u) (K.hosted o host note turn) (closing lost last) A
theorem run_via (f : (z : Z) → Prog Z' V' (V z)) (ora) (u : σ) (host) (note : Noting S N)
    (last : α → List N → Config S × σ → Prog Z V β) (lost turn A) : (run K o C ora u host note last lost turn A).via f =
      run K o C (fun z => (ora z).via f) u (fun x s => (host x s).via f) note (fun a l s => (last a l s).via f) lost turn A := by
  refine (via_play ..).trans (congrFun (congr (congr (congrArg play ?_) ?_) ?_) A)
  · exact (Hop.via_map ..).trans (congrArg _ (via_twice ..))
  · funext x s
    exact (staged_via ..).trans (congrArg (staged _ _ · _ _ _ x s) (funext fun x => funext fun s => Hop.via_map ..))
  · funext a s; exact ended_via ..
theorem playing_run (ν : (z : Z) → PMF (V z)) (ora : (z : O) → Prog (Q ⊕ Z) (Two R V) (RO z)) (u : σ) (host) (note : Noting S N)
    (last : α → List N → Config S × σ → Prog (Q ⊕ Z) (Two R V) β) (lost turn A) :
    (K.playing o C ν ora u host note last lost turn).run A () = aside ν (run K o C ora u host note last lost turn A) := by
  rw [Dealt.playing_eq]; rfl
theorem fixed_run (g : (z : Z) → V z) (ora) (u : σ) (host) (note : Noting S N) (last : α → List N → Config S × σ → Prog Z V Bool)
    (turn A) : fixed g (run K o C ora u host note last false turn A) true = avg (fixed g ((K.opening C).via ora)) fun y =>
      fixed g ((A (K.hide y.1)).serve (K.hosted o host note turn) (some (), none, (y.2.1, y.2.2, u), []) >>= fun r =>
        closing false last r.1 r.2) true := by
  rw [run, play, Dealt.begun, map_then, fixed_bind, bind_true]
/-- A host below the run joins its state to the side state. -/
theorem run_serve (H : (z : Z) → τ → Prog Z' V' (V z × τ)) (b : τ) {ora ora'} (e : ∀ z, Prog.serve H (ora z) b = (·, b) <$> ora' z)
    (u : σ) (host) (note : Noting S N) (last : α → List N → Config S × σ → Prog Z V β) (lost turn A) :
    Prod.fst <$> (run K o C ora u host note last lost turn A).serve H b = run K o C ora' (u, b)
      (fun x s => (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (host x (s.1, s.2.1)).serve H s.2.2) note
      (fun a l s => Prod.fst <$> (last a l (s.1, s.2.1)).serve H s.2.2) lost (fun g s => (turn g s.1, s.2)) A := by
  let π (s : Staged (Dealt.Held S σ N) × τ) : Staged (Dealt.Held S (σ × τ) N) :=
    (s.1.1, s.1.2.1, (s.1.2.2.1.1, s.1.2.2.1.2.1, s.1.2.2.1.2.2, s.2), s.1.2.2.2)
  rw [run, run, play, play, serve_then, Dealt.begun, Dealt.begun, serve_map, serve_via, serve_kept e, map_twice, map_then, map_then,
    then_map]
  refine Eq.symm (bind_congr fun y => ?_)
  refine (congrArg (· >>= _) (Graupel.Out.serve_onto (H := Law.nest (K.hosted o host note turn) H) π ?_ _
    ((some (), none, (y.2.1, y.2.2, u), []), b)).symm).trans ?_
  swap
  rw [Law.serve_serve, map_twice, map_then, serve_then, then_map]
  · refine bind_congr ?_
    rintro ⟨⟨a, t, _ | c, s⟩, b⟩
    · rfl
    · exact (map_twice ..).trans (Eq.symm ((congrArg _ (serve_map ..)).trans (map_twice ..)))
  rintro ((x | d) | c) ⟨s, b⟩ <;> simp only [Law.nest, staged, π] <;> split_ifs <;> try rfl
  simp only [Dealt.kept, serve_map, map_twice]
/-- The real game, as a run on the oracles. -/
theorem chance_eq (M : Model S) (note : Noting S N) (win : List N → Goal S α) (A) : K.chance o C M note win A =
    (lazy K.dist (run K o C call () (fun x g => (fun r => (r.1, r.2, ())) <$> M.answer x g.1) note
      (fun a l g => (fun b => decide b) <$> win l a g.1) false (fun _ u => u) A) (fun _ => none) true).toReal := by
  have e := K.chance_playing o C K.dist () note (fun _ u => u) call
    (fun x g => (fun r => (r.1, r.2, ())) <$> M.answer x g.1) (fun a l g => (fun b => decide b) <$> win l a g.1) A
  simp only [lower, Hop.via_map, via_call] at e
  rw [Dealt.chance, e, run, closing]
variable {K} {host : Host S V σ} {host' : Host S V' τ} {note : Noting S N} {turn : Config S → σ → σ} {turn' : Config S → τ → τ}
  {g : (z : Z) → V z} {g' : (z : Z') → V' z} {Rel : Config S × σ → Config S × τ → Prop}
/-- A simulation between two hosts holds with the keys and the record, if related states give the same entries. -/
theorem kept_le (same : ∀ κ c c', Rel c c' → note κ c.1 = note κ c'.1) {x}
    (step : ∀ c c' (G G' : _ → ℝ≥0∞), Rel c c' → (∀ r d d', Rel d d' → G (r, d) ≤ G' (r, d')) →
      avg (fixed g (host x c)) G ≤ avg (fixed g' (host' x c')) G') (s s') (G G' : _ → ℝ≥0∞)
    (rel : s.1.1 = s'.1.1 ∧ Rel s.1.2 s'.1.2 ∧ s.2 = s'.2)
    (le : ∀ r t t', t.1.1 = t'.1.1 ∧ Rel t.1.2 t'.1.2 ∧ t.2 = t'.2 → G (r, t) ≤ G' (r, t')) :
    avg (fixed g (Dealt.kept host note x s)) G ≤ avg (fixed g' (Dealt.kept host' note x s')) G' := by
  rw [Dealt.kept, Dealt.kept, fixed_map, fixed_map, avg_map, avg_map]
  exact step _ _ _ _ rel.2.1 fun r d d' u => le _ _ _ ⟨rel.1, u, by rw [rel.1, same _ _ _ rel.2.1, rel.2.2]⟩
variable {last : α → List N → Config S × σ → Prog Z V Bool} {last' : α → List N → Config S × τ → Prog Z' V' Bool}
  (same : ∀ κ c c', Rel c c' → note κ c.1 = note κ c'.1)
  (step : ∀ x c c' (G G' : _ → ℝ≥0∞), Rel c c' → (∀ r d d', Rel d d' → G (r, d) ≤ G' (r, d')) →
    avg (fixed g (host x c)) G ≤ avg (fixed g' (host' x c')) G')
include same step
/-- A simulation of the whole run, from a relation Early before the change and a relation Rel after it. -/
theorem phases_le {Early : Config S × σ → Config S × τ → Prop} (equal : ∀ κ c c', Early c c' → note κ c.1 = note κ c'.1)
    (ora : ∀ x c c' (G G' : _ → ℝ≥0∞), x.isOracle → Early c c' → (∀ r d d', Early d d' → G (r, d) ≤ G' (r, d')) →
      avg (fixed g (host x c)) G ≤ avg (fixed g' (host' x c')) G')
    (fill : ∀ b c c', Early c c' → Early (K.filled b c.1, c.2) (K.filled b c'.1, c'.2))
    (change : ∀ d κ c c', Early c c' →
      Rel (K.changed d κ c.1, turn (K.changed d κ c.1) c.2) (K.changed d κ c'.1, turn' (K.changed d κ c'.1) c'.2))
    (fin : ∀ a l c c', Rel c c' → fixed g (last a l c) true ≤ fixed g' (last' a l c') true)
    {p p' : Prog _ (Reply o Move.Reply D) α} (e : p = p') (κ c c') (h : Early c c') :
    fixed g (p.serve (K.hosted o host note turn) (some (), none, (κ, c), []) >>= fun r => closing false last r.1 r.2) true ≤
    fixed g' (p'.serve (K.hosted o host' note turn') (some (), none, (κ, c'), []) >>= fun r => closing false last' r.1 r.2) true := by
  subst e
  rw [Hop.fixed_run, Hop.fixed_run]
  simp only [closing, fixed_ended]
  let all (P : Config S × σ → Config S × τ → Prop) (s : Dealt.Held S σ N) (s' : Dealt.Held S τ N) :=
    s.1.1 = s'.1.1 ∧ P s.1.2 s'.1.2 ∧ s.2 = s'.2
  have early (x s s' G G') (m : Move.isOracle x) := kept_le equal (fun c c' G G' => ora x c c' G G' m) s s' G G'
  refine staged_le (all Early) (all Early) early (fun c s s' r => ⟨congrArg (o.draw c) r.1,
    fun k _ => ⟨rfl, rfl, fill _ _ _ r.2.1, r.2.2⟩⟩) early ?_ p _ _ ⟨rfl, h, rfl⟩
  rintro d ⟨⟨κ, c⟩, l⟩ ⟨⟨_, c'⟩, _⟩ q ⟨rfl, r, rfl⟩ u
  refine ⟨u, val_le_rel (all Rel) (fun a s s' r => ?_) (fun x => kept_le same (step x)) q _ _ ⟨rfl, change d κ c c' r, rfl⟩⟩
  rw [← r.2.2]; exact fin a _ _ _ r.2.1
/-- The same with one relation. -/
theorem hosted_le (fill : ∀ b c c', Rel c c' → Rel (K.filled b c.1, c.2) (K.filled b c'.1, c'.2))
    (change : ∀ d κ c c', Rel c c' →
      Rel (K.changed d κ c.1, turn (K.changed d κ c.1) c.2) (K.changed d κ c'.1, turn' (K.changed d κ c'.1) c'.2))
    (fin : ∀ a l c c', Rel c c' → fixed g (last a l c) true ≤ fixed g' (last' a l c') true)
    {p p' : Prog _ (Reply o Move.Reply D) α} (e : p = p') (κ c c') (h : Rel c c') :
    fixed g (p.serve (K.hosted o host note turn) (some (), none, (κ, c), []) >>= fun r => closing false last r.1 r.2) true ≤
    fixed g' (p'.serve (K.hosted o host' note turn') (some (), none, (κ, c'), []) >>= fun r => closing false last' r.1 r.2) true :=
  phases_le o same step same (fun x c c' G G' _ => step x c c' G G') fill change fin e κ c c' h
end

/-! ## The dealer -/
variable {E : Evaluator}
/-- The dealer draws the keys of all pairs last. -/
theorem dealer_eq (F : Primitives E) (T N : ℕ) : ∃ (X : Type) (pre : Prog Oracle Oracle.Ans X) (keys : X → Keys)
    (own : X → Party → Secrets), (∀ x i, (own x i).id = i) ∧ Tamper.dealer F T N = pre >>= fun x =>
      (fun K : Party × Party → Key => (keys x, fun i => (⟨{ own x i with keys := fun j => K (min i j, max i j) },
        fun _ => .idle, fun _ => none⟩ : State E))) <$> sample (unif _) :=
  ⟨_, keyGen >>= fun κ => (κ, ·) <$> sample (unif (Fin (T - 1) → RQ)), fun x => x.1,
    fun x i => ⟨i, T, N, x.1.table, F.hash (.sharing x.1.table.toPublished T N),
      ringElement x.1.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x.2 k, 0⟩, fun _ _ => rfl,
    by simp only [Tamper.dealer, then_assoc, map_then]; rfl⟩
variable (F : Crew.Primitives E) (Z : Crew.Sizes) (C : Finset Party)
/-- The parties of C are corrupt, no run has begun, and all parties hold one table. -/
def Idle (g : Crew.Conf F Z) : Prop := (∀ i ∈ C, g.log.Corrupt i) ∧ ∃ (p : Party → Secrets) (t : Table),
  (∀ i, (p i).id = i ∧ (p i).table = t) ∧ g.state = fun i => (⟨p i, fun _ => .idle, fun _ => none⟩ : State E)
theorem idle_opening {Q : Type} {R : Q → Type} (ora : (z : Crew.Oracle) → Prog Q R z.Ans) :
    Leaves (fun y => Idle F Z C y.2.2) (((dealt F Z C).opening C).via ora) := by
  refine leaves_via (leaves_then (P := fun y => ∃ (p : Party → Secrets) (t : Table), (∀ i, (p i).id = i ∧ (p i).table = t) ∧
    y.2.1 = fun i => (⟨p i, fun _ => .idle, fun _ => none⟩ : State E)) ?_ fun y h =>
      ⟨fun i m => List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩, h⟩) _
  refine leaves_then (leaves_via (leaves_bind (leaves_true _) fun κ _ _ _ => ?_) _) fun _ h => h
  exact ⟨fun i => ⟨i, _, _, κ.table, _, _, _⟩, _, fun _ => ⟨rfl, rfl⟩, rfl⟩
theorem idle_begun {σ N Q : Type} {R : Q → Type} (ora : (z : Crew.Oracle) → Prog Q R z.Ans) (u : σ) :
    Leaves (fun y => ∃ κ g, Idle F Z C g ∧ y.2 = (some (), none, (κ, g, u), ([] : List N))) ((dealt F Z C).begun C ora u) :=
  leaves_then (idle_opening F Z C ora) fun _ h => ⟨_, _, h, rfl⟩
theorem chance_gameOf {α σ : Type} (o) (u : σ) (h) (last : α → _) (turn A) : (gameOf F Z o C u h last turn).chance A = (lazy Crew.Cells.dist
    (run (dealt F Z C) o C Crew.oracles u h (noting F Z Tamper.Release.Opens) last false turn A) (fun _ => none) true).toReal := by
  unfold run closing; exact Dealt.chance_playing ..
variable {F Z C}
theorem Idle.filled {g} (h : Idle F Z C g) (b) : Idle F Z C ((dealt F Z C).filled b g) := by
  obtain ⟨bad, p, t, u, e⟩ := h
  exact ⟨bad, fun i => { p i with table := IdealKeygen.fill b (p i).table }, _,
    fun i => ⟨(u i).1, congrArg (IdealKeygen.fill b) (u i).2⟩, funext fun i => congrArg (IdealKeygen.fillState b) (congrFun e i)⟩
theorem Idle.changed {g} (h : Idle F Z C g) (d κ) : Idle F Z C ((dealt F Z C).changed d κ g) := by
  obtain ⟨bad, p, t, u, e⟩ := h
  exact ⟨bad, fun i => ((dealt F Z C).change d κ i ⟨p i, fun _ => .idle, fun _ => none⟩ : State E).secrets, _,
    fun i => ⟨(u i).1, congrArg d.table (u i).2⟩, funext fun i => congrArg ((dealt F Z C).change d κ i) (congrFun e i)⟩
/-- The record reads each party's values but for its keys, and the runs that wait for their last round. -/
theorem noting_congr {g g' : Crew.Conf F Z}
    (a : ∀ j, ∃ k, (g.state j : State E).secrets = { (g'.state j : State E).secrets with keys := k })
    (b : ∀ j r t rid v live, (g.state j : State E).run r = .told t rid v live ↔ (g'.state j : State E).run r = .told t rid v live) (κ) :
    noting F Z Tamper.Release.Opens κ g = noting F Z Tamper.Release.Opens κ g' := by
  funext x y
  rcases x with _ | ⟨i, r, _ | (_ | _ | _ | _ | _ | _ | v')⟩ | _ | _ <;> try rfl
  rcases y with _ | ⟨_ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _), _⟩ <;> try rfl
  obtain ⟨k, e⟩ := a i
  simp only [noting, Crew.Pass.meeting]
  split
  · next u => rw [(b ..).1 u, e]; rfl
  · next u =>
    split
    · next w => exact (u _ _ _ _ ((b ..).2 w)).elim
    · rfl
end Graupel.Turns.Keys.FormZero.Runs
