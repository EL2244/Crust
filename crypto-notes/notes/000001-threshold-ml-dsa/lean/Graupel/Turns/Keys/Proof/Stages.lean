import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Proof.IdealKeygen.Twice
import Graupel.Turns.Keys.Statement.Stages
open Common.Hop
/-! # The stages as one host, and comparisons of two games with stages -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Function Common Common.Threshold
open Common (Game Layer)
open Graupel.Tamper (Change Named Short mm mb bm)
open Graupel.IdealKeygen (Drawn bodies)
open scoped ENNReal

/-- A draw gives new halves c0, a new Γ and new seed values, and keeps the other keys. -/
theorem Origin.of_draw {o : Origin} {c : o.Choice} {κ κ' : Keys} (h : κ' ∈ (o.draw c κ).support) :
    ∃ b Γ w, κ' = { κ with table := IdealKeygen.fill b κ.table, Γ, sk := (κ.sk.1, w) } := by
  cases o
  · exact ⟨bodies κ, κ.Γ, κ.sk.2, (PMF.mem_support_pure_iff ..).1 h⟩
  · obtain ⟨b, Γ, w, -, e⟩ := IdealKeygen.of_draw h; exact ⟨b, Γ, w, e⟩

/-! ## One host for the three stages -/
section
variable {I Q Z Z' D D₀ T T' κ ρ α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
/-- The first part is some before the choice, and the second is none before the change. -/
abbrev Staged (T : Type) := Option Unit × Option Bool × T
variable (mark : Q → Bool) (no : (x : Q) → R x)
/-- The host h with a choice that draws from μ and a change that mv applies. -/
def staged (h : (x : Q) → T → Prog Z V (R x × T)) (μ : D₀ → T → PMF κ) (put : κ → T → ρ × T) (mv : D → T → Bool × T) :
    (x : (Q ⊕ D) ⊕ D₀) → Staged T → Prog Z V (Drawn (Named R D) D₀ ρ x × Staged T)
  | .inl (.inl x), s => if (s.1.isNone ∧ s.2.1.isSome) ∨ mark x then (fun r => (r.1, s.1, s.2.1, r.2)) <$> h x s.2.2 else pure (no x, s)
  | .inl (.inr d), s => pure ((), if s.1.isNone ∧ s.2.1.isNone then (s.1, some (mv d s.2.2).1, (mv d s.2.2).2) else s)
  | .inr c, s => if s.1.isSome then (fun k => (some (put k s.2.2).1, none, s.2.1, (put k s.2.2).2)) <$> sample (μ c s.2.2)
      else pure (none, s)
/-- The last step l, which gives lost if no change was made or if it did not pass. -/
def ended (lost : β) (l : α → T → Prog Z V β) (a : α) (s : Staged T) : Prog Z V β :=
  s.2.1.elim (pure lost) fun b => (if b then · else lost) <$> l a s.2.2
/-- The worth of an end. -/
def worth (fin : α → T → ℝ≥0∞) (a : α) (s : Staged T) : ℝ≥0∞ := if s.2.1 = some true then fin a s.2.2 else 0
theorem fixed_ended (g : (z : Z) → V z) (l : α → T → Prog Z V Bool) (a s) :
    fixed g (ended false l a s) true = worth (fun a t => fixed g (l a t) true) a s := by
  obtain ⟨t, _ | _ | _, s⟩ := s
  · exact PMF.pure_apply_of_ne _ _ nofun
  · refine (congrArg (· true) (fixed_map ..)).trans ((map_true ..).trans ?_)
    simpa [indB, worth] using avg_const ..
  · exact congrArg (fixed g · true) (id_map _)
theorem fixed_drawn (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
variable {mark no} {h : (x : Q) → T → Prog Z V (R x × T)} {μ : D₀ → T → PMF κ} {put : κ → T → ρ × T} {mv : D → T → Bool × T}
theorem staged_live {x : Q} {s : Staged T} (u : (s.1.isNone ∧ s.2.1.isSome) ∨ mark x) :
    staged mark no h μ put mv (.inl (.inl x)) s = (fun r => (r.1, s.1, s.2.1, r.2)) <$> h x s.2.2 := if_pos u
theorem staged_refused {x : Q} {s : Staged T} (u : ¬ ((s.1.isNone ∧ s.2.1.isSome) ∨ mark x)) :
    staged mark no h μ put mv (.inl (.inl x)) s = pure (no x, s) := if_neg u
theorem staged_change (d : D) (t : T) :
    staged mark no h μ put mv (.inl (.inr d)) (none, none, t) = pure ((), none, some (mv d t).1, (mv d t).2) := rfl
theorem staged_choice (c : D₀) (b) (t : T) : staged mark no h μ put mv (.inr c) (some (), b, t) =
    (fun k => (some (put k t).1, none, b, (put k t).2)) <$> sample (μ c t) := rfl
theorem staged_via (f : (z : Z) → Prog Z' V' (V z)) (x s) :
    (staged mark no h μ put mv x s).via f = staged mark no (fun x t => (h x t).via f) μ put mv x s := by
  rcases x with (x | d) | c <;> simp only [staged] <;> try split_ifs
  exacts [Hop.via_map .., rfl, rfl, rfl, rfl, rfl]
theorem ended_via {lost : β} {l : α → T → Prog Z V β} (f : (z : Z) → Prog Z' V' (V z)) (a s) :
    (ended lost l a s).via f = ended lost (fun a t => (l a t).via f) a s := by
  obtain ⟨t, _ | b, s⟩ := s
  exacts [rfl, Hop.via_map ..]
/-- What is left of a program once the choice and the change were made. -/
def rest (p : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α) : Prog Q R α := Tamper.erase (IdealKeygen.erase p)
theorem calls_rest {c : Q → Bool} {p : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α} {n} {c' : (Q ⊕ D) ⊕ D₀ → Bool}
    (e : ∀ x, c' (.inl (.inl x)) = c x) (u : Law.Calls c' p n) : Law.Calls c (rest p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (u b hb)
  | ask y k ih =>
    rcases y with (x | d) | d
    · exact ⟨e x ▸ u.1, fun r => e x ▸ ih r (u.2 r)⟩
    · exact Law.calls_mono (ih () (u.2 ())) (Nat.sub_le ..)
    · exact Law.calls_mono (ih none (u.2 none)) (Nat.sub_le ..)
/-- After the change the host is h. -/
theorem serve_signing (b : Bool) (p : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α) (t : T) :
    p.serve (staged mark no h μ put mv) (none, some b, t) = (fun r => (r.1, none, some b, r.2)) <$> (rest p).serve h t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b t)
  | ask y k ih =>
    rcases y with (x | d) | d
    · refine (congrArg (· >>= _) (staged_live (s := (none, some b, t)) (.inl ⟨rfl, rfl⟩))).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
      exact bind_congr fun r => ih r.1 r.2
    · exact ih () t
    · exact ih none t
variable {g : (z : Z) → V z} {fin : α → T → ℝ≥0∞}
theorem val_signing (b : Bool) (p : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α) (t : T) :
    val (fun x s => fixed g (staged mark no h μ put mv x s)) (worth fin) p (none, some b, t) =
      if b then val (fun x s => fixed g (h x s)) fin (rest p) t else 0 := by
  induction p generalizing t with
  | ret a =>
    refine (val_ret ..).trans ?_
    cases b; exacts [if_neg nofun, (if_pos rfl).trans (val_ret ..).symm]
  | draw q k ih =>
    refine (val_draw ..).trans ((congrArg _ (funext fun c => ih c t)).trans ?_)
    cases b; exacts [avg_const .., (val_draw ..).symm]
  | ask y k ih =>
    rcases y with (x | d) | d
    · rw [val_ask, staged_live (s := (none, some b, t)) (.inl ⟨rfl, rfl⟩), fixed_map, avg_map]
      refine (congrArg _ (funext fun r : R x × T => ih r.1 r.2)).trans ?_
      cases b
      · exact avg_const ..
      · simp only [if_true]; exact (val_ask (fun x s => fixed g (h x s)) fin x (fun r => rest (k r)) t).symm
    · exact (val_ask ..).trans ((avg_pure ..).trans (ih () t))
    · exact (val_ask ..).trans ((avg_pure ..).trans (ih none t))
variable {h' : (x : Q) → T' → Prog Z' V' (R x × T')} {μ' : D₀ → T' → PMF κ} {put' : κ → T' → ρ × T'} {mv' : D → T' → Bool × T'}
  {g' : (z : Z') → V' z} {fin' : α → T' → ℝ≥0∞}
/-- Two games with stages at fixed tables. R₀ relates states before the choice and R₁ before the change, marked calls keep
these relations, both games draw from one law, and from the change on the first game gives no more than the second. P is a
property of programs that each step keeps. -/
theorem staged_at (P : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α → Prop)
    (draws : ∀ β q f, P (.draw (β := β) q f) → ∀ b ∈ q.support, P (f b)) (asks : ∀ y f, P (.ask y f) → ∀ r, P (f r))
    (R₀ R₁ : T → T' → Prop)
    (ora₀ : ∀ x s s' (G G' : _ → ℝ≥0∞), mark x → R₀ s s' → (∀ r t t', R₀ t t' → G (r, t) ≤ G' (r, t')) →
      avg (fixed g (h x s)) G ≤ avg (fixed g' (h' x s')) G')
    (draw : ∀ c s s', R₀ s s' → μ c s = μ' c s' ∧ ∀ k ∈ (μ c s).support, (put k s).1 = (put' k s').1 ∧ R₁ (put k s).2 (put' k s').2)
    (ora₁ : ∀ x s s' (G G' : _ → ℝ≥0∞), mark x → R₁ s s' → (∀ r t t', R₁ t t' → G (r, t) ≤ G' (r, t')) →
      avg (fixed g (h x s)) G ≤ avg (fixed g' (h' x s')) G')
    (change : ∀ d s s' q, P q → R₁ s s' → (mv d s).1 → (mv' d s').1 ∧ val (fun x s => fixed g (h x s)) fin (rest q) (mv d s).2 ≤
      val (fun x s => fixed g' (h' x s)) fin' (rest q) (mv' d s').2) (p) (hp : P p) (t : Option Unit) (s s')
    (r : if t.isSome then R₀ s s' else R₁ s s') :
    val (fun x s => fixed g (staged mark no h μ put mv x s)) (worth fin) p (t, none, s) ≤
      val (fun x s => fixed g' (staged mark no h' μ' put' mv' x s)) (worth fin') p (t, none, s') := by
  induction p generalizing t s s' with
  | ret a => exact (val_ret ..).trans_le (le_of_eq_of_le (if_neg nofun) zero_le)
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b (draws _ _ _ hp b hb) t s s' r
  | ask y k ih =>
    rw [val_ask, val_ask]
    rcases y with (x | d) | c
    · by_cases hx : mark x
      · rw [staged_live (.inr hx), staged_live (.inr hx), fixed_map, fixed_map, avg_map, avg_map]
        cases t
        · exact ora₁ x s s' _ _ hx r fun y u u' w => ih y (asks _ _ hp _) none u u' w
        · exact ora₀ x s s' _ _ hx r fun y u u' w => ih y (asks _ _ hp _) (some ()) u u' w
      · rw [staged_refused (by simpa using hx), staged_refused (by simpa using hx)]
        refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
        exact ih _ (asks _ _ hp _) t s s' r
    · cases t
      swap
      · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
        exact ih () (asks _ _ hp _) _ s s' r
      rw [staged_change, staged_change]
      refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      refine (val_signing ..).trans_le (le_of_le_of_eq ?_ (val_signing ..).symm)
      by_cases a : (mv d s).1
      · have := change d s s' _ (asks _ _ hp ()) r a
        rw [if_pos a, if_pos this.1]; exact this.2
      · rw [if_neg a]; exact zero_le
    · cases t
      · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
        exact ih none (asks _ _ hp _) none s s' r
      obtain ⟨e, u⟩ := draw c s s' r
      rw [staged_choice, staged_choice, fixed_map, fixed_map, avg_map, avg_map, fixed_drawn, fixed_drawn, ← e]
      refine avg_le_avg fun k hk => ?_
      have := ih (some (put k s).1) (asks _ _ hp _) none _ _ (u k hk).2
      simp only [Function.comp]
      rw [← (u k hk).1]; exact this
/-- The same for all programs, from the start. -/
theorem staged_le (R₀ R₁ : T → T' → Prop)
    (ora₀ : ∀ x s s' (G G' : _ → ℝ≥0∞), mark x → R₀ s s' → (∀ r t t', R₀ t t' → G (r, t) ≤ G' (r, t')) →
      avg (fixed g (h x s)) G ≤ avg (fixed g' (h' x s')) G')
    (draw : ∀ c s s', R₀ s s' → μ c s = μ' c s' ∧ ∀ k ∈ (μ c s).support, (put k s).1 = (put' k s').1 ∧ R₁ (put k s).2 (put' k s').2)
    (ora₁ : ∀ x s s' (G G' : _ → ℝ≥0∞), mark x → R₁ s s' → (∀ r t t', R₁ t t' → G (r, t) ≤ G' (r, t')) →
      avg (fixed g (h x s)) G ≤ avg (fixed g' (h' x s')) G')
    (change : ∀ d s s' q, R₁ s s' → (mv d s).1 → (mv' d s').1 ∧ val (fun x s => fixed g (h x s)) fin q (mv d s).2 ≤
      val (fun x s => fixed g' (h' x s)) fin' q (mv' d s').2) (p s s') (r : R₀ s s') :
    val (fun x s => fixed g (staged mark no h μ put mv x s)) (worth fin) p (some (), none, s) ≤
      val (fun x s => fixed g' (staged mark no h' μ' put' mv' x s)) (worth fin') p (some (), none, s') :=
  staged_at (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) R₀ R₁ ora₀ draw ora₁
    (fun d s s' _ _ => change d s s' _) p trivial _ s s' r
end

/-! ## The layer playing -/
namespace Dealt
variable {Aux Mark O D N α β Q σ Z : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} (K : Dealt S D) (o : Origin)
  (C : Finset Party) {R : Q → Type} {V : Z → Type}
/-- The keys, the state of the game with a side state, and the record. -/
abbrev Held (S : Scheme (terms Aux Mark) O RO) (σ N : Type) := (Keys × Config S × σ) × List N
/-- The host with the keys and the record. -/
def kept {Z : Type} {V : Z → Type} (host : (x : Move S) → Config S × σ → Prog Z V (x.Reply × Config S × σ)) (note : Noting S N)
    (x : Move S) (s : Held S σ N) : Prog Z V (x.Reply × Held S σ N) :=
  (fun r => (r.1, (s.1.1, r.2), note s.1.1 s.1.2.1 x r.1 ++ s.2)) <$> host x s.1.2
def law (c : o.Choice) (s : Held S σ N) : PMF Keys := o.draw c s.1.1
def put (κ : Keys) (s : Held S σ N) : Halves × Held S σ N := (bodies κ, (κ, K.filled (bodies κ) s.1.2.1, s.1.2.2), s.2)
def moved (turn : Config S → σ → σ) (d : D) (s : Held S σ N) : Bool × Held S σ N :=
  let κ := (K.base d).moved s.1.1; let g := K.changed d s.1.1 s.1.2.1; (decide (Short κ), (κ, g, turn g s.1.2.2), s.2)
/-- The three stages around the host. -/
abbrev hosted {Z : Type} {V : Z → Type} (host : (x : Move S) → Config S × σ → Prog Z V (x.Reply × Config S × σ)) (note : Noting S N)
    (turn : Config S → σ → σ) := staged Move.isOracle K.refusal (kept host note) (law o) K.put (K.moved turn)
/-- The first step. -/
def begun {Z : Type} {V : Z → Type} (ora : (z : O) → Prog Z V (RO z)) (u : σ) : Prog Z V (View S × Staged (Held S σ N)) :=
  (fun y => (K.hide y.1, some (), none, (y.2.1, y.2.2, u), [])) <$> (K.opening C).via ora
variable (ν : (z : Z) → PMF (V z)) (ora : (z : O) → Prog (Q ⊕ Z) (Two R V) (RO z)) (u : σ)
  (host : (x : Move S) → Config S × σ → Prog (Q ⊕ Z) (Two R V) (x.Reply × Config S × σ)) (note : Noting S N)
  (last : α → List N → Config S × σ → Prog (Q ⊕ Z) (Two R V) β) (lost : β) (turn : Config S → σ → σ)
theorem playing_eq : K.playing o C ν ora u host note last lost turn = ⟨Staged (Held S σ N), Z, V, ν, fun _ => K.begun C ora u,
    K.hosted o host note turn, ended lost fun a s => last a s.2 s.1.2⟩ := by
  unfold playing
  dsimp only [IdealKeygen.drawn]
  congr 1
  · funext i; exact (mm ..).trans ((mm ..).trans (mm ..))
  funext x ⟨t, b, s⟩
  rcases x with (x | d) | c
  · have e : (K.keeping C ν ora u host note last).host x s = kept host note x s := mm ..
    by_cases hx : x.isOracle
    · exact (if_pos (.inr hx)).trans ((congrArg _ ((if_pos (.inr hx)).trans (congrArg _ e))).trans
        ((mm ..).trans (if_pos (.inr hx)).symm))
    cases t
    swap; · exact (if_neg (by simpa [onBelow] using hx)).trans (if_neg (by simpa using hx)).symm
    cases b
    · exact (if_pos (.inl rfl)).trans ((congrArg _ (if_neg (by simpa using hx))).trans (if_neg (by simpa using hx)).symm)
    · refine (if_pos (.inl rfl)).trans ((congrArg _ ((Tamper.host_live _ _ _ _ _ x _ (.inl rfl)).trans (congrArg _ e))).trans ((mm ..).trans (Eq.symm ?_)))
      exact staged_live (h := kept host note) (s := (none, some _, s)) (.inl ⟨rfl, rfl⟩)
  · cases t <;> cases b <;> rfl
  · cases t <;> rfl
theorem playing_twice : K.playing o C ν ora u host note last lost turn = IdealKeygen.twice (K.keeping C ν ora u host note last)
    Move.isOracle K.early lost (K.moved turn) (fun i => (fun y => (K.hide y.1, (), y.2)) <$> (K.keeping C ν ora u host note last).first i)
    (fun c _ s => law o c s) K.put := by
  unfold playing
  exact congrArg (IdealKeygen.drawn _ _ _ · _) (funext fun i => Eq.symm (by exact mm ..))
/-- A game with stages on oracles alone, as one run. -/
theorem chance_playing (ora : (z : O) → Prog Z V (RO z)) (host : (x : Move S) → Config S × σ → Prog Z V (x.Reply × Config S × σ))
    (last : α → List N → Config S × σ → Prog Z V Bool) (A : Player o S D α) :
    Game.chance (K.playing o C ν (fun z => lower (ora z)) u (fun x s => lower (host x s)) note (fun a l s => lower (last a l s)) false turn) A =
      (lazy ν (play (K.begun C ora u) (K.hosted o host note turn) (ended false fun a s => last a s.2 s.1.2) A) (fun _ => none) true).toReal := by
  rw [playing_eq, ← chance_on]
  refine congrArg (Game.chance · A) ?_
  unfold Game.on
  congr 1
  · funext i
    exact Eq.symm ((Hop.via_map ..).trans (congrArg _ (Proof.Sign.Table.via_via ..)))
  · funext x s
    refine Eq.symm ((staged_via ..).trans (congrArg (staged _ _ · _ _ _ x s) (funext fun x => funext fun s => Hop.via_map ..)))
  · funext a s; exact (ended_via ..).symm
end Dealt
end Graupel.Turns.Keys
