import Graupel.Turns.Crew.Proof.MasksExit
import Graupel.Turns.Keys.Proof.Box
import Graupel.Turns.Keys.Proof.Stages
/-! # A caller that plays the stages and names the state after the change -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Tamper (Named mm mb bm)
open Graupel.IdealKeygen (Drawn)
open Graupel.Proof.Text (serve_then)
open scoped ENNReal

section
variable {I Q Y Z D D₀ T τ Ω κ ρ α β : Type} {R : Q → Type} {U : Y → Type} {V : Z → Type}
/-- The same calls, to a host that also takes a name. -/
def unnamed (p : Prog Y U β) : Prog (Y ⊕ Ω) (Named U Ω) β := p.via fun y => call (Sum.inl y)
/-- The host h above the host H. -/
def stacked (h : (x : Q) → T → Prog Y U (R x × T)) (H : (y : Y) → τ → Prog Z V (U y × τ)) (x : Q) (v : T × τ) : Prog Z V (R x × T × τ) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (h x v.1).serve H v.2
variable {mark : Q → Bool} {no : (x : Q) → R x} {h : (x : Q) → T → Prog Y U (R x × T)} {μ : D₀ → T → PMF κ} {put : κ → T → ρ × T}
  {mv : D → T → Bool × T} (name : T → Ω) (g : (z : Z) → V z)
theorem val_stacked (H : (y : Y) → τ → Prog Z V (U y × τ)) (l : α → T → Prog Y U Bool) (q t u) :
    val (fun x v => fixed g (stacked h H x v)) (fun a v => fixed g ((l a v.1).serve H v.2 >>= fun r => pure r.1) true) q (t, u) =
      fixed g ((q.serve h t >>= fun r => l r.1 r.2).serve H u >>= fun r => pure r.1) true := by
  rw [serve_then, serve_serve_pair, bm, Proof.Text.then_assoc]
  exact (fixed_run g _ (fun a (v : T × τ) => (l a v.1).serve H v.2 >>= fun r => pure r.1) ..).symm
/-- Two hosts that agree at fixed tables under a map of states give runs that agree. -/
theorem fixed_along {Z' σ : Type} {V' : Z' → Type} (g' : (z : Z') → V' z) {k : (x : Q) → σ → Prog Z V (R x × σ)}
    {k' : (x : Q) → τ → Prog Z' V' (R x × τ)} (φ : σ → τ)
    (e : ∀ x s, fixed g' (k' x (φ s)) = (fixed g (k x s)).map fun r => (r.1, φ r.2)) (p : Prog Q R α) (s : σ) :
    fixed g' (p.serve k' (φ s)) = (fixed g (p.serve k s)).map fun r => (r.1, φ r.2) := by
  induction p generalizing s with
  | ret b => exact (PMF.pure_map (fun r => (r.1, φ r.2)) (b, s)).symm
  | draw q f ih => exact (congrArg q.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x f ih =>
    refine (fixed_bind g' (k' x (φ s)) _).trans (Eq.trans ?_ (congrArg _ (fixed_bind g (k x s) _)).symm)
    rw [e, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem erase_unnamed (p : Prog Y U β) : Tamper.erase (unnamed (Ω := Ω) p) = p :=
  (Proof.Text.via_twice ..).trans (via_self p)
variable (mark no h μ put mv) in
/-- The three stages, with a call that names the state after the change. -/
def naming : (x : (Q ⊕ D) ⊕ D₀) → Staged T → Prog (Y ⊕ Ω) (Named U Ω) (Drawn (Named R D) D₀ ρ x × Staged T)
  | .inl (.inr d), (none, none, t) =>
    (fun _ => ((), none, some (mv d t).1, (mv d t).2)) <$> call (R := Named U Ω) (Sum.inr (name (mv d t).2))
  | x, s => unnamed (staged mark no h μ put mv x s)
theorem calls_naming {c : Y → Bool} (u : ∀ x t, Law.Calls c (h x t) (mark x).toNat) (x s) :
    Law.Calls (onBelow c) (naming mark no h μ put mv name x s) (onBelow (onBelow mark) x).toNat := by
  obtain ⟨a, b, t⟩ := s
  rcases x with (x | d) | k
  · have : Law.Calls c (staged mark no h μ put mv (.inl (.inl x)) (a, b, t)) (mark x).toNat :=
      calls_ite (Law.calls_map.2 (u ..)) trivial
    exact Law.calls_mono (calls_via (k := 1) (c' := onBelow c) (r := fun y => call (R := Named U Ω) (Sum.inl y)) this
      fun _ => calls_call _ (one_mul _).ge) (one_mul _).le
  · cases a <;> cases b <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · cases a <;> first | trivial | exact fun _ _ => trivial
variable {H : (y : Y ⊕ Ω) → τ → Prog Z V (Named U Ω y × τ)} {named : Ω → τ → τ}
theorem serve_unnamed (p : Prog Y U β) (u) : (unnamed p).serve H u = p.serve (fun y => H (.inl y)) u :=
  (serve_via ..).trans (congrArg (p.serve · u) (funext₂ fun _ _ => serve_call ..))
/-- This caller above a host that takes the name is a game with stages. -/
theorem val_naming (e : ∀ ω u, H (.inr ω) u = pure ((), named ω u)) (l : α → T → Prog Y U Bool) (p) (s : Staged T) (u) :
    fixed g ((p.serve (naming mark no h μ put mv name) s >>= fun r => unnamed (ended false l r.1 r.2)).serve H u >>=
      fun r => pure r.1) true =
    val (fun x s => fixed g (staged mark no (stacked h fun y => H (.inl y)) (fun c v => μ c v.1)
        (fun k v => ((put k v.1).1, (put k v.1).2, v.2)) (fun d v => ((mv d v.1).1, (mv d v.1).2, named (name (mv d v.1).2) v.2)) x s))
      (worth fun a v => fixed g ((l a v.1).serve (fun y => H (.inl y)) v.2 >>= fun r => pure r.1) true) p (s.1, s.2.1, s.2.2, u) := by
  rw [serve_then, Proof.Text.then_assoc]
  erw [Crew.Masks.serve_under (h' := staged mark no (stacked h fun y => H (.inl y)) (fun c v => μ c v.1)
    (fun k v => ((put k v.1).1, (put k v.1).2, v.2)) (fun d v => ((mv d v.1).1, (mv d v.1).2, named (name (mv d v.1).2) v.2)))
    (fun r : Staged (T × τ) => ((r.1, r.2.1, r.2.2.1) : Staged T)) (·.2.2.2) (fun x r => ?_) p (s.1, s.2.1, s.2.2, u), bm]
  · refine (fixed_run g _ (fun a (r : Staged (T × τ)) => (unnamed (ended false l a (r.1, r.2.1, r.2.2.1))).serve H r.2.2.2 >>=
      fun r => pure r.1) ..).trans (congrArg (val _ · p _) (funext₂ fun a r => ?_))
    rw [serve_unnamed, ← fixed_ended g (fun a (v : T × τ) => (l a v.1).serve (fun y => H (.inl y)) v.2 >>= fun r => pure r.1)]
    obtain ⟨t, _ | b, v⟩ := r
    · rfl
    · exact congrArg (fixed g · true) ((congrArg (· >>= _) (serve_map ..)).trans ((bm ..).trans (Eq.symm (by exact mb ..))))
  obtain ⟨a, b, t, u⟩ := r
  rcases x with (x | d) | k
  · refine (serve_unnamed ..).trans ?_
    simp only [staged]
    split_ifs
    · refine (serve_map ..).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
    · rfl
  · cases a <;> cases b <;> try rfl
    exact (serve_map ..).trans (congrArg _ ((serve_call ..).trans (e ..)))
  · cases a <;> rfl
end

namespace Dealt
variable {Aux Mark O N Z Z' σ τ : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {V : Z → Type} {V' : Z' → Type}
/-- A simulation between two hosts with one state of the game holds with the keys and the record. -/
theorem kept_below {g : (z : Z) → V z} {g' : (z : Z') → V' z} {h : (x : Move S) → Config S × σ → Prog Z V (x.Reply × Config S × σ)}
    {h' : (x : Move S) → Config S × τ → Prog Z' V' (x.Reply × Config S × τ)} {note : Noting S N}
    {Rel : Config S × σ → Config S × τ → Prop} (same : ∀ c c', Rel c c' → c.1 = c'.1)
    (step : ∀ x c c' (G G' : _ → ℝ≥0∞), Rel c c' → (∀ r d d', Rel d d' → G (r, d) ≤ G' (r, d')) →
      avg (fixed g (h x c)) G ≤ avg (fixed g' (h' x c')) G') (x) (c : Held S σ N) (c' : Held S τ N) (G G' : _ → ℝ≥0∞)
    (rel : c.1.1 = c'.1.1 ∧ Rel c.1.2 c'.1.2 ∧ c.2 = c'.2)
    (le : ∀ r (d : Held S σ N) (d' : Held S τ N), d.1.1 = d'.1.1 ∧ Rel d.1.2 d'.1.2 ∧ d.2 = d'.2 → G (r, d) ≤ G' (r, d')) :
    avg (fixed g (kept h note x c)) G ≤ avg (fixed g' (kept h' note x c')) G' := by
  rw [kept, kept, fixed_map, fixed_map, avg_map, avg_map]
  exact step x _ _ _ _ rel.2.1 fun r d d' u => le _ _ _ ⟨rel.1, u, by rw [same _ _ rel.2.1, rel.1, rel.2.2]⟩
variable {D α Y Ω : Type} {U : Y → Type} (K : Dealt S D) (o : Origin) (C : Finset Party) (g : (z : Z) → V z)
  (ora : (z : O) → Prog Z V (RO z)) (note : Noting S N) (A : Player o S D α)
/-- A game with stages at a fixed table. -/
theorem fixed_playing (u : σ) (host : (x : Move S) → Config S × σ → Prog Z V (x.Reply × Config S × σ)) (turn)
    (last : α → List N → Config S × σ → Prog Z V Bool) :
    fixed g (play (K.begun C ora u) (K.hosted o host note turn) (ended false fun a s => last a s.2 s.1.2) A) true =
      avg (fixed g ((K.opening C).via ora)) fun y => val (fun x s => fixed g (K.hosted o host note turn x s))
        (worth fun a s => fixed g (last a s.2 s.1.2) true) (A (K.hide y.1)) (some (), none, (y.2.1, y.2.2, u), []) :=
  (Crew.Masks.fixed_play ..).trans (congrArg _ (funext fun _ => (fixed_run ..).trans
    (congrArg (val _ · _ _) (funext₂ (fixed_ended g _)))))
variable (ask : (z : O) → Prog Y U (RO z)) (host : (x : Move S) → Config S × Unit → Prog Y U (x.Reply × Config S × Unit))
  (last : α → Held S Unit N → Prog Y U Bool) (name : Held S Unit N → Ω)
/-- The caller that plays the game with stages by ask, host and last, and names the state after the change. -/
def caller : Prog (Y ⊕ Ω) (Named U Ω) Bool := unnamed (K.begun C ask ()) >>= fun y =>
  (A y.1).serve (naming Move.isOracle K.refusal (kept host note) (law o) K.put (K.moved fun _ u => u) name) y.2 >>= fun r =>
    unnamed (ended false last r.1 r.2)
variable {K C ask host last} {P : O → Prop} (only : Crew.Only P (K.opening C))
include only
theorem calls_caller {c : Y → Bool} {n} (free : ∀ {β} {p : Prog Y U β}, Crew.Only (c · = false) p → Law.Calls c p 0)
    (first : ∀ z, P z → Crew.Only (c · = false) (ask z)) (step : ∀ x s, Law.Calls c (host x s) x.isOracle.toNat)
    (fin : ∀ a s, Crew.Only (c · = false) (last a s)) (calls : ∀ x, Law.Calls (isOracle o) (A x) n) :
    Law.Calls (onBelow c) (K.caller o C note A ask host last name) n := by
  have up {β} {p : Prog Y U β} (u : Crew.Only (c · = false) p) : Law.Calls (onBelow c) (unnamed (Ω := Ω) p) 0 :=
    calls_via (k := 1) (free u) fun _ => calls_call _ (one_mul _).ge
  refine calls_le (up (only.via first).map) (fun y => calls_le (Out.Mu.calls_serveBy
    (calls_naming (h := kept host note) name fun x t => Law.calls_map.2 (step x _)) (calls _) _) (fun r => up ?_) le_rfl) (Nat.zero_add _).le
  obtain ⟨a, t, _ | b, s⟩ := r
  exacts [trivial, (fin ..).map]
/-- The caller above a host that takes the name, at a fixed table. -/
theorem fixed_caller {H : (y : Y ⊕ Ω) → τ → Prog Z V (Named U Ω y × τ)} {named : Ω → τ → τ}
    (e : ∀ ω u, H (.inr ω) u = pure ((), named ω u)) (u : τ)
    (first : ∀ z, P z → fixed g ((ask z).serve (fun y => H (.inl y)) u) = (fixed g (ora z)).map (·, u)) :
    fixed g ((K.caller o C note A ask host last name).serve H u >>= fun r => pure r.1) true =
      avg (fixed g ((K.opening C).via ora)) fun y => val (fun x s => fixed g (staged Move.isOracle K.refusal
        (stacked (kept host note) fun y => H (.inl y)) (fun c v => law o c v.1) (fun k v => ((K.put k v.1).1, (K.put k v.1).2, v.2))
        (fun d v => let t := K.moved (fun _ u => u) d v.1; (t.1, t.2, named (name t.2) v.2)) x s))
        (worth fun a v => fixed g ((last a v.1).serve (fun y => H (.inl y)) v.2 >>= fun r => pure r.1) true) (A (K.hide y.1))
        (some (), none, ((y.2.1, y.2.2, ()), []), u) := by
  rw [caller, serve_then, Proof.Text.then_assoc, fixed_bind, bind_true, serve_unnamed, begun, serve_map, fixed_map, avg_map, serve_via,
    Crew.Masks.fixed_still g first only, avg_map]
  exact congrArg _ (funext fun y => val_naming name g e ..)
end Dealt
end Graupel.Turns.Keys
