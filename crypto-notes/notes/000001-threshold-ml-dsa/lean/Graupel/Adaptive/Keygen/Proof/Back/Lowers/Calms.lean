import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Plan
import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Spares
/-! # After the change, a fall that is served shows the given share plus the named one -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Calm
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Falls.Wide
open Common (Nothing Layer)
open Graupel.Adaptive.After (Staged)

/-! ## One call through a layer -/
section
variable {I I' Q Q' D C α α' β γ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
/-- The host that code of a layer sees through widen. -/
def seen (G : Floor (Staged R' D C) α') (ν : (z : Z) → PMF (V z)) (y : Q' ⊕ Z) (u : Tab V × G.σ) : PMF (Two R' V y × Tab V × G.σ) :=
  lawWith (G.side ν) (After.widen y) u
variable {G : Floor (Staged R' D C) α'}
theorem seen_left {x : Q'} {u r} (m : r ∈ (seen G ν (.inl x) u).support) : (r.1, r.2.2) ∈ (G.law (.inl (.inl x)) u.2).support := by
  rw [seen, After.widen, lawWith_call] at m
  obtain ⟨a, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨b, m₂, rfl⟩ := mem_lawWith_map.1 m₁
  rwa [lawWith_call] at m₂
theorem seen_right {z : Z} {u r} (m : r ∈ (seen G ν (.inr z) u).support) : r.2.2 = u.2 := by
  rw [seen, After.widen, lawWith_call] at m
  obtain ⟨a, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  simp only [keeps] at m₁
  split at m₁
  · rw [mem_lawWith_pure.1 m₁]
  · obtain ⟨b, m₂, rfl⟩ := mem_lawWith_map.1 m₁
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
    rfl
theorem run_widen {p : Prog (Q' ⊕ Z) (Two R' V) β} {f : β → γ} {A O} (h : Run (seen G ν) p A fun b => O (f b)) :
    Run (G.side ν) (f <$> p.via After.widen) A O := Run.map fun u a r m => h u a r (lawWith_via After.widen p u ▸ m)
theorem Run.leaves {μ : Type} {H : (x : Q) → μ → PMF (R x × μ)} {p : Prog Q R β} {A O} {P : β → Prop} (h : Run H p A O) (l : Leaves P p) :
    Run H p A fun b u => P b ∧ O b u := fun u a r m => ⟨lawWith_leaves l u r m, h u a r m⟩
end

variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {x v : Party → RQ} {G : Floor (After.Signing After.ideal) Proof.Sign.Output}
/-! ## The layer toSign -/
/-- The change named v, and C has fallen. -/
def Low (v : Party → RQ) (C : Finset Party) (s : Shown.Stand) : Prop := ∃ b W t k, s = .inr (b, (W, v), t, k) ∧ t.fallen = C
theorem sums_leaves {C s} (l : Low v C s) (y : Sums.Call) {O : y.Reply → Finset Party → Prop}
    (h : ∀ W t k, t.fallen = C → Leaves (fun r => O r.1 r.2.1.fallen) ((showing (E := E) x (After.calling E v W) v).serve E W T y (t, k))) :
    Leaves (fun r => ∃ C', O r.1 C' ∧ Low v C' r.2) (summing E T x (.inl (.inl y)) s) := by
  obtain ⟨b, W, t, k, rfl, e⟩ := l
  exact Shown.leaves_under (Shown.leaves_through _ (Shown.leaves_under (P' := fun r : _ × (Table × (Party → RQ)) × Shown.Kept =>
    r.2.1 = (W, v) ∧ O r.1 r.2.2.1.fallen) (h W t k e) fun _ a => ⟨rfl, a⟩)) fun ⟨_, _, t, k⟩ ⟨e, a⟩ => ⟨_, a, b, W, t, k, e ▸ rfl, rfl⟩
theorem low_call {C} {y : Sums.Call} {O : y.Reply → Finset Party → Prop} {u : Tab Wide.Cell.Ans × (G.bear (toSign E T x)).σ} (l : Low v C u.2.1)
    (h : ∀ W t k, t.fallen = C → Leaves (fun r => O r.1 r.2.1.fallen) ((showing (E := E) x (After.calling E v W) v).serve E W T y (t, k))) :
    ∀ r ∈ (seen (G.bear (toSign E T x)) Wide.Cell.law (.inl y) u).support, ∃ C', O r.1 C' ∧ Low v C' r.2.2.1 := fun r m => by
  obtain ⟨a, m, e⟩ := (PMF.mem_support_map_iff ..).1 (seen_left m)
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact e1 ▸ e2 ▸ lawWith_leaves (sums_leaves l y h) _ a m
theorem low_keeps {C} (y) (u : Tab Wide.Cell.Ans × (G.bear (toSign E T x)).σ) (a : Spares y) (l : Low v C u.2.1) :
    ∀ r ∈ (seen (G.bear (toSign E T x)) Wide.Cell.law y u).support, Low v C r.2.2.1 := fun r m => by
  rcases y with y | z
  · obtain ⟨_, rfl, k⟩ := low_call (O := fun _ C' => C' = C) l (fun W t k e => e ▸ Shown.serve_keeps E W _ T y (by rintro i rfl; exact a) (t, k)) r m
    exact k
  · exact seen_right m ▸ l

/-! ## The layer imitate -/
variable (F T N x G) in
abbrev Middle := (G.bear (toSign E T x)).bear (After.imitate After.ideal F T N)
def memory (u : Tab Nothing × (Middle F T N x G).σ) : Memory E := match u.2.1 with | .inl s => s.2.2.1 | .inr s => s.2.2.1
def Mid (v : Party → RQ) (P : Setting E) (u : Tab Nothing × (Middle F T N x G).σ) : Prop :=
  ∃ b K m s, u.2.1 = .inr (b, (P, K), m, s) ∧ Wide.Good P m ∧ Low v m.book.marked u.2.2.2.1
/-- A mark that passes the rules gives the share w i. -/
def Gives (w : Party → RQ) (P : Setting E) (m : Memory E) : (y : Wide.Call E) → y.Reply → Prop
  | .mark i, r => m.Free i ∧ #m.book.marked + 1 < P.n → r = some (w i)
  | _, _ => True
theorem mid_call {P : Setting E} (n : P.n = T) (y : Wide.Call E) (K m s) : Run (seen (G.bear (toSign E T x)) Wide.Cell.law)
    (((After.picking K P).serve P y (m, s)).via (After.route K)) (fun u => Low v m.book.marked u.2.1) fun a u =>
      (Wide.Step P m a.2.1 ∧ Frame y m a.2.1 ∧ Reached P m a.2.1 y) ∧ Low v a.2.1.book.marked u.2.1 ∧
      Gives (fun i => x i + v i) P m y a.1 := by
  have both {α : Type} {A B : α → Prop} {p : Wide.Below α} (a : Leaves A p) (b : Leaves B p) : Leaves (fun r => A r ∧ B r) p := by
    induction p with
    | ret _ => exact ⟨a, b⟩
    | draw d k ih => exact fun c => ih c (a c) (b c)
    | ask z k ih => exact fun c => ih c (a c) (b c)
  have facts := Shown.leaves_through (After.route K) (both (serve_step P (After.picking K P) y m s)
    (both (serve_frame P (After.picking K P) y m s) (serve_reached P (After.picking K P) y m s)))
  by_cases mark : ∃ i, y = .mark i
  · obtain ⟨i, rfl⟩ := mark
    refine Run.leaves ?_ facts
    by_cases c : m.Free i ∧ #m.book.marked + 1 < P.n
    · rw [Code.serve, if_pos c]
      refine Run.bind (p := call (Sum.inl (Sums.Call.fall i))) (O := fun r u => r = some (x i + v i) ∧ Low v (insert i m.book.marked) u.2.1)
        (Run.call fun u l r q => ?_) fun r => Run.pure ?_
      · obtain ⟨_, ⟨e, rfl⟩, k⟩ := low_call (O := fun r C' => r = some (x i + v i) ∧ C' = insert i m.book.marked) l (fun W t k e => by
          rw [Shown.serve_fall, if_pos ⟨e ▸ c.1.2, e ▸ n ▸ c.2⟩]
          exact Shown.leaves_under (P := fun r : RQ × Sums.Held => r.1 = x i + v i) (Shown.leaves_image fun _ => rfl)
            fun a b => ⟨congrArg some b, e ▸ rfl⟩) r q
        exact ⟨e, k⟩
      · rintro u ⟨rfl, l⟩
        exact ⟨l, fun _ => rfl⟩
    · rw [Code.serve, if_neg c]
      exact Run.pure fun u l => ⟨l, fun d => (c d).elim⟩
  · have no (i) : y ≠ .mark i := fun e => mark ⟨i, e⟩
    exact ((Walks.run (((plain_picking P K).serve P y no m s).via (only_route K)) low_keeps).leaves facts).mono (fun _ => id)
      fun a u ⟨f, _, l⟩ => ⟨f, f.2.1.marked no ▸ l, by cases y <;> first | trivial | exact (no _ rfl).elim⟩
theorem hall {P : Setting E} (n : P.n = T) : Hall P (fun i => x i + v i) (seen (Middle F T N x G) fun e => e.elim) memory (Mid v P) := by
  have one (y : Wide.Call E) (u) (i : Mid v P u) : ∀ r ∈ (seen (Middle F T N x G) (fun e => e.elim) (.inl y) u).support,
      Mid v P r.2 ∧ (Wide.Step P (memory u) (memory r.2) ∧ Frame y (memory u) (memory r.2) ∧ Reached P (memory u) (memory r.2) y) ∧
      Gives (fun i => x i + v i) P (memory u) y r.1 := by
    obtain ⟨t, _, w⟩ := u
    obtain ⟨b, K, m, s, rfl, good, low⟩ := i
    rintro ⟨a, t', s', w'⟩ q
    obtain ⟨⟨⟨a', s''⟩, w''⟩, q', e⟩ := (PMF.mem_support_map_iff ..).1 (seen_left q)
    cases e
    obtain ⟨m', s', rfl, f, l, k⟩ := run_widen (f := fun r : y.Reply × (Setting E × After.Picked) × Memory E × Store E =>
        (r.1, (Sum.inr (b, r.2) : (After.imitate After.ideal F T N).σ)))
      (O := fun (r : y.Reply × (After.imitate After.ideal F T N).σ) (u : Tab Wide.Cell.Ans × (G.bear (toSign E T x)).σ) => ∃ m' s', r.2 = .inr (b, (P, K), m', s') ∧
        (Wide.Step P m m' ∧ Frame y m m' ∧ Reached P m m' y) ∧ Low v m'.book.marked u.2.1 ∧ Gives (fun i => x i + v i) P m y r.1)
      (Run.map ((mid_call n y K m s).mono (fun _ => id) fun a _ h => ⟨a.2.1, a.2.2, rfl, h⟩)) w low _ q'
    exact ⟨⟨b, K, m', s', rfl, good.step f.1, l⟩, f, k⟩
  refine ⟨?_, fun y u i r q => ⟨(one y u i r q).1, (one y u i r q).2.1⟩, fun j u i c r q => (one _ u i r q).2.2 c⟩
  rintro ⟨t, _, w⟩ ⟨b, K, m, s, rfl, good, -⟩
  exact good

/-! ## The layer front -/
/-- The notes of front cover the memory below, and the log names the fallen parties. -/
def Above (v : Party → RQ) (P : Setting E) (g : Falls.Holding F T N) (u : Tab Nothing × (Middle F T N x G).σ) : Prop :=
  (∀ j, (g.state j).secrets.id = j) ∧ ∃ M, (∀ j, j ∈ M ↔ g.log.Corrupt j) ∧
    Rest memory (Mid v P) M (fun j z => ∃ y ∈ g.notes.past j, y.2.2 = z) (fun j B a => (j, B, a) ∈ g.notes.tries) u
/-- A fall that is served shows the share w i. -/
def Shows (w : Party → RQ) : (y : Move (scheme F T N)) → y.Reply → Prop
  | .corrupt i, r => ∀ s ∈ r, s.1.secrets.share = w i
  | _, _ => True
theorem front_call {P : Setting E} (n : P.n = T) (y : Move (scheme F T N)) (g : Falls.Holding F T N) :
    Run (seen (Middle F T N x G) fun e => e.elim) (After.fronting F T N y g) (Above v P g) fun a u =>
      Above v P a.2 u ∧ Shows (fun i => x i + v i) y a.1 := by
  refine Run.each fun u₀ ⟨id, M, fallen, r₀⟩ => ?_
  have h := hall (F := F) (N := N) (x := x) (v := v) (G := G) n
  rcases y with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact Run.map ((rests h (p := Falls.wide (.ora z)) (only_call trivial)).mono (by rintro _ rfl; exact r₀)
      fun _ _ r => ⟨⟨id, M, fallen, r.2⟩, trivial⟩)
  · rw [After.fronting]
    split_ifs
    swap; · exact Run.pure (by rintro _ rfl; exact ⟨⟨id, M, fallen, r₀⟩, trivial⟩)
    have log (o k j) : (g.log.add (.step i run y o k)).Corrupt j ↔ g.log.Corrupt j := by simp [Log.Corrupt, Log.add]
    have ids (s : State E) (e : s.secrets = (g.state i).secrets) (j) : (update g.state i s j).secrets.id = j := by
      by_cases c : j = i
      · subst c; rw [update_self, e, id]
      · rw [update_of_ne c, id]
    refine Run.map ?_
    cases input (g.state i).secrets y with
    | none => exact Run.pure (by rintro _ rfl; exact ⟨⟨ids _ rfl, M, fun j => (fallen j).trans (log ..).symm, r₀⟩, trivial⟩)
    | some z =>
      refine Run.bind (O := fun _ u => u = u₀) (fun u e r q => ?_) fun string => ?_
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 q; exact e
      refine (thin_rests h (M := M) (S := fun j z' => ∃ y ∈ update g.notes.past i ((run, z, string) :: g.notes.past i) j, y.2.2 = z')
        _ _ _ run z string ⟨(run, z, string), by rw [id, update_self]; exact List.mem_cons_self, rfl⟩).mono ?_
        fun o u ⟨a, b, c⟩ => ⟨⟨ids _ a, M, fun j => (fallen j).trans (log ..).symm, b ▸ c⟩, trivial⟩
      rintro _ rfl
      refine r₀.mono (fun j z' ⟨y, a, b⟩ => ⟨y, ?_, b⟩) fun _ _ _ => _root_.id
      by_cases c : j = i
      · subst c; rw [update_self]; exact List.mem_cons_of_mem _ a
      · rwa [update_of_ne c]
  · show Run _ (Falls.fronting F T N (.corrupt i) g) _ _
    rw [Falls.fronting]
    split_ifs with c
    swap; · exact Run.pure (by rintro _ rfl; exact ⟨⟨id, M, fallen, r₀⟩, nofun⟩)
    have room : #M + 1 < P.n := by
      rw [n, show M = univ.filter fun j => g.log.Corrupt j from Finset.ext fun j => by simp [fallen]]; exact c.1
    refine Run.map ((falling_rests h (S := fun j z => ∃ y ∈ g.notes.past j, y.2.2 = z) F g.notes (g.state i).secrets (by rw [id]; exact fun e => c.2 ((fallen i).1 e)) room
      fun _ => _root_.id).mono (by rintro _ rfl; exact r₀) fun o u ⟨a, b⟩ => ⟨⟨id, _, fun j => ?_, b⟩, ?_⟩)
    · rw [id, mem_insert, fallen]; simp [Log.Corrupt, Log.add]
    · rintro _ ⟨⟩; rw [a, id]
  · exact y.elim
end Calm
open Calm Common Common.Threshold Graupel.Falls

theorem calms : Calms := fun E F T N x v G => by
  let Calm (u : (stack F T N x G).σ) : Prop := ∃ (P : Wide.Setting E) (b : Bool) (g : Falls.Holding F T N),
    P.n = T ∧ u.1 = .inr (b, g) ∧ Above v P g u.2
  have move (y : Move (scheme F T N)) (u) (c : Calm u) : ∀ r ∈ ((stack F T N x G).law (.inl (.inl y)) u).support, Calm r.2 ∧
      Shows (fun i => x i + v i) y r.1 := by
    obtain ⟨_, w⟩ := u
    obtain ⟨P, b, g, n, rfl, top⟩ := c
    intro r q
    obtain ⟨⟨⟨a, s⟩, w'⟩, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
    obtain ⟨g', rfl, t, k⟩ := run_widen (f := fun r => (r.1, (Sum.inr (b, r.2) : (After.front After.ideal F T N).σ)))
      (O := fun r u => ∃ g', r.2 = .inr (b, g') ∧ Above v P g' u ∧ Shows (fun i => x i + v i) y r.1)
      ((front_call n y g).mono (fun _ => id) fun a _ h => ⟨a.2, rfl, h⟩) w top _ q'
    exact ⟨⟨P, b, g', n, rfl, t⟩, k⟩
  refine ⟨Calm, fun y u c r q => ?_, fun i u c r q => (move _ u c r q).2, fun t t' t'' g d l C f a b c u few fallen => ?_⟩
  · rcases y with (y | d) | d
    · exact (move y u c r q).1
    all_goals
      obtain ⟨_, w⟩ := u
      obtain ⟨P, b, g, n, rfl, top⟩ := c
      obtain ⟨a, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
      obtain rfl := mem_lawWith_pure.1 q'
      exact ⟨P, b, g, n, rfl, top⟩
  · exact ⟨⟨After.named F g, T, N, t'⟩, true, _, rfl, rfl, fun _ => rfl, C, fallen,
      ⟨⟨true, _, _, _, rfl, (After.good_fresh _ few d).2, true, _, _, _, rfl, rfl⟩, rfl, rfl, nofun, nofun⟩⟩
end Graupel.Adaptive.Keygen.Back
