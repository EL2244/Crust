import Common.Tools.Law
import MoulinHelped.Adaptive.Proof.MoreForm
/-! # All draws first, and the two simulators after the fall -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}

/-- Draws for all numbers from draws for the first ones. -/
def spread (v : Fin G.maxRuns → Coins G) (k : ℕ) : Coins G := if h : k < G.maxRuns then v ⟨k, h⟩ else ⟨0, 0, 0, 0, 0, 0, 0⟩
/-- The state in the form of the plan. -/
def shape (z : Post G × List KeyState) : SimStand G × Bool := ((z.1.1.1, z.1.1.2, z.2), z.1.2.1)

/-- The simulator's answers with a given source of streams. -/
def toldBy (tb : Tabler G) (P : Finset (Party G)) : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)
  | .move x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> moveBy tb (z.1.fallen ∪ P) x z.1 z.2
  | .fall j, z => Sim.answer P (.fall j) z
theorem told_eq (x : Act G) (y : Stand G × Notes G) : told ω P x y = toldBy (givenAt ω ∅ ∅).table P x y := by cases x <;> rfl
theorem answer_eq (x : Act G) (y : Stand G × Notes G) : Sim.answer P x y = toldBy (Sim.modeAt ∅ ∅).table P x y := by cases x <;> rfl
/-- No party rises again, and d sessions are new. -/
def Grew (d : ℕ) (y y' : Stand G × Notes G) : Prop :=
  y.1.fallen ⊆ y'.1.fallen ∧ y'.1.w.tables.length = y.1.w.tables.length + d ∧ y'.2.coins.length = y.2.coins.length + d ∧
    y.1.opened <+: y'.1.opened
theorem grew_patchAt (y : Stand G × Notes G) (no : ℕ) : Grew 0 y (Stand.patchAt D j y no) := by
  unfold Stand.patchAt
  have e (o : Option (Stand G × Notes G)) (h : ∀ y', o = some y' → Grew 0 y y') : Grew 0 y (o.getD y) := by
    cases o; exacts [⟨subset_rfl, rfl, rfl, List.prefix_rfl⟩, h _ rfl]
  refine e _ fun y' hy => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hy
  exact ⟨subset_rfl, by simp [World.rewrite], by simp, List.prefix_rfl⟩
theorem grew_patches (m : List ℕ) (y : Stand G × Notes G) : Grew 0 y (m.foldl (Stand.patchAt D j) y) := by
  induction m generalizing y with
  | nil => exact ⟨subset_rfl, rfl, rfl, List.prefix_rfl⟩
  | cons no m ih =>
    have a := grew_patchAt (D := D) (j := j) y no; have b := ih (Stand.patchAt D j y no)
    exact ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, a.2.2.2.trans b.2.2.2⟩
theorem told_form (P : Finset (Party G)) (x : Act G) (y : Stand G × Notes G) :
    (∃ p, (∀ tb, toldBy tb P x y = p) ∧ NoDraw p ∧ Leaves (fun r => Grew 0 y r.2) p) ∨
    ∃ rest : Coins G → OverIdeal (x.Reply × Stand G × Notes G), (∀ ω, told ω P x y = rest (ω y.2.coins.length)) ∧
      Sim.answer P x y = sample (coinLaw G) >>= rest ∧ ∀ c, NoDraw (rest c) ∧ Leaves (fun r => Grew 1 y r.2) (rest c) := by
  have up {z' : Stand G} (e : z'.falls = y.1.falls) : y.1.fallen ⊆ z'.fallen := by rw [Stand.fallen, Stand.fallen, e]
  cases x with
  | fall i =>
    refine .inl ⟨Sim.answer P (.fall i) y, fun _ => rfl, ?_⟩
    have out {y' : Stand G × Notes G} (h : Grew 0 y y') : Grew 0 y (y'.1.without i, y'.2) :=
      ⟨h.1.trans (by rw [Stand.fallen_without]; exact subset_insert _ _), h.2.1, h.2.2⟩
    simp only [Sim.answer]
    split_ifs
    · exact ⟨trivial, out ⟨subset_rfl, rfl, rfl, List.prefix_rfl⟩⟩
    · have a := grew_patches (D := y.1.fallen ∪ P) (j := i) (List.range y.1.w.committed.length) y
      generalize (List.range y.1.w.committed.length).foldl (Stand.patchAt (y.1.fallen ∪ P) i) y = y' at a
      have c := calm_patchRounds (D := y.1.fallen ∪ P) (j := i) (List.range y'.1.links.length) y'.1 y'.2
      refine ⟨Hop.noDraw_map _ c.1, leaves_map c.2 fun r ⟨⟨L, e⟩, t⟩ => out ?_⟩
      rw [Grew, e, t.1]; exact a
    · exact ⟨trivial, subset_rfl, rfl, rfl, List.prefix_rfl⟩
  | move x =>
    rcases move_form (D := y.1.fallen ∪ P) x y.1 with ⟨p, e, h⟩ | ⟨rest, e, h⟩
    · exact .inl ⟨(fun r => (r.1.1, r.1.2, r.2)) <$> p y.2, fun tb => by rw [toldBy, e], Hop.noDraw_map _ (h _).1,
        leaves_map (h _).2 fun r t => ⟨up t.1.1, t.1.2.1, t.2.1, t.1.2.2.1⟩⟩
    · refine .inr ⟨fun c => (fun r => (r.1.1, r.1.2, r.2)) <$> rest c.T y.1.s { y.2 with coins := y.2.coins ++ [c] }, fun ω => ?_, ?_, fun c =>
        ⟨Hop.noDraw_map _ (h _ _).1, leaves_map (h _ _).2 fun r t => ⟨up t.1.1, t.1.2.1, by rw [t.2.1]; simp, t.1.2.2.1⟩⟩⟩
      · rw [told_eq, toldBy, e]; rfl
      · rw [answer_eq, toldBy, e]; rfl
theorem told_calm (x : Act G) (y : Stand G × Notes G) : NoDraw (told ω P x y) ∧ Leaves (fun r => ∃ d, Grew d y r.2) (told ω P x y) := by
  rcases told_form P x y with ⟨p, e, h⟩ | ⟨rest, e, -, h⟩
  · rw [told_eq, e]; exact ⟨h.1, leaves_mono h.2 fun _ t => ⟨_, t⟩⟩
  · rw [e]; exact ⟨(h _).1, leaves_mono (h _).2 fun _ t => ⟨_, t⟩⟩
theorem told_congr (x : Act G) (y : Stand G × Notes G) (same : ω' y.2.coins.length = ω y.2.coins.length) : told ω' P x y = told ω P x y := by
  rcases told_form P x y with ⟨p, e, -⟩ | ⟨rest, e, -⟩
  · rw [told_eq, told_eq, e, e]
  · rw [e, e, same]
theorem machine_noDraw (x : Act G) (z : Post G) : NoDraw (machine ω P x z) := Hop.noDraw_map _ (told_calm x z.1).1

theorem avg_on {β : Type} {p : PMF β} {Φ Ψ : β → ℝ≥0∞} (h : ∀ a ∈ p.support, Φ a = Ψ a) : avg p Φ = avg p Ψ :=
  le_antisymm (Hop.avg_le_avg fun a m => (h a m).le) (Hop.avg_le_avg fun a m => (h a m).ge)
/-- The state after an answer. -/
abbrev answered {x : Act G} (u : Post G × List KeyState) (r : (x.Reply × Stand G × Notes G) × List KeyState) :
    Post G × List KeyState :=
  ((r.1.2, u.1.2.1 || decide (u.1.1.1.Spoils r.1.2.1), u.1.2.2.next u.1.1.1 x r.1.2.1), r.2)
theorem avg_beside (x : Act G) (u : Post G × List KeyState) (Φ) : avg (beside (box G g) (machine ω P) x u) Φ =
    avg (lawWith (box G g) (told ω P x u.1.1) u.2) fun r => Φ (r.1.1, answered u r) := by
  rw [beside, machine, lawWith_map, PMF.map_comp, Hop.avg_map]; rfl
theorem avg_flagged (x : Act G) (u : Post G × List KeyState) (Φ) : avg (flagged (simHost g P) x (shape u)) Φ =
    avg (lawWith (box G g) (Sim.answer P x u.1.1) u.2) fun r => Φ (r.1.1, shape (answered u r)) := by
  rw [flagged, simHost, boxed, onBox_eq, PMF.map_comp, Hop.avg_map]; rfl
theorem val_same {α : Type} {P' : Finset (Party G)} (K : Finset (Party G) → Prop) (mono : ∀ F F', K F → F ⊆ F' → K F')
    (eq : ∀ ω x (y : Stand G × Notes G), K y.1.fallen → told ω P' x y = told ω P x y)
    (fin : α → Post G × List KeyState → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) :
    ∀ u, K u.1.1.1.fallen → (∀ k, u.1.1.2.coins.length ≤ k → ω' k = ω k) →
      Hop.val (beside (box G g) (machine ω P)) fin A u = Hop.val (beside (box G g) (machine ω' P')) fin A u := by
  induction A with
  | ret a => intro u _ _; rw [Hop.val_ret, Hop.val_ret]
  | draw q k ih => intro u hK same; rw [Hop.val_draw, Hop.val_draw]; exact avg_on fun b _ => ih b u hK same
  | ask x k ih =>
    intro u hK same
    rw [Hop.val_ask, Hop.val_ask, avg_beside, avg_beside, eq _ _ _ hK, told_congr x _ (same _ le_rfl)]
    refine avg_on fun r m => ?_
    obtain ⟨d, t⟩ := lawWith_leaves (told_calm x u.1.1).2 _ r m
    exact ih _ _ (mono _ _ hK t.1) fun k hk => same k ((Nat.le_add_right _ d).trans (t.2.2.1.ge.trans hk))
/-- Once j and all parties of P have fallen the two simulators are one, and it reads no draw of an earlier session from ω. -/
theorem after_fall {α : Type} (fin : α → Post G × List KeyState → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) (b : Bool × Who G)
    (all : insert j P ⊆ z.fallen) (same : ∀ k, n.coins.length ≤ k → ω' k = ω k) :
    Hop.val (beside (box G g) (machine ω (insert j P))) fin A (((z, n), b), l) = Hop.val (beside (box G g) (machine ω' P)) fin A (((z, n), b), l) := by
  refine val_same (insert j P ⊆ ·) (fun _ _ => Subset.trans) (fun ω x y h => ?_) fin A _ all same
  have e : y.1.fallen ∪ P = y.1.fallen ∪ insert j P := by
    rw [union_eq_left.2 h, union_eq_left.2 ((subset_insert _ _).trans h)]
  cases x with
  | move x => rw [told, told, e]
  | fall i =>
    simp only [told, Sim.answer]
    by_cases may : y.1.May i
    · rw [if_pos may, if_pos may, if_neg fun m => may.1 (h m), if_neg fun m => may.1 (h (mem_insert_of_mem m)), e]
    · rw [if_neg may, if_neg may]

theorem early_from {α : Type} (P : Finset (Party G)) (fin : α → SimStand G × Bool → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) :
    ∀ u : Post G × List KeyState, u.1.1.1.Tidy → u.1.1.2.coins.length = u.1.1.1.w.tables.length →
    Hop.val (flagged (simHost g P)) fin A (shape u) = avg (each G.maxRuns fun _ => coinLaw G) fun v =>
      Hop.val (beside (box G g) (machine (spread v) P)) (fun a z => fin a (shape z)) A u := by
  induction A with
  | ret a => intro u _ _; simp only [Hop.val_ret]; exact (Hop.avg_const _ _).symm
  | draw q k ih =>
    intro u h e
    simp only [Hop.val_draw]
    exact (avg_on fun b _ => ih b u h e).trans (mean_comm ..)
  | ask x k ih =>
    intro u h e
    have tidy (r) (m : r ∈ (lawWith (box G g) (Sim.answer P x u.1.1) u.2).support) : r.1.2.1.Tidy :=
      simHost_tidy g x (C := P) (z := (shape u).1) h (r.1.1, r.1.2.1, r.1.2.2, r.2) (by
        rw [simHost, boxed, onBox_eq, PMF.mem_support_map_iff]; exact ⟨r, m, rfl⟩)
    simp only [Hop.val_ask, avg_flagged, avg_beside]
    rcases told_form P x u.1.1 with ⟨p, same, -, grew⟩ | ⟨rest, given, drawn, grew⟩
    · simp only [told_eq, same]
      rw [answer_eq, same] at tidy ⊢
      refine (avg_on fun r m => ih _ _ (tidy r m) ?_).trans (mean_comm ..)
      have t := lawWith_leaves grew _ r m
      exact t.2.2.1.trans (e ▸ t.2.1.symm)
    · simp only [given]
      rw [drawn] at tidy ⊢
      have tidy' (c) (hc : c ∈ (coinLaw G).support) (r) (m : r ∈ (lawWith (box G g) (rest c) u.2).support) : r.1.2.1.Tidy :=
        tidy r (by rw [lawWith_sample_seq, PMF.mem_support_bind_iff]; exact ⟨c, hc, m⟩)
      have lt : u.1.1.2.coins.length < G.maxRuns := by
        obtain ⟨c, hc⟩ := (coinLaw G).support_nonempty
        obtain ⟨r, m⟩ := (lawWith (box G g) (rest c) u.2).support_nonempty
        have t := lawWith_leaves (grew c).2 _ r m
        have := (tidy' c hc r m).tidy
        have a := (@World.TidyF.count G (Bad.of _) _ _ this).2.trans (List.countP_le_length.trans (@World.TidyF.count G (Bad.of _) _ _ this).1)
        have b := t.2.1
        omega
      rw [lawWith_sample_seq, avg_bind, avg_eq_mean (each _ _), mean_each_update _ ⟨_, lt⟩]
      refine avg_on fun c hc => ?_
      have here (v : Fin G.maxRuns → Coins G) : spread (update v ⟨_, lt⟩ c) u.1.1.2.coins.length = c := by
        rw [spread, dif_pos lt, update_self]
      simp only [here]
      refine (avg_on fun r m => ?_).trans (mean_comm ..)
      have t := lawWith_leaves (grew c).2 _ r m
      refine (ih _ _ (tidy' c hc r m) (t.2.2.1.trans (e ▸ t.2.1.symm))).trans (avg_on fun v _ => ?_)
      refine val_same (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl) _ _ _ trivial fun k hk => ?_
      have := t.2.2.1
      unfold spread
      split_ifs with hk'
      · exact update_of_ne (fun q => by have := congrArg Fin.val q; dsimp only at this hk; omega) _ _
      · rfl
theorem early {α : Type} (_fit : G.Fit) (P : Finset (Party G)) (fin : α → SimStand G × Bool → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) :
    Hop.val (flagged (simHost g P)) fin A (SimStand.init, false) = avg (each G.maxRuns fun _ => coinLaw G) fun v =>
      Hop.val (beside (box G g) (machine (spread v) P)) (fun a z => fin a (shape z)) A start :=
  early_from P fin A start Stand.tidy_init rfl
end MoulinHelped.Adaptive.More
