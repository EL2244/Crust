import Ogive.Proof.Three.RowsNext
/-! # Tables are uniform until the last honest party sends -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Function Common Common.Hop Three.Front
open Finset hiding image
namespace RowsStep
variable {Γ : Setting} {g : Table Γ}

theorem leaves_eval {Z α : Type} {V : Z → Type} {Q : α → Prop} (G : (z : Z) → V z) {p : Prog Z V α} (h : Leaves Q p) : Q (Hop.eval G p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
/-- The books are tidy, and the laws of the cells fit them. -/
def Holds (g : Table Γ) (s : All Γ) (μ : (z : Dug) → PMF (Dug.Ans Γ z)) : Prop := s.2.2.2.1.Fine ∧ Tidy tabled s.2.2.1 s.2.2.2.1 ∧ Post g s μ
theorem host_law (G : Table Γ) (v : Way) (x : Op Γ) (s : All Γ) : fixed G (host v x s) =
    (onG v.mode s.1.2 G s.2.2.2.2 (answer v s.1 s.2.1 x s.2.2.1 s.2.2.2.1)).map fun y => (y.1.1, s.1, s.2.1, y.1.2.1, y.1.2.2, y.2) := by rw [host_eq, fixed_map]; rfl
variable {a : Rho × Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {w : Written Γ} {μ : (z : Dug) → PMF (Dug.Ans Γ z)}
theorem host_score (G : Table Γ) {v : Way} (m : v.mode = .late) (n : v.named = false) {i d₁ rq k l P} (f : e.Fine) (al : Allowed β e v.level (.score i d₁ rq))
    (hk : β.key = some k) (h : β.at i d₁ = some (l, P)) : fixed G (host v (.score i d₁ rq) (a, x₀, β, e, w)) =
    if SameStage e i d₁ (digOf (seen .late a.2 G w) (seenPub G w) a.2 β e i P k.2 d₁ l rq) then
      (tablesLaw (seen .late a.2 G w) a.2 β e i P l.pid k.1 x₀ d₁ (digOf (seen .late a.2 G w) (seenPub G w) a.2 β e i P k.2 d₁ l rq) v.tables).map fun T =>
        let y := ending (seen .late a.2 G w) a.2 β e i P k.1 x₀ d₁ l rq (digOf (seen .late a.2 G w) (seenPub G w) a.2 β e i P k.2 d₁ l rq) T
        (y.1, a, x₀, y.2.1, y.2.2, w)
    else .pure (([], 0), a, x₀, β, { e with odd := True }, w) := by
  rw [host_law, answer_fine _ _ _ _ _ f, if_pos al, m]
  simp only [step, hk, h, onG_score _ _ n]
  split_ifs
  exacts [PMF.map_comp .., PMF.pure_map ..]
theorem step_other (td : Tidies) (st : Settles) {x : Op Γ} (hx : ¬ isScore x) {s : All Γ} (h : Holds g s μ) :
    ∀ y ∈ (fixed g (host tabled x s)).support, ¬ y.2.2.2.2.1.Fine ∨ Holds g y.2 μ := fun y hy => by
  by_cases f : y.2.2.2.2.1.Fine
  swap; · exact .inl f
  have k := leaves_fixed g (keeps_host st (by decide) x h.2.1) y hy
  have t := leaves_fixed g (tidy_host td (by decide) x h.2.1) y hy f
  rw [host_law] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨-, al, nx⟩ := leaves_onG _ _ _ _ (lv_answer tabled s.1 s.2.1 x s.2.2.1 s.2.2.2.1) z hz f
  have same {b f' T} := shown_iff (g := g) h.2.1 k (grows h.2.1 (al.1 (by decide)) nx f) (next_same nx hx f).1 (next_same nx hx f).2 (b := b) (f := f') (T := T)
  exact .inr ⟨f, t, fun b => by simp only [same]; exact h.2.2 b⟩
theorem rows_fixed (td : Tidies) (st : Settles) (B : Caller Γ) (a x₀) :
    lazy (evenly Γ) ((after keyed B a x₀).via (route g)) (fun _ => none) true ≤ fixed g (after tabled B a x₀) true := by
  have (z : Dug) : Countable (Dug.Ans Γ z) := by rcases z with z | z; exacts [z.elim, inferInstanceAs (Countable (Bundle Γ))]
  rw [after, after, Common.via_bind, Common.via_serve, fixed_run]
  refine peek_le (fun x s => (host keyed x s).via (route g)) (fun o s => (final keyed o s).via (route g)) _ _ (fun s => ¬ s.2.2.2.1.Fine) (Holds g)
    (fun x s d => ⟨junk x, by rw [host_dead _ _ d]; rfl⟩) (fun o s d => by rw [final_lost _ _ ((lost_iff (by decide) s).2 d)]; rfl)
    (fun o s μ _ G => by rw [fixed_route, (final_off o s).fixed_congr fun _ => mixed_off g _]; rfl) (fun x s μ h => ?_) _ _ _
    (.inr ⟨⟨id, id⟩, (td Γ tabled).1, fun b => ⟨steady_unif _, fun _ _ f T ⟨_, _, _, _, _, _, _, _, k, _⟩ => nomatch k⟩⟩)
  by_cases hx : isScore x
  swap
  · exact .inl ⟨_, fun G => by rw [fixed_route, (host_off x s hx).fixed_congr fun _ => mixed_off g _, host_same x s hx], rfl, step_other td st hx h⟩
  obtain ⟨i, d₁, rq, rfl⟩ : ∃ i d₁ rq, x = .score i d₁ rq := by cases x <;> first | exact hx.elim | exact ⟨_, _, _, rfl⟩
  obtain ⟨a, x₀, β, e, w⟩ := s
  obtain ⟨f, t, post⟩ := h
  have still {y} (fl : ∀ v : Way, v.level = 2 → host v (.score i d₁ rq) (a, x₀, β, e, w) = pure y) (ok : ¬ y.2.2.2.2.1.Fine ∨ Holds g y.2 μ) :
      ∃ D, (∀ G, fixed G ((host keyed (.score i d₁ rq) (a, x₀, β, e, w)).via (route g)) = D) ∧ fixed g (host tabled (.score i d₁ rq) (a, x₀, β, e, w)) = D ∧
        ∀ y ∈ D.support, ¬ y.2.2.2.2.1.Fine ∨ Holds g y.2 μ :=
    ⟨.pure y, fun G => by rw [fl keyed rfl]; rfl, by rw [fl tabled rfl]; rfl, fun _ m => (PMF.mem_support_pure_iff _ _).1 m ▸ ok⟩
  by_cases al : Allowed β e 2 (.score i d₁ rq)
  swap
  · exact .inl (still (y := (junk _, a, x₀, β, { e with lost := True }, w)) (fun v l => by rw [host, answer_fine _ _ _ _ _ f, l, if_neg al]; rfl) (.inl fun c => c.2 trivial))
  obtain ⟨l, hl, -, -, room, -⟩ := al.1 (by decide)
  obtain ⟨P₀, m, -, -, -, -, -, len, -⟩ := t.lists.lists i d₁ l hl
  obtain ⟨P, hP⟩ := seat_of (Option.mem_def.1 m) i
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (t.blocks.pools _ _ m).2.1
  have h := at_iff.2 ⟨hl, hP⟩
  have left (G) := host_score (a := a) (x₀ := x₀) (w := w) (mixed g G) (v := keyed) rfl rfl f al hk h
  have right := host_score (a := a) (x₀ := x₀) (w := w) g (v := tabled) rfl rfl f al hk h
  simp only [digOf_mixed, ending_mixed] at left
  generalize hz : digOf (seen .late a.2 g w) (seenPub g w) a.2 β e i P k.2 d₁ l rq = z at left right
  by_cases same : SameStage e i d₁ z
  · have hs : z.places.length ≤ 64 := by
      rw [← hz]; exact (picked_length (leaves_eval _ (lv_picks ..))).trans (by omega)
    have law := score_law t hk h same hs post
    refine .inr ⟨.inr (l.pid, z.d), _, tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z P.p, _, fun G => ?_, by rw [right, if_pos same, law]; rfl, fun T hT => ?_⟩
    · rw [fixed_route, left, if_pos same, tablesLaw, if_neg (by decide), PMF.pure_map, ownO_mixed, realTables_mixed]
    · refine .inr ⟨f, leaves_fixed g (tidy_host td (v := tabled) (by decide) (.score i d₁ rq) (s := (a, x₀, β, e, w)) t) _ ?_ f,
        post_after (D := fun _ _ => propDecidable _) t hk h post (record (seen .late a.2 g w) a.2 β i P k.1 x₀ d₁ l rq z T) _ hT⟩
      rw [right, if_pos same]; exact (PMF.mem_support_map_iff ..).2 ⟨T, by rw [law] at hT; exact hT, rfl⟩
  · exact .inl ⟨_, fun G => by rw [fixed_route, left, if_neg same], by rw [right, if_neg same], fun _ m => .inl ((PMF.mem_support_pure_iff _ _).1 m ▸ fun c => c.1 trivial)⟩
/-- The game with uniform tables reads no stage stream of a hidden group. -/
theorem tabled_mixed (td : Tidies) (B : Caller Γ) (a x₀) (X) : fixed g (after tabled B a x₀) true ≤ fixed (mixed g X) (after tabled B a x₀) true := by
  rw [after, fixed_run, fixed_run]
  refine val_le_rel (fun s t => s = t ∧ (s.2.2.2.1.Fine → Tidy tabled s.2.2.1 s.2.2.2.1)) ?_ ?_ _ _ _ ⟨rfl, fun _ => (td Γ tabled).1⟩
  · rintro o s _ ⟨rfl, -⟩; exact le_of_eq (congrArg (· true) ((final_off o s).fixed_congr fun _ c => (mixed_off g X c).symm))
  rintro x s _ F F' ⟨rfl, t⟩ le
  suffices e : fixed (mixed g X) (host tabled x s) = fixed g (host tabled x s) by
    rw [e]
    refine avg_le_avg fun y hy => le _ _ _ ⟨rfl, fun f' => ?_⟩
    by_cases f : s.2.2.2.1.Fine
    · exact leaves_fixed g (tidy_host td (by decide) x (t f)) y hy f'
    · rw [host_dead _ _ f, fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact (f f').elim
  by_cases f : s.2.2.2.1.Fine
  swap; · rw [host_dead _ _ f]; rfl
  by_cases hx : isScore x
  swap; · rw [host_same x s hx]; exact (host_off x s hx).fixed_congr fun _ => mixed_off g X
  obtain ⟨i, d₁, rq, rfl⟩ : ∃ i d₁ rq, x = .score i d₁ rq := by cases x <;> first | exact hx.elim | exact ⟨_, _, _, rfl⟩
  obtain ⟨a, x₀, β, e, w⟩ := s
  by_cases al : Allowed β e 2 (.score i d₁ rq)
  swap; · rw [host, answer_fine _ _ _ _ _ f, show tabled.level = 2 from rfl, if_neg al]; rfl
  obtain ⟨l, hl, -⟩ := al.1 (by decide)
  obtain ⟨P₀, m, -⟩ := (t f).lists.lists i d₁ l hl
  obtain ⟨P, hP⟩ := seat_of (Option.mem_def.1 m) i
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((t f).blocks.pools _ _ m).2.1
  rw [host_score _ rfl rfl f al hk (at_iff.2 ⟨hl, hP⟩), host_score _ rfl rfl f al hk (at_iff.2 ⟨hl, hP⟩)]
  simp only [digOf_mixed, ending_mixed, show tabled.tables = true from rfl, tablesLaw_mixed]
end RowsStep
open RowsStep in
theorem rows (td : Tidies) (st : Settles) (mix : Mixes) : Rows := fun Γ B => hop_after fun a x₀ => mix _ _ _ StageCell _ _ fun g => by
  rw [show keyed.even = true from rfl, lazy_route, lazy_route]
  refine (rows_fixed td st B a x₀).trans ?_
  have (z : Dug) : Countable (Dug.Ans Γ z) := by rcases z with z | z; exacts [z.elim, inferInstanceAs (Countable (Bundle Γ))]
  refine le_trans (le_of_eq ?_) (RowsStep.lazy_le_of_fixed (evenly Γ) (p := sample (fixed g (after tabled B a x₀))) fun G => ?_)
  · exact (congrArg (· true) (PMF.bind_pure _)).symm
  · rw [fixed_sample, fixed_route]; exact tabled_mixed td B a x₀ _
end Ogive.Three.Proof
