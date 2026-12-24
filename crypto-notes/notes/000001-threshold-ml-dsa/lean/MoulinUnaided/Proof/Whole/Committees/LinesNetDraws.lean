import MoulinUnaided.Proof.Whole.Committees.LinesNetWent
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {route : ℕ → Fin (n + 1)} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop}
  {view : ∀ x, Λ.σ x → View G It} {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

variable {s s' : St G It Λ} {T T' : Tab Λ.V} {x x' : Fin (n + 1)} {u : P}
variable (B Λ) in
abbrev Gone (x : Fin (n + 1)) :=
  ((Option B.Out × Book G It) × Done (chained G It Pad Share Long)) × Unit × (Book G It × Λ.σ x) × Tab Λ.V
def up (u q : P) (s : St G It Λ) (x : Fin (n + 1)) (o : Gone (It := It) B Λ x) :
    ((Option B.Out × Book G It) × Done (chained G It Pad Share Long)) × P × (P × St G It Λ) × Tab Λ.V :=
  ((o.1.1, widen x o.1.2), u, (q, Function.update s x o.2.2.1), o.2.2.2)
variable (A S) in
abbrev sees (q : P) (x : Fin (n + 1)) := Sight.tabled (τ := Tab Λ.V) (DigestLayer.sight (I := Unit) (A q) (on B (S x)))
theorem merge_apart {γ : Type} (t : Moulin.Engine.Task G) (π π' : Pairs G γ) : merge (apart x t) π π' = merge t π π' := by
  funext a b; simp only [merge, apart_old]
theorem fitted_apart (y t k π o) : (sees A S q x).fitted y (apart x t) k π o = (sees A S q x).fitted y t k π o := by
  simp only [Sight.fitted, Sight.tabled, DigestLayer.sight, merge_apart, apart_old]
theorem fitted_up (y t k π o) : (Sight.tabled (τ := Tab Λ.V) (sight B A Λ S)).fitted (x, y) t k π (up u q s x o) =
    up u q s x ((sees A S q x).fitted y t k π o) := by
  simp only [Sight.fitted, Sight.tabled, sight, up, Function.update_self, Function.update_idem]
theorem refit_book (y t k π r) : ((DigestLayer.sight (I := Unit) (A q) (on B (S x))).refit y t k π r).2.1 = r.2.1 := by
  simp only [DigestLayer.sight]; split <;> rfl
theorem books_update {t : Book G It × Λ.σ x} (h : t.1 = (s x).1) (x') : (Function.update s x t x').1 = (s x').1 := by
  by_cases e : x' = x
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]
theorem eq_up (o : ((Option B.Out × Book G It) × Done (chained G It Pad Share Long)) × P × (P × St G It Λ) × Tab Λ.V) (y t k π) :
    (Sight.tabled (τ := Tab Λ.V) (sight B A Λ S)).fitted (x, y) t k π o =
      let f := (sees A S o.2.2.1.1 x).fitted y t k π (o.1, (), o.2.2.1.2 x, o.2.2.2)
      (f.1, o.2.1, (o.2.2.1.1, Function.update o.2.2.1.2 x f.2.2.1), f.2.2.2) := rfl
theorem lost_iff {b : ∀ x, Book G It × Λ.σ x} (h : ∀ x, (b x).1 = (s x).1) :
    (marks A nb route S Good view Has).lost ((q, b), T') ↔ (marks A nb route S Good view Has).lost ((q, s), T) := by
  simp only [marks, h]
theorem of_aims {y a} (h : (marks A nb route S Good view Has).Aims (u, (q, s), T) (x, y) (some a)) :
    ∃ b, (mark A nb S Good view Has q x).Aims ((), s x, T) y (some b) ∧ a = spread x b := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h.symm
  exact ⟨b, hb.symm.trans (aim_on ..).symm, rfl⟩
variable (hG : G.Ok) (hS : ∀ q, Splits (A q) B) (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
variable (A nb S) in
abbrev goesAt (q : P) (x : Fin (n + 1)) := (DigestLayer.net (I := Unit) (A q) (on B (S x))).goes
  (Pairwise.below (DigestLayer.game (A q) nb (Λ.at x) (on B (S x)))) 0
include hB
theorem goes_up (y off) : (net (n := n) B A).goes (Pairwise.below (starting B A nb route Λ p)) 0 (x, y) off (u, (q, s), T) =
    if Admits B A route q (s · |>.1) x y then (goesAt A nb S q x y off ((), s x, T)).map (up u q s x)
    else .pure (((none, (s x).1), .nothing), u, (q, s), T) := by
  rw [goes_lines hB, goesAt, goes_eq (hB x), PMF.map_comp]; rfl
theorem of_goesAt {y off o} (h : o ∈ (goesAt A nb S q x y off ((), s x, T)).support) :
    (o.1, o.2.2) ∈ (passing (Λ := Λ.at x) (B := on B (S x)) (A q) nb (view x) y off (s x, T)).support := by
  rw [goesAt, goes_eq (hB x)] at h
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact hr
include hG hS
theorem lawful_at (q x) : Lawful (Pairwise.below (DigestLayer.game (A q) nb (Λ.at x) (on B (S x)))) 0 (mark A nb S Good view Has q x) :=
  lawful_ghost hG (splits_on _ _ (hS q)) (hB x)
variable (hz : Fit A nb route S Good Has q s)
include hz
theorem gone {y off o} (ha : Admits B A route q (s · |>.1) x y) (ho : o ∈ (goesAt A nb S q x y off ((), s x, T)).support)
    (hl : ¬ (marks A nb route S Good view Has).lost (up q q s x o).2.2) :
    (mark A nb S Good view Has q x).Went ((), s x, T) ((s x).1.aim (A q) B (view x (s x).2) y) o.1.2 o.2 ∧
      (s x).1.Le o.2.2.1.1 ∧ Fit A nb route S Good Has q (Function.update s x o.2.2.1) := by
  have h := ((lawful_at hG hS hB q x).go y off ((), s x, T) _ (hz.fine x) (aim_on ..).symm o ho).resolve_left fun h =>
    hl (.inr ⟨x, by simpa only [up, Function.update_self] using (lost_on _ _ _).1 h⟩)
  obtain ⟨_, _, _, _, hn⟩ := noting_of_passing (of_goesAt hB ho)
  exact ⟨h, hn.le, hz.step ha (of_goesAt hB ho) h.good fun c => hl (.inl c)⟩
theorem fresh_lines (y off a) (ha : (marks A nb route S Good view Has).Aims (q, (q, s), T) (x, y) (some a)) :
    let μ := (net (n := n) B A).goes (Pairwise.below (starting B A nb route Λ p)) 0 (x, y) off (q, (q, s), T)
    μ = μ.bind fun o => ((marks A nb route S Good view Has).drew (q, (q, s), T) o.1.2).elim (.pure o) fun k =>
      (unif _).map ((Sight.tabled (τ := Tab Λ.V) (sight B A Λ S)).fitted (x, y) a.task k · o) := by
  intro μ
  obtain ⟨b, hb, rfl⟩ := of_aims ha
  rw [show μ = _ from goes_up hB y off]
  split_ifs
  swap; · rw [PMF.pure_bind]; rfl
  have h := (lawful_at hG hS hB q x).fresh y off ((), s x, T) b (hz.fine x) hb
  rw [PMF.bind_map]
  refine (congrArg (PMF.map _) h).trans ((PMF.map_bind ..).trans (Moulin.Base.bind_congr_support fun o ho => ?_))
  have e : (marks A nb route S Good view Has).drew (q, (q, s), T) (widen x o.1.2) =
      (mark A nb S Good view Has q x).drew ((), s x, T) o.1.2 := by
    have own := fun k d => owns_of_wave (hz.fine x).sound (of_goesAt hB ho) (n := k) (d := d)
    generalize o.1.2 = d at own
    cases d with
    | wave k d => simp only [widen, Ghost.drew, stored_at (fun x => (hz.fine x).sound) (hz.sole (own k d rfl))]
    | _ => rfl
  refine .trans ?_ (congrArg (Option.elim · _ _) e.symm)
  cases (mark A nb S Good view Has q x).drew ((), s x, T) o.1.2
  · exact PMF.pure_map ..
  · refine (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun π => ?_))
    exact (congrArg (up q q s x) (fitted_apart ..).symm).trans (fitted_up ..).symm
theorem stores_lines (y off a) (ha : (marks A nb route S Good view Has).Aims (q, (q, s), T) (x, y) (some a)) (o)
    (ho : o ∈ ((net (n := n) B A).goes (Pairwise.below (starting B A nb route Λ p)) 0 (x, y) off (q, (q, s), T)).support)
    (hl : ¬ (marks A nb route S Good view Has).lost o.2.2) (k d) (hd : o.1.2 = .wave k d) (π) :
    let V := Sight.tabled (τ := Tab Λ.V) (sight B A Λ S); let g := marks A nb route S Good view Has
    (g.stored (q, (q, s), T) k d = none → ∃ π' ∈ g.stored (V.fitted (x, y) a.task (some k) π o).2 k d, Pairwise.Alike a.task π π') ∧
      ∀ π₀ ∈ g.stored (q, (q, s), T) k d, Pairwise.Alike a.task π π₀ → V.fitted (x, y) a.task (some k) π o = o := by
  intro V g
  obtain ⟨b, hb, rfl⟩ := of_aims ha
  rw [goes_up hB] at ho
  split_ifs at ho with had
  swap; · cases (PMF.mem_support_pure_iff _ _).1 ho; cases hd
  replace ho := (PMF.mem_support_map_iff _ _ _).1 ho
  obtain ⟨o, ho, rfl⟩ := ho
  obtain ⟨-, le, hz'⟩ := gone hG hS hB hz had ho hl
  replace hd := widen_eq hd
  have own := owns_of_wave (hz.fine x).sound (of_goesAt hB ho) hd
  have h := (lawful_at hG hS hB q x).stores y off ((), s x, T) b (hz.fine x) hb o ho (fun h =>
    hl (.inr ⟨x, by simpa only [up, Function.update_self] using (lost_on _ _ _).1 h⟩)) k d hd π
  have e : V.fitted (x, y) (spread x b).task (some k) π (up q q s x o) = up q q s x ((sees A S q x).fitted y b.task (some k) π o) :=
    (fitted_up ..).trans (congrArg _ (fitted_apart ..))
  erw [e]
  rw [stored_at (fun x => (hz.fine x).sound) (hz.sole own)]
  refine ⟨fun h0 => ?_, fun π₀ h0 hπ => congrArg _ (h.2 π₀ h0 ((alike_apart ..).1 hπ))⟩
  obtain ⟨π', h1, h2⟩ := h.1 h0
  have same (x') : (Function.update s x ((sees A S q x).fitted y b.task (some k) π o).2.2.1 x').1 = (Function.update s x o.2.2.1 x').1 := by
    by_cases e : x' = x
    · subst e; rw [Function.update_self, Function.update_self]; exact refit_book ..
    · rw [Function.update_of_ne e, Function.update_of_ne e]
  refine ⟨π', (stored_at (x := x) (fun x' => same x' ▸ (hz'.fine x').sound) fun x' h =>
    hz'.sole (own.mono (le_update le x)) x' (same x' ▸ h)).trans ?_, (alike_apart ..).2 h2⟩
  rw [Function.update_self]; exact h1
end MoulinUnaided.Whole.DigestLayer.Lines
