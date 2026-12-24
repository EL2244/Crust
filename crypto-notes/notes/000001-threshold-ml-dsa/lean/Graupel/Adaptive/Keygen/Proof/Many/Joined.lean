import Graupel.Adaptive.Keygen.Proof.Many.Moves
/-! # Many key generations: the relation on whole states -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common
open Moulin.Engine (Crs Echo Coins)
open Graupel.Keygen.Whole.Start (merge)
open Graupel.Keygen.Whole.Mirror (with_left map_same)
open Net (Seat Base World Far Tosses Tables Opens Stat far state tables later string law_later)
open Plays (Real Lone Tied)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}

theorem law_solo {α : Type} (p : Solo.Caller T N F α) (τ' s W b z t) : lawWith (farther T N F c h) (solo' T N F c h p) (τ', state 1 s W b z t) =
    (lawWith (ro dist) (p.serve (Plays.alone T N h.party F c) z) t).map fun r => (r.1.1, τ', state 1 s W b r.1.2 r.2) :=
  (law_up ..).trans ((congrArg (PMF.map _) (Net.far_onward ..)).trans (PMF.map_comp ..))
theorem law_down {α : Type} (p : Keygen.Code α) (τ' s W b z t) : lawWith (farther T N F c h) (down T N F c h p) (τ', state 1 s W b z t) =
    (lawWith (ro dist) p t).map fun r => (r.1, τ', state 1 s W b z r.2) := by
  rw [down, law_solo, Plays.serve_solo, lawWith_map, PMF.map_comp]; rfl
variable (h m) in
/-- The sessions as the layer keeps them. -/
def masked (u : Net.Digest N × Real T N D F) : Net.Digest N × Option (Real T N D F) := (u.1, if Target N h m u.1 then none else some u.2)
abbrev Layer (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) := Stage N (Option (Real T N D F)) × Desk D × List (Shown D (E := E))
variable (loads c n m) in
def served (s : Crs (Base N)) (x : Move T N F) (v : Layer T N D F) : Under T N F c h (x.Ans T N D F × Layer T N D F) :=
  serving T N loads D F c n h m s x v
variable (h m) in
/-- The state a of the session of run m, before its pass (b false) and after it. -/
structure Held (a₀ : Real T N D F) (u : Stand T N D F) (b : Bool) (a : Real T N D F) (l : List (Shown D (E := E))) : Prop where
  fallen : fallen T N F a.2.2.1 = u.2.1.toFinset
  used : b = true ↔ Used h m u.2.2
  state : ∀ v ∈ u.2.2, Target N h m v.1 → v.2 = a ∧ (h, .final, v.1) ∈ u.1.tags
  once : ∀ (i j : ℕ) v v', u.2.2[i]? = some v → u.2.2[j]? = some v' → Target N h m v.1 → Target N h m v'.1 → i = j
  before : b = false → a = (replay u.2.1 a₀).2 ∧ l = (replay u.2.1 a₀).1 ∧ ∀ j, a.2.1.round j = 21
variable (n m) in
def Joined (s : Crs (Far N h)) (a₀ : Real T N D F) (u : Stand T N D F × Tables N)
    (v : Layer T N D F × Tosses N × Stat T N F c h × Answers) : Prop :=
  ∃ t τ τ' W z a b, u.2 = merge t τ ∧ v.2 = (τ', state 1 s W b z t) ∧ Beside h m u.1.1 τ v.1.1.1 τ' W b ∧ Sound n u.1.1 ∧
    v.1.1.2 = (u.1.2.1, u.1.2.2.map (masked h m)) ∧ Tied T N h.party D F a v.1.2.1 z ∧ Held h m a₀ u.1 b a v.1.2.2
theorem Held.world {a₀ : Real T N D F} {w w₂ L S b a l} (e : Held h m a₀ (w, L, S) b a l) (sub : w.tags ⊆ w₂.tags) :
    Held h m a₀ (w₂, L, S) b a l := { e with state := fun v q g => ⟨(e.state v q g).1, sub (e.state v q g).2⟩ }
theorem get_set {α : Type} {S : List α} {k i : ℕ} {x v : α} (e : (S.set k x)[i]? = some v) : i = k ∧ v = x ∨ i ≠ k ∧ S[i]? = some v := by
  by_cases q : k = i
  · subst q
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 e).1)] at e
    exact .inl ⟨rfl, (Option.some.inj e).symm⟩
  · exact .inr ⟨Ne.symm q, by rwa [List.getElem?_set_ne q] at e⟩
/-- A call in session k, which moves it from v to the state y. -/
theorem Held.set {a₀ : Real T N D F} {w L S b a a₂ l k v y} (e : Held h m a₀ (w, L, S) b a l) (run : S[k]? = some v)
    (own : Target N h m v.1 → a₂ = y) (other : ¬ Target N h m v.1 → a₂ = a) (fell : Keygen.fallen T N F a₂.2.2.1 = L.toFinset) :
    Held h m a₀ (w, L, S.set k (v.1, y)) b a₂ l := by
  have mem := List.mem_of_getElem? run
  have back {i : ℕ} {u : Net.Digest N × Real T N D F} (q : (S.set k (v.1, y))[i]? = some u) : ∃ u', S[i]? = some u' ∧ u'.1 = u.1 := by
    rcases get_set q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    exacts [⟨v, run, rfl⟩, ⟨u, q, rfl⟩]
  refine ⟨fell, e.used.trans ⟨fun ⟨u, q, g⟩ => ?_, fun ⟨u, q, g⟩ => ?_⟩, fun u q g => ?_, fun i j u u' q q' g g' => ?_, fun f => ?_⟩
  · have : u.1 ∈ (S.set k (v.1, y)).map (·.1) := by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 run
      rw [set_fst]; exact List.mem_map_of_mem q
    obtain ⟨u', q', f⟩ := List.mem_map.1 this
    exact ⟨u', q', f ▸ g⟩
  · obtain ⟨i, q⟩ := List.mem_iff_getElem?.1 q
    obtain ⟨u', q', f⟩ := back q
    exact ⟨u', List.mem_of_getElem? q', f ▸ g⟩
  · obtain ⟨i, q⟩ := List.mem_iff_getElem?.1 q
    rcases get_set q with ⟨rfl, rfl⟩ | ⟨ne, q⟩
    · exact ⟨(own g).symm, (e.state v mem g).2⟩
    · rw [other fun g' => ne (e.once i k u v q run g g')]
      exact e.state u (List.mem_of_getElem? q) g
  · obtain ⟨x, p, f⟩ := back q
    obtain ⟨x', p', f'⟩ := back q'
    exact e.once i j x x' p p' (f ▸ g) (f' ▸ g')
  · rw [other fun g => by simpa [f] using e.used.2 ⟨v, mem, g⟩]
    exact e.before f
/-- A new session on the digest d. -/
theorem Held.append {a₀ : Real T N D F} {w L S b b₂ a a₂ l d y} (e : Held h m a₀ (w, L, S) b a l)
    (own : Target N h m d → b = false ∧ b₂ = true ∧ a₂ = y ∧ (h, .final, d) ∈ w.tags) (other : ¬ Target N h m d → b₂ = b ∧ a₂ = a)
    (fell : Keygen.fallen T N F a₂.2.2.1 = L.toFinset) : Held h m a₀ (w, L, S ++ [(d, y)]) b₂ a₂ l := by
  by_cases g : Target N h m d
  · obtain ⟨rfl, rfl, rfl, tag⟩ := own g
    have none (u) (q : u ∈ S) (g : Target N h m u.1) : False := by simpa using e.used.2 ⟨u, q, g⟩
    have last {i u} (q : (S ++ [(d, a₂)])[i]? = some u) (g : Target N h m u.1) : i = S.length := by
      have lt := (List.getElem?_eq_some_iff.1 q).1
      rw [List.getElem?_append] at q
      split_ifs at q
      exacts [(none u (List.mem_of_getElem? q) g).elim, by simp at lt; omega]
    refine ⟨fell, ⟨fun _ => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), g⟩, fun _ => rfl⟩, fun u q g' => ?_,
      fun i j u u' q q' g g' => (last q g).trans (last q' g').symm, nofun⟩
    rcases List.mem_append.1 q with q | q
    exacts [(none u q g').elim, by cases List.mem_singleton.1 q; exact ⟨rfl, tag⟩]
  · obtain ⟨rfl, rfl⟩ := other g
    have old {u} (q : u ∈ S ++ [(d, y)]) (g' : Target N h m u.1) : u ∈ S :=
      (List.mem_append.1 q).resolve_right fun q => g (by cases List.mem_singleton.1 q; exact g')
    have old' {i : ℕ} {u : Net.Digest N × Real T N D F} (q : (S ++ [(d, y)])[i]? = some u) (g' : Target N h m u.1) : S[i]? = some u := by
      rw [List.getElem?_append] at q
      split_ifs at q
      exacts [q, absurd (by cases List.mem_singleton.1 (List.mem_of_getElem? q); exact g') g]
    exact ⟨fell, e.used.trans ⟨fun ⟨u, q, g⟩ => ⟨u, List.mem_append_left _ q, g⟩, fun ⟨u, q, g⟩ => ⟨u, old q g, g⟩⟩,
      fun u q g => e.state u (old q g) g, fun i j u u' q q' g g' => e.once i j u u' (old' q g) (old' q' g') g g', e.before⟩
theorem Held.fall {a₀ : Real T N D F} {w L S b a l i} (e : Held h m a₀ (w, L, S) b a l) (q : Falls T N L i) :
    Held h m a₀ (w, L ++ [i], S.map fun u => (u.1, (fell i u.2).2)) b (fell i a).2 (l ++ [(fell i a).1]) := by
  refine ⟨fell_fallen e.fallen q, e.used.trans ⟨fun ⟨u, p, g⟩ => ⟨_, List.mem_map_of_mem p, g⟩, fun ⟨u, p, g⟩ => ?_⟩, fun u p g => ?_,
    fun i j u u' p p' g g' => ?_, fun f => ?_⟩
  · obtain ⟨u, p', rfl⟩ := List.mem_map.1 p; exact ⟨u, p', g⟩
  · obtain ⟨u, p', rfl⟩ := List.mem_map.1 p; exact ⟨by rw [(e.state u p' g).1], (e.state u p' g).2⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at p p'
    obtain ⟨x, p, rfl⟩ := p
    obtain ⟨x', p', rfl⟩ := p'
    exact e.once i j x x' p p' g g'
  · obtain ⟨e₁, e₂, waits⟩ := e.before f
    rw [replay_more, ← e₁, ← e₂]
    exact ⟨rfl, rfl, by rw [fell_round]; exact waits⟩
end Graupel.Adaptive.Keygen.Many
