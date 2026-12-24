import Graupel.Keygen.Joins.Proof.Wire.Relay
import Graupel.Keygen.Links.Proof.Sim.Run
/-! # Each move keeps the relation, and so does the whole run -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Common.Channels (win)
open Whole.Joins (Rest)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {v : Early}

theorem right_eq (z : Call Λ F ⊕ Names) (y : Right F) : right T N C loads F z y =
    (lawWith (game T N C loads F) (simulated T N C F z y.1.1) (y.1.2, y.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2) := by
  have := lawWith_serve (g := ro dist) (engine T N C loads F) (simulated T N C F z y.1.1) y.1.2 y.2
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) this))).trans ?_
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem left_eq (z : Call Λ F ⊕ Names) (x : Left F) : left T N C loads F v z x =
    (lawWith (lower N C v) (upper Λ T N C loads F z x.1) x.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem keeps_of {z : Call Λ F ⊕ Names} (h : ∀ n a (g : Rest F) o m b s log, Origin a g.2.1 → (n = false → ∀ i, (a i).round = 21) →
      Faces a b → World.Core T N C v ⟨o, a, m, s, log⟩ →
      Exact (fun r r' => r.2.2.lost ∨ r.1.1 = r'.1.1 ∧ Tie T N C F v (r.1.2, r.2) ((r'.1.2, r'.2.1), r'.2.2))
        (lawWith (lower N C v) (upper Λ T N C loads F z (n, a, g.1, g.2.2)) (o, m))
        (lawWith (game T N C loads F) (simulated T N C F z (n, b, m.t.bare)) ((n, s, g), o))) : Keeps T N C loads F v z := by
  rintro ⟨⟨n, a, f, g⟩, o, m⟩ ⟨⟨⟨_, b, _⟩, _, s, _, org, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, rfl, w, rfl, blank, e, log, c⟩
  rw [left_eq, right_eq]
  exact Coupled.map (h _ _ (_, org, _) _ _ _ _ _ w blank e c)
theorem keeps_name (σ : Names) : Keeps (Λ := Λ) T N C loads F v (.inr σ) := by
  refine keeps_of fun n a g o m b s log w blank f c => ?_
  have name : engine T N C loads F (.inr σ) (n, s, g) = if n then pure ((), n, s, g) else (fun d : Whole.Drawn =>
      ((), true, { s with held := handed N C σ d.whole, round := fun _ => 22 }, g)) <$> sample Whole.Drawn.law := by cases n <;> rfl
  show Exact _ _ (PMF.bind (PMF.map _ (lawWith (ro dist) (engine T N C loads F (.inr σ) (n, s, g)) o)) _)
  rw [name, upper]
  cases n
  swap
  · rw [if_pos rfl, if_pos rfl, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    exact .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c⟩)
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, lawWith_map, lawWith_sample, PMF.map_comp, lawWith_map, lawWith_sample,
    PMF.map_comp, PMF.map_comp, PMF.bind_map]
  refine .same fun d _ => ?_
  have r := blank rfl
  have none : ∀ j ι, log j ι = none := fun j ι => by
    rcases q : log j ι with _ | h
    · rfl
    · have := (c.sent _ _ _ q).round; have := (c.sent _ _ _ q).range; have := r j; dsimp only at *; omega
  refine .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h e => (w h e).elim fun j q => by have := r j; omega, rfl, nofun, fun j => ⟨rfl, (f j).2.1, fun _ => ?_⟩, log, ?_⟩)
  · show ({ b j with round := 22 } : Seat Λ) = _
    rw [(f j).2.2 (by rw [r j]; omega)]; rfl
  refine c.step ⟨.refl _, fun _ _ _ => id, fun j => .inr (by simp [r j]), fun j e => by simp [r j] at e, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, .refl _, .refl _, .refl _⟩ (fun j => .inr ?_) (fun _ _ _ => .inl) (fun _ => nofun) (fun _ => .inl) c.prints (fun _ => .inl)
    (fun _ => .inl) (.inl ⟨rfl, fun _ => nofun⟩) c.fine
  iterate 7 simp [none]
  have x := c.now j
  exact ⟨x.me, by simp, rfl, nofun, rfl, fun _ => x.blank (.inl (r j)), fun q => by simp at q, fun _ q => by simp at q,
    fun _ _ => by simpa [r j] using x.points (by simp [r j]) (by simp [r j]),
    fun _ => ⟨fun _ => (x.vowed (by simp [r j])).1 (by simp [r j]), nofun⟩, x.unsent, x.unfixed,
    fun _ => x.listed (by simp [r j])⟩
theorem keeps_oracle (z : Oracle ⊕ Stream) : Keeps (Λ := Λ) T N C loads F v (.inl (.inr (.inl z))) := by
  refine keeps_of fun n a g o m b s log w blank f c => ?_
  show Exact _ (PMF.bind (PMF.map _ (ro dist z o)) _) (PMF.bind (game T N C loads F _ _) _)
  rw [game_oracle, PMF.bind_map, PMF.bind_map]
  exact .same fun r hr => .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c.oracle (Order.grows_ro hr).1⟩)
theorem keeps_hash (x) : Keeps (Λ := Λ) T N C loads F v (.inl (.inr (.inr (.inl x)))) := by
  refine keeps_of fun n a g o m b s log w blank f c => ?_
  simp only [upper, front, simulated, lawWith_map, law_bare _ _ (.G x) rfl, PMF.map_comp]
  rw [lower_prim, PMF.map_comp]
  have := hashes Λ T N C v _ x c
  rw [show (Tables.law C (.G x) m.t) = (Mid.answer N C v (.G x) m).map fun r => (r.1, r.2.t) by
    simp only [Mid.answer, Mid.tables_eq, PMF.map_comp]; exact (PMF.map_id _).symm, PMF.map_comp]
  exact .same_map fun r hr => (this r hr).imp id fun c' => ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c'⟩
theorem keeps_order (le : T ≤ N) (i : Party) (y : Order Λ) : Keeps T N C loads F v (.inl (.inr (.inr (.inr (i, y))))) := by
  refine keeps_of fun n a g o m b s log w blank f c => ?_
  simp only [upper, front, simulated]
  split_ifs with hi
  swap
  · simp only [lawWith_map, lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c⟩)
  simp only [lawWith_map, PMF.map_comp]
  refine .map ((order_tied (loads := loads) (n := n) (g := g) le c f w hi y).imp ?_)
  rintro ⟨⟨y₁, y₂, y₃⟩, o', m'⟩ hx ⟨⟨_, b', _⟩, _⟩ - (lost | ⟨rfl, rfl, f', s', log', g'', rfl, c', k⟩)
  · exact .inl lost
  have still : n = false → ∀ j, (update a i y₃ j).round = 21 := fun q j => by
    have r := blank q
    suffices y₃ = a i by rw [this, update_eq_self]; exact r j
    have : (a i).step T N loads y = pure (none, none, a i) := by
      cases y
      · simp only [Seat.step]; rw [if_pos (by rw [r i]; omega)]
      · have : ∀ (w : View) x, w.take 21 x = none := fun w x => by cases x <;> rfl
        rw [step_reply, r i, this]; rfl
    rw [show World.a ⟨o, a, m, s, log⟩ i = a i from rfl, this, mem_lawWith_pure] at hx
    cases hx; rfl
  exact .inr ⟨rfl, rfl, rfl, rfl, k.1, k.2.1, k.2.2, rfl, still, f', log', c'⟩
theorem keeps_move (x : F.Q) : Keeps (Λ := Λ) T N C loads F v (.inl (.inl x)) := by
  refine keeps_of fun n a ⟨e, org, g⟩ o m b s log w blank f c => ?_
  show Exact _ _ (PMF.bind (PMF.map _ (lawWith (ro dist) (engine T N C loads F (.inl (.inl x)) (n, s, e, org, g)) o)) _)
  rw [upper, front, engine_move]
  simp only [lawWith_map, lower_signing, PMF.map_comp, PMF.bind_map]
  exact .same fun r hr => .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c.oracle (Order.grows_law _ _ r hr)⟩)

variable (F v) in
def firstLeft : Left F := ((false, Seat.blank, fun _ => none, F.init), fun _ => none, .init v)
variable (F v) in
def firstRight : Right F := (((false, Seat.blank, (Mid.init v).t), false, firstRun v, fun _ => none, none, F.init), fun _ => none)
/-- The runs of an adversary are coupled: two fingerprints have met, or the results are equal and the relation holds. -/
theorem run (le : T ≤ N) {β : Type} (A : Prog (Call Λ F ⊕ Names) (Tamper.Named (Call.Ans Λ F) Names) β) :
    Coupled (fun r r' => r.2.2.2.lost ∨ r.1 = r'.1 ∧ Tie T N C F v r.2 r'.2) 1 0
      (lawWith (left T N C loads F v) A (firstLeft F v)) (lawWith (right T N C loads F) A (firstRight F v)) := by
  refine Exact.run (Bad := fun s : Left F => s.2.2.lost) (fun x s l r hr => ?_) (fun x => ?_) A
    ⟨rfl, rfl, rfl, rfl, rfl, nofun, ?_, fun _ _ => rfl, fun _ => ⟨rfl, rfl, fun _ => rfl⟩, _, core_first T N C v⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lost_stays _ l y hy
  · rcases x with (x | z | x | ⟨i, y⟩) | σ
    exacts [keeps_move x, keeps_oracle z, keeps_hash x, keeps_order le i y, keeps_name σ]
  · exact congrArg (fun s => ({ (Mid.init v).t with said := s } : Tables Λ)) (update_eq_self 31 _).symm
theorem simulates : Simulates := by
  intro Λ T N C loads α F v A le _
  have a : lastStore N C v (atop A) = mean (lawWith (left T N C loads F v) (A ()) (firstLeft F v)) fun r =>
      mean (lawWith (lower N C v) (closing Λ F r.1 r.2.1.2) r.2.2) fun y => ind (y.1 ∧ ¬ y.2.2.lost) := by
    rw [lastStore, atop, mean_lawWith_seq]; exact mean_lawWith_serve ..
  have b : win (ro dist) (beyond v A) (fun _ => none) = mean (lawWith (right T N C loads F) (A ()) (firstRight F v)) fun r =>
      mean (lawWith (ro dist) ((r.2.1.2.2.1.stored.isSome ∧ ·) <$> onOracle (F.last r.1 r.2.1.2.2.2.2.2)) r.2.2) fun y => ind y.1 := by
    refine (mean_lawWith_seq ..).trans ?_
    erw [serve_map, serve_serve_pair, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve]
    rfl
  rw [a, b]
  refine (run le (A ()) _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨f, ⟨n, s, e, g⟩, o, m⟩ ⟨_, ⟨⟨_, b, _⟩, _, u, _, _, _⟩, _⟩ (lost | ⟨rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, -, -, log, c⟩)
  · exact (mean_le _ fun y hy => (ind_neg fun q => q.2 (lost_stays _ lost y hy)).le).trans zero_le
  dsimp only
  rw [closing, mean_lawWith_map, mean_lawWith_map, lower_signing, mean_map]
  refine mean_mono _ fun y _ => ind_mono fun ⟨⟨⟨i, e⟩, p⟩, _⟩ => ⟨?_, p⟩
  by_contra q
  exact c.empty (Option.not_isSome_iff_eq_none.1 q) i e
end Graupel.Keygen.Links.Joins
