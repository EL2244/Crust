import Graupel.Keygen.Links.Proof.Sim.Orders
/-! # Each move of the adversary keeps the relation -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Graupel.Release (Entry)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {v : Early}
  {Within : Config (scheme F T N) → Prop}

theorem right_eq (z : Call Λ T N F ⊕ Names) (y : Right (Λ := Λ) T N F) : right T N C loads F z y =
    (lawWith (game T N C loads F) (simulated T N C F z y.1.1) (y.1.2, y.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2) := by
  have := lawWith_serve (g := ro dist) (engine T N C loads F) (simulated T N C F z y.1.1) y.1.2 y.2
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) this))).trans ?_
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem left_eq (z : Call Λ T N F ⊕ Names) (x : Left (Λ := Λ) T N F) : left T N C loads F v z x =
    (lawWith (lower N C v) (upper Λ T N C loads F z x.1) x.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem trim_install (g : Config (scheme F T N)) (i : Party) (p : Secrets) :
    trim T N F (install T N F g i p) = install T N F (trim T N F g) i (cutKeys N p) := by
  unfold trim; rw [install, install]; congr 1; funext j
  exact apply_update (fun _ (s : State E) => ({ s with secrets := cutKeys N s.secrets } : State E)) g.state i _ j
theorem keeps_of {z : Call Λ T N F ⊕ Names} (h : ∀ n a g l o m b s log, Within g → (n = false → ∀ i, (a i).round = 21) → Faces a b →
      World.Core T N C v ⟨o, a, m, s, log⟩ →
      Exact (fun r r' => r.2.2.lost ∨ r.1.1 = r'.1.1 ∧ Tie T N C F v Within (r.1.2, r.2) ((r'.1.2, r'.2.1), r'.2.2))
        (lawWith (lower N C v) (upper Λ T N C loads F z (n, a, trim T N F g, l)) (o, m))
        (lawWith (game T N C loads F) (simulated T N C F z (n, b, m.t.bare)) ((n, s, g, l), o))) : Keeps T N C loads F v Within z := by
  rintro ⟨⟨n, a, _, l⟩, o, m⟩ ⟨⟨⟨_, b, _⟩, _, s, g, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c⟩
  rw [left_eq, right_eq]
  exact Coupled.map (h _ _ _ _ _ _ _ _ _ w blank f c)
theorem keeps_name (σ : Names) : Keeps (Λ := Λ) T N C loads F v Within (.inr σ) := by
  refine keeps_of fun n a g l o m b s log w blank f c => ?_
  have name : engine T N C loads F (.inr σ) (n, s, g, l) = if n then pure ((), n, s, g, l) else (fun d : Whole.Drawn =>
      ((), true, { s with held := handed N C σ d.whole, round := fun _ => 22 }, g, l)) <$> sample Whole.Drawn.law := by cases n <;> rfl
  show Exact _ _ (PMF.bind (PMF.map _ (lawWith (ro dist) (engine T N C loads F (.inr σ) (n, s, g, l)) o)) _)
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
  refine .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, nofun, fun j => ⟨rfl, (f j).2.1, fun _ => ?_⟩, log, ?_⟩)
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
theorem keeps_stream (z : Stream) : Keeps (Λ := Λ) T N C loads F v Within (.inl (.inr (.inl z))) := by
  refine keeps_of fun n a g l o m b s log w blank f c => ?_
  show Exact _ (PMF.bind (PMF.map _ (ro dist (.inr z) o)) _) (PMF.bind (game T N C loads F _ _) _)
  rw [game_stream, PMF.bind_map, PMF.bind_map]
  exact .same fun r hr => .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c.oracle (Order.grows_ro hr).1⟩)
theorem keeps_hash (h : Hashing) (x) : Keeps (Λ := Λ) T N C loads F v Within (.inl (.inr (.inr (.inl x)))) := by
  refine keeps_of fun n a g l o m b s log w blank f c => ?_
  simp only [upper, front, simulated, lawWith_map, law_bare _ _ (.G x) rfl, PMF.map_comp]
  rw [lower_prim, PMF.map_comp]
  have := h Λ T N C v _ x c
  rw [show (Tables.law C (.G x) m.t) = (Mid.answer N C v (.G x) m).map fun r => (r.1, r.2.t) by
    simp only [Mid.answer, Mid.tables_eq, PMF.map_comp]; exact (PMF.map_id _).symm, PMF.map_comp]
  exact .same_map fun r hr => (this r hr).imp id fun c' => ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c'⟩
theorem keeps_order (R : Rounds) (le : T ≤ N) (store : ∀ g i (p : Secrets), Within g → p.id = i → p.N = N → Within (install T N F g i p))
    (i : Party) (y : Order Λ) : Keeps T N C loads F v Within (.inl (.inr (.inr (.inr (i, y))))) := by
  refine keeps_of fun n a g l o m b s log w blank f c => ?_
  simp only [upper, front, simulated]
  split_ifs with hi
  swap
  · simp only [lawWith_map, lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c⟩)
  simp only [lawWith_map, PMF.map_comp]
  refine .map ((order_tied (loads := loads) (n := n) (g := g) (l := l) R le c f hi y).imp ?_)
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
  rcases k with ⟨rfl, rfl⟩ | ⟨p, p₁, p₂, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, still, f', log', c'⟩
  · exact .inr ⟨rfl, rfl, rfl, rfl, rfl, (trim_install ..).symm, store _ _ _ w p₁ p₂, rfl, still, f', log', c'⟩
theorem World.Core.ended {W : World Λ} (c : W.Core T N C v) (i : Party) : W.s.round i = 32 ↔ (W.a i).round = 32 := by
  have := (c.now i).round
  split_ifs at this <;> omega
theorem lower_signing {α : Type} (p : Prog Oracle Oracle.Ans α) (o : Answers) (m : Mid Λ) :
    lawWith (lower N C v) (onOracles Λ p) (o, m) = (lawWith (ro dist) (onOracle p) o).map fun r => (r.1, r.2, m) := by
  rw [← lower_oracles (N := N) (C := C) (v := v), onOracle, via_via]; rfl
theorem keeps_move (sign : ∀ g, Within g → ∀ x : Move (scheme F T N), (∀ i r y, x = .step i r y → i.val < N) →
      (model F T N).answer x (trim T N F g) = (fun r => (r.1, trim T N F r.2)) <$> (model F T N).answer x g ∧
      Leaves (fun r => Within r.2) ((model F T N).answer x g) ∧ ∀ y, entries T N F (trim T N F g) x y = entries T N F g x y)
    (x : Move (scheme F T N)) : Keeps (Λ := Λ) T N C loads F v Within (.inl (.inl x)) := by
  refine keeps_of fun n a g l o m b s log w blank f c => ?_
  show Exact _ _ (PMF.bind (PMF.map _ (lawWith (ro dist) (engine T N C loads F (.inl (.inl x)) (n, s, g, l)) o)) _)
  have same : front Λ T N C loads F (.inl x) (a, trim T N F g, l) = if Open T N F s x then
      (fun r => (r.1, a, r.2, entries T N F (trim T N F g) x r.1 ++ l)) <$> onOracles Λ ((model F T N).answer x (trim T N F g))
      else pure (Tamper.refusal F T N x, a, trim T N F g, l) :=
    ite_congr (by cases x <;> first | rfl | exact propext (c.ended _).symm) (fun _ => rfl) fun _ => rfl
  rw [upper, same, engine_move]
  split_ifs with q
  swap
  · rw [map_pure, map_pure, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    exact .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, w, rfl, blank, f, log, c⟩)
  obtain ⟨e₁, e₂, e₃⟩ := sign g w x (by rintro i r y rfl; exact (mem_honest.1 ((c.now i).mem ((c.ended i).1 q))).1)
  have leaves : ∀ r ∈ (lawWith (ro dist) (onOracle ((model F T N).answer x g)) o).support, Within r.1.2 := by
    rw [onOracle, lawWith_via]; exact lawWith_leaves e₂ o
  simp only [lawWith_map, lower_signing, e₁, e₃, onOracle, via_map, PMF.map_comp, PMF.bind_map]
  exact .same fun r hr => .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, leaves r hr, rfl, blank, f, log, c.oracle (Order.grows_law _ _ r hr)⟩)
end Graupel.Keygen.Links
