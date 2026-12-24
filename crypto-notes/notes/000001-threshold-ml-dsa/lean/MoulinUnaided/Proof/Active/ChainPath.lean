import MoulinUnaided.Proof.Active.ChainTop
import MoulinUnaided.Proof.Played.Walk
/-! # A path under keys that both sides make from the true ciphertexts -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels MoulinUnaided.Played
open KeyChain (Plan Context InnerAns)
open scoped ENNReal
variable {O K₀ K X Y Z : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (o : (z : O) → RO z) (hashed : π.H → X) (s : π.S) (a b : Fin σ.n)

/-- The oracles answer by `o` and the slots show `ct`. The first side of `s` sends slot `a` and gets the ciphertext of `b`, then the second side sends `b` and gets that
of `a`. From then on both sides read the streams `g false` under the key of `s` and `g true` under its stored key. -/
def onPath (ct : Fin σ.n → κ.CT) (g : Bool → X → Y) : Host (OuterAns π κ σ RO Z K Y) ℕ
  | .inl (.inl z), u, r, u' => r = o z ∧ u' = u
  | .inl (.inr (.inl (.send t))), u, r, u' => r = ct t ∧ u' = u
  | .inl (.inr (.inl .keys)), _, _, _ | .inl (.inr (.inl (.half ..))), _, _, _ => False
  | .inl (.inr (.inr y)), u, _, u' => y = ((s, false), a, σ.host b, ct b) ∧ u = 0 ∧ u' = 1 ∨ y = ((s, true), b, σ.host a, ct a) ∧ u = 1 ∧ u' = 2
  | .inr (_, x), u, r, u' => u = 2 ∧ u' = 2 ∧ ∃ d, π.root x = some (s, d) ∧ r = g d (hashed x)
/-- Some keys and encapsulations decapsulate rightly in both slots. -/
def Right (κ : Capsule K₀) (σ : Slots) (a b : Fin σ.n) : Prop := ∃ w ∈ (drawAll (κ := κ) (σ := σ)).support,
  κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 = (w.2 a).2 ∧ κ.decaps (w.1 (σ.host b)).2 (w.2 b).1 = (w.2 b).2
theorem fails_two : mean (drawAll (κ := κ) (σ := σ)) (fun w => ind (κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 ≠ (w.2 a).2 ∨
    κ.decaps (w.1 (σ.host b)).2 (w.2 b).1 ≠ (w.2 b).2)) ≤ .ofReal (2 * κ.failure) := by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  refine (mean_ind_or_le ..).trans_eq ?_
  rw [fails, fails, two_mul, ENNReal.ofReal_add f0 f0]
theorem right_of (h : κ.failure < 1 / 2) : Right κ σ a b := by_contra fun n => by
  have := (mean_ind_mono (drawAll (κ := κ) (σ := σ)) (E := fun _ => True) fun w m _ => by
    by_contra c; push Not at c; exact n ⟨w, m, c⟩).trans (fails_two a b)
  rw [mean_const, show ind True = 1 by simp [ind], ENNReal.one_le_ofReal] at this
  linarith
variable {o hashed s a b} [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → π.Id}
/-- What the two sides hold after the steps of the path. -/
def after (s : π.S) (a b : Fin σ.n) (ct : Fin σ.n → κ.CT) : ℕ → Holds π κ σ
  | 0 => fun _ => none
  | 1 => update (fun _ => none) (s, false) (some ⟨a, σ.host b, ct a, ct b⟩)
  | _ => update (update (fun _ => none) (s, false) (some ⟨a, σ.host b, ct a, ct b⟩)) (s, true) (some ⟨b, σ.host a, ct a, ct b⟩)
omit [Fintype K₀] [Inhabited K₀] in
theorem free_path (ha : party (σ.host a) = (π.ends (π.origin s)).2) (hb : party (σ.host b) = (π.ends (π.origin s)).1) (ne : σ.host a ≠ σ.host b)
    (ct : Fin σ.n → κ.CT) : Free party (after s a b ct 0) (s, false) a (σ.host b) ∧ Free party (after s a b ct 1) (s, true) b (σ.host a) :=
  ⟨⟨rfl, hb, ha, ne, fun _ _ e => nomatch e⟩, by simp [after], ha, hb, ne.symm, fun t p e => by
    rcases held_get (T := fun _ => none) (s := (s, false)) (q := ⟨a, σ.host b, ct a, ct b⟩) e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [fun c => ne (congrArg σ.host c), nomatch e]⟩
theorem chance_pos (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) {D : Reader π κ σ O RO Z K Y} {ν : (z : O) → PMF (RO z)}
    (ho : ∀ z, o z ∈ (ν z).support) (ha : party (σ.host a) = (π.ends (π.origin s)).2) (hb : party (σ.host b) = (π.ends (π.origin s)).1)
    (ne : σ.host a ≠ σ.host b) (right : Right κ σ a b)
    (walk : ∀ ct g, ∃ u, Walk (onPath o hashed s a b ct g) D 0 True u) : 0 < chance party F₀ F hashed D (.random ν) := by
  obtain ⟨w, hw, da, db⟩ := right
  let ct (t) := (w.2 t).1
  let k := F₀ (w.2 a).2 (.inr (.inr (π.origin s, false, ct a, ct b))) + F₀ (w.2 b).2 (.inr (.inr (π.origin s, true, ct a, ct b)))
  obtain ⟨u, r⟩ := walk ct fun d x => (F (if d then (F k (.inr (π.label s))).2 else k) (.inl x)).1
  let below : Host (InnerAns κ σ RO Z K (Use π κ σ) Y) Unit := fun y t r t' =>
    Walk (still o) (keyed F hashed F₀ w (fun _ p => (w.2 p.slot).2) y) t r t'
  obtain ⟨f₀, f₁⟩ := free_path ha hb ne ct
  obtain ⟨⟨T, _⟩, r, l, -⟩ := r.sim (h' := atop below (gate party)) (I := fun u T => ¬ T.1.2 ∧ T.1.1 = after s a b ct u)
    (fun y u r u₁ ⟨⟨T, lost⟩, _⟩ ⟨l, sl⟩ m => by
      dsimp only at l sl; subst sl
      rcases y with (z | (_ | t | _) | y) | ⟨c, x⟩
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(_, ()), .ask _ () (.call rfl) (.ret _ _), l, rfl⟩
      · exact m.elim
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(_, ()), .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
      · exact m.elim
      · rcases m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨((_, lost), ()), by simp only [atop, gate, if_pos f₀]; exact .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
        · exact ⟨((_, lost), ()), by simp only [atop, gate, if_pos f₁]; exact .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
      · obtain ⟨rfl, rfl, d, root, rfl⟩ := m
        refine ⟨((after s a b ct 2, lost), ()), ?_, l, rfl⟩
        cases c
        · have e : after s a b ct 2 (s, false) = some ⟨a, σ.host b, ct a, ct b⟩ := by simp [after]
          simp only [atop, gate, root, e, Option.bind_some, Option.map_some]
          refine Walk.ask (h := below) _ () ?_ (.ret _ _)
          show Walk _ (pure (stream F hashed (_ + F₀ (κ.decaps (w.1 (σ.host b)).2 (w.2 b).1) _) s d x)) _ _ _
          rw [db]; exact .ret _ _
        · have e : after s a b ct 2 (s, true) = some ⟨b, σ.host a, ct a, ct b⟩ := by simp [after]
          simp only [atop, gate, root, e, Option.bind_some, Option.map_some]
          refine Walk.ask (h := below) _ () ?_ (.ret _ _)
          show Walk _ (pure (stream F hashed (_ + F₀ (κ.decaps (w.1 (σ.host a)).2 (w.2 a).1) _) s d x)) _ _ _
          rw [da, add_comm]; exact .ret _ _) ((fun _ => none, False), ()) ⟨id, rfl⟩
  have g : Walk below (gated party D) () True () := by
    have := (Walk.serve r).map fun r => r.1 ∧ ¬ r.2.2
    rwa [show (True ∧ ¬ T.2) = True from eq_true ⟨trivial, l⟩] at this
  rw [chance, real_eq]
  exact Walk.pos ho (.draw w hw g.via)
end MoulinUnaided.Crossed
