import MoulinUnaided.Proof.KeyChain.Top
import MoulinUnaided.Proof.Played.Walk
/-! # A path under made keys -/
noncomputable section
namespace MoulinUnaided.KeyChain
open Classical Function Common Common.Channels MoulinUnaided.Played
variable {O K₀ K X Y Z : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (o : (z : O) → RO z) (s : π.S) (a b : Fin σ.n)

/-- The oracles answer by `o`. One exchange starts, for `s` on the slots `a` and `b`, and from then on the handle `h d` reads the streams `g d`. -/
def onPath (g : Bool → X → Y) (h : Bool → π.H) : Host (OuterAns π κ σ RO Z K X Y) Bool
  | .inl (.inl z), u, r, u' => r = o z ∧ u' = u
  | .inl (.inr (.inl _)), _, _, _ => False
  | .inl (.inr (.inr y)), u, _, u' => y = (s, a, b) ∧ u = false ∧ u' = true
  | .inr (k, x), u, r, u' => u = true ∧ u' = true ∧ ∃ d, k = h d ∧ r = g d x
variable {o s a b} [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → π.Id}
theorem chance_pos (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) {D : Reader π κ σ O RO Z K X Y} {ν : (z : O) → PMF (RO z)}
    (ho : ∀ z, o z ∈ (ν z).support) (free : Free party (fun _ => none) s a b)
    (walk : ∀ g, ∃ h u, (∀ d, π.root (h d) = some (s, d)) ∧ Walk (onPath o s a b g h) D false True u) : 0 < chance party F₀ F D (.random ν) := by
  obtain ⟨w, hw⟩ := (drawAll (κ := κ) (σ := σ)).support_nonempty
  let half (j c z) := F₀ (κ.decaps (w.1 j).2 c) (.inr z)
  let k := half (σ.host a) (w.2 a).1 (.inr (π.origin s, false, (w.2 a).1, (w.2 b).1)) + half (σ.host b) (w.2 b).1 (.inr (π.origin s, true, (w.2 a).1, (w.2 b).1))
  obtain ⟨h, u, root, r⟩ := walk fun d x => read F k d s x
  let ex := exchange (σ := σ) (X := Context π κ σ Z) (fun s => (w.2 s).1) (call (R := RO)) (fun s x => pure (F₀ (w.2 s).2 x))
    fun j c _ x => pure (F₀ (κ.decaps (w.1 j).2 c) x)
  let below : Host (InnerAns κ σ RO Z K (Use π σ X) Y) Unit := fun y t r t' =>
    Walk (fun y t r t' => Walk (still o) (ex y) t r t') (net F (fun j => (w.1 j).1) y) t r t'
  obtain ⟨⟨T, _⟩, r, l, -⟩ := r.sim (h' := atop below (gate party)) (I := fun u T => ¬ T.1.lost ∧ (∀ d x h', T.1.read (keyAt (s, d) (a, b), x) = some h' → h' = h d) ∧
    T.1.slots = if u then update (fun _ => none) s (some (a, b)) else fun _ => none) (fun y u r u₁ ⟨T, _⟩ ⟨l, sv, sl⟩ m => by
      rcases y with (z | y | y) | ⟨k', x⟩
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(T, ()), .ask _ () (.ask _ () (.call rfl) (.ret _ _)) (.ret _ _), l, sv, sl⟩
      · exact m.elim
      · obtain ⟨rfl, rfl, rfl⟩ := m
        have f : Free party T.slots s a b := (show T.slots = fun _ => none from sl) ▸ free
        exact ⟨({ T with slots := update T.slots s (a, b) }, ()), by simp only [atop, gate, if_pos f]; exact .ret _ _, l, sv,
          congrArg (update · s _) sl⟩
      · obtain ⟨rfl, rfl, d, rfl, rfl⟩ := m
        have e : T.slots s = some (a, b) := by rw [show T.slots = _ from sl, if_pos rfl, update_self]
        refine ⟨({ T with read := update T.read (keyAt (s, d) (a, b), x) (h d) }, ()), ?_, l, fun d' x' h' q => ?_, sl⟩
        · simp only [atop, gate, root, e, Option.bind_some, Option.map_some]
          rw [if_pos (by exact sv d x)]
          refine Walk.ask (h := below) (x := Sum.inr ((s, a, b), d, x)) (read F k d s x) () ?_ (.ret _ _)
          exact Walk.ask _ () (Walk.ret _ _) (.ask _ () (Walk.ret _ _) (.ask _ () (Walk.ret _ _) (.ask _ () (Walk.ret _ _) (.ret _ _))))
        · by_cases c : (keyAt (π := π) (s, d') (a, b), x') = (keyAt (s, d) (a, b), x)
          · obtain rfl : d' = d := by cases d <;> cases d' <;> simp_all
            rw [c] at q; simpa using q.symm
          · exact sv d' x' h' ((update_of_ne c ..).symm.trans q)) (.init, ()) ⟨id, fun _ _ _ e => (by cases e), rfl⟩
  have g : Walk below (gated party D) () True () := by
    have := (Walk.serve r).map fun r => r.1 ∧ ¬ r.2.lost
    rwa [show (True ∧ ¬ T.lost) = True from eq_true ⟨trivial, l⟩] at this
  refine Walk.pos ho (.draw w hw ?_)
  show Walk _ ((network party F D _).via ex) _ _ _
  rw [network_eq]
  exact g.via.via
end MoulinUnaided.KeyChain
