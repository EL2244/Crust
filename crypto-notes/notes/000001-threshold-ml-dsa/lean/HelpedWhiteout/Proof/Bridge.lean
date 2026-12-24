import HelpedWhiteout.Proof.BridgeEnd
/-! # From the game with hidden keys and strict tags to the sessions -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function Plan
open scoped ENNReal
namespace Bridge
section Draws
variable {Z α β γ δ : Type} {V : Z → Type} {g : (z : Z) → V z} {P : α → β → Prop} {f : δ → Prog Z V α}
theorem Tied.draw_bind {μ : PMF γ} {ν : γ → PMF δ} {f' : γ → Prog Z V β} (h : ∀ c, Tied g P (.draw (ν c) f) (f' c)) :
    Tied g P (.draw (μ >>= ν) f) (.draw μ f') := fun F F' e => by
  rw [show fixed g (.draw (μ >>= ν) f) = fixed g (.draw μ fun a => .draw (ν a) f) from PMF.bind_bind ..]
  exact Tied.draw (fun c _ => h c) F F' e
theorem Tied.draw_pure {a : δ} {q : Prog Z V β} (h : Tied g P (f a) q) : Tied g P (.draw (Pure.pure a) f) q := fun F F' e => by
  rw [show fixed g (.draw (Pure.pure a) f) = fixed g (f a) from PMF.pure_bind ..]
  exact h F F' e
theorem Tied.le {p q : Prog Z V Bool} (h : Tied g Implies p q) : fixed g p true ≤ fixed g q true := by
  have e (μ : PMF Bool) : avg μ (fun b => PMF.pure b true) = μ true := (bind_true ..).symm.trans (by rw [PMF.bind_pure])
  rw [← e, ← e]
  refine h _ _ fun a b i => ?_
  cases a
  · simp
  · rw [i rfl]
theorem lazy_tied [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p q : Prog Z V Bool} (h : ∀ g, Tied g Implies p q) :
    lazy ν p (fun _ => none) true ≤ lazy ν q (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p q (pure false) 1 0 fun g => by
    rw [one_mul, add_zero]; exact (h g).le.trans le_self_add
end Draws
variable {G : Setting} {w : ℕ} {g : Table G}

instance (z : Side G ⊕ Sessions.Point G) : Countable (Both G z) := by cases z <;> infer_instance
/-- What the adversary gets. -/
def Drawn.input (c : Drawn G) : Input G := ⟨c.a, c.t, fun i => if i ∈ G.C then c.F i else 0, fun e => if Known e then c.key e else 0⟩
/-- The digest of the key, then the adversary's moves. -/
def whole (𝒜 : Adversary G w) (i : Input G) : Code G (Output w × Mem G) :=
  hashH (PK.of i.a i.t).encode >>= fun o => moves (take 64 o) (𝒜 i) .start
theorem left_eq (E : Event G w) (𝒜 : Adversary G w) (i : Input G) (s : Secrets G) :
    ((strict (judged E 𝒜) i).serve hiddenHost s >>= fun r => pure r.1) =
      (whole 𝒜 i).serve leftHost ([], s) >>= fun r => Prod.fst <$> (judge E i r.1.1 r.1.2).serve leftHost r.2 := by
  have e : judged E 𝒜 i = whole 𝒜 i >>= fun r => judge E i r.1 r.2 := by rw [judged, desk_run, whole, LawfulMonad.bind_assoc]
  rw [← _root_.map_bind, ← serve_seq leftHost (whole 𝒜 i) fun r => judge E i r.1 r.2, ← e, leftHost, Law.serve_serve, strict, serve_map,
    bind_pure_comp, Functor.map_map, Functor.map_map]
theorem right_eq (𝒜 : Adversary G w) (i : Input G) (t : Right G) :
    (((desk fun _ f _ => pure f).run 𝒜 i).serve rightHost t >>= fun r => rightEnd r.1 r.2.2) =
      (whole 𝒜 i).serve rightHost t >>= fun r => rightEnd r.1.1 r.2.2 := by
  have e : (desk fun _ f _ => pure f).run 𝒜 i = Prod.fst <$> whole 𝒜 i := by rw [desk_run, whole, _root_.map_bind]; rfl
  rw [e, serve_map, bind_map_left]
theorem tied_whole (facts : Book.Facts) (lasting : Lasting) (𝒜 : Adversary G w) (c : Drawn G) : Tied g Implies
    ((strict (judged (fun f ok x s => Counted f ok x s ∧ Apart s ∧ Fresh s) 𝒜) c.input).serve hiddenHost ⟨c.a.2, c.F, c.key, 0⟩ >>=
      fun r => pure r.1)
    (((desk fun _ f _ => pure f).run 𝒜 c.input).serve rightHost (c.right [] ⟨0, .empty, 0⟩) >>= fun r => rightEnd r.1 r.2.2) := by
  rw [left_eq, right_eq]
  refine Tied.bind ?_ fun _ _ => tied_end c.input rfl rfl
  rw [whole, serve_seq, serve_seq, hashH, serve_call, serve_call]
  erw [left_ask (c := c) (l := []) (J := ⟨0, .empty, 0⟩), right_ask]
  rw [bind_map_left, bind_map_left]
  exact Tied.bind (P := Eq) (fun _ _ e => avg_le_avg fun a _ => e a a rfl) fun o _ e => e ▸ tied_moves lasting _ _ facts [] .start
end Bridge
open Bridge
theorem Plan.bridges_of (facts : Book.Facts) (lasting : Lasting) : Bridges := fun G _ _ w 𝒜 => by
  rw [sharp, hidden, front, Sessions.game, comp_on, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine lazy_tied _ fun g => ?_
  exact .draw_bind fun a => .draw_bind fun s => .draw_bind fun u => .draw_bind fun key => .draw_pure
    (tied_whole facts lasting 𝒜 ⟨a, image a.2 s, shares (modp s.1) u, key⟩)
end HelpedWhiteout
