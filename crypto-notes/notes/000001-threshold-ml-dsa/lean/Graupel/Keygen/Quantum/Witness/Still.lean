import Graupel.Keygen.Quantum.Witness.Idle
import Graupel.Keygen.Quantum.Witness.Committees
/-! # The adversary that makes no move meets the premise of the sizes, for one committee and for a list -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Claim.Witness
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire
section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → Bool} {P : α → Prop}
theorem still' {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {s} (u : Ends (fun _ => true) P p) : Ends c P (Prod.fst <$> p.serve g s) :=
  (Ends.serve (c := fun _ => true) (B := fun _ => True) (fun _ _ e => nomatch e) u trivial).map fun _ e => e.1
theorem via' {g : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α} (u : Ends (fun _ => true) P p) : Ends c P (p.via g) :=
  Ends.via (c := fun _ => true) (fun _ e => nomatch e) u
theorem pass' {I I' α' : Type} {P' : α' → Prop} (L : Layer I R α I' R' α') (g : α → α')
    (first : ∀ j, Law.Calls (onBelow c) (L.first j) 0) (last : ∀ a s, L.last a s = pure (g a)) (k : ∀ a, P a → P' (g a)) {A : I → Prog Q R α}
    (a : ∀ i, Ends (fun _ => true) P (A i)) (j) : Ends c P' (L.run A j) :=
  Mute.run (c := fun _ => true) (B := fun _ => True) ⟨fun j => .of_calls (first j), fun _ _ e => (nomatch e), fun a s e _ => (last a s).symm ▸ k a e⟩ a j
end
section
open Moulin.Engine (Setup Face After Rules Crs Mode Top Mid)
open MoulinUnaided.Engine.Shared (Naming under trapdoors)
variable {G : Setup} {F : Face G} {α ι β : Type} {K : After F α} {ν : Naming G} {ρ : Rules G} {B : K.σ → Prop} {f : α}
theorem ends_under' (init : Ends (fun _ => false) (B ·.2) K.init) (last : ∀ s, B s → Ends (fun _ => false) (· = false) (K.last f s))
    (pre : ι → Moulin.Engine.M β) (g : β → _ → Crs ν.N × Mode F) (accept) {A} (a : ∀ i, Ends (fun _ => true) (· = f) (A i)) (j) : Ends (fun _ => false) (· = false)
      ((under ν ρ K pre (fun b => trapdoors ν >>= fun π => pure (g b π)) accept).run A j) := by
  have low {γ : Type} {P : γ → Prop} {p : Prog K.Z K.V γ} (u : Ends (fun _ => false) P p) : Ends (onBelow fun _ => false) P (Hop.lower p) :=
    u.via fun z _ => ends_ask (x := Sum.inr z) (k := .ret) rfl fun _ => trivial
  have mute : Mute (under ν ρ K pre (fun b => trapdoors ν >>= fun π => pure (g b π)) accept) (fun _ => true) (fun _ => false)
      (fun t => B t.2.2) (· = f) (· = false) := by
    refine ⟨fun j => low ((ends_all (fun _ => rfl) _).bind fun b _ => init.bind fun y hy => Ends.bind (P := fun r => True ∧ B r.2)
      (Ends.serve (c := fun x => !(x matches .draw ..)) ?_ (.of_calls ?_) hy) fun _ e => by exact e.2), fun _ _ => nofun, fun a t e h => low ?_⟩
    · rintro (x | _ | _) s e h <;> first | exact fun _ _ => h | cases e
    · exact (MoulinUnaided.JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0) fun _ => .pure _
    · subst e; exact (last _ h).map fun _ e => by rw [e]; rfl
  exact mute.run a j
end
section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Links.Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (L : Limits) (n : ℕ) (f : Forgery types) {B : Cutting J loads F 1} (b : ∀ y, Ends (fun _ => true) (· = f) (B y))
attribute [local irreducible] Program.layout Moulin.Engine.crs Engine.Shared.trapdoors
include b
theorem compiled' (y) : Ends (fun _ => true) (· = f) (compiled L B y) :=
  pass' (Early.compiler _ _ J.engine L) id (fun _ => trivial) (fun _ _ => rfl) (fun _ e => e)
    (fun x => still' (Ends.aside (c := fun _ => true) _ (still' (still' (b x))))) y
theorem refuses' {ι β : Type} (pre : ι → Moulin.Engine.M β) (g : β → _ → _) (accept j) : Ends (fun _ => false) (· = false)
    ((Engine.Shared.under (naming L (Program.setup T N C R)) (Program.rules T N C R n) ((Program.draw (many J.late T N C loads F 1) T N C R).after
      Program.layout) pre (fun b => Engine.Shared.trapdoors (naming L (Program.setup T N C R)) >>= fun π => pure (g b π)) accept).run (compiled L B) j) :=
  ends_under' (K := (Program.draw (many J.late T N C loads F 1) T N C R).after Program.layout) (B := fun s => s.1.2 = []) rfl
    (fun ⟨⟨_, _⟩, _⟩ h => by cases h; exact @decide_eq_false _ (_) fun ⟨_, m, _⟩ => nomatch m) pre g accept (compiled' J loads F L f b) j
theorem quiet' (y) : Ends (onBelow Sum.isRight) (fun _ => True) (untied T N C loads F (Late.simulate T N C F (atRun 0 (lowered L n B))) y) := by
  have a (i) : Ends (fun _ => true) (fun _ => True) (lowered L n B i) := by
    rw [lowered]
    exact still' (pass' (P := (· = f)) (Engine.Shared.simulator (F := J.face loads F 1) (naming L (Program.setup T N C R)) (Program.rules T N C R n)) id (fun _ => Layers.calls_inIdeal (c := fun _ => true) (fun _ => rfl)
      (MoulinUnaided.Joined.cnt_crs.bind (m := 0) fun _ => (MoulinUnaided.JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0) fun _ => .pure _))
      (fun _ _ => rfl) (fun _ _ => trivial) (compiled' J loads F L f b) i)
  have b (i) : Ends (fun _ => true) (fun _ => True) (Late.simulate T N C F (atRun 0 (lowered L n B)) i) :=
    pass' (P := fun _ => True) (Late.simulator J.late T N C F) id (fun _ _ _ => trivial) (fun _ _ => rfl) (fun _ _ => trivial) (fun _ => Ends.aside (c := fun _ => true) _ (still' (a ()))) i
  have c (i) := pass' (P := fun _ => True) (P' := fun _ => True) (c := onBelow Sum.isRight) (toIdeal T N C loads F) id (Counting.first_calls T N C loads F (j := 0) fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => trivial) b i
  generalize Late.simulate T N C F _ = X at c
  rw [untied, tied]
  exact @ends_reseeded E F T N _ c _ y
attribute [local irreducible] Ends Layer.run in
theorem idle' (few : L.tries < 2 ^ 80) : Zero L n B := by
  have cover : ((naming L (Program.setup T N C R)).cover.card : ℝ) ≤ 2 ^ 87 := by
    have : (naming L (Program.setup T N C R)).cover.card ≤ 2 ^ 87 :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    exact_mod_cast this
  have u := quiet' J loads F L n f b
  refine ⟨?_, ?_, no_outer C u, no_machinery C u, no_core C u⟩
  · rw [Engine.Shared.trapdoorTerms, Finset.sum_eq_zero fun _ _ => no_learning fun x => by exact refuses' J loads F L n f b _ _ _ x, zero_add]
    exact ⟨by positivity, le_trans (by gcongr) (by norm_num : (128 * 2 ^ 87 / 2 ^ 294 : ℝ) ≤ _)⟩
  · have z {ι : Type} (i back) (pre : ι → _) (x) : Ends (fun _ => false) (· = false) ((Engine.Shared.solving (naming L (Program.setup T N C R))
        (Program.rules T N C R n) ((Program.draw (many J.late T N C loads F 1) T N C R).after Program.layout) i back pre).run (compiled L B) x) :=
      refuses' J loads F L n f b _ _ _ x
    rw [Engine.Shared.hidingTerms, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => by
      rw [no_learning (z i b _), Finset.sum_eq_zero fun _ _ => no_learning (z i b _), no_learning (z i b _), no_learning (z i b _)]; simp, zero_add]
    exact ⟨by positivity, le_rfl⟩
end
/-- left keeps an adversary that makes no call idle. -/
theorem left_idle {T N C R} {J : Links.Joint (Program.setup T N C R)} {loads} {E : Evaluator} {F : Primitives E} {Q} {K₀ : Type} {κ : Capsule K₀} {σ : Slots}
    [AddCommGroup Graupel.Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) (G) {A : Game.Adversary J loads F Q κ σ} {f}
    (a : ∀ y, Ends (fun _ => true) (· = f) (A y)) (y) : Ends (fun _ => true) (· = f) (left party G A y) :=
  fun _ _ => still' (via' (still' (via' (still' (still' (a y))))))
/-- **The adversary of Secure that makes no move meets Zero.** -/
def Still : Prop := ∀ T N C R (J : Links.Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) (K₀ : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup Graupel.Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G (L : Limits) n f, L.tries < 2 ^ 80 →
  Zero L n (left party G (fun _ => pure f : Game.Adversary J loads F 1 κ σ))
theorem unmoved : Still := fun _ _ _ _ J loads _ F _ _ _ _ _ _ party G L n f few => idle' J loads F L n f (left_idle party G fun _ => stop rfl) few
end Graupel.Keygen.Quantum.Claim.Witness
namespace Graupel.Keygen.Quantum.Committees.Witness
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire Claim.Witness
theorem reach_idle {c : Committee} {l : List Committee} {f} : ∀ (p : List Committee) (A : (all (p ++ c :: l)).Adversary),
    (∀ y, Ends (fun _ => true) (· = f) (A y)) → ∀ y, Ends (fun _ => true) (· = f) (reach p A y)
  | [], _, a => fun y => pass' ((system c).left (all l)) id (fun _ _ _ => trivial) (fun _ _ => rfl) (fun _ e => e) a y
  | c' :: p, _, a => reach_idle p _ fun y => pass' ((system c').right (all (p ++ c :: l))) id (fun _ _ _ => trivial) (fun _ _ => rfl) (fun _ e => e) a y
/-- **The premise of Sized is met** on each list of committees with one session, at most 128 runs and fewer than 2 ^ 80 tries. -/
def Zeros : Prop := ∀ (l : List Committee) f, (∀ c ∈ l, c.n ≤ 128 ∧ c.Q = 1 ∧ c.L.tries < 2 ^ 80) →
  ∀ c p l' (e : l = p ++ c :: l'), ZeroAt c (reach p (e ▸ (fun _ => pure f : (all l).Adversary)))
theorem zeros : Zeros := by
  intro l f u c p l' e
  subst e
  obtain ⟨a, b, t⟩ := u c (by simp)
  have w := reach_idle (c := c) (l := l') (f := f) p (fun _ => pure f) fun _ => stop rfl
  generalize reach p _ = B at w ⊢
  obtain ⟨T, N, C, R, J, loads, E, F, Q, L, n, K₀, κ, σ, party, G, Φ⟩ := c
  have e2 : Q = 1 := b
  subst e2
  exact ⟨a, rfl, idle' J loads F L n f (left_idle party G fun y => fun _ _ => via' (w _)) t⟩
end Graupel.Keygen.Quantum.Committees.Witness
