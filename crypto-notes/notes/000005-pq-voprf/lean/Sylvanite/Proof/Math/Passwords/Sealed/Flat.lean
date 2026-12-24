import Sylvanite.Spec.Math.Passwords.Sealed.Flat
import Sylvanite.Proof.Math.Passwords.Yard.PlaysKit
import Sylvanite.Proof.Math.Passwords.LimitKit
/-! Games, and layers over games, as one kind of machine; machines that agree until something bad happens. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Privacy
open Sylvanite.Comp hiding pure
variable {Leak G G' K St SK α β γ δ : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}

theorem lift_ge {Φ : α → β → Prop} {p p'} (h : Lift Φ 0 p p') {E : α → Prop} {E' : β → Prop}
    (hE : ∀ a b, Φ a b → E' b → E a) : Pr p' E' ≤ Pr p E := by
  have a := h.pr_le (E := (¬ E ·)) (E' := (¬ E' ·)) fun a b x n y => n (hE a b x y)
  have u {ι} (q : PMF ι) (F : ι → Prop) : Pr q F + Pr q (¬ F ·) = 1 := Pr_add_not q F
  rw [add_zero] at a
  exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top one_ne_top (Pr_le_one p' (¬ E' ·)))).1
    (((u p' E').trans (u p E).symm).le.trans (add_le_add le_rfl a))

structure Flat (G : Type) (RG : G → Type) (K St SK : Type) where
  σ : Type
  init : σ
  step : ∀ q, σ → Hushed K St SK (RG q × σ)

def Game.flat (g : Game G RG α) (s : g.σ K St SK) : Flat G RG K St SK := ⟨_, s, fun q s => aloud (g.step q s)⟩
def Cast.flat (C : Cast G RG G' RG') (g : Game G RG α) (t : g.σ K St SK) : Flat G' RG' K St SK :=
  ⟨C.ω K St SK × g.σ K St SK, (C.init, t), fun q s => (fun o => (o.1.1, o.1.2, o.2)) <$> (C.step q s.1).sim (Act.over g) s.2⟩

variable (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

noncomputable def Flat.replies (F : Flat G RG T.CK T.St T.SK) : ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit),
    F.σ × List Leak → M.Prog (Adv.R M Leak RG q × F.σ × List Leak)
  | .inl q, s => (·, s) <$> Comp.ask q
  | .inr (.inl q), s => hon ((fun o => (o.1.1, o.1.2, o.2)) <$> (F.step q s.1).sim (hush T hard) s.2)
  | .inr (.inr _), s => pure (s.2, s)

/-- The probability that the output and the last state have `E`. -/
noncomputable def Flat.pr (F : Flat G RG T.CK T.St T.SK) (A : Adv M Leak G RG α) (E : α → F.σ → Prop) : ℝ≥0∞ :=
  Pr (M.run (A.sim (F.replies T hard) (F.init, []))) fun o => E o.1 o.2.1

theorem Flat.pr_or (F : Flat G RG T.CK T.St T.SK) (A : Adv M Leak G RG α) (E E') :
    F.pr T hard A (fun a s => E a s ∨ E' a s) ≤ F.pr T hard A E + F.pr T hard A E' := Pr_or ..
theorem Flat.pr_mono (F : Flat G RG T.CK T.St T.SK) (A : Adv M Leak G RG α) {E E'} (h : ∀ a s, E a s → E' a s) :
    F.pr T hard A E ≤ F.pr T hard A E' := Pr_mono _ fun _ _ => h _ _

theorem hush_aloud (c : Hon T.CK T.St T.SK α) (l) : (aloud c).sim (hush T hard) l = c.sim (world T hard) l := by
  induction c generalizing l with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun x => ih x l)
  | query q k ih => exact bind_congr fun x => ih _ _

theorem Game.flat_play {g : Game G RG α} {s} (hi : g.init = pure s) (A : Adv M Leak G RG α) :
    g.still.play T hard A true = (g.flat s).pr T hard A (g.judge · ·) := by
  rw [Game.play_whole, run_map', ← pr_true_eq, Privacy.Pr_map, Flat.pr, Game.whole, show g.still.init = pure s from hi]
  congr 2
  simp only [pure_def, sim_pure, hon_pure, pure_bind']
  congr 1; funext q s
  rcases q with _ | _ | _
  exacts [rfl, by simp only [Game.replies, Flat.replies, Game.flat, hush_aloud], rfl]

theorem Cast.flat_play (C : Cast G RG G' RG') {g : Game G RG β} {t} (hi : g.init = pure t) (A : Adv M Leak G' RG' α)
    (f : α × C.ω T.CK T.St T.SK → β) :
    g.still.play T hard (f <$> C.full T hard A) true = (C.flat g t).pr T hard A fun a s => g.judge (f (a, s.1)) s.2 := by
  rw [Game.play_mapped, run_map', ← pr_true_eq, Privacy.Pr_map, Flat.pr]
  have L : Lift (fun o o' => o.1 = (o'.1, o'.2.1.1) ∧ o.2.1 = o'.2.1.2) 0 (M.run (g.still.whole T hard (C.full T hard A)))
      (M.run (A.sim ((C.flat g t).replies T hard) ((C.flat g t).init, []))) := by
    refine run_lift_of fun τ => ?_
    simp only [Game.whole, hi, pure_def, sim_pure, hon_pure, pure_bind', Cast.full, Comp.run_sim_prune]
    generalize ([] : List Leak) = l
    have e₀ : (Comp.ask (R := Adv.R M Leak RG) (.inr (.inr ())) >>= fun l => (fun o => (o.1, o.2.1)) <$>
        A.sim (C.handler T hard) (C.init, l, l.length)).sim (g.still.replies T hard) (t, l) =
        Prod.map (fun o => (o.1, o.2.1)) id <$>
          (A.sim (C.handler T hard) (C.init, l, l.length)).sim (g.still.replies T hard) (t, l) := by
      simp only [sim_bind, sim_ask, sim_map]; rfl
    rw [e₀, sim_sim, run_map, run_map, run_sim, run_sim]
    simp only [PMF.map_comp]
    refine Lift.map_iff ((Comp.run_lift_zero (fun x y => y.1.1 = (x.1.1.1, x.1.2.1) ∧ x.1.1.2 = (y.1.2, x.1.2.2.length) ∧
      x.2 = y.2) ?_ A ⟨rfl, rfl, rfl⟩).mono (fun _ _ x => ?_) le_rfl)
    swap
    · obtain ⟨a, b, -⟩ := x
      simp only [Function.comp, Prod.map, id, a, b, and_self]
    rintro (q | q | q) ⟨⟨⟨w, z⟩, s', l⟩, t'⟩ ⟨⟨s, L⟩, t⟩ ⟨r, hz, ht⟩ <;> dsimp only at r hz ht <;> subst r hz ht
    · simp only [Comp.compose, Cast.handler, Game.replies, Flat.replies, sim_map, sim_ask, run_map, run_ask, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
    · simp only [Comp.compose, Cast.handler, Flat.replies, Cast.flat, sim_map, run_map, hon_map, PMF.map_comp]
      refine Lift.map_iff ((bis_lift (acts_bis T hard (M := M) g (C.step q w) L s' l) M.step t').mono ?_ le_rfl)
      rintro x z ⟨⟨h5, h6, h7⟩, h8⟩
      exact ⟨congrArg Prod.fst h5, by simp [← h5, ← h7], h6, h8⟩
    · simp only [Comp.compose, Cast.handler, Flat.replies, pure_def, sim_pure, map_def, pure_bind', run_pure,
        PMF.pure_map]
      exact Lift.pure ⟨rfl, rfl, rfl, rfl⟩
  exact le_antisymm ((L.pr_le fun a b x y => by rw [← x.1, ← x.2]; exact y).trans_eq (add_zero _))
    (lift_ge L fun a b x y => by rw [x.1, x.2]; exact y)

variable {T hard} in
theorem Cast.Costs.full {C : Cast G RG G' RG'} {a x y} (c : C.Costs a x y T.CK T.St T.SK) {v : M.E ⊕ Bytes → ℕ}
    (p : Affords T hard (fun b => v (.inr b)) a) {A : Adv M Leak G' RG' α} {n}
    (h : A.Cost (Sum.elim v (Sum.elim y fun _ => 0)) n) :
    (C.full T hard A).Cost (Sum.elim v (Sum.elim x fun _ => 0)) n := by
  have e : ∀ {ι κ} (f : ι → κ) (c : Adv M Leak G RG ι), (f <$> c).prune = f <$> c.prune := fun f c => by
    induction c with
    | pure a => rfl
    | query q k ih => exact congrArg (Comp.query q) (funext ih)
    | sample p k ih => exact congrArg (Comp.sample p) (funext fun _ => ih _)
  refine cost_unmap (f := Prod.fst) ?_
  rw [Cast.full, ← e]
  simpa only [map_bind, Functor.map_map, Cast.adv, Cast.raw] using c.adv p h

/-! ### Until something bad happens -/

/-- The law of the result and the leakage. -/
noncomputable abbrev ev (c : Hushed T.CK T.St T.SK α) (O : Bytes → Block) (l : List Leak) := (c.sim (hush T hard) l).eval O

def Certain (P : α → Prop) (c : Hushed T.CK T.St T.SK α) : Prop := ∀ O l, ∀ o ∈ (ev T hard c O l).support, P o.1
/-- One side ends in `B`, or the other in `B'`, or they end alike. -/
def Till (B : α → Prop) (B' : β → Prop) (Φ : α → β → Prop) (c : Hushed T.CK T.St T.SK α) (c' : Hushed T.CK T.St T.SK β) : Prop :=
  ∀ O l, Lift (fun o o' => B o.1 ∨ B' o'.1 ∨ Φ o.1 o'.1 ∧ o.2 = o'.2) 0 (ev T hard c O l) (ev T hard c' O l)

variable {T hard}
theorem Flat.until {ok} (hM : M.Pointwise ok) {F F' : Flat G RG T.CK T.St T.SK} (Φ : F.σ → F'.σ → Prop) (B : F.σ → Prop)
    (B' : F'.σ → Prop) (init : Φ F.init F'.init) (keep : ∀ q s, B s → Certain T hard (B ·.2) (F.step q s))
    (keep' : ∀ q s, B' s → Certain T hard (B' ·.2) (F'.step q s))
    (step : ∀ q s t, Φ s t → ¬ B s → ¬ B' t →
      Till T hard (B ·.2) (B' ·.2) (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) (F.step q s) (F'.step q t))
    (A : Adv M Leak G RG α) (E E') :
    ((∀ a s a' t, B s ∨ B' t ∨ a = a' ∧ Φ s t → E a s → E' a' t) → F.pr T hard A E ≤ F'.pr T hard A E') ∧
    ((∀ a s a' t, B s ∨ B' t ∨ a = a' ∧ Φ s t → E' a' t → E a s) → F'.pr T hard A E' ≤ F.pr T hard A E) := by
  have key O τ e (t₀ : τ) : Lift (fun o o' => B o.2.1 ∨ B' o'.2.1 ∨ o.1 = o'.1 ∧ Φ o.2.1 o'.2.1) 0
      ((M.at O e t₀).run (A.sim (F.replies (M := M) T hard) (F.init, [])))
      ((M.at O e t₀).run (A.sim (F'.replies (M := M) T hard) (F'.init, []))) := by
    have hF : (M.at O e t₀).Fixed O := Fixed.at e t₀
    have keeps {F : Flat G RG T.CK T.St T.SK} (P : F.σ → Prop) (keep : ∀ q s, P s → Certain T hard (P ·.2) (F.step q s)) (q)
        (s : (F.σ × List Leak) × (M.at O e t₀).σ) (h : P s.1.1) :
        ∀ o ∈ (compose (F.replies (M := M) T hard) (M.at O e t₀).step q s).support, P o.2.1.1 := by
      intro o ho
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      rcases q with q | q | q
      · simp only [Flat.replies, run_map, PMF.mem_support_map_iff] at hx
        obtain ⟨_, -, rfl⟩ := hx; exact h
      · erw [Flat.replies, at_hon, eval_map, PMF.map_comp, PMF.mem_support_map_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx; exact keep q _ h O _ y hy
      · cases (PMF.mem_support_pure_iff ..).1 hx; exact h
    refine run_lift_of fun t => ?_
    rw [run_sim, run_sim]
    refine Lift.map_iff ((run_until_bad (fun x y => Φ x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2) (B ·.1.1) (B' ·.1.1)
      (keeps B keep) (keeps B' keep') ?_ A ⟨init, rfl, rfl⟩).mono
      (fun _ _ x => x.imp_right (.imp_right fun y => ⟨y.1, y.2.1⟩)) le_rfl)
    rintro (q | q | q) ⟨⟨s, l⟩, t⟩ ⟨⟨s', _⟩, _⟩ ⟨r, rfl, rfl⟩ n n'
    · simp only [Comp.compose, Flat.replies, run_map, run_ask, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, r, rfl, rfl⟩)
    · simp only [Comp.compose, Flat.replies, hon_map, run_map, PMF.map_comp]
      refine Lift.map_iff ((hF.lift_hon (step q s s' r n n' O l) t).mono ?_ le_rfl)
      rintro x y ⟨h | h | h, e⟩
      exacts [.inl h, .inr (.inl h), .inr (.inr ⟨h.1.1, h.1.2, h.2, e⟩)]
    · simp only [Comp.compose, Flat.replies, pure_def, run_pure, PMF.pure_map]
      exact Lift.pure (.inr (.inr ⟨rfl, r, rfl, rfl⟩))
  unfold Flat.pr
  constructor <;> intro j <;> refine (hM.pr_le (ε := 0) fun O _ τ e t₀ => ?_).trans_eq (add_zero _)
  · exact (key O τ e t₀).pr_le fun a b => j a.1 a.2.1 b.1 b.2.1
  · exact (lift_ge (key O τ e t₀) fun a b => j a.1 a.2.1 b.1 b.2.1).trans_eq (add_zero _).symm

end Sylvanite.Pw
