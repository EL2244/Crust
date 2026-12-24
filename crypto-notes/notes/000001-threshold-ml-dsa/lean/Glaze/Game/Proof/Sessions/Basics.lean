import Glaze.Game.Proof.Sessions.Stays
/-! # Sessions: couplings that may stop, and what stays true once it holds -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section General
variable {Q α β σ τ : Type} {R : Q → Type}
/-- A coupling may read the support of its right side. -/
theorem coupled_right {Rel : α → β → Prop} {P : β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (h : ∀ b ∈ p'.support, P b) : Coupled (fun a b => Rel a b ∧ P b) 1 0 p p' := fun F F' h1 hF => by
  refine (c F (fun b => if P b then F' b else 1) h1 fun a b r => ?_).trans (le_of_eq ?_)
  · split_ifs with e
    · exact hF a b ⟨r, e⟩
    · exact h1 a
  · congr 2; exact mean_congr _ fun b hb => if_pos (h b hb)
/-- A coupling may read the support of its left side. -/
theorem coupled_left {Rel : α → β → Prop} {P : α → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (h : ∀ a ∈ p.support, P a) : Coupled (fun a b => Rel a b ∧ P a) 1 0 p p' := fun F F' h1 hF => by
  refine le_trans (le_of_eq (mean_congr _ fun a ha => (if_pos (h a ha)).symm)) (c (fun a => if P a then F a else 0) F' (fun a => ?_)
    fun a b r => ?_)
  · split_ifs; exacts [h1 a, zero_le]
  · split_ifs with e; exacts [hF a b ⟨r, e⟩, zero_le]
/-- Any two values of the supports are related. -/
theorem coupled_of_supports {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Rel a b) :
    Coupled Rel 1 0 p p' :=
  (coupled_left (P := (· ∈ p.support)) (coupled_right (P := (· ∈ p'.support)) (Coupled.of_forall (Rel := fun _ _ => True) p
    fun _ _ _ => trivial) fun _ h => h) fun _ h => h).mono (fun a b r => h a r.2 b r.1.2) le_rfl le_rfl
theorem coupled_bind {α' β' : Type} {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF α'}
    {f' : β → PMF β'} (c : Coupled Rel 1 0 p p') (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) :
    Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by simpa using c.bind c₂
/-- A draw on the right alone, or on the left alone. -/
theorem coupled_draw_right {β' : Type} {Rel : α → β' → Prop} {p : PMF α} (q : PMF β) {f' : β → PMF β'}
    (c : ∀ b ∈ q.support, Coupled Rel 1 0 p (f' b)) : Coupled Rel 1 0 p (q.bind f') := fun F F' h1 hF => by
  rw [mean_bind, one_mul, add_zero]
  exact le_mean _ fun b hb => by simpa using c b hb F F' h1 hF
theorem coupled_draw_left {α' : Type} {Rel : α' → β → Prop} (q : PMF α) {f : α → PMF α'} {p' : PMF β}
    (c : ∀ a ∈ q.support, Coupled Rel 1 0 (f a) p') : Coupled Rel 1 0 (q.bind f) p' := fun F F' h1 hF => by
  rw [mean_bind]; exact mean_le _ fun a ha => c a ha F F' h1 hF
/-- One program under two hosts. `Stop` relates states after which nothing is compared, and each host keeps it on its own side.
`Inv` may read how far the program has come, so it is asked only at the calls that the program makes. -/
theorem coupled_run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Stop Inv : σ → τ → Prop}
    (keepL : ∀ x s t, Stop s t → ∀ r ∈ (h x s).support, Stop r.2 t) (keepR : ∀ x s t, Stop s t → ∀ r ∈ (h' x t).support, Stop s r.2)
    (ok : Q → Prop) (step : ∀ x s t, ok x → Inv s t →
      Coupled (fun r r' => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) (hp : Only ok p) {s t} (hs : Inv s t) :
    Coupled (fun r r' => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    exact coupled_bind (coupled_left (P := (· ∈ l.support)) (Coupled.refl l) fun _ h => h) fun b b' e => e.1 ▸ ih b (hp b e.2) hs
  | ask x k ih =>
    refine coupled_bind (step x s t hp.1 hs) fun r r' e => ?_
    rcases e with e | ⟨e, i⟩
    · exact coupled_of_supports fun y hy y' hy' => .inl (lawWith_inv (Inv := fun u => Stop y.2 u) (fun x u => keepR x _ u) _
        (lawWith_inv (Inv := fun u => Stop u r'.2) (fun x u => keepL x u _) _ e y hy) y' hy')
    · have := ih r.1 (hp.2 r.1) i; rwa [e] at this ⊢
/-- After a stop, two different programs may follow. -/
theorem coupled_stopped {Q' : Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}
    {Stop : σ → τ → Prop} (keepL : ∀ x s t, Stop s t → ∀ r ∈ (h x s).support, Stop r.2 t)
    (keepR : ∀ x s t, Stop s t → ∀ r ∈ (h' x t).support, Stop s r.2) (p : Prog Q R α) (p' : Prog Q' R' β) {s t} (e : Stop s t) :
    Coupled (fun r r' => Stop r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p' t) :=
  coupled_of_supports fun y hy y' hy' => lawWith_inv (Inv := fun u => Stop y.2 u) (fun x u => keepR x _ u) _
    (lawWith_inv (Inv := fun u => Stop u t) (fun x u => keepL x u _) _ e y hy) y' hy'
theorem only_true (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
theorem mem_under {Q' : Type} {R' : Q' → Type} {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x u r} :
    r ∈ (under g k x u).support ↔ ∃ y ∈ (lawWith g (k x u.1) u.2).support, (y.1.1, y.1.2, y.2) = r := PMF.mem_support_map_iff ..
end General

variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)
/-- The real run has stopped, and the simulator's state shows the cause. -/
def Halted (L : LeftSt Γ) (R : NowSt U Z) : Prop := ∃ c, L.1.1.2.stop = some c ∧ Carried U Z j K' R c
theorem note_stop (w : Watch Γ) (s s' : Real Γ) (y : Inner Γ) (v : y.Ans) {c} (h : w.stop = some c) : (w.note U s s' y v).stop = some c := by
  rcases y with _ | _ | _ | ⟨i, x⟩
  any_goals first | exact h | simp [Watch.note, Watch.asked, Watch.halt, h]
  cases x <;> first | exact h | simp [Watch.note, Watch.asked, Watch.halt, h]
theorem stop_stays (y : Inner Γ) (L : LeftSt Γ) {c} (h : L.1.1.2.stop = some c) :
    ∀ r ∈ (leftHost U g d a j y L).support, r.2.1.1.2.stop = some c := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := mem_under.1 hr
  obtain ⟨w, hw, hx⟩ := mem_lawWith_seq.1 hx
  obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hw
  have e := note_stop U L.1.1.2 L.1.1.1 v.1.2 y v.1.1 h
  split at hx
  · split at hx
    · split at hx
      · obtain ⟨_, -, hx⟩ := mem_lawWith_seq.1 hx; rw [mem_lawWith_pure.1 hx]; exact e
      · rw [mem_lawWith_pure.1 hx]; exact e
    · rw [mem_lawWith_pure.1 hx]; exact e
  · rw [mem_lawWith_pure.1 hx]; exact e
theorem carried_stays (y : Inner Γ) (R : NowSt U Z) {c} (h : Carried U Z j K' R c) :
    ∀ r ∈ (nowHost U Z g N d a j K y R).support, Carried U Z j K' r.2 c :=
  carried_now U Z j g N d a K K' y R h
theorem halted_left (y : Inner Γ) (L : LeftSt Γ) (R : NowSt U Z) (h : Halted U Z j K' L R) :
    ∀ r ∈ (leftHost U g d a j y L).support, Halted U Z j K' r.2 R :=
  fun r hr => let ⟨c, e, h⟩ := h; ⟨c, stop_stays U j g d a y L e r hr, h⟩
theorem halted_right (y : Inner Γ) (L : LeftSt Γ) (R : NowSt U Z) (h : Halted U Z j K' L R) :
    ∀ r ∈ (nowHost U Z g N d a j K y R).support, Halted U Z j K' L r.2 :=
  fun r hr => let ⟨c, e, h⟩ := h; ⟨c, e, carried_stays U Z j g N d a K K' y R h r hr⟩

end Glaze.Game.Sess
