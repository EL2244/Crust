import Rime.Counted.Proof.Laws.Base
import Rime.Counted.Proof.Laws.Front
import Rime.Counted.Proof.Laws.Mean
open Common.Hop Cost Cost.Tight Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime.Counted.Library.Programs (split Returns worth worth_bind worth_map worth_each lazy_each lazy_call mean_side split_host split_first split_last step_same limit_same)
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif call each sample)
open Rime.Shake (spot Hash)
open Rime.Wide (Spot Full Poly fill ntt intt rej)
open scoped ENNReal
section
variable {I Q α β γ σ τ Q' Z Z' Z₁ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {V₁ : Z₁ → Type}
theorem twinOn {ν : (z : Z') → PMF (V' z)} {r r' : (z : Z) → Prog Z' V' (V z)} {P : Z → Prop}
    (e : ∀ (F : (z : Z') → V' z) z, P z → ∃ v, worth F (r z) = some v ∧ worth F (r' z) = some v)
    (p : Prog (Q' ⊕ Z) (Two R' V) β) : Within (Side P) p → Even ν (Sound ν) (p.via (Library.Programs.through r)) (p.via (Library.Programs.through r')) := by
  induction p with
  | ret => exact fun _ => .refl _
  | draw l k ih =>
    exact fun w _ _ h φ f T s H => (mean_draw ..).trans ((avg_same _ fun b hb => ih b (w b hb) _ _ h φ f T s H).trans (mean_draw ..).symm)
  | ask x k ih =>
    refine fun w => Even.bind grows_sound ?_ (leaves_true _) fun a _ => ih a (w.2 a)
    rcases x with x | z
    · exact .refl _
    · exact fun _ _ h φ k T s H => mean_value (fun F m => (e F z w.1).imp fun v c => ⟨(Returns.side c.1).value, (Returns.side c.2).value⟩) k H
theorem even_run {ν : (z : Z) → PMF (V z)} {J} (g : Grows ν J) {h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)}
    {h' : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)} {m : σ → τ} {Inv : σ → Prop} {f : Prog (Q' ⊕ Z) (Two R' V) (I × σ)}
    {l : α → σ → Prog (Q' ⊕ Z) (Two R' V) β} {l' : α → τ → Prog (Q' ⊕ Z) (Two R' V) β} (u : Leaves (Inv ·.2) f)
    (k : ∀ x s, Inv s → Leaves (Inv ·.2) (h x s)) (e : ∀ x s, Inv s → Even ν J (h' x (m s)) ((fun r => (r.1, m r.2)) <$> h x s))
    (v : ∀ a s, l' a (m s) = l a s) (A : I → Prog Q R α) :
    Even ν J (((fun r => (r.1, m r.2)) <$> f) >>= fun y => (A y.1).serve h' y.2 >>= fun r => l' r.1 r.2)
      (f >>= fun y => (A y.1).serve h y.2 >>= fun r => l r.1 r.2) := by
  simp only [map_eq, seq_eq, bind_bind, Prog.bind]
  refine (Even.refl f).bind g u fun y c => ((Even.serve g k e _ _ c).left _).trans (.of_eq ?_)
  simp only [map_eq, bind_bind, Prog.bind, v]
theorem right_join (g : (z : Z) → Prog Z₁ V₁ (V z)) (g' : (z : Z') → Prog Z₁ V₁ (V' z)) (p : Prog (Q' ⊕ Z') (Two R' V') β) :
    (right (V₀ := V) p).via (Library.Programs.through (join g g')) = p.via (Library.Programs.through g') := by
  rw [right_eq, through_through]
  exact congrArg (fun r => p.via (Library.Programs.through r)) (funext fun z => call_via (join g g') (.inr z))
theorem both_join (g : (z : Z) → Prog Z₁ V₁ (V z)) {Z₂ : Type} {V₂ : Z₂ → Type} (k : (z : Z₂) → Prog Z' V' (V₂ z)) (g' : (z : Z') → Prog Z₁ V₁ (V' z)) :
    (fun z => (both call k z).via (join g g')) = join g fun z => (k z).via g' := funext fun
  | .inl z => by simp only [both, call_via, join]
  | .inr z => by simp only [both, _root_.Cost.via_via, call_via, join]
theorem leaves_via {P : β → Prop} {g : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R β} (h : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (p := g x) (leaves_true _) fun r _ => ih r (h r)
theorem valueBy_side (F : (z : Z) → V z) (p : Prog Z V β) : valueBy F (p.via fun y => call (R := Two R' V) (.inr y)) = worth F p := by
  induction p with
  | ret => rfl
  | draw => rfl
  | ask x k ih => exact ih _
end
variable (x : Caps) {I' Q' α' : Type} {R' : Q' → Type}
def frontBack : (z : Bytes ⊕ Spot ⊕ Bytes) → Deep x (Tops x z)
  | .inl y => call (R := FineV x) (.inl (.xof y)) | .inr (.inl p) => call (R := FineV x) (full x true p) | .inr (.inr y) => call (R := FineV x) (.inl (.str y))
variable {x} {X : Chain x I' R' α'} [Merges x X.V] {at₀ : X.σ → Option Key} {ρ₀ : Option Key} {A : Mat} {i : I'} {Inv : X.σ → Prop}
abbrev deep (X : Chain x I' R' α') [Merges x X.V] (ρ₀) (z) (s : X.σ) := ((merged x X).host z s).via (Library.Programs.through (back x ρ₀))
abbrev atop' (X : Chain x I' R' α') [Merges x X.V] (ρ₀) (z) (s : Unit × X.σ) :=
  (((front x).comp (merged x X)).host z s).via (Library.Programs.through (join (frontBack x) (back x ρ₀)))
theorem over_move (y s) : atop' X ρ₀ (.inr y) s = (fun r => (r.1, (), r.2)) <$> deep X ρ₀ (.inr y) s.2 := by
  have : atop' X ρ₀ (.inr y) s = Prog.via (Library.Programs.through (join (frontBack x) (back x ρ₀))) (((right ((merged x X).host (.inr y) s.2)).bind
    fun r => .ret ((r.1, ()), r.2)).bind fun r => .ret (r.1.1, r.1.2, r.2)) := rfl
  simp only [this, map_eq, _root_.Cost.via_bind, bind_bind, Prog.bind, Prog.via, right_join]; rfl
theorem over_str (y s) : atop' X ρ₀ (.inl (.inr y)) s = (deep X ρ₀ (.inl (x.C.sort y)) s.2).bind fun r =>
    .ask (.inr (.inl (.str y))) fun u => .ret (x.C.fill _ r.1 u, (), r.2) := by
  have : atop' X ρ₀ (.inl (.inr y)) s = Prog.via (Library.Programs.through (join (frontBack x) (back x ρ₀))) (((right ((merged x X).host (.inl (x.C.sort y)) s.2)).bind
    fun r => .ask (.inr (.inl (.inr (.inr y)))) fun u => .ret ((x.C.fill _ r.1 u, ()), r.2)).bind fun r => .ret (r.1.1, r.1.2, r.2)) := rfl
  simp only [this, _root_.Cost.via_bind, bind_bind, right_join]; rfl
theorem over_spot (p s) : atop' X ρ₀ (.inl (.inl (spot p))) s = (deep X ρ₀ (.inl (.a p.1)) s.2).bind fun r =>
    .ask (.inr (full x true p)) fun u => .ret (Wide.fill (ntt (r.1 p.2.1 p.2.2)) u.1, (), r.2) := by
  have e : (front x).host (.inl (.inl (spot p))) () = .ask (.inl (.inl (.a p.1))) fun A => .ask (.inr (.inr (.inl p))) fun u =>
      .ret (Wide.fill (ntt (A p.2.1 p.2.2)) u.1, ()) := by dsimp only; rw [dif_pos ⟨p, rfl⟩, choose_spot]
  have : atop' X ρ₀ (.inl (.inl (spot p))) s = Prog.via (Library.Programs.through (join (frontBack x) (back x ρ₀)))
    ((((front x).host (.inl (.inl (spot p))) ()).serve ((merged x X).inner (Tops x)) s.2).bind fun r => .ret (r.1.1, r.1.2, r.2)) := rfl
  rw [this, e]
  change Prog.via _ (((right ((merged x X).host (.inl (.a p.1)) s.2)).bind _).bind _) = _
  simp only [_root_.Cost.via_bind, bind_bind, right_join]; rfl
theorem over_xof {y} (h : ¬ ∃ p, spot p = y) (s) : atop' X ρ₀ (.inl (.inl y)) s = .ask (.inr (.inl (.xof y))) fun u => .ret (u, s) := by
  have e : (front x).host (.inl (.inl y)) () = .ask (.inr (.inl y)) fun r => .ret (r, ()) := by dsimp only; rw [dif_neg h]
  have : atop' X ρ₀ (.inl (.inl y)) s = Prog.via (Library.Programs.through (join (frontBack x) (back x ρ₀)))
    ((((front x).host (.inl (.inl y)) ()).serve ((merged x X).inner (Tops x)) s.2).bind fun r => .ret (r.1.1, r.1.2, r.2)) := rfl
  rw [this, e]; rfl
variable (H : Ready x X at₀ ρ₀ A i Inv)
include H
theorem over_keeps (z) (s : Unit × X.σ) (c : Inv s.2) : Leaves (Inv ·.2.2) (atop' X ρ₀ z s) := by
  rcases z with (y | y) | y
  · rcases Classical.em (∃ p, spot p = y) with ⟨p, rfl⟩ | h
    · rw [over_spot]; exact leaves_bind (leaves_via (H.still _ _)) fun r e _ => by rw [← e] at c; exact c
    · rw [over_xof h]; exact fun _ => c
  · rw [over_str]; exact leaves_bind (leaves_via (H.still _ _)) fun r e _ => by rw [← e] at c; exact c
  · rw [over_move]; exact leaves_bind (leaves_via (H.moves y _ c)) fun _ => id
theorem flat_even (lay) {P : Wide.Patch} {T₀} (t : ∀ F, Over F T₀ → worth F (keptAt x A ρ₀) = some P) (z) (s : Unit × X.σ) (c : Inv s.2) :
    Even (fineLaw x) (Past (fineLaw x) T₀) (((flat' x X lay (fat x X at₀)).host z (s.2, P)).via (Library.Programs.through (back x ρ₀)))
      ((fun r => (r.1, r.2.2, P)) <$> atop' X ρ₀ z s) := by
  rcases z with (y | y) | y
  · change Even _ _ (Prog.via _ ((·, s.2, P) <$> fat x X at₀ (s.2, P) (.inl y))) _
    rw [fat]
    rcases Classical.em (∃ p, spot p = y) with ⟨p, rfl⟩ | h
    · rw [over_spot]
      refine Even.value fun F _ o => ?_
      have a := (((Returns.through (worth_back x ρ₀ F) (H.mat p.1 s.2 _ c)).bind (k := fun r => .ask (.inr (full x true p)) fun u =>
        .ret (Wide.fill (ntt (r.1 p.2.1 p.2.2)) u.1, (), r.2)) (.own .ret)).map fun r => (r.1, r.2.2, P)).value
      refine ⟨_, ?_, a⟩
      rcases Classical.em (ρ₀ = some p.1) with e | e
      · have u : ∃ q, spot q = spot p ∧ at₀ s.2 = some q.1 := ⟨p, rfl, (H.kept _ c).trans e⟩
        have w := (t F o).symm.trans (kept_worth x ρ₀ A F)
        rw [dif_pos u, spot_inj u.choose_spec.1, if_pos e, Option.some.inj w, e]; rfl
      · rw [dif_neg fun ⟨q, a, b⟩ => e (by rw [← H.kept _ c, b, spot_inj a]), if_neg e]
        refine (Returns.through (worth_back x ρ₀ F) ((Returns.own (z := Piece.xof (spot p)) (k := .ret) .ret).map (·, s.2, P))).value.trans ?_
        dsimp only
        rw [entry_back, backOf_spot, show decide (ρ₀ ≠ some p.1) = true from decide_eq_true e]
    · rw [over_xof h, dif_neg fun ⟨q, a, _⟩ => h ⟨q, a⟩]
      refine .of_eq ?_
      change Prog.bind (Prog.via _ (back x ρ₀ (.xof y))) _ = _
      rw [back, dif_neg h]; rfl
  · rw [over_str]
    have e : ((flat' x X lay (fat x X at₀)).host (.inl (.inr y)) (s.2, P)).via (Library.Programs.through (back x ρ₀)) =
        ((back x ρ₀ (.str y)).via fun w => call (R := Two R' (FineV x)) (.inr w)).bind fun o =>
          (deep X ρ₀ (.inl (x.C.sort y)) s.2).bind fun r => .ret (x.C.fill _ r.1 o, s.2, P) := by
      exact congrArg (Prog.bind _) (funext fun o => (congrArg (Prog.via _) (bind_bind _ _ _)).trans (_root_.Cost.via_bind _ _ _))
    rw [e]
    refine Even.trans ?_ (.of_eq (bind_bind _ _ _).symm)
    refine ((Even.swap (fun F => by rw [valueBy_side, worth_back]; nofun) _).mono fun _ h => h.1).trans
      ((Even.refl _).bind (grows_past _) (leaves_via (H.still _ s.2)) fun r e => Even.value fun F _ _ => ⟨_, rfl, ?_⟩)
    rw [fill_fill, ← e]; rfl
  · rw [over_move]
    refine .of_eq ((_root_.Cost.via_bind _ _ _).trans (Eq.symm ?_))
    exact bind_bind _ _ _
end Rime.Counted.Laws
