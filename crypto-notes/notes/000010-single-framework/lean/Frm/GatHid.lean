import Base.Coupling
import Frm.GatCov
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt K Pb L X X₀ M U P O H B A C β : Type}

theorem E_mul_r (d : Dist β) (f : β → Rat) (c : Rat) : d.E (fun x => f x * c) = d.E f * c := by
  rw [E_congr d fun x => Rat.mul_comm (f x) c, E_mul_left, Rat.mul_comm]
theorem pull (D : Dist U) (k : Dist β) (w : U → Rat) (F : U → β → Rat) :
    D.E (fun u => w u * k.E (F u)) = k.E fun b => D.E fun u => w u * F u b := by
  rw [E_congr D fun u => (E_mul_left k (w u) _).symm, E_comm]
theorem le_hidden {R I : Res H B A C} (D : Dist U) (mk : U → P → R.σ) (Rel : P → I.σ → (U → Rat) → Prop)
    (init : ∀ (f : R.σ → Rat) (f' : I.σ → Rat),
      (∀ p t w, Rel p t w → D.E (fun u => w u * f (mk u p)) ≤ D.E w * f' t) → R.init.E f ≤ I.init.E f')
    (hon : ∀ p t w q, Rel p t w → ∀ (f : B × R.σ → Rat) (f' : B × I.σ → Rat),
      (∀ a p' t' w', Rel p' t' w' → D.E (fun u => w' u * f (a, mk u p')) ≤ D.E w' * f' (a, t')) →
      D.E (fun u => w u * (R.hon (mk u p) q).E f) ≤ D.E w * (I.hon t q).E f')
    (adv : ∀ p t w q, Rel p t w → ∀ (f : C × R.σ → Rat) (f' : C × I.σ → Rat),
      (∀ a p' t' w', Rel p' t' w' → D.E (fun u => w' u * f (a, mk u p')) ≤ D.E w' * f' (a, t')) →
      D.E (fun u => w u * (R.adv (mk u p) q).E f) ≤ D.E w * (I.adv t q).E f') : Le 0 R I := fun α T g _ => by
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) p t w, Rel p t w →
      D.E (fun u => w u * (T.run R.sys.step (mk u p)).E fun r => g r.1) ≤ D.E w * (T.run I.sys.step t).E fun r => g r.1 := fun T => by
    induction T with
    | ret x => intro p t w _; simp only [Prog.run, E_pure]; exact le_of_eq' (E_mul_r _ _ _)
    | ask q k ih =>
      intro p t w h; simp only [Prog.run, E_bind]
      cases q with
      | inl q =>
        have e1 := fun s G => sys_inl R s q G
        have e2 := fun s G => sys_inl I s q G
        simp only [id] at e1 e2
        simp only [e1, e2]; exact hon p t w q h _ _ fun a p' t' w' h' => ih _ p' t' w' h'
      | inr q =>
        have e1 := fun s G => sys_inr R s q G
        have e2 := fun s G => sys_inr I s q G
        simp only [id] at e1 e2
        simp only [e1, e2]; exact adv p t w q h _ _ fun a p' t' w' h' => ih _ p' t' w' h'
    | coin d k ih =>
      intro p t w h; simp only [Prog.run, E_bind]
      rw [pull, ← E_mul_left]; exact E_mono _ fun b => ih b p t w h
  rw [E_out, E_out, Rat.add_zero]
  exact init _ _ (key T)
theorem fresh_step [CommRing K] [Mod K O] {D : Dist U} {d : Dist O} (hd : Flat K d) (w : U → Rat) (val : U → O) (sh : O → U → U)
    (pres : ∀ δ (G : U → Rat), D.E (fun u => G (sh δ u)) = D.E G) (hw : ∀ δ u, w (sh δ u) = w u)
    (hv : ∀ δ u, val (sh δ u) = val u + δ) (F : U → O → Rat) (F' : O → Rat)
    (h : ∀ y, D.E (fun u => w u * (Dist.pure (val u)).pmf y * F u y) ≤ D.E (fun u => w u * (Dist.pure (val u)).pmf y) * F' y) :
    D.E (fun u => w u * F u (val u)) ≤ D.E w * d.E F' := by
  obtain ⟨cov, e⟩ := Ad.E_split D fun u => Dist.pure (val u)
  have e1 := e w F
  have e2 := e w fun _ => F'
  simp only [E_pure] at e1 e2
  have e3 : D.E (fun u => w u * F' (val u)) = D.E w * d.E F' := by
    have : D.E (fun u => w u * F' (val u)) = d.E fun δ => D.E fun u => w u * F' (val u + δ) := by
      rw [E_congr d fun δ => ((E_congr D fun u => by rw [← hv δ u, ← hw δ u]).trans (pres δ fun u => w u * F' (val u))), E_const,
        hd.mass, Rat.one_mul]
    rw [this, ← pull, E_congr D fun u => by rw [hd.shift], E_mul_r]
  rw [e1, ← e3, e2]
  exact lsum_le fun y _ => Rat.le_trans (h y) (le_of_eq' (E_mul_r _ _ _).symm)

section lift
variable {σ : Type} (st : SS σ Pt Pb X₀) (emb : U → Nat → X₀ → X) (u : U)
def mH : SS (U × σ) Pt Pb X := fun s q => (st s.2 q).map fun r => (r.1.map fun x => (x.1, emb s.1 q.2 x.2), (s.1, r.2))
def mA {A C : Type} (ad : Step σ A C) : Step (U × σ) A C := fun s q => (ad s.2 q).map fun r => (r.1, (s.1, r.2))
theorem lift_keep (c : Cache Pb X₀) (g : Nat) (x : Pb × X₀) :
    (lift emb u c).keep g (x.1, emb u g x.2) = lift emb u (c.keep g x) := by
  funext a; unfold Cache.keep lift; simp only [Option.isSome_map]; split
  · rfl
  · by_cases e : a = g
    · subst e; simp only [put_self, Option.map_some]
    · simp only [put_ne _ _ e]
theorem E_read1_lift (c : Cache Pb X₀) (i : Pt) (g : Nat) (s : σ) (G) :
    ((read1 (lift emb u c) i g).run (mH st emb) (u, s)).E G =
      ((read1 c i g).run st s).E fun r => G ((r.1.1, lift emb u r.1.2), (u, r.2)) := by
  simp only [read1, E_ask, mH, E_map]
  refine E_congr _ fun r => ?_
  rcases r with ⟨_ | x, t⟩
  · simp only [Option.map_none, E_ret]
  · simp only [Option.map_some, E_ret, lift_keep]
    simp only [lift, Option.map_map]; rfl
theorem E_readAll_lift (i : Pt) : ∀ (l : List Nat) (c : Cache Pb X₀) (s : σ) (G),
    ((readAll i l (lift emb u c)).run (mH st emb) (u, s)).E G =
      ((readAll i l c).run st s).E fun r => G ((r.1.1, lift emb u r.1.2), (u, r.2))
  | [], c, s, G => by simp only [readAll, E_ret]
  | g :: l, c, s, G => by
    simp only [readAll, E_run_bind, E_read1_lift]
    refine E_congr _ fun r => ?_
    split
    · exact E_readAll_lift i l _ _ _
    · simp only [E_ret]
end lift

section log
variable [CommRing K] [Mod K O] {D : Dist U} {d : Dist O} {V : Cover K U M D d} {γ : GReq Pt L X O → Nat}
theorem mem_trLog {l : List (Pt × GReq Pt L X O)} {j : Pt} {y} (h : (j, y) ∈ trLog V γ l) :
    ∃ x b, y = tr V γ x b ∧ (j, x) ∈ l ∧ (b = true → x.gate = true → firstUse γ l j (γ x) = some x) := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h
      refine ⟨e.2, _, rfl, List.mem_cons_self .., fun b g => ?_⟩
      have lv := of_decide_eq_true b g
      simp only [firstUse, g, and_self, if_true]
      cases z : firstUse γ l e.1 (γ e.2) with
      | none => rfl
      | some y => rw [lv y z]; rfl
    · obtain ⟨x, b, e1, e2, e3⟩ := ih h
      exact ⟨x, b, e1, List.mem_cons_of_mem _ e2, fun p g => by simp only [firstUse, e3 p g]; rfl⟩
theorem first_cons (l : List (Pt × GReq Pt L X O)) (i : Pt) (x : GReq Pt L X O) : firstUse γ ((i, x) :: l) =
    if x.gate = true ∧ firstUse γ l i (γ x) = none then put (firstUse γ l) i (put (firstUse γ l i) (γ x) (some x)) else firstUse γ l := by
  funext j g
  simp only [firstUse]
  by_cases e : i = j ∧ x.gate = true ∧ γ x = g
  · obtain ⟨rfl, a, rfl⟩ := e
    cases z : firstUse γ l i (γ x) with
    | none => simp [a, put_self]
    | some y => simp [z]
  · rw [if_neg e, Option.or_none]; split
    · next c =>
      by_cases e1 : j = i
      · subst e1; rw [put_self, put_ne _ _ fun z => e ⟨rfl, c.1, z.symm⟩]
      · rw [put_ne _ _ e1]
    · rfl
theorem holds_iff (x : GReq Pt L X O) (v : Nat → X) : Holds x.chk v ↔ ∀ y ∈ errs K x v, y = 0 := by
  simp only [errs, List.forall_mem_map, Holds]
  exact forall_congr' fun c => forall_congr' fun _ => ⟨fun e => by rw [e]; exact add_neg _,
    fun e => add_cancel (K := K) (e.trans (add_neg (K := K) c.2).symm)⟩
end log

end Frm.Sum
