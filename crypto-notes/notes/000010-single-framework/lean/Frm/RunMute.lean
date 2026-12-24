import Frm.Box
namespace Frm
open Skel.Prog Skel.Dist Comp
variable {Pt Pb L X O H B A C A' C' : Type}

/-- The resource that stops at once. -/
def stopped (H B A C : Type) : Res H B A C := ⟨Unit, .zero, fun _ _ => .zero, fun _ _ => .zero⟩
/-- **It realizes every resource**, with every simulator. -/
theorem stopped_realizes (σ : Simu A' C' A C) (I : Res H B A C) : Realizes 0 (stopped H B A' C') σ I :=
  Le.of_sim (R := stopped H B A' C') (fun _ _ => False) (fun _ _ _ h => E_nonneg _ h) nofun nofun

/-- The layer that takes requests as F_open does and never delivers a value. -/
noncomputable def deaf (B : BoxPar Pt X O) : Proto (BH Pt L X O) (BB Pb O) Empty Empty (Pt × Nat) (Option (Pb × X)) where
  τ := BSt Pt Pb L X O
  t0 := ⟨fun _ => none, [], []⟩
  hon s q := match q with
    | .get _ _ => .ret (.val none, s)
    | q => (box B).hon s q
  net _ q := q.elim
/-- Pass the calls at the source on. -/
def passOn (N D A C : Type) : Simu (Empty ⊕ A) (Empty ⊕ C) (N ⊕ A) (D ⊕ C) :=
  ⟨Unit, (), fun _ q => match q with | .inl e => e.elim | .inr a => (inR (call a)).map fun c => (.inr c, ())⟩
/-- **It realizes F_open** with error 0. -/
theorem deaf_realizes (B : BoxPar Pt X O) (S : Src Pt Pb X A C) :
    Realizes 0 ((deaf (L := L) B).on S) (passOn _ _ A C) ((box B).on S) := by
  refine Le.of_sim (R := (deaf B).on S) (R' := (passOn _ _ A C).on ((box B).on S)) (fun s s' => s'.2 = s ∧ s.1.allowed = [])
    (fun f f' h _ => ?_) (fun ⟨b, σ⟩ ⟨u, _⟩ q ⟨e, g⟩ f f' k _ => ?_) fun ⟨b, σ⟩ ⟨u, _⟩ q ⟨e, g⟩ f f' k _ => ?_
  · exact le2 (on_init _ _ _) ((E_map _ _ _).trans (on_init _ _ _)) (E_mono _ fun σ => h _ _ ⟨rfl, rfl⟩)
  · cases e
    refine le2 (E_wrap _ _ _ _ _ _) ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) ?_
    cases q with
    | info i n => simp only [deaf, box, E_run_map]; exact E_mono _ fun r => k _ _ _ ⟨rfl, g⟩
    | get i r => simp only [deaf, box, E_ret, show b.allowed = [] from g, List.not_mem_nil, if_false]; exact k _ _ _ ⟨rfl, g⟩
    | opn i r =>
      simp only [deaf, box]
      split
      · rw [E_run_map, E_run_map]; exact E_mono _ fun r => k _ _ _ ⟨rfl, g⟩
      · rw [E_ret, E_ret]; exact k _ _ _ ⟨rfl, g⟩
  · cases e
    rcases q with x | x
    · exact x.elim
    refine le2 (on_r _ S _ σ x f) (E_wrap (passOn _ _ A C).step ((box B).on S).adv u (b, σ) _ f') ?_
    simp only [passOn, E_run_map, inR, call, E_ask]
    exact le2 rfl (on_r _ S _ σ x _) (E_mono _ fun r => by simp only [E_ret]; exact k _ _ _ ⟨rfl, g⟩)

end Frm
