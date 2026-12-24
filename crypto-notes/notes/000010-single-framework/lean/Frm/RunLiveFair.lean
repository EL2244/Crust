import Frm.RunLiveDef
import Frm.ArrFair
import Frm.LateCor
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Frm.Ad
variable {Pt Pb L X O A C A' C' : Type} {B : BoxPar Pt X O} {S : Src Pt Pb X A C}

def allowAll (r : Req Pt L X O) : List Pt → Prog (VN Pt L X O ⊕ A) (VD Pt L X O ⊕ C) Unit
  | [] => .ret ()
  | i :: l => (allowAll r l).bind fun _ => .ask (.inl (.allow i r)) fun _ => .ret ()
/-- On the call (r, V), allow r for the honest members of V and return its value. -/
def carry (cor : Pt → Bool) (L X O A C : Type) :
    Simu ((Req Pt L X O × List Pt) ⊕ A) (O ⊕ C) (VN Pt L X O ⊕ A) (VD Pt L X O ⊕ C) :=
  ⟨Unit, (), fun _ q => match q with
    | .inl x => (allowAll x.1 (honest cor x.2)).bind fun _ => .ask (.inl (.look x.1)) fun a => match a with
      | .inl (.val (some v)) => .ret (.inl v, ())
      | _ => Prog.fail
    | .inr a => (inR (call a)).map fun c => (.inr c, ())⟩

theorem run_allowAll {r : Req Pt L X O} {b : BSt Pt Pb L X O} (all : All B.cor b.log r) (σ : S.σ) : ∀ l, (∀ j ∈ l, b.Asked j r) → ∀ G,
    ((allowAll r l).run ((vbox B).on S).adv (b, σ)).E G = G ((), ({ b with allowed := l.map (·, r) ++ b.allowed }, σ))
  | [], _, _ => E_ret _ _ _ _
  | i :: l, h, G => by
    rw [allowAll, E_run_bind, run_allowAll all σ l fun j m => h j (.tail _ m), E_ask]
    refine (on_l (vbox B) S _ σ _ _).trans ?_
    simp only [vbox]
    rw [if_pos ⟨h i (.head _), all⟩, E_ret]; exact E_ret _ _ _ _
theorem fair_vbox (cap : Option Nat) :
    Realizes 0 ((Arr.fair B Late.whole cap).on S) (carry B.cor L X O A C) ((vbox (L := L) B).on S) := by
  refine Le.of_sim (R := (Arr.fair B Late.whole cap).on S) (R' := (carry B.cor L X O A C).on ((vbox B).on S))
    (fun s s' => s'.2 = (s.1.1, s.2)) (fun f f' h _ => ?_) (fun ⟨⟨b, n⟩, σ⟩ ⟨u, _⟩ q e f f' k _ => ?_)
    fun ⟨⟨b, n⟩, σ⟩ ⟨u, _⟩ q e f f' k h0 => ?_
  · exact le2 (on_init _ _ _) ((E_map _ _ _).trans (on_init _ _ _)) (E_mono _ fun σ => h _ _ rfl)
  · cases e
    refine le2 (E_wrap _ _ _ _ _ _) ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) ?_
    simp only [Arr.fair, vbox, E_run_map]
    exact E_mono _ fun r => k _ _ _ rfl
  · cases e
    refine le2 rfl (E_wrap (carry B.cor L X O A C).step ((vbox B).on S).adv u (b, σ) q f') ?_
    cases q with
    | inr x =>
      refine leL (on_r _ S _ σ x f) ?_
      simp only [carry, E_run_map, inR, call, E_ask, E_ret]
      exact le2 rfl (on_r _ S _ σ x _) (E_mono _ fun r => by simp only [E_ret]; exact k _ _ _ rfl)
    | inl x =>
      obtain ⟨r, V⟩ := x
      refine leL (on_l _ S _ σ _ f) ?_
      simp only [Arr.fair]
      split
      · next c =>
        obtain ⟨-, rfl, ne, as, -⟩ := c
        have all : All B.cor b.log r := ⟨fun j m z => as j (mem_honest.2 ⟨m, z⟩),
          let ⟨j, m⟩ := List.exists_mem_of_ne_nil _ ne; ⟨j, mem_honest.1 m⟩⟩
        simp only [carry]
        rw [E_ret, E_run_bind, run_allowAll all σ _ as, E_ask]
        refine le2 rfl (on_l (vbox B) S _ σ _ _) ?_
        simp only [vbox, if_pos all, E_ret]
        exact k _ _ _ rfl
      · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
/-- **A complete layer serves the network that delivers to whole sets**, with the same error. -/
theorem Complete.fair {δ : Rat} {R : Res (BH Pt L X O) (BB Pb O) A' C'} {ρ} (c : Complete δ B S R ρ) (cap : Option Nat) :
    Realizes δ ((Arr.fair B Late.whole cap).on S) ((carry B.cor L X O A C).comp ρ) R :=
  Rat.zero_add δ ▸ (fair_vbox cap).trans c

end Frm.Live
