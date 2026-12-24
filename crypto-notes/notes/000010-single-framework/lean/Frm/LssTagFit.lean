import Frm.LssTagMain
import Frm.DlLiveMore
namespace Frm.Tag
open Skel Skel.Prog Comp Classical Lean.Grind Frm.Lss Frm.Sum

section asks
variable {Q X Q₂ X₂ α β : Type} {ok : Q → Prop}
theorem Asks.bind {P : Prog Q X α} (h : Asks ok P) {f : α → Prog Q X β} (hf : ∀ x, Asks ok (f x)) : Asks ok (P.bind f) := by
  induction P with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Asks.map {P : Prog Q X α} (h : Asks ok P) (f : α → β) : Asks ok (P.map f) := h.bind fun _ => trivial
theorem asks_inL {ok : Q ⊕ Q₂ → Prop} (h : ∀ q, ok (.inl q)) (P : Prog Q X α) : Asks ok (inL P : Prog _ (X ⊕ X₂) α) := by
  induction P with
  | ret x => trivial
  | ask q k ih => unfold inL; exact ⟨h q, fun a => by cases a with | inl y => exact ih y | inr _ => exact fun b => b.elim⟩
  | coin d k ih => exact ih
theorem Asks.inR {ok : Q₂ ⊕ Q → Prop} {P : Prog Q X α} (h : Asks (fun q => ok (.inr q)) P) : Asks ok (inR P : Prog _ (X₂ ⊕ X) α) := by
  induction P with
  | ret x => trivial
  | ask q k ih => unfold Comp.inR; exact ⟨h.1, fun a => by cases a with | inr y => exact ih y (h.2 y) | inl _ => exact fun b => b.elim⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem asks_call {q : Q} (h : ok q) : Asks ok (call q : Prog Q X X) := ⟨h, fun _ => trivial⟩
theorem asks_check {Pt Z : Type} {ok : TgH Pt Z → Prop} {x : Pt → Z} : ∀ l, (∀ j ∈ l, ok (.check j (x j))) → Asks ok (checkEach x l)
  | [], _ => trivial
  | j :: l, h => ⟨h j (List.mem_cons_self ..), fun b => by
    dsimp only; split; exact asks_check l fun i m => h i (List.mem_cons_of_mem _ m); trivial⟩
end asks

section general
variable {T : Type} {d : Dist T}
theorem draw_mass {ι : Type} (hd : d.mass = 1) (b : ι → Option T) (p) : (draw d b p).mass = 1 :=
  Dl.pick_mass ((Unif.map_mass _ _).trans hd) (mass_pure _)
end general

variable {Pt R K Pb L X O : Type} [CommRing K] [Mod K X] [Mod K O] (S : Par Pt R K) (B : BoxPar Pt X O)
/-- The receiver checks the other members of W on the request and their opening shares. -/
noncomputable def openShape (Pt R L X O : Type) : Shape Pt (Msg Pt R L X O) (Dlv Pt R L X O) Bool :=
  ⟨fun q => some q.1, fun q => q.2.1.W.filter (· ≠ q.1), fun q j => (q.2.1, q.2.2 j), false⟩
theorem asks_paH (t : Pt → St Pt R Pb L X O) (q) : Asks (fun y => ∀ j x, y ≠ .inr (.check j x)) (paH S B t q) := by
  refine Asks.map ?_ _
  cases q with
  | info i g => exact (asks_inL (fun _ => nofun) _).map _
  | opn i r =>
    simp only [onCall]; split
    · exact (asks_inL (fun _ => nofun) _).bind fun x => by split; exact (asks_call nofun).inR.map _; trivial
    · trivial
  | get i r => trivial
theorem fits_open (V : Req Pt L X O → Prop) : Fits (partiesV (Pb := Pb) S B V) (openShape Pt R L X O) :=
  ⟨asks_paH S B, fun t q => by
    show Asks _ (paV S B V t q)
    unfold paV paN onList
    split
    · split
      · trivial
      · refine Asks.map ?_ _
        split
        · exact (asks_check _ fun j m _ _ e => by cases e; exact ⟨nofun, m, rfl⟩).inR.map _
        · trivial
    · trivial⟩
end Frm.Tag
