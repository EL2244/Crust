import Frm.ConRevStep
import Frm.ConRevSim
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY} {P : Pol Pt} {Z : Shr Pt K}
  {uY : List HY}

theorem leR {a b c : Rat} (h : c = b) (h' : a ≤ b) : a ≤ c := h ▸ h'
theorem late_sim (hs : ∀ (t : X) (G : X → Rat), (unif S.uX).E (fun z => G (z + t)) = (unif S.uX).E G) (hZ : Z.Ok X P) :
    Le 0 (crD S P Z uY false) ((simCr S P Z).on (offs S P uY)) := by
  refine Le.of_sim (RevRel S P Z) (fun f f' hf _ => ?_) (fun u v q h f f' hf _ => ?_) fun u v q h f f' hf _ => ?_
  · refine leL (init_d S P Z uY f) (leR (E_map _ _ _) ?_)
    dsimp only [offs]
    refine leR (E_map _ _ _) ?_
    exact E_mono _ fun x => hf _ _ (.mk false (fun _ => 0) [] [] (fun _ => none) (fun _ _ => .idle) (fun _ => none) x []
      ⟨fun _ _ c => absurd rfl c, fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩)
  · obtain ⟨n, a, gv, ap, k, st, w, x, τ, h⟩ := h
    refine leR (E_map _ _ _) ?_
    cases q <;> dsimp only [crD, offs]
    case hash z =>
      refine leL (E_map _ _ _) (leR (E_map _ _ _) ?_)
      exact E_mono_supp fun r hr => hf _ _ _ (.mk n a gv ap k st w x r.2 (h.same rfl rfl (fun _ c => c) (lazy_keep hr).2 h.gv))
    case approve b =>
      refine leL (E_pure _ _) (leR (E_pure _ _) ?_)
      exact hf _ _ _ (.mk n a gv (b :: ap) k st w x τ (h.same rfl rfl (fun _ c => List.mem_cons_of_mem _ c) (fun _ _ c => c) h.gv))
    case key i =>
      refine leL (E_pure _ _) (leR (E_pure _ _) ?_)
      have := hf (.key (if i ∈ gv then some (.key (S.φ x)) else none)) _ _ (.mk n a gv ap k st w x τ h)
      cases n with
      | true => exact this
      | false => obtain rfl : gv = [] := h.gv rfl; simp only [List.not_mem_nil, if_false] at this ⊢; exact this
  · obtain ⟨t, o⟩ := v
    refine leR (E_wrap _ _ _ _ _ _) ?_
    rcases q with q | z | z
    · dsimp only [crD, simCr]
      refine leL (E_map _ _ _) (leR (E_run_map _ _ _ _ _) ?_)
      exact sim_net uY hs hZ h q (fun r => f (.inl r.1, r.2)) (fun r => f' (.inl r.1, r.2)) fun a t t' e => hf (.inl a) t t' e
    · exact z.elim
    · cases h with
      | mk n a gv ap k st w x τ h =>
        dsimp only [crD, simCr]
        refine leL (E_map _ _ _) (leR (ask_hash S P uY _ _ _ _) (E_mono_supp fun r hr => ?_))
        refine leR (E_ret _ _ _ _) ?_
        exact hf _ _ _ (.mk n a gv ap k st w x r.2 (h.same rfl rfl (fun _ c => c) (lazy_keep hr).2 h.gv))

/-- **Commit, echo, reveal and respond realize the signer with an offset**, with no error, for each corrupt set. -/
theorem cr_realizes {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hZ : Z.Ok X P) :
    Realizes 0 (cr S P Z uY) (simCr S P Z) (offs S P uY) :=
  (cr_late S P Z uY hY).trans0 (late_sim hS.shift hZ)

abbrev CrQ (Pt In X Y HX : Type) := SH Pt In HX ⊕ (RA Pt In X Y ⊕ (Empty ⊕ HX))
def oSign : SH Pt In HX ⊕ OA Pt In Y HX → Nat | .inr (.sign _ _) => 1 | _ => 0
def oHash : SH Pt In HX ⊕ OA Pt In Y HX → Nat | .inl (.hash _) => 1 | .inr (.hash _) => 1 | _ => 0
def rReveal : CrQ Pt In X Y HX → Nat | .inr (.inl (.reveal _ _)) => 1 | _ => 0
/-- Calls of H at either interface, and responses. -/
def rHash : CrQ Pt In X Y HX → Nat | .inl (.hash _) => 1 | .inr (.inr (.inr _)) => 1 | .inr (.inl (.resp _ _)) => 1 | _ => 0
theorem net_budget (c : OA Pt In Y HX → Nat) (n : RA Pt In X Y → Nat) (h0 : c .appr = 0 ∧ c .pub = 0 ∧ ∀ i, c (.give i) = 0)
    (h1 : ∀ i s m d, c (.sign m d) ≤ n (.reveal i s)) (h2 : ∀ i s z, c (.hash z) ≤ n (.resp i s)) (t : QSt Pt In X Y) (q) :
    Budget c (simNet S P Z t q) (n q) := by
  have F : ∀ {α : Type} m, Budget c (Prog.fail : QP Pt In X Y HX HY α) m := fun m => budget_fail _ _
  cases q <;> simp only [simNet]
  case appr => exact ⟨by omega, fun a => by cases a <;> first | trivial | exact F _⟩
  case pub => split; exact ⟨by omega, fun a => by cases a <;> first | trivial | exact F _⟩; trivial
  case name => split <;> trivial
  case give i => split; exact ⟨by have := h0.2.2 i; omega, fun _ => trivial⟩; trivial
  case begin =>
    split
    · refine ⟨by omega, fun a => ?_⟩
      cases a <;> first | exact F _ | (simp only []; split <;> trivial)
    · trivial
  case list => split <;> trivial
  case reveal i s =>
    split
    · split
      · split
        · trivial
        · exact ⟨h1 _ _ _ _, fun a => by cases a <;> first | exact F _ | exact fun _ _ => trivial⟩
      · trivial
    · trivial
  case resp i s =>
    split
    · split
      · refine ⟨by omega, fun a => ?_⟩
        cases a <;> first | exact F _ | skip
        exact ⟨by rw [h0.2.1]; exact h2 _ _ _, fun a => by cases a <;> first | trivial | exact F _⟩
      · trivial
    · trivial
theorem absorb_budget {α : Type} (c : SH Pt In HX ⊕ OA Pt In Y HX → Nat) (n : CrQ Pt In X Y HX → Nat)
    (hh : ∀ q, c (.inl q) ≤ n (.inl q)) (hz : ∀ z, c (.inr (.hash z)) ≤ n (.inr (.inr (.inr z))))
    (hn : ∀ t q, Budget (fun a => c (.inr a)) (simNet S P Z t q) (n (.inr (.inl q))))
    {T : Prog (CrQ Pt In X Y HX) (SB (Pub Pt Y) HY ⊕ (RC Pt In X Y ⊕ (Empty ⊕ HY))) α} {m : Nat} (h : Budget n T m) :
    Budget c ((simCr S P Z).absorb T) m := by
  refine budget_map (Prog.Budget.via (fun t q => ?_) h _) _
  rcases q with q | q | z | z
  · exact budget_map (budget_inL ((budget_call _ q).mono (hh q))) _
  · exact budget_map (budget_inR (budget_map (hn t q) _)) _
  · exact z.elim
  · refine budget_map (budget_inR ?_) _
    dsimp only [simCr]
    exact ⟨hz z, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
/-- The simulator calls sign at most once for each reveal, and H once for each call of H and each response. -/
theorem simCr_budget {α : Type} {T : Prog (CrQ Pt In X Y HX) (SB (Pub Pt Y) HY ⊕ (RC Pt In X Y ⊕ (Empty ⊕ HY))) α} {qH qS : Nat}
    (h1 : Budget rHash T qH) (h2 : Budget rReveal T qS) :
    Budget oHash ((simCr S P Z).absorb T) qH ∧ Budget oSign ((simCr S P Z).absorb T) qS :=
  ⟨absorb_budget _ _ (fun q => by cases q <;> exact Nat.le_refl _) (fun _ => Nat.le_refl _)
      (net_budget _ (fun q => rHash (.inr (.inl q))) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ _ _ => Nat.zero_le _) fun _ _ _ => Nat.le_refl _) h1,
   absorb_budget _ _ (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
      (net_budget _ (fun q => rReveal (.inr (.inl q))) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ _ _ => Nat.le_refl _) fun _ _ _ => Nat.zero_le _) h2⟩

end Frm.Con
