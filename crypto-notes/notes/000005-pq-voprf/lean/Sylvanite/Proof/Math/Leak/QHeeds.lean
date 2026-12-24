import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Proof.Math.Quantum.MultiLaw
import Sylvanite.Proof.Math.Leak.QSharpKit
import Sylvanite.Proof.Math.Leak.Asks
import Sylvanite.Proof.Math.Final.FocusShape
/-! The claims of Spec/Final/QClaimsRed{,Prf}.lean when the cost of extraction counts strings by kind. -/
open ENNReal
namespace Sylvanite.Final
open Quantum hiding hon
open Model Scheme Seeding Bridge Sylvanite.Cost QPrf QPrfL
open Sylvanite.Comp hiding pure

section
variable {Q Leak α : Type} {R : Q → Type} {M : Model Q R} {ν : Q → ℕ} {q u i : ℕ}

theorem lite_focusS {A : M.Adv Srv (Srv.Ans Leak) α} (h : Lite ν A q) : Lite ν (focusS u i A) q :=
  (cost_opening (c := srv) (a := 0) (Cost.ask _) (fun _ => Cost.ask _) fun _ _ =>
    (Lite.wrap (w := fun _ => 0) (cost_focusSrv (fun _ _ _ => Cost.ask _)
      (fun _ _ _ _ => le_rfl) _ _) h (Calls.zero A) _).map _).mono (by simp)

theorem lite_focus {A : M.Adv Pw (Pw.Ans Leak) Bytes} (h : Lite ν A q) : Lite ν (focus u i A) q :=
  (cost_opening (a := 0) (Cost.ask _) (fun _ => Cost.ask _) fun _ _ => (Lite.wrap
    (w := fun _ => 0) (cost_focusStep (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) _ _) h (Calls.zero A) _).map _).mono (by simp)

theorem lite_omu (S : Scheme Q R Leak) {A : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Lite ν A q) :
    Lite ν (S.omu A) q := by
  have c : ∀ g, Lite ν (call g : M.Adv Srv (Srv.Ans Leak) _) 0 := fun _ => Cost.ask _
  refine Cost.bind' (m := 0) (Lite.wrap (w := fun _ => 0) (k := S.noted) (fun g s => (c g).map _) h
    (Calls.zero A) _) (fun o => ?_) le_rfl
  dsimp only
  split_ifs
  · exact (cost_every (n := 0) (by
      simp only [List.mem_map]; rintro _ ⟨io, -, rfl⟩; exact (c _).map _)).mono (by simp)
  · exact .pure ..
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes}

theorem lite_up {G RG α σ q} {A : (Qrom M).Adv G RG α} (h : Lite σ A q) (ι) :
    Lite (M := (Qrom M).via (Q' := TQ C N) (R' := TR C N) ι) (Sum.elim σ fun _ => 1) (upA ι askStr A) q := by
  refine Cost.subst ?_ h
  rintro (((_ | _) | b) | g)
  iterate 2 exact Cost.ask _
  exacts [Lite.hon (Cost.ask _), Cost.ask _]

theorem QPrfL.pwPrf_weighed {L : N.Shows} {T : Setting C N} (hL : L.Ok) {σ} (hσ : ∀ b, σ b ≤ 1)
    {B : (T.qmodel M).Adv Pw (Pw.Ans Leak.Shown) Bytes} {a mS} (h : Lite (Sum.elim σ fun _ => 1) B a)
    (hS : Calls B (Pw.cliW Cli.wStart) mS) (g p) : HushedL (pwPrf (T.XL L) g p B) a mS σ := fun c x v s =>
  Owes.map (blank_hushedL hL hσ (hushedL_lite h) hS _ c x v s) _

/-- `s` covers the adversary's queries and its reads of strings of the client's proof. -/
def Heeds {G RG α} (A : (Qrom M).Adv G RG α) (n : Count) (s : ℕ) : Prop :=
  ∃ y z, Lite ofClient A y ∧ Lite ofQuery A z ∧ z ≤ y ∧ y ≤ n.hash ∧ n.heardBy y z ≤ s

theorem Model.Hashes.heeds {G RG α} {A : (Qrom M).Adv G RG α} {n : Count} (h : Hashes A n.hash) :
    Heeds A n n.heard :=
  ⟨_, _, h.lite ofClient_le, h.lite ofQuery_le, le_rfl, le_rfl, n.heardBy_hash.le⟩

variable (U : Thin C N) {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {Leak : Type}

section
variable (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) (Γ : Play (Qrom M) Leak)
  (S : Scheme Bytes (RB Bytes Block) Leak) (k : Numbers)

def Thin.UnforgeableAllH
    (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → U.Body M) : Prop :=
  ∀ A n s u T, AtServers A n → Heeds A n s → n.key = u + 1 → n.work + 2 ^ 11 * n.session ≤ T →
    Γ.servers (S.omu A) ≤
      k.qfind (U.assumed κ₁ κ₂ n.hash (red u A)) ((n.check + 1) / 2 ^ num(digestBits)) n.key n.few s T +
      n.key * (k.qseen n T + derived n.key T) + derived n.key T ∧
    U.Frugal (red u A) A T n.ops n.eval (n.symbols (C.suite N) + (n.eval * P.nMain + 1))

def Thin.GuessingOneH
    (red : ℕ → ℕ → (Qrom M).Adv Pw (Pw.Ans Leak) Bytes → U.Body M) : Prop :=
  ∀ g p A n s u T, Within A Pw.srvCalls Pw.cliCalls n → Heeds A n s → n.key = u + 1 →
    (u = 0 ∨ ∃ i, Calls A (Pw.wOther i) 0) → Calls A (Pw.wLoose g p) 0 →
    n.work + 2 ^ 11 * n.session ≤ T →
    Γ.pw g p A ≤ k.qfind (U.assumed κ₁ κ₂ n.hash (red g u A)) p n.key n.few s T +
      (rt (guessed p n.few) + extracting s T) ^ 2 +
      (n.key + 1) * (k.qseen n T + derived n.key T) + derived n.key T + k.qvictim n T ∧
    U.Frugal (red g u A) A T n.ops n.eval (n.symbols (C.suite N))

variable {U κ₁ κ₂ Γ S k}
theorem Thin.UnforgeableAllH.toG {red} (h : U.UnforgeableAllH κ₁ κ₂ Γ S k red) :
    U.UnforgeableAll κ₁ κ₂ Γ S k red := fun A n u T a => h A n _ u T a a.hash.heeds
end

variable (T : Setting C N) (π : (C.suite N).pk.Proof) (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁)
  (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂) (J : Maker C N) (Γ : Play (Qrom M) Leak)
  (S : Scheme Bytes (RB Bytes Block) Leak) (k : Numbers)

def Thin.PseudorandomH (rest : (Qrom M).Adv Srv (Srv.Ans Leak) Bool → RestS T M Bool)
    (Y : ℕ → ℕ → QSim (RB Bytes Block) (RB Bytes Block) M Leak) : Prop :=
  (∀ u V, (Y u V).Cheap (u + 1)) ∧
  ∀ A n s q u (e a : ℕ+) V, AtServers A n → Heeds A n s → Aims A q → n.key = u + 1 → n.eval ≤ e → n.aim q ≤ a →
    n.work + 2 ^ 11 * n.session ≤ V →
    let d := U.dist T π κ₁ κ₂ J k u (rest A) e a n.few s V + rt n.key / 2 ^ 115
    Γ.servers A ≤ (rt (S.ideal (Y u a).simulator A true) + d) ^ 2 + k.qseen n V ∧
    gap (Γ.servers A) (S.ideal (Y u a).simulator A true) ≤ 2 * d + k.qseen n V ∧
    U.FrugalM T π J u (rest A) A V n.ops n.eval

def Thin.GuessingH
    (rest : ℕ → (Qrom M).Adv Pw (Pw.Ans Leak) Bytes → RestS T M Bool) : Prop :=
  ∀ g p A n s q u (e a : ℕ+) V, Within A Pw.srvCalls Pw.cliCalls n → Heeds A n s → Aims A q → n.key = u + 1 →
    n.eval ≤ e → n.aim q ≤ a → Calls A (Pw.wLoose g p) 0 → n.work + 2 ^ 11 * n.session ≤ V →
    Γ.pw g p A ≤ (rt p + U.dist T π κ₁ κ₂ J k u (rest g A) e a n.few s V) ^ 2 + k.qseen n V +
      k.qvictim n V ∧
    U.FrugalM T π J u (rest g A) A V n.ops n.eval

end Sylvanite.Final
