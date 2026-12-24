import Graupel.Proof.SignLabelNear
import Graupel.Proof.SignSpec
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools)
open Common (Gains)
open scoped ENNReal

abbrev Cell := Dig × Seed × Streams
instance instFintypeCell : Fintype Cell := inferInstance
def shows : (z : Label) → Cell → z.Ans | .tau _, y => y.1 | .name .., y => y.2.1 | .gen _, y => y.2.2
theorem cell_tau : (unif Cell).map (·.1) = unif Dig := unif_fst
theorem cell_rest : (unif Cell).map (·.2) = unif (Seed × Streams) := unif_snd
theorem cell_name : (unif Cell).map (·.2.1) = unif Seed :=
  (PMF.map_comp ..).symm.trans ((congrArg (PMF.map Prod.fst) cell_rest).trans unif_fst)
theorem cell_gen : (unif Cell).map (·.2.2) = unif Streams :=
  (PMF.map_comp ..).symm.trans ((congrArg (PMF.map Prod.snd) cell_rest).trans unif_snd)
theorem shows_law : ∀ z, (unif Cell).map (shows z) = Label.dist z
  | .tau _ => cell_tau | .name .. => cell_name | .gen _ => cell_gen
attribute [irreducible] instFintypeCell

abbrev Lab := Label ⊕ Batch
abbrev Made (x : Batch) := Option (Dig × (Fin (x.nb + 1) → Streams))
abbrev Lab.Reply : Lab → Type := Two Label.Ans Made
def spot (x : Batch) (u : Dig) : Label := .tau (x.pre ++ List.ofFn u ++ x.post)
def named (x : Batch) (tau : Dig) (b : Fin (x.nb + 1)) : Label := .name tau (b.castLE x.nb.2)
def isTau : Label → Prop | .tau _ => True | _ => False
def isName : Label → Prop | .name .. => True | _ => False
def isGen : Label → Prop | .gen _ => True | _ => False
theorem name_named {x t b} : isName (named x t b) := trivial
theorem tau_named {x t b} : ¬ isTau (named x t b) := id
theorem tau_gen {n} : ¬ isTau (.gen n) := id
theorem name_spot {x u} : ¬ isName (spot x u) := id
theorem name_gen {n} : ¬ isName (.gen n) := id
theorem gen_spot {x u} : ¬ isGen (spot x u) := id
theorem gen_name {z} (h : isName z) : ¬ isGen z := by cases z <;> simp_all [isName, isGen]
theorem named_inj (x : Batch) (tau : Dig) : Injective (named x tau) := fun _ _ e =>
  Fin.castLE_injective _ (Label.name.inj e).2
theorem eTau_eq : (Fintype.card Dig : ℝ≥0∞)⁻¹ = .ofReal eTau := by
  rw [card_Dig, eTau, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
theorem eName_eq : (Fintype.card Seed : ℝ≥0∞)⁻¹ = .ofReal eName := by
  rw [card_Seed, eName, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
def planTau (x : Batch) : Plan Label Dig isTau eTau :=
  ⟨x.nb, 1, unif Dig, fun u _ => spot x u, Nat.le_add_left .., fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => trivial,
    fun _ => (rare _ id (PMF.map_id _) _ fun _ _ ⟨_, a⟩ ⟨_, b⟩ => List.ofFn_injective
      (List.append_cancel_left (List.append_cancel_right (Label.tau.inj (a.trans b.symm))))).trans eTau_eq.le⟩
def planName (x : Batch) : Plan Label Cell isName eTau :=
  ⟨x.nb, x.nb + 1, unif Cell, fun y => named x y.1, le_rfl, fun _ => named_inj x _, fun _ _ => trivial,
    fun _ => (rare _ _ cell_tau _ fun _ _ ⟨_, a⟩ ⟨_, b⟩ => (Label.name.inj (a.trans b.symm)).1).trans eTau_eq.le⟩
def planGen : Plan Label Cell isGen eName :=
  ⟨0, 1, unif Cell, fun y _ => .gen y.2.1, le_rfl, fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => trivial,
    fun _ => (rare _ _ cell_name _ fun _ _ ⟨_, a⟩ ⟨_, b⟩ => Label.gen.inj (a.trans b.symm)).trans eName_eq.le⟩

abbrev On (S : Type) (P : Label → Prop) (ε : ℝ) := Prog (Act Cell S P ε) Act.Reply
variable {S : Type} {P : Label → Prop} {ε : ℝ}
def side (z : Label) (h : ¬ P z) : On S P ε Cell := call (Act.side z h)
def put (z : Label) (y : Cell) (h : ¬ P z) : On S P ε Unit := call (Act.put z y h)
def lab (batch : (x : Batch) → On S P ε (Made x)) : (x : Lab) → On S P ε x.Reply
  | .inl z => shows z <$> call (Act.ask z)
  | .inr x => batch x
def tauCode (x : Batch) : On Dig isTau eTau (Made x) := .ask (.set (planTau x)) fun
  | none => pure none
  | some r => (fun a => some (r.1, a)) <$> each _ fun b =>
      side (named x (r.2 (0 : Fin 1)).1 b) tau_named >>= fun n => (·.2.2) <$> side (.gen n.2.1) tau_gen
def nameCode (x : Batch) : On Cell isName eTau (Made x) := .ask (.set (planName x)) fun
  | none => pure none
  | some r => sample (unif Dig) >>= fun u => put (spot x u) r.1 name_spot >>= fun _ =>
      (fun a => some (u, a)) <$> each _ fun b => (·.2.2) <$> side (.gen (r.2 b).2.1) name_gen
def block (z : Label) (h : isName z) : On Cell isGen eName Streams := .ask (.set planGen) fun
  | none => pure 0
  | some r => (fun _ => (r.2 (0 : Fin 1)).2.2) <$> put z r.1 (gen_name h)
def genCode (m : ℕ) (x : Batch) : On Cell isGen eName (Made x) := .ask .count fun c => if c + x.nb < m then
    sample (unif Dig) >>= fun u => sample (unif Cell) >>= fun y => (each _ fun b => block (named x y.1 b) name_named) >>= fun a =>
      (fun _ => some (u, a)) <$> put (spot x u) y gen_spot
  else pure none
theorem lab_near (T : Tools) (m : ℕ) (batch : (x : Batch) → On S P ε (Made x)) (pos : 0 ≤ ε)
    (quiet : ∀ x, Law.Calls Act.isAsk (batch x) 0) {n : ℕ} (le : m ≤ n) (B : Hop.Caller Lab.Reply) (v : Gains)
    (b : v.Bounds Sum.isLeft B) : Near ((staged m false (lab batch)).chance B) ((staged m true (lab batch)).chance B)
      (v.freshX 1 n m ε) (v.freshE 1 n m ε) :=
  staged_near m T _ Sum.isLeft pos (fun | .inl z, _ => ⟨z, shows z, rfl⟩ | .inr _, h => nomatch h)
    (fun | .inl _, h => (h rfl).elim | .inr x, _ => quiet x) le B v b
theorem quiet_side (z : Label) (h : ¬ P z) : Law.Calls Act.isAsk (side (S := S) (ε := ε) z h) 0 := calls_call _ le_rfl
theorem quiet_put (z : Label) (y) (h : ¬ P z) : Law.Calls Act.isAsk (put (S := S) (ε := ε) z y h) 0 := calls_call _ le_rfl
theorem quiet_tau (x : Batch) : Law.Calls Act.isAsk (tauCode x) 0 := ⟨le_rfl, fun
  | none => trivial
  | some _ => Law.calls_map.2 (calls_each (n := 0) fun _ =>
      calls_add (n := 0) (m := 0) (quiet_side ..) fun _ => Law.calls_map.2 (quiet_side ..))⟩
theorem quiet_name (x : Batch) : Law.Calls Act.isAsk (nameCode x) 0 := ⟨le_rfl, fun
  | none => trivial
  | some _ => calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (quiet_put ..) fun _ =>
      Law.calls_map.2 (calls_each (n := 0) fun _ => Law.calls_map.2 (quiet_side ..))⟩
theorem quiet_block (z : Label) (h : isName z) : Law.Calls Act.isAsk (block z h) 0 := ⟨le_rfl, fun
  | none => trivial
  | some _ => Law.calls_map.2 (quiet_put ..)⟩
theorem quiet_gen (m : ℕ) (x : Batch) : Law.Calls Act.isAsk (genCode m x) 0 := ⟨le_rfl, fun _ => calls_ite
  (calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (calls_sample _) fun _ =>
    calls_add (n := 0) (m := 0) (calls_each (n := 0) fun _ => quiet_block ..) fun _ => Law.calls_map.2 (quiet_put ..)) trivial⟩
end Graupel.Proof.Sign.Labels
