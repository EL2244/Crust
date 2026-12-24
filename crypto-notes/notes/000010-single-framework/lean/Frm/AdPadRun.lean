import Frm.AdRunTags
import Frm.AdMutPad
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Ad.Sum (Par net tot ofMod)
set_option linter.unusedSectionVars false

section
variable {Pt L N X O H B A C : Type} [IntModule N] [IntModule X] [IntModule O] (P : Par Pt L N X O)
abbrev NP (Pt L X O H B A C α : Type) := Prog (QQ Pt L H A) (AA Pt L X O B C) α
def see (e : EA Pt L) : NP Pt L X O H B A C (EC Pt L X O) :=
  .ask (.inr (.inl (.inl e))) fun a => match a with | .inr (.inl (.inl x)) => .ret x | _ => Prog.fail
/-- The net pad of the corrupted party i toward the listed parties. -/
def padsOf (l : L) (i : Pt) : List Pt → NP Pt L X O H B A C O
  | [] => .ret 0
  | k :: t => (see (.pad i k l)).bind fun a => match a with
    | .pad (some p) => (padsOf l i t).map fun y => (p.1 - p.2) + y | _ => Prog.fail
/-- The message of i on l, as sent, or computed from its share and pads if i is corrupted. -/
noncomputable def part (c : List Pt) (l : L) (i : Pt) : NP Pt L X O H B A C O :=
  if i ∈ c then (see (.share i)).bind fun a => match a with
    | .share (some s) => (padsOf l i (P.W l)).map fun y => P.ψ l i s + y | _ => Prog.fail
  else (see (.msg i l)).bind fun a => match a with | .msg (some y) => .ret y | _ => Prog.fail
noncomputable def parts (c : List Pt) (l : L) : List Pt → NP Pt L X O H B A C O
  | [] => .ret 0
  | i :: t => (part P c l i).bind fun y => (parts c l t).map (y + ·)
/-- **The network** waits for the message of j and adds the messages of all members. -/
noncomputable def collect (c : List Pt) (l : L) (j : Pt) : NP Pt L X O H B A C O := (see (.msg j l)).bind fun _ => parts P c l (P.W l)

variable {P} {fit : List Pt → Prop} {D : Dist N} {ps : List (Pads Pt O)} {Z : Host Pt L X H B A C} {c : List Pt} {ω : N} {s : Z.σ} {l : L}
theorem E_see (t e F) : ((see e).run (stR P fit D ps Z) (c, ((ω, t), s))).E F =
    (draw ps t (lab Z (c, s) e)).E fun p => F (aR P Z ω (c, s) p.1 e, (c, ((ω, p.2), s))) := by
  rw [see, E_ask, stR_own, E_map, E_map, E_map]; simp only [E_ret]
variable {t : Table L (Pads Pt O)} {p : Pads Pt O} (ht : @look _ _ (fun a b => propDecidable (a = b)) t l = some p)
include ht
theorem E_drawn (F) : (draw ps t (some l)).E F = F (p, t) := @E_lazy_some _ _ (fun a b => propDecidable (a = b)) _ _ _ p ht _
theorem E_padsOf {i} (hi : i ∈ c) (W : List Pt) (F) : ((padsOf l i W).run (stR P fit D ps Z) (c, ((ω, t), s))).E F =
    F (net W p i, (c, ((ω, t), s))) := by
  induction W generalizing F with
  | nil => exact E_ret _ _ _ _
  | cons k W ih =>
    rw [padsOf, E_run_bind, E_see, show lab Z (c, s) (.pad i k l) = some l from if_pos hi, E_drawn ht]
    simp only [aR, answer, hi, if_true]
    rw [E_run_map, ih]; rfl
theorem E_parts (W : List Pt) (h : ∀ i ∈ W, i ∉ c → (i, l) ∈ Z.log s) (F) : ((parts P c l W).run (stR P fit D ps Z) (c, ((ω, t), s))).E F =
    F (tot W fun i => P.ψ l i (P.sh ω i + P.base i (Z.val s)) + net (P.W l) p i, (c, ((ω, t), s))) := by
  induction W generalizing F with
  | nil => exact E_ret _ _ _ _
  | cons i W ih =>
    have ih := ih fun k a => h k (List.mem_cons_of_mem _ a)
    rw [parts, E_run_bind, part]
    split
    · next hi =>
      rw [E_run_bind, E_see]
      refine (E_pure _ _).trans ?_
      simp only [aR, answer, hi, if_true]
      rw [E_run_map, E_padsOf ht hi, E_run_map, ih]; rfl
    · next hi =>
      have a := h i List.mem_cons_self hi
      rw [E_run_bind, E_see, show lab Z (c, s) (.msg i l) = some l from if_pos a, E_drawn ht]
      simp only [aR, answer, a, if_true, E_ret]
      rw [E_run_map, ih, AddCommMonoid.add_zero]; rfl
omit ht
theorem E_collect (hp : ps ≠ []) {j} (hj : (j, l) ∈ Z.log s) (h : ∀ i ∈ P.W l, i ∉ c → (i, l) ∈ Z.log s) (t) {F}
    (hF : ∀ t, F (P.φ l (Z.val s), (c, ((ω, t), s))) = 1) : ((collect P c l j).run (stR P fit D ps Z) (c, ((ω, t), s))).E F = 1 := by
  rw [collect, E_run_bind, E_see, show lab Z (c, s) (.msg j l) = some l from if_pos hj]
  refine (E_congr_supp (g := fun _ => 1) fun r hr => ?_).trans (Std.lazy_mass hp t l)
  rw [E_parts (p := r.1) (Run.lazy_ext hr).1 _ h]
  exact (congrArg (fun y => F (y, _)) (Sum.complete P (ω, fun _ => r.1) (Z.val s) l)).trans (hF _)
end

section
variable {K Pt Pb L X O A C : Type} [Field K] [Mod K X] [Mod K O] [Arith.FinT K] [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m : Nat}
  {B : BoxPar Pt X O} {S : Src Pt Pb X A C} {val : S.σ → Nat → X}
/-- **A corruption shows the key, the values β and the accepted values** of the party. -/
theorem fall_shows (d : Nat) (α : Pt → K) {c : List Pt} {j : Pt} (hj : j ∈ c) (s : MS L O S m) :
    adv B S val m d [] α c s (.key j) = .pure (.key (some (α j, fun a => s.M a j + smul (-α j) (val s.s a))), s) ∧
    adv B S val m d [] α c s (.got j) = .pure (.got (s.acc.filter (·.1 = j)), s) := by
  simp only [adv, hj, if_true]; exact ⟨rfl, trivial⟩
end

section
variable {Pt H B A C : Type}
theorem dyn_runs (F : Fam Pt H B A C) (fit : List Pt → Prop) (h0 : F.init.mass = 1) (h1 : ∀ c s q, (F.hon c s q).mass = 1)
    (h2 : ∀ c s q, (F.adv c s q).mass = 1) : Runs fit (F.dyn fit) := by
  refine ⟨(·.1), ⟨(Unif.map_mass _ _).trans h0, fun s hs => ?_⟩, fun s q => ⟨(Unif.map_mass _ _).trans (h1 _ _ _), fun r hr => ?_⟩, fun s i f => ?_,
    fun s q => ?_⟩
  · obtain ⟨_, _, rfl⟩ := supp_map hs; rfl
  · obtain ⟨_, _, rfl⟩ := supp_map hr; exact ⟨rfl, _, rfl⟩
  · simp only [f, if_true]; exact ⟨mass_pure _, fun r hr => by cases supp_pure hr; rfl⟩
  · cases q
    · exact ⟨(Unif.map_mass _ _).trans (h2 _ _ _), fun r hr => by obtain ⟨_, _, rfl⟩ := supp_map hr; rfl⟩
    · exact ⟨mass_pure _, fun r hr => by cases supp_pure hr; rfl⟩
theorem engine_runs {L N X O : Type} [IntModule N] [IntModule X] [IntModule O] (P : Par Pt L N X O) (fit) {D : Dist N} {ps}
    (Z : Host Pt L X H B A C) (mD : D.mass = 1) (hp : ps ≠ []) (h0 : Z.init.mass = 1) (h1 : ∀ c s q, (Z.hon c s q).mass = 1)
    (h2 : ∀ c s q, (Z.adv c s q).mass = 1) : Runs fit (engine P fit D ps Z) := by
  refine dyn_runs _ fit (mass_bind_supp h0 fun _ _ => (Unif.map_mass _ _).trans mD) (fun _ _ _ => (Unif.map_mass _ _).trans (h1 _ _ _)) fun c s q => ?_
  cases q with
  | inr a => exact (Unif.map_mass _ _).trans (h2 _ _ _)
  | inl e =>
    refine (Unif.map_mass _ _).trans ?_
    cases label c (Z.log s.2) e
    · exact mass_pure _
    · exact Std.lazy_mass hp _ _
end

section
variable {K Pt Pb In Sl L X O HX HY A C : Type}
theorem box_mass {S : Src Pt Pb X A C} (a : Whole S) (B : BoxPar Pt X O) (s q) : (((box (L := L) B).on S).hon s q).mass = 1 := by
  refine (Unif.map_mass _ _).trans (Tot.run (ok := any) (sh := anyA) (I := fun _ => True) (R := fun _ => True)
    (fun s q _ _ => ⟨a.hon s q, fun _ _ => ⟨trivial, trivial⟩⟩) ?_ trivial).1
  cases q with
  | info i g => exact (tot_read1 _ i g).map fun _ _ => trivial
  | opn i r => simp only [box]; split; exact (tot_readAll i _ _).map fun _ _ => trivial; trivial
  | get i r => trivial
theorem noEcho_runs (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ []) {fit : List Pt → Prop}
    {R : Res (BH Pt (Lab Sl In) X O ⊕ Pt) (BB Pb O ⊕ Unit) A C} (h : Runs fit R) : Runs fit (W.schemeA Γ ok uY R) :=
  h.on hY (W.runA Γ ok) (fun t q => (tot_up (tot_hon Γ (pol ok t.2) t.1 q)).map fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) fun t q => by
    cases q with
    | inr i => trivial
    | inl x =>
      refine (tot_up ?_).map fun _ _ => trivial
      simp only [W.run]; split
      · trivial
      · refine Tot.map (R := fun _ => True) (Tot.map (R := fun _ => True) ?_ fun _ _ => trivial) fun _ _ => trivial
        cases x.2 <;> simp only [W.pstep] <;> split
        · refine (tot_infos _ _).bind fun o _ => ?_
          split
          · split; exact tot_advance ..; trivial
          · trivial
        · trivial
        · refine ⟨trivial, fun a _ => ?_⟩
          dsimp only; split; exact tot_advance ..; trivial
        · trivial
variable [Field K] [Mod K X] [Mod K O] [Arith.FinT K] [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g : Nat}
  {B : BoxPar Pt X O} {pt : Pt → K} {S : Src Pt Pb X A C} {val : S.σ → Nat → X}
/-- **The systems on shares do not stop**, for corruptions of at most f parties, on a source that answers every call. -/
theorem shares_runs (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ []) (h : Degree K pt B m g)
    (hS : Fixed S val) (a : Whole S) (f d : Nat) :
    Runs (·.length ≤ f) (W.schemeA Γ ok uY (shares _ h hS f d)) ∧ Runs (·.length ≤ f) (W.schemeA Γ ok uY (plainSums _ h hS f)) := by
  letI := ofMod K X; letI := ofMod K O
  refine ⟨noEcho_runs Γ ok hY (engine_runs _ _ _ (Unif.unifT_mass _ (h := ⟨0⟩)) (List.ne_nil_of_mem (Arith.mem_univ fun _ _ => 0))
      (mass_bind_supp a.init fun _ _ => mass_bind_supp keys_one fun _ _ => (Unif.map_mass _ _).trans (Unif.unifT_mass _ (h := ⟨fun _ _ => 0⟩)))
      (fun c s q => (Unif.map_mass _ _).trans ?_) fun c s q => (Unif.map_mass _ _).trans ?_),
    noEcho_runs Γ ok hY (engine_runs _ _ _ (Unif.unifT_mass _ (h := ⟨0⟩)) (List.ne_nil_of_mem (Arith.mem_univ fun _ _ => 0))
      ((Unif.map_mass _ _).trans a.init) (fun c s q => box_mass a _ s q) fun c s q => (Unif.map_mass _ _).trans (a.adv _ _))⟩
  · cases q <;> simp only [hon]
    · exact (Unif.map_mass _ _).trans (box_mass a _ _ _)
    · exact (Unif.map_mass _ _).trans (box_mass a _ _ _)
    · exact mass_pure _
  · cases q <;> simp only [adv]
    · (repeat' split) <;> exact mass_pure _
    · exact mass_pure _
    · exact mass_pure _
    · exact (Unif.map_mass _ _).trans (a.adv _ _)
end
end Frm.Ad.Pad
