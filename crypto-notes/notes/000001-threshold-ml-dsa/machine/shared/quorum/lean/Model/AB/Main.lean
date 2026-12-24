import Model.AB.Base
import Model.AB.Flat
import Model.AB.Join
import Model.AB.Form
import Model.AB.Simple
import Model.AB.Corruption
import Model.AB.Bud
/-! Hop B. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

attribute [local irreducible] unifT unifNat draws keyLaw
theorem link_init (E k j N) : Link E k j ([], {}) ({}, AW.z0 N) [] :=
  ⟨⟨⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ => ⟨nofun, fun ⟨_, x, _⟩ => nomatch x⟩,
    fun _ _ => ⟨nofun, fun ⟨_, _, _, ⟨_, x⟩, _⟩ => nomatch x⟩, nofun, nofun, nofun, nofun, nofun, fun x => absurd rfl x,
    ⟨rfl, rfl, Nat.le_refl _, ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩⟩, fun _ => ⟨fun x => absurd rfl x, nofun⟩, Nat.zero_le _⟩,
   ⟨rfl, nofun, nofun, by rw [if_pos (Nat.zero_le _)]; rfl, fun _ => nofun, nofun, by rw [if_neg nofun]; exact nofun, nofun, nofun, nofun, rfl⟩⟩
theorem right_eq (c : Cx) {σ : SE} (z : c.Z) (q τ) (f : VAA × (SE × c.Z) → Tb → Rat) : ex (c.right (σ, z) q) τ f =
    exF c.E c.k c.cap.blk (simE c.X c.E c.j σ q) z τ fun r z' τ' => f (r.1, (r.2, z')) τ' := PB.ex_map ..
theorem right_q (c : Cx) {σ : SE} (o : σ.out = none) (z : c.Z) (x M τ) (f : VAA × (SE × c.Z) → Tb → Rat) : ex (c.right (σ, z) (.q x M)) τ f =
    exF c.E c.k c.cap.blk (simQ c.E c.j σ x) z τ fun r z' τ' => f (.a r.1, (r.2, z')) τ' := by
  rw [right_eq, simE, if_neg (by rw [o]; decide), exF_map]
/-- The main induction, for any values gl, gr at the end and any way R to serve the last call. -/
theorem main_le (c : Cx) (R : SE × c.Z → VQA → PH (VAA × (SE × c.Z))) (gl : VHA × S1 → Rat) (gr : SE × c.Z → Tb → Rat)
    (g0 : ∀ t, 0 ≤ gl t) (g0' : ∀ t τ, 0 ≤ gr t τ) (live : ∀ t, (∀ x ∈ flat t.1, ¬ x.1.final) → gl t = 0)
    (same : ∀ y q, y.1.out = none → (∀ x M, q = .q x M → ¬ x.final) → R y q = c.right y q)
    (last : ∀ x M h s σ z τ f f', VQ.final x → At c h s σ z τ → LegalA c.G c.E c.nC c.cap h (.q x M) →
      Cont c.left R gl gr (Link c.E c.k c.j) f f' →
      ex (coreQ c.G c.E (some c.k) c.j s x) τ (fun r τ' => f (.a r.1, ((.q x M, .a r.1) :: h, r.2)) τ') ≤ ex (R (σ, z) (.q x M)) τ f')
    {α : Type} (T : Prog VQA VAA α) : val c.left (fun s _ => gl s) T ([], {}) [] ≤ val R gr T ({}, AW.z0 _) [] := by
  refine val_le_cont c.left R gl gr _ (Link c.E c.k c.j) (base_keeps c.X c.G c.E c.nC c.cap (some c.k) c.j) g0 g0'
    (fun s s' τ _ L => by rw [live s L.2.live]; exact g0' _ _) (fun ⟨h, s⟩ ⟨σ, z⟩ τ q f f' B L C => ?_) T _ _ _
    (base_init ..) (link_init ..)
  have A : At c h s σ z τ := ⟨B, L.1, L.2⟩
  have D : c.Cont f f' := ⟨C.le, C.nn, C.stable, fun a t τ l b => by
    obtain ⟨H, -, H1, -⟩ := C.halt
    refine Rat.le_trans (H1 a t τ (stuck_left c t.2 fun g => Nat.not_le.2 b g.2.1)) ?_
    rw [live t l]; simp⟩
  rw [ex_guarded]
  split
  · rename_i l
    cases q with
    | corruption pl ps =>
      obtain ⟨σ', z', a1, a2, a3, a4⟩ := step_corruption c h s σ z τ pl ps A l
      rw [same _ (.corruption pl ps) A.f.out nofun, right_eq, simE, if_neg (by rw [A.f.out]; decide), exF_map, a1, core1, PB.ex_ret]
      dsimp only
      rw [a2, ← List.map_congr_left a3]
      exact C.le _ _ _ _ (a4 _)
    | q x M =>
      rw [core1, PB.ex_map]
      by_cases fin : VQ.final x
      · exact last x M h s σ z τ f f' fin A l C
      rw [same _ _ A.f.out fun _ _ e => by cases e; exact fin, right_q c A.f.out]
      have : StepQ c x := by
        cases x with
        | hash x => exact step_hash c x
        | new R => exact step_new c R
        | join n i lk kn src => exact step_join c n i lk kn src
        | reply n i x => exact step_reply c n i x
        | fin n i => exact step_fin c n i
        | peek n i lk kn => exact step_peek c n i lk kn
        | form n i w => exact step_form c n i w
        | encResp n i I x => exact step_encResp c n i I x
        | store n i p k' d => exact step_store c n i p k' d
        | forge => exact absurd trivial fin
        | guess => exact absurd trivial fin
      exact this h s σ z τ M f f' A l.1 l.2 D
  · exact PB.ex_nonneg _ _ C.nn

theorem winF_nonneg {N : Nat} (G E k) (s : SE × ZF N) (τ) : 0 ≤ winF G E k s τ := by
  unfold winF
  split
  · split
    · exact PB.ex_nonneg _ _ fun _ _ => ind_nonneg _
    · exact Rat.le_refl
  · exact Rat.le_refl
theorem won_le (c : Cx) {α : Type} (T : Prog VQA VAA α) :
    val c.left (fun s _ => won c.j s) T ([], {}) [] ≤ val c.right (winF c.G c.E c.k) T ({}, AW.z0 _) [] := by
  refine main_le c c.right (won c.j) (winF c.G c.E c.k) (fun _ => ind_nonneg _) (winF_nonneg _ _ _) (fun ⟨h, s⟩ l => won_zero fun w => ?_) (fun _ _ _ _ => rfl)
    (fun x M h s σ z τ f f' fin A l C => ?_) T
  · unfold WonA at w
    split at w
    · exact l _ List.mem_cons_self trivial
    · exact w
  · rw [right_q c A.f.out]
    cases x with
    | forge n k M' y => exact step_forge c n k M' y h s σ z τ M f f' A l.1 l.2 C
    | guess n p g => exact step_guess c n p g h s σ z τ M f f' A l.1 l.2 C
    | _ => exact fin.elim
theorem ex_via_via (X E) (cap : Caps) (k j) {α : Type} (T : Prog VQA VAA α) (s : SE) (z : ZF cap.run) (τ : Tb) (g : SE × ZF cap.run → Tb → Rat) :
    ex ((T.via (simE X E j) s).via (funZ E k cap.blk) z) τ (fun r τ' => g (r.1.2, r.2) τ') = val (coreF X E cap k j) g T (s, z) τ := by
  induction T generalizing s z τ with
  | ret x => rw [val_ret]; simp only [Prog.via, PB.ex_ret]
  | ask q c ih => rw [val_ask]; simp only [Prog.via, PB.ex_via_bind, ih, coreF, PB.ex_map]
  | coin d c ih => rw [val_coin]; simp only [Prog.via, PB.ex_coin, ih]
theorem realWin (X G E) (cap : Caps) (k : FKey) (j) {α : Type} (T : Prog VQA VAA α) : val (coreF X E cap k j) (winF G E k) T ({}, AW.z0 _) [] =
    if k.pass then PF2.win (AW.gameZ E k cap.blk (finishN G E k) cap.run (simA X E j T)) [] else 0 := by
  split
  · rename_i p
    show _ = ex _ [] fun b _ => ind b
    rw [AW.gameZ, PB.ex_bind, ← ex_via_via, simA, PB.ex_via_bind]
    refine E_congr _ fun r => ?_
    unfold winF
    dsimp only
    cases r.1.1.2.out with
    | none => simp [ex, Prog.via, Prog.fail, Prog.run]
    | some o => simp only [Prog.via, PB.ex_ret, p, if_true]
  · rename_i p
    refine val_zero _ _ (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun s τ _ => ?_) T _ _ trivial
    unfold winF
    split
    · exact if_neg p
    · rfl
theorem hopBA : StmtBA := fun X G E nC cap j _ T => by
  refine Rat.le_trans (flat_le X G E nC cap j (WonA j) T) ?_
  rw [val_early]
  exact E_mono_supp fun k hk => Rat.le_trans (won_le ⟨X, G, E, nC, cap, k, j, PB.fkey_short hk⟩ T) (le_of_eq' (realWin X G E cap k j T))

end E2E.AB
