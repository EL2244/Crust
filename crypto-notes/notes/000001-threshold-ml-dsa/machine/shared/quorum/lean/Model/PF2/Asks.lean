import Model.PF2.Count
import Model.Lighter.StBudget
import Model.Lighter.GaSim
/-! The calls of H that the forger makes. -/
namespace E2E.PF2
open MM Fields Classical Skel Skel.Prog

theorem fullKL : KL.Full := ⟨rfl, fun A w => by
  have p := List.mergeSort_perm (List.range (2 ^ 13)) (Sig.Assemble.before (Sig.Assemble.score A (wtOfV w)))
  show (best32 A (wtOfV w)).length = 32 ∧ (best32 A (wtOfV w)).Nodup
  unfold best32
  refine ⟨?_, (p.nodup_iff.2 List.nodup_range).sublist (List.take_sublist _ _)⟩
  rw [List.length_take, p.length_eq, List.length_range]; rfl⟩
def costS (x : Lighter.CallS) : Nat := x.isHash + 1024 * x.isSample
theorem costS_ok : CostW costS 1 1024 :=
  ⟨fun _ => Nat.le_refl _, fun _ _ _ _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
    fun _ => Nat.le_refl _⟩
theorem serveS_bud (sb : Lighter.Ball) (A : Mat) (ka : Lighter.Ans) (y : Y) (σ : Lighter.PS Lighter.Got Lighter.Ph) (q : Lighter.CallS) :
    Budget Lighter.Call.isHash (KL.serveS sb A ka y σ q) (costS q) := by
  cases q with
  | base q =>
    cases q with
    | hash x =>
      simp only [Lighter.Layer.serveS]
      split
      · trivial
      · exact bud_map (Lighter.Layer.Bud.hashC_b (u := 1) (fun _ => rfl) x) _
    | key => trivial
    | convert V =>
      simp only [Lighter.Layer.serveS]
      split
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · trivial
    | sample r f x z =>
      refine ⟨Nat.zero_le _, fun a => ?_⟩
      cases a with
      | yes => exact bud_map (Lighter.Layer.Bud.inTurn_b (Lighter.Layer.Bud.fetch_b fullKL (u := 1) (fun _ => rfl) (fun _ _ _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ _ => rfl) y _) (List.range 32)) _
      | _ => trivial
    | _ => exact fun _ _ => trivial
  | _ => exact fun _ _ => trivial
theorem serve_bud (sb : Lighter.Ball) (A : Mat) (sd tt : Nat → Nat) (D : Lighter.Laws) (σ : Lighter.Flat Lighter.Rec) (q : Lighter.Call) :
    Budget (fun _ => 1) (KL.serve sb A sd tt D σ q) q.isHash := by
  by_cases hq : ∃ x, q = .hash x
  · obtain ⟨x, rfl⟩ := hq
    simp only [Lighter.Layer.serve]
    split
    · trivial
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · rw [Lighter.Layer.SimA.serve_other fun x e => hq ⟨x, e⟩]
    exact fun _ _ => trivial
theorem served_bud {α : Type} (H : AnaL) (E : Env) (A : Mat) (sd m y t s) {T : FS α} {n : Nat} (h : Budget costS T n) :
    Budget (fun _ => 1) (served H E A sd m y t s T) n :=
  bud_map (Budget.via (serve_bud _ _ _ _ _) (Budget.via (serveS_bud _ _ _ _) h _) _) _
theorem liftB_bud {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget isH (liftB T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih =>
    simp only [liftB]
    refine ⟨h.1, fun r => ?_⟩
    cases r with
    | inl y => exact ih y (h.2 y)
    | inr _ => exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem funB_bud (H : AnaL) (E : Env) (ρ : Rho) (sd m y n s) (q : Q2) : Budget isH (funB H E ρ sd m y n s q) (costW 1 1024 q) := by
  have go : ∀ ot : Option (List Fq), Budget isH ((liftB (served H E (E.xa ρ) sd m y (ot.getD []) s.2.2
      (funW (E.xa ρ) ρ (ot.getD []) n s.2.1 q))).map fun r => (r.1.1, ot, r.1.2, r.2)) (costW 1 1024 q) := fun ot =>
    bud_map (liftB_bud (served_bud H E _ sd m y _ _ (funW_bud costS_ok ..))) _
  unfold funB
  dsimp only
  split
  · refine ⟨Nat.zero_le _, fun a => ?_⟩
    cases a with
    | inl _ => exact budget_fail _ _
    | inr t => exact go (some t)
  · exact go _
theorem asks (H : AnaL) (n : Nat) (A : Env → Adv2) (a b : Nat) (ha : ∀ E, Budget Q2.isHash (A E) a) (hb : ∀ E, Budget Q2.isMsg (A E) b) (sb M) :
    Budget isH (ko2 H n A sb M) (a + 1026 * b + 2) := fun xa _ sd _ m _ y _ =>
  Budget.mono (n := a + 1024 * b + 1 * 2) ((Budget.via (funB_bud H _ _ sd m y n)
    (bud_le (fun q => by cases q <;> simp [costW, Q2.isHash, Q2.isMsg]) ((ha _).add ((hb _).scale 1024))) _).bind fun _ =>
      bud_map (liftB_bud (served_bud H _ _ sd m y _ _ (finW_bud costS_ok ..))) _) (by omega)

end E2E.PF2
