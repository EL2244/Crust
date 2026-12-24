import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshFits
import Refine.MoulinMajorityFull.Proof.ClaimStopsSource
open Common.ReprogramMany MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

def SetsK (ε : ℝ≥0∞) : Prog FAll FAns β → ℕ → (β → ℕ → Prop) → Prop
  | .ret b, m, P' => P' b m
  | .draw p k, m, P' => ∀ b ∈ p.support, SetsK ε (k b) m P'
  | .ask (.inl (.ask _)) k, m, P' => ∀ y, SetsK ε (k y) m P'
  | .ask (.inl (.set p)) k, m, P' => 0 < m ∧ (∀ x, (p.map fun z => x ∈ z.1) True ≤ ε) ∧
      ∀ z ∈ p.support, SetsK ε (k z) (m - 1) P'
  | .ask (.inr _) k, m, P' => ∀ r, SetsK ε (k r) m P'

theorem setsK_bind (ε : ℝ≥0∞) (f : β → Prog FAll FAns γ) (P' : γ → ℕ → Prop) :
    ∀ (p : Prog FAll FAns β) m, SetsK ε p m (fun b m' => SetsK ε (f b) m' P') → SetsK ε (p.bind f) m P' := by
  intro p
  induction p with
  | ret b => intro m h; exact h
  | draw q k ih => intro m h b hb; exact ih b m (h b hb)
  | ask c k ih =>
    intro m h
    rcases c with (y | p) | z
    · exact fun v => ih v m (h v)
    · exact ⟨h.1, h.2.1, fun z hz => ih z (m - 1) (h.2.2 z hz)⟩
    · exact fun v => ih v m (h v)
theorem setsK_map (ε : ℝ≥0∞) (g : β → γ) (P' : γ → ℕ → Prop) (p : Prog FAll FAns β) (m : ℕ)
    (h : SetsK ε p m fun b m' => P' (g b) m') : SetsK ε (g <$> p) m P' :=
  setsK_bind ε _ P' p m h

theorem setsK_readF (ε : ℝ≥0∞) (P' : β → ℕ → Prop) (m : ℕ) (h : ∀ b, P' b m) :
    ∀ q : Prog Point Point.Ans β, SetsK ε (readF q) m P' := by
  intro q
  induction q with
  | ret b => exact h b
  | draw p f ih => exact fun b _ => ih b
  | ask z f ih =>
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact fun v => ih v
    · exact fun v => ih v
    · simp only [readF]; split
      · exact fun v => ih v
      · exact fun v => ih v
    · exact fun v => ih v
theorem setsK_readFlag (ε : ℝ≥0∞) (P' : β × Bool → ℕ → Prop) (m : ℕ) (h : ∀ b, P' b m) :
    ∀ q : Prog Point Point.Ans β, SetsK ε (readFlag q) m P' := by
  intro q
  induction q generalizing P' with
  | ret b => exact h (b, false)
  | draw p f ih => exact fun b _ => ih b P' h
  | ask z f ih =>
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact fun v => ih v P' h
    · exact fun v => ih v P' h
    · simp only [readFlag]; split
      · exact fun v => setsK_map ε _ P' _ m (ih v _ fun b => h _)
      · exact fun v => ih v P' h
    · exact fun v => ih v P' h

theorem sets_keeps (ε : ℝ≥0∞) (ν' : (z : Point) → PMF (Point.Ans z)) :
    ∀ (D : Prog FAll FAns β) m (T : (z : Point) → Option (Point.Ans z)), SetsK ε D m (fun _ _ => True) →
      Sets ε (Prod.fst <$> D.serve (keeps ν') T) m := by
  intro D
  induction D with
  | ret b => intro m T _; exact trivial
  | draw p k ih => intro m T h b hb; exact ih b m T (h b hb)
  | ask c k ih =>
    intro m T h
    rcases c with (y | p) | z
    · exact fun v => ih v m T (h v)
    · exact ⟨h.1, h.2.1, fun w hw => ih w (m - 1) T (h.2.2 w hw)⟩
    · show Sets ε (Prod.fst <$> ((keeps ν' (.inr z) T).bind fun rs => (k rs.1).serve (keeps ν') rs.2)) m
      simp only [keeps]
      cases hT : T z with
      | some v => exact ih v m T (h v)
      | none => exact fun v _ => ih v m _ (h v)

theorem srcInput_eq (x : Bytes) : ∀ w : Point, srcInput w = some x ↔ w = .inr (.g (label "source") x) := by
  intro w
  rcases w with w | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
  all_goals simp only [srcInput, reduceCtorEq, Sum.inr.injEq, Fun.g.injEq]
  split
  · rename_i hl; subst hl; simp
  · rename_i hl; simp [hl]

theorem good_setDist {P : ProgFed G α} {Inv : P.σ → Prop} {src : Move G → P.σ → (Fin 3 → Sixty) → List Point}
    (hS : P.Sourced Inv src) (y : Move G) (t : P.σ) :
    ∀ x, ((setDist src y t).map fun z => x ∈ z.1) True ≤ ENNReal.ofReal (3 / 2 ^ 512) := by
  intro x
  have e : ((setDist src y t).map fun z => x ∈ z.1) True =
      (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | (.inr (.g (label "source") x) : Point) ∈ src y t u} := by
    rw [setDist, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, eq_iff_iff, iff_true, Set.mem_ofPred_eq,
      List.mem_filterMap, srcInput_eq]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun h => ⟨_, h, rfl⟩⟩
  rw [e]
  exact hS.spread y t _ (by simp [isSource])

theorem sets_served (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (hS : P.Sourced Inv src) :
    ∀ (p : Prog (Move G) Move.Reply α) (M' : ℕ), Law.Calls (fun x => !x.isOra) p M' → ∀ st m, M' ≤ m →
      SetsK (ENNReal.ofReal (3 / 2 ^ 512))
        ((((p.serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind
          fun a => .ask (Frame.finish a.1) .ret).serve (toFresh k P src).answer) st) m (fun _ _ => True) := by
  intro p
  induction p with
  | ret a => intro _ _ st m _; exact trivial
  | draw q f ih => intro M' hM st m hm b hb; exact ih b M' (hM b hb) st m hm
  | ask y f ih =>
    intro M' hM st m hm
    obtain ⟨h0, hk⟩ := hM
    refine setsK_bind _ _ _ _ m ?_
    rcases st with ⟨_ | t, b⟩
    · refine setsK_map _ _ _ _ m ?_
      cases hy : y.isOra with
      | true =>
        have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) M' := fun r => by simpa [hy] using hk r
        rcases y with z | fn | _ | _ | _
        · exact setsK_readF _ _ m (fun r => ih r M' (hk' r) _ m hm) _
        · exact setsK_readF _ _ m (fun r => ih r M' (hk' r) _ m hm) _
        all_goals exact absurd hy (by simp [Move.isOra])
      | false =>
        have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) (M' - 1) := fun r => by simpa [hy] using hk r
        rcases y with z | fn | _ | _ | _
        · exact absurd hy (by simp [Move.isOra])
        · exact absurd hy (by simp [Move.isOra])
        all_goals exact ih _ (M' - 1) (hk' _) _ m (by omega)
    · cases hy : y.isOra with
      | true =>
        have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) M' := fun r => by simpa [hy] using hk r
        show SetsK _ ((if y.isOra = true then (fun r => (r.1, (some r.2, b))) <$> readF (P.step y 0 t)
            else Prog.ask (Sum.inl (Call.set (setDist src y t))) fun z =>
              (fun r => (r.1.1, (some r.1.2, b || r.2))) <$> readFlag (P.step y z.2 t)) :
              Prog FAll FAns (y.Reply × (Option P.σ × Bool))) m _
        rw [if_pos hy]
        exact setsK_map _ _ _ _ m (setsK_readF _ _ m (fun r => ih r.1 M' (hk' r.1) _ m hm) _)
      | false =>
        have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) (M' - 1) := fun r => by simpa [hy] using hk r
        have h1 : 1 ≤ M' := by simpa [hy] using h0
        rw [answer_msgF k P src b hy]
        refine ⟨by omega, good_setDist hS y t, fun z _ => ?_⟩
        exact setsK_map _ _ _ _ (m - 1) (setsK_readFlag _ _ (m - 1) (fun r => ih r.1.1 (M' - 1) (hk' r.1.1) _ (m - 1)
          (by omega)) _)

theorem sets_toFresh (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (hS : P.Sourced Inv src) (A : Attacker G α) (M : ℕ) (hM : Sends Move.isOra A M) :
    Sets (ENNReal.ofReal (3 / 2 ^ 512)) ((toFresh k P src).run (framed A)) M := by
  refine sets_keeps _ Point.dist _ M _ ?_
  refine setsK_map _ _ _ _ M ?_
  show SetsK _ ((Prog.draw (PMF.uniformOfFintype (Party G → Dig)) fun s =>
    (fun t => (fun j => (k.K.gen (s j)).1, (some t, false))) <$> readF (P.first s)).bind fun r => _) M _
  intro s _
  refine setsK_bind _ _ _ _ M (setsK_map _ _ _ _ M (setsK_readF _ _ M (fun t => ?_) _))
  exact sets_served k P Inv src hS _ M (hM _) _ M le_rfl
end Refine.MoulinMajorityFull
