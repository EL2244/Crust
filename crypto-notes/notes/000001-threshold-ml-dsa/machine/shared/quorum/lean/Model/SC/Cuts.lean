import Model.SC.Main
import Model.SK.Cuts
/-! The same behind the clock. -/
namespace E2E.RO
open Classical Skel E2E
variable {K : Kem1}
def CCmd.isHear : CCmd K → Bool | .base q => q.isHear | _ => false
/-- The end fin, if the windows are calm or each session is borne. -/
noncomputable def calmOr {α : Type} (C : Clock) (U : Setup) (fin : Env → α → RWorld K → BP K Bool) (E : Env) (o : α × CSt) (s : RWorld K) :
    BP K Bool := if (∀ d, Dated.holds .act C (U.com d) d o.2) ∨ Borne U s then fin E o.1 s else .ret false
end E2E.RO
namespace E2E.SK.T
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type} (C : Clock)

/-- A step of the clock makes one call at most, and acts only grow. -/
theorem clk_shape (c : CSt) (q : CCmd K) : (∃ p n x, q = .base (.hear p n x)) ∨ q.isHear = false ∧
    ((∃ r, clk C c q = .ret r ∧ c.acts ⊆ r.2.acts) ∨ ∃ (q' : RCmd K) (φ : RAns K → RAns K × CSt), q'.isHear = false ∧
      clk C c q = .ask q' (fun a => .ret (φ a)) ∧ ∀ a, c.acts ⊆ (φ a).2.acts) := by
  have rf := List.Subset.refl c.acts
  cases q with
  | tick d => exact .inr ⟨rfl, .inl ⟨_, rfl, rf⟩⟩
  | base q =>
    have tg : ∀ h, q.isHear = false → ∀ T : Prog (RCmd K) (RAns K) (RAns K × CSt), T = (match c.procs[h]? with
        | none => .ret (.quiet, c)
        | some X => if X.born + C.life ≤ c.now then .ask (.drop h) fun _ => .ret (.quiet, c) else .ask q fun a => .ret (a, c.took h X)) →
        (∃ r, T = .ret r ∧ c.acts ⊆ r.2.acts) ∨ ∃ (q' : RCmd K) (φ : RAns K → RAns K × CSt), q'.isHear = false ∧
          T = .ask q' (fun a => .ret (φ a)) ∧ ∀ a, c.acts ⊆ (φ a).2.acts := fun h e T x => by
      subst x
      split
      · exact .inl ⟨_, rfl, rf⟩
      · split
        · exact .inr ⟨_, _, rfl, rfl, fun _ => rf⟩
        · refine .inr ⟨_, _, e, rfl, fun _ => ?_⟩
          unfold CSt.took; dsimp only; split
          · exact List.subset_cons_self ..
          · exact rf
    cases q with
    | hear p n x => exact .inl ⟨p, n, x, rfl⟩
    | task p hd nm x y =>
      refine .inr ⟨rfl, .inr ⟨.task p hd nm (c.now / C.per) y, fun a => match a with
        | .hello .. => (a, c.drew p (p, hd.byte, decide (hd.kind = .reshare ∧ p.1 = hd.newDesc), c.now / C.per, y))
        | _ => (a, c), rfl, ?_, fun a => ?_⟩⟩
      · rw [clk]; congr 1; funext a; cases a <;> rfl
      · cases a <;> first | exact rf | exact (SC.drew_sub ..).1
    | copy h =>
      refine .inr ⟨rfl, .inr ⟨_, _, rfl, rfl, fun _ => ?_⟩⟩
      unfold CSt.image; dsimp only; split <;> exact rf
    | first | reply | handed | fin | request | «unseal» | phase | check | free => exact .inr ⟨rfl, tg _ rfl _ rfl⟩
    | _ => exact .inr ⟨rfl, .inr ⟨_, _, rfl, rfl, fun _ => rf⟩⟩
theorem clk_hear (c : CSt) (p n x) : clk (K := K) C c (.base (.hear p n x)) = .ask (.hear p n x) fun a => .ret (a, c) := rfl
theorem clk_acts (c : CSt) (q : CCmd K) : All (fun r => c.acts ⊆ r.2.acts) (clk C c q) := by
  rcases clk_shape C c q with ⟨p, n, x, rfl⟩ | ⟨_, ⟨r, e, h⟩ | ⟨q', φ, _, e, h⟩⟩
  · exact fun _ => List.Subset.refl _
  · rw [e]; exact h
  · rw [e]; exact h
theorem calm_back {U : Setup} {c c' : CSt} (h : c.acts ⊆ c'.acts) (w : ∀ d, Dated.holds .act C (U.com d) d c') (d : Nat) :
    Dated.holds .act C (U.com d) d c := fun t => by
  refine Nat.lt_of_le_of_lt ?_ (w d t)
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun i _ x => decide_eq_true ((of_decide_eq_true x).imp id fun ⟨u, a, b, e⟩ => ⟨u, a, b, h e⟩)
theorem onlyH_calmOr (U : Setup) {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) : OnlyH (calmOr C U fin) := fun E o s => by
  unfold calmOr
  split
  · exact hf E _ _
  · trivial
theorem halts_timed (U : Setup) {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) (E : Env) (T : Prog (CCmd K) (RAns K) α) (c : CSt) :
    Halts (calmOr C U fin E) (calmOr C U (orCut fin) E) (T.via (clk C) c) ((stop CCmd.isHear T).via (clk C) c) := by
  induction T generalizing c with
  | ret x => exact .ret _ _ fun s => cuts_if (hf E x s)
  | coin d k ih => exact .coin d fun b => ih b c
  | ask q k ih =>
    rw [stop, Prog.via, Prog.via]
    rcases clk_shape C c q with ⟨p, n, x, rfl⟩ | ⟨o, ⟨r, e, -⟩ | ⟨q', φ, o', e, -⟩⟩
    · refine .ask _ (fun a y => ?_) fun _ => ⟨(none, c), rfl, fun s => ?_⟩
      · have y : ((CCmd.base (.hear p n x) : CCmd K).isHear && a.isCut) = false := y
        simp only [Prog.bind, y]; exact ih a c
      · by_cases b : (∀ d, Dated.holds .act C (U.com d) d c) ∨ Borne U s
        · exact .inl (if_pos b)
        · refine .inr fun a => (All.via (I := fun c' : CSt => c.acts ⊆ c'.acts)
            (fun t q h => (clk_acts C t q).mono fun _ y => List.Subset.trans h y) (k a) c (List.Subset.refl _)).mono fun y z t h => ?_
          unfold calmOr
          rw [if_neg fun v => b (v.imp (calm_back C z) (borne_back h))]; rfl
    · simp only [e, Prog.bind, o]; exact ih _ _
    · simp only [e, Prog.bind, o]
      exact .ask q' (fun a _ => ih _ _) fun y => by rw [o'] at y; cases y
theorem cuts_timed (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (A : CAdv K α) {fin : Env → α → RWorld K → BP K Bool}
    (hf : OnlyH fin) (E : Env) : Cuts (rprog U cap np named (fun _ => True) (timed C A) (calmOr C U fin) E)
      (rprog U cap np named (fun _ => True) (timed C fun E => stop CCmd.isHear (A E)) (calmOr C U (orCut fin)) E) := by
  unfold rprog
  simp only [if_true]
  exact (halts_timed C U hf E (A E) {}).cuts U cap E np named {}
theorem stops_timed (T : Prog (CCmd K) (RAns K) α) (c : CSt) :
    Stops ((T.via (clk C) c).map (·.1)) (((stop CCmd.isHear T).via (clk C) c).map (·.1)) := by
  unfold Prog.map
  induction T generalizing c with
  | ret x => exact .ret x
  | coin d k ih => exact .coin d fun b => ih b c
  | ask q k ih =>
    rw [stop, Prog.via, Prog.via]
    rcases clk_shape C c q with ⟨p, n, x, rfl⟩ | ⟨o, ⟨r, e, -⟩ | ⟨q', φ, o', e, -⟩⟩
    · refine .ask _ fun a y => ?_
      have y : ((CCmd.base (.hear p n x) : CCmd K).isHear && a.isCut) = false := y
      simp only [Prog.bind, y]; exact ih a c
    · simp only [e, Prog.bind, o]; exact ih _ _
    · simp only [e, Prog.bind, o]; exact .ask q' fun a _ => ih _ _

end E2E.SK.T
