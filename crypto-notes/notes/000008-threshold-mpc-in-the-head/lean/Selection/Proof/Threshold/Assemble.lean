import Selection.Proof.Threshold.Defs
import Selection.Proof.Threshold.Conflict
/-! The two hops give the bound of part (a). -/
namespace Selection.Thr
open Faest
open Faest.Prog hiding pure bind
open Protocol
variable {G : Protocol} {α : Type} (F : G.S.Functions)

def verdict (pk : G.S.PK) (o : Bits × G.S.Signature) : Prog G.S.All Bool :=
  (G.S.others (G.mu o.1)).bind fun μ => G.S.check pk μ o.2

/-- The forger, followed by the verification of its output. -/
def checked (pk : G.S.PK) (A : Prog G.Api (Bits × G.S.Signature)) : Prog G.Api ((Bits × G.S.Signature) × Bool) :=
  A.bind fun o => ((verdict pk o).lift (S := G.S.All) fun q => ask (S := G.Api) (.fn q)).bind fun ok => .pure (o, ok)

theorem sim_compute (pk w) (p : Prog G.S.All α) (s) :
    (G.compute p).simulate (G.S.preOracles pk w) s = p.bind fun a => .pure (a, s) := by
  have := simulate_forward' (S := G.S.PreSig) (h := G.S.preOracles pk w) (g := fun q => ask (S := G.S.PreSig) (.fn q))
    (g' := ask) (s := s) (fun _ => rfl) p
  rwa [lift_id] at this

theorem checked_real (pk w A s) : (checked pk A).simulate (G.oracles pk w) s =
    (A.simulate (G.oracles pk w) s).bind fun r => (G.call (verdict pk r.1)).bind fun ok => .pure ((r.1, ok), r.2) := by
  have (p : Prog G.S.All Bool) (s) := simulate_forward' (S := G.Api) (h := G.oracles pk w)
    (g := fun q => ask (S := G.Api) (.fn q)) (g' := fun q => ask (S := G.PrfSig) (.fn q)) (s := s) (fun _ => rfl) p
  simp only [checked, simulate_bind, this, simulate_pure, bind_assoc', pure_bind', call]

theorem checked_outer (pk A s) : (checked pk A).simulate (G.outer pk) s =
    (A.simulate (G.outer pk) s).bind fun r =>
      ((verdict pk r.1).lift (S := G.S.All) fun q => ask (S := G.TicketApi) (.fn q)).bind fun ok => .pure ((r.1, ok), r.2) := by
  have (p : Prog G.S.All Bool) (s) := simulate_forward' (S := G.Api) (h := G.outer pk)
    (g := fun q => ask (S := G.Api) (.fn q)) (g' := fun q => ask (S := G.TicketApi) (.fn q)) (s := s) (fun _ => rfl) p
  simp only [checked, simulate_bind, this, simulate_pure, bind_assoc', pure_bind']

theorem sim_inner (p : Prog G.S.All α) (s) :
    (p.lift (S := G.S.All) fun q => ask (S := G.TicketApi) (.fn q)).simulate G.inner s = (G.compute p).bind fun a => .pure (a, s) :=
  simulate_forward' (S := G.TicketApi) (h := G.inner) (g := fun q => ask (S := G.TicketApi) (.fn q))
    (g' := fun q => ask (S := G.S.PreSig) (.fn q)) (s := s) (fun _ => rfl) p

/-- The experiment with random functions for the PRF, and payoff `U`. -/
def real (A : G.Forger) (U : G.Outcome → Rat) : Rat :=
  ex F (G.S.others G.S.gen) fun kp => ex F (G.withRandom ((A kp.1).simulate (G.oracles kp.1 kp.2) {})) fun r => U (kp.1, r)

theorem ex_play (A : G.Forger) (U) : ex F (G.withRandom (G.play A)) U = real F A U := by
  simp only [real, ex_withRandom, play, bind_eq, pure_eq, X_bind, X_pure, X_call F passes_ideal]

def Fresh (o : G.Outcome) : Prop :=
  G.signed o.2.2.votes o.2.1.1 = false ∧ o.2.1.1 ∉ o.2.2.owned ∧ G.singleUse o.2.2.votes = true

theorem game_eq (A : G.Forger) : G.S.probWith F (G.withRandom (G.experiment A)) =
    real F A fun o => ex F (verdict o.1 o.2.1) fun ok => ind (ok = true ∧ Fresh o) := by
  rw [← ex_play]
  simp only [probWith_eq, ex_withRandom, experiment, bind_eq, pure_eq, X_bind, X_call F passes_ideal, wins, forged, ex_bind, ex_pure,
    verdict, Fresh, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, and_assoc]

def Unsent (o : (Bits × G.S.Signature) × Bool) (L : List Bits) : Prop := o.2 = true ∧ muOf F o.1.1 ∉ L

theorem reduction_eq (hG : G.Valid) (A : G.Forger) : G.S.probWith F (G.S.preGame (G.reduction A)) =
    ex F (G.S.others G.S.gen) fun kp =>
      ex F ((((checked kp.1 (A kp.1)).simulate (G.outer kp.1) {}).simulate G.inner {}).simulate (G.S.preOracles kp.1 kp.2) {})
        fun r => ind (Unsent F r.1.1.1 r.2.signed) := by
  simp only [probWith_eq, Scheme.preGame, reduction, checked_outer, bind_eq, pure_eq, simulate_bind, simulate_pure, sim_inner,
    sim_compute, ex_bind, ex_pure, verdict, ex_mu F hG, Unsent, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]

def Collide (o : G.Outcome) : Prop := ∃ m ∈ o.2.1.1 :: o.2.2.hashed, ∃ m' ∈ o.2.1.1 :: o.2.2.hashed,
  m ≠ m' ∧ (muOf F m = muOf F m' ∨ digestOf F o.1 m = digestOf F o.1 m')

theorem collide_le (hG : G.Valid) (A : G.Forger) :
    real F A (fun o => ind (Collide F o)) ≤ G.S.probWith F (G.crGame (G.collisionFinder A)) := by
  have both (pk l f) := ex_val F (det_mapList (fun m => det_bind (det_others (hG.mu_det m)) fun μ =>
    det_bind (det_others (hG.digest_det pk m)) (f := fun Y => .pure (m, μ, Y)) fun _ => trivial) l) f
  simp only [probWith_eq, crGame, collisionFinder, bind_eq, pure_eq, ex_bind, ex_pure, ex_play, both, val_mapList, val_bind,
    val_pure, ex_mu F hG, ex_digest F hG]
  refine ex_mono _ _ fun kp => ex_mono _ _ fun r => ind_mono ?_
  rintro ⟨m, hm, m', hm', hc⟩
  simp only [List.map_map, Function.comp_def]
  generalize hf : Option.or _ _ = hit
  obtain ⟨miss, found⟩ := either_key (muOf F) (digestOf F kp.1) _ hf
  cases hit with
  | none => exact absurd (miss rfl m hm m' hm' hc.2) hc.1
  | some x =>
    simpa only [Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, muOf, digestOf] using
      (found x.1 x.2 rfl).2.2

theorem winsReal {o : G.Outcome} {ok} (h : ok = true ∧ Fresh o) (hn : ¬Collide F o) : WinsReal F o.1 o.2.2 (Unsent F (o.2.1, ok)) := by
  refine ⟨h.2.2.2, fun m hm m' hm' e => Classical.byContradiction fun ne =>
    hn ⟨m, List.mem_cons_of_mem _ hm, m', List.mem_cons_of_mem _ hm', ne, .inr e⟩, fun L hL => ⟨h.1, fun hm => ?_⟩⟩
  obtain ⟨msg, ⟨hh, hs⟩, e⟩ := hL _ hm
  refine hn ⟨_, List.mem_cons_self, msg, List.mem_cons_of_mem _ hh, ?_, .inl e⟩
  rintro rfl
  exact hs.elim h.2.2.1 (by rw [h.2.1]; nofun)

theorem random_le (hG : G.Valid) (h1 : OuterHop G) (h2 : InnerHop G) {A : G.Forger} {n : Nat}
    (hA : ∀ pk, ((checked pk (A pk)).simulate (G.outer pk) {}).AtMost TicketQ.isRedeem n) :
    G.S.probWith F (G.withRandom (G.experiment A)) ≤ G.S.probWith F (G.S.preGame (G.reduction A)) +
      G.S.probWith F (G.crGame (G.collisionFinder A)) + (n : Rat) / 2 ^ G.S.lam := by
  have split : G.S.probWith F (G.withRandom (G.experiment A)) ≤
      real F A (fun o => ex F (verdict o.1 o.2.1) fun ok => ind (WinsReal F o.1 o.2.2 (Unsent F (o.2.1, ok)))) +
        real F A fun o => ind (Collide F o) := by
    rw [game_eq]
    simp only [real, ← ex_add]
    refine ex_mono _ _ fun kp => ex_mono _ _ fun r => ex_le_add _ _ fun ok => ?_
    exact Rat.le_trans (ind_mono fun h => Classical.or_iff_not_imp_right.2 (winsReal F h)) (ind_or_le _ _)
  have hops : real F A (fun o => ex F (verdict o.1 o.2.1) fun ok => ind (WinsReal F o.1 o.2.2 (Unsent F (o.2.1, ok)))) ≤
      G.S.probWith F (G.S.preGame (G.reduction A)) + (n : Rat) / 2 ^ G.S.lam := by
    rw [reduction_eq F hG]
    refine ex_le_add _ _ fun kp => Rat.le_trans ?_ (h2 F kp.1 kp.2 _ n (hA kp.1) fun o => Unsent F o.1)
    refine Rat.le_trans ?_ (h1 F kp.1 kp.2 (checked kp.1 (A kp.1)) (Unsent F))
    simp only [checked_real, ex_withRandom, X_bind, X_pure, X_call F passes_ideal]
    exact Rat.le_refl
  have := collide_le F hG A
  grind

theorem checked_count {p : Call G → Bool} (hp : ∀ q, p (.fn q) = false) {pk} {A : Prog G.Api _} {n} (h : A.AtMost p n) :
    (checked pk A).AtMost p n :=
  Count.bind1 h fun _ => (atMost_lift_zero (S := G.S.All) (g := fun q => ask (S := G.Api) (.fn q)) (fun q => Count.query0 (k := .pure) (hp q) fun _ => trivial) _).map _

end Selection.Thr
