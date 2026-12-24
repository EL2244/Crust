import Graupel.Flat.Proof.Seals.Wait
import Graupel.Flat.Tamper.Proof.Plan
import Graupel.Proof.Top.LiveTop
open Common.Hop
/-! # Flat Graupel: the game with one change, as the game with the dealer's own draw -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Common.Threshold
open Graupel.Tamper (Change Named Short mm bm)
open Keygen (fill hide)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} (win : Goal (scheme F T N) (Forgery types))
  (g : (z : Oracle) → z.Ans)
abbrev Mover (F : Primitives E) (T N : ℕ) :=
  Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) (Forgery types)
variable (C) in
/-- The run from a state before the change. -/
def rest (p : Mover F T N) (c : Config (scheme F T N)) : Prog Oracle Oracle.Ans Prop :=
  p.serve (answer F T N C) (false, c) >>= fun r => (fun won => r.2.1 ∧ Short r.2.2.shared ∧ won) <$> win r.1 r.2.2
/-- Two states that each change makes equal give the same run. -/
theorem rest_eq {c c' : Config (scheme F T N)} (at' : ∀ d, place d F.name c.log.pub = place d F.name c'.log.pub)
    (same : ∀ d W, config F T N C d W c = config F T N C d W c') (p : Mover F T N) :
    fixed g (rest C win p c) = fixed g (rest C win p c') := by
  induction p with
  | ret a =>
    have lost (c : Config (scheme F T N)) : fixed g (rest C win (.ret a) c) = .pure False :=
      (fixed_map ..).trans ((congrArg (PMF.map · _) (funext fun _ => propext ⟨fun u => (nomatch u.1), False.elim⟩)).trans
        (PMF.map_const ..))
    rw [lost, lost]
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih =>
    rcases x with (z | _ | _ | ⟨_, x⟩) | d
    exacts [ih _, ih _, ih _, x.elim, by
      have e (c : Config (scheme F T N)) (h : place d F.name c.log.pub = .wMatrix (F.name (d.table c'.log.pub.toTable).toPublished)) :
          fixed g (rest C win (.ask (.inr d) k) c) = fixed g ((k ()).serve (answer F T N C) (true, config F T N C d
            (g (.inl (.inr (.wMatrix (F.name (d.table c'.log.pub.toTable).toPublished))))) c) >>= fun r =>
              (fun won => r.2.1 ∧ Short r.2.2.shared ∧ won) <$> win r.1 r.2.2) := by
        rw [← Fixed.wMatrix.inj h]; rfl
      rw [e c (at' d), e c' rfl, same]]
theorem serve_drawn {G : Drawing} {α : Type} (p : Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) α) (s) :
    (p.via fun x => call (Sum.inl x)).serve (Keygen.answer G F T N C) (true, s) =
      (fun r => (r.1, true, r.2)) <$> p.serve (answer F T N C) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (bm ..).trans ((bind_congr fun r => ih ..).trans (Graupel.Tamper.mb ..).symm)
theorem rest_drawn {G : Drawing} (p : Mover F T N) (c) : ((p.via fun x => call (Sum.inl x)).serve (Keygen.answer G F T N C) (true, false, c) >>=
    fun r => (fun won => r.2.2.1 ∧ Short r.2.2.2.shared ∧ won) <$> win r.1 r.2.2.2) = rest C win p c :=
  (congrArg (· >>= _) (serve_drawn ..)).trans (bm ..)
theorem seeds_again {β : Type} (f : rowsSk.Sec → PMF β) :
    (rowsSk.secret.bind fun x => (rowsSk.secret.map (·.2)).bind fun w => f (x.1, w)) = rowsSk.secret.bind f := by
  have e : skSecrets 284.3 = (partsOf sparseTernary).bind fun S => (each 3 fun _ => partsOf (gauss 284.3)).map (S, ·) := rfl
  simp only [e, PMF.bind_bind, PMF.bind_map, comp_def, PMF.bind_const]
theorem passes_holds : Passes := fun E F T N C win A => by
  have count (z : Oracle) : Countable z.Ans := by
    rcases z with z | _
    exacts [Wait.top_countable z, inferInstance]
  have equal {p p' : Prog Oracle Oracle.Ans Prop} (h : ∀ g, fixed g p = fixed g p') :
      (Env.random Oracle.dist).Pr p ≤ (Env.random Oracle.dist).Pr p' := by
    have := Live.random_le Oracle.dist (p := p) (p' := p') (p'' := pure False) fun g => (congrArg (· True) (h g)).trans_le le_self_add
    rwa [Control.chance_zero (p := pure False) _ fun _ => id, add_zero] at this
  suffices h : ∀ g, fixed g _ = fixed g _ from le_antisymm (equal h) (equal fun g => (h g).symm)
  intro g
  let at' (z : Fixed) : z.Ans := g (.inl (.inr z))
  let keys (ρ seed : Key) (s Γ l x ok b b') : Keys :=
    ⟨⟨⟨ρ, image (at' (.expandA ρ)) s, seed, b, b'⟩, at' (.expandA ρ), at' (.halvesSk seed), at' (.halvesOk seed)⟩, s, Γ, l, x, ok⟩
  let table (κ : Keys) : Table := ⟨κ.table, at' (.wMatrix (F.name κ.table.toPublished)), at' (.zMatrix κ.table.seed)⟩
  let start (κ : Keys) (z : Party → RQ) K := begin F T N C (table κ) (Flat.dealt F T N (table κ) (fun i => ringElement κ.ok + z i) K)
  let Φ (κ : Keys) z K := fixed g (rest C win (A (start κ z K).1) ⟨(start κ z K).2.1, (start κ z K).2.2, κ⟩)
  let deal (Ψ : Keys → (Party → RQ) → (Party × Party → Key) → PMF Prop) := (unif Key).bind fun ρ => (unif Key).bind fun seed =>
    testedKey.bind fun s => (roundedGamma (gammaCentre s)).bind fun Γ => (each 5 fun _ => lockSecret).bind fun l =>
    rowsSk.secret.bind fun x => rowsOk.secret.bind fun ok => (rowsSk.body (at' (.halvesSk seed)) x (payloadSk x s Γ)).bind fun b =>
    (rowsOk.body (at' (.halvesOk seed)) ok (payloadOk x s.1 l ok)).bind fun b' => (zeroShares T).bind fun z =>
    (unif (Party × Party → Key)).bind fun K => Ψ (keys ρ seed s Γ l x ok b b') z K
  have again (κ : Keys) z K : fixed g ((Keygen.chosen F T N A (hide (start κ z K).1)).serve (Keygen.answer dealt F T N C)
      (false, false, ⟨(start κ z K).2.1, (start κ z K).2.2, κ⟩) >>= fun r =>
        (fun won => r.2.2.1 ∧ Short r.2.2.2.shared ∧ won) <$> win r.1 r.2.2.2) =
      (dealt.draw () κ).bind fun v => Φ (put κ v) z K := by
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    have view : (table (put κ v), fun i => ((hide (start κ z K).1).2 i).map fun s : State E => { s with secrets :=
        { s.secrets with table := table (put κ v), handle := F.hash (.sharing (table (put κ v)).toPublished T N) } }) =
        (start (put κ v) z K).1 := by
      refine congrArg _ (funext fun i => ?_)
      by_cases m : i ∈ C <;> simp only [start, begin, hide, m, if_true, if_false] <;> rfl
    refine Eq.trans (b := fixed g (rest C win (A (start (put κ v) z K).1)
      ⟨{ (start κ z K).2.1 with pub := fill v.1 (table κ) }, (start κ z K).2.2, put κ v⟩)) ?_ (rest_eq win g ?_ ?_ _)
    rotate_left
    · exact fun _ => rfl
    · exact fun _ _ => rfl
    rw [← view]
    refine Eq.trans ?_ (congrArg (fixed g) (rest_drawn (G := dealt) win _ _))
    rfl
  refine Eq.trans (b := deal Φ) rfl (Eq.trans ?_ (Eq.symm (Eq.trans (b := deal fun κ z K => (dealt.draw () κ).bind fun v =>
    Φ (put κ v) z K) (by simp only [← again]; rfl) rfl)))
  have draw (κ : Keys) (f : Values → PMF Prop) : (dealt.draw () κ).bind f = (roundedGamma (gammaCentre κ.s)).bind fun Γ =>
      (rowsSk.secret.map (·.2)).bind fun w => (rowsSk.body κ.table.halvesSk (κ.sk.1, w) (payloadSk (κ.sk.1, w) κ.s Γ)).bind fun b =>
      (rowsOk.body κ.table.halvesOk κ.ok (payloadOk (κ.sk.1, w) κ.s.1 κ.g κ.ok)).bind fun b' => f ((b, b'), Γ, w) := by
    simp only [Drawing.draw, bind, PMF.bind_bind, pure, PMF.pure_bind]
    rfl
  have back (ρ seed s Γ l x ok b b' v) : put (keys ρ seed s Γ l x ok b b') v = keys ρ seed s v.2.1 l (x.1, v.2.2) ok v.1.1 v.1.2 := rfl
  simp only [deal, draw, back]
  simp only [keys, PMF.bind_const]
  refine congrArg _ (funext fun ρ => congrArg _ (funext fun seed => congrArg _ (funext fun s => ?_)))
  simp only [← PMF.bind_comm (unif (Party × Party → Key))]
  refine congrArg _ (funext fun K => ?_)
  simp only [← PMF.bind_comm (zeroShares T)]
  refine congrArg _ (funext fun z => ?_)
  simp only [← PMF.bind_comm (roundedGamma _)]
  refine congrArg _ (funext fun Γ => congrArg _ (funext fun l => ?_))
  rw [PMF.bind_comm rowsSk.secret, PMF.bind_comm rowsSk.secret]
  exact congrArg _ (funext fun ok => (seeds_again _).symm)
end Graupel.Flat.Tamper
