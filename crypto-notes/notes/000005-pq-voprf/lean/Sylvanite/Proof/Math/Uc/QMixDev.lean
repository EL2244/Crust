import Sylvanite.Proof.Math.Uc.QMixGuess
import Sylvanite.Proof.Math.Uc.QMixFaith
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Quantum.DevSylv
/-! A client under a key of the adversary rarely accepts a deviation in world 1. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF Suite Privacy
open Function (partialInv)
open Sylvanite.Comp hiding pure bind

private theorem ends_subst {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {p : Comp Q R α} {P} (h : p.Ends P)
    (g : ∀ q, Comp Q' R' (R q)) : (p.subst g).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | sample p f _ ih => exact .sample _ _ ih
  | query b f _ ih => exact Ends.bind' _ ih

section
variable {Q O : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} (D : Dummy S)
  (Y : Engine M W Leak) (v : Bool) (out : Y.σ → Site → W.M.Prog (Option O)) (made : List (Scheme.Given Leak))

/-- What follows the verdict of a session under a key of the adversary. -/
noncomputable def verdictDone (j : ℕ) (s : Mid D) (e : Session)
    (o : ((Leak × Option (List (Option Bytes))) × D.St) × Low Y) :
    W.M.Prog ((List Leak × Option (List Bytes)) × (Mid D × Low Y)) :=
  let s' := { s with sessions := s.sessions.set j (some (.inr (e, o.1.2))) }
  match o.1.1.2 with
  | none => pure (([o.1.1.1], none), { s' with rejected := s.rejected + 1 }, o.2)
  | some ls => (fun ys => (([o.1.1.1], some (ys.map (·.elim [] W.bytes))), { s' with
      rejected := s.rejected + 0
      flags.dev := s.flags.dev ∨ (v ∧ ∃ a ∈ ls, a ≠ none), flags.zero := s.flags.zero ∨ none ∈ ys }, o.2)) <$>
      (e.inputs.zip ls).mapM fun p => out o.2.1 (e.ref, p.2, e.tag, p.1)

theorem step_verdict {lim : ℕ∞} {j resp} {s : Mid D} {t e st} (h : s.sessions[j]?.join = some (.inr (e, st)))
    (hl : ¬ lim ≤ s.rejected) : step D Y v out made lim (.inr (.cli (.finish j resp))) (s, t) =
      onOracle Y s.patch (D.finish st resp) t >>= verdictDone D Y v out j s e := by
  simp only [step, answer, h, hl, if_false, map_bind]
  congr 1; funext ⟨⟨⟨l, ls⟩, st'⟩, t'⟩
  cases ls <;> simp [verdictDone, map_def]

theorem verdictDone_ends (j s e o) : (verdictDone D Y v out j s e o).Ends fun r =>
    s.rejected + (if o.1.1.2.isSome then 0 else 1) ≤ r.2.1.rejected ∧
    (r.2.1.flags.dev → s.flags.dev ∨ ∃ ls ∈ o.1.1.2, ∃ a ∈ ls, a ≠ none) := by
  obtain ⟨⟨⟨l, _ | ls⟩, st⟩, t⟩ := o
  · exact .pure _ ⟨le_rfl, .inl⟩
  · exact Ends.bind' _ fun _ => .pure _ ⟨le_rfl, fun h => h.imp_right fun h => ⟨ls, rfl, h.2⟩⟩

theorem onOracle_ends {β} {p : Comp Q R β} {P} (h : p.Ends P) (L t) :
    (onOracle Y L p t).Ends fun o => P o.1 := by
  unfold onOracle
  induction h generalizing t with
  | pure a ha => exact .pure _ ha
  | sample p g _ ih => exact .sample _ _ fun b => ih b t
  | query b g _ ih => exact Ends.bind' _ fun o => ih _ _

theorem step_other {lim : ℕ∞} (q) (s : Mid D) (t)
    (h : ∀ j resp e st, q = .inr (.cli (.finish j resp)) → s.sessions[j]?.join = some (.inr (e, st)) →
      lim ≤ s.rejected) : (step D Y v out made lim q (s, t)).Ends fun r =>
    s.rejected ≤ r.2.1.rejected ∧ (r.2.1.flags.dev → s.flags.dev) := by
  have live : ∀ q i d, (onLive D Y v q i d (s, t)).Ends fun r =>
      s.rejected ≤ r.2.1.rejected ∧ (r.2.1.flags.dev → s.flags.dev) := fun q i d => by
    unfold onLive; split_ifs
    exacts [Ends.bind' _ fun _ => .pure _ ⟨le_rfl, id⟩, .pure _ ⟨le_rfl, id⟩]
  rcases q with ((I | q) | q) | (⟨_, h'⟩  | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, tag, xs⟩ | ⟨j, resp⟩)
  iterate 3 exact Ends.bind' _ fun _ => .pure _ ⟨le_rfl, id⟩
  · exact h'.elim
  · exact .pure _ ⟨le_rfl, id⟩
  · exact live (.corrupt _) _ _
  · exact live (.upkeep _) _ _
  · exact live (.eval ..) _ _
  · exact live (.value ..) _ _
  · exact live (.check ..) _ _
  · refine Ends.bind' _ fun ⟨⟨l, ck⟩, t⟩ => ?_
    rcases ck with _ | ck
    · exact .pure _ ⟨le_rfl, id⟩
    dsimp only
    split_ifs
    exacts [Ends.bind' _ fun _ => .pure _ ⟨le_rfl, id⟩, .pure _ ⟨le_rfl, id⟩,
      Ends.bind' _ fun _ => .pure _ ⟨le_rfl, id⟩]
  · simp only [step, answer]
    split_ifs
    · exact Ends.bind' _ fun _ => .pure _ ⟨le_rfl, id⟩
    · exact Ends.bind' _ fun ⟨⟨l, ck⟩, t⟩ => .pure _ (by cases ck <;> exact ⟨le_rfl, id⟩)
    · exact .pure _ ⟨le_rfl, id⟩
  · simp only [step, answer]
    split
    exacts [.pure _ ⟨le_rfl, id⟩, Ends.bind' _ fun _ => .pure _ ⟨le_rfl, id⟩,
      Ends.bind' _ fun _ => .pure _ ⟨le_rfl, id⟩]
  · simp only [step, answer]
    split
    · exact .pure _ ⟨le_rfl, id⟩
    split_ifs with hl
    · exact .pure _ ⟨le_rfl, id⟩
    rename_i e he
    rcases e with j' | ⟨e, st⟩
    · exact Ends.bind (P := fun o => o.2.1 = s) (Ends.bind' _ fun _ => .pure _ rfl)
        fun o ho => .pure _ ⟨Nat.le_add_right .., fun d => ho ▸ d⟩
    · exact (hl (h _ _ _ _ rfl he)).elim
end

variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} {T : Final.Setting C (Nz C c k)} {α β : Type}
  {M : Reg Bytes} {V : Eng C c k RR M} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)}
  {X : (C.suite (Nz C c k)).cl.Sim} {code : X.Code} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]
  {blank : Digest} {nameOf : Site → Option (Name C)}

theorem compiled_bind' (p : (Wd V blank).M.Prog α) (f : α → (Wd V blank).M.Prog β) (τ) :
    compiled T V blank (p >>= f) τ = compiled T V blank p τ >>= fun o => compiled T V blank (f o.1) o.2 := by
  unfold compiled toProg; rw [Comp.subst_bind, sim_bind]

theorem compiled_map' (p : (Wd V blank).M.Prog α) (f : α → β) (τ) :
    compiled T V blank (f <$> p) τ = Prod.map f id <$> compiled T V blank p τ := by
  rw [map_def, compiled_bind', map_def]; rfl

theorem compiled_ends {p : (Wd V blank).M.Prog α} {Q} (h : p.Ends Q) (τ) :
    (compiled T V blank p τ).Ends fun o => Q o.1 := by
  induction h generalizing τ with
  | pure a h => exact .pure _ h
  | sample p k _ ih => exact .sample _ _ fun b => ih b τ
  | query x k _ ih =>
    rw [show Comp.query x k = ask x >>= k from rfl, compiled_bind']
    exact Ends.bind' _ fun o => ih _ _

/-- A handler of the world, carried out. -/
noncomputable def carried {Y σ : Type} {RY : Y → Type} (h : ∀ y, σ → (Wd V blank).M.Prog (RY y × σ)) (y : Y)
    (s : σ × Fix P) : ΩProg V (RY y × σ × Fix P) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> compiled T V blank (h y s.1) s.2

theorem compiled_sim' {Y σ : Type} {RY : Y → Type} (h : ∀ y, σ → (Wd V blank).M.Prog (RY y × σ))
    (A : Comp Y RY α) (s τ) : compiled T V blank (A.sim h s) τ =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> A.sim (carried (T := T) h) (s, τ) := by
  induction A generalizing s τ with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b s τ)
  | query y f ih =>
    rw [sim_query, sim_query, compiled_bind', carried, bind_map_left, map_bind]
    exact congrArg _ (funext fun o => ih _ _ _)

theorem compiled_outer (lk : Comp (Z C c k QR) (RZ C c k QR RR) α) (f : Fn) (τ) :
    compiled T V blank (((lk.subst fun z => askE V (.inl z)).subst (emitWide encD blank (Name C))).sim access f) τ =
      (fun a => ((a, f), τ)) <$> liftR (liftL lk) := by
  induction lk with
  | pure a => rfl
  | sample p g ih => exact congrArg (Comp.sample p) (funext ih)
  | query z g ih => exact congrArg (Comp.query _) (funext ih)

theorem patch_none {refs} {L : Log Bytes (RB Bytes Block)}
    (h : ∀ e ∈ L, ∃ q i, T.β.dec e.1 = some ⟨.inl (.inr (.inl q)), i⟩) {b} (hb : fgn T.β refs b) :
    L.get b = none := by
  by_contra n
  obtain ⟨e, he, rfl⟩ := Log.get_ne_none.1 n
  obtain ⟨q, i, d⟩ := h e he
  simp [fgn, d, kidOf] at hb

theorem run_foreign (F : Faithful T V) (H : ∀ x, Wide (RZ C c k QR RR) (RB Bytes Block) Digest x)
    {refs val} {L : Log Bytes (RB Bytes Block)}
    (hL : ∀ e ∈ L, ∃ q i, T.β.dec e.1 = some ⟨.inl (.inr (.inl q)), i⟩) {t : Low (Yd V blank)}
    (ht : F.Inv (fun z => H (.inl z)) refs val t.1) {p : Comp Bytes (RB Bytes Block) α}
    (hp : p.Cost (fun b => if fgn T.β refs b then 0 else 1) 0) (τ) {υ : Type} (e) (u : υ) :
    (compiled T V blank (onOracle (Yd V blank) L p t) τ).run (underH H e) u =
      (p.eval (T.β.toLocal.Φ (rd fun z => H (.inl z)) (F.side fun z => H (.inl z)))).map
        fun a => (((a, t), τ), u) := by
  induction p with
  | pure a => exact (PMF.pure_map (fun a => (((a, t), τ), u)) a).symm
  | sample q g ih => rw [eval_sample, PMF.map_bind]; exact congrArg q.bind (funext fun b => ih b (hp.of_sample b))
  | query b g ih =>
    obtain ⟨h0, hk⟩ := hp.of_query
    have hb : fgn T.β refs b := by by_contra n; simp [n] at h0
    obtain ⟨lk, e1, e2⟩ := F.foreign b
    have e3 : compiled T V blank (sim (Yd V blank).toSimulator (.inl (.inr b)) t) τ =
        (fun a => ((a, t), τ)) <$> liftR (liftL lk) := by
      show compiled T V blank (_ <$> ((V.call (.inl (.inl b)) t.1).subst _).sim access t.2) τ = _
      rw [e2 _ _ _ _ ht hb, subst_map, sim_map]
      erw [compiled_map', compiled_map', compiled_outer]
      simp only [map_def, bind_assoc]
      rfl
    rw [onOracle, sim_query, patch_none hL hb, compiled_bind']
    erw [e3]
    rw [bind_map_left, Comp.run_bind, underH_liftR, eval_query]
    have : (liftL lk : Comp _ (Wide (RZ C c k QR RR) (RB Bytes Block) Digest) _).eval H =
        lk.eval fun z => H (.inl z) := eval_subst_of _ _ _ (fun _ => rfl) lk
    rw [this, e1, PMF.pure_map, PMF.pure_bind]
    exact ih _ ((hk _).mono (by omega))

attribute [local instance] sumFin sumNe

/-- The answers of the check hash are its digests. -/
def chk : ∀ q : Z C c k QR ⊕ (Bytes ⊕ Point), Wide (RZ C c k QR RR) (RB Bytes Block) Digest q → Option Digest
  | .inl (.inl (.inl (.hc ..))), r => some r
  | _, _ => none

@[reducible] noncomputable def finWide (q : Z C c k QR ⊕ (Bytes ⊕ Point)) :
    Fintype (Wide (RZ C c k QR RR) (RB Bytes Block) Digest q) :=
  sumFin (RΩ := RZ C c k QR RR) (RP := XR (RB Bytes Block) Digest) q
attribute [local instance 10000] finWide

theorem chk_le (q) (d) : Pr (unif (Wide (RZ C c k QR RR) (RB Bytes Block) Digest) q)
    (fun r => chk q r = some d) ≤ (2 ^ num(digestBits) : ℝ≥0∞)⁻¹ := by
  rcases q with (((_ | _ | _ | _ | _ | _) | q) | q) | q
  case inl.inl.inl.hc =>
    refine (Hidden.pr_unif_unique fun a b ha hb => Option.some.inj (ha.trans hb.symm)).trans (le_of_eq ?_)
    rw [← Nizk.KeyCfg.card_digest]
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (Fintype.card_congr (.refl Digest))
  all_goals exact (pr_eq_zero fun _ _ h => by simp [chk] at h).le.trans zero_le

theorem labels_one {n} {δ : Fin n → P.F} (h : δ = 1) : ¬ ∃ a ∈ (List.ofFn δ).map labelOf, a ≠ none := by
  rintro ⟨a, ha, n⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hd
  exact n (by simp [labelOf, h])

variable (F : Faithful T V) (hι : Lowers T ι) {v : Bool} {u : ℕ} {lim : ℕ∞}

def wFin : (Op (RB Bytes Block) M ⊕ Bytes) ⊕ Call (fun _ : Bytes => False) → ℕ :=
  Sum.elim (fun _ => 0) fun | .cli q => q.wFinish | _ => 0

include hι in
theorem tested_or {ε} (hS : (C.suite (Nz C c k)).SelSound ε) (hn : P.nChk ≠ 0) (made x)
    (s : (Mid (Dum T ι code) × Low (Yd V blank)) × Fix P) :
    (∃ (t : Test _ Digest (Fin P.nChk → Option (Fin P.nMain)) ε), ∃ K, Tested chk
      (carried (T := T) (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) made lim)) wFin
      (fun H s => Base ι code blank F (fun z => H (.inl z)) made s.1.1 s.1.2 s.2)
      (·.1.1.flags.dev) (·.1.1.rejected) lim x s t K) ∨
    ∀ H : ∀ x, Wide (RZ C c k QR RR) (RB Bytes Block) Digest x,
      Base ι code blank F (fun z => H (.inl z)) made s.1.1 s.1.2 s.2 →
      (carried (T := T) (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) made lim) x s).EndsOn (okAt H)
        fun o => o.2.1.1.flags.dev → s.1.1.flags.dev := by
  obtain ⟨⟨s, t⟩, τ⟩ := s
  by_cases h : ∃ j resp e st, x = .inr (.cli (.finish j resp)) ∧ s.sessions[j]?.join = some (.inr (e, st)) ∧
      ¬ lim ≤ s.rejected
  swap
  · refine .inr fun H _ => EndsOn.map (((compiled_ends (step_other _ _ v _ made x s t fun j r e st a b => ?_)
      τ).mono fun o ho => ho.2).on _)
    by_contra n; exact h ⟨j, r, e, st, a, b, n⟩
  obtain ⟨j, resp, e, st, rfl, he, hl⟩ := h
  have quiet : ((Dum T ι code).finish st resp).Ends (fun o => ¬ ∃ ls ∈ o.1.2, ∃ a ∈ ls, a ≠ none) → ∀ H,
      (carried (T := T) (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) made lim)
        (.inr (.cli (.finish j resp))) ((s, t), τ)).EndsOn (okAt H) fun o => o.2.1.1.flags.dev → s.flags.dev := by
    intro q H
    refine EndsOn.map ((compiled_ends (Q := fun o : _ × Mid (Dum T ι code) × _ => o.2.1.flags.dev → s.flags.dev) ?_ τ).on _)
    erw [step_verdict _ _ v _ made he hl]
    exact (onOracle_ends _ q _ _).bind fun o ho =>
      (verdictDone_ends ..).mono fun r hr d => (hr.2 d).resolve_right ho
  have no : ∀ (l : ℕ) (st : Option (Final.Dummy P)), ¬ ∃ ls ∈ (((l, none), st) :
      (ℕ × Option (List (Option Bytes))) × _).1.2, ∃ a ∈ ls, a ≠ none := fun _ _ ⟨_, h, _⟩ => by cases h
  obtain _ | ⟨kid, tg, ct, z⟩ := st
  · exact .inr fun H _ => quiet (.pure _ (no _ none)) H
  rcases er : partialInv T.W.resp resp with _ | r
  · refine .inr fun H _ => quiet ?_ H
    simp only [Dum, dummy, Scheme.ClientSim.lower, clientSim, er]
    exact .pure _ (no _ none)
  have ef : (Dum T ι code).finish (some (kid, tg, ct, z)) resp = (fun ok : Bool => ((0, if ok then
      some ((List.ofFn ((C.suite _).delta z r)).map labelOf) else none), none)) <$>
      (liftR ((C.seeding _).lift ((C.suite _).simAccept kid tg ct z r)) : Comp (TQ C _) (TR C _) _).subst ι := by
    simp only [Dum, dummy, Scheme.ClientSim.lower, clientSim, er, subst_map, Functor.map_map]
    congr 1; funext ok; cases ok <;> rfl
  by_cases hδ : (C.suite (Nz C c k)).delta z r = 1
  · refine .inr fun H _ => quiet ?_ H
    rw [ef]
    refine Ends.bind' _ fun ok => .pure _ ?_
    rintro ⟨ls, h, a⟩
    cases ok <;> cases h
    exact labels_one hδ a
  by_cases hy : ∃ i, r.y i ^ P.l ≠ 1
  · refine .inr fun H _ => quiet ?_ H
    rw [ef, show (C.suite _).simAccept kid tg ct z r = _ from if_pos hy]
    exact .pure _ (no _ none)
  rcases hd : r.hc with _ | d
  · refine .inr fun H _ => quiet ?_ H
    have : ((C.suite _).simAccept kid tg ct z r).Ends (· = false) := by
      rw [show (C.suite _).simAccept kid tg ct z r = _ from (if_neg hy).trans (if_neg hn), hd]
      exact Ends.bind' _ fun sel => Ends.bind' _ fun _ => .pure _ rfl
    rw [ef]
    exact (ends_subst (ends_subst (ends_subst this _) _) _).bind fun ok h => .pure _ (by subst h; exact no _ none)
  by_cases hz : ∀ j, z j ≠ 0
  swap
  · refine .inr fun H b => (hz ?_).elim
    obtain ⟨_, _, -, -, -, -, -, -, h⟩ := b.sessions e _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 he))
    exact (h _ rfl).2.2
  let post : Bool → (ℕ × Option (List (Option Bytes))) × Option (Final.Dummy P) := fun ok =>
    ((0, if ok then some ((List.ofFn ((C.suite _).delta z r)).map labelOf) else none), none)
  let f := fun o : (_ × Low (Yd V blank)) × Fix P => (fun o => (o.1.1, o.1.2, o.2)) <$>
    compiled T V blank (verdictDone (Dum T ι code) (Yd V blank) v (outd V blank nameOf) j s e o.1) o.2
  let pt : (Fin P.nChk → Option (Fin P.nMain)) → Z C c k QR ⊕ (Bytes ⊕ Point) := fun sel =>
    .inl (.inl (.inl (.hc kid tg ct r.y (checkVals z r sel))))
  left
  refine ⟨⟨((C.suite (Nz C c k)).Dsel, pt, d), fun q => ?_⟩, fun ok => f ((post ok, t), τ), ?_⟩
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    by_cases e : ∃ s, (.inl (.inl (.inl (.hc kid tg ct r.y (checkVals z r s)))) :
        Z C c k QR ⊕ (Bytes ⊕ Point)) = q
    · obtain ⟨s, rfl⟩ := e
      refine le_trans (Pr_mono _ fun s' _ h => ?_) (checkVals_le hS hz
        (fun i => not_not.1 fun h => hy ⟨i, h⟩) hδ (checkVals z r s))
      injection h with h; injection h with h; injection h with h; injection h
    · exact (pr_eq_zero fun s _ h => e ⟨s, h⟩).le.trans zero_le
  refine ⟨⟨rfl, hl, fun ok => ?_⟩, fun H b => ?_⟩
  · refine (compiled_ends (verdictDone_ends ..) τ).bind fun o ho => .pure _ ?_
    cases ok
    · exact ⟨ho.1, fun d => (ho.2 d).imp_right fun h => (no _ none h).elim⟩
    · exact ⟨ho.1, fun _ => .inr rfl⟩
  obtain ⟨ck, tg', ha, -, -, -, -, -, h⟩ := b.sessions e _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 he))
  obtain ⟨l, hl'⟩ := b.asked _ ha
  obtain rfl : kid = ck.kid := (h _ rfl).1
  have key := fun sel => hι.keyed (Inside.refs made) (.inl (.inl (.hc ck.kid tg ct r.y (checkVals z r sel))))
    ck.kid rfl (b.loaded l ck hl').1
  have et : (Dum T ι code).finish (some (ck.kid, tg, ct, z)) resp = Comp.coin (C.suite _).Dsel >>= fun sel =>
      (fun a : Digest => post (@decide (some a = some d) (Classical.propDecidable _))) <$>
        ι (.inr (.inl (.inl (.hc ck.kid tg ct r.y (checkVals z r sel))))) := by
    erw [ef, simAccept_test (S := C.suite (Nz C c k)) hn hy hd]
    exact congrArg (Comp.sample _) (funext fun sel => bind_assoc (ι _) _ _)
  obtain ⟨val, hv, -⟩ := b.inv
  let m := compiled T V blank (onOracle (Yd V blank) s.patch
    ((Dum T ι code).finish (some (ck.kid, tg, ct, z)) resp) t) τ
  refine ⟨_, m, f, fun ok => ((post ok, t), τ), ?_, fun _ => rfl, fun υ e' u' => ?_⟩
  · unfold carried
    erw [step_verdict _ _ v _ made he hl, compiled_bind', map_bind]
  · refine (run_foreign F H b.patch hv (by
      rw [et]; exact .sample _ _ _ fun sel => (key sel).1.map _) τ e' u').trans ?_
    rw [et]
    refine (PMF.map_bind ..).trans (Eq.trans (congrArg _ (funext fun sel => ?_)) (PMF.map_bind ..).symm)
    refine (congrArg _ (Comp.eval_map ..)).trans ?_
    erw [(key sel).2, eval_read_toLocal, PMF.pure_map, PMF.pure_map]
    refine Eq.trans ?_ (PMF.pure_map ..).symm
    exact congrArg (fun b => PMF.pure (((post b, t), τ), u')) (decide_eq_decide.2 Iff.rfl)

variable {Z : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α}
  {j : List (CK C c k × Bytes × List Bytes) → Comp Bytes (RB Bytes Block) β} {qH qU qE qV qL qS qF Tq : ℕ}

theorem okAt_le (H : ∀ x, Wide (RZ C c k QR RR) (RB Bytes Block) Digest x) (x r) (h : okAt H x r) :
    okΩ V (fun z => H (.inl z)) x r := by
  rcases x with x | z | x
  exacts [trivial, h, trivial]

include hι in
theorem dev_le_of {ε}
    (start : ∀ H, Runs T V blank H (firstKeys (S := Sch T ι) (Yd V blank) v u ((Yd V blank).init, {}) >>=
      fun o => (o.1, ·) <$> tell (Yd V blank) (.names (Inside.refs o.1)) o.2) [] fun o =>
        Base ι code blank F H o.1.1 {} o.1.2 o.2)
    (next : ∀ H made q s t τ, Base ι code blank F H made s t τ →
      Runs T V blank H (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) made lim q (s, t)) τ fun o =>
        Base ι code blank F H made o.1.2.1 o.1.2.2 o.2) (hS : (C.suite (Nz C c k)).SelSound ε) (hn : P.nChk ≠ 0) {n : ℕ} (hl : lim ≤ n ∨ qF ≤ n)
    (hZ : Bound Z qH u qU qE qV qL qS qF)
    (hT : (compiled T V blank (judgedGame T V ι code blank nameOf v u lim Z j) []).Cost
      (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) Tq) :
    Pr (law₁ T V blank (judgedGame T V ι code blank nameOf v u lim Z j)) (fun o => o.1.2.flags.dev) ≤
      Scheme.devErr ε (2 ^ num(digestBits))⁻¹ n (Tq + qF) := by
  let pre := (fun o => (o.1.1, (({} : Mid (Dum T ι code)), o.1.2), o.2)) <$> compiled T V blank
    (firstKeys (S := Sch T ι) (Yd V blank) v u ((Yd V blank).init, {}) >>=
      fun o => (o.1, ·) <$> tell (Yd V blank) (.names (Inside.refs o.1)) o.2) []
  let fin := fun o : α × (Mid (Dum T ι code) × Low (Yd V blank)) × Fix P => compiled T V blank
    ((fun b => ((o.1, o.2.1.1), b.1)) <$> onOracle (Yd V blank) o.2.1.1.patch (j o.2.1.1.asked) o.2.1.2) o.2.2
  have e : compiled T V blank (judgedGame T V ι code blank nameOf v u lim Z j) [] = pre >>= fun o =>
      Comp.sim (carried (T := T) (step (Dum T ι code) (Yd V blank) v (outd V blank nameOf) o.1 lim)) Z o.2 >>= fin := by
    simp only [pre, judgedGame, midJ, compiled_bind', compiled_map', bind_map_left, bind_assoc]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
    erw [compiled_sim', bind_map_left]
    exact congrArg _ (funext fun o => (compiled_map' ..).symm)
  have := Tests.guess (E := fun o => o.1.1.2.flags.dev) chk_le (fun made => Tests.of chk
      (fun H x s h => EndsOn.map ((next _ made x _ _ _ h).weaken (okAt_le H))) (fun x s => ?_)
      (tested_or (nameOf := nameOf) (v := v) F hι hS hn made))
    (pre := pre) (fun H => EndsOn.map (((start _).weaken (okAt_le H)).mono fun o ho => ⟨ho, id⟩))
    Z (a := qF) (Cost.mono_weight (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact le_rfl) hZ.finish) hl fin
    (fun o => compiled_ends (Q := fun y : (α × Mid (Dum T ι code)) × β => y.1.2.flags.dev → o.2.1.1.flags.dev)
      (Ends.bind' _ fun _ => .pure _ id) _) (e ▸ hT.mono_weight (by
        rintro ((_ | _) | z | x)
        any_goals exact le_rfl
        · show wDig _ _ ≤ 1
          unfold wDig; split_ifs <;> simp
        · exact (if_neg fun ⟨_, h⟩ => h rfl).le))
  · refine le_of_eq_of_le ?_ this
    erw [← e, law₁, wOneP]
    simp only [Model.run, Pr_bind, Comp.run_map, Pr_map]; rfl
  · obtain ⟨⟨s, t⟩, τ⟩ := s
    refine (compiled_ends (Q := fun o : _ × Mid (Dum T ι code) × _ => s.rejected ≤ o.2.1.rejected) ?_ τ).bind fun o ho => .pure _ ho
    by_cases h : ∃ j resp e st, x = .inr (.cli (.finish j resp)) ∧ s.sessions[j]?.join = some (.inr (e, st)) ∧
        ¬ lim ≤ s.rejected
    · obtain ⟨j, resp, e, st, rfl, he, hl⟩ := h
      erw [step_verdict _ _ v _ made he hl]
      exact Ends.bind' _ fun _ => (verdictDone_ends ..).mono fun _ h => le_self_add.trans h.1
    · refine (step_other _ _ v _ made x s t fun j r e st a b => ?_).mono fun _ h => h.1
      by_contra n; exact h ⟨j, r, e, st, a, b, n⟩

end Sylvanite.Final.Uc.Mix
