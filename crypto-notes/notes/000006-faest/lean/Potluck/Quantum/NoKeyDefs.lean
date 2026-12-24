import Potluck.Quantum.Defs
import Potluck.Single.ForgeFinal
import Potluck.Single.Count
import Faest.Proof.TreeMuDefs
import Faest.QProof.QAtMost
/-! Game 6 and the two reductions as one run followed by different tests, and the queries of that run. -/
namespace Faest.Quantum.NoKey
open Prog hiding pure bind
open Single (Token openingOf)
open Ctx (hasTag tg)
variable {C : Ctx} {d : Nat} {α β : Type}

/-- `simToken` with `n` counters. -/
def tokenWith (n : Nat) (pk : PK C.P) : Prog C.SprSig (Token C × C.QRec) :=
  (C.sampleUntil n).bind fun ans => ((C.label pk).lift C.sprRO).bind fun lbl =>
  (ask (S := C.SprSig) (.new lbl (openingOf C ans))).bind fun o =>
  ((simDraft C pk lbl (openingOf C ans) o).lift C.sprRO).bind fun r => .pure ((r.1, ans), r.2)

theorem simToken_eq (pk : PK C.P) : simToken C pk = tokenWith (2 ^ 32) pk := by
  simp only [simToken, tokenWith, bind_eq, pure_eq]

theorem tokenWith_sim (n) (pk : PK C.P) (calls : List C.SprCall) : (tokenWith n pk).simulate C.sprOracles calls =
    (C.sampleUntil n).bind fun ans => (C.label pk).bind fun lbl => (bits 128).bind fun ivpre =>
    (vec (bits C.P.lam) (C.revealed (openingOf C ans)).length).bind fun nodes =>
    (simDraft C pk lbl (openingOf C ans) (ivpre, nodes.toList)).bind fun r =>
      .pure (((r.1, ans), r.2), ⟨lbl, openingOf C ans, ivpre, nodes.toList⟩ :: calls) := by
  unfold tokenWith
  rw [simulate_bind, Ctx.sampleUntil_spr, bind_assoc']
  refine congrArg _ (funext fun ans => ?_)
  rw [pure_bind', simulate_bind, Ctx.lift_spr, bind_assoc']
  refine congrArg _ (funext fun lbl => ?_)
  rw [pure_bind', simulate_bind, Ctx.sim_new]
  simp only [bind_assoc', pure_bind', simulate_bind (S := C.SprSig) C.sprOracles, Ctx.lift_spr, simulate_pure]

abbrev Made (C : Ctx) (qp : Nat) := Vector (Token C × C.QRec) qp × List C.SprCall
abbrev Result (C : Ctx) := ((Bits × Bits) × Live C) × List C.SprCall

def first (qp : Nat) (pk : PK C.P) : Prog C.O (Made C qp) := (vec (simToken C pk) qp).simulate C.sprOracles []

def second (A : C.QPreForger) {qp : Nat} (pk : PK C.P) (f : Result C → Prog C.O α) (x : Made C qp) :
    QProg C.O C.P.M A.d α :=
  (online C pk (x.1.toList.map (fixed C ·.1)) (A.run pk)).bind fun r => .ofProg (f (r, x.2))

def after (A : C.QPreForger) (qp : Nat) (pk : PK C.P) (f : Result C → Prog C.O α) : QProg C.O C.P.M A.d α :=
  (QProg.ofProg (first qp pk)).bind (second A pk f)

def judged (strong : Bool) (pk : PK C.P) (z : Result C) : Prog C.O (Bool × Result C) :=
  (wins C strong pk z.1).bind fun w => .pure (w, z)

open Classical in
noncomputable def injTest (strong : Bool) (pk : PK C.P) (z : Result C) : Prog C.O Bool :=
  (wins C strong pk z.1).bind fun w => (Single.reopen C pk (Signature.read C.P z.1.1.2)).bind fun o =>
  (C.hash .H4 (C.zH4 (Signature.read C.P z.1.1.2).ivpre o.1) 128).bind fun iv =>
    .pure (decide (C.InjWin iv (if w then C.injList (Signature.read C.P z.1.1.2) o.2.2 else [])))

def sprCheck (o : C.SprCall × (Nat × Nat) × C.Key) (calls : List C.SprCall) : Prog C.O Bool :=
  (C.hash .H4 (C.zH4 o.1.ivpre o.1.mu) 128).bind fun iv => .pure (calls.contains o.1 && C.tweaked.contains o.2.1 &&
    C.secondPreimage iv o.1.δ (C.openedKeys iv o.1.δ o.1.nodes) o.2.1 o.2.2)

def sprTest (pk : PK C.P) (z : Result C) : Prog C.O Bool :=
  (Single.reopen C pk (Signature.read C.P z.1.1.2)).bind fun o =>
    sprCheck (Single.Forge.preimageOf z.1.2.signed (Signature.read C.P z.1.1.2) o.1 o.2.1) z.2

theorem after_bind (A : C.QPreForger) (qp pk) (f : Result C → Prog C.O α) (g : α → Prog C.O β) :
    ((after A qp pk f).bind fun a => .ofProg (g a)) = after A qp pk fun z => (f z).bind g := by
  unfold after second
  simp only [QProg.bind_assoc, QProg.ofProg_bind]

theorem after_run (A : C.QPreForger) (qp pk) (f : Result C → Prog C.O α) (H ψ F) :
    (after A qp pk f).run H ψ F = (after A qp pk .pure).run H ψ fun z => (f z).ev H F := by
  have : after A qp pk f = _ := (after_bind A qp pk .pure f).symm
  rw [this, run_bind]; simp only [run_ofProg]; rfl

theorem gameNoKey_eq (strong) (A : C.QPreForger) (qp pk) :
    gameNoKey C strong A qp pk = after A qp pk fun z => wins C strong pk z.1 := by
  unfold gameNoKey after first second play
  rw [← lift_vec', Ctx.forget_calls _ [], QProg.ofProg_bind, QProg.bind_assoc]
  rfl

theorem lift_back (p : QProg C.O C.P.M d α) : (p.lift C.sprRO).lift C.sprAnswer = p := by
  induction p with
  | query q k ih => exact congrArg (QProg.query q) (funext ih)
  | _ => simp only [QProg.lift, *]

theorem lift_sim (p : QProg C.O C.P.M d α) (s : List C.SprCall) :
    (p.lift C.sprRO).simulate C.sprOracles (fun _ _ => none) s = p.bind fun a => .pure (a, s) := by
  induction p with
  | query q k ih => exact congrArg (QProg.query q) (funext ih)
  | _ => simp only [QProg.lift, QProg.simulate, QProg.bind, Option.getD_none, *]

theorem keyless_lift (A : C.QPreForger) (qp) (f : PK C.P → (Bits × Bits) × Live C → Prog C.O α) :
    (keyless C A qp f).lift C.sprAnswer = (QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y =>
      after A qp ⟨x, y⟩ fun z => f ⟨x, y⟩ z.1 := by
  unfold keyless after first second
  simp only [QProg.lift_bind (S := C.SprSig) C.sprAnswer, QProg.lift_ofProg (S := C.SprSig) C.sprAnswer, lift_back, lift_bits]
  simp only [Ctx.forget_calls _ [], QProg.ofProg_bind, QProg.bind_assoc, QProg.ofProg_pure, QProg.pure_bind]

theorem keyless_sim (A : C.QPreForger) (qp) (f : PK C.P → (Bits × Bits) × Live C → Prog C.O α) :
    (keyless C A qp f).simulate C.sprOracles (fun _ _ => none) [] =
      (QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y =>
        after A qp ⟨x, y⟩ fun z => (f ⟨x, y⟩ z.1).bind fun a => .pure (a, z.2) := by
  unfold keyless after first second
  simp only [QProg.simulate_bind (S := C.SprSig) C.sprOracles, QProg.simulate_ofProg (S := C.SprSig) C.sprOracles, lift_sim, simulate_bits,
    QProg.ofProg_bind, QProg.bind_assoc, QProg.ofProg_pure, QProg.pure_bind]

theorem advQInj_eq (strong) (A : C.QPreForger) (qp) : C.advQInj (injAdv C strong A qp) =
    avg fun x => avg fun y => probQROM (after A qp ⟨x, y⟩ (injTest strong ⟨x, y⟩)) := by
  unfold Ctx.advQInj injAdv
  simp only [keyless_lift, QProg.bind_assoc, probQROM_bits, after_bind]
  refine avg_congr fun x => avg_congr fun y => congrArg _ (congrArg _ (funext fun z => ?_))
  simp only [injTest, bind_eq, pure_eq, bind_assoc', pure_bind']
  iterate 3 refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ ?_
  rw [decide_eq_decide]; rfl

theorem advQSPR_eq (A : C.QPreForger) (qp) : C.advQSPR (sprAdv C A qp) =
    avg fun x => avg fun y => probQROM (after A qp ⟨x, y⟩ (sprTest ⟨x, y⟩)) := by
  unfold Ctx.advQSPR sprAdv
  simp only [keyless_sim, QProg.bind_assoc, probQROM_bits, after_bind]
  refine avg_congr fun x => avg_congr fun y => congrArg _ (congrArg _ (funext fun z => ?_))
  simp only [sprTest, bind_eq, pure_eq, bind_assoc', pure_bind']
  rfl

/-! ## Queries -/
open Single.Count (bind0 vec0)
variable {t : Tag}

def costSimDraft (C : Ctx) (t : Tag) : Nat :=
  tg .H4 t + (tg .H0 t + (C.costRec t + (C.P.nmult * tg .H5 t + (tg .H21 t + tg .H22 t))))

theorem atMost_simDraft (pk l δ o) : AtMost (S := C.O) (hasTag t) (simDraft C pk l δ o) (costSimDraft C t) := by
  unfold simDraft costSimDraft
  simp only [bind_eq, pure_eq]
  iterate 3 refine bind0 (vec0 (atMost_bits _ _) _) fun _ => ?_
  refine bind0 (atMost_bits _ _) fun _ => ?_
  iterate 2 refine bind0 (vec0 ((atMost_bits _ _).map _) _) fun _ => ?_
  refine bind0 (vec0 (atMost_bits _ _) _) fun _ => ?_
  refine (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_uhash _).bind fun _ =>
    (Ctx.atMost_reconstruct ..).bind_on (P := fun rc => rc.labels.length = C.P.nmult) ?_ fun rc h => ?_
  · unfold Ctx.reconstruct
    simp only [bind_eq, pure_eq, all_bind, all_pure]
    exact all_of_forall (fun _ => all_of_forall (fun _ => Ctx.length_labels' _) _) _
  refine AtMost.bind ((atMost_mapList (n := tg .H5 t) fun _ _ => Ctx.atMost_hash ..).mono ?_) fun _ =>
    (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).map _
  rw [List.length_zipIdx, h]; exact Nat.le_refl _

theorem first_succ (qp) (pk : PK C.P) : first (qp + 1) pk = (first qp pk).bind fun x =>
    ((simToken C pk).simulate C.sprOracles x.2).bind fun y => .pure (x.1.push y.1, y.2) := by
  simp only [first, vec, simulate_bind (S := C.SprSig) C.sprOracles, simulate_pure]

theorem atMost_tokenWith (n) (pk : PK C.P) (calls) :
    AtMost (S := C.O) (hasTag t) ((tokenWith n pk).simulate C.sprOracles calls) (tg .Hlbl t + costSimDraft C t) := by
  rw [tokenWith_sim]
  exact bind0 (Ctx.atMost_sampleUntil _) fun _ => (Ctx.atMost_hash ..).bind fun _ => bind0 (atMost_bits _ _) fun _ =>
    bind0 (vec0 (atMost_bits _ _) _) fun _ => (atMost_simDraft ..).map _

theorem atMost_first (qp) (pk : PK C.P) :
    AtMost (S := C.O) (hasTag t) (first qp pk) (qp * (tg .Hlbl t + costSimDraft C t)) := by
  induction qp with
  | zero => trivial
  | succ n ih =>
    rw [first_succ, Nat.succ_mul, simToken_eq]
    exact ih.bind fun _ => (atMost_tokenWith ..).map _

theorem atMost_askOver (p : Query → Bool) (ov q) : AtMost (S := C.O) p (askOver C ov q) (if p q then 1 else 0) := by
  unfold askOver
  cases ov q
  · exact atMost_ask (S := C.O) q
  · trivial

theorem atMost_wins (strong pk r) : AtMost (S := C.O) (hasTag t) (wins C strong pk r) (Single.Count.costVerify C t) := by
  refine (AtMost.lift (S := C.O) (atMost_askOver _ _) ?_).map _
  unfold Ctx.verifyBits'
  split
  · trivial
  · exact Single.Count.verify ..

/-- `free` lists the sessions that can still be finished. -/
theorem atMost_forger {pk} {ss : List (Session C)} (hs : ∀ x ∈ ss, ∀ mu, AtMost (S := C.O) (hasTag t) (x.fin mu) 0)
    {B : QProg C.PreSig C.P.M d α} {q ov} (hB : B.AtMost (Ctx.PreQ.isRO t) (hasTag t) q) (s : Live C) {free : List Nat}
    (hf : ∀ j < ss.length, j ∉ s.used → j ∈ free) :
    (B.simulate (oracles C pk ss) ov s).AtMost (hasTag t) (hasTag t) (q + free.length * tg .H20 t) := by
  induction B generalizing q s free with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (hB i) s hf
  | gate U _ k ih => exact ih hB s hf
  | measure b k ih => exact fun i => ih i (hB i) s hf
  | qquery x put _ k ih =>
    obtain ⟨h1, h2⟩ := QProg.atMost_qquery.1 hB
    refine QProg.atMost_qquery.2 ⟨fun h => by have := h1 h; omega, (ih h2 s hf).mono ?_⟩
    split
    · have := h1 ‹_›; omega
    · omega
  | query x k ih =>
    obtain ⟨h1, h2⟩ := QProg.atMost_query.1 hB
    cases x with
    | sign msg rho => exact ih _ (h2 _) s hf
    | pre => exact ih _ (h2 _) { s with count := s.count + 1 } hf
    | ro x =>
      simp only [QProg.simulate, oracles, QProg.ofProg_bind, QProg.bind_assoc]
      refine ((QProg.atMost_ofProg (atMost_askOver _ _ _)).bind fun a => ih a (h2 a) s hf).mono ?_
      by_cases e : x.tag = t <;> simp [Ctx.PreQ.isRO, e] at h1 ⊢; omega
    | fin j msg =>
      simp only [QProg.simulate, oracles]
      split
      · exact ih _ (h2 _) s hf
      rename_i x hx
      obtain ⟨⟨-, hu⟩, hx⟩ := Option.ite_none_right_eq_some.1 hx
      have hj := hf j (List.getElem?_eq_some_iff.1 hx).1 hu
      simp only [QProg.ofProg_bind, QProg.bind_assoc]
      refine QProg.AtMost.mono (n := tg .H20 t + (q + (free.erase j).length * tg .H20 t))
        ((QProg.atMost_ofProg (Ctx.atMost_hash ..)).bind fun mu =>
        (QProg.atMost_ofProg (hs x (List.mem_of_getElem? hx) mu)).bind0 fun r => ih _ (h2 _) _ fun i hi hn => ?_) ?_
      · rw [List.mem_cons, not_or] at hn
        exact (List.mem_erase_of_ne hn.1).2 (hf i hi hn.2)
      · have := List.length_pos_of_mem hj
        rw [List.length_erase_of_mem hj]; unfold tg; split <;> omega

theorem atMost_second {A : C.QPreForger} {q qs qp} (hA : C.QPreBounded A q qs qp) (strong pk) (x : Made C qp) :
    (second A pk (judged strong pk) x).AtMost (hasTag t) (hasTag t) (q + qp * tg .H20 t + Single.Count.costVerify C t) := by
  refine QProg.AtMost.bind ?_ fun r => QProg.atMost_ofProg ((atMost_wins ..).map _)
  refine (atMost_forger (free := List.range qp) (fun y hy mu => ?_) ((hA pk).1 t) _ (by simp)).mono (by simp)
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
  trivial

end Faest.Quantum.NoKey
