import Potluck.Quantum.NoKeyDefs
import Potluck.Quantum.NoKeySearch
import Potluck.Quantum.NoKeyPred
import Faest.Proof.Wire
/-! A forgery in Game 6 leaves a pattern in the classical queries, or breaks a binding assumption. -/
namespace Faest.Quantum.NoKey
open Prog hiding pure bind
open Ctx Single.Forge
open Single (Token openingOf lastOf)
variable {C : Ctx} {m d : Nat} {α β : Type}

theorem qruns_bind {D : Cache m} {p : QProg (RO m) m d α} {g : α → QProg (RO m) m d β} {x}
    (h : QRuns D x (p.bind g)) : ∃ a, QRuns D a p ∧ QRuns D x (g a) := by
  induction p with
  | pure a => exact ⟨a, rfl, h⟩
  | unif n k ih | measure b k ih =>
    obtain ⟨i, h⟩ := h
    exact (ih i h).imp fun _ k => ⟨⟨i, k.1⟩, k.2⟩
  | query q k ih =>
    obtain ⟨i, e, h⟩ := h
    exact (ih i h).imp fun _ k => ⟨⟨i, e, k.1⟩, k.2⟩
  | gate _ _ k ih | qquery _ _ _ k ih => exact ih h

theorem qruns_ofProg {D : Cache m} {p : Prog (RO m) α} {x} (h : QRuns (d := d) D x (.ofProg p)) : Runs D p x := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact h.imp ih
  | query q k ih => exact h.imp fun a k => ⟨k.1, ih a k.2⟩

theorem runs_all {D : Cache m} {p : Prog (RO m) α} {x P} (h : Runs D p x) (hp : All P p) : P x := by
  induction p with
  | pure a => exact h ▸ hp
  | unif n k ih => exact h.elim fun i h => ih i h (hp i)
  | query q k ih => exact h.elim fun i h => ih i h.2 (hp i)

theorem ev_of_evalIn {H : Fn m} {D} (hD : LogOK H D) {p : Prog (RO m) α} {x} (h : evalIn D p = some x) (f) :
    p.ev H f = f x := by
  induction p with
  | pure a => cases h; rfl
  | unif n k ih => cases h
  | query q k ih =>
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl : a = H q := hD _ (mem_of_lookup ha)
    exact ih _ h

variable {pk : PK C.P} {calls : List C.SprCall} {c : Cache C.P.M}

theorem runs_over {P : Cache C.P.M} {p : Prog C.O α} {x} (hn : NoCoin p)
    (h : Runs c (p.lift (S := C.O) (askOver C (P.lookup ·))) x) :
    evalIn (P ++ c) p = some x ∧ evalIn c (p.lift (S := C.O) (askOver C (P.lookup ·))) = some x := by
  induction p with
  | pure a => exact ⟨congrArg some h, congrArg some h⟩
  | unif n k ih => exact hn.elim
  | query q k ih =>
    rw [lift_query, askOver] at h ⊢
    cases e : P.lookup q with
    | some a =>
      simp only [e, evalIn, List.lookup_append, Option.some_or, Option.bind_some] at h ⊢
      exact ih a (hn a) h
    | none =>
      simp only [e] at h
      obtain ⟨a, ha, h⟩ := h
      simp only [e, evalIn, List.lookup_append, Option.none_or, Option.bind_some, ha, ask, query_bind]
      exact ih a (hn a) h

theorem tokOK_of_draft (hP : ParamsOK C.P)
    {ans lbl ivpre x} {nodes : List C.Key} (hlast : OnlyLast C ans)
    (hl : nodes.length = (C.revealed (openingOf C ans)).length) (e0 : evalIn c (C.label pk) = some lbl)
    (h : Runs c (simDraft C pk lbl (openingOf C ans) (ivpre, nodes)) x) :
    TokOK pk (⟨lbl, openingOf C ans, ivpre, nodes⟩ :: calls) c (x.1, ans) := by
  refine ⟨hlast, fun mu σ hσ => ?_⟩
  unfold Single.sigOf at hσ
  dsimp only at hσ ⊢
  split at hσ
  case isFalse => cases hσ
  rename_i ha
  have hn := ((admissible_iff hP _).1 ha).2
  have hδ : openingOf C ans = (lastOf C ans).setWidth _ := ite_eq_left ha
  rw [hδ] at hl h ⊢
  unfold simDraft at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨coms, -, h⟩ := runs_bind h
  obtain ⟨cc, -, h⟩ := runs_bind h
  obtain ⟨cm, -, h⟩ := runs_bind h
  obtain ⟨d, -, h⟩ := runs_bind h
  obtain ⟨a, -, h⟩ := runs_bind h
  obtain ⟨ut, -, h⟩ := runs_bind h
  obtain ⟨tail, -, h⟩ := runs_bind h
  obtain ⟨iv, e1, h⟩ := runs_bind h
  obtain ⟨uh, e2, h⟩ := runs_bind h
  obtain ⟨rc, e3, h⟩ := runs_bind h
  obtain ⟨known, -, h⟩ := runs_bind h
  obtain ⟨ch1, e4, h⟩ := runs_bind h
  obtain ⟨ch2, e5, h⟩ := runs_bind h
  obtain rfl : _ = x := h
  obtain rfl := (assemble_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (Option.some.inj hσ)
  refine ⟨⟨openingOk_pad _ hl hn, lbl, e0, ?_⟩, ⟨lbl, iv, uh, rc, ch1, ch2⟩, ⟨e0,
    runs_evalIn e1 (Ctx.noCoin_hash _ _ _),
    runs_evalIn e2 (Ctx.noCoin_uhash _), ?_,
    runs_evalIn e4 (Ctx.noCoin_hash _ _ _),
    runs_evalIn e5 (Ctx.noCoin_hash _ _ _)⟩, ?_⟩
  · dsimp only
    rw [← hl, pad_take (T := C.P.Topen) nodes (hl ▸ hn)]; exact List.mem_cons_self
  · dsimp only
    rw [reconstruct_congr (openedKeys_pad _ _ hl hn)]
    exact runs_evalIn e3 (noCoin_reconstruct' _ _ _ _ _ _ _)
  · dsimp only [lastInput]
    rw [addMu_addMu]
    exact congrArg (C.z3' ch2 · mu _) (Vector.toList_append (xs := #v[_]) (ys := a)).symm

theorem tokenWith_ok (hP : ParamsOK C.P) {n y} (h : Runs c ((tokenWith n pk).simulate C.sprOracles calls) y) :
    calls ⊆ y.2 ∧ TokOK pk y.2 c y.1.1 := by
  rw [tokenWith_sim] at h
  obtain ⟨ans, h1, h⟩ := runs_bind h
  obtain ⟨lbl, h2, h⟩ := runs_bind h
  obtain ⟨ivpre, -, h⟩ := runs_bind h
  obtain ⟨nodes, -, h⟩ := runs_bind h
  obtain ⟨r, h3, h⟩ := runs_bind h
  obtain rfl : _ = y := h
  exact ⟨List.subset_cons_self _ _, tokOK_of_draft hP (runs_all (P := OnlyLast C) h1 (sampleUntil_last n)) (by simp)
    (runs_evalIn h2 (noCoin_label _)) h3⟩

theorem first_ok (hP : ParamsOK C.P) {qp x} (h : Runs c (first qp pk) x) : ∀ t ∈ x.1.toList, TokOK pk x.2 c t.1 := by
  induction qp with
  | zero => obtain rfl : _ = x := h; simp
  | succ n ih =>
    rw [first_succ, simToken_eq] at h
    obtain ⟨v, h1, h⟩ := runs_bind h
    obtain ⟨y, h2, h⟩ := runs_bind h
    obtain rfl : _ = x := h
    obtain ⟨hs, hy⟩ := tokenWith_ok hP h2
    intro t ht
    rw [Vector.toList_push, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact (ih h1 t ht).grow hs (Ext.refl _)
    · exact hy

/-- The invariant of the classical proof, for the final table `c`. -/
def Sound (pk : PK C.P) (calls : List C.SprCall) (c : Cache C.P.M) (s : Live C) : Prop :=
  Holds pk { signed := s.signed } { prog := s.prog, log := c.map (·.1) } calls c

theorem forger_ok {ts : List (Token C × C.QRec)} (ht : ∀ t ∈ ts, TokOK pk calls c t.1) {B : QProg C.PreSig C.P.M d α}
    {ov s r} (hs : Sound pk calls c s) (h : QRuns c r (B.simulate (oracles C pk (ts.map (fixed C ·.1))) ov s)) :
    Sound pk calls c r.2 := by
  induction B generalizing s with
  | pure a => obtain rfl : _ = r := h; exact hs
  | unif n k ih | measure b k ih => exact h.elim fun i h => ih i hs h
  | gate _ _ k ih | qquery _ _ _ k ih => exact ih hs h
  | query q k ih =>
    obtain ⟨y, h1, h2⟩ := qruns_bind h
    refine ih _ ?_ h2
    have h1 := qruns_ofProg h1
    clear h2 h ih k
    cases q with
    | ro q => obtain ⟨_, -, h⟩ := runs_bind h1; obtain rfl : _ = y := h; exact hs
    | sign _ _ | pre => obtain rfl : _ = y := h1; exact hs
    | fin j msg =>
      simp only [oracles] at h1
      split at h1
      · obtain rfl : _ = y := h1; exact hs
      rename_i x hx
      obtain ⟨t, hm, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? (Option.ite_none_right_eq_some.1 hx).2)
      obtain ⟨mu, e, h⟩ := runs_bind h1
      obtain rfl : _ = y := h
      have g := Holds.fin hs (ht t hm) (runs_evalIn e (noCoin_digest _ _))
      exact ⟨g.nodup, g.log, g.tag, g.toks, g.memo, g.sigs, g.prog⟩

theorem leaf_cases (hP : ParamsOK C.P) (top) {H : Fn C.P.M} (hc : LogOK H c) (hn : KeysNodup c) {A : C.QPreForger}
    {strong qp z} (h : QRuns c (true, z) (after A qp pk (judged strong pk))) :
    Pattern C top pk H c ∨ C.CollT .H20 (2 * C.P.lam) c ∨ (C.P.em = false ∧ C.AmbH0 c) ∨
      (C.P.em = true ∧ (injTest strong pk z).ev H b2r = 1) ∨ (strong = true ∧ (sprTest pk z).ev H b2r = 1) := by
  obtain ⟨x, h1, h⟩ := qruns_bind h
  obtain ⟨⟨⟨msg, sb⟩, s⟩, h2, h⟩ := qruns_bind h
  obtain ⟨w, h3, h⟩ := runs_bind (qruns_ofProg h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h : _ = _)
  have hs : Holds .. := forger_ok (first_ok hP (qruns_ofProg h1))
    ⟨hn, fun e he => List.mem_map.2 ⟨e, he, rfl⟩, by simp, by simp, by simp, by simp, by simp⟩ h2
  obtain ⟨ok, h4, hw⟩ := runs_bind h3
  obtain ⟨rfl, hf⟩ := Bool.and_eq_true_iff.1 (hw : _ = _)
  dsimp only at h4 hf hs
  rw [verifyBits'] at h4
  split at h4
  · cases (h4 : false = true)
  rename_i σ hσ
  obtain ⟨hv, hv'⟩ := runs_over (noCoin_verifyPrime _ _ _) h4
  have won (f) : (wins C strong pk ((msg, sb), s)).ev H f = f true := by
    simp only [wins, verifyBits', hσ, ev_bind, ev_of_evalIn hc hv', ev_pure, hf, Bool.and_self]
  obtain rfl := Signature.parse_eq_some.1 hσ
  obtain ⟨v, mu, hr, hm, hg, ho, hv⟩ := verify_reads hs.tag hv
  rcases hv with hv | ⟨e, he, hz, e3⟩
  · by_cases ha : Ambiguous σ v
    case neg => exact .inl (pattern_of_reads top hc hr hg hv ha)
    rcases Bool.eq_false_or_eq_true C.P.em with hem | hem
    · refine .inr (.inr (.inr (.inl ⟨hem, ?_⟩)))
      simp only [injTest, Signature.read_toBits, ev_bind, won, ev_of_evalIn hc hr.reopen_eq, ev_of_evalIn hc hr.iv,
        ev_pure, b2r_eq, decide_eq_true_eq, ite_true]
      exact ind_true (injWin_of_ambiguous hP hem ha)
    · obtain ⟨i, j, hi, -, -, r', ha⟩ := ha
      exact .inr (.inr (.inl ⟨hem, ambH0_of_leaf hem hr.uh hi ⟨_, r', ha⟩⟩))
  by_cases col : C.ColS c
  · exact (pattern_of_colS top pk hc col).elim (.inr ∘ .inl) .inl
  have nc : ¬ Collides C strong c := by
    unfold Collides; split
    · exact col
    · exact fun h => col (.inl h)
  rcases programmed_cases hP hs hr hm hg ho hf he hz e3 nc with ⟨st, iv, k1, k2, k3, k4⟩ | k
  · refine .inr (.inr (.inr (.inr ⟨st, ?_⟩)))
    dsimp only at k1 k2 k3 k4
    simp only [sprTest, sprCheck, Signature.read_toBits, ev_bind, ev_of_evalIn hc hr.reopen_eq, ev_of_evalIn hc k1,
      ev_pure, b2r_eq]
    exact ind_true (by simp [k2, k3, k4])
  · exact .inr (.inr (.inl k))

end Faest.Quantum.NoKey
