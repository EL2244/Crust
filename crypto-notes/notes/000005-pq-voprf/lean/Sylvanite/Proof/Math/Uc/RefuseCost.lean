import Sylvanite.Proof.Math.Uc.RefuseCostBooks
import Sylvanite.Proof.Math.Uc.SimCost
/-! The costs of `red` and of the forger, and the step from simulated to real clients. -/
open ENNReal
namespace Sylvanite.Final.Uc
set_option linter.unusedSectionVars false
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}

private theorem mapM_cost {X RX α β} {w : X → ℕ} {c : α → Comp X RX β} {n} (h : ∀ a, (c a).Cost w n)
    (l : List α) : (l.mapM c).Cost w (l.length * n) := by
  induction l with
  | nil => exact .pure ..
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a).bind' (fun _ => ih.bind (m := 0) fun _ => .pure ..) (by simp [add_mul]; omega)

/-- A weight that counts `a` for a hash query and `w` for a call. -/
abbrev wt {G} (a : ℕ) (w : G → ℕ) : ((Rom Q A).E ⊕ Q) ⊕ G → ℕ := Sum.elim (fun _ => a) w

theorem wt_pub {G RG α} {c : Comp Q (fun _ => A) α} {n} (h : c.QBound n) (a) (w : G → ℕ) :
    (pub c : (Rom Q A).Adv G RG α).Cost (wt a w) (a * n) := by
  unfold pub alone hon
  rw [subst_subst]
  exact Cost.subst (w := fun _ => a * 1) (fun _ => (Cost.ask ..).mono (by simp)) (h.smul a)

/-- Bounds on a weight of the calls to servers and clients. -/
structure SrvBound (w : Srv ⊕ Cli (List Bytes) → ℕ) (ke up ev ch lo st fi : ℕ) : Prop where
  key : ∀ s, w (.inl (.key s)) ≤ ke
  corrupt : ∀ i, w (.inl (.corrupt i)) = 0
  upkeep : ∀ i, w (.inl (.upkeep i)) ≤ up
  eval : ∀ i t r, w (.inl (.eval i t r)) ≤ ev
  check : ∀ i t x y, w (.inl (.check i t x y)) ≤ ch
  load : ∀ l, w (.inr (.load l)) ≤ lo
  start : ∀ k t x, w (.inr (.start k t x)) ≤ st
  finish : ∀ j r, w (.inr (.finish j r)) ≤ fi

/-- What an operation costs on the desk; `χ` is set aside for each session. -/
def opW (w : Srv ⊕ Cli (List Bytes) → ℕ) (n a ag ev ch st fi χ : ℕ) : Op Q F → ℕ
  | .srv (.eval ..) => max ag ev
  | .srv q => w (.inl q)
  | .cli (.start ..) => st + χ
  | .cli q => w (.inr q)
  | .start .. => st + χ
  | .finish .. => fi + n * ch + ev
  | .test .. => a + ch
  | .out .. => 0
  | .last .. => a

def Desk.Short (n : ℕ) (d : Desk Q O F) : Prop := ∀ e, some e ∈ d.sessions → e.inputs.length ≤ n

variable (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
  {w : Srv ⊕ Cli (List Bytes) → ℕ} {a ke up ev ch lo st fi χ : ℕ} (b : SrvBound w ke up ev ch lo st fi)

theorem cost_srv {q n} (e : w (.inl q) ≤ n) : (srv q : DProg Q A Leak _).Cost (wt a w) n :=
  (Cost.ask ..).mono e
theorem cost_cli {q n} (e : w (.inr q) ≤ n) : (cli q : DProg Q A Leak _).Cost (wt a w) n :=
  (Cost.ask ..).mono e

include h b
theorem desk_step (q : Op Q F) (s : Desk Q O F) (k N) (hs : s.Short S.nOut)
    (hN : opW w S.nOut a (a * (cLoad + cEval)) ev ch st fi χ q + k + s.sessions.length * χ ≤ N) :
    Spend (wt a w) (desk P bytes U.tools q s)
      (fun o j => o.2.Short S.nOut ∧ k + o.2.sessions.length * χ ≤ j) N := by
  have app : ∀ (o : Option Decoy) j, (∀ e, o = some e → e.inputs.length ≤ S.nOut) →
      k + s.sessions.length * χ + χ ≤ j → Desk.Short S.nOut { s with sessions := s.sessions ++ [o] } ∧
      k + (s.sessions ++ [o]).length * χ ≤ j := fun o j h1 h2 =>
    ⟨fun e he => (List.mem_append.1 he).elim (hs e) fun he => h1 e (List.mem_singleton.1 he).symm,
      by simp only [List.length_append, List.length_singleton, add_mul]; omega⟩
  have lk : ∀ n M {β} (f : O × Desk Q O F → β × Desk Q O F), (∀ o, (f o).2 = o.2) →
      k + s.sessions.length * χ ≤ M → Spend (wt a w) (f <$> (lookup n s : DProg Q A Leak _))
      (fun o j => o.2.Short S.nOut ∧ k + o.2.sessions.length * χ ≤ j) M := fun n M _ f hf e =>
    .map (.map (.of_cost (Cost.coin _ 0) (by omega) fun _ _ _ => by rw [hf]; exact ⟨hs, by dsimp only; omega⟩))
  have one : ∀ q, (pub (Comp.ask q) : DProg Q A Leak _).Cost (wt a w) a :=
    fun q => (wt_pub (Cost.ask ..) a w).mono (by simp)
  cases q with
  | srv q =>
    cases q with
    | eval i t r =>
      simp only [desk, opW] at hN ⊢
      have := le_max_left (a * (cLoad + cEval)) ev
      have := le_max_right (a * (cLoad + cEval)) ev
      split
      · exact .map (.of_cost (wt_pub (h.more.again ..) a w) (by omega) fun _ _ _ => ⟨hs, by dsimp only; omega⟩)
      · refine .map (.of_cost (cost_srv (b.eval ..)) (by omega) fun r _ _ => ?_)
        obtain ⟨l, _ | r⟩ := r
        · exact ⟨hs, by dsimp only [Option.elim]; omega⟩
        refine ⟨fun e he => ?_, by simp only [Option.elim, List.length_map]; omega⟩
        obtain ⟨_ | e', h1, h2⟩ := List.mem_map.1 he
        · cases h2
        have := hs e' h1
        simp only [Option.map_some, Option.some.injEq] at h2
        subst h2; split <;> exact this
    | _ =>
      simp only [desk, opW] at hN ⊢
      exact .map (.of_cost (cost_srv le_rfl) (by omega) fun _ _ _ => ⟨hs, by dsimp only; omega⟩)
  | cli q =>
    cases q with
    | start k' t xs =>
      simp only [desk, opW] at hN ⊢
      exact .map (.of_cost (cost_cli (b.start ..)) (by omega) fun _ _ _ => app _ _ (by simp) (by omega))
    | _ =>
      simp only [desk, opW] at hN ⊢
      exact .map (.of_cost (cost_cli le_rfl) (by omega) fun _ _ _ => ⟨hs, by dsimp only; omega⟩)
  | start i pk k' t lens =>
    simp only [desk, opW] at hN ⊢
    split
    · refine .bind (.map fun l => .map (.of_cost (cost_cli (b.start ..)) (by omega) fun r _ _ =>
        app _ _ (fun e he => ?_) (by omega)))
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 he
      simp
    · exact .map (.of_cost (cost_cli (b.start ..)) (by omega) fun _ _ _ => app _ _ (by simp) (by omega))
  | finish j r =>
    simp only [desk, opW] at hN ⊢
    split
    rotate_left
    · exact ⟨hs, by dsimp only; omega⟩
    rename_i e he
    have he : e.inputs.length ≤ S.nOut :=
      hs e (List.mem_of_getElem? (Option.join_eq_some_iff.1 he))
    have put : ∀ (e' : Decoy) (d : Desk Q O F) M, e'.inputs = e.inputs →
        d.sessions = s.sessions.set j (some e') → k + s.sessions.length * χ ≤ M →
        d.Short S.nOut ∧ k + d.sessions.length * χ ≤ M := fun e' d M h1 h2 h3 =>
      ⟨fun x hx => (List.mem_or_eq_of_mem_set (h2 ▸ hx)).elim (hs x) fun hx => by
        cases hx; exact h1 ▸ he, by rw [h2, List.length_set]; exact h3⟩
    refine .bind (.of_cost (cost_cli (b.finish ..)) (by omega) fun o M hM => ?_)
    split
    rotate_left
    · exact put _ _ _ (by rfl) rfl (by omega)
    split
    · exact put _ _ _ (by rfl) rfl (by omega)
    rename_i ys _ _ _
    have : ((e.inputs.zip ys).map fun xy => Prod.snd <$>
        (srv (.check e.i e.tag xy.1 xy.2) : DProg Q A Leak _)).length * ch ≤ S.nOut * ch :=
      Nat.mul_le_mul_right _ (by simp; omega)
    refine .bind (.of_cost ((cost_every fun c hc => ?_).mono this) (by omega) fun ok M' hM' => ?_)
    · obtain ⟨xy, -, rfl⟩ := List.mem_map.1 hc
      exact (cost_srv (b.check ..)).map _
    split
    · exact put _ _ _ (by rfl) rfl (by omega)
    · exact .map (.of_cost (cost_srv (b.eval ..)) (by omega) fun _ _ _ => put _ _ _ (by rfl) rfl (by omega))
  | test p ref v =>
    simp only [desk, opW] at hN ⊢
    exact .bind (.of_cost (one _) (by omega) fun _ _ _ =>
      .map (.of_cost (cost_srv (b.check ..)) (by omega) fun _ _ _ => ⟨hs, by dsimp only; omega⟩))
  | out p δ n =>
    simp only [desk, opW] at hN ⊢
    simpa using lk n N id (fun _ => rfl) (by omega)
  | last q n =>
    simp only [desk, opW] at hN ⊢
    exact .bind (.of_cost (one _) (by omega) fun _ _ _ => lk _ _ _ (fun _ => rfl) (by omega))

variable {lim : ℕ∞} {m : ℕ} {α : Type} {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF : ℕ}

theorem red_spend (hZ : Bound Z qH u qU qE qV qL qS qF) (κ χ : ℕ) :
    Spend (wt a w) (red P bytes U.tools lim qH m Z) (fun o j => o.2.Short S.nOut ∧
      o.1.known.length * κ + o.2.sessions.length * χ ≤ j)
      (tBooks (max S.nOut 1) m κ a (a * cVal) ke up (max (a * (cLoad + cEval)) ev) lo (st + χ)
        (fi + S.nOut * ch + ev) (a + ch) 0 qH u qU qE qV qL qS qF) := by
  have o : OpBound P (wt a (opW (Q := Q) (F := F) w S.nOut a (a * (cLoad + cEval)) ev ch st fi χ)) a
      (a * cVal) ke up (max (a * (cLoad + cEval)) ev) lo (st + χ) (fi + S.nOut * ch + ev) (a + ch) 0 :=
    ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => wt_pub (h.more.permit ..) _ _,
      fun _ _ _ _ _ => wt_pub (h.more.verdict ..) _ _, b.key, b.corrupt, b.upkeep, fun _ _ _ => le_rfl,
      b.load, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
      fun j r => (b.finish j r).trans (by omega), fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  rw [red, wrap_eq]
  refine (Spend.sim (Desk.Short S.nOut) (fun s => s.sessions.length * χ) ?_ (o.spend hZ κ)
    (fun _ he => by cases he) (by simp)).mono fun _ _ ⟨e, _, _, _⟩ => ⟨e, by omega⟩
  rintro (q | q) s k N hs hN
  · exact .map (.of_cost (Cost.ask ..) (by simp at hN ⊢; omega) fun _ _ e => ⟨hs, by simp at hN e ⊢; omega⟩)
  · exact desk_step h b q s k N hs hN

theorem judged_cost (hZ : Bound Z qH u qU qE qV qL qS qF) {va} (hv : ∀ i t x, w (.inl (.value i t x)) ≤ va) :
    (judged U bytes lim qH m Z).Cost (wt a w)
      (tBooks (max S.nOut 1) m 0 a (a * cVal) ke up (max (a * (cLoad + cEval)) ev) lo (st + S.nOut * va)
        (fi + S.nOut * ch + ev) (a + ch) 0 qH u qU qE qV qL qS qF) := by
  refine Spend.cost (Φ := fun _ _ => True) (.bind ((red_spend h b hZ 0 _).mono fun o j e => ?_))
  refine .map (.of_cost (mapM_cost (fun p => (cost_srv (hv ..)).map _) _) ?_ fun _ _ _ => trivial)
  refine le_trans ?_ ((Nat.le_add_left ..).trans e.2)
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have := e.1
  unfold Desk.nonces Desk.Short at *
  generalize o.2.sessions = l at this
  induction l with
  | nil => simp
  | cons x l ih =>
    have i := ih fun e he => this e (.tail _ he)
    cases x with
    | none => simp only [List.reduceOption_cons_of_none, List.length_cons, add_mul]; omega
    | some x =>
      have := this x (.head _)
      simp only [List.reduceOption_cons_of_some, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, add_mul]; omega

omit h b in
theorem cost_clients (hC : S.Costs C cKey cLoad cBlind cEval cFin cVal) (q : Cli (List Bytes)) (s) :
    (S.clients ⊤ q s).QBound (cLoad * q.wLoad + cBlind * q.wStart + cFin * q.wFinish) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;>
    simp only [clients, Cli.wLoad, Cli.wStart, Cli.wFinish, mul_one, mul_zero, add_zero, zero_add]
  · exact (hC.validate ..).map _
  · split; exacts [.pure .., (hC.stored ..).map _]
  · split; exacts [(hC.blind ..).map _, .pure ..]
  · split
    · split; exacts [.pure .., (hC.finalize ..).map _]
    · exact .pure ..

omit b
theorem forger_cost {ws : Srv → ℕ} (hZ : Bound Z qH u qU qE qV qL qS qF)
    (b : SrvBound (Sum.elim ws fun q => a * (cLoad * q.wLoad + cBlind * q.wStart + cFin * q.wFinish))
      ke up ev ch lo st fi) :
    (forger P bytes U.tools lim qH m Z).Cost (wt a ws)
      (tBooks (max S.nOut 1) m a a (a * cVal) ke up (max (a * (cLoad + cEval)) ev) lo (st + a * cFin)
        (fi + S.nOut * ch + ev) (a + ch) 0 qH u qU qE qV qL qS qF) := by
  unfold forger
  rw [wrap_eq, wrap_eq]
  refine Spend.cost (Φ := fun _ _ => True) (.bind ((Spend.sim' (w := wt a ws) ?_
    (Spend.sim' ?_ (red_spend h b hZ a (a * cFin)) _) _).mono ?_))
  · rintro (q | q) s
    · exact (Cost.ask ..).map _
    · exact (Cost.ask ..).map _
  · rintro (q | q | q) s
    · exact (Cost.ask ..).map _
    · exact (Cost.ask ..).map _
    · exact (wt_pub (cost_clients h.costs q _) _ _).map _
  rintro ⟨⟨⟨b, d⟩, _, sts⟩, book⟩ j ⟨_, ⟨_, ⟨-, e⟩, e'⟩, e''⟩
  dsimp only at e ⊢
  split
  rotate_left
  · exact trivial
  refine .map (.of_cost (wt_pub (n := b.known.length + d.sessions.length * cFin) ?_ _ _)
    (by rw [mul_add, mul_left_comm, mul_comm a]; omega) fun _ _ _ => trivial)
  refine Cost.bind ((mapM_cost (n := 1) (fun _ => (Cost.ask (w := fun _ => 1) _).map _) _).mono
    (by rw [mul_one]; exact List.length_filter_le ..)) fun _ => ?_
  refine Cost.bind' (mapM_cost (n := cFin) (fun x => ?_) _) (m := 0) (fun _ => .pure ..)
    (Nat.mul_le_mul_right _ (by simp))
  split
  · split
    · exact .pure ..
    split
    · exact .pure ..
    rename_i e _ _ _
    cases e.honest
    exacts [.pure .., (h.costs.finalize ..).map _]
  · exact .pure ..

theorem forger_bound (hZ : Bound Z qH u qU qE qV qL qS qF) :
    let B := forger P bytes U.tools lim qH m Z
    Hashes B (tForge S.nOut cLoad cBlind cEval cFin cVal qH u qE qV qL qS qF m) ∧ Calls B Srv.wKey u ∧
      Calls B Srv.wUpkeep qU ∧ Calls B Srv.wEval (qE + qF) ∧ Calls B Srv.wCheck (nTest S.nOut qH qF m) ∧
      Calls B (fun q => q.wValue + q.wSession + q.wFinish) 0 := by
  have c : ∀ (ws : Srv → ℕ) ke up ev ch, (∀ s, ws (.key s) ≤ ke) → (∀ i, ws (.corrupt i) = 0) →
      (∀ i, ws (.upkeep i) ≤ up) → (∀ i t r, ws (.eval i t r) ≤ ev) → (∀ i t x y, ws (.check i t x y) ≤ ch) →
      Calls (forger P bytes U.tools lim qH m Z) ws
        (u * ke + qU * up + (qE + qF) * ev + nTest S.nOut qH qF m * ch) := fun ws ke up ev ch h1 h2 h3 h4 h5 =>
    (forger_cost h (a := 0) (lo := 0) (st := 0) (fi := 0) hZ
      ⟨h1, h2, h3, h4, h5, by simp, by simp, by simp⟩).mono (le_of_eq (by simp [tBooks, nTest]; ring))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((forger_cost h (a := 1) (ws := fun _ => 0) (ke := 0) (up := 0) (ev := 0) (ch := 0) (lo := cLoad)
      (st := cBlind) (fi := cFin) hZ ⟨by simp, by simp, by simp, by simp, by simp,
        by simp [Cli.wLoad, Cli.wStart, Cli.wFinish], by simp [Cli.wLoad, Cli.wStart, Cli.wFinish],
        by simp [Cli.wLoad, Cli.wStart, Cli.wFinish]⟩).mono_weight ?_).mono ?_
    · rintro ((e | q) | q); exacts [e.elim, le_rfl, le_rfl]
    · simp [tBooks, tForge, nTest]; ring_nf; omega
  · simpa using c Srv.wKey 1 0 0 0 (by simp [Srv.wKey]) (by simp [Srv.wKey]) (by simp [Srv.wKey])
      (by simp [Srv.wKey]) (by simp [Srv.wKey])
  · simpa using c Srv.wUpkeep 0 1 0 0 (by simp [Srv.wUpkeep]) (by simp [Srv.wUpkeep])
      (by simp [Srv.wUpkeep]) (by simp [Srv.wUpkeep]) (by simp [Srv.wUpkeep])
  · simpa using c Srv.wEval 0 0 1 0 (by simp [Srv.wEval]) (by simp [Srv.wEval]) (by simp [Srv.wEval])
      (by simp [Srv.wEval]) (by simp [Srv.wEval])
  · simpa using c Srv.wCheck 0 0 0 1 (by simp [Srv.wCheck]) (by simp [Srv.wCheck]) (by simp [Srv.wCheck])
      (by simp [Srv.wCheck]) (by simp [Srv.wCheck])
  · simpa using c (fun q => q.wValue + q.wSession + q.wFinish) 0 0 0 0 (fun _ => le_rfl) (fun _ => rfl)
      (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

omit h in
theorem cost_servers' (hC : S.Costs C cKey cLoad cBlind cEval cFin cVal) (q : Srv) (s : S.Servers) :
    (S.servers q s).QBound (wServe cKey cEval cVal q +
      (cLoad + cBlind + cFin) * q.wSession + cFin * q.wFinish) := by
  have rq : ∀ sk pk t xs, (S.request sk pk t xs).QBound (cLoad + cBlind) := fun _ _ _ _ =>
    (hC.validate ..).bind fun o => by
      dsimp only; split; exacts [(hC.blind ..).map _, .pure ..]
  cases q with
  | session i t xs b =>
    simp only [servers]
    refine (Scheme.cost_onKey (n := cLoad + cBlind + (cEval + cFin)) fun sk pk => Cost.map ?_ _).mono ?_
    swap
    · unfold wServe; dsimp only [Srv.wEval, Srv.wSession]; omega
    refine (rq ..).bind fun o => ?_
    dsimp only; split
    · refine (hC.blindEval ..).bind fun o => ?_
      split
      exacts [(hC.finalize ..).map _, .pure ..]
    · exact .pure ..
  | start i t xs =>
    exact ((Scheme.cost_onKey fun _ _ => rq ..).map _).mono (by simp [Srv.wSession]; omega)
  | finish j r =>
    simp only [servers]
    split
    · exact ((hC.finalize ..).map _).mono (by simp [Srv.wFinish])
    · exact .pure ..
  | _ => exact (cost_servers hC _ s rfl rfl).mono (by omega)

theorem against_sim {ε} (hs : SimFull S C ε) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (against U bytes lim qH m Z ((S.simulated C false).clients ⊤)) Wins ≤
      Pr (against U bytes lim qH m Z (S.clients ⊤)) Wins +
        ε (tRed S.nOut cKey cLoad cEval cVal qH u qU qE qV qS qF m) (qL + u) qS qF := by
  have c : ∀ (w : Cli (List Bytes) → ℕ) lo st fi, (∀ l, w (.load l) ≤ lo) → (∀ k t x, w (.start k t x) ≤ st) →
      (∀ j r, w (.finish j r) ≤ fi) → Calls (Prod.fst <$> absorb S.servers (judged U bytes lim qH m Z) {}) w
        ((qL + u) * lo + qS * st + qF * fi) := fun w lo st fi h1 h2 h3 =>
    (absorb_calls _ ((judged_cost h (a := 0) (w := Sum.elim (fun _ => 0) w) (ke := 0) (up := 0) (ev := 0)
      (ch := 0) (va := 0) ⟨by simp, by simp, by simp, by simp, by simp, h1, h2, h3⟩ hZ (by simp)).mono
      (le_of_eq (by simp [tBooks]; ring))) _).map _
  have hb : EnvBound (Prod.fst <$> absorb S.servers (judged U bytes lim qH m Z) {})
      (tRed S.nOut cKey cLoad cEval cVal qH u qU qE qV qS qF m) (qL + u) qS qF := by
    refine ⟨Cost.map ?_ _, ?_, ?_, ?_⟩
    · rw [absorb, wrap_eq]
      refine (Cost.sim ?_ (judged_cost h (a := 1) (w := Sum.elim (fun q => wServe cKey cEval cVal q +
        (cLoad + cBlind + cFin) * q.wSession + cFin * q.wFinish) fun _ => 0) (ke := 1 + cKey) (up := cKey)
        (ev := cEval) (ch := cVal) (va := cVal) (lo := 0) (st := 0) (fi := 0) ⟨?_, ?_, ?_, ?_, ?_,
          by simp, by simp, by simp⟩ hZ ?_) _).mono ?_
      · rintro ((e | q) | q | q) s
        exacts [e.elim, (Cost.ask ..).map _, Hashes.hon (cost_servers' h.costs q s), (Hashes.call _).map _]
      any_goals simp [wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession, Srv.wValue, Srv.wCheck,
        Srv.wFinish]
      simp only [tBooks, tRed, nTest]; ring_nf; omega
    · simpa using c Cli.wLoad 1 0 0 (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ _ => le_rfl
    · simpa using c Cli.wStart 0 1 0 (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ _ => le_rfl
    · simpa using c Cli.wFinish 0 0 1 (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ _ => le_rfl
  have := (hs _ ⊤ _ _ _ _ hb Wins).2
  simp only [withClients, serve_map, serve_absorb, Functor.map_map] at this
  exact this

end Sylvanite.Final.Uc
