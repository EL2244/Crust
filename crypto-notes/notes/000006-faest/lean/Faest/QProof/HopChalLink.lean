import Faest.QProof.HopChalStep
import Faest.QProof.RunK
import Faest.Proof.G2SimLift
/-! G1 and G2 as ends of the family of signers. -/
namespace Faest
open Prog hiding pure bind
namespace HC
section
variable {m d : Nat} {S : Sig} {α σ τ : Type}
theorem sim_rel (hS : (q : S.Q) → σ → Prog (RO m) (S.R q × σ)) (ov : σ → Query → Option (BitVec m))
    (h : WH S m τ) (Rel : σ → τ → Prop) (H : Fn m)
    (hh : ∀ q s t (F : S.R q × σ → Rat) (F' : S.R q → τ → Fn m → Rat), Rel s t →
      (∀ r s' t', Rel s' t' → F (r, s') = F' r t' (ovr (ov s') H)) →
      (hS q s).ev H F = (h q t).ev (ovr (ov s) H) fun r => F' r.1 r.2.1 (wr r.2.2 (ovr (ov s) H)))
    (A : QProg S m d α) (K' : α × σ → QState d → Rat) (K : α → τ → Fn m → QState d → Rat)
    (hK : ∀ a s t χ, Rel s t → K' (a, s) χ = K a t (ovr (ov s) H) χ) (s t) (hs : Rel s t) (ψ : QState d) :
    (A.simulate hS ov s).runK H ψ K' = runA h A t (ovr (ov s) H) ψ K := by
  induction A generalizing s t ψ with
  | pure a => exact hK a s t ψ hs
  | unif n k ih => simp only [QProg.simulate, QProg.runK, runA, ih _ s t hs]
  | query q k ih =>
    simp only [QProg.simulate, runK_bind, runK_ofProg, runA]
    exact hh q s t _ (fun r t G => runA h (k r) t G ψ K) hs fun r s' t' hr => ih r s' t' hr ψ
  | gate U hU k ih => exact ih s t hs _
  | measure b k ih => simp only [QProg.simulate, QProg.runK, runA, ih _ s t hs]
  | qquery x put hk k ih => exact ih s t hs _
end
variable {d : Nat} {C : Ctx}

theorem ev_grind (ch2 as) (H : Fn C.P.M) : ∀ fuel ctr f, (C.grind ch2 as fuel ctr).ev H f =
    (C.readUntil (C.gq ch2 as) fuel ctr).ev H fun l => f (C.gres ctr l)
  | 0, _, _ => rfl
  | fuel + 1, ctr, f => by
    rw [Ctx.grind, Ctx.readUntil, ev_bind, ev_bind, Ctx.ev_hash, ev_ask]
    show _ = ev H (if C.admissible ((H ⟨.H23, C.z3 ch2 as (BitVec.ofNat 32 ctr)⟩).setWidth _) then _ else _) _
    split
    · next h => simp [Ctx.gres, Ctx.gq, h]
    · next h => rw [ev_grind, ev_bind]; simp [Ctx.gres, Ctx.gq, h]

theorem readUntil_gres (pt) (n : Nat) : ∀ c,
    All (fun l => (n ≠ 0 → l ≠ []) ∧ (l ≠ [] → ∀ ctr, C.gres ctr l =
      if C.admissible (C.lastCh l) then some (C.lastCh l, BitVec.ofNat 32 (ctr + l.length - 1)) else none))
      (C.readUntil pt n c) := by
  induction n with
  | zero => exact fun _ => ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  | succ n ih =>
    intro c
    rw [Ctx.readUntil]
    refine all_bind.2 (all_of_forall (fun a => ?_) _)
    split
    · next h => exact ⟨fun _ => by simp, fun _ ctr => by simp [Ctx.gres, Ctx.lastCh, h]⟩
    · next h =>
      refine (ih _).bind fun l hl => ⟨fun _ => by simp, fun _ ctr => ?_⟩
      cases l with
      | nil => simp [Ctx.gres, Ctx.lastCh, h]
      | cons b l =>
        rw [Ctx.gres, ite_eq_right h, hl.2 (by simp)]
        have : ctr + 1 + (b :: l).length - 1 = ctr + (a :: b :: l).length - 1 := by simp; omega
        rw [this]; rfl

def tailX (k : C.Key) (pk : PK C.P) (mu : C.Mu) (D : Ctx.PhA C) : Prog C.O (Option Bits × C.Ch1 × C.Ch2) :=
  (C.hash .H21 (C.q1Of mu (C.trOf k pk D 0 0 0)).inp _).bind fun ch1 =>
  (C.hash .H22 (C.q2Of ch1 (C.trOf k pk D 0 ch1 0)).inp _).bind fun ch2 =>
  (C.grind ch2 (C.aOf k pk D ch2) (2 ^ 32) 0).bind fun r =>
  match r with
  | none => .pure (none, ch1, ch2)
  | some (ch3, ctr) =>
    .pure (some (C.g1SigOf (C.trOf k pk D (ch3.setWidth _) ch1 ch2) ch3 ctr).toBits, ch1, ch2)

theorem signRest_eq (k pk mu t) : C.signRest k pk mu t =
    (C.phD mu (t.extractLsb' C.P.lam 128) (t.extractLsb' 0 _)).bind (tailX k pk mu) := by
  unfold Ctx.signRest Ctx.phD Ctx.ivUh Ctx.restR
  simp only [Bind.bind, Pure.pure, Prog.bind_assoc', Prog.pure_bind']
  rfl

theorem ev_tailX (k pk msg s) (x : C.Mu × Ctx.PhA C) (H : Fn C.P.M) (F : Option Bits × C.Log → Rat) :
    ((tailX k pk x.1 x.2).ev H fun r => F (r.1, (msg, x.1, r.2.1, r.2.2, r.1) :: s)) =
      (C.readUntil (C.pt3 k pk x (H (C.pt2 k pk x (H (C.pt1 k pk x))))) (2 ^ 32) 0).ev H fun l =>
        F (C.outP k pk msg s x (H (C.pt1 k pk x)) (H (C.pt2 k pk x (H (C.pt1 k pk x)))) l) := by
  have hpos : (2 ^ 32 : Nat) ≠ 0 := by decide
  unfold tailX
  generalize (2 ^ 32 : Nat) = N at hpos ⊢
  simp only [ev_bind, Ctx.ev_hash, ev_grind]
  refine ev_congr_on (readUntil_gres _ N 0) fun l ⟨hne, hres⟩ => ?_
  rw [hres (hne hpos) 0, Nat.zero_add]
  unfold Ctx.outP Ctx.outOf Ctx.chalOf
  by_cases ha : C.admissible (C.lastCh l) = true
  · simp only [ite_eq_left ha]; rfl
  · simp only [ite_eq_right ha]; rfl

theorem link1 {α : Type} (A : QProg C.WSig C.P.M d α) (fin) (k pk H) :
    (C.G1 k pk A fin).run H (qinit d) b2r = C.valW false false false A fin k pk H := by
  unfold Ctx.G1 Ctx.logGame Ctx.valW
  rw [run_bind]
  refine sim_rel _ (fun _ _ => none) _ Eq H (fun q s t F F' hs hF => ?_) _ _ _ (fun a s t χ hs => ?_) _ _ rfl _
  · subst hs
    cases q with
    | ro q => exact hF _ _ _ rfl
    | sign msg =>
      have := ev_sgn (d := 0) k pk msg s (fun r t G _ => F' r t G) false false false H (fun _ => 0)
      simp only [Ctx.hW, ovr_none] at hF ⊢
      rw [this]
      simp only [Ctx.logOracles, ev_bind, Ctx.ev_hash, ev_bits, signRest_eq, ev_noCoin (phD_noCoin _ _ _),
        ev_pure]
      rw [avg_prod, avg_comm, ← avg_prod (fun p : C.Key × BitVec 128 => V1 k pk msg s (fun r t G _ => F' r t G)
        false false false (xOf H pk msg (p.2, p.1)) H (fun _ : Fin 0 => 0)),
        ← Reg.extract2 (m := C.P.lam + 128) 0 _ _ 128 (by omega) (Nat.le_refl _)]
      refine avg_congr fun t => (ev_tailX k pk msg s (xOf H pk msg (t.extractLsb' C.P.lam 128, t.extractLsb' 0 _)) H F).trans ?_
      simp only [V1, V2, V3, Z, ev_rd, ev_gr, Bool.false_eq_true, ite_false, List.append_nil, wr_nil,
        ← hF _ _ _ rfl]
  · subst hs
    simp only [QProg.run, runK_ofProg, Ctx.finK, ovr_none, ev_bind, ev_pure,
      Bool.not_false, Bool.true_or, Bool.and_true]

def Rel2 (st : Ctx.QSt C) (s : C.Log) : Prop :=
  s.map (·.2) = st.view ∧ ∀ e ∈ st.prog, Late e.1.tag

theorem ov_false (st : Ctx.QSt C) : C.override (fun _ => false) st = fun q => st.prog.lookup q := by
  funext q; unfold Ctx.override
  have : st.recs.findSome? (fun _ => (none : Option C.Ans)) = none := List.findSome?_eq_none_iff.2 fun _ _ => rfl
  simp [this]

theorem lookup_some {c : Cache C.P.M} {q a} (h : c.lookup q = some a) : (q, a) ∈ c := by
  induction c with
  | nil => cases h
  | cons e c ih =>
    obtain ⟨x, b⟩ := e
    by_cases hq : q = x
    · subst hq; rw [lookup_cons_self] at h; cases h; simp
    · rw [lookup_cons_ne hq] at h; exact List.mem_cons_of_mem _ (ih h)

theorem wr_early {w : Cache C.P.M} (hw : ∀ e ∈ w, Late e.1.tag) (H) {q : Query} (hq : ¬ Late q.tag) :
    wr w H q = H q := by
  simp only [wr, ovr]
  cases h : w.lookup q with
  | none => rfl
  | some a => exact absurd (hw _ (lookup_some h)) hq

theorem ev_qrun_lift {α : Type} (st : Ctx.QSt C) (p : Prog C.O α) (H f) :
    ((C.qrun (fun q => ask (S := C.TreeSig) (.ro q)) (C.override fun _ => false) st p).lift C.treeReal).ev H f =
      p.ev (wr st.prog H) f := by
  unfold Ctx.qrun
  rw [lift_lift, ov_false]
  refine ev_lift (fun q f => ?_) p f
  simp only [wr, ovr]; cases st.prog.lookup q <;> rfl

theorem ev_body (hP : Ctx.ParamsOK C.P) (k pk mu δ ch1 ch2 ivpre r) (H : Fn C.P.M) (f) :
    (C.qTreeBody k pk mu δ ch1 ch2 (C.outOfTree δ ivpre r ((H ⟨.H4, C.zH4 ivpre mu⟩).setWidth 128)
      (val H (C.uhash ((H ⟨.H4, C.zH4 ivpre mu⟩).setWidth 128))))).ev H f =
      f (C.trOf k pk (val H (C.phD mu ivpre r)) δ ch1 ch2, fun _ _ => 0) := by
  obtain ⟨iv, uh, com, hs, e1, e2, e3, e4, e⟩ := val_phD H mu ivpre r
  rw [e, ← e1, ← e2]
  have hn : (C.outOfTree δ ivpre r iv uh).nodes.take (C.revealed δ).length =
      (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0 :=
    List.take_of_length_le (by simp [Ctx.outOfTree])
  have h1 := Ctx.openedComs_honest uh iv hP r δ (hid := (C.outOfTree δ ivpre r iv uh).coms) hn
    fun i hi => Ctx.vector_ofFn_getD _ _ hi
  have h2 := Ctx.streams_set_honest uh iv hP r δ (hid := (C.outOfTree δ ivpre r iv uh).hid) hn
    fun i hi => Ctx.vector_ofFn_getD _ _ hi
  have h3 : (C.outOfTree δ ivpre r iv uh).coms = Vector.ofFn fun i =>
      (((C.leaves uh iv (C.fullKeys iv r)).getD i []).getD (C.idx δ i) (0, 0)).2 := by
    unfold Ctx.outOfTree; dsimp only; congr 1; funext i
    rw [Ctx.leaves_getD_getD uh iv _ i.isLt (Ctx.idx_lt δ i)]
  have nu : NoCoin (C.uhash iv) := by unfold Ctx.uhash; split; trivial; exact nc_hash _ _ _
  have nh : ∀ l, NoCoin (C.hashComs l) := fun l =>
    (noCoin_mapList (fun _ => nc_hash _ _ _) _).bind fun _ => nc_hash _ _ _
  have ng : ∀ o l, NoCoin (C.gatesReal iv o l) := fun o l =>
    noCoin_mapList (fun _ => (nc_hash _ _ _).bind fun _ => (nc_hash _ _ _).bind fun _ => noCoin_pure _) _
  unfold Ctx.qTreeBody
  simp only [Bind.bind, Pure.pure, ev_bind, Ctx.ev_hash]
  rw [show (C.outOfTree δ ivpre r iv uh).ivpre = ivpre from rfl, ← e1, ev_noCoin nu, ← e2]
  simp only [h1, h2]
  rw [ev_noCoin (nh _), ← e3]
  refine (ev_noCoin (ng _ _) H _).trans ?_
  rw [h3]; subst e4; rfl

end HC
end Faest
