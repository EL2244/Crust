import Sylvanite.Proof.Math.Uc.RareCost
import Sylvanite.Proof.Math.Uc.RareKeys
/-! The hybrid without the search for the keys of foreign references. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β : Type} {H : Q → A}

def core (k : Low P) : S.Servers × S.Clients := (k.1.1.servers, k.1.1.clients)

variable (P) in
/-- Servers and clients only; a probe finds honest keys only. -/
noncomputable def slimStep : ∀ x : ((Rom Q A).E ⊕ Q) ⊕ (KQ ⊕ Q × Point), S.Servers × S.Clients →
    Comp Q (fun _ => A)
      (SumR (SumR (Rom Q A).RE fun _ => A) (SumR (KQ.Ans P) fun _ => A) x × (S.Servers × S.Clients))
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), k => (·, k) <$> Comp.ask q
  | .inr (.inl (.srv q)), k => (fun o => (o.1, o.2, k.2)) <$> S.servers q k.1
  | .inr (.inl (.load l)), k =>
      (fun o => ((o.1, o.2.keys.getLast?.join), k.1, o.2)) <$> S.clients ⊤ (.load l) k.2
  | .inr (.inl (.probe r)), k =>
      .pure (((findRef S k.1.keys r).map Prod.snd, (findRef S k.1.keys r).map (P.key ·.1)), k)
  | .inr (.inl .keys), k => .pure (k.1.keys, k)
  | .inr (.inr (q, _)), k => (·, k) <$> Comp.ask q

theorem eval_tr_map (c : Comp Q (fun _ => A) β) (u) (f : β → α) :
    ((tr c u).eval H).map (fun o => f o.1) = (c.eval H).map f := by
  rw [← eval_tr c u, PMF.map_comp]; rfl

theorem eval_logged_map (c : Comp Q (fun _ => A) β) (L : P.L) (f : β → α) :
    ((P.logged c L).eval H).map (fun o => f o.1) = (c.eval H).map f := by
  rw [← eval_logged c L, PMF.map_comp]; rfl

/-- The weight of a probe. -/
abbrev probes : Price := ⟨0, 0, 0, 0, 0, 0, 1⟩

theorem slim_op (x) (k : Low P)
    (hx : ∀ r, x = .inr (.inl (.probe r)) → findRef S k.1.1.servers.keys r ≠ none) :
    ((lowStep U x k).eval H).map (fun o => (o.1, core o.2)) = (slimStep P x (core k)).eval H := by
  obtain ⟨⟨k, L⟩, u⟩ := k
  rcases x with (e | q) | q | ⟨q, n⟩
  · exact e.elim
  · simp [lowStep, slimStep, keyStep, tr, Shape.logged, core, PMF.pure_map]
  swap
  · simp [lowStep, slimStep, core, PMF.pure_map]
  rw [lowStep, eval_map, PMF.map_comp]
  refine (eval_tr_map (keyCall U q (k, L)) u
    fun o => (o.1, o.2.1.servers, o.2.1.clients)).trans ?_
  rcases q with q | l | r | _
  · have other : (((fun o => (o.1.1, { k with servers := o.1.2 }, o.2)) <$>
        P.logged (S.servers q k.servers) L : Comp Q (fun _ => A) (_ × (Keys P × P.L))).eval H).map
        (fun o => (o.1, o.2.1.servers, o.2.1.clients)) =
        (slimStep P (.inr (.inl (.srv q))) (core ((k, L), u))).eval H := by
      rw [eval_map, PMF.map_comp, slimStep, eval_map]
      exact eval_logged_map (S.servers q k.servers) L fun o => (o.1, o.2, k.clients)
    cases q
    case key src =>
      rw [slimStep, eval_map]
      refine .trans ?_ (eval_logged_map (P := P) _ L _)
      rw [keyCall, eval_bind, PMF.map_bind, PMF.map]
      congr 1; funext o
      rw [eval_bind, PMF.map_bind]
      simp [PMF.pure_map, core]
    all_goals exact other
  · rw [slimStep, eval_map]
    refine .trans ?_ (eval_logged_map (P := P) _ L _)
    rw [keyCall, eval_bind, PMF.map_bind, PMF.map]
    congr 1; funext o
    simp [PMF.pure_map, core]
  · obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 (hx r rfl)
    simp [keyCall, Shape.keyFor, slimStep, core, e, PMF.pure_map]
  · simp [keyCall, slimStep, core, PMF.pure_map]

theorem slim_prog {c : HProg P β} (hc : c.Cost probes.h 0) (k : Low P) :
    ((low U c k).eval H).map (fun o => (o.1, core o.2)) = (c.sim (slimStep P) (core k)).eval H := by
  induction c generalizing k with
  | pure a => simp [low, PMF.pure_map]
  | query x f ih =>
    obtain ⟨h0, hf⟩ := hc.of_query
    rw [low, sim_query, sim_query, eval_bind, eval_bind, ← slim_op (U := U) x k, PMF.map_bind, PMF.bind_map]
    · congr 1; funext o; exact ih _ ((hf _).mono (Nat.sub_le ..)) _
    · rintro r rfl; simp [Price.h, Price.k, KQ.wProbe] at h0
  | sample p f ih =>
    simp only [low, sim_sample, eval_sample, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b (hc.of_sample b) k)

theorem slim_plain (c : Comp Q (fun _ => A) β) (k) :
    (plain P c).sim (slimStep P) k = (·, k) <$> c := by
  induction c with
  | pure a => rfl
  | query q f ih => exact congrArg (Comp.query q) (funext fun a => ih a)
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun a => ih a)

variable {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
  (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
include h

theorem slim_hash (q : Q) (s : Hyb C) (k : Low P) :
    ((low U (hybHash P q s) k).eval H).map (fun o => (o.1, core o.2)) =
      ((hybHash P q s).sim (slimStep P) (core k)).eval H := by
  have ask : (plain P (Comp.ask q)).Cost probes.h 0 := by
    simpa using cost_plain (P := P) probes (Cost.ask q)
  unfold hybHash
  split
  swap; · exact slim_prog (ask.map _) k
  rename_i r t x w hr
  have rest : ∀ (i : Option ℕ) (K : Option P.Key), Cost probes.h (match K with
      | some k => do
        let some c ← plain P (P.symbol k r t x) | (·, s) <$> plain P (Comp.ask q)
        match i, P.label (w / c) with
        | some i, none =>
          let s : Hyb C := if (i, t, x) ∈ s.bought then s else
            match s.f.spend i t 1 with
            | some f => { s with f := f, bought := (i, t, x) :: s.bought }
            | none => { s with flags.refused := True }
          (·, s) <$> named P q (.own i, t, x)
        | _, l => (·, s) <$> named P q (.other r l, t, x)
      | _ => (·, s) <$> plain P (Comp.ask q)) 0 := by
    intro i K
    split
    · refine Cost.bind' (cost_plain probes (h.more.symbol ..)) (m := 0) (fun c => ?_) (by simp)
      split
      · split <;> exact (cost_named ..).map _
      · exact ask.map _
    · exact ask.map _
  rw [low_bind, sim_bind, eval_bind, eval_bind, PMF.map_bind]
  refine (bind_congr_support _ fun o _ => slim_prog (rest o.1.1 o.1.2) o.2).trans ?_
  by_cases e : findRef S k.1.1.servers.keys r = none
  swap
  · have := slim_op (U := U) (H := H) (.inr (.inl (.probe r))) k (by rintro _ ⟨⟩; exact e)
    rw [kq, call, sim_ask, ← this, PMF.bind_map, low, sim_ask]; rfl
  have named : ∀ n c, (named P q n).sim (slimStep P) c = (·, c) <$> Comp.ask q := fun _ _ => sim_ask ..
  rw [kq, call, sim_ask, slimStep]
  refine (bind_congr_support _ (g := fun _ => PMF.pure ((H q, s), core k)) fun o ho => ?_).trans
    (by simp [core, e, slim_plain, PMF.pure_map])
  obtain ⟨a, ha, b⟩ := may_map.1 (may_kq (Avoids.false _) ho).1
  rw [Shape.keyFor, e] at ha
  obtain ⟨a, -, rfl⟩ := may_map.1 ha
  obtain ⟨⟨i, K⟩, k'⟩ := o
  obtain ⟨⟨rfl, rfl⟩, b⟩ := Prod.mk.inj b
  have : core k' = core k := by rw [core, ← b]; rfl
  rw [this]
  rcases a with ⟨_ | K, L⟩
  · simp [slim_plain, PMF.pure_map]
  simp only [sim_bind, slim_plain, eval_bind, eval_map, PMF.bind_map]
  refine (bind_congr_support _ (g := fun _ => PMF.pure ((H q, s), core k)) ?_).trans (PMF.bind_const ..)
  rintro (_ | c) - <;> simp [slim_plain, named, PMF.pure_map]

theorem slim_guard (q : EQ Q A free) (s : Hyb C) (k : Low P) :
    ((low U (guardStep U bytes v lim q s) k).eval H).map (fun o => (o.1, core o.2)) =
      ((guardStep U bytes v lim q s).sim (slimStep P) (core k)).eval H := by
  rcases q with (e | q) | q
  · exact e.elim
  · exact slim_hash h q s k
  · refine slim_prog ((guard_cost h probes _ s).mono ?_) k
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [Price.env]

omit h in
/-- What the calls cost without probes. -/
def slimPrice (cKey cLoad cBlind cEval cFin cVal : ℕ) : Price :=
  ⟨1, cKey + 1, cKey, cEval, cLoad + cBlind + cEval + cFin + cVal, cLoad, 0⟩

theorem slim_cost (q : EQ Q A free) (s k) :
    ((guardStep U bytes v lim q s).sim (slimStep P) k).QBound
      ((slimPrice cKey cLoad cBlind cEval cFin cVal).env S.nOut cBlind cFin cVal q) := by
  refine Cost.sim (fun x k => ?_) (guard_cost h _ q s) k
  rcases x with (e | q) | (q | l | r | _) | ⟨q, n⟩
  · exact e.elim
  · exact (Cost.ask q).map _
  · exact ((cost_servers h q _).map _).mono (by simp [Price.h, Price.k, slimPrice, KQ.wKey, KQ.wUpkeep,
      KQ.wEval, KQ.wOther, KQ.wLoad, KQ.wProbe])
  · refine Cost.mono (n := cLoad) (Cost.map ?_ _) (by simp [Price.h, Price.k, slimPrice, KQ.wKey,
      KQ.wUpkeep, KQ.wEval, KQ.wOther, KQ.wLoad, KQ.wProbe])
    cases l <;> simp only [Scheme.clients]
    · exact (h.costs.validate ..).bind (m := 0) fun _ => .pure ..
    · split_ifs
      exacts [(h.costs.stored ..).bind (m := 0) fun _ => .pure .., .pure ..]
  · exact .pure ..
  · exact .pure ..
  · exact (Cost.ask q).map _

omit h in
/-- The hash queries of the hybrid without probes. -/
def tAll (n cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF : ℕ) : ℕ :=
  tHyb n cBlind cFin cVal qH qV qS qF + (u * (cKey + 1) + qU * cKey + qE * cEval + qL * cLoad)

omit h in
theorem Bound.all {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF : ℕ}
    (hZ : Bound Z qH u qU qE qV qL qS qF) (n : ℕ) :
    Z.Cost ((slimPrice cKey cLoad cBlind cEval cFin cVal).env n cBlind cFin cVal)
      (tAll n cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) := by
  simpa [tAll, slimPrice] using hZ.env (slimPrice cKey cLoad cBlind cEval cFin cVal) n

end Sylvanite.Final.Uc
