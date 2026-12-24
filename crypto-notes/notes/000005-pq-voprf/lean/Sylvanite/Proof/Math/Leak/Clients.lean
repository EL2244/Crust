import Sylvanite.Proof.Math.Leak.LawsCost
import Sylvanite.Proof.Math.Final.ClientSuites
/-! The client claims of Spec/Final/Claims.lean for the parties with the leakage of the code. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem Cl.Leaves.map {Q R α β} {p : α → Prop} {p' : β → Prop} {c : Comp Q R α} (h : Cl.Leaves p c)
    (f : α → β) (e : ∀ a, p a → p' (f a)) : Cl.Leaves p' (f <$> c) := by
  induction c with
  | pure a => exact e a h
  | query q k ih => exact fun r => ih r (h r)
  | sample d k ih => exact fun b => ih b (h b)

theorem Setting.few_leak (T : Setting C N) (L : N.Shows) : (T.XL L).Few := fun st r =>
  (clientSim_few T.W T.Good st r).map _ fun _ h => h

/-- The cores of a suite, with `b` bits per session. -/
structure Setting.LeakCores (T : Setting C N) (L : N.Shows) (b : ℕ) : Prop where
  ok : L.Ok
  tries : 0 < P.blindTries
  lens : T.Lens
  costs : ∃ cF ≤ 32, (T.SL L).Costs (T.XL L) (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 4
  main : 0 < P.nMain ∧ P.nMain ≤ 31
  sim : (T.SL L).SimCore (T.XL L) T.model (simErr b)
  bind : (T.SL L).KeyCore T.model (fun _ _ => pure true)
    fun qH qL => 2 * (qH + 2 ^ 10 * qL + 7 : ℕ) ^ 2 / 2 ^ num(digestBits)
  key : (T.SL L).KeyCore T.model (goodKey T.W T.Good) fun qH qL => epsKey (qH + 2 ^ 10 * qL + 2 ^ 9)

def Setting.DevBitsL (T : Setting C N) (L : N.Shows) (e : ℕ) : Prop :=
  (T.SL L).DevCore (T.XL L) T.model
    fun lim qH _ _ qF => lim / 2 ^ e + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits)

theorem Count.splitL {n : Count} {x T : ℕ} (h : n.work + x ≤ T) : ∃ U, T = U + 2 ^ 10 ∧
    n.hash + 2 * 2 ^ 10 * n.load + 2 ^ 40 * n.start + 2 ^ 9 * n.finish + x ≤ U :=
  ⟨T - 2 ^ 10, by unfold Count.work at h; omega, by unfold Count.work at h; omega⟩

namespace Setting.LeakCores
variable {T : Setting C N} {k : Numbers} {L : N.Shows} (h : T.LeakCores L k.b)
include h

theorem closed_of {good εk fk} (c : (T.SL L).KeyCore T.model good εk)
    (bk : ∀ qH qL U, qH + 2 ^ 10 * qL ≤ U → εk qH qL ≤ fk U) :
    Closed Rom T.β.lower (T.SL L) (T.XL L) good (2 ^ 10) (2 ^ 38) (2 ^ 8) (2 ^ 14) (2 ^ k.b)⁻¹
      (fun U => simRest (U + 2 ^ 10)) fk := by
  obtain ⟨cF, hF, hC⟩ := h.costs
  have := h.main.2
  refine ⟨⟨askStr, askStr_lower T.β, askStr_qbound⟩, T.Ok, _, _, _, _, _, εk,
    .of T.pointwise (fun _ o => keyLaws_leak h.ok o) (fun _ _ => honestLaws_leak h.ok h.tries h.lens)
      (fun _ _ => width_leak h.ok h.tries) (T.few_leak L) hC h.sim c,
    by norm_num, le_rfl, show cF + P.nMain * 4 ≤ _ by omega,
    show P.nMain * (2 ^ 9 + 4) ≤ _ by omega, fun qH qL qS qF U hU => ?_, bk⟩
  have : simT qH qL qS qF ≤ U + 2 ^ 10 := by unfold simT; omega
  rw [simErr, simRest, add_assoc, div_eq_mul_inv]; gcongr

theorem closed : Closed Rom T.β.lower (T.SL L) (T.XL L) (fun _ _ => pure true) (2 ^ 10) (2 ^ 38) (2 ^ 8)
    (2 ^ 14) (2 ^ k.b)⁻¹ (fun U => simRest (U + 2 ^ 10)) fun U => collRest (U + 2 ^ 10) :=
  h.closed_of h.bind fun qH qL U hU => by
    have : qH + 2 ^ 10 * qL + 7 ≤ U + 2 ^ 10 := by omega
    rw [collRest]; gcongr

omit h in
theorem closedDev (d : T.DevBitsL L k.e) : ClosedDev Rom T.β.lower (T.SL L) (T.XL L) (2 ^ 10) (2 ^ 38) (2 ^ 8)
    (2 ^ k.e)⁻¹ fun U => collRest (U + 2 ^ 10) :=
  ⟨_, d, fun n qH qL qS qF U hU => by
    have : n + qH + qF ≤ U + 2 ^ 10 := by omega
    simp only [collRest]; rw [div_eq_mul_inv]; gcongr⟩

/-- Simulation at the level of typed queries. -/
theorem simAll {α} {A : Env T.model Leak.Shown α} {qH qL qS qF U} (b : EnvBound A qH qL qS qF)
    (hU : qH + 2 ^ 12 * qL + 2 ^ 39 * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ U) (lim) :
    Close (k.client qS U) ((T.SL L).withClients lim A) (((T.SL L).simulated (T.XL L) false).withClients lim A) := by
  obtain ⟨U, rfl⟩ : ∃ V, U = V + 2 ^ 10 := ⟨U - 2 ^ 10, by omega⟩
  obtain ⟨-, -, -, ok, cL, cB, cF, cV, εs, εk, H, -, -, c⟩ := h.closed.unpack
  obtain ⟨k1, k2⟩ := c qH qL qS qF U (by omega)
  refine (H.sim_close b lim).mono (le_trans ?_ (client_ge ..))
  gcongr; norm_num

variable (good)

theorem priv (A n U) (a : AtClients A n) (w : n.work ≤ U) :
    gap ((((T.SL L).lower T.β.lower).play good Rom).clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      ((((T.SL L).lower T.β.lower).play good Rom).clients ⊤ (Prod.fst <$> wrap (leftRight true) A []))
      ≤ 2 * k.client n.start U := by
  obtain ⟨U, rfl, w⟩ := Count.splitL (x := 0) w
  refine (h.closed.priv a.hash a.calls.1 a.calls.2.1 a.calls.2.2 (T := U) (by omega)).trans
    (le_trans ?_ (mul_le_mul_right (client_ge ..) 2))
  rw [← mul_add]; gcongr; exact le_mul_of_one_le_left' (by norm_num)

theorem simClaim (lim A n U) (a : AtClients A n) (w : n.work ≤ U) :
    gap ((((T.SL L).lower T.β.lower).play good Rom).clients lim A)
      ((((T.SL L).lower T.β.lower).simulated ((T.XL L).lower T.β.lower) false).withClients lim A true)
      ≤ k.client n.start U := by
  obtain ⟨U, rfl, w⟩ := Count.splitL (x := 0) w
  refine (h.closed.sim a.env (T := U) (by omega) lim).trans (le_trans ?_ (client_ge ..))
  gcongr; norm_num

omit good in
theorem keyClaim (A n U) (a : AtClients A n) (w : n.work ≤ U) :
    (((T.SL L).lower T.β.lower).play (fun pk r => (goodKey T.W T.Good pk r).subst T.β.lower) Rom).key A
      ≤ k.client 0 U := by
  obtain ⟨U, rfl, w⟩ := Count.splitL (x := 0) w
  refine ((h.closed_of (fk := fun U => epsKey (U + 2 ^ 10)) h.key fun qH qL V hV => ?_).key a.env
    (T := U) (by omega)).trans (key_le_client ..)
  have : qH + 2 ^ 10 * qL + 2 ^ 9 ≤ V + 2 ^ 10 := by omega
  unfold epsKey; gcongr

theorem verifiable (d : T.DevBitsL L k.e) : Verifiable (((T.SL L).lower T.β.lower).play good Rom)
    ((T.SL L).lower T.β.lower) ((T.XL L).lower T.β.lower) k where
  verif R A n U a w := by
    obtain ⟨U, rfl, w⟩ := Count.splitL (x := 2 ^ 14 * n.finish + R) (n := n) (T := U) (by omega)
    exact (h.closed.verif (closedDev d) (min_le_left ..) a.env (T := U) (by omega)).2.trans
      (le_trans (le_of_eq (by rw [one_mul])) (ClientCores.one_le R n.start _ one_le_two))
  uniq R A n U a w := by
    obtain ⟨U, rfl, w⟩ := Count.splitL (x := 2 ^ 14 * n.finish + R) (n := n) (T := U) (by omega)
    exact (h.closed.verif (closedDev d) (min_le_left ..) a.env (T := U) (by omega)).1.trans
      (le_trans (le_of_eq (by rw [one_mul])) (ClientCores.one_le R n.start _ one_le_two))
  exact R A n U a w := by
    obtain ⟨U, rfl, w⟩ := Count.splitL w
    exact (h.closed.exact (closedDev d) (min_le_left ..) a.env (T := U) (by omega)).trans
      (ClientCores.one_le R n.start _ le_rfl)
  popriv2 R A n U a w := by
    obtain ⟨U, rfl, w⟩ := Count.splitL w
    have c := h.closed
    obtain ⟨j, e, q, ok, cL, cB, cF, cV, εs, εk, H, -, hl, z⟩ := c.unpack
    obtain ⟨εd, d, hd⟩ := closedDev d
    obtain ⟨k1, k2⟩ := z n.hash n.load n.start n.finish U (by omega)
    have k3 := Closed.dev_le (qH := n.hash) (qL := n.load) (qS := n.start) (qF := n.finish) (T := U)
      hd hl (le_refl R) (by omega)
    have b : ∀ x, EnvBound (Prod.fst <$> wrap (pairs x) (upA T.β.lower j A) ([], fun _ => none))
        n.hash n.load n.start n.finish := fun x =>
      have p := envBound_pairs (a.hash.upA q)
        (a.load.mono_weight fun q => by cases q <;> simp [Pop2.calls, Pop2.wLoad, Cli.wLoad]).upA
        ((a.start.mono_weight (v := Pop2.wReq) fun q => by
          cases q <;> simp [Pop2.calls, Pop2.wReq, Cli.wStart]).upA)
        (a.finish.mono_weight fun q => by cases q <;> simp [Pop2.calls, Pop2.wFin, Cli.wFinish]).upA
        x ([], fun _ => none)
      EnvBound.map ⟨p.hash, p.load, Calls.wrap (calls_pairs x (fun _ => le_rfl)
        (fun _ _ _ _ _ _ _ _ _ => le_rfl) fun _ _ _ _ => le_rfl) a.start.upA _, p.finish⟩ _
    refine (popriv2Adv_up (T.SL L) e R A).trans_le ((adv_le_of_close (H.close_of_exact (b false) (b true)
      d R (pop2_canonSt H.avg (fun O o => (H.sim O o).1.marked) _))).trans
      (le_trans ?_ (ClientCores.two_le R n.start _)))
    gcongr
  batch R m b b' A n U hb hb' a w := by
    obtain ⟨U, rfl, w⟩ := Count.splitL w
    exact (adv_le_of_close (h.closed.batch_close (closedDev d) (min_le_left ..) a.hash
      (a.load.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wLoad, Cli.wLoad])
      (a.start.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wStart, Cli.wStart])
      (a.finish.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wFinish, Cli.wFinish])
      (T := U) (by omega) hb hb')).trans (ClientCores.two_le R n.start _)
  unlink R m D lens A n U hD a w := by
    obtain ⟨U, rfl, w⟩ := Count.splitL w
    refine (h.closed.unlink hD (closedDev d) h.main.1 (min_le_left ..) a.hash
      (a.load.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wLoad, Cli.wLoad])
      (a.start.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wStart, Cli.wStart])
      (a.finish.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wFinish, Cli.wFinish])
      (T := U) (by omega)).trans (add_le_add le_rfl (le_trans (le_of_eq ?_)
        (ClientCores.one_le R n.start _ one_le_two)))
    ring

end Setting.LeakCores
end Sylvanite.Final
