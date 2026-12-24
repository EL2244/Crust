import Potluck.Unmodified.Stuck
import Potluck.Unmodified.Relabel
/-! The main theorem of `Potluck/Spec/UnmodifiedROM.lean`. -/
namespace Faest.Unmodified
open Prog hiding pure bind
open Thr (ex_bind ex_pure ex_val probWith_eq)

theorem directClosed : DirectClosed :=
  directClosed_of (fun s T b n t hn hT corrupt hc H A => (directStuck s T b n t hn hT corrupt hc H A).2)
    (fun _ corrupt hC strong A _ hA hq => couple corrupt hC strong A hA hq)
    fun s T b => Ctx.epsNone_eq _ ▸ stems_epsNone_le s T b

theorem stuckIsSeen : StuckIsSeen := fun G corrupt A => by
  simp only [getsStuck, play, bind_eq, pure_eq, bind_assoc', pure_bind']
  refine congrArg (Prog.bind _) (funext fun kp => congrArg (Prog.bind _) (funext fun a => ?_))
  refine noticing_start (bad := fun s : State => s.stuck) (fun q s => ?_) _ rfl
  cases q with
  | run Q m x =>
    simp only [oracles, bind_eq, pure_eq]
    refine all_bind.2 (all_of_forall (fun mu => ?_) _)
    cases mu
    · rfl
    · refine all_bind.2 (all_of_forall (fun o => ?_) _)
      rcases o with _ | _ | ⟨_, _ | _⟩ <;> simp [Outcome.stuck]
  | _ => exact all_bind.2 (all_of_forall (fun _ => rfl) _)

theorem viaOwner_simulate {G : Group} (corrupt : List G.Party) (k pk share) {α} (p : Prog G.C.WSig α) (l : Log) :
    (p.lift (toOwner G)).simulate (oracles corrupt k pk share) { signed := l.map (·.1) } =
    (p.simulate (G.C.wireOracles false k pk) l).bind fun r => .pure (r.1, { signed := r.2.map (·.1) }) := by
  induction p generalizing l with
  | pure a => rfl
  | unif n g ih => simp only [lift_unif, simulate_unif, unif_bind, ih]
  | query q g ih =>
    cases q <;> simp only [toOwner, lift_query, simulate_query, ask, query_bind, pure_bind', oracles, Ctx.wireOracles,
      bind_eq, pure_eq, bind_assoc', ← ih] <;> rfl

theorem containsCma : ContainsCma := fun G corrupt B => by
  refine ⟨fun H => ?_, fun Q qs hB pk _ => ⟨fun t => AtMost.map (((hB pk).1 t).lift fun q => ?_) _, AtMost.map ((hB pk).2.lift fun q => ?_) _⟩⟩
  · have e (k pk share) := viaOwner_simulate corrupt k pk share (B pk) []
    simp only [List.map_nil] at e
    rw [game_eq]
    simp only [probWith_eq, play, viaOwner, cmaGame, forged, bind_eq, pure_eq, simulate_bind, simulate_pure, e, ex_bind, ex_pure,
      ex_val H (nc_verifyBits _ _ _)]
    refine ex_congr H _ fun kp => ex_same H _ fun a => ex_congr H _ fun r => ?_
    simp [Wins, timesSigned, List.countP_eq_zero]
    exact congrArg ind (propext (and_congr_right fun _ => ⟨fun h x m => h _ x m rfl, fun h _ x m e => h x (e ▸ m)⟩))
  · cases q <;> exact atMost_ask (S := Api G) _
  · cases q <;> exact atMost_ask (S := Api G) _

theorem ownerCountsOnce : OwnerCountsOnce := fun G corrupt H m msg B B' hm => by
  rw [game_eq]
  simp only [probWith_eq, play, bind_eq, pure_eq, ex_bind, ex_pure, simulate_query, simulate_pure, ex_val H (nc_verifyBits _ _ _),
    oracles.eq_2]
  refine ex_congr H _ fun kp => ex_same H _ fun a => ex_same H _ fun o => ?_
  have : List.countP (fun x : Bits => decide (x = msg)) [m] < 2 := Nat.lt_succ_of_le List.countP_le_length
  simp only [Wins, timesSigned, List.countP_nil, Nat.zero_add, List.length_cons, List.length_nil, this]
  simp [hm]

theorem opensPresignature : OpensPresignature := fun C k pk t => by
  unfold signWith Ctx.preSign
  generalize 2 ^ 32 = fuel
  simp only [bind_eq, pure_eq, bind_assoc']
  iterate 7 (refine congrArg (Prog.bind _) (funext fun _ => ?_))
  rw [pure_bind']
  exact congrArg (Prog.bind _) (funext fun _ => rfl)

theorem runShowsAll : RunShowsAll := by
  intro s T b n t hn G hT
  replace hT : G.C.OK := faest_OK s T b hT
  replace hn : G.n < 2 ^ G.C.P.lam := hn
  rw [show t = G.t from rfl]
  clear_value G
  intro corrupt hc H Q msg shares st test nd hon
  have := hT.field
  have t0 := Nat.zero_lt_of_lt hc
  have e : said corrupt Q (.replicate _ msg) = List.replicate G.t msg := by
    rw [said, List.filter_eq_self.2 fun p _ => decide_eq_true (hon p)]; simp [List.map_const']
  have hd : (List.replicate G.t msg).headD [] = msg := by simp [List.head?_replicate, Nat.ne_of_gt t0]
  have ok (pk) : Q.toList.Nodup ∧ OneDigest H pk (List.replicate G.t msg) := ⟨nd, fun m h => by rw [hd, List.eq_of_mem_replicate h]⟩
  have key (k ξ : G.K) : (Thr.Shamir.triple G k ξ)[0] = k := rfl
  simp only [probWith_eq, bind_eq, pure_eq, ex_bind, ex_pure]
  refine ex_congr H _ fun kp => ?_
  simp only [ex_deal, Thr.KeyCheck.dealt_eq, oracles, e, bind_eq, pure_eq, ex_bind, ex_pure, ex_agreed, ite_eq_left (ok _), hd, input, hon,
    ite_false, Thr.Shamir.interpolate_shareOf hn t0 _ _ nd, ex_box, Thr.KeyCheck.check_triple, GF.mul_zero, ne_eq, not_true, key, avg_const,
    ex_val H (Thr.noCoin_digest _ _ _), (Thr.samples_bits _).ex, ex_val H (nc_signWith _ _ _ _)]

theorem runsFitBudget : RunsFitBudget := fun G Q msgs shares _ qs _ _ =>
  ⟨fun t => ((atMost_vec (atMost_ask (S := Api G) (p := Call.isRO t) (.run Q msgs shares)) qs).mono (Nat.le_refl 0)).map _,
   ((atMost_vec (atMost_ask (S := Api G) (p := Call.isRunOrSign) (.run Q msgs shares)) qs).mono (Nat.le_of_eq (Nat.mul_one _))).map _⟩

end Faest.Unmodified
