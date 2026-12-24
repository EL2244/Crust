import Sylvanite.Spec.Math.Final.TransferVia
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Spec.Final.RedVia
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
/-! A game of `S.lower ι` in `M` is the game of `S` in `M.via ι`. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {M : Model Q R} {Leak G G' σ α β : Type}
  {RG : G → Type} {RG' : G' → Type} (ι : ∀ q, Comp Q R (R' q))

namespace Model

theorem run_down (c : (M.via ι).Prog α) : M.run (down ι c) = (M.via ι).run c := by
  simp only [run_def, down, run_subst]
  congr 3; funext s; congr 2; funext q s
  cases q with
  | inl e => exact run_ask ..
  | inr q => exact run_hon ..

@[simp] theorem down_bind (c : (M.via ι).Prog α) (f : α → (M.via ι).Prog β) :
    down ι (c >>= f) = down ι c >>= fun a => down ι (f a) := subst_bind ..
@[simp] theorem down_map (f : α → β) (c : (M.via ι).Prog α) : down ι (f <$> c) = f <$> down ι c :=
  subst_map ..
@[simp] theorem down_hon (c : Comp Q' R' α) : down (M := M) ι (hon c) = hon (c.subst ι) := by
  simp only [down, hon, subst_subst, subst_ask]

@[simp] theorem downA_bind (c : (M.via ι).Adv G RG α) (f : α → (M.via ι).Adv G RG β) :
    downA ι (c >>= f) = downA ι c >>= fun a => downA ι (f a) := subst_bind ..
@[simp] theorem downA_map (f : α → β) (c : (M.via ι).Adv G RG α) :
    downA ι (f <$> c) = f <$> downA ι c := subst_map ..
@[simp] theorem downA_call (q : G) : downA (M := M) (RG := RG) ι (call q) = call q := subst_ask ..
@[simp] theorem downA_alone (c : (M.via ι).Prog α) :
    downA (RG := RG) ι (alone c) = alone (down ι c) := by
  simp only [downA, alone, down, subst_subst, subst_ask]
theorem downA_every (l : List ((M.via ι).Adv G RG Bool)) :
    downA ι (every l) = every (l.map (downA ι)) := every_subst ..
theorem downA_ite (p : Prop) [Decidable p] (a b : (M.via ι).Adv G RG α) :
    downA ι (if p then a else b) = if p then downA ι a else downA ι b := apply_ite ..

theorem down_drive (g : ∀ q, σ → (M.via ι).Prog (RG q × σ)) (A : (M.via ι).Adv G RG α) (s : σ) :
    down ι (drive g A s) = drive (fun q s => down ι (g q s)) (downA ι A) s := by
  rw [drive, down, subst_sim, drive, downA, sim_subst]; congr 1; funext q s
  cases q with
  | inl q => exact (down_map ι _ _).trans (drive_alone ..).symm
  | inr q => exact (drive_call (fun q s => down ι (g q s)) q s).symm

theorem down_serve (h : ∀ q, σ → Comp Q' R' (RG q × σ)) (A : (M.via ι).Adv G RG α) (s : σ) :
    down ι (serve h A s) = serve (fun q s => (h q s).subst ι) (downA ι A) s := by
  simp only [serve_eq_drive, down_drive, down_hon]

theorem downA_wrap (k : ∀ q, σ → (M.via ι).Adv G' RG' (RG q × σ)) (A : (M.via ι).Adv G RG α)
    (s : σ) : downA ι (wrap k A s) = wrap (fun q s => downA ι (k q s)) (downA ι A) s := by
  rw [wrap_eq, wrap_eq, downA, subst_sim, downA, sim_subst]; congr 1; funext q s
  cases q with
  | inl q =>
    exact ((downA_map ι _ _).trans (congrArg _ (downA_alone ι _))).trans
      ((wrap_alone ..).symm.trans (wrap_eq ..))
  | inr q => exact (wrap_call (fun q s => downA ι (k q s)) q s).symm.trans (wrap_eq ..)

variable {ι} {j : ∀ q, Comp Q' R' (R q)}

theorem downA_upA (hj : ∀ q, (j q).subst ι = ask q) (A : M.Adv G RG α) :
    downA ι (upA ι j A) = A := by
  rw [upA, downA, subst_subst]
  refine Eq.trans ?_ (subst_ask_id A); congr 1; funext q
  rcases q with (e | q) | q
  · rfl
  · exact (downA_alone ι _).trans (by rw [down_hon, hj]; rfl)
  · rfl

theorem Hashes.upA (hj : ∀ q, (j q).QBound 1) {A : M.Adv G RG α} {n} (h : Hashes A n) :
    Hashes (upA ι j A) n := by
  refine Cost.subst ?_ h
  rintro ((e | q) | q)
  · exact Hashes.alone (M := M.via ι) (Cost.ask ..)
  · exact Hashes.hon (hj q)
  · exact Hashes.call q

theorem Calls.upA {A : M.Adv G RG α} {w n} (h : Calls A w n) : Calls (upA ι j A) w n := by
  refine Cost.subst ?_ h
  rintro ((e | q) | q)
  exacts [Calls.alone .., Calls.alone .., Calls.call w q]

theorem Calls.downA {A : (M.via ι).Adv G RG α} {w n} (h : Calls A w n) :
    Calls (downA ι A) w n := by
  refine Cost.subst ?_ h
  rintro (q | q)
  exacts [Calls.alone .., Calls.call w q]

end Model

namespace Scheme
variable (S : Scheme Q' R' Leak)

theorem lower_onKey {β} (s : S.Servers) (i d) (c : S.SK → Bytes → Comp Q' R' β) :
    (S.onKey s i d c).subst ι = (S.lower ι).onKey s i d fun k p => (c k p).subst ι := by
  unfold onKey; split <;> simp [*]

theorem lower_newSeed (src s) : (S.newSeed src s).subst ι = (S.lower ι).newSeed src s := by
  rcases src with _ | ⟨j, l⟩
  · simp [newSeed]
  · simp only [newSeed]; split_ifs <;> simp

theorem lower_request (sk pk t xs) :
    (S.request sk pk t xs).subst ι = (S.lower ι).request sk pk t xs := by
  simp only [request, subst_bind]; congr 1; funext ⟨l, o⟩; cases o <;> simp

theorem lower_session (sk pk t xs) :
    (S.session sk pk t xs).subst ι = (S.lower ι).session sk pk t xs := by
  simp only [session, subst_bind, lower_request]; congr 1; funext ⟨l, o⟩
  rcases o with _ | ⟨r, st⟩
  · rfl
  · simp only [subst_bind]; congr 1; funext ⟨l, o⟩; cases o <;> simp

theorem lower_servers (q s) : (S.servers q s).subst ι = (S.lower ι).servers q s := by
  cases q with
  | key src =>
    simp only [servers, subst_bind, lower_newSeed]; congr 1; funext ⟨o, s⟩; cases o <;> simp
  | finish j r => simp only [servers]; split <;> simp [*]
  | _ => simp [servers, lower_onKey, lower_session, lower_request]

theorem lower_clients (lim q s) : (S.clients lim q s).subst ι = (S.lower ι).clients lim q s := by
  rcases q with (_ | _) | _ | _
  · simp [clients]
  · simp only [clients]; split_ifs <;> simp
  · simp only [clients]; split <;> simp [*]
  · simp only [clients]; split
    · simp only [*]; split_ifs <;> simp
    · simp [*]

theorem serve_servers_down (B : (M.via ι).Adv Srv (Srv.Ans Leak) α) (s) :
    serve (S.lower ι).servers (downA ι B) s = down ι (serve S.servers B s) := by
  simp only [down_serve, lower_servers]

theorem serve_clients_down (lim) (B : Env (M.via ι) Leak α) (s) :
    serve ((S.lower ι).clients lim) (downA ι B) s = down ι (serve (S.clients lim) B s) := by
  simp only [down_serve, lower_clients]

theorem real_down (B : (M.via ι).Adv Srv (Srv.Ans Leak) α) :
    (S.lower ι).real (downA ι B) = S.real B := by
  rw [real, real, serve_servers_down, ← down_map, run_down]

theorem withClients_down (lim) (B : Env (M.via ι) Leak α) :
    (S.lower ι).withClients lim (downA ι B) = S.withClients lim B := by
  rw [withClients, withClients, serve_clients_down, ← down_map, run_down]

theorem noted_down (q b) : downA (M := M) ι (S.noted q b) = (S.lower ι).noted q b := by
  simp only [noted, downA_map, downA_call]; rfl

theorem omu_down (B : (M.via ι).Adv Srv (Srv.Ans Leak) Forgery) :
    downA ι (S.omu B) = (S.lower ι).omu (downA ι B) := by
  simp only [omu, downA_bind, downA_wrap, noted_down]; congr 1; funext ⟨f, b⟩
  classical
  refine (downA_ite ..).trans (if_congr Iff.rfl ((downA_every ..).trans ?_) rfl)
  simp only [List.map_map, Function.comp_def, downA_map, downA_call]

theorem omuAdv_down (B : (M.via ι).Adv Srv (Srv.Ans Leak) Forgery) :
    (S.lower ι).omuAdv (downA ι B) = S.omuAdv B := by
  rw [omuAdv, omuAdv, ← omu_down, real_down]

theorem trans_down (b q u) : downA (M := M) ι (trans (Leak := Leak) b q u) = trans b q u := by
  cases q <;> simp [trans, downA_ite]
  rfl

theorem popriv1Adv_down (B : (M.via ι).Adv Pop1 (Pop1.Ans Leak) Bool) :
    (S.lower ι).popriv1Adv (downA ι B) = S.popriv1Adv B := by
  simp only [popriv1Adv, ← real_down ι S, downA_map, downA_wrap, trans_down]

theorem pwClient_lower (x q s) : (S.pwClient x q s).subst ι = (S.lower ι).pwClient x q s := by
  cases q
  exacts [lower_clients ι S ⊤ (.load _) s, lower_clients ι S ⊤ (.start ..) s,
    (subst_map ..).trans (congrArg _ (lower_clients ..))]

theorem victim_down (q s) : downA (M := M) ι (S.victim q s) = (S.lower ι).victim q s := by
  cases q with
  | srv q => exact (downA_map ..).trans (congrArg _ (noted_down ..))
  | enrol D => exact (downA_ite ..).trans rfl
  | steal i t => simp only [victim]; cases s.pw <;> rfl
  | watch i t =>
    simp only [victim]; cases s.pw
    exacts [rfl, (downA_map ..).trans (congrArg _ (noted_down ..))]
  | start i t =>
    simp only [victim]; cases s.pw
    exacts [rfl, (downA_map ..).trans (congrArg _ (noted_down ..))]
  | cli q => simp only [victim, downA_map, downA_alone, down_hon, pwClient_lower]

theorem pw_down (g p) (B : (M.via ι).Adv Pw (Pw.Ans Leak) Bytes) :
    downA ι (S.pw g p B) = (S.lower ι).pw g p (downA ι B) := by
  simp only [pw, downA_bind, downA_wrap, victim_down]; rfl

theorem pwAdv_down (g p) (B : (M.via ι).Adv Pw (Pw.Ans Leak) Bytes) :
    (S.lower ι).pwAdv g p (downA ι B) = S.pwAdv g p B := by
  rw [pwAdv, pwAdv, ← pw_down, real_down]

theorem leftRight_down (b q s) :
    downA (M := M) ι (leftRight (Leak := Leak) b q s) = leftRight b q s := by
  rcases q with _ | ⟨_, _, _, _, _⟩ | _
  exacts [rfl, (downA_ite ..).trans rfl, rfl]

theorem privAdv_down (B : (M.via ι).Adv (Cli Sides) (Cli.Ans Leak) Bool) :
    (S.lower ι).privAdv (downA ι B) = S.privAdv B := by
  simp only [privAdv, ← withClients_down ι S, downA_map, downA_wrap, leftRight_down]

theorem pairs_down (b q s) : downA (M := M) ι (pairs (Leak := Leak) b q s) = pairs b q s := by
  cases q
  exacts [rfl, (downA_ite ..).trans rfl, rfl]

theorem popriv2Adv_down (lim) (B : (M.via ι).Adv Pop2 (Pop2.Ans Leak) Bool) :
    (S.lower ι).popriv2Adv lim (downA ι B) = S.popriv2Adv lim B := by
  simp only [popriv2Adv, ← withClients_down ι S, downA_map, downA_wrap, pairs_down]

/-- A game on the clients with an honest judge. -/
theorem judged_down (lim) (B : Env (M.via ι) Leak α) (f : α × S.Clients → Comp Q' R' β) :
    M.run (serve ((S.lower ι).clients lim) (downA ι B) {} >>= fun o => hon ((f o).subst ι)) =
      (M.via ι).run (serve (S.clients lim) B {} >>= fun o => hon (f o)) := by
  rw [← run_down, down_bind, serve_clients_down]; simp only [down_hon]

theorem agrees_lower (v a) : (S.agrees v a).subst ι = (S.lower ι).agrees v a := by
  simp only [agrees]; split
  · split_ifs
    · rfl
    · simp only [every_subst, List.map_map, Function.comp_def, subst_map]
  · rfl

theorem verifAdv_down (lim) (B : Env (M.via ι) Leak α) :
    (S.lower ι).verifAdv lim (downA ι B) = S.verifAdv lim B := by
  have := judged_down ι S lim B fun o => every (o.2.accepted.map (S.agrees o.2.valid))
  simp only [every_subst, List.map_map, Function.comp_def, agrees_lower] at this
  exact congrArg (· false) this

theorem uniqAdv_down (lim) (B : Env (M.via ι) Leak α) :
    (S.lower ι).uniqAdv lim (downA ι B) = S.uniqAdv lim B := by
  rw [uniqAdv, uniqAdv, serve_clients_down, run_down]

theorem keyAdv_down (good : Bytes → Bytes → Comp Q' R' Bool) (B : Env (M.via ι) Leak α) :
    (S.lower ι).keyAdv (fun pk r => (good pk r).subst ι) (downA ι B) = S.keyAdv good B := by
  refine congrArg (· false) (Eq.trans ?_ (judged_down ι S ⊤ B _))
  congr 2; funext o
  simp only [every_subst, List.map_append, List.map_map, Function.comp_def, subst_map]
  congr 5; funext v; cases o.2.valid.lookup v.1 <;> simp

theorem _root_.Sylvanite.Comp.subst_mapM {γ} (g : ∀ q, Comp Q R (R' q)) (f : γ → Comp Q' R' α)
    (l : List γ) : (l.mapM f).subst g = l.mapM fun x => (f x).subst g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

theorem simulated_lower (X : S.ClientSim) (ex) :
    (S.lower ι).simulated (X.lower ι) ex = (S.simulated X ex).lower ι := by
  simp only [simulated, lower, ClientSim.lower, subst_map]; congr 1
  funext ⟨a, st⟩ r
  simp only [subst_bind]; congr 1; funext ⟨⟨l, d⟩, st⟩
  cases d
  · rfl
  · simp [subst_mapM]

theorem simAdv_down (X : S.ClientSim) (ex lim) (B : Env (M.via ι) Leak Bool) :
    (S.lower ι).simAdv (X.lower ι) ex lim (downA ι B) = S.simAdv X ex lim B := by
  rw [simAdv, simAdv, simulated_lower, withClients_down, withClients_down]

theorem fresh_lower : (S.lower ι).fresh = S.fresh.lower ι := rfl

/-! ### The ideal world -/
section ideal
variable {Q₀ : Type} {R₀ : Q₀ → Type} {N : Model Q₀ R₀}

theorem limited_subst (S : Scheme Q₀ R₀ Leak) (b p f) :
    (S.limited (R' := R') b p f).subst ι = S.limited b p f := by
  unfold limited; split_ifs <;> rfl

theorem simStep_down (S : Scheme Q₀ R₀ Leak) (X : Simulator N (M.via ι) Leak) (b q s) :
    down ι (S.simStep X b q s) = S.simStep (X.down ι) b q s := by
  simp only [simStep, down_map, down_serve, limited_subst]; rfl

theorem idealStep_down (S : Scheme Q₀ R₀ Leak) (X : Simulator N (M.via ι) Leak) (q s) :
    down ι (S.idealStep X q s) = S.idealStep (X.down ι) q s := by
  rcases q with q | q
  · exact (down_map ..).trans (congrArg _ (simStep_down ..))
  · refine (down_map ..).trans (congrArg _ ?_)
    have key := @simStep_down Q Q' R R' M Leak ι Q₀ R₀ N S X
    cases q with
    | eval i t r =>
      refine (down_bind ..).trans ((congrArg (· >>= _) (key ..)).trans (congrArg _ (funext fun o => ?_)))
      refine (apply_ite (down ι) ..).trans (if_congr Iff.rfl rfl ?_)
      exact (down_map ..).trans (congrArg _ (key ..))
    | value i t x =>
      refine (down_bind ..).trans ((congrArg (· >>= _) (key ..)).trans (congrArg _ (funext fun o => ?_)))
      exact (apply_ite (down ι) ..).trans rfl
    | check i t x y =>
      refine (down_bind ..).trans ((congrArg (· >>= _) (key ..)).trans (congrArg _ (funext fun o => ?_)))
      refine (down_bind ..).trans (congrArg _ (funext fun o => ?_))
      exact (down_map ..).trans (congrArg _ (key ..))
    | session i t xs sh =>
      refine (down_bind ..).trans ((congrArg (· >>= _) (key ..)).trans (congrArg _ (funext fun o => ?_)))
      exact (apply_ite (down ι) ..).trans rfl
    | _ => exact key ..

/-- The simulator's own model may be lowered. -/
theorem ideal_down (S : Scheme Q₀ R₀ Leak) (X : Simulator N (M.via ι) Leak)
    (A : N.Adv Srv (Srv.Ans Leak) α) : S.ideal (X.down ι) A = S.ideal X A := by
  rw [ideal, ideal, ← run_down, down_map, down, subst_sim]
  congr 3; funext q s; exact (idealStep_down ι S X q s).symm

/-- An honest program of the adversary, in the ideal world. -/
theorem idealStep_hon (S : Scheme Q R Leak) (X : Simulator M N Leak) (c : Comp Q R α) (s) :
    (alone (hon c) : M.Adv Srv (Srv.Ans Leak) α).sim (S.idealStep X) s =
      (fun o => (o.1, s.1, o.2)) <$> (fun o => (o.1.1, o.1.2, o.2)) <$> serve (S.limited s.1)
        (c.sim (R := R) (fun q x => X.step (.inl (.inr q)) x) s.2.1) s.2.2 := by
  rcases s with ⟨b, x, f⟩
  induction c generalizing x f with
  | pure a => rfl
  | query q k ih =>
    rw [sim_query, serve_bind, map_bind, map_bind, ← ask_bind, hon_bind, alone_bind, sim_bind]
    refine (congrArg (· >>= _) (sim_ask (S.idealStep X) (.inl (.inr q)) _)).trans ?_
    refine (bind_map_left ..).trans ((bind_map_left ..).trans ?_)
    exact congrArg _ (funext fun o => ih _ _ _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b x f)

theorem rands_lower (i t xs f) : (S.lower ι).rands i t xs f = S.rands i t xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [rands, ih]; rfl

/-- The adversary's model may be lowered. -/
theorem ideal_up (X : Simulator (M.via ι) N Leak) (j : ∀ q, Comp Q' R' (R q))
    (A : M.Adv Srv (Srv.Ans Leak) α) :
    (S.lower ι).ideal (X.up ι j) A = S.ideal X (upA ι j A) := by
  rw [ideal, ideal, upA, sim_subst]; congr 3; funext q s
  rcases q with (e | q) | q
  · exact (sim_ask ..).symm
  · exact (idealStep_hon S X (j q) s).symm
  · refine Eq.trans ?_ (sim_ask (S.idealStep X) (.inr q) s).symm
    cases q with
    | session i t xs sh => simp only [idealStep, idealCall, rands_lower]; rfl
    | _ => rfl

end ideal

/-! ### Adversaries over `Q` -/
section up
variable {ι} {j : ∀ q, Comp Q' R' (R q)} (hj : ∀ q, (j q).subst ι = ask q)
include hj

theorem real_up (A : M.Adv Srv (Srv.Ans Leak) α) : (S.lower ι).real A = S.real (upA ι j A) := by
  rw [← real_down, downA_upA hj]
theorem omuAdv_up (A : M.Adv Srv (Srv.Ans Leak) Forgery) :
    (S.lower ι).omuAdv A = S.omuAdv (upA ι j A) := by rw [← omuAdv_down, downA_upA hj]
theorem pwAdv_up (g p) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    (S.lower ι).pwAdv g p A = S.pwAdv g p (upA ι j A) := by rw [← pwAdv_down, downA_upA hj]
theorem popriv1Adv_up (A : M.Adv Pop1 (Pop1.Ans Leak) Bool) :
    (S.lower ι).popriv1Adv A = S.popriv1Adv (upA ι j A) := by rw [← popriv1Adv_down, downA_upA hj]
theorem privAdv_up (A : M.Adv (Cli Sides) (Cli.Ans Leak) Bool) :
    (S.lower ι).privAdv A = S.privAdv (upA ι j A) := by rw [← privAdv_down, downA_upA hj]
theorem popriv2Adv_up (lim) (A : M.Adv Pop2 (Pop2.Ans Leak) Bool) :
    (S.lower ι).popriv2Adv lim A = S.popriv2Adv lim (upA ι j A) := by
  rw [← popriv2Adv_down, downA_upA hj]
theorem verifAdv_up (lim) (A : Env M Leak α) :
    (S.lower ι).verifAdv lim A = S.verifAdv lim (upA ι j A) := by rw [← verifAdv_down, downA_upA hj]
theorem uniqAdv_up (lim) (A : Env M Leak α) :
    (S.lower ι).uniqAdv lim A = S.uniqAdv lim (upA ι j A) := by rw [← uniqAdv_down, downA_upA hj]
theorem keyAdv_up (good : Bytes → Bytes → Comp Q' R' Bool) (A : Env M Leak α) :
    (S.lower ι).keyAdv (fun pk r => (good pk r).subst ι) A = S.keyAdv good (upA ι j A) := by
  rw [← keyAdv_down, downA_upA hj]
theorem simAdv_up (X : S.ClientSim) (ex lim) (A : Env M Leak Bool) :
    (S.lower ι).simAdv (X.lower ι) ex lim A = S.simAdv X ex lim (upA ι j A) := by
  rw [← simAdv_down, downA_upA hj]
end up

end Scheme

theorem askStr_lower {Bq A Z : Type} {RZ : Z → Type} [Nonempty A] (β : Bridge Bq A Z RZ) (b : Bq) :
    (askStr b).subst β.lower = ask b := subst_ask ..

theorem askStr_qbound {Bq A Z : Type} {RZ : Z → Type} (b : Bq) :
    (askStr (A := A) (RZ := RZ) b).QBound 1 := Cost.ask ..

end Sylvanite.Final
