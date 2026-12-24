import Sylvanite.Spec.Lemmas.Math.Final.TransferLeak
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Spec.Final.RedLeak
/-! A game against `S.mapLeak f` is the game against `S` of the adversary that applies `f`. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {M : Model Q R}
  {Leak Leak' G G' σ σ' α β : Type} {RG RG₁ : G → Type} {RG' RG₁' : G' → Type}

namespace Model
variable (φ : ∀ q, RG q → RG₁ q)

@[simp] theorem seeing_bind (c : M.Adv G RG₁ α) (k : α → M.Adv G RG₁ β) :
    seeing φ (c >>= k) = seeing φ c >>= fun a => seeing φ (k a) := subst_bind ..
@[simp] theorem seeing_map (u : α → β) (c : M.Adv G RG₁ α) :
    seeing φ (u <$> c) = u <$> seeing φ c := subst_map ..
@[simp] theorem seeing_call (q : G) : seeing (M := M) φ (call q) = φ q <$> call q := subst_ask ..
@[simp] theorem seeing_alone (c : M.Prog α) : seeing φ (alone c) = alone c := by
  simp only [seeing, alone, subst_subst, subst_ask]
theorem seeing_ite (p : Prop) [Decidable p] (a b : M.Adv G RG₁ α) :
    seeing φ (if p then a else b) = if p then seeing φ a else seeing φ b := apply_ite ..
theorem seeing_every (l : List (M.Adv G RG₁ Bool)) :
    seeing φ (every l) = every (l.map (seeing φ)) := every_subst ..

theorem Hashes.seeing {A : M.Adv G RG₁ α} {n} (h : Hashes A n) : Hashes (seeing φ A) n := by
  refine Cost.subst ?_ h
  rintro (q | q)
  exacts [Hashes.alone (Cost.ask ..), (Hashes.call q).map _]

theorem Calls.seeing {A : M.Adv G RG₁ α} {w n} (h : Calls A w n) : Calls (seeing φ A) w n := by
  refine Cost.subst ?_ h
  rintro (q | q)
  exacts [Calls.alone .., (Calls.call w q).map _]

theorem drive_seeing (g : ∀ q, σ → M.Prog (RG q × σ)) (A : M.Adv G RG₁ α) (s : σ) :
    drive g (seeing φ A) s = drive (fun q s => Prod.map (φ q) id <$> g q s) A s := by
  rw [drive, seeing, sim_subst, drive]; congr 1; funext q s
  cases q with
  | inl q => exact drive_alone ..
  | inr q => exact (drive_map g _ _ s).trans (congrArg _ (drive_call ..))

theorem serve_seeing (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG₁ α) (s : σ) :
    serve h (seeing φ A) s = serve (fun q s => Prod.map (φ q) id <$> h q s) A s := by
  simp only [serve_eq_drive, drive_seeing, hon_map]

theorem wrap_seeing (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (A : M.Adv G RG₁ α) (s : σ) :
    wrap k (seeing φ A) s = wrap (fun q s => Prod.map (φ q) id <$> k q s) A s := by
  rw [wrap_eq, seeing, sim_subst, wrap_eq]; congr 1; funext q s
  cases q with
  | inl q => rfl
  | inr q => exact (wrap_eq ..).symm.trans ((wrap_map k _ _ s).trans (congrArg _ (wrap_call ..)))

theorem seeing_wrap (ψ : ∀ q, RG' q → RG₁' q) (k : ∀ q, σ → M.Adv G' RG₁' (RG q × σ))
    (A : M.Adv G RG α) (s : σ) :
    seeing ψ (wrap k A s) = wrap (fun q s => seeing ψ (k q s)) A s := by
  rw [wrap_eq, seeing, subst_sim, wrap_eq]; congr 1; funext q s; cases q <;> rfl

/-- A wrapper whose states are renamed by `u`. -/
theorem wrap_map_state {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)}
    {k' : ∀ q, σ' → M.Adv G' RG' (RG q × σ')} (u : σ → σ')
    (h : ∀ q s, k' q (u s) = Prod.map id u <$> k q s) (A : M.Adv G RG α) (s : σ) :
    wrap k' A (u s) = Prod.map id u <$> wrap k A s := by
  induction A generalizing s with
  | pure a => rfl
  | query q c ih =>
    rw [← ask_bind, wrap_bind, wrap_bind]
    cases q with
    | inl q => exact congrArg (Comp.query (R := SumR (SumR M.RE R) RG') (.inl q)) (funext (ih · s))
    | inr q =>
      have e := wrap_call k' q (u s)
      have e' := wrap_call k q s
      rw [call] at e e'
      rw [e, e', h, map_def, map_def, bind_assoc', bind_assoc']
      exact congrArg _ (funext fun o => ih _ _)
  | sample p c ih => exact congrArg (Comp.sample p) (funext (ih · s))

/-- A game given by a wrapper commutes with `seeing`. -/
theorem seeing_wrap_of (ψ : ∀ q, RG' q → RG₁' q) {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)}
    {k' : ∀ q, σ → M.Adv G' RG₁' (RG₁ q × σ)}
    (h : ∀ q s, seeing ψ (k' q s) = Prod.map (φ q) id <$> k q s) (A : M.Adv G RG₁ α) (s : σ) :
    seeing ψ (wrap k' A s) = wrap k (seeing φ A) s := by
  simp only [seeing_wrap, wrap_seeing, h]

end Model

namespace Scheme
variable (S : Scheme Q R Leak) (f : Leak → Leak')

/-! ### The parties -/

theorem mapLeak_onKey (s : S.Servers) (i) {d : α} {d' : β} (u : α → β) (hd : d' = u d)
    {c : S.SK → Bytes → Comp Q R α} {c' : S.SK → Bytes → Comp Q R β}
    (h : ∀ k p, c' k p = u <$> c k p) :
    (S.mapLeak f).onKey s i d' c' = Prod.map u id <$> S.onKey s i d c := by
  unfold onKey; split
  · simp only [*, map_def, bind_assoc']; rfl
  · simp only [*]; rfl

theorem mapLeak_request (sk pk t xs) : (S.mapLeak f).request sk pk t xs =
    Prod.map (List.map f) id <$> S.request sk pk t xs := by
  simp only [request, map_def, bind_assoc']; congr 1; funext ⟨l, o⟩
  cases o
  · rfl
  · simp only [bind_assoc', pure_bind']; rfl

theorem mapLeak_session (sk pk t xs) : (S.mapLeak f).session sk pk t xs =
    Prod.map (List.map f) id <$> S.session sk pk t xs := by
  simp only [session, mapLeak_request, map_def, bind_assoc']; congr 1; funext ⟨l, o⟩
  rcases o with _ | ⟨r, st⟩
  · rfl
  · simp only [bind_assoc', pure_bind', Prod.map, id]; congr 1; funext ⟨l, o⟩
    cases o <;> simp

theorem mapLeak_newSeed (src s) : (S.mapLeak f).newSeed src s = S.newSeed src s := by
  rcases src with _ | ⟨_, _⟩ <;> rfl

theorem mapLeak_servers (q s) :
    (S.mapLeak f).servers q s = Prod.map (q.relabel f) id <$> S.servers q s := by
  cases q with
  | key src =>
    simp only [servers, map_def, bind_assoc', mapLeak_newSeed]
    congr 1; funext ⟨o, s⟩
    cases o
    · rfl
    · simp only [bind_assoc', pure_bind']; rfl
  | finish j r =>
    simp only [servers]
    rcases s.sessions[j]? with _ | _ | st
    · rfl
    · rfl
    · simp only [map_def, bind_assoc']; rfl
  | start i t xs =>
    simp only [servers]
    rw [S.mapLeak_onKey f s i (Prod.map (List.map f) id) (d := ([], none)) (d' := ([], none)) rfl
      fun _ _ => S.mapLeak_request f _ _ t xs]
    simp only [map_def, bind_assoc']; rfl
  | session i t xs b =>
    simp only [servers]
    refine S.mapLeak_onKey f s i _ ?_ fun _ _ => ?_
    · rfl
    · simp only [mapLeak_session, map_def, bind_assoc']; rfl
  | corrupt i =>
    simp only [servers]
    refine S.mapLeak_onKey f s i _ ?_ fun _ _ => ?_ <;> rfl
  | _ =>
    simp only [servers]
    refine S.mapLeak_onKey f s _ _ ?_ fun _ _ => ?_
    · rfl
    · simp only [map_def, bind_assoc']; rfl

theorem mapLeak_clients (lim q s) :
    (S.mapLeak f).clients lim q s = Prod.map (q.relabel f) id <$> S.clients lim q s := by
  rcases q with (_ | _) | ⟨k, _, _⟩ | ⟨j, _⟩
  · simp only [clients, map_def, bind_assoc']; rfl
  · simp only [clients]; split_ifs
    · simp only [map_def, bind_assoc']; rfl
    · rfl
  · simp only [clients]
    rcases s.keys[k]? with _ | _ | _
    · rfl
    · rfl
    · simp only [map_def, bind_assoc']; rfl
  · simp only [clients]
    rcases s.sessions[j]? with _ | _ | ⟨_, _⟩
    · rfl
    · rfl
    · dsimp only; split_ifs
      · rfl
      · simp only [map_def, bind_assoc']; rfl

theorem serve_servers_mapLeak (A : M.Adv Srv (Srv.Ans Leak') α) (s) :
    serve (S.mapLeak f).servers A s = serve S.servers (seeing (Srv.relabel f) A) s := by
  rw [serve_seeing]; congr 1; funext q s; exact S.mapLeak_servers f q s

theorem serve_clients_mapLeak (lim) (A : Env M Leak' α) (s) :
    serve ((S.mapLeak f).clients lim) A s =
      serve (S.clients lim) (seeing (Cli.relabel f) A) s := by
  rw [serve_seeing]; congr 1; funext q s; exact S.mapLeak_clients f lim q s

theorem real_mapLeak (A : M.Adv Srv (Srv.Ans Leak') α) :
    (S.mapLeak f).real A = S.real (seeing (Srv.relabel f) A) := by
  rw [real, serve_servers_mapLeak]; rfl

theorem withClients_mapLeak (lim) (A : Env M Leak' α) :
    (S.mapLeak f).withClients lim A = S.withClients lim (seeing (Cli.relabel f) A) := by
  rw [withClients, serve_clients_mapLeak]; rfl

/-! ### Games against the servers -/

theorem note_relabel (b q r) : (S.mapLeak f).note b q (q.relabel f r) = S.note b q r := by
  cases q <;> rfl

theorem seeing_noted (q b) : seeing (M := M) (Srv.relabel f) ((S.mapLeak f).noted q b) =
    Prod.map (q.relabel f) id <$> S.noted q b := by
  simp only [noted, seeing_map, seeing_call]
  simp only [map_def, bind_assoc', pure_bind', note_relabel]; rfl

theorem seeing_omu (A : M.Adv Srv (Srv.Ans Leak') Forgery) :
    seeing (Srv.relabel f) ((S.mapLeak f).omu A) = S.omu (seeing (Srv.relabel f) A) := by
  simp only [omu, seeing_bind, seeing_wrap_of _ _ (S.seeing_noted f)]; congr 1; funext ⟨g, b⟩
  simp only [seeing_ite, seeing_every, List.map_map, Function.comp_def, seeing_map, seeing_call]
  rfl

theorem omuAdv_mapLeak (A : M.Adv Srv (Srv.Ans Leak') Forgery) :
    (S.mapLeak f).omuAdv A = S.omuAdv (seeing (Srv.relabel f) A) := by
  rw [omuAdv, real_mapLeak, seeing_omu, omuAdv]

theorem seeing_trans (b q u) : seeing (M := M) (Srv.relabel f) (trans b q u) =
    Prod.map (Pop1.relabel f q) id <$> trans b q u := by
  cases q
  · rfl
  · simp only [trans]; split_ifs <;> rfl

theorem popriv1Adv_mapLeak (A : M.Adv Pop1 (Pop1.Ans Leak') Bool) :
    (S.mapLeak f).popriv1Adv A = S.popriv1Adv (seeing (Pop1.relabel f) A) := by
  simp only [popriv1Adv, real_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_trans f _)]

def Victim.mapLeak (s : S.Victim) : (S.mapLeak f).Victim := ⟨s.pw, s.book, s.stolen, s.clients⟩

theorem mapLeak_pwClient (x q s) : (S.mapLeak f).pwClient x q s =
    Prod.map (q.relabel f) id <$> S.pwClient x q s := by
  cases q <;> simp only [pwClient, mapLeak_clients, map_def, bind_assoc'] <;> rfl

theorem seeing_victim (q s) :
    seeing (M := M) (Srv.relabel f) ((S.mapLeak f).victim q (Victim.mapLeak S f s)) =
      Prod.map id (Victim.mapLeak S f) <$> Prod.map (q.relabel f) id <$> S.victim q s := by
  obtain ⟨pw, b, st, cl⟩ := s
  cases q with
  | srv q => simp only [victim, seeing_map, seeing_noted]; simp only [map_def, bind_assoc']; rfl
  | enrol D => cases pw <;> rfl
  | cli q =>
    simp only [victim, seeing_map, seeing_alone, mapLeak_pwClient, hon_map, alone_map]
    simp only [map_def, bind_assoc']; rfl
  | _ => cases pw <;> rfl

theorem seeing_pw (g p) (A : M.Adv Pw (Pw.Ans Leak') Bytes) :
    seeing (Srv.relabel f) ((S.mapLeak f).pw g p A) = S.pw g p (seeing (Pw.relabel f) A) := by
  have := wrap_map_state (k := fun q s => Prod.map (q.relabel f) id <$> S.victim q s)
    (k' := fun q s => seeing (Srv.relabel f) ((S.mapLeak f).victim q s)) (Victim.mapLeak S f)
    (S.seeing_victim (M := M) f) A {}
  simp only [pw, seeing_bind, seeing_wrap, wrap_seeing]
  refine (congrArg (· >>= _) this).trans ?_
  simp only [map_def, bind_assoc']; rfl

theorem pwAdv_mapLeak (g p) (A : M.Adv Pw (Pw.Ans Leak') Bytes) :
    (S.mapLeak f).pwAdv g p A = S.pwAdv g p (seeing (Pw.relabel f) A) := by
  rw [pwAdv, real_mapLeak, seeing_pw, pwAdv]

/-! ### The ideal world -/
section ideal
variable {M' : Model Q' R'} (X : Simulator M M' Leak)

theorem simStep_mapLeak (b) (q : SimQ) (s) : (S.mapLeak f).simStep (X.mapLeak f) b (.inr q) s =
    Prod.map (q.relabel f) id <$> S.simStep X b (.inr q) s := by
  simp only [simStep, serve_map]; simp only [map_def, bind_assoc']; rfl

theorem rands_mapLeak (i t xs g) : (S.mapLeak f).rands i t xs g = S.rands i t xs g := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih => simp only [rands, ih]; rfl

theorem idealCall_mapLeak (b q s) : (S.mapLeak f).idealCall (X.mapLeak f) b q s =
    Prod.map (q.relabel f) id <$> S.idealCall X b q s := by
  cases q with
  | eval i t r =>
    simp only [idealCall, simStep_mapLeak, map_def, bind_assoc']; congr 1; funext ⟨⟨l, ok⟩, s⟩
    cases ok
    · rfl
    · simp [SimQ.relabel, Srv.relabel]
  | value i t x =>
    simp only [idealCall, simStep_mapLeak, map_def, bind_assoc']; congr 1; funext ⟨⟨l, ok⟩, s⟩
    cases ok <;> rfl
  | check i t x y =>
    simp only [idealCall, simStep_mapLeak, map_def, bind_assoc']; rfl
  | session i t xs sh =>
    simp only [idealCall, simStep_mapLeak, rands_mapLeak, map_def, bind_assoc']; congr 1
    funext ⟨⟨l, a, c, ok⟩, s⟩
    cases ok <;> cases sh <;> rfl
  | _ => exact S.simStep_mapLeak f X ..

theorem ideal_mapLeak (A : M.Adv Srv (Srv.Ans Leak') α) :
    (S.mapLeak f).ideal (X.mapLeak f) A = S.ideal X (seeing (Srv.relabel f) A) := by
  rw [ideal, ideal, seeing, sim_subst]; congr 3; funext q s
  cases q with
  | inl q => exact (sim_ask (S.idealStep X) (.inl q) s).symm
  | inr q =>
    refine Eq.trans ?_ ((sim_map (S.idealStep X) _ _ s).trans
      (congrArg _ (sim_ask (S.idealStep X) (.inr q) s))).symm
    simp only [idealStep, idealCall_mapLeak, map_def, bind_assoc', pure_bind', Prod.map,
      note_relabel, id]

theorem poprfAdv_mapLeak (A : M.Adv Srv (Srv.Ans Leak') Bool) :
    (S.mapLeak f).poprfAdv (X.mapLeak f) A = S.poprfAdv X (seeing (Srv.relabel f) A) := by
  rw [poprfAdv, real_mapLeak, ideal_mapLeak, poprfAdv]
end ideal

/-! ### Games against the clients -/

theorem seeing_leftRight (b q s) : seeing (M := M) (Cli.relabel f) (leftRight b q s) =
    Prod.map (q.relabel f) id <$> leftRight b q s := by
  rcases q with _ | ⟨_, _, _, _, _⟩ | _
  · rfl
  · simp only [leftRight]; split_ifs <;> rfl
  · rfl

theorem privAdv_mapLeak (A : M.Adv (Cli Sides) (Cli.Ans Leak') Bool) :
    (S.mapLeak f).privAdv A = S.privAdv (seeing (Cli.relabel f) A) := by
  simp only [privAdv, withClients_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_leftRight f _)]

theorem seeing_pairs (b q s) : seeing (M := M) (Cli.relabel f) (pairs b q s) =
    Prod.map (Pop2.relabel f q) id <$> pairs b q s := by
  cases q
  · rfl
  · simp only [pairs]; split_ifs <;> rfl
  · rfl

theorem popriv2Adv_mapLeak (lim) (A : M.Adv Pop2 (Pop2.Ans Leak') Bool) :
    (S.mapLeak f).popriv2Adv lim A = S.popriv2Adv lim (seeing (Pop2.relabel f) A) := by
  simp only [popriv2Adv, withClients_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_pairs f _)]

theorem verifAdv_mapLeak (lim) (A : Env M Leak' α) :
    (S.mapLeak f).verifAdv lim A = S.verifAdv lim (seeing (Cli.relabel f) A) := by
  rw [verifAdv, serve_clients_mapLeak]; rfl

theorem uniqAdv_mapLeak (lim) (A : Env M Leak' α) :
    (S.mapLeak f).uniqAdv lim A = S.uniqAdv lim (seeing (Cli.relabel f) A) := by
  rw [uniqAdv, serve_clients_mapLeak]; rfl

theorem keyAdv_mapLeak (good) (A : Env M Leak' α) :
    (S.mapLeak f).keyAdv good A = S.keyAdv good (seeing (Cli.relabel f) A) := by
  rw [keyAdv, serve_clients_mapLeak]; rfl

theorem simulated_mapLeak (X : S.ClientSim) (exact) :
    (S.mapLeak f).simulated (X.mapLeak f) exact = (S.simulated X exact).mapLeak f := by
  unfold simulated mapLeak
  congr 1
  · funext ck t xs; simp only [map_def, bind_assoc']; rfl
  · funext ⟨a, st⟩ r
    simp only [map_def, bind_assoc']; congr 1; funext ⟨⟨l, d⟩, st⟩
    cases d
    · rfl
    · simp only [pure_bind', Prod.map, id, bind_assoc']; rfl

theorem simAdv_mapLeak (X : S.ClientSim) (exact lim) (A : Env M Leak' Bool) :
    (S.mapLeak f).simAdv (X.mapLeak f) exact lim A =
      S.simAdv X exact lim (seeing (Cli.relabel f) A) := by
  rw [simAdv, simulated_mapLeak, withClients_mapLeak, withClients_mapLeak, simAdv]

end Scheme
end Sylvanite.Final
