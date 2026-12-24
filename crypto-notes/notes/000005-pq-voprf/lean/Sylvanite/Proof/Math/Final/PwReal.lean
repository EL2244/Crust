import Sylvanite.Proof.Math.Final.PwIdeal
import Sylvanite.Proof.Math.Final.Average
/-! Password guessing reduced to POPRF and the simulation of clients. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model PwGuess
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {S : Scheme Q R Leak}

def _root_.Sylvanite.Final.Pw.isCli : Pw → Bool | .cli _ => true | _ => false

/-- Outside its client, the victim depends on the scheme through `nOut` and `note` only. -/
theorem victim_eq (T : Scheme Q R Leak) (hn : T.nOut = S.nOut) (hr : T.note = S.note) (q : Pw)
    (hq : q.isCli = false) (v : T.Victim) (c : S.Clients) :
    T.victim (M := M) q v = (fun o => (o.1, ⟨o.2.pw, o.2.book, o.2.stolen, v.clients⟩)) <$>
      S.victim q ⟨v.pw, v.book, v.stolen, c⟩ := by
  obtain ⟨pw, b, st, cl⟩ := v
  cases q with
  | cli q => cases hq
  | srv q => simp only [victim, noted, hr, mapmap]
  | enrol D => cases pw <;> rfl
  | steal i t => cases pw <;> rfl
  | watch i t => cases pw <;> simp only [victim, noted, hr, mapmap, Option.elim] <;> first | rfl | (rw [hn])
  | start i t => cases pw <;> simp only [victim, noted, hr, mapmap, Option.elim] <;> first | rfl | (rw [hn])

theorem serve_toClients (T : Scheme Q R Leak) (x q cl) :
    serve (M := M) (T.clients ⊤) (toClients T.nOut x q) cl = hon (T.pwClient x q cl) := by
  cases q <;> simp only [toClients, pwClient, serve_map, hon_map] <;> erw [serve_call]

theorem pw_jointF {T T' : Scheme Q R Leak} (hn : T.nOut = S.nOut) (hr : T.note = S.note)
    (hn' : T'.nOut = S.nOut) (vic : ∀ q : Pw, T.Victim → M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × T.Victim))
    (c : Option (Bytes × PMF Bytes) → ∀ q : Cli Unit, T.Clients → Comp Q R (q.Ans Leak × T.Clients))
    (h₁ : ∀ q v, q.isCli = false → vic q v = T.victim q v)
    (h₂ : ∀ q v, vic (.cli q) v = (fun r => (r.1, { v with clients := r.2 })) <$>
      alone (hon (c v.pw q v.clients)))
    (ρ : T.Clients → T'.Clients → Prop) (h₀ : ρ {} {})
    (h₃ : ∀ pw q cl cl' t, ρ cl cl' → Lift (fun o o' => o.1.1 = o'.1.1 ∧ ρ o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((hon (M := M) (c pw q cl)).run M.step t)
      ((hon (M := M) (T'.pwClient (pw.elim [] Prod.fst) q cl')).run M.step t))
    (f : Bytes → Option (Bytes × PMF Bytes) → Book → List (ℕ × Bytes) → Bool)
    (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    S.real ((fun o => f o.1 o.2.pw o.2.book o.2.stolen) <$> wrap vic A {}) = T'.withClients ⊤
      ((fun o => f o.1 o.2.1.pw o.2.1.book o.2.1.stolen) <$> wrap S.outerVictim A ({}, {})) := by
  rw [real, withClients, serve_map, serve_map, serve_wrap, serve_wrap]
  simp only [mapmap]
  rw [run_map', run_map']
  refine close_zero (Lift.close (Φ := fun o o' => o.1 = o'.1 ∧ o.2.1.pw = o'.2.1.1.pw ∧
    o.2.1.book = o'.2.1.1.book ∧ o.2.1.stolen = o'.2.1.1.stolen) (run_lift_of fun t =>
    (drive_lift (fun (s : T.Victim × S.Servers) (s' : (S.Victim × S.Servers) × T'.Clients) =>
      s.1.pw = s'.1.1.pw ∧ s.1.book = s'.1.1.book ∧ s.1.stolen = s'.1.1.stolen ∧ s.2 = s'.1.2 ∧
        ρ s.1.clients s'.2) ?_ A ⟨rfl, rfl, rfl, rfl, h₀⟩ t).mono
      (fun _ _ x => ⟨x.1, x.2.1.1, x.2.1.2.1, x.2.1.2.2.1⟩) le_rfl) ?_)
  · rintro q ⟨⟨pw, b, st, cl⟩, s⟩ ⟨⟨⟨_, _, _, c'⟩, _⟩, cl'⟩ t ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, h⟩
    rw [through_serve, through_serve]
    cases hq : q.isCli with
    | true =>
      obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
      simp only [h₂, outerVictim, serve_map, serve_alone, ← hn', mapmap]
      erw [serve_toClients]
      rw [run_map, run_map]
      exact Lift.map_iff ((h₃ pw q cl cl' t h).mono
        (fun _ _ x => ⟨x.1, ⟨rfl, rfl, rfl, rfl, x.2.1⟩, x.2.2⟩) le_rfl)
    | false =>
      have e : S.outerVictim (M := M) q (⟨pw, b, st, c'⟩, s) = (fun o => (o.1.1, o.1.2, o.2)) <$>
          alone (serve S.servers (S.victim q ⟨pw, b, st, c'⟩) s) := by
        cases q <;> first | rfl | cases hq
      rw [h₁ q _ hq, victim_eq T hn hr q hq _ c', e]
      simp only [serve_map, serve_alone, mapmap, run_map]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, h⟩, rfl⟩
  · rintro ⟨x, ⟨pw, b, st, cl⟩, s⟩ ⟨_, ⟨⟨_, _, _, c'⟩, _⟩, cl'⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
    rfl

theorem pw_joint {T T' : Scheme Q R Leak} (hn : T.nOut = S.nOut) (hr : T.note = S.note)
    (hn' : T'.nOut = S.nOut) (vic : ∀ q : Pw, T.Victim → M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × T.Victim))
    (c : Option (Bytes × PMF Bytes) → ∀ q : Cli Unit, T.Clients → Comp Q R (q.Ans Leak × T.Clients))
    (h₁ : ∀ q v, q.isCli = false → vic q v = T.victim q v)
    (h₂ : ∀ q v, vic (.cli q) v = (fun r => (r.1, { v with clients := r.2 })) <$>
      alone (hon (c v.pw q v.clients)))
    (ρ : T.Clients → T'.Clients → Prop) (h₀ : ρ {} {})
    (h₃ : ∀ pw q cl cl' t, ρ cl cl' → Lift (fun o o' => o.1.1 = o'.1.1 ∧ ρ o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((hon (M := M) (c pw q cl)).run M.step t)
      ((hon (M := M) (T'.pwClient (pw.elim [] Prod.fst) q cl')).run M.step t))
    (g p) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    S.real (T.named g p <$> wrap vic A {}) = T'.withClients ⊤ (S.pwEnv g p A) := by
  have := pw_jointF hn hr hn' vic c h₁ h₂ ρ h₀ h₃ (fun x w b s => S.named g p (x, ⟨w, b, s, {}⟩)) A
  refine Eq.trans (congrArg (fun f => S.real (f <$> _)) (funext fun o => ?_)) this
  exact decide_eq_decide.2 (by simp only [guesses, hn])

/-- The password game is a game against the clients. -/
theorem real_pw (g p) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    S.real (S.pw g p A) = S.withClients ⊤ (S.pwEnv g p A) :=
  pw_joint (T := S) rfl rfl rfl S.victim (fun pw => S.pwClient (pw.elim [] Prod.fst)) (fun _ _ _ => rfl)
    (fun _ _ => rfl) Eq rfl (fun _ _ _ _ _ e => e ▸ Lift.refl _ fun _ _ => ⟨rfl, rfl, rfl⟩) g p A

variable (X : S.ClientSim)

structure Muted (s : Final.Clients S.CK X.St)
    (s' : Final.Clients S.CK ((S.CK × Bytes × List Bytes) × X.St)) : Prop where
  keys : s.keys = s'.keys
  valid : s.valid = s'.valid
  sessions : s.sessions.map (Option.map (·.2)) = s'.sessions.map (Option.map (·.2.2))

theorem mute_step (b : Bool) (H : ∀ q, R q) (x x' : Bytes) (e : x.length = x'.length) (q s s')
    (h : Muted X s s') : Lift (fun o o' => o.1 = o'.1 ∧ Muted X o.2 o'.2) 0
      ((X.mute.pwClient x q s).eval H) (((S.simulated X b).pwClient x' q s').eval H) := by
  obtain ⟨ks, ss, vs, _, _, _, _⟩ := s
  obtain ⟨_, ss', _, _, _, _, _⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, h3⟩ := h
  dsimp only at h3
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;>
    dsimp only [pwClient, clients, ClientSim.mute, simulated]
  · simp only [eval_bind]
    exact Lift.bind_same _ fun a _ => Lift.pure ⟨rfl, rfl, rfl, h3⟩
  · by_cases c : r ∉ vs.map Prod.fst
    · erw [if_pos c, if_pos c]
      exact Lift.pure ⟨rfl, rfl, rfl, h3⟩
    · erw [if_neg c, if_neg c, eval_bind, eval_bind]
      exact Lift.bind_same _ fun a _ => Lift.pure ⟨rfl, rfl, rfl, h3⟩
  · rcases ks[k]? with _ | _ | ck
    · exact Lift.pure ⟨rfl, rfl, rfl, by simp [h3]⟩
    · exact Lift.pure ⟨rfl, rfl, rfl, by simp [h3]⟩
    · simp only [eval_bind, eval_map, List.map_replicate, e, PMF.bind_map]
      refine Lift.bind_same _ ?_
      rintro ⟨l, _ | o⟩ _ <;> exact Lift.pure ⟨rfl, rfl, rfl, by simp [h3]⟩
  · have := congrArg (·[j]?) h3
    simp only [List.getElem?_map] at this
    simp only [eval_map]
    refine Lift.map_iff ?_
    revert this
    rcases ss[j]? with _ | _ | ⟨a, st⟩ <;> rcases ss'[j]? with _ | _ | ⟨a', k, st'⟩ <;>
      intro this <;> cases this
    · exact Lift.pure ⟨rfl, rfl, rfl, h3⟩
    · exact Lift.pure ⟨rfl, rfl, rfl, h3⟩
    simp only [top_le_iff, ENat.natCast_ne_top, if_false, eval_bind, eval_map,
      PMF.bind_map, PMF.bind_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨⟨l, _ | d⟩, st⟩ _
    · simp only [pure_def, eval_pure, PMF.pure_bind]
      exact Lift.pure ⟨rfl, rfl, rfl, by simp [List.map_set, h3]⟩
    · simp only [pure_def, eval_pure, PMF.pure_bind, eval_bind, PMF.bind_bind]
      exact Lift.bind_right fun _ _ => Lift.pure ⟨rfl, rfl, rfl, by simp [List.map_set, h3]⟩

theorem simulated_pwF {ok} (hM : M.Pointwise ok) (b)
    (f : Bytes → Option (Bytes × PMF Bytes) → Book → List (ℕ × Bytes) → Bool)
    (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    S.real ((fun o => f o.1 o.2.pw o.2.book o.2.stolen) <$> wrap (blankVictim X) A {}) =
      (S.simulated X b).withClients ⊤
      ((fun o => f o.1 o.2.1.pw o.2.1.book o.2.1.stolen) <$> wrap S.outerVictim A ({}, {})) := by
  refine hM.run_eq fun H _ τ e t₀ => ?_
  have e₁ : blankVictim (M := M) X = blankVictim (M := M.at H e t₀) X := by
    funext q s; cases q <;> rfl
  have e₂ : S.outerVictim (M := M) = S.outerVictim (M := M.at H e t₀) := by
    funext q ⟨⟨pw, _, _, _⟩, _⟩
    rcases q with _ | _ | _ | _ | _ | (_ | _ | _) <;> cases pw <;> rfl
  have sv : ∀ {G σ α : Type} {RG : G → Type} (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) s,
      serve (M := M) h A s = serve (M := M.at H e t₀) h A s := fun h A s => by
    unfold serve; congr 1; funext q s; cases q <;> rfl
  have wr : ∀ {G G' σ α : Type} {RG : G → Type} {RG' : G' → Type}
      (h : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (A : M.Adv G RG α) s,
      wrap (M := M) h A s = wrap (M := M.at H e t₀) h A s := fun h A s => by
    unfold wrap; congr 1; funext q s; cases q <;> rfl
  rw [e₁, e₂, sv, sv, wr, wr]
  refine pw_jointF (M := M.at H e t₀) (S := S) (T := X.mute) (T' := S.simulated X b) rfl
    (by funext b q r; exact mute_note X b q r) rfl (blankVictim X)
    (fun pw => X.mute.pwClient (List.replicate (pw.elim 0 (·.1.length)) 0))
    (fun q _ hq => by cases q <;> first | rfl | cases hq) (fun _ _ => rfl) (Muted X)
    ⟨rfl, rfl, rfl⟩ (fun pw q cl cl' t h => ?_) f A
  rw [at_hon', at_hon']
  exact Lift.map_iff ((mute_step X b H _ _ (by cases pw <;> simp) q cl cl' h).mono
    (fun _ _ x => ⟨x.1, x.2, rfl⟩) le_rfl)

/-- With simulated clients it is a game against the servers. -/
theorem simulated_pw {ok} (hM : M.Pointwise ok) (b g p) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    S.real (pwPrf X g p A) = (S.simulated X b).withClients ⊤ (S.pwEnv g p A) :=
  simulated_pwF X hM b (fun x w b s => S.named g p (x, ⟨w, b, s, {}⟩)) A

/-- **Password guessing**, for any simulators. -/
theorem pw_le {Q' R'} {M' : Model Q' R'} (Y : Simulator M M' Leak) {ok} (hM : M.Pointwise ok) (g p)
    (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    S.pwAdv g p A ≤ p + S.poprfAdv Y (pwPrf X g p A) + S.simAdv X false ⊤ (S.pwEnv g p A) := by
  rw [pwAdv, real_pw]
  refine (le_add_adv _ ((S.simulated X false).withClients ⊤ (S.pwEnv g p A))).trans ?_
  rw [← simulated_pw X hM]
  exact add_le_add ((le_add_adv _ _).trans (add_le_add (ideal_pwPrf_le Y X g p A) le_rfl))
    (by rw [simulated_pw X hM false]; rfl)

end Sylvanite.Final.Scheme
