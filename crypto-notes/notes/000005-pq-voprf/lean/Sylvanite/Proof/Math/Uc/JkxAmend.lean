import Sylvanite.Proof.Math.Uc.Jkx
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Final.Average
/-!
The two amendments of Fig. 3. The notice of an offline evaluation is not needed when its leakage is
not shown. Without the other, no message makes a user output the server's value before the server
completes (`dry_cmd`); that this rules out every simulator is not proved.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx
open _root_.Sylvanite.Comp Model Privacy
variable {Q O : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {W : World Q R O} {len : ℕ}
  {free : Q → Prop} {α : Type}

/-- Drops the adversary's report on an offline evaluation. -/
def mute : ∀ q : Call free len, q.Ans R Leak → q.Ans R Leak
  | .party (.offline _), r => (r.1, [], [])
  | _, r => r

def muted (Z : Env M free len Leak α) : Env M free len Leak α := Prod.fst <$>
  wrap (fun q (u : Unit) => (fun r => (mute q r, u)) <$> call (RG := Call.Ans R Leak) q) Z ()

theorem under_muted (pre tag) (Z : Env M free len Leak α) :
    under pre tag true (muted Z) = under pre tag false Z := by
  simp only [under, muted, wrap_map, wrap_wrap, wrap_call, Functor.map_map]
  suffices ∀ p : Parties, (fun o => (o.1, o.2.2)) <$> wrap (fun q (s : Unit × Parties) =>
      (fun o => (mute q o.1, s.1, o.2)) <$> protocol pre tag true q s.2) Z ((), p) =
      wrap (protocol pre tag false) Z p by
    rw [← this]; simp only [Functor.map_map]
  intro p
  induction Z generalizing p with
  | pure a => rfl
  | sample d k ih => exact congrArg (Comp.sample d) (funext fun b => ih b p)
  | query q k ih =>
    simp only [wrap_eq] at ih ⊢
    rw [sim_query, sim_query, map_bind]
    rcases q with q | _ | (_ | _ | _ | _) | (_ | n | _ | n) <;>
      simp only [wrapH, protocol, bind_map_left, ← ih, mute] <;> (try split) <;>
      simp [ih]

/-- On notice of an offline evaluation the simulator only hashes, and keeps its state. -/
def Quiet (X : Simulator W M Leak) : Prop := ∀ s, ∃ c : Comp Q R (Msg Leak),
  X.step (.inr .offline) s = (·, s) <$> c.subst fun q => Comp.ask (Q := Act W) (R := Act.Ans W) (.hash q)

theorem act_notify (b n n' : Bool) (srv) : act (W := W) ⟨b, n⟩ srv = act ⟨b, n'⟩ srv := by
  funext q s; rcases q with _ | _ | (_ | _ | _ | _ | _ | _) <;> rfl

theorem sim_hashes {a srv β} (c : Comp Q R β) (J) :
    (c.subst fun q => Comp.ask (Q := Act W) (R := Act.Ans W) (.hash q)).sim (act a srv) J =
      (·, J) <$> hon (c.subst fun q => Comp.ask (Q := Q ⊕ Point) (R := SumR R fun _ => O) (.inl q)) := by
  induction c with
  | pure a => rfl
  | sample d k ih => exact congrArg (Comp.sample d) (funext ih)
  | query q k ih =>
    exact congrArg (Comp.query (R := SumR W.M.RE (SumR R fun _ => O)) (.inr (.inl q))) (funext ih)

theorem ideal_muted {ok} (hW : W.M.Pointwise ok) {X : Simulator W M Leak} (hX : Quiet X) (b srv)
    (Z : Env M free len Leak α) : ideal ⟨b, false⟩ srv X Z = ideal ⟨b, true⟩ srv X (muted Z) := by
  have e : Prod.fst <$> (muted Z).sim (step ⟨b, true⟩ srv X) (X.init, {}) = Prod.fst <$> Z.sim
      (fun q (s : Unit × X.σ × State) => (fun o => (o.1.1, o.1.2, o.2)) <$> (wrapH (fun q (u : Unit) =>
        (fun r => (mute q r, u)) <$> call (RG := Call.Ans R Leak) q) q s.1).sim
        (step ⟨b, true⟩ srv X) s.2) ((), X.init, {}) := by
    rw [muted, wrap_eq, sim_map, sim_sim]; simp only [Functor.map_map]
  rw [ideal, ideal, e]
  refine hW.run_eq fun H _ τ E t₀ => close_zero ?_
  erw [run_map', run_map']
  refine Lift.close (Track.run (M := W.M.at H E t₀) (fun s t => s = t.2) (fun _ => False) (by simp) ?_ Z rfl)
    fun _ _ e => e.resolve_left id
  rintro q _ ⟨u, t, J⟩ rfl -
  have same : ∀ q s, Jkx.sim ⟨b, true⟩ srv X q s = Jkx.sim ⟨b, false⟩ srv X q s := fun q s => by
    rw [Jkx.sim, Jkx.sim, act_notify]
  have fin : ∀ {β} (c : W.M.Prog (β × X.σ × State)), Track (M := W.M.at H E t₀) (fun _ => False)
      (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2.2) c ((fun o => (o.1, u, o.2)) <$> c) := fun c => by
    simpa using (Track.refl (M := W.M.at H E t₀) c).map (f := id) (fun _ => id) fun _ _ e => ⟨e ▸ rfl, e ▸ rfl⟩
  rcases q with q | q
  · simp only [wrapH, alone_ask, sim_map, Functor.map_map]
    erw [sim_ask]; simp only [step, same]; exact fin _
  simp only [wrapH, sim_map, Functor.map_map]
  erw [sim_ask]
  rcases q with _ | (_ | x | _ | _) | (_ | _ | _ | _) <;>
    simp only [step, receive, same, mute] <;> (try exact fin _)
  simp only [Bool.false_eq_true, if_false, if_true]
  split_ifs with hi
  · exact Track.pure ⟨rfl, rfl⟩
  · obtain ⟨c, hc⟩ := hX t
    simp only [Jkx.sim, hc, sim_map, sim_hashes, Functor.map_map, bind_map_left, map_bind, pure_bind]
    refine Track.skip _ fun m => ?_
    exact (Track.refl (M := W.M.at H E t₀) (read (srv.1, srv.2, x.1))).map (fun _ => False.elim)
      fun _ _ e => ⟨e ▸ rfl, e ▸ rfl⟩

variable {S : Scheme Q R Leak} {X : Uc.Simulator M W Leak} {v : Bool} {lim : ℕ∞} {tag : Bytes}

/-- Asked about a direct evaluation, the simulator only hashes, and keeps its state. -/
def Inert (X : Uc.Simulator M W Leak) : Prop := ∀ i t n s, ∃ c : Comp Q R (List Leak × Bool),
  X.step (.inr (.permit i t n)) s = (·, s) <$> alone (c.subst (hash (W := W)))

theorem Inert.quiet (h : Inert X) : Quiet (simulator S X v lim tag len) := by
  rintro ⟨p, t, f, n⟩
  obtain ⟨c, hc⟩ := h 0 tag len t
  refine ⟨(fun o => (o.1, [])) <$> c, ?_⟩
  have : (alone (c.subst (hash (W := W))) : W.M.Adv Triple (fun _ => Option O) _).sim relay (f, n) =
      (·, (f, n)) <$> c.subst fun q => Comp.ask (Q := Act W) (R := Act.Ans W) (.hash q) := by
    clear hc
    induction c with
    | pure a => rfl
    | sample d k ih => exact congrArg (Comp.sample d) (funext ih)
    | query q k ih => exact congrArg (Comp.query (R := Act.Ans W) (.hash q)) (funext ih)
  simp only [simulator, react, run, hc, sim_map, this, subst_map, Functor.map_map]

/-- The protocol realises Fig. 3 with the amendment of App. A only, when the leakage of offline
evaluations is not shown. -/
theorem realises_quiet {ok} (hW : W.M.Pointwise ok) (hX : Inert X) (hn : S.nOut = 1)
    (Z : Env M free len Leak Bool) {ε : ℝ≥0∞}
    (hε : ∀ g : Bool × Bool → Bool, ucAdv S X v lim (g <$> under S.reqId tag false Z) ≤ ε) :
    adv ((real S lim (under S.reqId tag false Z)).map Prod.fst)
        (ideal ⟨true, false⟩ (srv tag) (simulator S X v lim tag len) Z) ≤
      ε + Pr (real S lim (under S.reqId tag false Z)) (·.2 = true) := by
  rw [ideal_muted hW hX.quiet, ← under_muted] at *
  exact realises hn _ hε

/-- The simulator of Spec/Uc/Simulator is inert if `permit` asks no logged query. -/
theorem shape_inert {A F : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
    [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F)
    (bytes : O → Bytes) (h : ∀ r t n, Avoids (P.permit r t n) (P.keep ·)) :
    Inert (P.simulator bytes) := by
  have quiet : ∀ {β} {c : Comp Q (fun _ => A) β}, Avoids c (P.keep ·) → ∀ L, P.logged c L = (·, L) <$> c := by
    intro β c hc L
    induction c with
    | pure a => rfl
    | sample d k ih => exact congrArg (Comp.sample d) (funext fun b => ih b (hc.of_sample b))
    | query q k ih =>
      obtain ⟨h₁, h₂⟩ := hc.of_query
      have : ¬ P.keep q := fun e => by simp [e] at h₁
      refine congrArg (Comp.query q) (funext fun a => ?_)
      have e := ih a ((h₂ a).mono (Nat.sub_le ..))
      show P.logged (k a) (if P.keep q ∧ L.get q = none then _ else L) = _
      rw [if_neg fun h => this h.1]; exact e
  rintro i t n ⟨s, L⟩
  rcases hk : s.servers.keys[i]? with _ | _ | k
  · exact ⟨.pure ([], false), by simp [Shape.simulator, Shape.answer, Shape.onRef, Scheme.onKey, hk,
      Shape.logged, Shape.lift]; rfl⟩
  · exact ⟨.pure ([], false), by simp [Shape.simulator, Shape.answer, Shape.onRef, Scheme.onKey, hk,
      Shape.logged, Shape.lift]; rfl⟩
  · refine ⟨Prod.map ([·]) id <$> P.permit (S.ref k.1) t n, ?_⟩
    have := quiet (h (S.ref k.1) t n) L
    simp only [Shape.logged] at this
    simp [Shape.simulator, Shape.answer, Shape.onRef, Scheme.onKey, hk, Shape.logged, Shape.lift, this]

/-! ### Without the amendment of App. A -/

/-- No ticket, no record marked OK, and no sub-session of a server in progress. -/
def Dry (s : State) : Prop :=
  s.tx = 0 ∧ (∀ k x, s.user k ≠ .record x none) ∧ ∀ k, s.sender k ≠ .waiting

/-- In Fig. 3 as printed, until the server gets SndrComplete no message of the adversary makes a user
output a value of the server's function, even after Compromise. In a protocol whose server state
is a key, the adversary that has it does: it answers the user itself. -/
theorem dry_cmd (n : Bool) (srv : Idx) (c : Cmd) {s : State} (h : Dry s) (t) :
    (∀ k, s.rcv srv k srv = none) ∧
      ∀ o ∈ ((act (W := W) ⟨false, n⟩ srv (.cmd c) s).run W.M.step t).support, Dry o.1.2 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun k => ?_, ?_⟩
  · unfold State.rcv; split
    · rename_i x p e; exact if_pos ⟨rfl, h₁, fun e' => h₂ k x (e' ▸ e)⟩
    · rfl
  have upd : ∀ k u, (∀ x, u ≠ .record x none) → ∀ k' x, Function.update s.user k u k' ≠ .record x none :=
    fun k u hu k' x => by
      by_cases e : k' = k
      · simpa [e] using hu x
      · simpa [e] using h₂ k' x
  rcases c with _ | _ | _ | _ | _ | ⟨m, b, i⟩ <;> simp only [act]
  · split_ifs <;> simp [PMF.support_map] <;> exact by intros; subst_vars; exact ⟨h₁, h₂, h₃⟩
  · simp only [pure_def, run_pure, PMF.mem_support_pure_iff, forall_eq, State.evalBy]
    split_ifs; exacts [⟨h₁, upd _ _ (by simp), h₃⟩, ⟨h₁, h₂, h₃⟩]
  · simp only [pure_def, run_pure, PMF.mem_support_pure_iff, forall_eq, State.prefixU]
    split
    · split_ifs; exacts [⟨h₁, h₂, h₃⟩, ⟨h₁, upd _ _ (by simp), h₃⟩, ⟨h₁, upd _ _ (by simp), h₃⟩]
    · exact ⟨h₁, h₂, h₃⟩
  · simpa using ⟨h₁, h₂, h₃⟩
  · simpa [State.prefixS, h₃] using ⟨h₁, h₂, h₃⟩
  · rcases e : s.rcv srv (m, b) i with _ | ⟨x, s'⟩
    · simpa using ⟨h₁, h₂, h₃⟩
    · have : Dry s' := by
        unfold State.rcv at e; split at e
        · split_ifs at e <;> cases e
          exacts [⟨by simp [h₁], h₂, h₃⟩, ⟨h₁, h₂, h₃⟩]
        · cases e
      simp only [run_map, PMF.support_map]
      rintro _ ⟨o, -, rfl⟩
      cases b <;> exact this

end Sylvanite.Final.Uc.Jkx
