import Sylvanite.Proof.Math.Passwords.Aided.Defs
/-! The world between is the ideal world of the simulator with aid. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

/-- As `Bis`, on the coins that can fall; the second program may hash more. -/
inductive Slack {Q : Type} {R : Q → Type} {N : Model Q R} {α β : Type} (Φ : α → β → Prop) : N.Prog α → N.Prog β → Prop
  | pure {a b} : Φ a b → Slack Φ (.pure a) (.pure b)
  | query (q : N.E ⊕ Q) {k : SumR N.RE R q → N.Prog α} {k' : SumR N.RE R q → N.Prog β} :
      (∀ r, Slack Φ (k r) (k' r)) → Slack Φ (.query q k) (.query q k')
  | sample {γ : Type} (p : PMF γ) {k : γ → N.Prog α} {k' : γ → N.Prog β} :
      (∀ r ∈ p.support, Slack Φ (k r) (k' r)) → Slack Φ (.sample p k) (.sample p k')
  | extra (q) {c} {k' : R q → N.Prog β} : (∀ r, Slack Φ c (k' r)) → Slack Φ c (.query (.inr q) k')

namespace Slack
variable {Q : Type} {R : Q → Type} {N : Model Q R} {α β γ δ σ τ : Type} {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c : N.Prog α} {c' : N.Prog β}

theorem bind (h : Slack Φ c c') {f f'} (hf : ∀ a b, Φ a b → Slack Ψ (f a) (f' b)) : Slack Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih
  | extra q _ ih => exact .extra q ih

theorem map (h : Slack Φ c c') {f : α → γ} {f' : β → δ} (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    Slack Ψ (f <$> c) (f' <$> c') := h.bind fun a b e => .pure (hf a b e)

theorem mono {Φ' : α → β → Prop} (h : Slack Φ c c') (hΦ : ∀ a b, Φ a b → Φ' a b) : Slack Φ' c c' := by
  simpa using h.map (f := id) (f' := id) hΦ

theorem of_bis {P : α → Prop} {w n} (h : Bis Φ c c') (s : SP w (fun _ _ => True) P c n) :
    Slack (fun a b => Φ a b ∧ P a) c c' := by
  induction h generalizing n with
  | pure h => exact .pure ⟨h, s⟩
  | query q _ ih => exact .query q fun r => ih r (s.2 r trivial)
  | sample p _ ih => exact .sample p fun r e => ih r (s r e)

theorem bis (h : Bis Φ c c') : Slack Φ c c' := (of_bis h (.of_cost (Cost.zero c))).mono fun _ _ => And.left

theorem sim {Q' : Type} {R' : Q' → Type} {h : ∀ q : Q', σ → N.Prog (R' q × σ)} {h' : ∀ q, τ → N.Prog (R' q × τ)} (I : σ → τ → Prop)
    (step : ∀ q s t, I s t → Slack (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    (c : Comp Q' R' α) {s t} (hs : I s t) : Slack (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (c.sim h s) (c.sim h' t) := by
  induction c generalizing s t with
  | pure a => exact .pure ⟨rfl, hs⟩
  | query q k ih => exact (step q s t hs).bind fun a b e => by rw [e.1]; exact ih _ e.2
  | sample p k ih => exact .sample p fun r _ => ih r hs

theorem lift (h : Slack Φ c c') {k : ∀ q, σ → PMF (SumR N.RE R q × σ)} {F : ∀ q, R q}
    (hk : ∀ q s, k (.inr q) s = PMF.pure (F q, s)) (t : σ) :
    Lift (fun o o' => Φ o.1 o'.1) 0 (c.run k t) (c'.run k t) := by
  induction h generalizing t with
  | pure h => exact Lift.pure (a := (_, t)) (b := (_, t)) h
  | query q _ ih => exact .bind_same _ fun o _ => ih o.1 o.2
  | sample p _ ih => exact .bind_same _ fun o e => ih o e t
  | extra q _ ih => rw [run_query, hk, PMF.pure_bind]; exact ih _ _

theorem run_eq {ok} (p : N.Pointwise ok) {c c' : N.Prog α} (h : Slack Eq c c') : N.run c = N.run c' :=
  p.run_eq fun F _ _ e t => by
    have := Lift.eq_of (u := id) (v := id) (run_lift_of (M := N.at F e t) (h.lift (F := F) fun _ _ => rfl)) fun _ _ => id
    simpa only [PMF.map_id] using this
end Slack

variable {Leak G G' O α β : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H} {W : World Bytes H O}
  {hard} {S : Scheme Bytes H Leak} {X : Simulator M W Leak} {ver : Bool}

theorem midCall_fit (own c s) : SP (fun _ => 0) (fun _ _ => True) (fun o => c.fit o.1) (midCall hard S X ver own c s) 0 := by
  rcases c with _ | n | _ | _
  case rand =>
    exact ((SP.coin (bytes n)).map (T := fun o : Bytes × HS X => o.1.length = n) (fun _ e => length_bytes e) le_rfl).map
      (fun _ => id) le_rfl
  all_goals exact (SP.of_cost (Cost.zero _)).mono fun _ _ => trivial

theorem mid_sp {P : α → Prop} {p : Hon ℕ Tagged ℕ α} (h : Sp {} P p 0) (n s) :
    SP (fun _ => 0) (fun _ _ => True) (fun o => P o.1.1) ((p.sim tally n).sim (midCall hard S X ver false) s) 0 := by
  have a : SP (fun _ => 0) Call.fit (fun o => P o.1 ∧ True) (p.sim tally n) 0 :=
    SP.sim (fun _ => True) (fun q _ _ => (SP.ask (w := fun _ => 0) q).map (fun _ e => ⟨e, trivial⟩) (Nat.zero_le _)) h trivial
  exact (SP.sim (fun _ => True) (fun q s _ => (midCall_fit false q s).mono fun _ e => ⟨e, trivial⟩) a trivial).mono
    fun _ e => e.1.1

variable (Z : Shadow hard S X ver)

theorem idle_done {ρ σ τ γ} {Φ : ρ × σ → τ → Tab ℕ Tagged ℕ → Prop} {T p p'} (l : Lin Φ T p p') {s : σ} (i : Idle s true p) (x : γ) (s') :
    Slack (fun a o => a = x ∧ o.2 = s' ∧ ∃ r, Φ (r, s) o.1 T) (pure x) (p'.sim (hcall hard S Z.Y ver) s') := by
  induction l <;> cases i
  case pure.done => exact .pure ⟨rfl, rfl, _, ‹_›⟩
  case block.block ih h => exact .extra _ fun r => ih r (h r)

theorem idle_job {ρ σ τ} {Φ : ρ × σ → τ → Tab ℕ Tagged ℕ → Prop} {T p p'} (l : Lin Φ T p p') {s : σ} (i : Idle s false p) (j : Job)
    {m s'} (h : Z.Sh T m s') :
    Slack (fun o o' => (Z.view o'.2.2.1).done = j.done o.1 ∧ ∃ T' r, Φ (r, s) o'.1 T' ∧ Z.Sh T' o.2 o'.2)
      (midCall hard S X ver true j.call m) (p'.sim (hcall hard S Z.Y ver) (s'.1, Z.armed j s'.2.1, s'.2.2)) := by
  induction l <;> cases i
  case block.block ih e => exact .extra _ fun r => ih r (e r) h
  case validate.load pk kref k k' l _ e =>
    rw [sim_query, ← bind_pure (midCall ..)]
    refine (Slack.bis (Z.job j pk kref h)).bind ?_
    rintro o ⟨_, u⟩ ⟨rfl, d, y⟩
    refine (idle_done Z (l none) e o u).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, r, z⟩
    exact ⟨d, _, r, z, y⟩

variable {g : Game G RG β} {junk : G} (J : g.Junk junk) {R : g.σ ℕ Tagged ℕ → g.σ ℕ ℕ ℕ → Tab ℕ Tagged ℕ → Prop}
  (st : ∀ q s s' T, R s s' T → Lin (fun o o' T' => o.1 = o'.1 ∧ R o.2 o'.2 T') T (g.step q s) (g.step q s'))
  (tk : ∀ n s s' T, R s s' T → R (g.tick n s) (g.tick n s') T)

def Along (R : g.σ ℕ Tagged ℕ → g.σ ℕ ℕ ℕ → Tab ℕ Tagged ℕ → Prop) (s : g.σ ℕ Tagged ℕ × Mid X)
    (s' : g.σ ℕ ℕ ℕ × HS Z.Y) : Prop := ∃ T, R s.1 s'.1 T ∧ Z.Sh T s.2 s'.2 ∧ J.J s.1

theorem aid_arm (j s) : hybStep hard S Z.Y ver g (.inl (.inl (.inr (.arm j)))) s =
    pure ((), g.tick 0 s.1, s.2.1, Z.armed j s.2.2.1, s.2.2.2) := by
  simp only [hybStep, Uc.sim, Z.arm]; rfl
theorem aid_peek (s) : hybStep hard S Z.Y ver g (.inl (.inl (.inr .peek))) s =
    pure (Z.view s.2.2.1, g.tick 0 s.1, s.2) := by
  simp only [hybStep, Uc.sim, Z.peek]; rfl
theorem aid_idle (n s) : hybStep hard S Z.Y ver g (.inl (.inl (.inr (.idle n)))) s = pure ((), g.tick n s.1, s.2) := by
  simp only [hybStep, Uc.sim, Z.idle]; rfl

include tk in
theorem tick_zero {s s' T} (r : R s s' T) (j : J.J s) : R s (g.tick 0 s') T := J.zero s j ▸ tk 0 _ _ _ r

include st tk
theorem along_job (j : Job) {γ} (f : Job.Done → γ) (f' : j.call.Ans → γ) (e : ∀ a, f (j.done a) = f' a) {s s'}
    (h : Along Z J R s s') : Slack (fun o o' => o.1 = o'.1 ∧ Along Z J R o.2 o'.2)
      ((fun o => (f' o.1, s.1, o.2)) <$> midCall hard S X ver true j.call s.2)
      ((f <$> (do
        Comp.ask (R := Adv.R (aided M Leak) Leak RG) (.inl (.inl (.inr (.arm j))))
        discard (Comp.ask (R := Adv.R (aided M Leak) Leak RG) (.inr (.inl junk)))
        (fun p : Peek Leak => p.done) <$> Comp.ask (R := Adv.R (aided M Leak) Leak RG) (.inl (.inl (.inr .peek))))).sim
        (hybStep hard S Z.Y ver g) s') := by
  obtain ⟨T, r, y, i⟩ := h
  have d : ∀ {γ} (x : Adv (aided M Leak) Leak G RG γ), discard x = (fun _ => ()) <$> x := fun _ => rfl
  simp only [d, sim_map, sim_bind, sim_ask, bind_map_left]
  erw [aid_arm, pure_bind, funext (aid_peek Z)]
  simp only [hybStep, map_pure, bind_pure_comp, Functor.map_map]
  refine (idle_job Z (st junk _ _ _ (tick_zero J tk r i)) (J.idle _ i) j y).map ?_
  rintro o o' ⟨d, T', a, ⟨-, r'⟩, y'⟩
  exact ⟨by rw [← e, ← d], T', tick_zero J tk r' i, y', i⟩

theorem along_act (a : Act G ℕ Tagged ℕ ⊕ ℕ) (s s') (h : Along Z J R s s') :
    Slack (fun o o' => o.1 = o'.1 ∧ Along Z J R o.2 o'.2) (midAct hard S X ver g a s)
      ((Act.aid hard junk a).sim (hybStep hard S Z.Y ver g) s') := by
  rcases a with (q | (b | n | ⟨c, a, y⟩ | (_ | i | ⟨i, t, r⟩ | ⟨pk, r⟩ | ⟨k, t, x⟩ | ⟨u, r⟩)) | ⟨pk, r⟩) | n
  case block => exact along_job Z J st tk (.hash b) _ id (fun _ => rfl) h
  case validate => exact along_job Z J st tk (.load pk r) _ id (fun _ => rfl) h
  case blind =>
    have := along_job Z J st tk (.start k t x)
      (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Option.map fun o => (o.1, o.2, true))))
      (Option.map fun o => (o.1, o.2.1, true)) (fun a => by cases a <;> rfl) h
    simp only [Job.call, midAct, midCall, Functor.map_map, Option.map_map] at this ⊢
    exact this
  case rand => exact .sample _ fun _ _ => .pure ⟨rfl, h⟩
  case hard | gen | corrupt | evaluate => exact .pure ⟨rfl, h⟩
  all_goals obtain ⟨T, r', y, i⟩ := h
  case game =>
    simp only [Act.aid, midAct, sim_map, sim_bind, sim_ask]
    erw [aid_peek, pure_bind, funext (aid_peek Z)]
    simp only [hybStep, map_pure, bind_pure_comp, Functor.map_map]
    refine (Slack.of_bis (Z.game 0 (st q _ _ _ (tick_zero J tk r' i)) y) (mid_sp (J.step q _ i) 0 _)).map ?_
    rintro o o' ⟨⟨T', ⟨a, b⟩, c, d⟩, e⟩
    exact ⟨Prod.ext a (by dsimp only; omega), T', tick_zero J tk b e, c, e⟩
  case finalize =>
    simp only [Act.aid, midAct, sim_ask, hybStep]
    exact (Slack.bis (Z.fin u r y)).map fun _ _ e => ⟨e.1, T, tk 1 _ _ _ r', e.2, J.tick _ _ i⟩
  case again =>
    simp only [Act.aid, midAct, sim_map, sim_ask]
    erw [aid_peek]
    exact .pure ⟨(Z.log y).2.symm, T, tick_zero J tk r' i, y, i⟩
  case inr =>
    simp only [Act.aid, midAct, sim_ask]
    erw [aid_idle]
    exact .pure ⟨trivial, T, tk n _ _ _ r', y, J.tick _ _ i⟩

omit st tk in
theorem mid_eq_aided : AidGoal := by
  intro Leak O G G' α β RG RG' M W hard S X ver Z C soft fee g f junk ok p l ⟨J⟩ A
  obtain ⟨R, ini, st, tk, ju⟩ := l ℕ Tagged ℕ
  rw [hybrid, hybProg, Cast.helped]
  simp only [sim_map, map_bind, Functor.map_map]
  have e : ∀ {γ δ} (c : W.M.Prog γ) (B : Adv (aided M Leak) Leak G RG α) (k : γ → _) (u : _ → δ),
      W.M.run (c >>= fun s => u <$> B.prune.sim (hybStep hard S Z.Y ver g) (k s)) =
      W.M.run (c >>= fun s => u <$> B.sim (hybStep hard S Z.Y ver g) (k s)) := fun c B k u => by
    simp only [Model.run, run_map, run_bind, Comp.run_sim_prune]
  rw [e, Cast.mid]
  refine Slack.run_eq p ?_
  have u : ∀ {γ} (c : Hon ℕ Tagged ℕ γ) n m, c.sim (midCall hard S X ver false) m =
      (fun o => (o.1.1, o.2)) <$> (c.sim tally n).sim (midCall hard S X ver false) m := fun c n m => by
    induction c generalizing m n with
    | pure a => rfl
    | query q k ih =>
      simp only [sim_query, tally, sim_bind, sim_ask, map_bind, bind_map_left]
      exact congrArg _ (funext fun o => ih _ _ _)
    | sample p k ih => exact congrArg (Comp.sample p) (funext fun r => ih r _ _)
  rw [u _ 0, bind_map_left]
  refine (Slack.of_bis (Z.game 0 ini Z.init) (mid_sp J.init 0 _)).bind ?_
  rintro o o' ⟨⟨T, r, y, -⟩, i⟩
  simp only [sim_map, sim_sim, Functor.map_map]
  refine (Slack.sim (fun (s : C.ω ℕ Tagged ℕ × g.σ ℕ Tagged ℕ × Mid X) (s' : C.ω ℕ Tagged ℕ × g.σ ℕ ℕ ℕ × HS Z.Y) =>
    s.1 = s'.1 ∧ Along Z J R s.2 s'.2) ?_ A ⟨rfl, T, r, y, i⟩).map ?_
  · rintro ((e | q) | q | q) ⟨w, s⟩ ⟨_, s'⟩ ⟨rfl, h⟩
    case inr.inl =>
      simp only [sim_subst]
      exact (Slack.sim _ (along_act Z J st tk) _ h).map fun _ _ x =>
        ⟨congrArg Prod.fst x.1, congrArg Prod.snd x.1, x.2⟩
    all_goals obtain ⟨T, r, y, i⟩ := h
    · simp only [sim_map, sim_ask, hybStep, Functor.map_map]
      exact (Slack.bis (Z.op e y)).map fun _ _ x => ⟨x.1, rfl, T, tk _ _ _ _ r, x.2, J.tick _ _ i⟩
    · simp only [sim_map, sim_ask, hybStep, Functor.map_map]
      exact (Slack.bis (Z.hash q y)).map fun _ _ x => ⟨x.1, rfl, T, tk _ _ _ _ r, x.2, J.tick _ _ i⟩
    · simp only [sim_map, sim_ask]
      erw [aid_peek]
      exact .pure ⟨(Z.log y).1.symm, rfl, T, tick_zero J tk r i, y, i⟩
  · rintro a b ⟨x, -, T, r, -⟩
    rw [x]; exact ju _ _ _ _ r

end Sylvanite.Pw
