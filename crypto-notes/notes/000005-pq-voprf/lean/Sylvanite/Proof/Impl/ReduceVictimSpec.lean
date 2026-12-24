import Sylvanite.Proof.Impl.ReduceTidySuite
/-! The typed password reduction against the handler that victim.rs implements. -/
open ENNReal Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Victim
open Final Cost Scheme Model Privacy Bridge
open Sylvanite.Comp hiding pure

section
variable {Q α β : Type} {R : Q → Type} {H : Bytes → Block}
  {ι : ∀ q : Bytes ⊕ Q, Comp Bytes (RB Bytes Block) (SumR (RB Bytes Block) R q)}
  {ext : (Bytes → Block) → ∀ q, R q}
  {n : ∀ q : Bytes ⊕ Q, Comp (Bytes ⊕ Q) (SumR (RB Bytes Block) R) (SumR (RB Bytes Block) R q)} {w : Bytes ⊕ Q → ℕ}

/-- The typed program as the forger sees it. -/
noncomputable def seen (H : Bytes → Block)
    (ι : ∀ q : Bytes ⊕ Q, Comp Bytes (RB Bytes Block) (SumR (RB Bytes Block) R q)) (ext : (Bytes → Block) → ∀ q, R q)
    (n : ∀ q : Bytes ⊕ Q, Comp (Bytes ⊕ Q) (SumR (RB Bytes Block) R) (SumR (RB Bytes Block) R q))
    (c : (Rom.via ι).Adv Srv (Srv.Ans ℕ) α) : Cost.Seen Srv (Srv.Ans ℕ) α :=
  fixT two H ι ext (rewrite n c)

theorem seen_bind (c) (k : α → (Rom.via ι).Adv Srv (Srv.Ans ℕ) β) :
    seen H ι ext n (c >>= k) = seen H ι ext n c >>= fun a => seen H ι ext n (k a) :=
  (congrArg _ (subst_bind ..)).trans (subst_bind ..)
theorem seen_map (f : α → β) (c) : seen H ι ext n (f <$> c) = f <$> seen H ι ext n c := seen_bind ..

/-- The calls of weight 0 are typed, and `n` leaves them and all strings alone. -/
structure Typed (ι : ∀ q : Bytes ⊕ Q, Comp Bytes (RB Bytes Block) (SumR (RB Bytes Block) R q))
    (ext : (Bytes → Block) → ∀ q, R q)
    (n : ∀ q : Bytes ⊕ Q, Comp (Bytes ⊕ Q) (SumR (RB Bytes Block) R) (SumR (RB Bytes Block) R q)) (w : Bytes ⊕ Q → ℕ) :
    Prop where
  val : ∀ H q, (ι (.inr q)).eval H = PMF.pure (ext H q)
  str : ∀ b, w (.inl b) ≠ 0 ∧ n (.inl b) = Comp.ask (R := SumR (RB Bytes Block) R) (.inl b)
  typed : ∀ q, w (.inr q) = 0 → n (.inr q) = Comp.ask (R := SumR (RB Bytes Block) R) (.inr q)

theorem seen_hon (t : Typed ι ext n w) {c : Comp (Bytes ⊕ Q) (SumR (RB Bytes Block) R) α} (h : c.Cost w 0) :
    Eqv (seen H ι ext n (alone (hon c))) (coin ((c.subst ι).eval H)) := by
  induction c with
  | pure a => exact (Eqv.coin_pure a).symm
  | sample p k ih =>
    refine Eqv.coin_iff.2 fun τ g s => ?_
    exact (congrArg p.bind (funext fun b => Eqv.coin_iff.1 (ih b (h.of_sample b)) τ g s)).trans
      (PMF.map_bind ..).symm
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    rcases q with b | q
    · exact absurd (Nat.le_zero.1 h1) (t.str b).1
    rw [subst_query, eval_bind, t.val, PMF.pure_bind]
    refine Eqv.trans (c' := seen H ι ext n (alone (hon (n (.inr q)))) >>= fun a =>
      seen H ι ext n (alone (hon (k a)))) ?_ ?_
    · rw [t.typed q (Nat.le_zero.1 h1), ← seen_bind]; exact .refl _
    · rw [t.typed q (Nat.le_zero.1 h1)]
      have : seen H ι ext n (alone (hon (Comp.ask (.inr q)))) = pure (ext H q) := by
        show fixT two H ι ext (alone (hon (n (.inr q))) >>= pure) = _
        rw [t.typed q (Nat.le_zero.1 h1)]; rfl
      rw [this]; exact ih _ (by simpa using h2 _)

variable {S : Scheme (Bytes ⊕ Q) (SumR (RB Bytes Block) R) ℕ} {X : S.ClientSim}

theorem client_lower (x q s) :
    (X.mute.pwClient x q s).subst ι = (X.lower ι).mute.pwClient x q s := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;> simp only [pwClient, clients]
  · exact subst_bind ..
  · by_cases c : r ∉ s.valid.map Prod.fst
    · exact (congrArg _ (if_pos c)).trans (Eq.symm (if_pos c))
    · exact (congrArg _ (if_neg c)).trans ((subst_bind ..).trans (Eq.symm (if_neg c)))
  · rcases e : s.keys[k]? with _ | _ | ck <;> erw [e]
    exacts [rfl, rfl, subst_bind ..]
  · rcases e : s.sessions[j]? with _ | _ | ⟨a, st⟩ <;> erw [e]
    · rfl
    · rfl
    · simp only [top_le_iff, ENat.coe_ne_top, if_false, subst_map, subst_bind, ClientSim.mute]; rfl

structure Quiet (X : S.ClientSim) (w : Bytes ⊕ Q → ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).Cost w 0
  stored : ∀ sh r, (S.stored sh r).Cost w 0
  start : ∀ k t l, (X.start k t l).Cost w 0
  finish : ∀ st r, (X.finish st r).Cost w 0

theorem Quiet.client (h : Quiet X w) (x q s) : (X.mute.pwClient x q s).Cost w 0 := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;> simp only [pwClient, clients]
  · exact (h.validate ..).bind (m := 0) fun _ => .pure ..
  · split_ifs; exacts [(h.stored ..).bind (m := 0) fun _ => .pure .., .pure ..]
  · split; exacts [(h.start ..).bind (m := 0) fun _ => .pure .., .pure ..]
  · refine Comp.Cost.map ?_ _
    split
    · split_ifs; exacts [.pure .., ((h.finish ..).map _).bind (m := 0) fun _ => .pure ..]
    · exact .pure ..

/-- The handlers' states agree on the password and the clients. -/
def Same (s : X.mute.Victim) (s' : Spec (X.lower ι)) : Prop := s'.1 = s.pw.map Prod.fst ∧ s'.2 = s.clients

theorem seen_call (good) (q : Srv) {γ δ : Type} {f : q.Ans ℕ → γ} {f' : q.Ans ℕ → δ} {Ψ : γ → δ → Prop}
    (e : ∀ r, Ψ (f r) (f' r)) : Sim good Ψ 0 (seen H ι ext n (f <$> call (RG := Srv.Ans ℕ) q))
      (liftR (f' <$> Comp.ask (R := Srv.Ans ℕ) q)) := by
  rw [seen_map, liftR, subst_map]
  exact Sim.map ((Sim.refl good (Comp.ask (R := SumR (fun _ => Block) (Srv.Ans ℕ)) (Sum.inr q))).mono
    (by rintro a _ rfl; exact e a) le_rfl)

/-- A call of the adversary after `drawn`. -/
noncomputable def drawnCall (H : Bytes → Block) : ∀ q : Pw, Spec (X.lower ι) →
    Cost.Seen Srv (Srv.Ans ℕ) (q.Ans ℕ × Spec (X.lower ι))
  | .enrol D, s => coin D >>= fun x => pure ((), s.1.or (some x), s.2)
  | q, s => liftR (mute H (.pw q) s)

theorem call_mute (t : Typed ι ext n w) (h : Quiet X w) (good) (q : Pw) {s} {s' : Spec (X.lower ι)}
    (e : Same s s') :
    Sim good (fun o o' => o.1 = o'.1 ∧ Same o.2 o'.2) 0 (seen H ι ext n (blankVictim X q s))
      (drawnCall H q s') := by
  obtain ⟨pw, bk, st, cl⟩ := s
  obtain ⟨a, b⟩ := s'
  obtain rfl : a = pw.map Prod.fst := e.1
  obtain rfl : cl = b := e.2.symm
  cases q with
  | enrol D =>
    cases pw
    · exact Sim.bind0 (c := coin D) (Sim.refl _ _) (by rintro a _ rfl; exact Sim.pure ⟨rfl, rfl, rfl⟩)
    · exact Sim.right (Eqv.coin_iff.1 (.refl _)) fun _ _ => Sim.pure ⟨rfl, rfl, rfl⟩
  | srv q =>
    simp only [blankVictim, victim, noted, Functor.map_map, mute, drawnCall]
    exact seen_call _ q fun _ => ⟨rfl, rfl, rfl⟩
  | steal i x =>
    cases pw
    · exact Sim.pure ⟨rfl, rfl, rfl⟩
    · exact seen_call _ _ fun _ => ⟨rfl, rfl, rfl⟩
  | watch i x =>
    cases pw
    · exact Sim.pure ⟨rfl, rfl, rfl⟩
    · simp only [blankVictim, victim, noted, Functor.map_map, mute, Option.elim, Option.map, drawnCall]
      exact seen_call _ _ fun _ => ⟨rfl, rfl, rfl⟩
  | start i x =>
    cases pw
    · exact Sim.pure ⟨rfl, rfl, rfl⟩
    · simp only [blankVictim, victim, noted, Functor.map_map, mute, Option.elim, Option.map, drawnCall]
      exact seen_call _ _ fun _ => ⟨rfl, rfl, rfl⟩
  | cli q =>
    simp only [blankVictim, mute, drawnCall]
    rw [seen_map, liftR, subst_map]
    refine Sim.map (Sim.congr (seen_hon t (h.client _ _ _)) (.refl _) ?_)
    rw [client_lower, show (pw.map Prod.fst).elim 0 List.length = pw.elim 0 (·.1.length) by
      cases pw <;> rfl]
    exact (Sim.refl _ _).mono (by rintro a _ rfl; exact ⟨rfl, rfl, rfl⟩) le_rfl

/-- **The typed reduction against the handler `muteAll`.** -/
theorem typed_mute (t : Typed ι ext n w) (h : Quiet X w) (good) (g p) (A : Rom.Adv Pw (Pw.Ans ℕ) Bytes) :
    Sim good (fun _ _ => True) 0 (fixT two H ι ext (rewrite n (pwPrf X g p (typedAdv ι A))))
      ((drawn (timedOf A)).sim (muteAll (X := X.lower ι) H) (none, {})) := by
  show Sim _ _ _ (seen H ι ext n (_ <$> _)) _
  rw [seen_map, wrap_eq, typedAdv, upA, sim_subst, seen, rewrite, subst_sim, fixT, subst_sim, drawn,
    timedOf, subst_subst, sim_subst]
  refine Sim.map_left ((Sim.sim (fun _ => Same (ι := ι) (X := X)) (fun _ _ _ _ _ h => h) (w := fun _ => 0) (ε := 0) ?_
    (Comp.Cost.zero A) (Comp.Cost.zero A) (Comp.Cost.zero A) ⟨rfl, rfl⟩).mono (fun _ _ _ => trivial) (by simp))
  rintro ((z | b) | q) - s s' - e
  · exact z.elim
  · refine Sim.mono (ε := 0) ?_ (fun _ _ h => h) zero_le
    have : seen H ι ext n (alone (hon (Comp.ask (.inl b)))) = str two H b := by
      show fixT two H ι ext (alone (hon (n (.inl b))) >>= pure) = _
      rw [(t.str b).2]; exact bind_pure (str two H b)
    refine Sim.congr (d := seen H ι ext n ((·, s) <$> alone (hon (Comp.ask (.inl b)))))
      (d' := (·, s') <$> str two H b) (fun _ _ _ => rfl) (fun _ _ _ => congrArg (Comp.run _ · _) (bind_pure _)) ?_
    rw [seen_map, this]
    exact Sim.map ((Sim.refl _ _).mono (fun _ _ x => ⟨x, e⟩) le_rfl)
  · refine Sim.mono (ε := 0) ?_ (fun _ _ h => h) zero_le
    refine Sim.congr (fun _ _ _ => congrArg (Comp.run _ · _) ?_) (fun _ _ _ => congrArg (Comp.run _ · _) ?_)
      (call_mute (H := H) t h good q e)
    · exact congrArg (seen H ι ext n) (sim_ask (wrapH (blankVictim X)) (.inr q) s)
    · cases q
      case enrol D => rfl
      all_goals exact sim_ask (muteAll H) (.inr (.pw _)) s'
end

section
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} (K : ClientCode cx S L X E ε)

theorem near_blend (H F) : Near H (blend pub H F) := fun b h h' => by simp [blend, pub, h, h']

theorem blend_pub (H F) : blend pub H F = blend notCoins (blend pub H F) F := by
  funext b; by_cases h : notCoins b <;> simp [blend, pub, h]

theorem closed (hs : ∀ O sh r, Every O (S.stored sh r) fun o => ∀ ck ∈ o.2, S.cref ck = r) : Closed K where
  validate H F := (K.near H _ (near_blend H F)).2.2.1
  stored' H F := (K.near H _ (near_blend H F)).2.2.2.1
  start H F := (K.near H _ (near_blend H F)).2.2.2.2
  att H F := (K.near H _ (near_blend H F)).1
  ver H F := (K.near H _ (near_blend H F)).2.1
  stored O sh r := WP.spec_mono (K.stored O sh r) fun _ ⟨o, e, x⟩ =>
    ⟨o, e, x, hs O _ _ (0, o) (by rw [e]; simp)⟩
  blind H key ck info tw h a b :=
    have ⟨p, c, d⟩ := K.blind H key ck info tw h a b
    ⟨p, c, fun F => blend_pub H F ▸ d _ F (near_blend H F)⟩
  pick := have ⟨p, c, d⟩ := K.pick
    ⟨p, c, fun H F => blend_pub H F ▸ d _ F⟩
end

end Sylvanite.Impl.Victim

namespace Sylvanite.Final.Setting
open Impl Impl.Victim Cost Scheme Model
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- Strings and typed calls of H2. -/
def wLoud : TQ C N → ℕ
  | .inl _ => 1
  | q => if isH2 q then 1 else 0

theorem under_loud : Under (C := C) (N := N) wLoud 0 1 := by
  rintro ((( _ | _ | _ | _ | _ | _) | _) | _) <;> exact le_rfl

theorem typed_loud : Typed T.β.lower T.typedOf (asString T.W) wLoud where
  val H q := T.eval_lower H (.inr q)
  str _ := ⟨nofun, rfl⟩
  typed := by rintro ((( _ | _ | _ | _ | _ | _) | _) | _) e <;> first | rfl | cases e

theorem quiet_loud : Quiet T.sim wLoud where
  validate pk r := by simpa using T.w_validate under_loud pk r
  stored sh r := (under_loud.up ((w_loadShort sh).map _)).map _
  start k t l := by simpa using T.w_start under_loud k t l
  finish := T.w_finish under_loud

theorem stored_ref (O sh r) : Every O (T.strS.stored sh r) fun o => ∀ ck ∈ o.2, T.strS.cref ck = r :=
  every_lower (.map (.of_all fun o ck e => by
    have : r = kref C ck.kid := by simpa using (Option.mem_filter_iff.1 e).2
    exact this.symm))

theorem victim_closed {cx ε} (K : ClientCode cx T.strS T.strL T.strX T.strE ε) : Closed K :=
  Victim.closed K T.stored_ref

/-- `Victim.typed_mute` for Sylvanite. -/
theorem typed_mute (H good g p) (A : Rom.Adv Pw (Pw.Ans ℕ) Bytes) :
    Sim good (fun _ _ => True) 0
      (fixT two H T.β.lower T.typedOf (rewrite (asString T.W) (pwPrf T.sim g p (typedAdv T.β.lower A))))
      ((drawn (timedOf A)).sim (muteAll (X := T.strX) H) (none, {})) :=
  Victim.typed_mute T.typed_loud T.quiet_loud good g p A

end Sylvanite.Final.Setting
