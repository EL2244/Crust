import Seed.Proof.EpochRealSteadyHost
/-! # The two simulated games, call by call -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World.Drift
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go Seed.Go.Drift
open Session.Real (XCall xAnswer Steady Grows Off)
variable {w : World} (c : Phase.Real.Code w.keys.keys w.Dg) (y : w.Seeds) (x : w.Fixed) (z : (sim x).Draws w.Lb)
  (g : Option (w.Run → w.U → w.Y)) {β : Type}

abbrev Hashed (w : World) := Finset (Phase.Real.In w.keys.keys w.Dg)
abbrev dn (T : Tails w.R) (u : w.KeysCall) (L : Hashed w) := KeysOpen.downAt w.Lb w.kem x.1 c x.2 T u L
/-- A call on digests gives one call to the simulated phase at most, which does not depend on the tails. -/
theorem dn_shape (u : w.KeysCall) (L : Hashed w) : (∃ a, ∀ T, dn c x T u L = .ret a) ∨ ∃ (v : (sim x).keys.Call)
    (k : Option v.Reply → Option (u.Reply w.Sd w.Cn) × Hashed w),
    (∀ T, dn c x T u L = .ask (.keys T v) fun r => .ret (k r)) ∧ ∀ j, v = .corrupt j → u = .act (.corrupt j) := by
  have mk : ∀ {u : w.KeysCall} (v : (sim x).keys.Call) {k : Option v.Reply → Option (u.Reply w.Sd w.Cn) × Hashed w}
      {q : Tails w.R → (sim x).Adversary w.Lb _}, (q 0 = .ask (.keys 0 v) fun r => .ret (k r)) →
      (∀ T, q T = .ask (.keys T v) fun r => .ret (k r)) → (∀ j, v = .corrupt j → u = .act (.corrupt j)) →
      ∃ (v : (sim x).keys.Call) (k : Option v.Reply → Option (u.Reply w.Sd w.Cn) × Hashed w),
        (∀ T, q T = .ask (.keys T v) fun r => .ret (k r)) ∧ ∀ j, v = .corrupt j → u = .act (.corrupt j) :=
    fun v k _ _ a b => ⟨v, k, a, b⟩
  rcases u with (j | j | ⟨j, a⟩ | t) | (⟨r, i, s⟩ | a | a | ⟨n, i⟩ | _) | a | ⟨δ, b, i, j, κ⟩ | ⟨δ, b, i, d⟩
  · exact .inr (mk (.corrupt j) rfl (fun _ => rfl) fun _ e => by cases e; rfl)
  · exact .inr (mk (.erase j) rfl (fun _ => rfl) nofun)
  · exact .inr (mk (.round j _) rfl (fun _ => rfl) nofun)
  · exact .inr (mk (.fix t) rfl (fun _ => rfl) nofun)
  · exact .inr (mk (.coins r i s) rfl (fun _ => rfl) nofun)
  · exact .inl ⟨_, fun _ => rfl⟩
  · exact .inl ⟨_, fun _ => rfl⟩
  · exact .inr (mk (.coins (n, fun _ => none) i _) rfl (fun _ => rfl) nofun)
  · exact .inl ⟨_, fun _ => rfl⟩
  · exact .inl ⟨_, fun _ => rfl⟩
  · simp only [dn, KeysOpen.downAt, Phase.Real.handle]
    cases Phase.Real.pick x.2.1 L Phase.Real.In.run δ with
    | some r => exact .inr (mk (.hashStream r b i j κ) rfl (fun _ => rfl) nofun)
    | none => exact .inl ⟨_, fun _ => rfl⟩
  · simp only [dn, KeysOpen.downAt, Phase.Real.handle]
    cases Phase.Real.upWeigh x.2.1 c L δ d with
    | some r => exact .inr (mk (.hashWeigh r.1 b i r.2) rfl (fun _ => rfl) nofun)
    | none => exact .inl ⟨_, fun _ => rfl⟩
theorem nd_dn (T u L) : NoDraw (dn c x T u L) := by
  rcases dn_shape c x u L with ⟨a, e⟩ | ⟨v, k, e, -⟩ <;> rw [e]
  exacts [trivial, fun _ => trivial]

/-- The session and the simulated phase behind the calls of middle. -/
def two : (u : w.SeedCall ⊕ (sim x).Call w.Lb) → (sim x).State w.Lb × List w.SeedCall →
    Two (XCall.Reply w.Y w.Ss) Frame.Call.Reply u × (sim x).State w.Lb × List w.SeedCall
  | .inl u, s => (relay g u (ans y s.2 u), s.1, u :: s.2)
  | .inr u, s => ((Frame.host false z u s.1).1, (Frame.host false z u s.1).2, s.2)
theorem ev_onSim (q : (sim x).Adversary w.Lb β) (σ xs) : ev (two y x z g) (onSim x q) (σ, xs) =
    ((ev (Frame.host false z) q σ).1, (ev (Frame.host false z) q σ).2, xs) := by
  induction q generalizing σ with
  | ret a => rfl
  | draw p k ih => exact ih _ _
  | ask u k ih => exact ih _ _
abbrev StB := (Option (w.Run × Tails w.R) × Hashed w) × (sim x).State w.Lb × List w.SeedCall
def hB : (u : w.Inner) → StB x → u.Reply × StB x := join (two y x z g) (middle c x y.1)
theorem nd_middle (ψ u s) : NoDraw (middle c x ψ u s) := by
  have via : ∀ {β} {q : (sim x).Adversary w.Lb β}, NoDraw q → NoDraw (onSim x q) := fun a => nd_via a fun _ => nd_call _
  rcases u with u | ⟨r, u, a⟩ | u | u | _ | _
  · exact nd_map _ (nd_call _)
  · refine nd_bind (nd_mapM (fun v => nd_map _ (nd_map _ ?_)) _) fun _ => nd_bind (via (nd_call _)) fun _ => trivial
    split_ifs <;> exact nd_call _
  · rcases s with ⟨_ | ⟨r, T⟩, L⟩
    · trivial
    · refine nd_bind ?_ fun T => nd_map _ (via (nd_dn c x T u L))
      rcases u with (_ | _ | _ | _) | _ | _ | _ | _ <;> first | exact nd_map _ (nd_call _) | trivial
  · exact nd_map _ (via (nd_call _))
  all_goals trivial

/-- The hosts inside down and toOpenBy. -/
def downH : (u : KeysOpen.Call w.Lb w.keys w.Dg) → Option (Tails w.R) × Hashed w →
    (sim x).Adversary w.Lb (u.Reply w.Sd w.Cn × Option (Tails w.R) × Hashed w)
  | .begin θ v, s => (fun _ => ((), s.1 <|> some θ.2.1, s.2)) <$> call (Frame.Call.begin θ.1 θ.2.2 v)
  | .play u, s => match s.1 with
    | some T => (fun a => (a.1, s.1, a.2)) <$> dn c x T u s.2
    | none => pure (none, s)
  | .seal u, s => (·, s) <$> call (Frame.Call.seal u)
def openH : (u : w.Inner) → List w.SeedCall →
    KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb (u.Reply × List w.SeedCall)
  | .seed u, xs => pure (relay g u (ans y xs u), u :: xs)
  | .begin r v _, xs => (·, xs) <$> call (KeysOpen.Call.begin (left r (phaseKeys y.1) y.2 xs) v)
  | .keys u, xs => (·, xs) <$> call (KeysOpen.Call.play u)
  | .seal u, xs => (·, xs) <$> call (KeysOpen.Call.seal u)
  | .sign π m e, xs => pure (w.key.sign (w.key.keygen (y.1 π)).2 m e, xs)
  | .secret π, xs => pure (y.1 π, xs)
theorem nd_downH (u s) : NoDraw (downH c x u s) := by
  rcases u with _ | u | _
  · exact nd_map _ (nd_call _)
  · rcases s with ⟨_ | T, L⟩
    exacts [trivial, nd_map _ (nd_dn c x T u L)]
  · exact nd_map _ (nd_call _)
theorem nd_openH (u xs) : NoDraw (openH y g u xs) := by cases u <;> first | exact nd_map _ (nd_call _) | trivial
abbrev StA := List w.SeedCall × (Option (Tails w.R) × Hashed w) × (sim x).State w.Lb
def hA : (u : w.Inner) → StA x → u.Reply × StA x := join (join (Frame.host false z) (downH c x)) (openH y g)

variable {c y x z g} {r : w.Run} {T T' : Tails w.R} {L : Hashed w} {σ : (sim x).State w.Lb} {xs xs' : List w.SeedCall}
variable (y xs r T) in
/-- The tails that middle holds for the call u, and the session's calls after it. -/
def point : w.KeysCall → Tails w.R × List w.SeedCall
  | .act (.corrupt j) => (if (st y xs).record r ≠ none ∧ j ∈ (fr y).exposedIn (st y xs).book.exposedTail r then
      Function.update T j (trueAt y xs r j) else T, onGame (.tailPoint r j) :: xs)
  | _ => (T, xs)
theorem ev_point (u) :
    ev (two y x z g) (pointAt r x T u) (σ, xs) = ((point y r T xs u).1, σ, (point y r T xs u).2) := by
  rcases u with (j | _ | _ | _) | _ | _ | _ | _ <;> try rfl
  refine Prod.ext ?_ rfl
  change (((ans y xs (onGame (.tailPoint r j)) : Option (Option _)).join.map _).getD T) = ite _ _ _
  rw [ans_point, trueAt]
  cases (st y xs).record r with
  | none => simp
  | some D => by_cases a : j ∈ (fr y).exposedIn (st y xs).book.exposedTail r <;> simp [a]
theorem eqv_point (u) : Eqv y xs (point y r T xs u).2 := by
  rcases u with (j | _ | _ | _) | _ | _ | _ | _ <;> first | exact eqv_idle (st_point j) | exact ⟨rfl, rfl⟩
theorem hB_keys (u) : hB c y x z g (.keys u) ((some (r, T), L), σ, xs) =
    let a := point y r T xs u; let b := ev (Frame.host false z) (dn c x a.1 u L) σ
    (b.1.1, (some (r, a.1), b.1.2), b.2, a.2) := by
  simp only [hB, join, middle, ev_bind, ev_map, ev_point, ev_onSim]
theorem hA_keys (u) : hA c y x z g (.keys u) (xs, (some T, L), σ) =
    let b := ev (Frame.host false z) (dn c x T u L) σ
    (b.1.1, xs, (some T, b.1.2), b.2) := by
  simp only [hA, join, openH, ev_map, ev_call, downH]
theorem hB_begin {u a s} (h1 : (r, w.row u) ∈ (st y xs).book.tailTests)
    (h2 : ∀ v ≠ u, (r, w.row v) ∈ (st y xs).book.tails) : ∃ T xs', Eqv y xs xs' ∧ T 0 = trueAt y xs r 0 ∧
      hB c y x z g (.begin r u a) (s, σ, xs) = ((), (s.1 <|> some (r, T), s.2),
        Frame.begin σ (parties r \ Session.dom (p := w.p) r.1 r.2) a u, xs') := by
  have := ev_mapM (h := two y x z g) (g := fun v => (v, ·) <$> tailAt r x u v)
    (v := fun v => (v, fun i => trueAt y xs r 0 (v, i))) (I := fun t => t.1 = σ ∧ Eqv y xs t.2) (fun v t ⟨a1, a2⟩ => by
      have e := a2.1
      simp only [tailAt, ev_map]
      split_ifs with b
      · subst b
        have s1 : st y (onGame (.testTail r (w.row v)) :: t.2) = st y t.2 := by
          rw [st_test, Session.Real.test_again (e ▸ h1)]
        refine ⟨congrArg (v, ·) ?_, a1, e.trans s1.symm, a2.2⟩
        change ((ans y t.2 (onGame (.testTail r (w.row v))) : Option (Option _)).join.map _).getD 0 = _
        rw [ans_test, s1, ← e, trueAt]
        cases (st y xs).record r with
        | none => rfl
        | some D => simp only [Option.bind_some, if_pos h1]; rfl
      · have s1 : st y (onGame (.tail r (w.row v)) :: t.2) = st y t.2 := by
          rw [st_tail, Session.Real.tail_again (e ▸ h2 v b)]
        refine ⟨congrArg (v, ·) ?_, a1, e.trans s1.symm, a2.2⟩
        change ((ans y t.2 (onGame (.tail r (w.row v))) : Option (Option _)).join.map _).getD 0 = _
        rw [ans_tail, s1, ← e, trueAt]
        cases (st y xs).record r with
        | none => rfl
        | some D => simp only [Option.bind_some, if_pos (h2 v b)]; rfl) univ.toList (s := (σ, xs)) ⟨rfl, rfl, rfl⟩
  simp only [hB, join, middle, ev_bind, ev_pure]
  generalize ev (two y x z g) (List.mapM _ _) (σ, xs) = o at this ⊢
  obtain ⟨l, σ', xs'⟩ := o
  obtain ⟨rfl, rfl, e⟩ := this
  refine ⟨_, xs', e, funext fun q => ?_, rfl⟩
  rw [if_pos rfl, List.find?_map]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := (univ : Finset w.R).toList)
    (p := fun v => decide (v = q.1))).2 ⟨q.1, by simp, by simp⟩)
  obtain rfl : v = q.1 := by simpa using List.find?_some hv
  exact congrArg (fun o => (Option.map _ (Option.map _ o)).getD 0) hv
end Seed.EpochReal.World.Drift
