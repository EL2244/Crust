import RimeEarned.Keygen.Statement
import RimeCapped.Keygen.Join.Counts
/-! # The form meets the premises of the proof for key generation, and the calls of the layers -/
noncomputable section
namespace RimeEarned.Keys
open Classical Finset Function Common Common.Hop RimeCapped RimeCapped.Keygen
variable {ρ : Row} {pr : Price} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {i : Fin ρ.T}
theorem gives_calls {x : Pair} {f ready} : ∀ (js : List (Fin ρ.K)) (s : RimeCapped.State ρ),
    Law.Calls (fun _ => true) ((js.mapM (give D x f ready)).run s).run 0
  | [], _ => trivial
  | j :: js, s => by
    simp only [List.mapM_cons, StateT.run_bind]
    exact calls_then 0 (calls_then 0 trivial fun _ => trivial) fun r => calls_then 0 (gives_calls js r.2) fun _ => trivial
theorem party_calls (a x m v) : Law.Calls (fun _ => true) (party (U := Bytes) pr D i a x m v) (stepCalls ρ) := by
  obtain ⟨s, p⟩ := v
  cases m with
  | base u m =>
    rw [party]
    cases turned D p u m with
    | some no => trivial
    | none =>
      refine Law.calls_map.2 ?_
      cases m with
      | «open» h list S =>
        rw [RimeEarned.step]; refine calls_take fun u => ?_
        unfold stepCalls
        cases u <;> first | trivial | exact calls_then 0 trivial fun _ => calls_then 0 trivial fun _ => calls_then 1 (calls_lift (calls_ask _)) fun _ => trivial
      | _ => rw [RimeEarned.step]; exacts [answer_calls (D := D) (i := i) a x _ s, nofun]
  | respond u h js =>
    rw [party]
    refine calls_ite trivial (calls_ite trivial (Law.calls_map.2 (calls_take fun u => ?_)))
    cases u <;> first | trivial | exact calls_then 0 trivial fun _ => Law.calls_mono (gives_calls js s) (Nat.zero_le _)
  | copy u v => trivial
theorem step_calls (g a x l) : Law.Calls (fun _ => true) ((form pr S W D).step g a x l) (stepCalls ρ) := by
  have := calls_via (c' := fun _ => true) (k := 1) (r := reach S W D) (party_calls (pr := pr) (D := D) (i := a.i) (g.rho, g.A) (a.E (rest S W a.i)) x
    ({ l.1 with key := g.key, gid := g.gid }, l.2)) (by rintro (_ | _ | _) <;> exact calls_one _)
  rwa [one_mul] at this
theorem step_free (g a x l) : Law.Calls (Hops.Barred a.i) ((form pr S W D).step g a x l) 0 := by
  have := calls_via (c' := Hops.Barred a.i) (k := 0) (r := reach S W D) (party_calls (pr := pr) (D := D) (i := a.i) (g.rho, g.A) (a.E (rest S W a.i)) x
    ({ l.1 with key := g.key, gid := g.gid }, l.2)) (by rintro (_ | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩)
  rwa [zero_mul] at this
theorem fit (h : Premises S W D) (hi : i ∉ W.C) : Hops.Fit (form pr S W D) (rest S W i) i (stepCalls ρ) :=
  let F := Keygen.fit h hi
  ⟨F.pos, F.le, F.honest, F.sub, F.lead, F.alone, F.small, F.count, F.sound, fun g a x l => ⟨step_calls g a x l, step_free g a x l⟩⟩
theorem inside_calls {c k} (hc : ∀ z, Law.Calls c (Layer.route pr S W D z) k) (x s) :
    Law.Calls c (Layer.inside pr S W D i x s) (k * stepCalls ρ) :=
  Law.calls_map.2 (calls_via (dealt_calls (by unfold stepCalls; omega) step_calls _ x _) fun z => by simpa using hc z)
theorem host_calls {c k n} (hc : ∀ z, Law.Calls c (Layer.route pr S W D z) k) (l : k * stepCalls ρ + 1 ≤ n) (x s) :
    Law.Calls c (Layer.host pr S W D i x s) n := by
  have ins (x) := Law.calls_mono (inside_calls (i := i) hc x s) (Nat.le_of_succ_le l)
  have one (m) : Law.Calls c (Layer.down pr S W D m) n := Law.calls_mono (calls_one _) (by omega)
  cases x with
  | s x => exact ins _
  | f y => exact ins _
  | tries => trivial
  | deal img => exact calls_ite (Law.calls_map.2 (one _)) trivial
  | load j E k => exact calls_ite trivial (ins _)
  | name gid vs =>
    exact calls_le (inside_calls hc _ s) (fun _ => calls_ite (calls_add (m := 0) (calls_one _) fun _ => trivial) trivial) l
  | request j m => exact calls_ite (calls_ite (Law.calls_map.2 (one _)) trivial) (ins _)
theorem ideal_steps {c k n} (hc : ∀ z, Law.Calls c (Layer.route pr S W D z) k) (l : k * stepCalls ρ + 1 ≤ n) :
    (toIdeal pr S W D i).Steps Dealt.Call.isOra c (fun _ => True) n :=
  ⟨fun _ => spends_of (Law.calls_map.2 (calls_sample _)) (leaves_true _), fun x s _ _ => spends_of (host_calls hc l x s) (leaves_true _),
    fun _ _ _ => trivial⟩
theorem ideal_profile : (toIdeal pr S W D i).Profile Dealt.Call.isOra Request.isOracle id := by
  intro x s hx
  cases x with
  | s c => exact ⟨Layer.down pr S W D (.base [] (.ask c)), rfl, fun _ => weigh_below rfl le_rfl⟩
  | f y => exact ⟨Layer.down pr S W D (.base [] (.hash y)), rfl, fun _ => weigh_below rfl le_rfl⟩
  | _ => cases hx
theorem stage_counted (h : Premises S W D) (hi : i ∉ W.C) (pro : Hops.Profiled) {A : Keygen.Attacker (form pr S W D)} {q N : ℕ} (b : Bounded A q N)
    (r : ℕ) : RimeEarned.Counted D (stage i r A) (stageCalls ρ q N) (N + 4) := by
  obtain ⟨reads, Inv, -, -, s1, s2⟩ := pro _ _ _ _ _ r (fit h hi)
  have p : (Hops.toDealt (form pr S W D) (rest S W i) i r).Profile Call.isOra Dealt.Call.isOra (max · (Hops.width (setting S W))) :=
    fun x s hx => ⟨_, reads.host s x hx, fun k => reads.weigh _ x k hx⟩
  have own {c w} (u : (Hops.toDealt (form pr S W D) (rest S W i) i r).Steps Call.isOra c Inv w) :=
    (Pass.owns _ _ _ _ _ _ _ _ _ _ c A N b.2).1 Inv w u
  have c1 := calls_layer (k := Hops.width (setting S W) + 1) p (by simp) (own s1) b.1
  have c2 := Pass.sends_layer p (own s2)
  have own' {c k n} (hc : ∀ z, Law.Calls c (Layer.route pr S W D z) k) (l : k * stepCalls ρ + 1 ≤ n) :=
    (Pass.owns _ _ _ _ _ _ _ _ (toIdeal pr S W D i) _ c _ _ c2).1 _ n (ideal_steps hc l)
  have d1 := calls_layer (k := 1) ideal_profile (by simp) (own' (k := 1) (fun z => by cases z <;> exact calls_one _) le_rfl) c1
  have d2 := Pass.sends_layer ideal_profile (own' (k := 0) (n := 1) (fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩) (by omega))
  rw [composes] at d1 d2
  exact fun x => ⟨Law.calls_mono (d1 x) (by unfold stageCalls; nlinarith), Law.calls_mono (d2 x) (by omega)⟩
end RimeEarned.Keys
