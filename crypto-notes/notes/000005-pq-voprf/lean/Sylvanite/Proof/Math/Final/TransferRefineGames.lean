import Sylvanite.Proof.Math.Final.TransferRefine
/-! The games of a scheme and of the scheme that it refines. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {H : ∀ q, R q} {Leak α : Type}

namespace Scheme
variable (S : Scheme Q R Leak)

private def keyJudge (good : Bytes → Bytes → Comp Q R Bool) (s : S.Clients) : Comp Q R Bool :=
  every (s.pinned.map (fun v => pure (v.1 == v.2)) ++
    s.valid.map (fun v => (· && s.valid.lookup v.1 == some v.2) <$> good v.2 v.1) ++
    s.short.map fun v => (s.valid.lookup v.1).elim (pure false) fun pk =>
      (· == some v.2) <$> S.shorten pk)

namespace Refines
variable {S} {S' : Scheme Q R Leak} (ρ : S.Refines S' H)
include ρ

theorem note : S.note = S'.note := by
  funext b q r; cases q <;> simp only [Scheme.note, ρ.consts.2.2.2.2]

theorem agrees (v a) : (S.agrees v a).eval H = (S'.agrees v a).eval H := by
  unfold Scheme.agrees
  split
  · split_ifs
    · rfl
    · exact eval_every_congr fun _ _ => by simp [ρ.fn]
  · rfl

variable (hM : M.Fixed H)
include hM

/-- Clients followed by judges that agree on related states. -/
theorem judged {β} (lim) (A : Env M Leak α)
    {j : S.Clients → Comp Q R β} {j' : S'.Clients → Comp Q R β}
    (h : ∀ s s', ρ.Clis s s' → (j s).eval H = (j' s').eval H) :
    M.run (serve (S.clients lim) A {} >>= fun o => hon (j o.2)) =
      M.run (serve (S'.clients lim) A {} >>= fun o => hon (j' o.2)) := by
  rw [hM.run_bind_hon _ fun o : α × _ => j o.2, hM.run_bind_hon _ fun o : α × _ => j' o.2]
  have := Lift.bind0 (Ψ := Eq) (ρ.serve_clients hM lim A) fun a _ b x => Lift.of_eq (h _ _ x.2)
  simpa [PMF.map_id] using Lift.eq_of this (u := id) (v := id) fun _ _ => id

theorem verifAdv (lim) (A : Env M Leak α) :
    S.verifAdv lim A = S'.verifAdv lim A :=
  congrFun (congrArg _ (ρ.judged hM lim A
    (j := fun s => every (s.accepted.map (S.agrees s.valid)))
    (j' := fun s => every (s.accepted.map (S'.agrees s.valid))) fun s s' h => by
      rw [← h.accepted, ← h.valid]; exact eval_every_congr fun a _ => ρ.agrees ..)) _

theorem uniqAdv (lim) (A : Env M Leak α) :
    S.uniqAdv lim A = S'.uniqAdv lim A := by
  have := Lift.eq_of (ρ.serve_clients hM lim A) (u := fun o => o.2.accepted)
    (v := fun o => o.2.accepted) fun _ _ x => x.2.accepted
  have e := congrArg (Pr · fun l : List Accepted => ∃ a ∈ l, ∃ b ∈ l,
    a.ref = b.ref ∧ a.tag = b.tag ∧ ∃ x y y', (x, y) ∈ a.inputs.zip a.outputs ∧
      (x, y') ∈ b.inputs.zip b.outputs ∧ y ≠ y') this
  simpa only [Privacy.Pr_map, Scheme.uniqAdv] using e

theorem keyAdv (good) (A : Env M Leak α) :
    S.keyAdv good A = S'.keyAdv good A := by
  refine congrFun (congrArg _ (ρ.judged hM ⊤ A (j := keyJudge S good) (j' := keyJudge S' good)
    fun s s' h => ?_)) _
  simp only [keyJudge, ← h.valid, ← h.short, ← h.pinned]
  refine eval_every_append (eval_every_congr fun v _ => ?_)
  cases e : s.valid.lookup v.1 with
  | none => rfl
  | some pk =>
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 e
    simp [h.shorten (v.1, pk) (by simp [e])]

/-- Related victims. -/
structure Vics (v : S.Victim) (v' : S'.Victim) : Prop where
  pw : v.pw = v'.pw
  book : v.book = v'.book
  stolen : v.stolen = v'.stolen
  clients : ρ.Clis v.clients v'.clients

theorem real_pw (g p) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    S.real (S.pw g p A) = S'.real (S'.pw g p A) := by
  have one : ∀ q s s' t, ρ.Srvs s s' →
      Lift (fun o o' => (o.1.1 = o'.1.1 ∧ ρ.Srvs o.1.2 o'.1.2) ∧ o.2 = o'.2) 0
      ((hon (S.servers q s) : M.Prog _).run M.step t) ((hon (S'.servers q s') : M.Prog _).run M.step t) :=
    fun q s s' t b => hM.lift_hon (ρ.servers q s s' b) t
  have key := fun t => drive_lift
    (g := through S.victim fun q s => hon (S.servers q s))
    (g' := through S'.victim fun q s => hon (S'.servers q s))
    (fun x y => ρ.Vics x.1 y.1 ∧ ρ.Srvs x.2 y.2) ?_ A (s := ({}, {})) (s' := ({}, {}))
    ⟨⟨rfl, rfl, rfl, ρ.clis_init⟩, ρ.srvs_init⟩ t
  · have k2 := run_lift_of (M := M) (Ψ := fun o o' => o.1 = o'.1 ∧ ρ.Vics o.2.1 o'.2.1) fun t =>
      (key t).mono (fun _ _ x => ⟨x.1, x.2.1.1⟩) le_rfl
    have e : ∀ (T : Scheme Q R Leak), T.real (T.pw g p A) =
        (M.run (drive (through T.victim fun q s => hon (T.servers q s)) A ({}, {}))).map fun o => by
          classical exact decide ((∃ D, o.2.1.pw = some (o.1, D) ∧ Guessable D (g + 1) p) ∧
            T.guesses o.2.1.book o.2.1.stolen ≤ g ∧ ∀ k ∈ o.2.1.stolen, k.1 ∉ o.2.1.book.corrupt) := by
      intro T
      rw [Scheme.real, ← run_map', Scheme.pw, serve_bind, serve_wrap]
      simp only [map_def, bind_assoc', pure_bind', pure_def, serve_pure]
    rw [e, e]
    refine Lift.eq_of k2 fun a b x => ?_
    have : S.guesses = S'.guesses := by funext b l; simp only [guesses, ρ.consts.1]
    rw [x.1, x.2.pw, x.2.book, x.2.stolen, this]
  · rintro q ⟨v, s⟩ ⟨v', s'⟩ t ⟨hv, hs⟩
    obtain ⟨pw, bk, st, cl⟩ := v
    obtain ⟨_, _, _, cl'⟩ := v'
    obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, hc⟩ := hv
    cases q with
    | srv q =>
      simp only [through, victim, Scheme.noted, drive_map, drive_call, run_map, PMF.map_comp, ← ρ.note]
      exact Lift.map_iff ((one q s s' t hs).mono (fun _ _ x =>
        ⟨x.1.1, ⟨⟨rfl, by simp [x.1.1], rfl, hc⟩, x.1.2⟩, x.2⟩) le_rfl)
    | enrol D =>
      cases pw
      swap
      · exact Lift.pure ⟨rfl, ⟨⟨rfl, rfl, rfl, hc⟩, hs⟩, rfl⟩
      · simp only [through, victim, Option.isSome_none, Bool.false_eq_true, if_false]
        rw [drive_map, drive_map, drive_coin, drive_coin]
        repeat rw [run_map]
        rw [run_coin]
        repeat rw [PMF.map_comp]
        refine Lift.of_map _ _ _ fun _ _ => ?_
        exact ⟨by trivial, ⟨⟨rfl, rfl, rfl, hc⟩, hs⟩, rfl⟩
    | cli q =>
      simp only [through, victim, drive_map, drive_alone, run_map, PMF.map_comp]
      refine Lift.map_iff ((hM.lift_hon (r := fun o o' => o.1 = o'.1 ∧ ρ.Clis o.2 o'.2) ?_ t).mono
        (fun _ _ x => ⟨x.1.1, ⟨⟨rfl, rfl, rfl, x.1.2⟩, hs⟩, x.2⟩) le_rfl)
      cases q with
      | load l => exact ρ.clients ⊤ (.load l) _ _ hc
      | start k t _ =>
        simp only [pwClient]; rw [← ρ.consts.1]; exact ρ.clients ⊤ (.start ..) _ _ hc
      | finish j r =>
        simp only [pwClient, eval_map]
        exact Lift.map_iff ((ρ.clients ⊤ (.finish j r) _ _ hc).mono
          (fun _ _ x => ⟨by rw [x.1], x.2⟩) le_rfl)
    | steal i u =>
      rcases pw with _ | x
      · exact Lift.pure ⟨rfl, ⟨⟨rfl, rfl, rfl, hc⟩, hs⟩, rfl⟩
      · simp only [through, victim, Option.elim_some, drive_map, drive_call, run_map, PMF.map_comp]
        refine Lift.map_iff ((one (.value i u x.1) s s' t hs).mono
          (fun _ _ x => ?_) le_rfl)
        exact ⟨x.1.1, ⟨⟨rfl, by simp [x.1.1], rfl, hc⟩, x.1.2⟩, x.2⟩
    | watch i u =>
      rcases pw with _ | x
      · exact Lift.pure ⟨rfl, ⟨⟨rfl, rfl, rfl, hc⟩, hs⟩, rfl⟩
      · simp only [through, victim]
        rw [← ρ.consts.1]
        simp only [Option.elim_some, Scheme.noted, drive_map, drive_call, run_map,
          PMF.map_comp, ← ρ.note]
        refine Lift.map_iff ((one (.session i u (List.replicate S.nOut x.1) false) s s' t hs).mono
          (fun _ _ x => ?_) le_rfl)
        exact ⟨x.1.1, ⟨⟨rfl, by simp [x.1.1], rfl, hc⟩, x.1.2⟩, x.2⟩
    | start i u =>
      rcases pw with _ | x
      · exact Lift.pure ⟨rfl, ⟨⟨rfl, rfl, rfl, hc⟩, hs⟩, rfl⟩
      · simp only [through, victim]
        rw [← ρ.consts.1]
        simp only [Option.elim_some, Scheme.noted, drive_map, drive_call, run_map,
          PMF.map_comp, ← ρ.note]
        refine Lift.map_iff ((one (.start i u (List.replicate S.nOut x.1)) s s' t hs).mono
          (fun _ _ x => ?_) le_rfl)
        exact ⟨x.1.1, ⟨⟨rfl, by simp [x.1.1], rfl, hc⟩, x.1.2⟩, x.2⟩

theorem pwAdv (g p) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    S.pwAdv g p A = S'.pwAdv g p A := congrFun (congrArg _ (ρ.real_pw hM g p A)) _

end Refines
end Scheme
end Sylvanite.Final
