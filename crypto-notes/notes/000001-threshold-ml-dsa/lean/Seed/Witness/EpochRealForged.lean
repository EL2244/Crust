import Seed.Witness.EpochRealWhole
/-! # The reduction for a phase key sees a forged post -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World Seed.KeysSim
open Seed.Epoch.Frame (Only)
variable {w : Seed.EpochReal.World} {seeds : Bool} {pk : w.Pr → w.VK} {ψ : w.Pr → w.Ss} {d : w.SeedDraws}
  {e : w.KeysDraws} {proc : Zp → w.Pr} {s : w.S} {N B : ℕ} {ε η : ℝ} {u : w.R} {j : Zp} (s₀ : w.Sg) (c₀ : w.Rn)

abbrev Note (w : Seed.EpochReal.World) :=
  (Option w.Run × Bool) × (w.State × List w.Signable) × Option (w.Signable × w.Sg)
/-- One answer of toEuf. -/
def answer (h : (x : w.Inner) → w.State → x.Reply × w.State) (π : w.Pr) (key : w.VK) (x : w.Call) (s : Note w) :
    Prog (Option (w.Signable × w.Rn)) (Sig.Reply w.VK w.Sg) (x.Reply × Note w) :=
  let found := s.2.2 <|> (s.1.1.map (offered · π x)).bind (·.find? fun o => w.key.verify key o.1 o.2 ∧ o.1 ∉ s.2.1.2)
  (fun a => (a.1.1, a.1.2, a.2, found)) <$> (front x s.1).serve (fun u (t : w.State × List w.Signable) => match u with
    | .sign ρ m c => if ρ = π ∧ found = none then
        (fun g : w.Sg => (g, t.1, m :: t.2)) <$> call (R := Sig.Reply w.VK w.Sg) (some (m, c))
      else pure ((h (.sign ρ m c) t.1).1, t)
    | u => pure ((h u t.1).1, (h u t.1).2, t.2)) s.2.1
variable {E : (x : Option (w.Signable × w.Rn)) → List w.Signable → Sig.Reply w.VK w.Sg x × List w.Signable} {π key}
theorem quiet {α : Type} {p : Prog w.Call Call.Reply α} (hp : Only (fun x => ¬ (x matches .round ..)) p) {a t t'}
    (h : Runs (whole seeds pk ψ d e) p t (a, t')) (f : α → w.Adversary) {o}
    (k : Runs E ((f a).serve (answer (inside seeds pk ψ d e) π key) (t'.1, (t'.2, []), none)) [] o) :
    Runs E ((p >>= f).serve (answer (inside seeds pk ψ d e) π key) (t.1, (t.2, []), none)) [] o := by
  induction p generalizing t with
  | ret b => cases Seed.Epoch.Frame.Runs.of_ret h; exact k
  | draw => exact hp.elim
  | ask x c ih =>
    refine runs_bind (runs_bind (serve_pure (o := Unsigned) (h := fun u (t : w.State × List w.Signable) =>
      ((inside seeds pk ψ d e u t.1).1, (inside seeds pk ψ d e u t.1).2, t.2))
      (fun u _ a => by cases u <;> first | rfl | cases a) (only_front (fun _ => id) x (absurd · hp.1) _) _ _)
      (Runs.ret ..)) ?_
    have : (t.1.1.map (offered · π x)).bind (·.find? fun o => w.key.verify key o.1 o.2 ∧ o.1 ∉ []) = none := by
      have := hp.1
      rcases t.1.1 with _ | r <;> cases x <;> first | rfl | exact absurd rfl this
    simp only [ends_side, this]
    exact ih _ (hp.2 _) (Seed.Epoch.Frame.Runs.of_ask h)
/-- If every signature under a phase key verifies, the reduction for a listed process wins on every draw. -/
theorem forged (h : Able proc s N B ε η) (hj : j ∈ w.p.committee s) (all : ∀ v m g, w.core.verify v m g) :
    w.key.euf (toEuf seeds (proc j) ((opening proc s s₀ c₀ fun r => .ask (.start r u) .ret) >>= fun _ =>
      .ask (.round j (fun _ _ => none, fun _ _ => some (.sid, .decide none)) (fun _ _ _ => s₀) c₀)
        fun _ => .ret true)) = 1 := by
  unfold Sig.euf chance
  refine (congrArg (fun q : PMF Prop => (q True).toReal) (?_ : _ = PMF.pure True)).trans (by simp)
  refine (congrArg _ (funext fun sd => (?_ : _ = PMF.pure True))).trans (PMF.bind_const _ _)
  unfold toEuf
  rw [lawWith_call_seq, PMF.pure_bind, lawWith_sample_seq, PMF.map_bind]
  refine (congrArg _ (funext fun y => (?_ : _ = PMF.pure True))).trans (PMF.bind_const _ _)
  let pk := Function.update (phaseKeys y.1.1) (proc j) (w.key.keygen sd).1
  obtain ⟨σ, -, -, -, -, -, -, run⟩ := starts_clean (seeds := seeds) (ψ := y.1.1) (d := y.1.2) (e := y.2) (u := u)
    (s₀ := s₀) (c₀ := c₀) (pk := pk) h
  let x : w.Call := .round j (fun _ _ => none, fun _ _ => some (.sid, .decide none)) (fun _ _ _ => s₀) c₀
  obtain ⟨o, ho⟩ : ∃ o, (offered (runAt y.1.2 proc s) (proc j) x).find?
      (fun o => w.key.verify (w.key.keygen sd).1 o.1 o.2 ∧ o.1 ∉ []) = some o :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨((j, .sid, .decide none), s₀), List.mem_flatMap.2
      ⟨j, mem_toList.2 (mem_filter.2 ⟨hj, by
        rw [show (runAt y.1.2 proc s).2 j = some ((fr y.1.2).keys (proc j)) from if_pos hj]; rfl⟩),
        List.mem_flatMap.2 ⟨.join, by simp, by simp⟩⟩, decide_eq_true ⟨all .., List.not_mem_nil⟩⟩)
  have last := fun E : (x : Option (w.Signable × w.Rn)) → List w.Signable → Sig.Reply w.VK w.Sg x × List w.Signable =>
    quiet (E := E) (π := proc j) (key := (w.key.keygen sd).1) (only_viaSeed (fun _ => nofun)
      (only_signed proc s s₀ c₀) fun _ => by exact ⟨nofun, fun _ => trivial⟩) (run .ret _ (Runs.ret ..))
      (fun _ => .ask x fun _ => .ret true) (runs_bind (runs_bind (serve_pure (o := fun _ => True)
        (h := fun u (t : w.State × List w.Signable) => ((inside seeds pk y.1.1 y.1.2 y.2 u t.1).1,
          (inside seeds pk y.1.1 y.1.2 y.2 u t.1).2, t.2)) (fun u _ _ => by
          cases u <;> first | rfl | exact if_neg fun a => Option.some_ne_none o (ho.symm.trans a.2)) (only_front
              (fun _ _ => trivial) x
            (fun _ _ => trivial) _) _ _) (Runs.ret ..)) (Runs.ret ..))
  refine (congrArg (PMF.map _) (show _ = PMF.pure (some o, []) from ?_)).trans ((PMF.pure_map ..).trans
    (congrArg _ (eq_true ⟨o, rfl, all .., List.not_mem_nil⟩)))
  exact ho ▸ runs_bind (f := fun o : Bool × Note w => pure o.2.2.2) (last _) (Runs.ret ..)
end Seed.Witness.EpochReal
