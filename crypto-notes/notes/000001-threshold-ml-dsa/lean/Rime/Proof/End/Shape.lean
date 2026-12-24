import Rime.Proof.End.Rename
/-! # Rime: the reductions at the end as layers -/
open Common.Hop
noncomputable section
namespace Rime.End
open Classical Function Shared.Games Shared.GamesRime Common
variable {α : Type}
/-- The answers of FIPS 204's hash. -/
abbrev Hash : Bytes → Type := fun _ => Out
/-- A program on the hash, as code of a layer with no private oracle. -/
def up (p : P α) : Prog (Bytes ⊕ Empty) (Two Hash Nothing) α := p.via fun y => call (Sum.inl y)
/-- rename as a layer. It keeps tr and answers a call by at most two calls. -/
def renamer : Layer In Hash (Bytes × Sig) In Hash (Bytes × Sig) where
  σ := Bytes
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := up ((fun o => (i, take 64 o)) <$> call (keyOf i).encode)
  host y tr := (·, tr) <$> up (renamed tr y)
  last r _ := pure (format [] r.1, r.2)
/-- fillLow as a layer. It draws t first and forwards all calls. -/
def filling : Layer In Hash (Bytes × Sig) In Hash (Bytes × Sig) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := (fun t => ((i.1, t), ())) <$> sample (given (unif (Vec 6 Fq)) (high · = high i.2))
  host y s := (·, s) <$> up (call y)
  last r _ := pure r
/-- judge as a layer. The hash is its private oracle. -/
def judging (f : Vec 6 Fq → Vec 6 Fq) : Layer In Hash (Bytes × Sig) (Mat × Vec 6 Fq) Nothing Bool where
  σ := In
  Z := Bytes
  V := Hash
  ν _ := unif Out
  first x := (fun rho => (((rho, x.1), f x.2), (rho, x.1), f x.2)) <$> sample (unif Key)
  host y s := (·, s) <$> lower (call y)
  last r i := lower ((decide ·) <$> accepted i r)
theorem aside_up (p : P α) : aside (V' := Nothing) (fun _ => pure ()) (up p) = p := by
  have e (T) : (up p).serve (keeps (V' := Nothing) fun _ => pure ()) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, e, Functor.map_map]; exact id_map p
theorem run_renamer (D : KeyOnly) : renamer.run D = rename D := funext fun i => by
  rw [← aside_up (rename D i)]
  refine congrArg _ (congrArg (Prog.ask _) (funext fun o => ?_))
  show (D i).serve (fun y tr => (·, tr) <$> up (renamed tr y)) (take 64 o) >>= (fun r => pure (format [] r.1.1, r.1.2)) =
    up ((D i).via (renamed (take 64 o)) >>= fun r => pure (format [] r.1, r.2))
  rw [serve_keep fun tr y => up (renamed tr y), bind_map_left, up, Hop.via_bind, via_via]; rfl
theorem run_filling (D : KeyOnly) : filling.run D = fillLow D := funext fun i => by
  rw [← aside_up (fillLow D i)]
  refine congrArg _ (congrArg (Prog.draw _) (funext fun t => ?_))
  show (D (i.1, t)).serve (fun y s => (·, s) <$> up (call y)) () >>= (fun r => pure r.1) = up (D (i.1, t))
  rw [serve_keep fun _ y => up (call y), bind_map_left, bind_pure]; rfl
theorem run_judging (f) (D : KeyOnly) : (judging f).run D = judge f D := funext fun x => by
  refine congrArg _ (congrArg (Prog.draw _) (funext fun rho => ?_))
  show (D ((rho, x.1), f x.2)).serve (fun y s => (·, s) <$> lower (call y)) ((rho, x.1), f x.2) >>=
    (fun r => lower ((decide ·) <$> accepted r.2 r.1)) = lower ((decide ·) <$> (D ((rho, x.1), f x.2) >>= accepted ((rho, x.1), f x.2)))
  rw [serve_keep fun _ y => lower (call y), bind_map_left, _root_.map_bind]
  exact (Hop.via_bind ..).symm

theorem weigh_renamed (tr y k) : Weigh (fun _ => true) k (up (renamed tr y)) (2 * k) := by
  unfold renamed; split_ifs
  exacts [⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩, ⟨rfl, by omega, fun _ => trivial⟩]
theorem reads_renamer : renamer.Reads (fun _ => true) (fun _ => true) id (fun tr y => up (renamed tr y)) (2 * ·) :=
  ⟨fun _ _ _ => rfl, fun tr y k _ => weigh_renamed tr y k⟩
theorem reads_filling : filling.Reads (fun _ => true) (fun _ => true) (fun _ => ()) (fun _ y => up (call y)) id :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem reads_judging (f) : (judging f).Reads (fun _ => true) (fun _ => false) (fun _ => ()) (fun _ y => lower (call y)) fun _ => 1 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem steps_filling (c) : filling.Steps (fun _ => true) c (fun _ => True) 0 :=
  ⟨fun _ _ _ => trivial, fun _ _ h => (h rfl).elim, fun _ _ _ => trivial⟩
theorem calls_accepted (i r) : Law.Calls (fun _ => true) (accepted i r) 4 :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
theorem steps_judging (f c) : (judging f).Steps (fun _ => true) c (fun _ => True) 4 :=
  ⟨fun _ _ _ => trivial, fun _ _ h => (h rfl).elim, fun r i _ => Law.calls_mono
    (calls_via (c := fun _ => true) (k := 1) (Law.calls_map.2 (calls_accepted i r)) fun _ => calls_one _) le_rfl⟩

end Rime.End
