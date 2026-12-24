import ExactSeeds.Joined.Proof.CarriesDefs
import ExactSeeds.Joined.Proof.SignsRun
/-! # Through the reduction, run `n` of the honest coordinator is the honest run on shares -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Run
open Classical Finset Function Common Setup TheRun
open Shares (Engine)
open Shares.Proof (Trial)
open ExactSeeds.Proof (leaves_bind leaves_then leaves_map leaves_mono leaves_all challenges_eq)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k' n : ℕ} {a : Rho × Mat} {s : Pair} {hid known : G.Streams} {points : G.H → G.Wires} {k : Clerk J h a.2}

theorem serve_stepsAt (pk : Online.Key) : ∀ (left : ℕ) (u : G.Sight) (y : G.Sent), Disjoint u.req.O C →
    (stepsAt (J := J a.2) H pk n left u y).serve (clerk (.plain H E)) k =
      (·, k) <$> Engine.rounds (ρ := rule J h) H E C pk known points n left u y
  | 0, _, _, _ => rfl
  | left + 1, u, y, apart => by
    rw [stepsAt, Engine.rounds]
    cases e : u.step pk.2
    case stop => rfl
    case release => rfl
    all_goals
      dsimp only
      rw [serve_seq, serve_toAll (y' := fun v => .reply v n y.1 (if u.check pk.2 = none then none else some (y.2 v))) apart
        fun _ _ => rfl, bind_map_left, map_bind]
      refine bind_congr_leaves (leaves_toAll _ _) fun o out => ?_
      rw [challenges_eq Γ pk (fun _ => rfl), challenges_eq Γ pk (fun _ => rfl), pure_bind, pure_bind, serve_seq]
      erw [serve_call]
      rw [map_bind]
      refine (bind_map_left _ _ _).trans (congrArg _ (funext fun z => ?_))
      rw [gather_eq (pk := pk) (known := known) (points := points) (u := u.next pk.2 y.1 _ z) apart out]
      exact serve_stepsAt pk left _ _ apart

/-- The run through the reduction, for a memory `d` of the ideal game that names the request and opens it as the coordinator does. -/
theorem serve_runAt (f : G.Fits C k') (r : RunReq Γ.N) (m : G.Mem noRule) (apart : Disjoint r.O C) (sub : r.S ⊆ r.O)
    {d : G.Mem (rule J h)} (named : m.naming r = d.naming r) (first : ∀ z, m.first r z = d.first r z)
    (mine : ∀ j ∈ r.O, own (k.books j) (d.naming r) = some r ∧ onRun (k.number j) r = r) :
    (runAt H (a, image a.2 s) n m r).serve (clerk (.plain H E)) k = (·, k) <$> (Engine.toAll H E C r.O (.start · r) >>= fun o =>
      if ∃ j ∈ r.O, Answer.of (J a.2) (o j) = .refused then pure (none, []) else
        rest (trial J h H E cap a s hid known points f) r n d o) := by
  unfold runAt
  rw [serve_seq, named, serve_toAll (y' := (.start · r)) apart fun j hj => ?_, bind_map_left, map_bind]
  · refine bind_congr_leaves (leaves_toAll _ _) fun o out => ?_
    dsimp only [comp]
    by_cases c : ∃ j ∈ r.O, Answer.of (J a.2) (o j) = .refused
    · rw [if_pos c, if_pos c]; rfl
    rw [if_neg c, if_neg c, serve_seq, rest, map_bind]
    erw [serve_call]
    refine (bind_map_left _ _ _).trans (congrArg _ (funext fun z => ?_))
    dsimp only
    rw [first]
    by_cases ap : Γ.approval ∧ !r.again
    · rw [if_pos ap, if_pos ap, serve_seq, serve_toAll (y' := fun v => .approved v n (∑ j ∈ r.S.erase v, if j ∈ C then
        known.mac (d.first r z).g j v else macOf (o j) v)) apart fun v _ => ?_, bind_map_left, map_bind]
      · refine bind_congr_leaves (leaves_toAll _ _) fun o' out' => ?_
        rw [gather_eq (pk := (a, image a.2 s)) (known := known) (points := points) (u := d.first r z) apart out',
          serve_stepsAt (known := known) (points := points) _ _ _ _ apart]
      · refine congrArg (fun y => (fun o => (Answer.of (J a.2) o, k)) <$> ask J h (.plain H E) (.approved v n y))
          (sum_congr rfl fun j hj => ?_)
        rw [if_neg (disjoint_left.1 apart (sub (mem_of_mem_erase hj)))]
        rcases o j with _ | _ | y | _ | _ | _
        case plain => cases y <;> rfl
        all_goals rfl
    · rw [if_neg ap, if_neg ap, pure_bind, pure_bind]
      erw [gather_eq (pk := (a, image a.2 s)) (known := known) (points := points) (u := d.first r z) apart out]
      rw [serve_stepsAt (known := known) (points := points) _ _ _ _ apart]
  · simp only [clerk, (mine j hj).1, Option.elim_some]
    exact congrArg (fun r => (fun o => (Answer.of (J a.2) o, k)) <$> ask J h (.plain H E) (.start j r)) (mine j hj).2
end ExactSeeds.Joined.Proof.Carry.Run
