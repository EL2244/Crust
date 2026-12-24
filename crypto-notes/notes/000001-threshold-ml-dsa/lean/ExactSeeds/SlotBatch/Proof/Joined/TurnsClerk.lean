import ExactSeeds.SlotBatch.Statement.Turns
import ExactSeeds.SlotBatch.Proof.Joined.BesideRunClerk
import ExactSeeds.SlotBatch.Proof.Joined.TurnsPlay
/-! # Through the reduction, the runs in turn are honest runs on slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Turns
open Classical Finset Function Common Setup TheRun Aside
open SlotRuns (Engine)
open ExactSeeds.Proof (challenges_eq)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid known : G.Streams} {named : G.H → G.Wires} {k : Clerk J h a.2}
  {x : (J a.2).Session} {book : G.H → (J a.2).Book} {pk : Online.Key} {I : G.Sight → Prop} {l : ℕ → G.Plan}

theorem serve_steps (S : Speaks H C known named x book pk I) (n : ℕ) : ∀ (left : ℕ) (u : G.Sight) y, I u →
    (x.stepsTurn H C pk book n left u y).serve (clerk (.plain H E)) k =
      (fun p => (p.1, k)) <$> Engine.rounds (ρ := rule J h) H E C pk known named n left u y
  | 0, _, _, _ => rfl
  | left + 1, u, y, hu => by
    rw [Session.stepsTurn, Engine.rounds]
    cases e : u.step pk.2
    case stop => rfl
    case release => rfl
    all_goals
      dsimp only
      rw [serve_seq, serve_honest (y' := fun v => .reply v n y.1 (if u.check pk.2 = none then none else some (y.2 v)))
        fun _ _ => rfl, bind_map_left, map_bind]
      refine congrArg _ (funext fun o => ?_)
      rw [challenges_eq Γ pk (fun _ => rfl), challenges_eq Γ pk (fun _ => rfl), pure_bind, pure_bind, serve_seq, map_bind]
      erw [serve_call]
      refine (bind_map_left _ _ _).trans (congrArg _ (funext fun z => ?_))
      dsimp only
      rw [gather_same S (S.next _ _ _ hu)]
      exact serve_steps S n left _ _ (S.next _ _ _ hu)

/-- Run `n` through the reduction, for a memory `d` that names the batch by the digest `g` and holds its attempts. -/
theorem serve_turn (f : G.Fits C k') (g : G.Dg) (n : ℕ) (S : Speaks H C known named x book (a, image a.2 s) I) {d : G.Mem (rule J h)}
    (tag : ∀ i, d.tag (0, i) = (g, (i : ZMod (2 ^ 16))))
    (reqs : ∀ i : ℕ, (d.reqs[0]?).bind (·.attempts[i]?) = x.y.r.attempts[i]?) (start : ∀ z, I (d.first (x.turn na ng n) (l n) z))
    (mac : x.streams.mac = known.mac)
    (mine : ∀ j ∈ x.O \ C, own (k.books j) (d.naming (x.turn na ng n) (l n)) = some (x.turn na ng n) ∧ k.number j 0 = 0 ∧
      Admits (k.local j) (x.turn na ng n) (l n)) :
    (x.runTurn H C (a, image a.2 s) na ng l book g n).serve (clerk (.plain H E)) k = (·, k) <$>
      (Engine.toAll H E C x.O (.start · (x.turn na ng n) (l n)) >>= fun o =>
        if ∃ j ∈ x.O \ C, Answer.of (J a.2) (o j) = .refused then pure none else Prod.fst <$>
          rest (trial J h H E cap a s hid known named f) (x.turn na ng n) n d (l n) o) := by
  let m : G.Mem noRule := { Engine.Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some g }
  have naming : m.naming (x.turn na ng n) (l n) = d.naming (x.turn na ng n) (l n) := by
    simp only [Engine.Mem.naming, Session.turn, List.map_map, comp_def, tag]; rfl
  have first (z) : m.first (x.turn na ng n) (l n) z = d.first (x.turn na ng n) (l n) z := by
    unfold Engine.Mem.first
    congr 1
    funext b
    rcases e : (x.turn na ng n).attempts[b]? with _ | y
    · rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
      simp only [Option.bind_some, Option.map_some, tag, reqs]; rfl
  unfold Session.runTurn
  dsimp only
  rw [serve_seq, naming, serve_honest (y' := (.start · (x.turn na ng n) (l n))) fun j hj => ?_, bind_map_left, map_bind]
  · refine congrArg _ (funext fun o => ?_)
    dsimp only [comp]
    split_ifs with c ap
    · rfl
    all_goals
      rw [serve_seq, rest, map_bind, map_bind]
      erw [serve_call]
      refine (bind_map_left _ _ _).trans (congrArg _ (funext fun z => ?_))
      dsimp only
      rw [first]
    · rw [if_pos ⟨ap, rfl⟩, serve_seq, serve_honest (y' := fun v => .approved v n (∑ j ∈ x.S.erase v, if j ∈ C then
        known.mac (d.first (x.turn na ng n) (l n) z).g j v else macOf (o j) v)) fun v _ => ?_, bind_map_left, map_bind, map_bind]
      · refine congrArg _ (funext fun o' => ?_)
        dsimp only
        rw [gather_same S (start z), serve_steps S n _ _ _ (start z), Functor.map_map]
      · refine congrArg (fun y => (fun o => (Answer.of (J a.2) o, k)) <$> ask J h (.plain H E) (.approved v n y))
          (sum_congr rfl fun j hj => ?_)
        split_ifs
        · rw [mac]
        rcases o j with _ | _ | y | _ | _ | _
        case plain => cases y <;> rfl
        all_goals rfl
    · rw [if_neg fun c => ap c.1, pure_bind, pure_bind]
      erw [gather_same S (start z)]
      rw [serve_steps S n _ _ _ (start z), Functor.map_map]
  · simp only [clerk, (mine j hj).1, Option.elim_some]
    rw [if_pos (show Admits (k.local j) (x.turn na ng n) (d.naming (x.turn na ng n) (l n)).plan from (mine j hj).2.2)]
    simp only [Session.turn, List.map_map, comp_def, (mine j hj).2.1]
    rfl
/-- All runs through the reduction. -/
theorem serve_turns (f : G.Fits C k') (g : G.Dg) {t : ℕ} (S : Speaks H C known named x book (a, image a.2 s) I) {d : G.Mem (rule J h)}
    (tag : ∀ i, d.tag (0, i) = (g, (i : ZMod (2 ^ 16)))) (reqs : ∀ i : ℕ, (d.reqs[0]?).bind (·.attempts[i]?) = x.y.r.attempts[i]?)
    (start : ∀ n < t, ∀ z, I (d.first (x.turn na ng n) (l n) z)) (mac : x.streams.mac = known.mac)
    (mine : ∀ n < t, ∀ j ∈ x.O \ C, own (k.books j) (d.naming (x.turn na ng n) (l n)) = some (x.turn na ng n) ∧ k.number j 0 = 0 ∧
      Admits (k.local j) (x.turn na ng n) (l n)) : ∀ left n, n + left = t →
    (x.turns H C (a, image a.2 s) na ng l book g left n).serve (clerk (.plain H E)) k = (·, k) <$>
      inTurn (trial J h H E cap a s hid known named f) d (x.turn na ng) l
        (fun o => ∃ j ∈ x.O \ C, Answer.of (J a.2) (o j) = .refused) left n
  | 0, _, _ => rfl
  | left + 1, n, e => by
    rw [Session.turns, inTurn, serve_seq, serve_turn (hid := hid) (cap := cap) f g n S tag reqs (start n (by omega)) mac
      (mine n (by omega)), bind_map_left, map_bind]
    refine congrArg₂ (· >>= ·) (congrArg _ (funext fun o => by split_ifs <;> rfl)) (funext fun o => ?_)
    cases o with
    | none => exact serve_turns f g S tag reqs start mac mine left (n + 1) (by omega)
    | some σ => rfl
end ExactSeeds.SlotBatch.Joined.Proof.Turns
