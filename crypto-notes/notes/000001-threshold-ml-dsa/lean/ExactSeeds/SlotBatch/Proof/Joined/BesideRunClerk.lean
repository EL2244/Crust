import ExactSeeds.SlotBatch.Proof.Joined.BesideDefs
import ExactSeeds.SlotBatch.Proof.Joined.SignsRunClerk
/-! # Through the reduction, the run beside corrupt parties is the honest run on slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup TheRun
open SlotRuns (Engine)
open SlotRuns.Engine (message sameMasks)
open ExactSeeds.Proof (challenges_eq chalOf)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid known : G.Streams} {named : G.H → G.Wires} {k : Clerk J h a.2}
  {x : (J a.2).Session} {book : G.H → (J a.2).Book} {pk : Online.Key} {I : G.Sight → Prop}

theorem serve_honest {P : Finset G.H} {y : G.H → (J a.2).Ask} {y' : G.H → G.Ask (rule J h)}
    (e : ∀ j ∈ P \ C, clerk (.plain H E) (.inr (y j)) k = (fun o => (Answer.of (J a.2) o, k)) <$> ask J h (.plain H E) (y' j)) :
    (toAll (P \ C) y).serve (clerk (.plain H E)) k = (fun v => (Answer.of (J a.2) ∘ v, k)) <$> Engine.toAll H E C P y' :=
  serve_each _ _ _ fun j => by
    by_cases c : j ∈ P \ C
    · rw [if_pos c, if_pos c]
      exact (serve_call _ _ _).trans (e j c)
    · rw [if_neg c, if_neg c]
      rfl
variable (H C x book pk known named I) in
/-- On the views of `I` the coordinator computes for corrupt parties what it would compute from `named` and `known`. -/
structure Speaks : Prop where
  next : ∀ u e y, I u → I (u.next pk.2 e (chalOf Γ H pk u.req (u.view ++ [u.said pk.2 e]).head?) y)
  same : ∀ u, I u → ∀ j ∈ u.req.O, j ∈ C → message pk.1.2 pk.2 (points [book j] (x.key j)) (labelled [book j] x.streams) u j =
    message pk.1.2 pk.2 (named j) (sameMasks known) u j
theorem gather_same {ρ : Rule} (S : Speaks H C known named x book pk I) {u : G.Sight} (hu : I u) (v : G.H → G.Answer ρ) :
    x.gatherBeside C pk book u (Answer.of (J a.2) ∘ v) = Engine.gather C pk known named u v := by
  let o (j : G.H) : G.Answer ρ := if j ∈ C then
    .sent (message pk.1.2 pk.2 (points [book j] (x.key j)) (labelled [book j] x.streams) u j) else v j
  have e : x.gatherBeside C pk book u (Answer.of (J a.2) ∘ v) = gather pk u (Answer.of (J a.2) ∘ o) :=
    congrArg (gather pk u) (funext fun j => by simp only [o, comp]; split_ifs <;> rfl)
  have one j (c : j ∈ u.req.O) : Engine.heard ∅ pk known named u o j = Engine.heard C pk known named u v j := by
    rw [Engine.heard, Engine.heard, if_neg (notMem_empty j)]
    simp only [o]
    split_ifs with d
    exacts [S.same u hu j c d, rfl]
  rw [e, gather_eq (C := ∅) (known := known) (points := named) (disjoint_empty_right _)]
  have sum := sum_congr rfl one
  refine Prod.ext (funext₂ fun b y => ?_) (congrArg (·.2.1) sum)
  cases y with
  | plain c y =>
    exact if_congr Iff.rfl (congrArg _ (sum_congr rfl fun j c => congrArg _ (congrFun₂ (congrArg (·.2.2) (one j c)) _ _)))
      (congrFun (congrArg (·.1 b) sum) _)
  | _ => exact congrFun (congrArg (·.1 b) sum) _
theorem serve_rounds (S : Speaks H C known named x book pk I) : ∀ (left : ℕ) (u : G.Sight) y, I u →
    (x.stepsBeside H C pk book left u y).serve (clerk (.plain H E)) k =
      (fun p => (p.1, k)) <$> Engine.rounds (ρ := rule J h) H E C pk known named 0 left u y
  | 0, _, _, _ => rfl
  | left + 1, u, y, hu => by
    rw [Session.stepsBeside, Engine.rounds]
    cases e : u.step pk.2
    case stop => rfl
    case release => rfl
    all_goals
      dsimp only
      rw [serve_seq, serve_honest (y' := fun v => .reply v 0 y.1 (if u.check pk.2 = none then none else some (y.2 v)))
        fun _ _ => rfl, bind_map_left, map_bind]
      refine congrArg _ (funext fun o => ?_)
      rw [challenges_eq Γ pk (fun _ => rfl), challenges_eq Γ pk (fun _ => rfl), pure_bind, pure_bind, serve_seq, map_bind]
      erw [serve_call]
      refine (bind_map_left _ _ _).trans (congrArg _ (funext fun z => ?_))
      dsimp only
      rw [gather_same S (S.next _ _ _ hu)]
      exact serve_rounds S left _ _ (S.next _ _ _ hu)

/-- The run through the reduction, for a memory `d` that names the batch by the digest `g` and holds its attempts. -/
theorem serve_beside (f : G.Fits C k') (g : G.Dg) (S : Speaks H C known named x book (a, image a.2 s) I) {d : G.Mem (rule J h)}
    (tag : ∀ i, d.tag (0, i) = (g, (i : ZMod (2 ^ 16))))
    (reqs : ∀ i : ℕ, (d.reqs[0]?).bind (·.attempts[i]?) = x.y.r.attempts[i]?) (start : ∀ z, I (d.first (x.part na ng) x.plan z))
    (mac : x.streams.mac = known.mac)
    (mine : ∀ j ∈ x.O \ C, own (k.books j) (d.naming (x.part na ng) x.plan) = some (x.part na ng) ∧ k.number j 0 = 0 ∧
      Admits (k.local j) (x.part na ng) x.plan) :
    (x.runPartBeside H C (a, image a.2 s) na ng book g).serve (clerk (.plain H E)) k = (·, k) <$>
      (Engine.toAll H E C x.O (.start · (x.part na ng) x.plan) >>= fun o => if ∃ j ∈ x.O \ C, Answer.of (J a.2) (o j) = .refused then pure none else
        Prod.fst <$> rest (trial J h H E cap a s hid known named f) (x.part na ng) 0 d x.plan o) := by
  let m : G.Mem noRule := { Engine.Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some g }
  have naming : m.naming (x.part na ng) x.plan = d.naming (x.part na ng) x.plan := by
    simp only [Engine.Mem.naming, Session.part, List.map_map, comp_def, tag]; rfl
  have first (z) : m.first (x.part na ng) x.plan z = d.first (x.part na ng) x.plan z := by
    unfold Engine.Mem.first
    congr 1
    funext b
    rcases e : (x.part na ng).attempts[b]? with _ | y
    · rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
      simp only [Option.bind_some, Option.map_some, tag, reqs]; rfl
  unfold Session.runPartBeside
  dsimp only
  rw [serve_seq, naming, serve_honest (y' := (.start · (x.part na ng) x.plan)) fun j hj => ?_, bind_map_left, map_bind]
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
    · rw [if_pos ⟨ap, rfl⟩, serve_seq, serve_honest (y' := fun v => .approved v 0 (∑ j ∈ x.S.erase v, if j ∈ C then
        known.mac (d.first (x.part na ng) x.plan z).g j v else macOf (o j) v)) fun v _ => ?_, bind_map_left, map_bind, map_bind]
      · refine congrArg _ (funext fun o' => ?_)
        dsimp only
        rw [gather_same S (start z), serve_rounds S _ _ _ (start z), Functor.map_map]
      · refine congrArg (fun y => (fun o => (Answer.of (J a.2) o, k)) <$> ask J h (.plain H E) (.approved v 0 y))
          (sum_congr rfl fun j hj => ?_)
        split_ifs
        · rw [mac]
        rcases o j with _ | _ | y | _ | _ | _
        case plain => cases y <;> rfl
        all_goals rfl
    · rw [if_neg fun c => ap c.1, pure_bind, pure_bind]
      erw [gather_same S (start z)]
      rw [serve_rounds S _ _ _ (start z), Functor.map_map]
  · simp only [clerk, (mine j hj).1, Option.elim_some]
    rw [if_pos (show Admits (k.local j) (x.part na ng) (d.naming (x.part na ng) x.plan).plan from (mine j hj).2.2)]
    simp only [Session.part, List.map_map, comp_def, (mine j hj).2.1]
    rfl
end ExactSeeds.SlotBatch.Joined.Proof.Aside
