import Graupel.Adaptive.Quantum.Proof.JoinSteps
import Graupel.Moves.Proof.JoinAll
import Graupel.Moves.Proof.PadWait
import Graupel.Moves.Quantum.Proof.ToolSteady
/-! # Across resharing, the join with calls that keep the state, request by request -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady.Join
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Scene
open Graupel.Falls.Wide.Steady.Join (sim_trans sim_exists)
variable {E : Evaluator} {L : Line} {ρ : Type}

/-! ## The two codes -/
/-- The state of the left code, and the same state with a record on coins. -/
abbrev Bare (E : Evaluator) (L : Line) := Waiting L (Ideal E L) Unit
def noted (w : Bare E L) (r : Toss.Record Wide.coins := .start _) : Left E L := ⟨w.seals, w.body, w.stream, w.gate, w.kept, w.pads, r⟩
/-- The code of the left game, and what it adds. -/
def code (P : Setting E) (κ : Dealt L) : Code (Two Nothing (Table'.Ans (L := L))) E L (Bare E L) := waiting P κ (padding P) fresh
def extra (P : Setting E) : Extra (Two Nothing (Table'.Ans (L := L))) E L (Bare E L) :=
  waitingExtra P fresh (fun p _ => table (.coin p)) (fun _ _ => pure) fun _ => pure
/-- The left game has lost. -/
def Dead (m : Memory E L) (w : Bare E L) : Prop := m.bad ∨ (∃ c, (m.book c).bad) ∨ w.seals.clash
theorem dead_iff {m : Memory E L} {w : Bare E L} {r : Toss.Record Wide.coins} (n : ¬ r.bad) : Scene.Dead m (noted w r) ↔ Dead m w :=
  or_congr_right (or_congr_right (or_iff_left n))
/-- One request reads the coin's oracle at most once, so a record that starts empty sets no flag. -/
theorem bridge (G : Scene E L) (x : Call E L) (m : Memory E L) (w : Bare E L) :
    Sim (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ∃ r : Toss.Record Wide.coins, ¬ r.bad ∧ b.2.2 = noted a.2.2 r)
      (fixed G.left ((code G.P G.κ).serve G.P x (m, w))) (fixed G.left (G.codeL.serve G.P x (m, noted w))) := by
  let j := simJudge (flat G.left) (flat G.left)
  have same {α : Type} (p : Above L α) (T : Prop) (t : T) (u) : j.J u p p fun a b _ => a = b ∧ T :=
    fun F F' l => avg_le_avg fun a _ => l a a ⟨rfl, t⟩
  have f := waiting_follows (j := j) (P := G.P) G.κ (o := 1) (pad := padding G.P) (pad' := padding G.P) (toss := fresh)
    (toss' := Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))
    (Low := fun k a a' _ => a.1 = a'.1 ∧ ¬ a'.2.bad ∧ a'.2.plain.length + a'.2.due.length + k ≤ 1)
    (fun _ _ _ _ _ l ⟨a, b, c⟩ => ⟨a, b, by omega⟩) (fun _ _ _ _ _ u r => same _ _ r u)
    (fun x k p c p' c' u r => by
      obtain ⟨rfl, r⟩ := r
      exact j.mono (same _ _ r u) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩) ?_
  · have := f.serve (P := G.P) x m 0 w (noted w) ((), ()) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, Bool.false_ne_true, by
      simp [Rates.of, noted, Toss.Record.start]⟩
    intro F F' l
    have := this (fun a => F a.1) (fun b => F' b.1) fun a b r => l _ _ ⟨r.1, r.2.1, b.1.2.2.coins, r.2.2.2.2.1, by
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, -⟩ := r.2.2
      simp only [noted, a1, a2, a3, a4, a5, show a.1.2.2.pads = b.1.2.2.pads from a6]⟩
    rwa [lawWith_flat, lawWith_flat, avg_map, avg_map] at this
  rintro (⟨p, _ | _⟩ | _) k a c a' c' u ⟨e, n, r⟩
  · have r : c'.plain.length + c'.due.length + (k + 1) ≤ 1 := r
    have d : c'.due = [] := List.length_eq_zero_iff.1 (by omega)
    exact j.map (same _ _ trivial u) fun _ _ _ v => ⟨v.1, e, by simpa [Toss.Record.ask, d] using n, by
      simp only [Toss.Record.ask, List.length_cons]; omega⟩
  · have r : c'.plain.length + c'.due.length + (k + 1) ≤ 1 := r
    have d : c'.due = [] := List.length_eq_zero_iff.1 (by omega)
    have d' : c'.plain = [] := List.length_eq_zero_iff.1 (by omega)
    exact j.map (same _ _ trivial u) fun _ _ _ v => ⟨v.1, e, by simpa [Toss.Record.ask, d, d'] using n, by
      simp only [Toss.Record.ask, List.length_cons]; omega⟩
  · exact j.map (same _ _ trivial u) fun _ _ _ v => ⟨v.1, e, n, r⟩
variable {G : Scene E L} {m : Memory E L} {w : Bare E L} {s : Store E L} {t : Scene.Low L} {l : List Bytes}
theorem unnoted {r} (z : G.Inv m (noted w r) s t) : G.Inv m (noted w) s t := { z with tied := { z.tied with } }
/-- The results of one request. -/
def Post (G : Scene E L) (a : ρ × Memory E L × Bare E L) (b : ρ × Memory E L × Store E L) (t : Scene.Low L) : Prop :=
  Dead a.2.1 a.2.2 ∨ a.1 = b.1 ∧ (∃ f, b.2.1 = { a.2.1 with freed := f }) ∧ G.Inv a.2.1 (noted a.2.2) b.2.2 t
/-- The scene after a request with this reply. -/
abbrev next (G : Scene E L) (x : Call E L) (r : x.Reply) : Scene E L := G.after (marking G.ρ.1 x r, G.ρ.2)
theorem rules_step (x : Call E L) (z : G.Inv m (noted w) s t) (d : ¬ Dead m w) :
    G.J t ((code G.P G.κ).serve G.P x (m, w)) (G.codeR.serve G.P x ({ m with freed := l }, s)) fun a => Post (next G x a.1) a := by
  have all : G.J t (G.codeL.serve G.P x (m, noted w)) (G.codeR.serve G.P x ({ m with freed := l }, s)) fun a => (next G x a.1).Post a := by
    by_cases c : ∃ i, x = .mark i
    · obtain ⟨i, rfl⟩ := c; exact G.goal_mark i m _ s t l z
    · refine (G.goal_all x (fun i e => c ⟨i, e⟩) m _ s t l z fun c => d ((dead_iff Bool.false_ne_true).1 c)).mono fun a _ _ u => ?_
      have : marking G.ρ.1 x a.1 = G.ρ.1 := by cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ c
      rw [next, this]; exact u
  refine (sim_trans (bridge G x m w) all).mono ?_
  rintro ⟨y, m', w'⟩ c ⟨⟨_, _, _⟩, ⟨rfl, rfl, r, n, rfl⟩, h⟩
  exact h.imp (dead_iff n).1 fun h => ⟨h.1, h.2.1, unnoted h.2.2⟩
theorem rules_dead (x : Call E L) (d : Dead m w) :
    ∀ r ∈ (fixed G.left ((code G.P G.κ).serve G.P x (m, w))).support, Dead r.2.1 r.2.2 := fun a u => by
  obtain ⟨b, v, -, e, r, n, e'⟩ := sim_exists (bridge G x m w) u
  have := G.dead_stays x ((dead_iff Bool.false_ne_true).2 d) b v
  rw [e', ← e] at this
  exact (dead_iff n).1 this

/-! ## Coins that are due -/
theorem run_pieces {Z : Type} {R : Z → Type} {r : Runs R} {g : (z : Commit.Own (Wide.seals caps engine)) → z.Ans}
    {ρ : (z : Commit.Own (Wide.seals caps engine)) → Prog Z R z.Ans} (h : ∀ z, r.run (ρ z) (g z)) (P : Setting E) (s : Seals')
    (y : Job L × ByParty Digest) : r.run (pieces P s y fun z => ρ (.inr z))
      (y.1.signers.sort.map fun k => (back (streamsOf g) s (.coin (P.tid y.1) k) ((y.2 k).getD 0)).1) :=
  r.same (r.map _ (r.each fun _ => r.ite (fun _ => run_behind h ..) fun _ => r.ret 0))
    (List.map_congr_left fun k l => by rw [if_pos ((mem_sort _).1 l)])
theorem claim_step (z : G.Inv m (noted w) s t) (y) : G.J t (claim G.P fresh m y w) (toss G.P { m with freed := l } y s)
    fun w' s' t' => G.Inv m (noted w') s' t' := by
  have kept (y) : w.kept y = (s.tossed y).map fun r => (r.1, r.2.1) := congrFun z.tied.kept y
  have e : s.seals = w.seals := z.tied.seals
  refine J.ite (by rw [kept, e, Option.map_eq_none_iff]; rfl) (fun c => ?_) fun _ => .ret z
  have u := List.mem_of_find?_eq_some c.1.1
  have n : s.tossed y = none := by simpa [kept] using c.2
  refine .left (run_pieces left_seal ..) (.right (run_pieces (r := G.R t) (right_seal t) ..) ?_)
  rw [e]
  generalize q : (y.1.signers.sort.map fun k => (back G.gs w.seals (.coin (G.P.tid y.1) k) ((y.2 k).getD 0)).1) = p
  refine J.bind (mid := fun (x : Digest × Unit) (v : Option Digest) t' => v = some x.1 ∧ t' = ({ t.1 with
    blocks := t.1.blocks ++ List.ofFn fun b : Fin (y.1.extra + 1) => streamsV G.top x.1 (b.castLE y.1.extra.2) }, t.2)) ?_ ?_
  · unfold J
    rw [G.below_law, show G.sums _ t = _ from law_more (z.room u n)]
    exact Sim.draw _ fun p _ => Sim.pure ⟨rfl, rfl⟩
  rintro x _ _ ⟨rfl, rfl⟩
  have fl := z.flags.grows (c' := update s.tossed y (some (p, x.1, s.made))) (.refl m) (fun y' r e => ?_) rfl (fun _ => rfl) rfl fun _ _ _ => id
  refine .ret ⟨z.good, z.sealed.keep (r := (p, x.1)) u ⟨c.1.2, q.symm⟩, { z.tied with seals := rfl, kept := ?_ }, z.blocks.more u n .., z.picks,
    { fl with }⟩
  · funext y'; by_cases c : y' = y
    · subst c; simp only [noted, update_self]; rfl
    · simp only [noted, update_of_ne c, kept]
  · rw [update_of_ne fun c => by simp [c, n] at e]; exact e
theorem claims_step : ∀ (v : List (Job L × ByParty Digest)) {w : Bare E L} {s t}, G.Inv m (noted w) s t →
    G.J t (v.foldlM (fun s y => claim G.P fresh m y s) w) (v.foldlM (fun s y => toss G.P { m with freed := l } y s) s)
      fun w' s' t' => G.Inv m (noted w') s' t'
  | [], _, _, _, z => .ret z
  | y :: v, _, _, _, z => (claim_step z y).bind fun _ _ _ z => claims_step v z
theorem after_step (z : G.Inv m (noted w) s t) (x : Call E L) :
    G.J t ((extra G.P).after x m w) ((eager G.P).after x { m with freed := l } s) fun w' s' t' => G.Inv m (noted w') s' t' := by
  have all := claims_step (l := l) m.listed z
  cases x
  case reveal | bare => exact Sim.congr all (congrArg (fixed G.left) (bind_pure _)) rfl
  all_goals exact .ret z
theorem after_keeps (P : Setting E) (x : Call E L) (m : Memory E L) (w : Bare E L) : Leaves (·.seals = w.seals) ((extra P).after x m w) := by
  have all (v : List (Job L × ByParty Digest)) :
      ∀ w : Bare E L, Leaves (·.seals = w.seals) (v.foldlM (fun s y => claim (R := Nothing) P fresh m y s) w) := by
    induction v with
    | nil => exact fun _ => rfl
    | cons y v ih =>
      refine fun w => leaves_bind (P := (·.seals = w.seals)) ?_ fun w' e => e ▸ ih w'
      show Leaves _ (claim P fresh m y w)
      unfold claim; split_ifs
      exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl, rfl]
  cases x
  case reveal | bare => exact leaves_bind (all _ w) fun _ => id
  all_goals rfl

/-! ## Calls that keep the state -/
theorem both {α : Type} {p p'} {a : α} (h : G.U.run p a) (h' : (G.R t).run p' a) : G.J t p p' fun a b t' => a = b ∧ t' = t :=
  .both h h' ⟨rfl, rfl⟩
theorem oracle_step (z : G.Inv m (noted w) s t) (q : Oracle) : G.J t (oracle (code G.P G.κ) m ((extra G.P).coin m w) w q)
    (oracle G.codeR { m with freed := l } ((eager G.P).coin { m with freed := l } s) s q) fun a b t' => a = b ∧ t' = t := by
  rcases q with _ | _ | _ | _ | _ | ⟨tid, v, p⟩ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _
  any_goals exact both (G.U.map _ (G.U.map _ (G.left_top _ trivial))) ((G.R t).map _ ((G.R t).map _ (G.right_top ..)))
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact both (G.U.map _ (G.U.map _ h)) ((G.R t).map _ ((G.R t).map _ h'))
  · have e : keptAt G.P { m with freed := l } (fun y => (s.tossed y).map fun r => (r.1, r.2.1)) (tid, v, p) =
        keptAt G.P m w.kept (tid, v, p) := by rw [show w.kept = _ from z.tied.kept]; rfl
    show G.J t (Option.elim _ _ _) (Option.elim _ _ _) _
    rw [e]
    cases keptAt G.P m w.kept (tid, v, p)
    exacts [both (a := G.g (.coin (tid, v, p))) rfl (G.right_cell t (.coin _)), .ret ⟨rfl, rfl⟩]
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact both (G.U.map _ (G.U.map _ h)) ((G.R t).map _ ((G.R t).map _ h'))
  · refine both (G.U.map _ (G.U.map (a := eval (fun c => G.g (.gate c)) (w.gate.ask call d i κ a)) _
      (G.U.map Prod.fst (G.U.map (·, w.gate) ?_)))) ((G.R t).map _ ((G.R t).map (a := eval (fun c => G.g (.gate c)) (w.gate.ask call d i κ a)) _ ?_))
    · rw [gate_route fun z => table (.gate z), ← Gate.ask_route]
      exact G.U.via (e := fun c => G.g (.gate c)) (k := fun z => table (.gate z)) (fun _ => rfl) (noDraw_ask ..)
    · show (G.R t).run (s.gate.ask (fun z => cell (.gate z)) ..) _
      rw [gate_route fun z => cell (.gate z), ← Gate.ask_route, show s.gate = w.gate from z.tied.gate]
      exact (G.R t).via (fun _ => G.right_cell ..) (noDraw_ask ..)
theorem coins_step (z : G.Inv m (noted w) s t) (y : Place L) : G.J t (coinsAt G.P (code G.P G.κ) m w y)
    (coinsAt G.P G.codeR { m with freed := l } s y) fun a b t' => a = b ∧ t' = t := by
  refine J.ite .rfl (fun e => ?_) fun _ => .ret ⟨rfl, rfl⟩
  have look := z.flags.look e.2
  obtain ⟨r, i, string, u, x⟩ := y
  simp only [Code.shown, freed_owner, Functor.map_map, id_map']
  cases u
  case coinOpener | wOpener =>
    dsimp only
    cases m.owner G.P _
    exacts [both (G.left_read _) look, .ret ⟨rfl, rfl⟩]
  all_goals exact both (G.left_read _) look

/-! ## All requests -/
theorem dead_of {w' : Bare E L} (d : Dead m w) (e : w'.seals = w.seals) : Dead m w' := by unfold Dead; rw [e]; exact d
theorem step (x : Call E L) (z : G.Inv m (noted w) s t) (d : ¬ Dead m w) : G.J t (serve G.P (code G.P G.κ) (extra G.P) x (m, w))
    (serve G.P G.codeR (eager G.P) x ({ m with freed := l }, s)) fun a => Post (next G x a.1) a := by
  by_cases hx : looks (.inl x)
  · cases x <;> try cases hx
    · exact (oracle_step z _).map fun _ _ _ e => .inr ⟨e.1, ⟨l, rfl⟩, e.2 ▸ z⟩
    · rename_i y; cases y <;> try cases hx
      exact (coins_step z _).map fun _ _ _ e => .inr ⟨e.1, ⟨l, rfl⟩, e.2 ▸ z⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  refine J.bind (p := (code G.P G.κ).serve G.P x (m, w)) (p' := G.codeR.serve G.P x ({ m with freed := l }, s)) (rules_step x z d) ?_
  rintro ⟨y, m', w'⟩ ⟨_, _, s'⟩ t' (c | ⟨rfl, ⟨f, rfl⟩, z'⟩)
  · exact .lost (leaves_bind (P' := fun a => Dead a.2.1 a.2.2) (after_keeps G.P x m' w') fun _ e => dead_of c e)
      fun _ e _ _ => .inl e
  · exact J.after _ ((after_step z' x).map fun _ _ _ e => .inr ⟨rfl, ⟨f, rfl⟩, e⟩)
theorem dead_stays (x : Call E L) (d : Dead m w) :
    ∀ r ∈ (fixed G.left (serve G.P (code G.P G.κ) (extra G.P) x (m, w))).support, Dead r.2.1 r.2.2 := by
  by_cases hx : looks (.inl x)
  · cases x <;> try cases hx
    · exact fixed_leaves (leaves_map _ fun _ => d)
    · rename_i y; cases y <;> try cases hx
      exact fixed_leaves (leaves_map _ fun _ => d)
  rw [serve_message _ _ _ hx]
  intro r u
  obtain ⟨a, u, u'⟩ := (PMF.mem_support_bind_iff ..).1
    ((congrArg (r ∈ PMF.support ·) (fixed_bind G.left ((code G.P G.κ).serve G.P x (m, w)) _)).mp u)
  have c := rules_dead x d a u
  refine fixed_leaves (q := fun a => Dead a.2.1 a.2.2) ?_ r u'
  exact leaves_bind (after_keeps G.P x _ _) fun _ e => dead_of c e
end Graupel.Reshare.Moves.Wide.Steady.Join
