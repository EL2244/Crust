import Graupel.Keygen.Links.Proof.Sim.Steps
/-! # One order to a party, on the last store and at the simulator -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Whole.Order (Takes)
open Graupel.Release (Entry)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (v : Early)

/-- Both sides have answered an order to party i alike, and the relation holds, or two fingerprints have met. -/
def Relayed (a b : Party → Seat Λ) (i : Party) (n : Bool) (g : Config (scheme F T N)) (l : List Entry)
    (r : (Option Message × Option Secrets × Seat Λ) × Answers × Mid Λ) (r' : (Option Message × Seat Λ × Tables Λ) × Played T N F × Answers) :
    Prop := r.2.2.lost ∨ r.1.1 = r'.1.1 ∧ r'.1.2.2 = r.2.2.t.bare ∧ Faces (update a i r.1.2.2) (update b i r'.1.2.1) ∧
  ∃ s log g', r'.2 = ((n, s, g', l), r.2.1) ∧ World.Core T N C v ⟨r.2.1, update a i r.1.2.2, r.2.2, s, log⟩ ∧
    (r.1.2.1 = none ∧ g' = g ∨ ∃ p : Secrets, p.id = i ∧ p.N = N ∧ r.1.2.1 = some (cutKeys N p) ∧ g' = install T N F g i p)
/-- The end of a step, once the reply has moved the view to w, where s is the party as it stops. -/
def Seat.finish (s a : Seat Λ) (p : Part) (sealed : Party → Point) (w : View) : Steps Λ (Option Message × Option Secrets × Seat Λ) :=
  if ¬ a.Passes T N loads w a.round then pure (none, none, { s with round := 0 }) else
  if a.round = 31 then (fun y => (some y.1, some y.2, { a.after p sealed w with round := 32 })) <$> (a.after p sealed w).store T N
  else (fun y => (some y.1, none, y.2)) <$> (a.after p sealed w).speak T N (a.round + 1)
def dressed (b : Seat Λ) (t : Tables Λ) (m : Option Whole.Message) : Moves T N F (Option Message × Seat Λ × Tables Λ) :=
  m.elim (pure (none, { b with round := 0 }, t)) fun m => (fun y => (some y.1, y.2)) <$> dress T N C F b (b.round + 1) m t
def finish (i : Party) (s : Party → Seat Λ) (b : Seat Λ) (p : Part) (t : Tables Λ) : Moves T N F (Option Message × Seat Λ × Tables Λ) :=
  .ask (.inl (.inr (.inr (i, t.told T N C s b p)))) fun m => if b.round = 31 then
    (fun r => (some { tags := r.1 }, { b with round := 32 }, r.2)) <$> running T N C F (b.tagsTo N (.stored b.group)) t
  else dressed T N C F b t m
variable {T N C loads F v}
theorem step_reply (s : Seat Λ) (p : Part) (sealed tags) : s.step T N loads (.reply p sealed tags) =
    (s.view.take s.round ((p.cut N).reply 0 0 0 0 0)).elim (pure (none, none, s)) fun next => s.hear N tags (p.cut N) >>= fun ok =>
      if ¬ ok then pure (none, none, { s with round := 0 }) else (if s.round = 28 then s.gather T N else pure s.points) >>= fun x =>
        (next.via fun z => .ask (.inl z) .ret) >>= s.finish T N loads { s with points := x } (p.cut N) sealed := by
  simp only [Seat.step]
  rcases s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rfl
  · dsimp only [Option.elim]; congr 1; funext ok; split_ifs <;> rfl
theorem relay_reply (i : Party) (s : Party → Seat Λ) (t : Tables Λ) (p : Part) (sealed tags) : relay T N C F i (.reply p sealed tags) s t =
    ((s i).view.take (s i).round ((p.cut N).reply 0 0 0 0 0)).elim (pure (none, s i, t)) fun next =>
      running T N C F ((s i).hear N tags (p.cut N)) t >>= fun r => if ¬ r.1 then pure (none, { s i with round := 0 }, r.2) else
        running T N C F (next.via fun z => .ask (.inl z) .ret) r.2 >>= fun y =>
          finish T N C F i s ((s i).after (p.cut N) sealed y.1) (p.cut N) y.2 := by
  simp only [relay]
  rcases (s i).view.take (s i).round ((p.cut N).reply 0 0 0 0 0) with _ | next <;> rfl
theorem Faces.update {a b : Party → Seat Λ} (f : Faces a b) (i : Party) {x y : Seat Λ}
    (h : y.round = x.round ∧ y.hist.1 = x.hist.1 ∧ (x.round ≠ 0 → y = x.face)) : Faces (update a i x) (update b i y) := fun j => by
  by_cases e : j = i
  · subst e; simpa only [update_self] using h
  · simpa only [update_of_ne e] using f j
variable {W : World Λ} {b : Party → Seat Λ} {i : Party} {n : Bool} {g : Config (scheme F T N)} {l : List Entry}
theorem relayed_still (c : W.Core T N C v) (f : Faces W.a b) :
    Relayed T N C F v W.a b i n g l ((none, none, W.a i), W.o, W.m) ((none, b i, W.m.t.bare), (n, W.s, g, l), W.o) :=
  .inr ⟨rfl, rfl, f.update i (f i), _, W.log, _, rfl, by simpa only [update_eq_self] using c, .inl ⟨rfl, rfl⟩⟩
/-- A message, after the ideal run has sent its own. -/
theorem speak_tied {κ a w m} (sp : Speaks κ) (le : T ≤ N) (c : W.Core T N C v) (f : Faces W.a b) (r : W.Ready T N C v i κ a w)
    (k : a.round + 1 = κ) (d : Mid.Drew i κ W.m m) (e : κ ≠ 23 → m = W.m) : Exact (Relayed T N C F v W.a b i n g l)
      (lawWith (lower N C v) ((fun y => (some y.1, none, y.2)) <$> a.speak T N κ) (W.o, m)) ((unif Padded).bind fun u =>
        lawWith (game T N C loads F) (dressed T N C F a.face W.m.t.bare (some ((W.noted T N C i κ a).send T N C i κ w u).1))
          ((n, ((W.noted T N C i κ a).send T N C i κ w u).2, g, l), W.o)) := by
  simp only [dressed, Option.elim, lawWith_map, show a.face.round + 1 = κ from k, ← PMF.map_bind]
  refine .map ((sp Λ T N C loads E F v W i a w m n g l le c r d e).imp fun x _ y _ ⟨e₁, e₂, e₃, s, log, e₄, c'⟩ => .inr ?_)
  dsimp only
  rw [e₂, e₃]
  exact ⟨congrArg some e₁, rfl, f.update i ⟨rfl, rfl, fun _ => rfl⟩, s, log, g, e₄, c', .inl ⟨rfl, rfl⟩⟩
/-- The end of a step. -/
theorem finish_tied (readies : Readies) (speaks : ∀ κ, 23 ≤ κ → κ ≤ 31 → Speaks κ) (stores : Storing) (le : T ≤ N) (c : W.Core T N C v)
    (f : Faces W.a b) (hi : i ∈ honest N C) {p : Part} {sealed w} (h : W.Heard N C i (p.cut N))
    (t : Takes W.o (W.a i).view (W.a i).round ((p.cut N).reply 0 0 0 0 0) w) : Exact (Relayed T N C F v W.a b i n g l)
      (lawWith (lower N C v) ((W.a i).finish T N loads { W.a i with points := if (W.a i).round = 28 then W.s.points T N C i else (W.a i).points }
        (p.cut N) sealed w) (W.o, W.m))
      (lawWith (game T N C loads F) (finish T N C F i b ((W.a i).face.after (p.cut N) sealed w) (p.cut N) W.m.t.bare) ((n, W.s, g, l), W.o)) := by
  obtain ⟨w', t', pass, more, last⟩ := readies Λ T N C loads v W i (p.cut N) sealed w b c hi h t
  have range := t.range
  have round : W.s.round i = (W.a i).round := by have := (c.now i).round; rwa [if_neg (by omega)] at this
  show Exact _ _ (PMF.bind (game T N C loads F _ _) _)
  erw [game_reply hi t']
  rw [round, Seat.finish]
  by_cases ok : W.s.Passes T N C loads i (W.s.view i) w' (W.a i).round
  swap
  · have k : (W.a i).round ≠ 31 := fun k => ok (pass.2 (by rw [k]; trivial))
    rw [if_pos ok, if_pos (mt pass.2 ok), PMF.pure_bind]; beta_reduce
    rw [if_neg (show ¬ ((W.a i).face.after (p.cut N) sealed w).round = 31 from k)]
    exact .pure (.inr ⟨rfl, rfl, f.update i ⟨rfl, rfl, fun e => (e rfl).elim⟩, _, W.log, g, rfl,
      c.stop (by omega) _ (fun j e => update_of_ne e ..) (by simp), .inl ⟨rfl, rfl⟩⟩)
  rw [if_neg (not_not.2 ok), if_neg (not_not.2 (pass.1 ok))]
  by_cases k : (W.a i).round = 31
  · obtain ⟨rfl, rfl, r, e⟩ := last k
    rw [if_pos k, if_pos k, PMF.pure_bind]; beta_reduce
    rw [if_pos (show ((W.a i).face.after (p.cut N) sealed _).round = 31 from k), lawWith_map, lawWith_map,
      if_neg (show ¬ (W.a i).round = 28 by omega), e]
    have zero : ∀ j : Party, N ≤ j.val → r j = 0 := fun j hj => by
      cases p <;> cases e
      exact if_neg (by omega)
    refine .map ((stores Λ T N C loads E F v W i r sealed b _ c hi k (e ▸ h) zero f).imp fun x _ y _ ⟨e₁, e₂, e₃, e₄, e₅, c'⟩ => .inr ?_)
    dsimp only
    rw [e₃, e₄]
    exact ⟨congrArg some e₁, e₂, f.update i ⟨rfl, rfl, fun _ => rfl⟩, _, W.log, _, rfl, c', .inr ⟨_, rfl, rfl, congrArg some e₅, rfl⟩⟩
  · obtain ⟨e, r⟩ := more k
    rw [if_neg k, if_neg k, PMF.bind_map]
    simp only [comp_def, if_neg (show ¬ ((W.a i).face.after (p.cut N) sealed w).round = 31 from k)]
    erw [e]
    exact speak_tied (speaks _ r.round.2.1 r.round.2.2) le c f r rfl (.refl ..) fun _ => rfl
end Graupel.Keygen.Links
