import MoulinMajority.Sealed.Witness.Eval
import MoulinMajority.Sealed.Witness.CorruptStatement
/-! # The network runs a corrupt machine itself -/
noncomputable section
namespace MoulinMajority.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_via)
open MoulinMajority.Sessions (types)
variable {G : Setup} {V α : Type} {D : Form G V} (o : Tables G) {c : Party G} {s : Store G}

/-- The event is no step of c. -/
def apart (c : Party G) : Event (layered D) → Bool | .step i .. => i ≠ c | _ => true
/-- The game w with c corrupt stands for the game v in which c is a machine like the others. -/
structure Stands (c : Party G) (s : Store G) (w v : Config (layered D)) (d : Desk G V × List ℕ) : Prop where
  pub : w.log.pub = v.log.pub
  events : w.log.events = v.log.events.filter (apart c) ++ [.corrupt c]
  clean : ∀ i, ¬ v.log.Corrupt i
  others : ∀ i ≠ c, w.state i = v.state i
  own : v.state c = (s, d.1)
  runs : ∀ run, run ∈ d.2 ↔ ∃ t, v.log.Started c run t
theorem Stands.corrupt {w v : Config (layered D)} {d} (h : Stands c s w v d) (i) : w.log.Corrupt i ↔ i = c := by
  rw [Log.Corrupt, h.events, List.mem_append, List.mem_singleton]
  exact ⟨fun u => u.elim (fun u => (h.clean i (List.mem_filter.1 u).1).elim) fun u => by cases u; rfl, fun u => .inr (u ▸ rfl)⟩
theorem Stands.step {w v : Config (layered D)} {d} (h : Stands c s w v d) {i} (hi : i ≠ c) (run x y n) :
    .step i run x y n ∈ w.log.events ↔ .step i run x y n ∈ v.log.events := by
  simp [h.events, apart, hi]
theorem ran_oracles (p : Prog (Oracle G) (Oracle.Ans G) α) (w : Config (layered D)) :
    ran o (p.via fun z => (.ask (.oracle z) .ret : Net D _)) w = (eval o p, w) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
theorem ran_ask (x) (k : _ → Net D α) (w) : ran o (.ask x k) w = ran o (k (eval o ((model D).answer x w)).1) (eval o ((model D).answer x w)).2 := eval_bind ..
theorem answer_step (w : Config (layered D)) (i run x) : eval o ((model D).answer (.step i run x) w) =
    if ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then (some ((stepAt o w i x).1, []),
      ⟨w.log.add (.step i run x (stepAt o w i x).1 []), update w.state i ((w.state i).1, (stepAt o w i x).2), ()⟩) else (none, w) := by
  split_ifs with h
  · rw [Model.answer, if_pos ⟨h.1, trivial, h.2⟩, eval_bind, eval_bind, eval_link, eval_map, eval_via]
    dsimp only [eval_pure, stepAt]; unfold wants; congr!
  · rw [Model.answer, if_neg fun u => h ⟨u.1, u.2.2⟩]; rfl
theorem acts (x : Threshold.Move (layered D)) {w v : Config (layered D)} {d} (h : Stands c s w v d) :
    (ran o (acting D c s x d) w).1.1 = (eval o ((model D).answer x v)).1 ∧
      Stands c s (ran o (acting D c s x d) w).2 (eval o ((model D).answer x v)).2 (ran o (acting D c s x d) w).1.2 := by
  cases x with
  | oracle z => exact ⟨rfl, h⟩
  | ideal _ x => exact x.elim
  | corrupt i =>
    have (u : Config (layered D)) : eval o ((model D).answer (.corrupt i) u) = (none, u) := by rw [Model.answer, eval_pure, if_neg fun e => e.1]
    rw [acting.eq_def]; dsimp only
    rw [ran_ask, this, this]; exact ⟨rfl, h⟩
  | step i run x =>
    rw [answer_step, acting]
    by_cases hi : i = c
    · subst hi
      rw [if_neg (not_not.2 rfl)]
      by_cases u : x.isLeft ∧ run ∈ d.2
      · have no : ¬ (¬ v.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ v.log.Started i run t)) := fun e => let ⟨t, m⟩ := (h.runs run).1 u.2; e.2 u.1 t m
        rw [if_pos u, if_neg no]; exact ⟨rfl, h⟩
      have e : eval o ((d.1.step i D s.1 x).via (Want.real i s.2.1 s.2.2)) = stepAt o v i x := by rw [eval_via, stepAt, h.own]; rfl
      have ok : ¬ v.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ v.log.Started i run t) := ⟨h.clean i, fun l t m => u ⟨l, (h.runs run).2 ⟨t, m⟩⟩⟩
      rw [if_neg u, if_pos ok, ran_map, ran_oracles, e]
      refine ⟨rfl, h.pub, by simp [Log.add, apart, h.events], fun j m => (List.mem_cons.1 m).elim nofun (h.clean j),
        fun j u => (h.others j u).trans (update_of_ne u ..).symm, by simp only [update_self, h.own], fun r => ?_⟩
      rcases x with t | x
      · simp only [Sum.isLeft_inl, if_true, List.mem_cons, h.runs]
        refine ⟨fun u => u.elim (fun u => ⟨t, _, _, by subst u; exact .head _⟩) fun ⟨t, y, n, m⟩ => ⟨t, y, n, .tail _ m⟩, fun ⟨t, y, n, m⟩ => ?_⟩
        exact (List.mem_cons.1 m).imp (fun u => by cases u; rfl) fun m => ⟨t, y, n, m⟩
      · simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, h.runs]
        exact ⟨fun ⟨t, y, n, m⟩ => ⟨t, y, n, .tail _ m⟩, fun ⟨t, y, n, m⟩ => (List.mem_cons.1 m).elim nofun fun m => ⟨t, y, n, m⟩⟩
    · have st (t) : w.log.Started i run t ↔ v.log.Started i run t := exists₂_congr fun _ _ => h.step hi ..
      have e : stepAt o w i x = stepAt o v i x := by rw [stepAt, stepAt, h.others i hi]
      rw [if_pos hi, ran_ask, answer_step, e]
      simp only [h.corrupt, hi, h.clean i, st]
      split_ifs
      · refine ⟨rfl, h.pub, ?_, fun j m => (List.mem_cons.1 m).elim nofun (h.clean j), fun j u => ?_,
          (update_of_ne (Ne.symm hi) ..).trans h.own, fun r => (h.runs r).trans ?_⟩
        · show _ :: w.log.events = List.filter _ (_ :: _) ++ _
          rw [h.events, List.filter_cons_of_pos (by simp [apart, hi])]; rfl
        · by_cases u' : j = i
          · subst u'; simp only [ran, Prog.serve, eval_pure, Hop.eval_ret, update_self, h.others j u]
          · simp only [ran, Prog.serve, eval_pure, Hop.eval_ret, update_of_ne u', h.others j u]
        · exact ⟨fun ⟨t, y, n, m⟩ => ⟨t, y, n, .tail _ m⟩, fun ⟨t, y, n, m⟩ => (List.mem_cons.1 m).elim (fun u => by cases u; exact (hi rfl).elim) fun m => ⟨t, y, n, m⟩⟩
      · exact ⟨rfl, h⟩
theorem acted (p : Net D α) {w v : Config (layered D)} {d} (h : Stands c s w v d) :
    (ran o (p.serve (acting D c s) d) w).1.1 = (ran o p v).1 ∧ Stands c s (ran o (p.serve (acting D c s) d) w).2 (ran o p v).2 (ran o (p.serve (acting D c s) d) w).1.2 := by
  induction p generalizing w v d with
  | ret a => exact ⟨rfl, h⟩
  | draw q k ih => exact ih _ h
  | ask x k ih =>
    obtain ⟨e, h'⟩ := acts o x h
    have : ran o ((Prog.ask x k).serve (acting D c s) d) w = ran o ((k (ran o (acting D c s x d) w).1.1).serve (acting D c s) (ran o (acting D c s x d) w).1.2)
      (ran o (acting D c s x d) w).2 := ran_bind o ..
    rw [this, ran_ask, ← e]; exact ih _ h'
theorem Stands.ages {w v : Config (layered D)} {d} (h : Stands c s w v d) {g} (hg : g ≠ c) (rid) : ages w.log g rid = ages v.log g rid := by
  unfold Sealed.ages
  rw [h.events, List.filterMap_append, List.filterMap_filter]
  refine (List.append_nil _).trans (List.filterMap_congr fun e _ => ?_)
  rcases e with ⟨i, run, x, ⟨y, _ | ⟨t, r, n⟩⟩, l⟩ | i
  · simp
  · by_cases u : i = c
    · subst u; simp [apart, Ne.symm hg]
    · simp [apart, u]
  · simp [apart]
end MoulinMajority.Sealed.Seen
