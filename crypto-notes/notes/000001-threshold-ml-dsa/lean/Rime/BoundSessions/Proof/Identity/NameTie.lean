import Rime.BoundSessions.Proof.Identity.NamePar
import Rime.Proof.Identity.NameTie
open Common.Hop Rime.Keygen
namespace Rime.BoundSessions.Identity
export Rime.Identity (Todo hedged noDraw_left via_self)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Asks named via_call via_congr via_via)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (Asked plain_noDraw)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shell
variable {G : Setting} {T : Signer G} {α β : Type} (g : (z : Ora T ⊕ Keygen.Cell G) → Keygen.Below T z)
def sig (m : ℕ) : Dig := g (.inr (.sigma m))
def tie (I : List (Party G × Option (Run G))) : List (Party G × Option (Run G)) :=
  I.mapIdx fun m y => (y.1, y.2.map (Run.rename (sig g m)))
def Tied (s t : St T) : Prop := t.1.1.runs.length ≤ G.W.qRun ∧ ∃ P, s = swap (tie g t.1.1.runs) P t
variable {g}
theorem tied_of {s t : St T} (l : t.1.1.runs.length ≤ G.W.qRun) (e : s = swap (tie g t.1.1.runs) s.1.2.past t) : Tied g s t :=
  ⟨l, _, e⟩
theorem tie_length (I : List (Party G × Option (Run G))) : (tie g I).length = I.length := List.length_mapIdx ..
theorem tie_get (I : List (Party G × Option (Run G))) (m : ℕ) :
    (tie g I)[m]? = I[m]?.map fun y => (y.1, y.2.map (Run.rename (sig g m))) := List.getElem?_mapIdx
theorem tie_append (I : List (Party G × Option (Run G))) (y : Party G × Option (Run G)) :
    tie g (I ++ [y]) = tie g I ++ [(y.1, y.2.map (Run.rename (sig g I.length)))] := by
  unfold tie; rw [List.mapIdx_append]; simp
theorem tie_set (I : List (Party G × Option (Run G))) (m : ℕ) (y : Party G × Option (Run G)) :
    tie g (I.set m y) = (tie g I).set m (y.1, y.2.map (Run.rename (sig g m))) := by
  refine List.ext_getElem? fun k => ?_
  simp only [tie_get, List.getElem?_set, tie_length]
  split_ifs with h
  · subst h; simp [*]
  · rfl
  · rfl
theorem tie_countP (I : List (Party G × Option (Run G))) (i : Party G) :
    (tie g I).countP (·.1 = i) = I.countP (·.1 = i) := by
  have e : (tie g I).map Prod.fst = I.map Prod.fst := List.ext_getElem? fun k => by
    rw [List.getElem?_map, List.getElem?_map, tie_get, Option.map_map]; rfl
  have := congrArg (List.countP fun j => decide (j = i)) e
  rwa [List.countP_map, List.countP_map] at this
theorem rename_sigma (s : Dig) (a : Run G) : (a.rename s).sigma = s := by cases a <;> rfl
theorem brought_tie (t : St T) (P : List (Past G)) (m : ℕ) (r : Reply G) :
    brought (swap (tie g t.1.1.runs) P t).1.1 (.step m r) = brought t.1.1 (.step m r) := by
  cases r <;> try rfl
  simp only [brought, swap, tie_get]
  rcases t.1.1.runs[m]? with _ | ⟨i, _ | a⟩
  · rfl
  · rfl
  · cases a <;> rfl

theorem quiet_named (m : ℕ) (z : Ora T ⊕ Keygen.Cell G) (h : Quiet z) : named m z = call z := by
  rcases z with z | z
  · rfl
  · cases z <;> first | exact h.elim | (rename_i x; cases x <;> first | exact h.elim | rfl)
theorem quiet_early (m : ℕ) (z : Ora T ⊕ Keygen.Cell G) (h : Quiet z) : early m z = call z := by
  rcases z with (x | _ | _ | _) | z <;> (try cases x) <;> first | exact h.elim | rfl
theorem via_named (m : ℕ) {p : Keygen.Low T α} (h : Keygen.Asks Quiet p) : p.via (named m) = p :=
  (via_congr (quiet_named m) h).trans (via_self p)
theorem via_early (m : ℕ) {p : Keygen.Low T α} (h : Keygen.Asks Quiet p) : p.via (early m) = p :=
  (via_congr (quiet_early m) h).trans (via_self p)
theorem noDraw_named (m : ℕ) (z : Ora T ⊕ Keygen.Cell G) : NoDraw (named m z) := by unfold named; split <;> exact noDraw_call _
theorem noDraw_early (m : ℕ) (z : Ora T ⊕ Keygen.Cell G) : NoDraw (early m z) := by
  unfold early; split
  · split_ifs
    exacts [fun _ _ => trivial, noDraw_call _]
  · exact noDraw_call _
variable (g) in
def seen (τ : Route T) (i : Party G) (z : Ora T) : z.Ans := Hop.eval g ((Keygen.priv i z).via τ)
theorem eval_seen (τ : Route T) (i : Party G) (p : X T α) : Hop.eval g ((p.via (Keygen.priv i)).via τ) = Hop.eval (seen g τ i) p := by
  rw [Keygen.via_via, eval_via]; rfl
theorem seen_tame (m : ℕ) (i : Party G) (z : Ora T) (h : Tame z) : seen g (named m) i z = seen g (early m) i z := by
  unfold seen; rw [via_named m (quiet_priv i z h), via_early m (quiet_priv i z h)]
theorem early_draw {m : ℕ} (h : m < G.W.qRun) (s U : Dig) (x : DrawName G) :
    Hop.eval g (early (T := T) m (.inl (.h (.draw s U x)))) = g (.inl (.h (.draw (sig g m) U x))) := by
  simp only [early, if_pos h]; rfl
theorem seen_draw {m : ℕ} (h : m < G.W.qRun) (i : Party G) (s U : Dig) (x : DrawName G) :
    seen g (named m) i (.h (.draw (sig g m) U x)) = seen g (early m) i (.h (.draw s U x)) :=
  ((eval_bind g (early (T := T) m (.inl (.h (.draw s U x)))) _).trans (early_draw h s U x)).symm
theorem noDraw_todo (p : Description G) (i : Party G) (a : Run G) (r : Reply G) : NoDraw (todo (T := T) p i a r).run := by
  have := plain_noDraw (pl_plan (T := T) p i a r)
  rw [plan_todo] at this
  exact noDraw_left (p := (todo p i a r).run) this
theorem noDraw_opened (i : Party G) (pid s : Dig) : NoDraw (opened (T := T) i pid s).run := by
  have b {β} {x : Point G} {f : x.Ans → Y T β} (h : ∀ a, NoDraw (f a).run) : NoDraw (H x >>= f).run :=
    noDraw_optionBind (fun _ => trivial) h
  exact b fun _ => b fun _ => b fun _ => b fun _ => noDraw_optionBind (noDraw_optionMapM fun _ =>
    noDraw_optionBind (noDraw_optionMapM fun _ _ => trivial) fun _ _ => trivial) fun _ => trivial
theorem noDraw_stepped (p : Description G) (m : ℕ) (i : Party G) (a : Run G) (r : Reply G) (t : St T) : NoDraw (stepped p m i a r t) := by
  refine noDraw_bind (noDraw_via (noDraw_todo p i a r) (noDraw_priv i)) fun y => noDraw_bind ?_ fun j => noDraw_map _ ?_
  · rcases y with _ | ⟨_ | _, _⟩ <;> first | exact fun _ => trivial | trivial
  · cases (job t.2.1 (t.1.1.vk i) i (j.map (·.1)) t.2.2).1.1
    exacts [noDraw_via (plain_noDraw (pl_spill ..)) (noDraw_priv i), trivial]

def renJob (s : Dig) : Job G.W.identity (Next G) × Dig → Job G.W.identity (Next G) × Dig
  | (.done b, d) => (.done (renNext s b), d)
  | (.sign c m rnd k, d) => (.sign c m rnd (renNext s ∘ k), d)
theorem drawn_eq {m : ℕ} (h : m < G.W.qRun) (s : Dig) (y : Option (Todo G.W.identity (Next G) × Dig)) :
    Hop.eval g ((drawn (sig g m) (y.map (renTodo (sig g m)))).via (named m)) =
      (Hop.eval g ((drawn (T := T) s y).via (early m))).map (renJob (sig g m)) := by
  rcases y with _ | ⟨b | ⟨c, d, U, k⟩, e⟩
  · rfl
  · rfl
  · simp only [drawn, Hop.via_bind, eval_bind, Keygen.base, Keygen.via_call, early_draw h]; rfl
theorem job_ren (s : Dig) (x vk i) (j : Option (Job G.W.identity (Next G) × Dig)) (L : Asked G) :
    job x vk i ((j.map (renJob s)).map (·.1)) L =
      let o := job x vk i (j.map (·.1)) L; ((o.1.1.map (renNext s), o.1.2), o.2) := by
  rcases j with _ | ⟨b | ⟨c, d, U, k⟩, e⟩
  · rfl
  · rfl
  · simp only [Option.map_some, renJob, job]
    split_ifs
    · rw [Option.map_map]
    · rfl
theorem stepped_tied {t : St T} (ht : t.1.1.runs.length ≤ G.W.qRun) (P) {m : ℕ} (hm : m < t.1.1.runs.length) (p : Description G)
    (i : Party G) (a : Run G) (r : Reply G) :
    let u := Hop.eval g ((stepped p m i (a.rename (sig g m)) r (swap (tie g t.1.1.runs) P t)).via (named m))
    let v := Hop.eval g ((stepped p m i a r t).via (early m))
    u.1 = v.1 ∧ Tied g u.2 v.2 := by
  have h := hm.trans_le ht
  have e := ev_todo (p := p) (i := i) (seen_tame (g := g) m i) a r fun U x => seen_draw h i _ U x
  have e' := ev_spill (i := i) (seen_tame (g := g) m i) a r fun U x => seen_draw h i _ U x
  unfold Ev at e e'
  simp only [stepped, Hop.via_bind, eval_bind, eval_seen, e, rename_sigma, drawn_eq h a.sigma, settle, Hop.via_map, eval_map]
  generalize Hop.eval g ((drawn a.sigma (Hop.eval (seen g (early m) i) (todo p i a r).run)).via (early m)) = j
  have k := job_ren (sig g m) t.2.1 (t.1.1.vk i) i j t.2.2
  change job (swap (tie g t.1.1.runs) P t).2.1 ((swap (tie g t.1.1.runs) P t).1.1.vk i) i _ (swap (tie g t.1.1.runs) P t).2.2 = _ at k
  rw [k]
  generalize job t.2.1 (t.1.1.vk i) i (j.map (·.1)) t.2.2 = o
  obtain ⟨⟨o, l⟩, L⟩ := o
  refine ⟨?_, tied_of ((List.length_set ..).trans_le ht) ?_⟩
  · cases o with
    | none => exact (eval_seen ..).trans (e'.trans ((Option.map_id_apply ..).trans (eval_seen ..).symm))
    | some x => rfl
  · simp only [moved, swap, tie_set]
    cases o <;> rfl
theorem started_tied {t : St T} (P) {i : Party G} (h : May i t) (p : Description G) {F F' : Option (Message G) × St T → ENNReal}
    (hF : ∀ r s t, Tied g s t → F (r, s) ≤ F' (r, t)) :
    avg (fixed g ((started p i (swap (tie g t.1.1.runs) P t)).via (named t.1.1.runs.length))) F ≤
      avg (fixed g ((started p i t).via (early t.1.1.runs.length))) F' := by
  have hm := h.2.2.1
  show avg (PMF.bind _ _) F ≤ avg (PMF.bind _ _) F'
  rw [avg_bind, avg_bind]
  refine avg_le_avg fun r _ => ?_
  show avg (fixed g ((_ <$> (opened i _ (sig g _)).run.via (Keygen.priv i)).via (named _))) F ≤
    avg (fixed g ((_ <$> (opened i _ _).run.via (Keygen.priv i)).via (early _))) F'
  rw [fixed_eval g (noDraw_via (noDraw_map _ (noDraw_via (noDraw_opened _ _ _) (noDraw_priv i))) (noDraw_named _)),
    fixed_eval g (noDraw_via (noDraw_map _ (noDraw_via (noDraw_opened _ _ _) (noDraw_priv i))) (noDraw_early _)), avg_pure, avg_pure,
    Hop.via_map, Hop.via_map, eval_map, eval_map, eval_seen, eval_seen,
    ev_opened (seen_tame (g := g) _ i) fun U x => seen_draw hm i _ U x]
  generalize Hop.eval (seen g (early t.1.1.runs.length) i) (opened i _ _).run = o
  have e : (o.map fun y => (y.1, y.2.rename (sig g t.1.1.runs.length))).map (·.1) = o.map (·.1) := by cases o <;> rfl
  rw [e]
  refine hF _ _ _ (tied_of (by simpa [swap] using hm) ?_)
  simp only [swap, tie_append]
  cases o <;> rfl
end Rime.BoundSessions.Identity
