import Refine.Seed.Proof.SessionTop.CarriesCounts

/-! # The wrapper's calls under the game with a real KEM, and the state that it follows -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop Refine.Seed.Session.Proof
open _root_.Seed.Session (Member Body Ctx Step Inbox Post Part Joins Dealing File dom members runOf reopens checked
  nodes)
open _root_.Seed.Session.Frame (Safe)
open _root_.Seed.Session.Real (Draws In Secrets Tab Read Counts Parses Signed joinList KCall State answerAt step askKem
  withSecrets cut)

theorem checked_congr {F S U V P : Type} [Field F] {p : _root_.Seed.Setup F S U V P} {τ : _root_.Seed.Session.Types}
    {q q' : _root_.Seed.Session.Plan p τ} {e e' : _root_.Seed.Session.Env p τ} {m m' : Member p τ} {i j d κ r}
    (h1 : e'.stream (runOf q' e' m') i j κ = e.stream (runOf q e m) i j κ) (h2 : nodes q' e' m' i = nodes q e m i)
    (h3 : q'.check = q.check) (h4 : e'.weigh (runOf q' e' m') i d.1 = e.weigh (runOf q e m) i d.1) :
    checked q' e' m' i j d κ r = checked q e m i j d κ r := by
  unfold checked
  dsimp only
  rw [h1, h2, h3, h4]

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {vk : Pr ⊕ Party → Vk} {T : Posts} {π : Pr}
  (real : Bool) (x : Secrets (frame st G)) (z : Z st G)

/-- The game with a real KEM as a host on its state. -/
def kS (k : KCall (frame st G) Dig) (σ : State (secured x) Dig) : k.Reply Key × State (secured x) Dig :=
  (answerAt (secured x) real z σ k, match k with | .game u => step (z.to _) σ Safe (u.to _) | _ => σ)
def learnH (l : List (In (frame st G) Dig)) (z' : Z st G) : Z st G :=
  { z' with hash := fun i => if i ∈ l then z.hash i else z'.hash i }
def learnS (l : List (Dig × F × F × Key)) (z' : Z st G) : Z st G :=
  { z' with stream := fun r i j κ => if (r, i, j, κ) ∈ l then z.stream r i j κ else z'.stream r i j κ }
def learnW (l : List (Dig × F × (F → Option Dig))) (z' : Z st G) : Z st G :=
  { z' with weigh := fun r i d => if (r, i, d) ∈ l then z.weigh r i d else z'.weigh r i d }
/-- No input names a run. -/
def NoRun (l : List (In (frame st G) Dig)) : Prop := ∀ i ∈ l, ∀ r, i ≠ .run r

variable {real x z} {σ : State (secured x) Dig}
theorem kS_hash {i : In (frame st G) Dig} (h : ∀ r, i ≠ .run r) : kS real x z (.game (.hash i)) σ = (z.hash i, σ) := by
  cases i <;> first | rfl | exact absurd rfl (h _)
theorem ev_hashes {l : List (In (frame st G) Dig)} (hl : NoRun l) (z' : Z st G) :
    ev (kS real x z) (hashes l z') σ = (learnH z l z', σ) := by
  induction l generalizing z' with
  | nil => simp only [hashes, learnH, List.not_mem_nil, if_false]; rfl
  | cons i l ih =>
    rw [hashes, ev_bind, askKem, ev_call, kS_hash (hl i (List.mem_cons_self ..)),
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
    unfold learnH
    dsimp only
    congr 2
    funext j
    by_cases c : j ∈ l
    · simp [c]
    · by_cases e : j = i
      · subst e; simp
      · simp [c, e]
theorem ev_streams (l : List (Dig × F × F × Key)) (z' : Z st G) :
    ev (kS real x z) (streams l z') σ = (learnS z l z', σ) := by
  induction l generalizing z' with
  | nil => simp only [streams, learnS, List.not_mem_nil, if_false]; rfl
  | cons u l ih =>
    rw [streams, ev_bind, askKem, ev_call]
    refine (ih _).trans ?_
    unfold learnS
    dsimp only
    congr 2
    funext r i j κ
    by_cases c : (r, i, j, κ) ∈ l
    · simp [c]
    · by_cases e : (r, i, j, κ) = u
      · subst e; rw [if_neg c, if_pos rfl, if_pos (List.mem_cons_self ..)]; rfl
      · simp [c, e]
theorem ev_weighs (l : List (Dig × F × (F → Option Dig))) (z' : Z st G) :
    ev (kS real x z) (weighs l z') σ = (learnW z l z', σ) := by
  induction l generalizing z' with
  | nil => simp only [weighs, learnW, List.not_mem_nil, if_false]; rfl
  | cons u l ih =>
    rw [weighs, ev_bind, askKem, ev_call]
    refine (ih _).trans ?_
    unfold learnW
    dsimp only
    congr 2
    funext r i d
    by_cases c : (r, i, d) ∈ l
    · simp [c]
    · by_cases e : (r, i, d) = u
      · subst e; rw [if_neg c, if_pos rfl, if_pos (List.mem_cons_self ..)]; rfl
      · simp [c, e]
theorem plain_hashes (l : List (In (frame st G) Dig)) (z' : Z st G) : Plain (hashes l z') := by
  induction l generalizing z' with
  | nil => trivial
  | cons i l ih => exact fun _ => ih _
theorem plain_streams (l : List (Dig × F × F × Key)) (z' : Z st G) : Plain (streams l z') := by
  induction l generalizing z' with
  | nil => trivial
  | cons i l ih => exact fun _ => ih _
theorem plain_weighs (l : List (Dig × F × (F → Option Dig))) (z' : Z st G) : Plain (weighs l z') := by
  induction l generalizing z' with
  | nil => trivial
  | cons i l ih => exact fun _ => ih _
theorem plain_follow (z' : Z st G) (m ek r i) : Plain (follow z' m π ek r i) :=
  (plain_hashes _ _).bind fun _ => (plain_streams _ _).bind fun _ => (plain_weighs _ _).bind fun _ => trivial

variable (z) in
/-- What z' holds truly, z'' holds truly. -/
def Keeps (z' z'' : Z st G) : Prop := ∀ i, z'.hash i = z.hash i → z''.hash i = z.hash i
theorem Keeps.trans {z₁ z₂ z₃ : Z st G} (h : Keeps z z₁ z₂) (h' : Keeps z z₂ z₃) : Keeps z z₁ z₃ :=
  fun i e => h' i (h i e)
theorem Keeps.knows {z₁ z₂ : Z st G} (h : Keeps z z₁ z₂) {l} (hk : Knows z z₁ l) : Knows z z₂ l :=
  fun i hi => h i (hk i hi)
theorem keeps_learn (l) (z' : Z st G) : Keeps z z' (learnH z l z') := fun i e => by
  show (if i ∈ l then _ else _) = _
  split_ifs
  · rfl
  · exact e
theorem knows_learn (l) (z' : Z st G) : Knows z (learnH z l z') l := fun _ hi => if_pos hi
theorem noRun_marks : NoRun (marks st G) := by
  intro i hi r e
  subst e
  simp [marks] at hi
theorem noRun_post {z' : Z st G} {m c j head} : NoRun (postIn vk z' m c j head).toList := by
  intro i hi r e
  subst e
  have hi := Option.mem_toList.1 hi
  unfold postIn at hi
  dsimp only at hi
  split_ifs at hi <;> split at hi <;> cases hi
theorem partIn_ne {m : Member (model st) (τ st G)} {b r} : partIn m b ≠ .run r := by
  unfold partIn
  dsimp only
  split_ifs
  · nofun
  · nofun
  · nofun
  all_goals rcases unpackF b _ with _ | l <;> nofun
theorem noRun_entries {z' : Z st G} {m c b} : NoRun (entryInputs vk z' m c b) := by
  intro i hi r
  obtain ⟨e, -, hi⟩ := List.mem_flatMap.1 hi
  rcases List.mem_append.1 hi with hi | hi
  · exact noRun_post i hi r
  · rw [List.mem_singleton.1 hi]; exact partIn_ne
theorem noRun_parts {m : Member (model st) (τ st G)} {l : List (List ℕ)} : NoRun (l.map (partIn m)) := by
  intro i hi r
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hi
  exact partIn_ne

open _root_.Seed.Session.Real (plan env) in
theorem follow_spec (hn : st.n.val ≤ 128) {m m' m₁ : Member (model st) (τ st G)} {i y} {z' : Z st G} {J}
    (near : Near m m') (ht : Tidy vk m)
    (h : _root_.Seed.Session.round (plan (w := secured x) (z.to _)) (env (w := secured x) (z.to _) π J) m i =
      some (m₁, y))
    (hr : m.last ≠ none → m.last ≠ some .join → z'.hash (.run ((), m.joins)) = z.hash (.run ((), m.joins))) :
    ∃ z'' m'', ev (kS real x z) (follow z' m' π ((secured x).ek (.inl π)) (digestOf G (_root_.Seed.Session.context
      (plan (w := secured x) (z.to _)) (env (w := secured x) (z.to _) π m.joins) m)) i) σ = ((z'', m''), σ) ∧
      Keeps z z' z'' ∧ Near m₁ m'' := by
  generalize hc : digestOf G _ = c
  have hc' : m.last = some .state ∨ m.last = some .answer → c = z.hash (.run ((), m.joins)) := fun l => by
    rw [← hc]
    unfold _root_.Seed.Session.context
    rcases l with l | l <;> rw [l] <;> rfl
  unfold follow
  dsimp only
  generalize hh : (if m'.last = some Step.state ∨ m'.last = some Step.answer then present (parties st) m'.held else []) =
    held
  generalize ha : List.flatMap _ held = again
  rw [ev_bind, ev_hashes, ev_bind, ev_streams, ev_bind, ev_weighs, ev_pure]
  swap
  · intro u hu r e
    subst e
    simp at hu
  dsimp only
  generalize hz : learnW z _ (learnS z _ (learnH z _ z')) = z''
  have keep : Keeps z z' z'' := by rw [← hz]; exact keeps_learn _ z'
  have run : m.last ≠ none → m.last ≠ some .join → z''.hash (.run ((), m'.joins)) = z.hash (.run ((), m.joins)) :=
    fun a b => by rw [near.joins]; exact keep _ (hr a b)
  have mem : m.last = some .state ∨ m.last = some .answer → ∀ k d, m.held k = some d → ∃ d', (k, d') ∈ held ∧ d'.1 = d.1 :=
    fun l k d hd => by
      obtain ⟨hd', rfl, e⟩ := near
      have e := e k
      rw [hd] at e
      obtain ⟨d', e1, e2⟩ := Option.map_eq_some_iff.1 e
      refine ⟨d', ?_, e2⟩
      rw [← hh, if_pos l]
      exact mem_present.2 ⟨(mem_parties hn).2 (ht.2.1 k (by rw [hd]; rfl)), e1⟩
  obtain ⟨r, hr', near'⟩ := round_near (q := plan (w := secured x) (z.to _)) (e := env (w := secured x) (z.to _) π J)
    (q' := plan (w := withSecrets (frame st G) (fun _ => 0, fun _ => 0, fun _ _ _ _ => 0)
      ⟨fun s => ((secured x).ek (.inl π), s), (kem G).encaps, fun _ _ => 0⟩) (z''.to _))
    (e' := env (w := withSecrets (frame st G) (fun _ => 0, fun _ => 0, fun _ _ _ _ => 0)
      ⟨fun s => ((secured x).ek (.inl π), s), (kem G).encaps, fun _ _ => 0⟩) (z''.to _) π
      (if m'.last = some .join then joinList (w := frame st G) () i else m'.joins))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ near h
    (fun l => run (by rcases l with l | l <;> simp [l]) (by rcases l with l | l <;> simp [l]))
    (fun l k d hd => by
      obtain ⟨d', h1, h2⟩ := mem (.inl l) k d hd
      show z''.hash (.id (z.hash (.run ((), m.joins))) k d.1) = z.hash (.id (z.hash (.run ((), m.joins))) k d.1)
      rw [← hz, ← hc' (.inl l), ← h2]
      exact if_pos (List.mem_append_left _ (List.mem_map.2 ⟨_, h1, rfl⟩)))
    (fun l k j d hd => by
      obtain ⟨d', h1, h2⟩ := mem (.inr l) k d hd
      have e0 := run (by simp [l]) (by simp [l])
      unfold reopens
      rw [near.joins]
      refine exists_congr fun a => exists_congr fun u => exists_congr fun v => exists_congr fun r =>
        exists_congr fun κ => and_congr_right fun hi => and_congr_right fun hj => and_congr_right fun hk => ?_
      have ag : (k, j, (kem G).encaps κ.1 r.1, r.2) ∈ again := by
        rw [← ha]
        refine List.mem_flatMap.2 ⟨_, h1, ?_⟩
        dsimp only
        rw [hi]
        refine List.mem_filterMap.2 ⟨(j, r), mem_present.2 ⟨(mem_parties hn).2 (ht.1 j (by rw [hk]; rfl)), hj⟩, ?_⟩
        rw [near.joins, hk]; rfl
      refine and_congr (Eq.congr_left ?_) (iff_of_eq (congrArg (fun o => Option.isSome o = true)
        (checked_congr ?_ ?_ rfl ?_)))
      · show z''.hash (.part (some (((kem G).encaps κ.1 r.1).1, r.2))) =
          z.hash (.part (some (((kem G).encaps κ.1 r.1).1, r.2)))
        rw [← hz]
        exact if_pos (List.mem_append_right _ (List.mem_map.2 ⟨_, ag, rfl⟩))
      · show z''.stream (z''.hash (.run ((), m'.joins))) k j ((kem G).encaps κ.1 r.1).2 =
          z.stream (z.hash (.run ((), m.joins))) k j ((kem G).encaps κ.1 r.1).2
        rw [e0, ← hz, ← hc' (.inr l)]
        exact if_pos (List.mem_map.2 ⟨_, ag, rfl⟩)
      · unfold nodes members
        rw [near.joins]
        rfl
      · show z''.weigh (z''.hash (.run ((), m'.joins))) k (cut (p := model st) () d.1.1) =
          z.weigh (z.hash (.run ((), m.joins))) k (cut (p := model st) () d.1.1)
        rw [e0, ← hz, ← hc' (.inr l), ← h2]
        exact if_pos (List.mem_map.2 ⟨_, h1, rfl⟩))
  refine ⟨z'', _, rfl, keep, ?_⟩
  rw [Option.mem_def.1 hr']
  exact near'

end Refine.Seed.SessionTop.Proof.Wrap
