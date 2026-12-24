import Seed.Proof.SessionDigestsDown
/-! # One round on digests is the image of one round on objects -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  {c : Code w Dg} {z : w.Draws Y} {z' : Draws w Dg Y} {π : Pr} {m : Member p w.τ} {x : Inbox p w.τ}
  {J : Joins (F := F) w.τ}

/-- The posts that a member has fixed lie in the committee and carry no label of an unknown post. -/
structure Neat (s : S) (m : Member p w.τ) : Prop where
  held : ∀ i d o, m.held i = some (d, o) → i ∈ p.committee s ∧ d.1 0 = none
  counted : ∀ i d, m.counted i = some d → i ∈ p.committee s ∧ d.1 0 = none
  files : ∀ j y, m.files j = some y → j ∈ p.committee s

theorem dgId_neat {h : In w Dg → Dg} {r i} {d : Dealing (F := F) w.τ} (hd : d.1 0 = none) :
    dgId c h (r, i, d) = h (inId c h r i d) := by simp only [dgId, hd]; rfl
theorem countedCtx_dg (hn : ∀ i d, m.counted i = some d → i ∈ p.committee (w.attempt π) ∧ d.1 0 = none) :
    countedCtx (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) = z'.hash (inCounted c z'.hash (countedCtx
          w.plan (w.env z π) m)) := by
  unfold countedCtx inCounted
  refine congrArg z'.hash (congrArg _ (funext fun i => ?_))
  change ((m.counted i).map (dgD c z'.hash (w.attempt π))).map (fun d => z'.hash (.id (z'.hash (.run ((w.attempt π),
        m.joins))) i d)) =
    if i ∈ p.committee (w.attempt π) then ((m.counted i).map fun d => (((w.attempt π), m.joins), i, d)).map (dgId c
          z'.hash) else none
  cases hd : m.counted i with
  | none => simp
  | some d =>
    rw [if_pos (hn i d hd).1]
    exact congrArg some (dgId_neat (hn i d hd).2).symm
theorem echoCtx_dg (hn : ∀ i d, m.counted i = some d → i ∈ p.committee (w.attempt π) ∧ d.1 0 = none)
    (hf : ∀ j y, m.files j = some y → j ∈ p.committee (w.attempt π)) :
    echoCtx (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) = dgEchoed c z'.hash (echoCtx w.plan (w.env z π) m)
          := by
  unfold echoCtx dgEchoed inEchoed
  rw [countedCtx_dg (z := z) hn]
  refine if_congr ?_ rfl (congrArg z'.hash (congrArg _ (funext fun j => ?_)))
  · change ((fun j => (m.files j).map _) = _) ↔ (fun j => (m.files j).map _) = _
    simp only [funext_iff, Option.map_eq_none_iff]
  · change (m.files j).map (fun y => z'.hash (inFile c z'.hash (countedCtx w.plan (w.env z π) m) j y)) =
      if j ∈ p.committee (w.attempt π) then ((m.files j).map fun y => (countedCtx w.plan (w.env z π) m, j, y)).map
        (fun y => z'.hash (inFile c z'.hash (countedCtx w.plan (w.env z π) m) j y.2.2)) else none
    cases hd : m.files j with
    | none => simp
    | some y => rw [if_pos (hf j y hd)]; rfl
theorem context_dg (hn : Neat (w.attempt π) m) :
    context (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) = dgCtx c z'.hash (context w.plan (w.env z π) m) :=
          by
  unfold context
  rw [countedCtx_dg (z := z) hn.counted, echoCtx_dg (z := z) hn.counted hn.files]
  rw [show (dgM c z'.hash (w.attempt π) m).last = m.last from rfl]
  rcases m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- The tests of equality on digests that the round makes agree with those on objects. -/
structure Reflects (c : Code w Dg) (z : w.Draws Y) (z' : Draws w Dg Y) (π : Pr) (m : Member p w.τ)
    (x : Inbox p w.τ) : Prop where
  neat : Neat (w.attempt π) m
  deal : ∀ i d a b, x i = some (.deal d, a, b) → d.1 0 = none ∧ Weighs c z z' (w.attempt π, m.joins) i d.1 ∧
    ∀ y ∈ a, (z'.hash (.part (some y)) = dgHdr c z'.hash (w.attempt π) d.1 (w.point π) ↔ some y = d.1 (w.point π))
  held : ∀ i d o, m.held i = some (d, o) → Weighs c z z' (w.attempt π, m.joins) i d.1 ∧
    (∀ j y a, x j = some (.state y, a) → ∀ b id, y i = some (b, id) →
      (dgId c z'.hash id = z'.hash (inId c z'.hash (w.attempt π, m.joins) i d) → id = ((w.attempt π, m.joins), i, d)))
            ∧
    ∀ y a, x i = some (.answer y, a) → ∀ j ∈ p.committee (w.attempt π), ∀ r ∈ y j, ∀ κ ∈ m.joins j,
      (z'.hash (.part (some ((w.base.kem.encaps κ.1 r.1).1, r.2))) = dgHdr c z'.hash (w.attempt π) d.1 j ↔
        some ((w.base.kem.encaps κ.1 r.1).1, r.2) = d.1 j)
  slice : ∀ i y a b, x i = some (.spread (some y), a, b) →
    ∀ u ∈ b, (z'.hash (.slice (some u)) = dgSl c z'.hash (w.attempt π) y.1 (w.point π) ↔ some u = y.1 (w.point π))

theorem receive_dg (ht : Tables z z' ((w.attempt π), m.joins)) (hr : Reflects c z z' π m x) (i : F) :
    receive (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) i =
      (receive w.plan (w.env z π) m x i).map fun a => ((dgD c z'.hash (w.attempt π) a.1.1, a.1.2), a.2) := by
  unfold receive dgX
  rcases hx : x i with _ | ⟨b, a, u⟩
  · rfl
  cases b with
  | deal d =>
    obtain ⟨-, h2, h3⟩ := hr.deal i d a u hx
    simp only [Option.map_some, dgB]
    by_cases h1 : i ∉ members (w.env z π) m
    · rw [if_pos h1, if_pos (show i ∉ members (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) from h1)]; rfl
    rw [if_neg h1, if_neg (show ¬ i ∉ members (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) from h1)]
    by_cases h4 : i = (w.env z π).me
    · rw [if_pos h4, if_pos (show i = (env z' π m.joins).me from h4), sharing_dg ht]; rfl
    rw [if_neg h4, if_neg (show ¬ i = (env z' π m.joins).me from h4)]
    cases a with
    | none => rfl
    | some y =>
      by_cases h5 : w.plan.part (some y) = d.1 (w.env z π).me
      · have h6 : (plan z').part (some y) = (dgD c z'.hash (w.attempt π) d).1 (env z' π m.joins).me := (h3 y rfl).2 h5
        simp only [Option.filter_some, h5, h6, decide_true, if_true]
        rw [checked_dg ht h2]
        rfl
      · have h6 : ¬ (plan z').part (some y) = (dgD c z'.hash (w.attempt π) d).1 (env z' π m.joins).me := fun a => h5
            ((h3 y rfl).1 a)
        simp only [Option.filter_some, h5, h6, decide_false, Bool.false_eq_true, if_false]
        rfl
  | _ => rfl
theorem said_dg (hr : Reflects c z z' π m x) {i d o} (hd : m.held i = some (d, o)) (b : Bool) :
    said (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) i (dgD c z'.hash
          (w.attempt π) d) b = said w.plan (w.env z π) m x i d b := by
  unfold said
  refine filter_congr fun j _ => ⟨fun ⟨y, a, u, h1, h2⟩ => ?_, fun ⟨y, a, u, h1, h2⟩ => ?_⟩
  · obtain ⟨⟨b', a'⟩, hx, e⟩ := Option.map_eq_some_iff.1 h1
    cases b' <;> cases e
    rename_i y'
    beta_reduce at h2
    rw [if_pos (hr.neat.held i d o hd).1] at h2
    obtain ⟨⟨b', id⟩, hy, e⟩ := Option.map_eq_some_iff.1 h2
    have e1 : b' = b := congrArg Prod.fst e
    exact ⟨y', _, _, hx, by rw [hy, e1, (hr.held i d o hd).2.1 j y' _ hx _ _ hy (congrArg Prod.snd e)]; rfl⟩
  · refine ⟨_, a, u, by rw [dgX, h1]; rfl, ?_⟩
    rw [if_pos (hr.neat.held i d o hd).1, h2]
    exact congrArg (fun t => some (b, t)) (dgId_neat (hr.neat.held i d o hd).2)
theorem reopens_dg (ht : Tables z z' ((w.attempt π), m.joins)) (hr : Reflects c z z' π m x) {i j d o}
    (hd : m.held i = some (d, o)) (hj : j ∈ p.committee (w.attempt π)) :
    reopens (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) i j (dgD c
          z'.hash (w.attempt π) d) ↔ reopens w.plan (w.env z π) m x i j d := by
  obtain ⟨h1, -, h3⟩ := hr.held i d o hd
  unfold reopens
  simp only [checked_dg ht h1]
  refine ⟨fun ⟨y, a, u, r, κ, e1, e2, e3, e4, e5⟩ => ?_, fun ⟨y, a, u, r, κ, e1, e2, e3, e4, e5⟩ => ?_⟩
  · obtain ⟨⟨b', a'⟩, hx, e⟩ := Option.map_eq_some_iff.1 e1
    cases b' <;> cases e
    exact ⟨_, _, _, r, κ, hx, e2, e3, (h3 _ _ hx j hj r e2 κ e3).1 e4, e5⟩
  · exact ⟨y, a, u, r, κ, by rw [dgX, e1]; rfl, e2, e3, (h3 _ _ e1 j hj r e2 κ e3).2 e4, e5⟩

/-- The member with the dealers fixed from the tally. -/
def fixM {τ : Types} (s : S) (m : Member p τ) : Member p τ :=
  { m with counted := fun i => ((m.held i).map (·.1)).filter fun _ => p.T s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅ }
theorem settle_fixM {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ) : settle q e m =
    if #(dealers e (fixM e.s m)) < p.T e.s then none else if missing e (fixM e.s m) = ∅ then
      plain { fixM e.s m with last := some .echo } (.echoed (echoCtx q e (fixM e.s m))) .echo
    else plain { fixM e.s m with last := some .file } (.counted (countedCtx q e (fixM e.s m)))
      (.file (fileOf q e (fixM e.s m))) := rfl
theorem fixM_neat {s : S} (hn : Neat s m) : Neat s (fixM s m) := ⟨hn.held, fun i d h => by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1
  exact hn.held i a.1 a.2 ha, hn.files⟩
theorem settle_dg (ht : Tables z z' ((w.attempt π), m.joins)) (hn : Neat (w.attempt π) m) :
    settle (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) = dgOut c z'.hash (w.attempt π) (settle w.plan
          (w.env z π) m) := by
  have e : fixM (w.attempt π) (dgM c z'.hash (w.attempt π) m) = dgM c z'.hash (w.attempt π) (fixM (w.attempt π) m) :=
        by
    simp only [dgM, fixM, Member.mk.injEq, true_and, and_true]
    funext i
    cases m.held i with
    | none => rfl
    | some a =>
      by_cases h : p.T (w.attempt π) ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅ <;> simp only [Option.map_some,
            Option.filter_some, h] <;> simp
  have hc := fixM_neat hn
  rw [settle_fixM, settle_fixM, show (env z' π m.joins).s = (w.attempt π) from rfl, show (w.env z π).s = (w.attempt π)
        from rfl, e, dealers_dg (z := z),
    missing_dg (z := z), echoCtx_dg (z := z) hc.counted hc.files, countedCtx_dg (z := z) hc.counted,
    show fileOf (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) (fixM (w.attempt π) m)) = _ from fileOf_dg
          (m := fixM (w.attempt π) m) ht]
  split_ifs <;> rfl

theorem receive_deal {τ : Types} {q : Plan p τ} {e : Env p τ} {m : Member p τ} {x : Inbox p τ} {i a}
    (h : receive q e m x i = some a) : i ∈ members e m ∧ ∃ b, x i = some (.deal a.1.1, b) := by
  unfold receive at h
  split at h
  · rename_i d part c hx
    split_ifs at h with h1 h2
    · cases h; exact ⟨h1, _, hx⟩
    · split at h <;> cases h <;> exact ⟨h1, _, hx⟩
  · cases h
theorem state_dg (ht : Tables z z' ((w.attempt π), m.joins)) (hr : Reflects c z z' π m x) :
    state (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = dgOut c
          z'.hash (w.attempt π) (state w.plan (w.env z π) m x) := by
  unfold state
  simp only [receive_dg ht hr]
  refine congrArg some (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
  · simp only [dgM, Member.mk.injEq, true_and, and_true]
    funext i
    cases receive w.plan (w.env z π) m x i <;> rfl
  · refine congrArg Body.state (funext fun i => ?_)
    beta_reduce
    cases ha : receive w.plan (w.env z π) m x i with
    | none => simp
    | some a =>
      obtain ⟨h1, ⟨u, v⟩, h2⟩ := receive_deal ha
      rw [if_pos (show i ∈ p.committee (w.attempt π) from (mem_filter.1 h1).1)]
      rcases a with ⟨a, _ | b⟩
      · rfl
      · exact congrArg (fun t => some (b, t)) (dgId_neat (hr.deal i _ u v h2).1).symm
/-- The member with the statements counted. -/
def tallyM {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : Member p τ :=
  { m with tally := fun i => match m.held i with
    | some d => (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i) | none => (0, ∅) }
theorem answer_tallyM {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : answer q e m x =
    if ∀ i, ((tallyM q e m x).tally i).2 = ∅ then settle q e (tallyM q e m x) else
    plain { tallyM q e m x with last := some .answer } (.run (runOf q e m)) (.answer fun j =>
      if j ∈ ((tallyM q e m x).tally e.me).2 ∧ #((tallyM q e m x).tally e.me).2 ≤ p.f e.s then
        (parts q e m j).map fun y => (e.dealCoins (runOf q e m) j, y.2) else none) := rfl
theorem answer_dg (ht : Tables z z' ((w.attempt π), m.joins)) (hr : Reflects c z z' π m x) :
    answer (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = dgOut c
          z'.hash (w.attempt π) (answer w.plan (w.env z π) m x) := by
  have e : tallyM (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = dgM c
        z'.hash (w.attempt π) (tallyM w.plan (w.env z π) m x) := by
    unfold tallyM
    rw [show ∀ t, ({ (dgM c z'.hash (w.attempt π) m) with tally := t } : Member p (τ w Dg)) = dgM c z'.hash (w.attempt
          π) { m with tally := t } from
      fun _ => rfl]
    congr 2
    funext i
    rw [show (dgM c z'.hash (w.attempt π) m).held i = (m.held i).map fun x => (dgD c z'.hash (w.attempt π) x.1, x.2)
          from rfl]
    rcases hd : m.held i with _ | ⟨d, o⟩
    · rfl
    · simp only [Option.map_some, said_dg hr hd]
  rw [answer_tallyM, answer_tallyM, e, parts_dg ht]
  split_ifs with h1 h2 h2
  · exact settle_dg (m := tallyM w.plan (w.env z π) m x) ht ⟨hr.neat.held, hr.neat.counted, hr.neat.files⟩
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl
theorem file_dg (ht : Tables z z' ((w.attempt π), m.joins)) (hr : Reflects c z z' π m x)
    (hm : ∀ i, (m.tally i).2 ⊆ p.committee (w.attempt π)) :
    file (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = dgOut c
          z'.hash (w.attempt π) (file w.plan (w.env z π) m x) := by
  have e : (fun i => (((dgM c z'.hash (w.attempt π) m).tally i).1, {j ∈ ((dgM c z'.hash (w.attempt π) m).tally i).2 |
      ¬ ∃ d ∈ (dgM c z'.hash (w.attempt π) m).held i, reopens (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt
            π) m) (dgX c z'.hash (w.attempt π) x) i j d.1})) =
      fun i => ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i, reopens w.plan (w.env z π) m x i j d.1}) := by
    funext i
    refine Prod.ext rfl (filter_congr fun j hj => not_congr ⟨fun ⟨d, h1, h2⟩ => ?_, fun ⟨d, h1, h2⟩ => ?_⟩)
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨a, ha, (reopens_dg ht hr ha (hm i hj)).1 h2⟩
    · exact ⟨_, Option.map_eq_some_iff.2 ⟨d, h1, rfl⟩, (reopens_dg ht hr h1 (hm i hj)).2 h2⟩
  unfold file
  rw [e]
  exact settle_dg (m := { m with tally := fun i =>
    ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i, reopens w.plan (w.env z π) m x i j d.1}) }) ht
    ⟨hr.neat.held, hr.neat.counted, hr.neat.files⟩

/-- The join list that the posts x give. -/
def joinsIn {τ : Types} (s : S) (x : Inbox p τ) : Joins (F := F) τ := fun j => match x j with
  | some (.join ek vk, _) => if j ∈ p.committee s then some (ek, vk) else none | _ => none
theorem joinsIn_dg : joinsIn (w.attempt π) (dgX c z'.hash (w.attempt π) x) = joinsIn (w.attempt π) x := by
  funext j
  unfold joinsIn dgX
  rcases x j with _ | ⟨b, a⟩
  · rfl
  · cases b <;> rfl
/-- The member as it deals. -/
def dealM {τ : Types} (s : S) (m : Member p τ) (x : Inbox p τ) : Member p τ :=
  { m with last := some .deal, joins := joinsIn s x }
theorem deal_dealM {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : deal q e m x =
    if p.T e.s ≤ #(members e (dealM e.s m x)) ∧ (dealM e.s m x).joins e.me = some ((q.kem.keygen e.seed).1, e.vk) then
      some (dealM e.s m x, .run (runOf q e (dealM e.s m x)), .deal (dealing q e (dealM e.s m x)),
        parts q e (dealM e.s m x), fun _ => none) else none := rfl
theorem deal_dg (h : (deal w.plan (w.env z π) m x).isSome → Tables z z' ((w.attempt π), joinsIn (w.attempt π) x) ∧
      Weighs c z z' ((w.attempt π), joinsIn (w.attempt π) x) (w.point π) (parts w.plan (w.env z π) (dealM (w.attempt
            π) m x))) :
    deal (plan z') (env z' π (joinsIn (w.attempt π) x)) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π)
          x) = dgOut c z'.hash (w.attempt π) (deal w.plan (w.env z π) m x) := by
  have e : dealM (w.attempt π) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = dgM c z'.hash
        (w.attempt π) (dealM (w.attempt π) m x) := by unfold dealM; rw [joinsIn_dg]; rfl
  revert h
  rw [deal_dealM, deal_dealM, show (env z' π (joinsIn (w.attempt π) x)).s = (w.attempt π) from rfl, show (w.env z π).s
        = (w.attempt π) from rfl, e]
  split_ifs with h1 h2 h2
  · intro h
    obtain ⟨ht, hw⟩ := h rfl
    rw [show dealing (plan z') (env z' π (joinsIn (w.attempt π) x)) (dgM c z'.hash (w.attempt π) (dealM (w.attempt π)
          m x)) = _ from
      dealing_dg (m := dealM (w.attempt π) m x) ht hw, show parts (plan z') (env z' π (joinsIn (w.attempt π) x))
        (dgM c z'.hash (w.attempt π) (dealM (w.attempt π) m x)) = _ from parts_dg (m := dealM (w.attempt π) m x) ht]
    rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · intro _; rfl
/-- The whole files among the posts x. -/
def wholeIn {τ : Types} (e : Env p τ) (m : Member p τ) (x : Inbox p τ) (h : F) : Option (File p τ) := match x h with
  | some (.file y, _) => if h ∈ members e m ∧ dom (p := p) e.s y = missing e m then some y else none | _ => none
def echoM {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : Member p τ :=
  { m with
    last := some .echo
    files := fun h => if h ∈ q.low (2 * p.f e.s + 1) (dom (p := p) e.s (wholeIn e m x)) then wholeIn e m x h else none
          }
theorem echo_echoM {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : echo q e m x =
    if #(dom (p := p) e.s (wholeIn e m x)) < 2 * p.f e.s + 1 then none else
      plain (echoM q e m x) (.echoed (echoCtx q e (echoM q e m x))) .echo := rfl
theorem echoM_files {τ : Types} {q : Plan p τ} {e : Env p τ} {m : Member p τ} {x : Inbox p τ} {j y}
    (h : (echoM q e m x).files j = some y) : j ∈ p.committee e.s := by
  have := (Option.ite_none_right_eq_some.1 h).2
  unfold wholeIn at this
  split at this
  · exact (mem_filter.1 (Option.ite_none_right_eq_some.1 this).1.1).1
  · cases this
theorem echo_dg (hn : Neat (w.attempt π) m) : echo (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c
      z'.hash (w.attempt π) x) = dgOut c z'.hash (w.attempt π) (echo w.plan (w.env z π) m x) := by
  have e1 : wholeIn (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = wholeIn
        (w.env z π) m x := by
    funext j
    unfold wholeIn dgX
    rw [missing_dg (z := z)]
    rcases x j with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  have e : echoM (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = dgM c
        z'.hash (w.attempt π) (echoM w.plan (w.env z π) m x) := by unfold echoM; rw [e1]; rfl
  rw [echo_echoM, echo_echoM, e1, e, echoCtx_dg (z := z) (m := echoM w.plan (w.env z π) m x) hn.counted fun _ _ =>
        echoM_files]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl
theorem coin_dg (hn : Neat (w.attempt π) m) : coin (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c
      z'.hash (w.attempt π) x) = dgOut c z'.hash (w.attempt π) (coin w.plan (w.env z π) m x) := by
  have e1 : {j ∈ members (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) | ∃ a, (dgX c z'.hash (w.attempt π) x) j =
        some (.echo, a)} = {j ∈ members (w.env z π) m | ∃ a, x j = some (.echo, a)} := by
    refine filter_congr fun j _ => exists_congr fun a => ?_
    unfold dgX
    rcases x j with _ | ⟨b, a⟩
    · simp
    · cases b <;> simp [dgB]
  unfold coin
  rw [e1, echoCtx_dg (z := z) hn.counted hn.files, dealers_dg (z := z), share_dg]
  simp only [whole_dg (z := z)]
  rw [show (env z' π m.joins).s = (w.env z π).s from rfl]
  split_ifs <;> rfl
theorem dgSl_slices (g : p.Coin) :
    dgSl c z'.hash (w.attempt π) (slices w.plan (w.env z π) m g) = fun j => z'.hash (.slice (slices w.plan (w.env z π)
          m g j)) := by
  have out : ∀ j ∉ p.committee (w.attempt π), slices w.plan (w.env z π) m g j = none := fun j hj => if_neg fun a => hj
        (mem_filter.1 a).1
  funext j
  unfold dgSl
  split_ifs with hj
  · rw [out _ (c.free_out _ _ hj).1]; rfl
  · rw [out _ hj]
section Reads
variable {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ)
def coinIn (h : F) : Option p.Coin := match x h with | some (.coin y, _) => y | _ => none
def shownIn (h : F) : Option (Shown p) := match x h with | some (.spread y, _) => y.map (·.2) | _ => none
def sliceIn (h : F) : Option (Slice (F := F) τ) := match x h with
  | some (.spread (some y), _, u) => u.filter fun a => q.slice (some a) = y.1 e.me | _ => none
def gatherIn (h : F) : Option (Slice (F := F) τ) := match x h with | some (.gather y, _) => y | _ => none
theorem spread_eq : spread q e m x = (q.decCoin e.s (coinIn x)).map fun W =>
    ({ m with last := some .spread, coin := some (W 0) }, .echoed (echoCtx q e m),
      .spread (if Whole e m then some (fun j => q.slice (slices q e m (W 0) j), shownOf q e m (W 0)) else none),
      fun _ => none, if Whole e m then slices q e m (W 0) else fun _ => none) := rfl
theorem gather_eq : gather q e m x =
    (if missing e m = ∅ then some 0 else q.decShown e.s (missing e m) (shownIn x)).bind fun W =>
      plain { m with last := some .gather, shown := W } (.echoed (echoCtx q e m))
        (.gather ((q.decCol e.s (dealers e m) (sliceIn q e x)).map (· 0))) := rfl
theorem show_eq : «show» q e m x = (q.decCol e.s (dealers e m) (gatherIn x)).bind fun W => m.coin.bind fun g =>
    plain { m with
        last := some .show
        table := some (tableOf q e m g (q.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1)))) } (.sid e.s)
      (.show (q.root (tableOf q e m g (q.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1)))))) := rfl
end Reads
theorem spread_dg (hn : Neat (w.attempt π) m) : spread (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m)
      (dgX c z'.hash (w.attempt π) x) = dgOut c z'.hash (w.attempt π) (spread w.plan (w.env z π) m x) := by
  have e1 : coinIn (dgX c z'.hash (w.attempt π) x) = coinIn x := by
    funext j
    unfold coinIn dgX
    rcases x j with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  rw [spread_eq, spread_eq, e1, echoCtx_dg (z := z) hn.counted hn.files, slices_dg (z := z), shownOf_dg (z := z),
    show (plan z').decCoin (env z' π m.joins).s = w.plan.decCoin (w.env z π).s from rfl]
  simp only [whole_dg (z := z)]
  cases w.plan.decCoin (w.env z π).s (coinIn x) with
  | none => rfl
  | some W =>
    refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg Body.spread ?_) rfl)))
    by_cases h : Whole (w.env z π) m
    · simp only [h, if_true, Option.map_some]
      exact congrArg (fun t => some (t, _)) (dgSl_slices _).symm
    · simp only [h, if_false, Option.map_none]
theorem gather_dg (hr : Reflects c z z' π m x) :
    gather (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = dgOut c
          z'.hash (w.attempt π) (gather w.plan (w.env z π) m x) := by
  have e1 : shownIn (dgX c z'.hash (w.attempt π) x) = shownIn x := by
    funext j
    unfold shownIn dgX
    rcases x j with _ | ⟨b, a⟩
    · rfl
    · cases b with
      | spread y => cases y <;> rfl
      | _ => rfl
  have e2 : sliceIn (plan z') (env z' π m.joins) (dgX c z'.hash (w.attempt π) x) = sliceIn w.plan (w.env z π) x := by
    funext j
    unfold sliceIn dgX
    rcases hx : x j with _ | ⟨b, a, u⟩
    · rfl
    · cases b with
      | spread y =>
        rcases y with _ | y
        · rfl
        rcases u with _ | u
        · rfl
        have := hr.slice j y a _ hx u rfl
        by_cases h5 : w.plan.slice (some u) = y.1 (w.env z π).me
        · have h6 : (plan z').slice (some u) = dgSl c z'.hash (w.attempt π) y.1 (env z' π m.joins).me := this.2 h5
          simp only [Option.map_some, dgB, Option.filter_some, h5, h6, decide_true]
        · have h6 : ¬ (plan z').slice (some u) = dgSl c z'.hash (w.attempt π) y.1 (env z' π m.joins).me := fun a => h5
              (this.1 a)
          simp only [Option.map_some, dgB, Option.filter_some, h5, h6, decide_false]
      | _ => rfl
  rw [gather_eq, gather_eq, e1, e2, echoCtx_dg (z := z) hr.neat.counted hr.neat.files, missing_dg (z := z),
    dealers_dg (z := z), show (plan z').decShown (env z' π m.joins).s = w.plan.decShown (w.env z π).s from rfl]
  cases (if missing (w.env z π) m = ∅ then some 0 else w.plan.decShown (w.env z π).s (missing (w.env z π) m) (shownIn
        x)) <;> rfl
theorem show_dg : «show» (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x)
      = dgOut c z'.hash (w.attempt π) («show» w.plan (w.env z π) m x) := by
  have e1 : gatherIn (dgX c z'.hash (w.attempt π) x) = gatherIn x := by
    funext j
    unfold gatherIn dgX
    rcases x j with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  have e2 : ∀ g y, tableOf (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) g y = dgT z'.hash (tableOf
        w.plan (w.env z π) m g y) := fun g y => by
    unfold tableOf
    rw [dealers_dg (z := z)]
    rfl
  rw [show_eq, show_eq, e1, dealers_dg (z := z), show (dgM c z'.hash (w.attempt π) m).coin = m.coin from rfl,
    show (plan z').decCol (env z' π m.joins).s = w.plan.decCol (w.env z π).s from rfl]
  simp only [e2]
  cases w.plan.decCol (w.env z π).s (dealers (w.env z π) m) (gatherIn x) with
  | none => rfl
  | some W => cases m.coin <;> rfl

theorem round_dg (hJ : J = if m.last = some .join then joinsIn (w.attempt π) x else m.joins)
    (h1 : m.last = some .join → (deal w.plan (w.env z π) m x).isSome → Tables z z' ((w.attempt π), joinsIn (w.attempt
          π) x) ∧
      Weighs c z z' ((w.attempt π), joinsIn (w.attempt π) x) (w.point π) (parts w.plan (w.env z π) (dealM (w.attempt
            π) m x)))
    (h2 : 2 ≤ m.rank → Tables z z' ((w.attempt π), m.joins) ∧ Reflects c z z' π m x)
    (hm : ∀ i, (m.tally i).2 ⊆ p.committee (w.attempt π)) :
    round (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) (dgX c z'.hash (w.attempt π) x) = dgOut c z'.hash
          (w.attempt π) (round w.plan (w.env z π) m x) := by
  subst hJ
  unfold round
  rw [show (dgM c z'.hash (w.attempt π) m).last = m.last from rfl]
  revert h1 h2
  unfold Member.rank
  rcases m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> intro h1 h2 <;>
    simp only [if_true, if_false, Option.some.injEq, reduceCtorEq]
  · rfl
  · exact deal_dg (h1 rfl)
  · exact state_dg (h2 le_rfl).1 (h2 le_rfl).2
  · exact answer_dg (h2 (by decide)).1 (h2 (by decide)).2
  · exact file_dg (h2 (by decide)).1 (h2 (by decide)).2 hm
  · exact echo_dg (h2 (by decide)).2.neat
  · exact coin_dg (h2 (by decide)).2.neat
  · exact spread_dg (h2 (by decide)).2.neat
  · exact gather_dg (h2 (by decide)).2
  · exact show_dg
  · rfl
end Seed.Session.Real
