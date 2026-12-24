import ExactSeeds.SlotBatch.Proof.Joined.RunFront
import ExactSeeds.SlotRuns.Proof.Sched
/-! The start of a run, the test of approvals, and a reply. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Wire)
open SlotRuns.Engine (front parties wires closes speaks Mem Sight)
open Protocol (Local)
open ExactSeeds.Proof (challenges_eq chalOf)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {ρ : Rule} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {φ : ℕ → ℕ} {i : G.H} {hid : G.Streams} {streams : J.State → G.H → G.Streams} {st : J.State} {m : G.Mem ρ}
  {x : Protocol.State Γ.N (Held ρ)} {Q Q₀ : Type} {R : Q → Type} {R₀ : Q₀ → Type} {cap k : ℕ}

theorem walked_first {ρ : Rule} (m : G.Mem ρ) {r : RunReq Γ.N} (l : r.attempts.length ≤ G.most) (n : r.attempts.Nodup) (z : G.Plan)
    (d : G.Dg) : Walked H a s (m.first r z d) :=
  ⟨⟨nofun, fun _ => nofun⟩, fun _ _ _ => ⟨_, ⟨l, n, { Mem.start G noRule with reqs := m.reqs, digest := m.digest }, rfl⟩, .refl⟩⟩
theorem keep_keep (t : Vec 6 Fq) (u : G.Sight) (e : G.Msg) : u.keep t (u.keep t e) = u.keep t e := by
  funext b y; simp only [Sight.keep]; split_ifs <;> rfl
theorem Walked.next {u : G.Sight} (w : Walked H a s u) (e : G.Msg) {y : G.Dg × G.Coins} (n : ¬ u.Stops (image a.2 s) y.2)
    (C : Finset G.H) (k : ℕ) (f : G.Fits C k) : (⟨H, Γ, G, noRule, C, 0, k, a, s, f⟩ : SlotRuns.Proof.Setup).Grown
      (u.next (image a.2 s) (u.keep (image a.2 s) e) (chalOf Γ H (a, image a.2 s) u.req
        (u.view ++ [u.said (image a.2 s) (u.keep (image a.2 s) e)]).head?) y) :=
  let ⟨u₀, i, p⟩ := w.2 C k f; ⟨u₀, i, p.tail ⟨_, y, ⟨w.1, keep_keep .., n⟩, rfl⟩⟩

variable (hR : RulesRenamed) (F : G.Fits C k) (up : (y : Q₀) → Prog (Q ⊕ G.Hash) (Two R Engine.Hash.Ans) (R₀ y))
  (r : RunReady H a s φ (st.party i).mem.reqs i (st.party i).mind x) (v : RunViews H a s φ i st (st.party i).sights (m.runs i))
variable (H C a s φ i hid streams st m x cap) in
/-- The two programs of an act. -/
def Acts (y : G.Ask noRule) (y' : G.Ask ρ) : Prop :=
  Double (Did H C a s φ i st m x)
    (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s) (side H C a s streams st i)
      (.inr y) ((st.party i).mem, (st.party i).mind))
    (front up (fun z => call (R := Two R Engine.Hash.Ans) (.inr z)) (fun z => pure (H z)) (a, image a.2 s)
      (parties ρ C cap (fun z => pure (H z)) a s hid) (.inr y') (m, x))
include r v in
theorem Did.none : Did H C a s φ i st m x (.refused, (st.party i).mem, (st.party i).mind) (.refused, m, x) :=
  ⟨rfl, by simp, v, r.ruled⟩
include hR F r v
variable (f : ∀ (n : ℕ) b u, (st.party i).sights[n]? = some (some (b, u)) → Fed C a s φ i hid streams st m x u.req u.plan)
include f in
theorem acts_approved (n : ℕ) (y : G.Mac) : Acts H C a s φ i hid streams st m x cap up (.approved i n y) (.approved i n y) := by
  have e : m = { m with runs := update m.runs i (m.runs i) } := by simp
  simp only [Acts, front]
  rcases v.get n with ⟨b, u, u', g, g', t, w, w'⟩ | ⟨g, g'⟩
  · have d := f n b u g
    rw [show ((st.party i).mem.runs i)[n]? = _ from g, g']
    cases b
    · simp only [side, parties, pure_bind, t.like.S, t.like.g, d.2]
      split_ifs
      · obtain ⟨o, p', o', z', k, k', -, r'⟩ := r.one (C := C) J (Q := Q ⊕ G.Hash) (R := Two R Engine.Hash.Ans) cap hR F.profile
          (x := .approved i n) rfl rfl
        rw [k, show Engine.memory ρ C cap _ a s (.approved i n) x = _ from k', pure_bind, pure_bind]
        exact twin_speaks (μ := (st.party i).mem) e v r' F n t d (w.2 C _ F) (fun _ => ⟨w, w'⟩) .done .done
      · exact twin_closes (streams := streams) (μ := (st.party i).mem) hR F.profile e v r.ruled n
    · exact .pure (.none r v)
  · split
    · exact (g _ ‹_›).elim
    · split
      · exact (g' _ ‹_›).elim
      · exact .pure (.none r v)
include f in
theorem acts_reply (n : ℕ) (c : G.Msg) (y : Option G.Ver) :
    Acts H C a s φ i hid streams st m x cap up (.reply i n c y) (.reply i n c y) := by
  have e : m = { m with runs := update m.runs i (m.runs i) } := by simp
  simp only [Acts, front]
  rcases v.get n with ⟨b, u, u', g, g', t, w, w'⟩ | ⟨g, g'⟩
  · have d := f n b u g
    have l := t.like
    have shut := twin_closes (C := C) (μ := (st.party i).mem) (streams := streams) (hid := hid) (Q := Q) (R := R) (cap := cap) hR F.profile
      e v r.ruled n
    rw [show ((st.party i).mem.runs i)[n]? = _ from g, g']
    cases b
    · exact .pure (.none r v)
    have go : ∀ ok : Prop, Double (Did H C a s φ i st m x)
        (if ¬ ok then closes (side H C a s streams st i) (st.party i).mem i n (st.party i).mind else do
          let y : G.Dg × G.Coins ← oracle (.chain (u.round + 1) u.g (u.keep (image a.2 s) c))
          if u.Stops (image a.2 s) y.2 then closes (side H C a s streams st i) (st.party i).mem i n (st.party i).mind else do
            let ch ← Protocol.challenges Γ (fun z => pure (H z)) (a, image a.2 s) u.req
              (u.view ++ [u.said (image a.2 s) (u.keep (image a.2 s) c)])
            let (last, z) ← (u.replies (image a.2 s) (u.keep (image a.2 s) c) ch).foldlM
              (fun y z => (side H C a s streams st i).rules (.reply i n z) y.2) (.done, (st.party i).mind)
            let v := u.next (image a.2 s) (u.keep (image a.2 s) c) ch y
            if v.step (image a.2 s) = .stop then pure (.stopped, (st.party i).mem.put i n none, z)
            else speaks (a, image a.2 s) (side H C a s streams st i) (st.party i).mem i n v last z)
        (if ¬ ok then closes (parties ρ C cap (fun z => pure (H z)) a s hid) m i n x else do
          let y : G.Dg × G.Coins ← call (R := Two R Engine.Hash.Ans) (.inr (.chain (u'.round + 1) u'.g (u'.keep (image a.2 s) c)))
          if u'.Stops (image a.2 s) y.2 then closes (parties ρ C cap (fun z => pure (H z)) a s hid) m i n x else do
            let ch ← Protocol.challenges Γ (fun z => pure (H z)) (a, image a.2 s) u'.req
              (u'.view ++ [u'.said (image a.2 s) (u'.keep (image a.2 s) c)])
            let (last, z) ← (u'.replies (image a.2 s) (u'.keep (image a.2 s) c) ch).foldlM
              (fun y z => (parties ρ C cap (fun z => pure (H z)) a s hid).rules (.reply i n z) y.2) (.done, x)
            let v := u'.next (image a.2 s) (u'.keep (image a.2 s) c) ch y
            if v.step (image a.2 s) = .stop then pure (.stopped, m.put i n none, z)
            else speaks (a, image a.2 s) (parties ρ C cap (fun z => pure (H z)) a s hid) m i n v last z) := by
      intro ok
      split_ifs
      swap; · exact shut
      rw [l.round, l.g, show u'.keep (image a.2 s) c = u.keep (image a.2 s) c by rw [l.keep]]
      refine .call _ fun y => ?_
      rw [l.stops]
      split_ifs with ns
      · exact shut
      have gr := w.next c ns
      have gr' := w'.next c (y := y) (by rwa [l.stops])
      rw [challenges_eq (H := H) (hH := fun _ => rfl), challenges_eq (H := H) (hH := fun _ => rfl), pure_bind, pure_bind]
      simp only [l.keep] at gr'
      rw [l.req, chalOf_renamed, l.view, l.said] at gr' ⊢
      rw [l.replies]
      generalize chalOf Γ H (a, image a.2 s) u.req _ = ch at *
      obtain ⟨o, p', o', z', k, k', r'⟩ := r.replies (C := C) J (Q := Q ⊕ G.Hash) (R := Two R Engine.Hash.Ans) cap hR F.profile n
        (u.replies (image a.2 s) (u.keep (image a.2 s) c) ch) .done .done
      simp only [side, parties] at k k' ⊢
      rw [k, k', pure_bind, pure_bind]
      have t' := t.next (u.keep (image a.2 s) c) ch y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl) _ _ q
        exacts [(gr C _ F).gate q, (gr' C _ F).gate q])
      dsimp only
      rw [t'.like.step]
      split_ifs
      · exact .pure (Did.put (μ := (st.party i).mem) e v r' n .none rfl)
      · exact twin_speaks (μ := (st.party i).mem) e v r' F n t' d (gr C _ F) (fun g => ⟨⟨g, gr⟩, t'.like.goes _ ▸ g, gr'⟩) _ _
    dsimp only
    rw [l.check]
    by_cases ck : u.check (image a.2 s) = none
    · rw [if_pos ck, if_pos ck]
      exact go True
    · rw [if_neg ck, if_neg ck]
      cases y with
      | none => exact go False
      | some y =>
        have e' : (parties (Q := Q ⊕ G.Hash) (R := Two R Engine.Hash.Ans) ρ C cap (fun z => pure (H z)) a s hid).passes m i u' y x =
            pure (∀ c, u.Tests (image a.2 s) c →
              y c + Engine.toward a.2 (image a.2 s) (st.points a s i) (streams st i) u i i c = 0, x) := by
          have : Engine.toward a.2 (image a.2 s) _ _ u' i i = Engine.toward a.2 (image a.2 s) _ _ u i i :=
            Sights.toward (X := ⟨H, Γ, G, noRule, C, 0, k, a, s, F⟩) t d.1 (w.2 C _ F) i i
          simp only [parties, l.tests, this]
        simp only [Option.elim]
        rw [e']
        exact go _
  · split
    · exact (g _ ‹_›).elim
    · split
      · exact (g' _ ‹_›).elim
      · exact .pure (.none r v)
theorem acts_start (q : RunReq Γ.N) (l : G.Plan) (b : ∀ y ∈ q.attempts ++ q.gates, y.1 < (st.party i).mem.reqs.length)
    (d : Protocol.MayStart Γ (alone (st.party i).mem.reqs (st.party i).mind) i q → Fed C a s φ i hid streams st m x q l ∧
      m.naming (onRun φ q) l = (st.party i).mem.naming q l ∧
      ∀ g, Sights φ (image a.2 s) (st.party i).mem ((st.party i).mem.first q l g) (m.first (onRun φ q) l g)) :
    Acts H C a s φ i hid streams st m x cap up (.start i q l) (.start i (onRun φ q) l) := by
  simp only [Acts, front]
  have c : ((onRun φ q).attempts.length ≤ G.most ∧ (onRun φ q).gates.length ≤ G.most ∧
      ∀ y ∈ (onRun φ q).attempts ++ (onRun φ q).gates, y.2 < 2 ^ 16) ↔
      (q.attempts.length ≤ G.most ∧ q.gates.length ≤ G.most ∧ ∀ y ∈ q.attempts ++ q.gates, y.2 < 2 ^ 16) := by
    simp only [onRun, List.length_map, ← List.map_append, List.forall_mem_map, onName]
  by_cases c' : q.attempts.length ≤ G.most ∧ q.gates.length ≤ G.most ∧ ∀ y ∈ q.attempts ++ q.gates, y.2 < 2 ^ 16
  swap
  · rw [if_neg c', if_neg (mt c.1 c')]
    exact .pure (.none r v)
  rw [if_pos c', if_pos (c.2 c')]
  obtain ⟨o, p', o', z', k, k', w, r'⟩ := r.one (C := C) J (Q := Q ⊕ G.Hash) (R := Two R Engine.Hash.Ans) cap hR F.profile
    (x := .start i q) rfl ⟨rfl, b⟩
  have ms := rules_start (J := J) (H := H) (C := C) (a := a) (s := s) (i := i) (reqs := (st.party i).mem.reqs)
    (p := (st.party i).mind) q
  rw [k] at ms
  simp only [side, parties]
  rw [k, show Engine.memory ρ C cap _ a s (.start i (onRun φ q)) x = _ from k', pure_bind, pure_bind]
  rcases w with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  swap; · exact .pure (.none r v)
  obtain ⟨-, -, ms, -⟩ := ms.resolve_right fun e => nomatch e.1
  obtain ⟨d, n, t⟩ := d ms
  dsimp only
  rw [n]
  refine .call _ fun g => ?_
  have nd : (onRun φ q).attempts.Nodup := ms.2.2.2.2.2.1.map_on fun y l y' l' e =>
    Prod.ext (r.minds.inj _ (b y (List.mem_append_left _ l)) _ (b y' (List.mem_append_left _ l')) (congrArg Prod.fst e))
      (congrArg Prod.snd e :)
  have w := walked_first (H := H) (a := a) (s := s) (st.party i).mem c'.1 ms.2.2.2.2.2.1 l g
  have w' := walked_first (H := H) (a := a) (s := s) m (c.2 c').1 nd l g
  have v' := v.append (RunViews.some (b := false) (t g) w w')
  have len : (m.runs i).length = ((st.party i).mem.runs i).length := v.pairs.length_eq.symm
  by_cases ap : Γ.approval ∧ !q.again
  · rw [if_pos ap, if_pos (show Γ.approval ∧ !(onRun φ q).again from ap)]
    refine .pure ⟨?_, by simp, by simp only [update_self]; exact v', r'⟩
    simp only [Answer.of, d.2]
    rfl
  · rw [if_neg ap, if_neg (show ¬ (Γ.approval ∧ !(onRun φ q).again) from ap), len]
    exact twin_speaks (by simp) (by simp only [update_self]; exact v') r' F _ (t g) d (w.2 C _ F) (fun _ => ⟨w, w'⟩) .done .done
end ExactSeeds.SlotBatch.Joined.Proof
