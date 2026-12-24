import ExactSeeds.Robust.Proof.Join.RunTakes
import ExactSeeds.Robust.Proof.Fronts
/-! # The start of a run, the start of an audit, and a reply -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Engine (closes speaks takes front parties memory)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat} {a : Rho × Mat}
  {s : Pair} {φ : ℕ → ℕ} {i : G.H} {st : (J a.2).State} {m : G.Mem (rule J h)} {x : Robust.State Γ (Held (rule J h))}
  {Q Q₀ : Type} {R : Q → Type} {R₀ : Q₀ → Type} {o' : (z : G.Hash) → Prog Q R z.Ans} {up : (y : Q₀) → Prog Q R (R₀ y)} {cap : ℕ}
  {hid : G.Streams} {streams : (J a.2).State → G.H → G.Streams} {t : G.tallies.State}

variable (H E a s φ i st m x o' up cap hid streams t) in
/-- The programs of an act at the party, in the ideal game, and at the reduction. -/
def Acts (T : Tape G) (y : G.Ask noRule) (y' : G.Ask (rule J h)) : Prop :=
  let μ : G.Mem noRule := mem (st.party i).books (st.party i).notes
  Double oracle o' (Post H E a s φ i st m x fun w => front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (hashes J h (.plain H E))
      (fun z => pure (H z)) (a, image a.2 s) (relay (.plain H E) w) (.inr y) (μ, t)) T
    (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s) (side H a s streams st i)
      (.inr y) (μ, (st.party i).mind, st.tally))
    (front up o' (fun z => pure (H z)) (a, image a.2 s) (parties (rule J h) cap o' (fun z => pure (H z)) a s hid) (.inr y') (m, x, st.tally))

variable (hR : RulesRenamed) (F : G.Fits) (r : RunReady H a s φ ((st.party i).books.map (·.req)) i (st.party i).mind x)
  (v : Views H a s φ i (mem (st.party i).books (st.party i).notes) (mem (st.party i).books (st.party i).notes) m) (S : Seats st.tally t)
  (T : Tape G)
include r v S in
theorem post_none {q} (e : q .refused = pure (.refused, mem (st.party i).books (st.party i).notes, t)) : Post H E a s φ i st m x q T
    (.refused, mem (st.party i).books (st.party i).notes, (st.party i).mind, st.tally) (.refused, m, x, st.tally) :=
  ⟨⟨rfl, .refl m, v, r.ruled, rfl⟩, .refused, t, e ▸ .pure _, S⟩
include hR F r v S
theorem acts_reply (f : ∀ au (n : ℕ) u, ((st.party i).notes.tasks au)[n]? = some (some u) →
      Fed φ (mem (st.party i).books (st.party i).notes) (st.store a s streams i) (ideal a s i hid m x) u) (au n c root list) :
    Acts H E a s φ i st m x o' up cap hid streams t T (.reply i au n c root list) (.reply i au n c root list) := by
  simp only [Acts, front]
  rcases v.get au n with ⟨u, u', g, g', k, w, w'⟩ | ⟨g, g'⟩
  swap
  · split
    · exact (g _ ‹_›).elim
    · exact .pure (post_none r v S T rfl)
  have l := like k
  have go {tl t} (S : Seats tl t) (T) := twin_takes (E := E) (o' := o') (cap := cap) hR F (.refl m) v r.ruled S T k w w' (f au n u g) n c root
  simp only [g, g', l.reveals, l.prev]
  by_cases q : u.Reveals (image a.2 s)
  swap
  · simp only [if_neg q]
    exact (go S T).mono fun _ _ _ _ => And.right
  simp only [if_pos q]
  refine Double.bind (P := fun T y y' => y'.1 = y.1 ∧ y.2.1 = (st.party i).mind ∧ y'.2 = (x, y.2.2) ∧ ∃ t₂, Seats y.2.2 t₂ ∧ ∀ w, Replays
    (hashes J h (.plain H E)) T (list.elim (pure (none, t)) ((relay (J := J) (h := h) (.plain H E) w).passes i u.prev · t)) (y.1, t₂)) ?_ ?_
  · cases list
    · exact .pure ⟨rfl, rfl, rfl, t, S, fun _ => .pure _⟩
    · refine (double_test (o'' := hashes J h (.plain H E)) S ..).map ?_
      rintro _ _ _ _ ⟨rfl, t₂, z, S'⟩
      exact ⟨rfl, rfl, rfl, t₂, S', fun _ => z⟩
  rintro T₁ ⟨ok, p₁, t₁⟩ ⟨ok', w⟩ - ⟨e₁, e₂, e₃, t₂, S', z⟩
  obtain ⟨rfl, rfl, rfl⟩ : ok = ok' ∧ (st.party i).mind = p₁ ∧ (x, t₁) = w := ⟨e₁.symm, e₂.symm, e₃.symm⟩
  dsimp only
  by_cases c : ok ≠ some True
  · rw [if_pos c, if_pos c]
    exact (twin_closes hR F (.refl m) v r.ruled S' _ au n).mono fun _ _ _ g d =>
      d.2.imp fun _ y => ((z _).mono g).bind (by rw [if_pos c]; exact y)
  rw [if_neg c, if_neg c]
  cases au
  · exact (go S' T₁).mono fun _ _ _ g d => d.2.imp fun _ y => ((z _).mono g).bind (by rw [if_neg c]; exact y)
  · exact .pure ⟨⟨rfl, (Near.refl m).put .., v.close .., r.ruled, rfl⟩, _, t₂, (z _).bind (by rw [if_neg c]; exact .pure _), S'⟩
theorem acts_start (q : Request Γ) (l : List G.Lay) (b : ∀ y ∈ q.attempts ++ q.gates, y.1 < (st.party i).books.length)
    (d : MayStart (alone ((st.party i).books.map (·.req)) (st.party i).mind) i q →
      Shared φ (mem (st.party i).books (st.party i).notes) (st.store a s streams i) (ideal a s i hid m x) q l ∧
      m.naming (onRun φ q) l = (mem (ρ := noRule) (st.party i).books (st.party i).notes).naming q l ∧
      ∀ g, Sights φ (mem (st.party i).books (st.party i).notes) ((mem (ρ := noRule) (st.party i).books (st.party i).notes).first q l g)
        (m.first (onRun φ q) l g)) :
    Acts H E a s φ i st m x o' up cap hid streams t T (.start i q l) (.start i (onRun φ q) l) := by
  simp only [Acts, front]
  have c : ((onRun φ q).attempts.length ≤ G.most ∧ (onRun φ q).gates.length ≤ G.most ∧
      ∀ y ∈ (onRun φ q).attempts ++ (onRun φ q).gates, y.2 < 2 ^ 16) ↔
      (q.attempts.length ≤ G.most ∧ q.gates.length ≤ G.most ∧ ∀ y ∈ q.attempts ++ q.gates, y.2 < 2 ^ 16) := by
    simp only [onRun, List.length_map, ← List.map_append, List.forall_mem_map, onName]
  by_cases c' : q.attempts.length ≤ G.most ∧ q.gates.length ≤ G.most ∧ ∀ y ∈ q.attempts ++ q.gates, y.2 < 2 ^ 16
  swap
  · simp only [if_neg c', if_neg (mt c.1 c')]
    exact .pure (post_none r v S T rfl)
  simp only [if_pos c', if_pos (c.2 c')]
  have b' : ∀ y ∈ q.attempts ++ q.gates, y.1 < ((st.party i).books.map (·.req)).length := by rwa [List.length_map]
  obtain ⟨o, p', o₂, z', k, k', w, r'⟩ := r.one (J a.2) (Q := Q) (R := R) cap hR F.profile (x := .start i q) rfl ⟨rfl, b'⟩
  have ms := rules_start (J := J a.2) (H := H) (a := a) (s := s) (i := i) (reqs := (st.party i).books.map (·.req)) (p := (st.party i).mind) q
  rw [k] at ms
  have eL : (side H a s streams st i).rules (.start i q) ((st.party i).mind, st.tally) = pure (o, p', st.tally) :=
    congrArg (Functor.map fun r : _ × _ => (r.1, r.2, st.tally)) k
  have eI : (parties (rule J h) cap o' (fun z => pure (H z)) a s hid).rules (.start i (onRun φ q)) (x, st.tally) = pure (o₂, z', st.tally) :=
    congrArg (Functor.map fun r : _ × _ => (r.1, r.2, st.tally)) k'
  rw [eL, eI, pure_bind, pure_bind]
  rcases w with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  swap; · exact .pure (post_none r v S T rfl)
  obtain ⟨-, -, ms, -⟩ := ms.resolve_right fun e => nomatch e.1
  obtain ⟨d, n, k⟩ := d ms
  dsimp only
  rw [n, ← (v.tasks false).length_eq]
  refine .call _ fun g _ => Double.mono (Double.follow (k := fun w g => speaks (a, image a.2 s) (relay (.plain H E) w) _ i _
    (Engine.Mem.first _ q l g) .done g t) (twin_speaks hR F ((Near.refl m).add _) (v.add _) r' S _ (k g)
    (grown_first _ c'.1 ms.2.2.2.1 l g) (grown_first _ (c.2 c').1 ?_ l g) (fed_first d g) _ _ _ _ fun _ => .done) (fun w y => ?_)
    fun _ => rfl) fun _ _ _ _ => And.right
  · exact (Apart.nodup r.minds.inj fun y e => b' y (List.mem_append_left _ e)).2 ms.2.2.2.1
  · obtain ⟨o, e, e'⟩ := relay_rules (.plain H E) w
    rw [e', e y, pure_bind]
theorem acts_audit (l : List Name) (b : ∀ y ∈ l, y.1 < (st.party i).books.length)
    (d : ∀ z ∈ (st.party i).notes.ended, (∀ y ∈ z.1.req.attempts ++ z.1.req.gates, y.1 < (st.party i).books.length) ∧
      Served φ (mem (st.party i).books (st.party i).notes) (st.store a s streams i) (ideal a s i hid m x) z.1 z.2.2) :
    Acts H E a s φ i st m x o' up cap hid streams t T (.audit i l) (.audit i (l.map (onName φ))) := by
  simp only [Acts, front]
  have inj : Apart φ (st.party i).books.length := List.length_map (as := (st.party i).books) (·.req) ▸ r.minds.inj
  have k := find_all inj v.ended (fun z e => ⟨(d z e).2.1, (d z e).1 _ (List.mem_append_left _ (name_mem (d z e).2.1))⟩) b
  generalize e : l.mapM (m := Option) _ = found at k ⊢
  generalize e' : (l.map _).mapM (m := Option) _ = found' at k ⊢
  rcases k with k | _
  swap; · exact .pure (post_none r v S T rfl)
  rcases k with _ | @⟨y, y', ys, ys', k₁, k₂⟩
  · exact .pure (post_none r v S T rfl)
  have k : List.Forall₂ (Entries φ _) (y :: ys) (y' :: ys') := .cons k₁ k₂
  have m₁ (z) (c : z ∈ y :: ys) : z ∈ (st.party i).notes.ended :=
    let ⟨_, _, c⟩ := Robust.Proof.mem_of_mapM e z c; List.mem_of_find?_eq_some c
  have m₂ (z) (c : z ∈ y' :: ys') : z ∈ m.ended i := let ⟨_, _, c⟩ := Robust.Proof.mem_of_mapM e' z c; List.mem_of_find?_eq_some c
  have reqs : (y' :: ys').map (·.1) = ((y :: ys).map (·.1)).map (onRefusal φ) := by
    rw [List.map_map, eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact k.imp fun _ _ c => c.1.symm
  have tags : ((y' :: ys').map fun z => (z.2.2.tag, z.2.1)) = (y :: ys).map fun z => (z.2.2.tag, z.2.1) := by
    rw [eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine k.imp fun _ _ c => Prod.ext (Eq.symm ?_) c.2.1.symm
    exact (congrArg Engine.Seen.tag (Seens.same c.2.2) :)
  obtain ⟨o, p', o₂, z', f, f', w, r'⟩ := r.one (J a.2) (Q := Q) (R := R) cap hR F.profile (x := .audit i ((y :: ys).map (·.1))) rfl
    ⟨rfl, List.forall_mem_map.2 fun z c => by simpa only [List.length_map] using (d z (m₁ z c)).1⟩
  replace f' : memory (G := G) (Q := Q) (R := R) (rule J h) cap (fun z => pure (H z)) a s (.audit i ((y' :: ys').map (·.1))) x =
      pure (o₂, z') := by rw [reqs]; exact f'
  have eL : (side H a s streams st i).rules (.audit i ((y :: ys).map (·.1))) ((st.party i).mind, st.tally) = pure (o, p', st.tally) :=
    congrArg (Functor.map fun r : _ × _ => (r.1, r.2, st.tally)) f
  have eI : (parties (rule J h) cap o' (fun z => pure (H z)) a s hid).rules (.audit i ((y' :: ys').map (·.1))) (x, st.tally) =
      pure (o₂, z', st.tally) := congrArg (Functor.map fun r : _ × _ => (r.1, r.2, st.tally)) f'
  dsimp only
  rw [eL, eI, pure_bind, pure_bind]
  rcases w with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  swap; · exact .pure (post_none r v S T rfl)
  have may : (st.party i).mind.MayAudit ((y :: ys).map (·.1)) := by
    rw [rules_audit] at f
    split_ifs at f with c
    exacts [c.2, nomatch f]
  dsimp only
  rw [tags, ← (v.tasks true).length_eq]
  refine .call _ fun g _ => Double.mono (Double.follow (k := fun w g => speaks (a, image a.2 s) (relay (.plain H E) w) _ i _
    (Engine.auditing _ y ys g) .done g.1 t) (twin_speaks hR F ((Near.refl m).add _) (v.add _) r' S _ (sights_auditing k _ g)
    (grown_auditing (fun z c => v.shut.1 z (m₁ z c)) may g) (grown_auditing (fun z c => v.shut.2 z (m₂ z c)) (may_audit f') g)
    (fed_auditing (fun z c => (d z (m₁ z c)).2) _ g) _ _ _ _ fun _ => .done) (fun w y => ?_) fun _ => rfl) fun _ _ _ _ => And.right
  obtain ⟨o, e, e'⟩ := relay_rules (.plain H E) w
  rw [e', e y, pure_bind]
end ExactSeeds.Robust.Join.Proof.Runs
