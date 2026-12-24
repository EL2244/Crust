import ExactSeeds.SlotRuns.Proof.HonestTopLaw
import ExactSeeds.SlotRuns.Proof.HonestTopIdeal
/-! A batch on slots: the state of the parties is that over the ideal engine, and the public memory holds what the coordinator names. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Trial
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open LowerBounds.Exact (law)
open ExactSeeds.Proof.Runs (MayBatch batched joinedTo putAll_in putAll_out putAll_empty update_putAll laid)
open Protocol (MayJoin partsOf)
variable {Y : Trial} {d m m' : Y.Mem} {st s : Y.St} {T : Y.Tb} {q : BatchReq Y.Γ.N} {z : Y.ρ.Z} {named : ℕ → Vec 6 ℤ}

theorem Keeps.stands (k : Keeps m m') (a : Stands d m) : Stands d m' := by
  rw [k]; exact ⟨a.reqs, a.digest, a.known, a.pads, a.named, a.later⟩
theorem Stands.anew (a : Stands d m) (t) : Stands (Y := Y.anew t) d m := ⟨a.reqs, a.digest, a.known, a.pads, a.named, a.later⟩
theorem Keeps.runs (k : Keeps m m') : m'.runs = m.runs := by rw [k]
theorem acts_fix (h : m.known = none) : Y.acts (.inr (.fix Y.known Y.points)) (m, st) =
    pure (.plain .done, { m.name none Y.points with known := some Y.known }, st) := by
  simp only [acts, front, if_pos h]
theorem acts_join (j b) (m : Y.Mem) (st : Y.St) : ∃ m', Keeps m m' ∧
    Y.acts (.inr (.plain (.join j b))) (m, st) = (fun y => (.plain y.1, m', y.2)) <$> Y.side.rules (.join j b) st :=
  ⟨{ m with offers := fun g => (m.offers g).filter (·.b ≠ b) }, rfl, rfl⟩
theorem acts_offer (h : m.known ≠ none) (y) : Y.acts (.inr (.offer y)) (m, st) =
    (fun g => (.digest g, m.offer g y, st)) <$> (sample (unif Y.G.Dg) : Prog Empty (fun _ => Unit) _).via (·.elim) := by
  simp only [acts, front, if_neg h]; rfl
theorem acts_go {g y} {p : Prog Empty (fun _ => Unit) (Held Y.ρ)} {f : Held Y.ρ → Y.St} (h : m.offers g = some y)
    (e : Y.scene.host (.inr (.go y.b y.z y.named)) st = p >>= fun x => pure (.done, f x)) : Y.acts (.inr (.go g)) (m, st) =
      (fun x => (.plain .done, { m with digest := update m.digest y.b (some g) }, f x)) <$> p.via (·.elim) := by
  simp only [acts, front, h]
  rw [rules_eq (x := .go y.b y.z y.named) trivial, e]
  simp only [via_bind, via_pure, bind_assoc, pure_bind, map_eq_pure_bind]
theorem acts_verdict {j b} (e : Y.scene.host (.inr (.verdict j b true)) st = pure (.done, s)) :
    Y.acts (.inr (.verdict j b true Y.points)) (m, st) = pure (.plain .done,
      if ¬ m.passed b then { m.name (some b) Y.points with passed := update m.passed b True } else m, s) := by
  simp only [acts, front]
  rw [rules_eq (x := .verdict j b true) trivial, e, via_pure, pure_bind]
  simp only [true_and]
/-- The known streams and the points on the key are named first. -/
theorem likely_fix : Y.Likely 0 (ask Y.H Y.E (.fix Y.known Y.points)) Y.start fun _ s =>
    Stands (Mem.start Y.G Y.ρ) s.1.1 ∧ s.1.1.runs = (fun _ => []) ∧ s.1.2 = .start (Held.empty Y.ρ) ∧ s.2 = fun _ => none :=
  likely_ask (acts_fix rfl)
    ⟨⟨rfl, rfl, nofun, ⟨rfl, rfl, rfl, rfl⟩, fun l c w h => if_pos (by
      rcases e : Wire.batch c w with _ | b
      exacts [rfl, absurd (h b e) (Nat.not_lt_zero _)]), fun _ _ => id⟩, rfl, rfl, rfl⟩

/-- The offer of the coordinator for batch `b`. -/
def offerOf (Y : Trial) (b : ℕ) (z : Y.ρ.Z) (named : ℕ → Vec 6 ℤ) : Y.G.Offer Y.ρ :=
  ⟨b, z, named, fun i => Y.known.mask (Classical.arbitrary _, i), fun i => Y.known.blind (Classical.arbitrary _, i)⟩
/-- The public memory after the first pass of batch `b`. -/
def passedAt (m : Y.Mem) (b : ℕ) : Y.Mem := { m.name (some b) Y.points with passed := update m.passed b True }
/-- The newest offer fixes the masks and blinds under its digest, also if an earlier batch has the same digest. -/
theorem agree_batch (a : Stands d m) (k : Keeps { m with reqs := m.reqs ++ [q] } m') (g : Y.G.Dg) :
    Agree { d with reqs := d.reqs ++ [q], digest := update d.digest d.reqs.length (some g) }
      (passedAt { m'.offer g (offerOf Y d.reqs.length z named) with digest := update m'.digest d.reqs.length (some g) } d.reqs.length) := by
  rw [k]
  refine ⟨⟨congrArg (· ++ [q]) a.reqs, congrArg (update · _ _) a.digest, nofun, a.pads, fun l c w h => ?_, fun b hb => ?_⟩,
    fun x hx => ?_⟩
  · by_cases c' : Wire.batch c w = some d.reqs.length
    · exact if_pos c'
    · refine (if_neg c').trans (a.named l c w fun b e => ?_)
      have := h b e
      have : b ≠ d.reqs.length := fun e' => c' (e' ▸ e)
      simp only [List.length_append, List.length_singleton] at *
      omega
  · simp only [List.length_append, List.length_singleton] at hb
    exact fun c => a.later b (by omega) ((update_of_ne (by omega : b ≠ d.reqs.length) _ _).mp c)
  · simp only [List.length_append, List.length_singleton, add_left_inj] at hx
    generalize e : Mem.tag _ x = y
    have c : y.1 = g := by rw [← e, Mem.tag, hx]; simp
    exact ⟨if_pos c, if_pos c⟩

theorem sure_verdicts (l : List (Protocol.Batch Y.Γ.N)) (hb : s.batches = l ++ [⟨q, true, false, false⟩])
    (hj : ∀ j ∈ q.prep \ Y.C, (s.party j).joined l.length = some true) (new : ¬ m.passed l.length) :
    Y.Likely 0 (toAll Y.H Y.E Y.C q.prep (.verdict · l.length true Y.points)) ((m, s), T) fun _ s' => (∃ p, s'.1.2 =
      { Y.scene.putAll s (q.prep \ Y.C) fun _ x => x.verdict l.length q true with batches := l ++ [⟨q, true, false, p⟩] }) ∧
      s'.1.1 = (if q.prep \ Y.C = ∅ then m else passedAt m l.length) ∧ s'.2 = T :=
  sure_toAll q.prep _ (fun D s' => (∃ p, s'.1.2 =
    { Y.scene.putAll s D fun _ x => x.verdict l.length q true with batches := l ++ [⟨q, true, false, p⟩] }) ∧
      s'.1.1 = (if D = ∅ then m else passedAt m l.length) ∧ s'.2 = T)
    ⟨⟨false, by rw [putAll_empty (E := Y.scene), ← hb]⟩, (if_pos rfl).symm, rfl⟩ fun D _ j hj' nj ⟨⟨m₁, s'⟩, T₁⟩ ⟨⟨p, e⟩, k, t⟩ => by
    dsimp only at e k t
    have e1 : s'.batches[l.length]? = some ⟨q, true, false, p⟩ := by rw [e]; simp
    have e2 : s'.party j = s.party j := by
      rw [e]; exact putAll_out (E := Y.scene) (st := s) (f := fun _ x => x.verdict l.length q true) nj
    have e3 : Y.scene.host (.inr (.verdict j l.length true)) s' = pure (.done, { s' with
        party := update s'.party j ((s'.party j).verdict l.length q true)
        batches := s'.batches.set l.length ⟨q, true, false, p || true⟩ }) := by
      simp only [Scene.host, Protocol.host, e1]
      exact if_pos ⟨(mem_sdiff.1 hj').2, e2 ▸ hj j hj', fun _ => ⟨trivial, rfl⟩⟩
    refine likely_ask (acts_verdict e3) ⟨⟨p || true, ?_⟩, ?_, t⟩
    · dsimp only
      rw [e2, e, update_putAll (E := Y.scene) (f := fun _ x => x.verdict l.length q true)]
      simp [Scene.putAll]
    · dsimp only
      rw [if_neg (insert_ne_empty _ _), k]
      by_cases c : D = ∅
      · rw [if_pos c, if_pos new]; rfl
      · rw [if_neg c, if_neg (by simp [passedAt])]

/-- What a batch leaves, with the values `x`. -/
structure Batched (d m : Y.Mem) (st : Y.St) (T : Y.Tb) (q : BatchReq Y.Γ.N) (named : ℕ → Vec 6 ℤ) (d' : Y.Mem) (s : Y.Full)
    (x : Held Y.ρ) : Prop where
  state : ∃ p, s.1.2 = batched (E := Y.scene) st q x p
  agree : Agree d' s.1.1
  reqs : d'.reqs = d.reqs ++ [q]
  runs : s.1.1.runs = m.runs
  table : s.2 = T
  laid : ∃ k f g ω ζ, x = laid Y.scene q st.batches.length named st.values k f g ω ζ
theorem near_batch (h : MayBatch (E := Y.scene) st q named) (a : Stands d m) (len : d.reqs.length = st.batches.length)
    (honest : (q.prep \ Y.C).Nonempty) :
    Y.Near 0 (batch Y.H Y.E Y.C Y.known Y.points d q z named) ((m, st), T)
      (law (Y.scene.vals.go st.batches.length q z named st.values)) (Batched d m st T q named) := by
  set b := st.batches.length with hb
  set s0 : Y.St := { st with batches := st.batches ++ [⟨q, false, false, false⟩] }
  have e0 : s0.batches[b]? = some ⟨q, false, false, false⟩ := by simp [s0, b]
  set s1 := Y.scene.putAll s0 (q.prep \ Y.C) fun _ => joinedTo (E := Y.scene) b q
  have joined j (hj : j ∈ q.prep \ Y.C) : (s1.party j).joined b = some true := by rw [putAll_in (E := Y.scene) hj]; simp [joinedTo]
  let s2 (x : Held Y.ρ) : Y.St := { s1 with
    batches := st.batches ++ [⟨q, true, false, false⟩], count := st.count + q.attempts.length
    owner := fun x => if x ∈ partsOf q .kept then some (b, (partsOf q .kept).idxOf x) else st.owner x, values := x }
  have e2 : Y.scene.host (.inr (.go b z named)) s1 = Y.scene.vals.go b q z named st.values >>= fun x => pure (.done, s2 x) := by
    have : s1.batches[b]? = some ⟨q, false, false, false⟩ := e0
    simp only [Scene.host, Protocol.host, this]
    rw [if_pos ⟨trivial, h.card, fun j hj hc => by rw [joined j (mem_sdiff.2 ⟨hj, hc⟩)]; simp, h.count, h.named⟩]
    simp [s2, s1, s0, b, Scene.putAll]
  unfold batch
  rw [len]
  refine Near.mono (ε := 0 + (0 + (0 + (0 + (0 + 0))))) ?_ (fun _ _ _ => id) (by simp)
  refine (likely_ask (ε := 0) (o := .plain .done) (m' := { m with reqs := m.reqs ++ [q] }) (st' := s0)
    (A := fun _ s => s = (({ m with reqs := m.reqs ++ [q] }, s0), T)) rfl rfl).near fun _ _ e => ?_
  subst e
  refine (sure_put q.prep (.join · b) (fun _ => joinedTo (E := Y.scene) b q) (fun _ => trivial) (fun j => acts_join j b)
    fun j hj s c c' => ?_).near fun _ ⟨⟨m₁, s⟩, T₁⟩ ⟨e, k, t⟩ => ?_
  · have may : MayJoin Y.Γ s j b q := by
      have := h.join j hj
      unfold MayJoin Protocol.State.From at this ⊢
      rw [c, c']; exact this
    simp only [Scene.host, Protocol.host, c', e0]
    rw [if_pos ⟨(mem_sdiff.1 hj).2, may⟩, c]; rfl
  dsimp only at e k t
  subst e t
  have known : m₁.known ≠ none := by rw [k]; exact a.known
  refine (near_ask (A := fun o s _ => ∃ g, o = .digest g ∧ s = ((m₁.offer g (offerOf Y b z named), s1), T₁))
    (acts_offer known (offerOf Y b z named)) fun g _ => ⟨g, rfl, rfl⟩).toLikely.near fun _ _ ⟨g, e, e'⟩ => ?_
  subst e e'
  let m₂ : Y.Mem := { m₁.offer g (offerOf Y b z named) with digest := update m₁.digest b (some g) }
  refine (near_ask (A := fun _ s x => s = ((m₂, s2 x), T₁) ∧ x ∈ (law (Y.scene.vals.go b q z named st.values)).support)
    (acts_go (y := offerOf Y b z named) (by simp [Mem.offer]) e2) fun _ hx => ⟨rfl, hx⟩).likely fun _ _ x ⟨e, hx⟩ => ?_
  subst e
  refine (sure_verdicts (s := s2 x) (m := m₂) st.batches rfl joined (show ¬ m₁.passed b by rw [k]; exact a.later b len.le)).bind
    fun _ ⟨⟨m₃, s⟩, T₃⟩ ⟨⟨p, e⟩, k', t⟩ => .pure ⟨⟨p, ?_⟩, ?_, rfl, ?_, t, mem_go (E := Y.scene) hx⟩
  · dsimp only at e ⊢
    rw [e]
    simp only [batched, Scene.putAll, s2, s1, s0]
    congr 1
    funext j
    split_ifs <;> rfl
  · dsimp only at k' ⊢
    rw [k', if_neg honest.ne_empty, ← hb, ← len]
    simp only [m₂, ← len]
    exact agree_batch a k g
  · dsimp only at k' ⊢
    rw [k', if_neg honest.ne_empty]
    exact k.runs
end ExactSeeds.SlotRuns.Proof.Trial
