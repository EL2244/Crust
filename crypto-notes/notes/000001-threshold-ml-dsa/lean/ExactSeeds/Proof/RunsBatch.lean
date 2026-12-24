import ExactSeeds.Proof.RunsBase
/-! # A batch that all honest preparers join and pass -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {α β : Type} {st s : E.St} {q : BatchReq E.Γ.N} {b : ℕ} {z : E.ρ.Z} {named : ℕ → Vec 6 ℤ}
/-- New values under the index `b`, and old ones elsewhere. -/
def here {α : Type} (b : ℕ) (new : ℕ → α) (old : Name → α) : Name → α := fun x => if x.1 = b then new x.2 else old x
section Held
variable (E) (b) (q) (named) (h : Held E.ρ) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate)
/-- The wires with the new parts and gates of batch `b`. -/
def grown : Held E.ρ := { h with
  kept := here b k h.kept, fresh := here b f h.fresh, parts := here b (q.attempts.getD · default) h.parts
  gate := here b (fun i p => (g i p).val + named i p) h.gate }
def madeOf : Made := ⟨k, f, fun i => if i < q.attempts.length then (grown E q b named h k f g).nonce (b, i) else 0, g⟩
/-- The same with their slots. -/
def laid (ω : E.ρ.Coins) (ζ : ℕ → PerSlot Fp) : Held E.ρ :=
  let o (i : ℕ) (P : Part) (j : ℕ) : Choice := (E.ρ.place ω i P j, E.ρ.number ω ζ i P j)
  { grown E q b named h k f g with
    slot := here b (fun i => fun
      | .low, j => slotOf E.Γ.σ.low 64 (spotsW (E.a.2.app (modq ((madeOf E q b named h k f g).nonces i)))) j (ζ i .low j) (o i .low j)
      | .kept, j => slotOf E.Γ.σ.kept 32 (spotsY (k i)) j (ζ i .kept j) (o i .kept j)
      | .fresh, j => slotOf E.Γ.σ.fresh 32 (spotsY (f i)) j (ζ i .fresh j) (o i .fresh j)) h.slot
    spoils := update h.spoils b (some (madeOf E q b named h k f g, ζ, ω)) }
theorem go_eq : E.vals.go b q z named h = (do
    let k ← several q.kept (nonce 3) 0; let f ← several q.fresh (nonce 2) 0; let g ← several q.gates (unif Gate) 0
    let ω ← sample (E.ρ.coins z (madeOf E q b named h k f g)); let ζ ← masks E.Γ.σ q
    pure (laid E q b named h k f g ω ζ)) := by
  simp only [Scene.vals, trueValues]
  congr 1
end Held

/-- The memory of a party that has joined batch `b`. -/
def joinedTo (b : ℕ) (q : BatchReq E.Γ.N) (p : Local E.Γ.N) : Local E.Γ.N :=
  { p with
    joined := update p.joined b (some true)
    hold := fun k x => if x ∈ partsOf q k ∧ x.1 ≠ b then .locked b else p.hold k x }
/-- The state after the batch has passed at all honest preparers, with the wires `h`. -/
def batched (st : E.St) (q : BatchReq E.Γ.N) (h : Held E.ρ) (passed : Bool) : E.St :=
  { E.putAll st (q.prep \ E.C) fun _ p => (joinedTo st.batches.length q p).verdict st.batches.length q true with
    batches := st.batches ++ [⟨q, true, false, passed⟩], count := st.count + q.attempts.length
    owner := fun x => if x ∈ partsOf q .kept then some (st.batches.length, (partsOf q .kept).idxOf x) else st.owner x
    values := h }
/-- All honest preparers may join, and the batch may go on. -/
structure MayBatch (st : E.St) (q : BatchReq E.Γ.N) (named : ℕ → Vec 6 ℤ) : Prop where
  join : ∀ j ∈ q.prep \ E.C, MayJoin E.Γ { st with batches := st.batches ++ [⟨q, false, false, false⟩] } j st.batches.length q
  card : #q.prep = E.Γ.M
  count : st.count + q.attempts.length ≤ E.cap
  named : ∀ g k, 0 ≤ named g k ∧ named g k ≤ E.Γ.f * 1023

theorem ends_verdicts (l : List (Batch E.Γ.N)) (hb : s.batches = l ++ [⟨q, true, false, false⟩])
    (hj : ∀ j ∈ q.prep \ E.C, (s.party j).joined l.length = some true) :
    E.Ends (toAll E.Γ E.ρ E.C q.prep (.verdict · l.length true)) s fun _ s' => ∃ p, s' =
      { E.putAll s (q.prep \ E.C) fun _ x => x.verdict l.length q true with batches := l ++ [⟨q, true, false, p⟩] } :=
  ends_toAll q.prep _ (fun D _ s' => ∃ p, s' =
    { E.putAll s D fun _ x => x.verdict l.length q true with batches := l ++ [⟨q, true, false, p⟩] })
    ⟨false, by rw [putAll_empty, ← hb]⟩ fun D _ j hj' nj _ s' ⟨p, e⟩ => by
    have e1 : s'.batches[l.length]? = some ⟨q, true, false, p⟩ := by rw [e]; simp
    have e2 : s'.party j = s.party j := by rw [e]; exact putAll_out (st := s) (f := fun _ x => x.verdict l.length q true) nj
    refine ends_ask (o := .done) (st' := { s' with
      party := update s'.party j ((s'.party j).verdict l.length q true)
      batches := s'.batches.set l.length ⟨q, true, false, p || true⟩ }) ?_ ⟨p || true, ?_⟩
    · simp only [Scene.host, Protocol.host, e1]
      exact if_pos ⟨(mem_sdiff.1 hj').2, e2 ▸ hj j hj', fun _ => ⟨trivial, rfl⟩⟩
    · rw [e2, e, update_putAll (f := fun _ x => x.verdict l.length q true)]
      simp [Scene.putAll]

/-- The batch draws its wires, and then ends in the state `batched`. -/
theorem serve_batch (h : MayBatch st q named) : ∃ passed : Held E.ρ → Bool,
    (batch E.Γ E.ρ E.C st.batches.length q z named).serve E.host st =
      E.vals.go st.batches.length q z named st.values >>= fun x => pure ((), batched st q x (passed x)) := by
  set b := st.batches.length
  set s0 : E.St := { st with batches := st.batches ++ [⟨q, false, false, false⟩] }
  have e0 : s0.batches[b]? = some ⟨q, false, false, false⟩ := by simp [s0, b]
  obtain ⟨_, _, e1, rfl⟩ := ends_put (st := s0) q.prep (.join · b) (fun _ => joinedTo b q) fun j hj s c c' => by
    have may : MayJoin E.Γ s j b q := by
      have := h.join j hj
      unfold MayJoin State.From at this ⊢
      rw [c, c']; exact this
    simp only [Scene.host, Protocol.host, c', e0]
    rw [if_pos ⟨(mem_sdiff.1 hj).2, may⟩, c]; rfl
  set s1 := E.putAll s0 (q.prep \ E.C) fun _ => joinedTo b q
  have joined j (hj : j ∈ q.prep \ E.C) : (s1.party j).joined b = some true := by rw [putAll_in hj]; simp [joinedTo]
  let s2 (x : Held E.ρ) : E.St := { s1 with
    batches := st.batches ++ [⟨q, true, false, false⟩], count := st.count + q.attempts.length
    owner := fun x => if x ∈ partsOf q .kept then some (b, (partsOf q .kept).idxOf x) else st.owner x, values := x }
  have e2 : E.host (.inr (.go b z named)) s1 = E.vals.go b q z named st.values >>= fun x => pure (.done, s2 x) := by
    have : s1.batches[b]? = some ⟨q, false, false, false⟩ := e0
    simp only [Scene.host, Protocol.host, this]
    rw [if_pos ⟨trivial, h.card, fun j hj hc => by rw [joined j (mem_sdiff.2 ⟨hj, hc⟩)]; simp, h.count, h.named⟩]
    simp [s2, s1, s0, b, Scene.putAll]
  choose o s3 e3 p e4 using fun x => ends_verdicts (s := s2 x) st.batches rfl joined
  refine ⟨p, ?_⟩
  simp only [batch, serve_seq, ask, serve_call]
  erw [pure_bind, e1, pure_bind, e2]
  simp only [bind_assoc, pure_bind]
  congr 1; funext x
  erw [e3]
  rw [pure_bind, e4]
  simp only [serve_pure, batched, Scene.putAll, s2, s1, s0]
  congr 3
  funext j
  split_ifs <;> rfl

/-- The distribution of a result after a batch, if it depends on the new parts and gates alone. -/
theorem law_batch (h : MayBatch st q named) (K : Driver E.Γ E.ρ α) (F : α × E.St → β)
    (ν : (ℕ → Vec 3 ℤ) → (ℕ → Vec 2 ℤ) → (ℕ → Gate) → Prog Empty (fun _ => Unit) β)
    (hν : ∀ k f g ω ζ p, (F <$> K.serve E.host (batched st q (laid E q st.batches.length named st.values k f g ω ζ) p)).Same
      (ν k f g)) :
    (F <$> (batch E.Γ E.ρ E.C st.batches.length q z named >>= fun _ => K).serve E.host st).Same (do
      ν (← several q.kept (nonce 3) 0) (← several q.fresh (nonce 2) 0) (← several q.gates (unif Gate) 0)) := by
  obtain ⟨p, e⟩ := serve_batch (z := z) h
  rw [serve_seq, e, go_eq]
  simp only [bind_assoc, pure_bind, map_bind]
  refine .right _ fun k => .right _ fun f => .right _ fun g => ?_
  refine .trans (.right _ fun ω => .right _ fun ζ => hν k f g ω ζ _) (.trans (.sample_const _ _) fun σ h s => ?_)
  generalize masks E.Γ.σ q = m
  induction m using Prog.induction_do with
  | hp => rfl
  | hs _ l k ih => simp only [bind_assoc, lawWith_sample_seq, ih, PMF.bind_const]
  | hc x => exact x.elim
end ExactSeeds.Proof.Runs
