import Refine.MoulinMajority.Join.RulesEnds
open Rust MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup}

def setupH (K : Kem) (d : Duty G) (H : Here G) (u u2 : MoulinMajority.Stream) : Here G :=
  let l := H.l; let t := l.task; let j := l.party
  let targets := (l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)
  let e := targets.foldl (fun (accept : List (Party G × Bytes × Coins) × ℕ) i =>
    (accept.1 ++ [(i, (K.enc (d.hostKey i) (fix 32 (u.read accept.2 32))).1, (K.enc (d.hostKey i) (fix 32 (u.read accept.2 32))).2)],
      accept.2 + 32)) ([], 0)
  let up : MoulinMajority.Stream × ℕ := if t.attempts = 0 then (u2, 0) else (u, e.2)
  let nonce := up.1.read up.2 64
  let seeds := (List.range (if j ∈ t.rounders then t.candidates else 0)).map fun c => up.1.read (up.2 + 64 + 64 * c) 64
  let sentOf : Party G → Bytes × Coins := fun i => ((e.1.find? (·.1 = i)).map fun x => (x.2.1, x.2.2)).getD ([], 0)
  { H with l := { l with nonce := nonce }, seeds := seeds, keys := d.keys, sent := sentOf }

theorem foldl_snd_id {β γ : Type} (g : β → γ → β) (xs : List γ) (b : β) (l : Line) :
    (xs.foldl (fun (q : β × Line) x => (g q.1 x, q.2)) (b, l)).2 = l := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => exact ih _

variable (X : Tables)
theorem endsP_foldlM_quiet {β γ : Type} (f : β → γ → Prg β) (g : β → γ → β) (xs : List γ) (b : β) (l : Line)
    (hf : ∀ b, ∀ x ∈ xs, ∀ l, EndsP X (f b x) l (.ok (g b x)) l) : EndsP X (xs.foldlM f b) l (.ok (xs.foldl g b)) l := by
  have := endsP_foldlM (X := X) (fun _ => True) f g (fun _ _ l => l) xs b l (fun b x hx l _ => ⟨hf b x hx l, trivial⟩) trivial
  simpa [foldl_snd_id] using this

/-- The line after a seed is read. -/
abbrev Line.later (l : Line) : Line := { l with host := l.host.later }
theorem setup_ends (K : Kem) (d : Duty G) (H : Here G) (L0 : Line)
    (hk : ∀ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party), K.key (d.hostKey i)) :
    EndsR X (setup K d) H L0 (.ok ((), setupH K d H (L0.host.source X) (L0.host.later.source X)))
      (if H.l.task.attempts = 0 then L0.later.later else L0.later) := by
  unfold setup
  refine endsR_bind_ok (endsR_get H L0) ?_
  refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh L0))) ?_
  refine endsR_bind_ok (endsR_lift (endsP_foldlM_quiet X _
    (fun (accept : List (Party G × Bytes × Coins) × ℕ) i =>
      (accept.1 ++ [(i, (K.enc (d.hostKey i) (fix 32 ((L0.host.source X).read accept.2 32))).1,
        (K.enc (d.hostKey i) (fix 32 ((L0.host.source X).read accept.2 32))).2)], accept.2 + 32))
    _ ([], 0) L0.later ?_)) ?_
  · intro b i hi l
    have := endsP_need (X := X) (K.key (d.hostKey i)) Halt.refused l
    rw [if_pos (hk i hi)] at this
    exact endsP_bind_ok this (endsP_pure _ _)
  · dsimp only
    by_cases ht : H.l.task.attempts = 0
    · rw [if_pos ht, if_pos ht]
      refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh L0.later))) ?_
      refine endsR_bind_ok (endsR_pure _ _ _) ?_
      convert endsR_set (X := X) H _ L0.later.later using 3
      simp only [setupH, if_pos ht]
    · rw [if_neg ht, if_neg ht]
      refine endsR_bind_ok (endsR_pure _ _ _) ?_
      convert endsR_set (X := X) H _ L0.later using 3
      simp only [setupH, if_neg ht]

theorem setup_fail (K : Kem) (d : Duty G) (H : Here G) (L0 : Line)
    (hk : ∃ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party), ¬ K.key (d.hostKey i)) :
    EndsR X (setup K d) H L0 (.error .refused) L0.later := by
  unfold setup
  refine endsR_bind_ok (endsR_get H L0) ?_
  refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh L0))) ?_
  refine endsR_bind_err (endsR_lift_err ?_)
  generalize ((H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party)) = xs at hk
  suffices ∀ (b : List (Party G × Bytes × Coins) × ℕ), EndsP X (xs.foldlM (fun (accept : List (Party G × Bytes × Coins) × ℕ) i => do
      need (K.key (d.hostKey i)) .refused
      let y := K.enc (d.hostKey i) (fix 32 ((L0.host.source X).read accept.2 32))
      pure (accept.1 ++ [(i, y.1, y.2)], accept.2 + 32)) b) L0.later (.error .refused) L0.later from this ([], 0)
  induction xs with
  | nil => simp at hk
  | cons i xs ih =>
    intro b
    rw [List.foldlM_cons]
    by_cases hi : K.key (d.hostKey i)
    · have hk' : ∃ i ∈ xs, ¬ K.key (d.hostKey i) := by
        obtain ⟨i', hi', hn⟩ := hk
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact absurd hi hn
        · exact ⟨i', hi', hn⟩
      have hn := endsP_need (X := X) (K.key (d.hostKey i)) Halt.refused L0.later
      rw [if_pos hi] at hn
      exact endsP_bind_ok (endsP_bind_ok hn (endsP_pure _ _)) (ih hk' _)
    · have hn := endsP_need (X := X) (K.key (d.hostKey i)) Halt.refused L0.later
      rw [if_neg hi] at hn
      exact endsP_bind_err (endsP_bind_err hn)

end Refine.Moulin
