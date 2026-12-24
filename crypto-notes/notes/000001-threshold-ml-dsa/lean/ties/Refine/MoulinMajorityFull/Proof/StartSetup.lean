import Refine.MoulinMajorityFull.Proof.LocalRulesEnds
open Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup}

def setupH (K : Kem) (d : Duty G) (H : Here G) (u u2 : MoulinMajority.Stream) : Here G :=
  let l := H.l; let t := l.task; let j := l.party
  let targets := (l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)
  let e := targets.foldl (fun (acc : List (Party G × Bytes × Coins) × ℕ) i =>
    (acc.1 ++ [(i, (K.enc (d.hostKey i) (fix 32 (u.read acc.2 32))).1, (K.enc (d.hostKey i) (fix 32 (u.read acc.2 32))).2)],
      acc.2 + 32)) ([], 0)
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

theorem setup_ends (K : Kem) (d : Duty G) (H : Here G) (L0 L1 L2 : Line) (y1 y2 : Bytes)
    (h1 : L0.fresh (if H.l.task.attempts = 0 then 0 else 2) = (some (.fresh (some y1)), L1))
    (h2 : H.l.task.attempts = 0 → L1.fresh 1 = (some (.fresh (some y2)), L2))
    (hk : ∀ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party), K.key (d.hostKey i)) :
    EndsR X (setup K d) H L0 (.ok ((), setupH K d H (X.source y1) (X.source y2))) (if H.l.task.attempts = 0 then L2 else L1) := by
  unfold setup
  refine endsR_bind_ok (endsR_get H L0) ?_
  refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh h1))) ?_
  simp only [Option.map_some]
  refine endsR_bind_ok (endsR_lift (endsP_foldlM_quiet X _
    (fun (acc : List (Party G × Bytes × Coins) × ℕ) i =>
      (acc.1 ++ [(i, (K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))).1,
        (K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))).2)], acc.2 + 32))
    _ ([], 0) L1 ?_)) ?_
  · intro b i hi l
    have := endsP_need (X := X) (K.key (d.hostKey i)) Halt.fail l
    rw [if_pos (hk i hi)] at this
    exact endsP_bind_ok this (endsP_pure _ _)
  · by_cases ht : H.l.task.attempts = 0
    · rw [if_pos ht, if_pos ht]
      refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh (h2 ht)))) ?_
      simp only [Option.map_some]
      refine endsR_bind_ok (endsR_pure _ _ _) ?_
      convert endsR_set (X := X) H _ L2 using 3
      simp only [setupH, if_pos ht]
    · rw [if_neg ht, if_neg ht]
      refine endsR_bind_ok (endsR_pure _ _ _) ?_
      convert endsR_set (X := X) H _ L1 using 3
      simp only [setupH, if_neg ht]

theorem setup_source (K : Kem) (d : Duty G) (H : Here G) (L0 L1 : Line) (h1 : L0.fresh (if H.l.task.attempts = 0 then 0 else 2) = (some (.fresh none), L1)) :
    EndsR X (setup K d) H L0 (.error .source) L1 := by
  unfold setup
  refine endsR_bind_ok (endsR_get H L0) ?_
  refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh h1))) ?_
  simp only [Option.map_none]
  exact endsR_lift_err (endsP_halt _ _)

theorem setup_fail (K : Kem) (d : Duty G) (H : Here G) (L0 L1 : Line) (y1 : Bytes)
    (h1 : L0.fresh (if H.l.task.attempts = 0 then 0 else 2) = (some (.fresh (some y1)), L1))
    (hk : ∃ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party), ¬ K.key (d.hostKey i)) :
    EndsR X (setup K d) H L0 (.error .fail) L1 := by
  unfold setup
  refine endsR_bind_ok (endsR_get H L0) ?_
  refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh h1))) ?_
  simp only [Option.map_some]
  refine endsR_bind_err (endsR_lift_err ?_)
  generalize ((H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party)) = xs at hk
  suffices ∀ (b : List (Party G × Bytes × Coins) × ℕ), EndsP X (xs.foldlM (fun (acc : List (Party G × Bytes × Coins) × ℕ) i => do
      need (K.key (d.hostKey i))
      let y := K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))
      pure (acc.1 ++ [(i, y.1, y.2)], acc.2 + 32)) b) L1 (.error .fail) L1 from this ([], 0)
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
      have hn := endsP_need (X := X) (K.key (d.hostKey i)) Halt.fail L1
      rw [if_pos hi] at hn
      exact endsP_bind_ok (endsP_bind_ok hn (endsP_pure _ _)) (ih hk' _)
    · have hn := endsP_need (X := X) (K.key (d.hostKey i)) Halt.fail L1
      rw [if_neg hi] at hn
      exact endsP_bind_err (endsP_bind_err hn)

theorem setup_source2 (K : Kem) (d : Duty G) (H : Here G) (L0 L1 L2 : Line) (y1 : Bytes)
    (h1 : L0.fresh (if H.l.task.attempts = 0 then 0 else 2) = (some (.fresh (some y1)), L1)) (ht : H.l.task.attempts = 0) (h2 : L1.fresh 1 = (some (.fresh none), L2))
    (hk : ∀ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party), K.key (d.hostKey i)) :
    EndsR X (setup K d) H L0 (.error .source) L2 := by
  unfold setup
  refine endsR_bind_ok (endsR_get H L0) ?_
  refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh h1))) ?_
  simp only [Option.map_some]
  refine endsR_bind_ok (endsR_lift (endsP_foldlM_quiet X _
    (fun (acc : List (Party G × Bytes × Coins) × ℕ) i =>
      (acc.1 ++ [(i, (K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))).1,
        (K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))).2)], acc.2 + 32))
    _ ([], 0) L1 ?_)) ?_
  · intro b i hi l
    have := endsP_need (X := X) (K.key (d.hostKey i)) Halt.fail l
    rw [if_pos (hk i hi)] at this
    exact endsP_bind_ok this (endsP_pure _ _)
  · rw [if_pos ht]
    refine endsR_bind_ok (endsR_lift (endsP_query (ends_fresh h2))) ?_
    simp only [Option.map_none]
    exact endsR_lift_err (endsP_halt _ _)
end Refine.MoulinMajorityFull
