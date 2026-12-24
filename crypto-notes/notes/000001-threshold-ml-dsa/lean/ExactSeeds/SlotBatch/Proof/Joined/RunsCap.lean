import ExactSeeds.SlotBatch.Statement.Runs
import ExactSeeds.SlotBatch.Proof.Joined.GuessTools
/-! # A cap on the starts at one holder bounds the joined runs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite Guess
open SlotRuns (Engine)
open SeedEngine.Setting (Call real)

theorem grows_le {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {o : Q → Bool} (μ : σ → ℕ)
    (hh : ∀ x s, Leaves (fun r => μ r.2 ≤ μ s + (o x).toNat) (h x s)) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (s : σ) :
    Leaves (fun r => μ r.2 ≤ μ s + n) (p.serve h s) := by
  induction p generalizing s n with
  | ret a => exact Nat.le_add_right _ _
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih =>
    refine leaves_seq (leaves_mono (hh x s) fun y hy => leaves_mono (ih y.1 (hp.2 y.1) y.2) fun r hr => ?_)
    have := hp.1
    omega
theorem map_same {Q α β : Type} {R : Q → Type} {f g : α → β} {p : Prog Q R α} (h : Leaves (fun a => f a = g a) p) :
    f <$> p = g <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {C : Finset G.H}
theorem joined_le (m : S.Memory) {i} (hi : i ∉ C) : m.joined C ≤ (m.runs i).length :=
  le_trans (card_le_card (t := ((m.runs i).map (·.2.1)).toFinset) fun _ h => by
    simp only [mem_filter, mem_univ, true_and] at h
    exact List.mem_toFinset.2 (List.mem_map.2 (h i hi))) ((List.toFinset_card_le _).trans_eq (List.length_map _))
theorem host_runs {Q τ : Type} {R : Q → Type} (engine below) (i : G.H) (x : S.Calls) (s : S.Memory × τ) :
    Leaves (fun r => (r.2.1.runs i).length ≤ (s.1.runs i).length +
      (match x with | .inr (.start j _) => decide (j = i) | _ => false).toNat) (host (Q := Q) (R := R) engine C below x s) := by
  obtain ⟨m, w⟩ := s
  have shut (j n) : (update m.runs j ((m.runs j).modify n fun y => (y.1, y.2.1, false)) i).length ≤ (m.runs i).length := by
    by_cases c : i = j
    · subst c; simp
    · rw [update_of_ne c]
  rcases x with z | x
  · exact leaves_map (leaves_all (fun _ => le_rfl) _)
  cases x <;> simp only [host]
  case fix => exact leaves_map (leaves_all (fun _ => le_rfl) _)
  case draw => exact leaves_map (leaves_all (fun a => by cases a <;> exact le_rfl) _)
  case start j x =>
    refine leaves_map (leaves_all (fun a => ?_) _)
    rcases a with _ | ⟨rid, macs⟩
    · exact Nat.le_add_right _ _
    · by_cases c : i = j
      · subst c; simp
      · simp [update_of_ne c]
  case join j b y =>
    split
    exacts [leaves_map (leaves_all (fun a => by cases a <;> first | exact shut .. | exact le_rfl) _), le_rfl]
  case round j b y =>
    split
    exacts [leaves_map (leaves_all (fun a => by cases a <;> first | exact shut .. | exact le_rfl) _), le_rfl]
  case verdict j b y =>
    split
    exacts [leaves_any fun _ => leaves_any fun a => by cases a <;> exact shut .., le_rfl]
  case under kid y =>
    split
    exacts [leaves_map (leaves_all (fun _ => le_rfl) _), le_rfl]

theorem oneCap : OneCap := by
  refine fun H Γ G S C runs cap strong i hi => ⟨fun B calls => ?_, fun Y P W B calls => ?_⟩
  · refine map_same (leaves_mono (grows_le (fun u : S.Memory × S.Worlds => (u.1.runs i).length) (host_runs _ _ i) calls _)
      fun r hr => propext (and_iff_right ((joined_le _ hi).trans (hr.trans_eq (Nat.zero_add _)))))
  · refine map_same (leaves_mono (grows_le (fun u : S.Memory × S.Stores => (u.1.runs i).length) (fun x s => ?_) calls _)
      fun r hr => propext (and_iff_right ((joined_le _ hi).trans (hr.trans_eq (Nat.zero_add _)))))
    rcases x with (c | ⟨j, n⟩) | c
    exacts [leaves_map (leaves_all (fun _ => le_rfl) _), leaves_map (leaves_all (fun _ => le_rfl) _), 
      host_runs (C := C) (fun c => call (R := Above.Ans Y W) (.inr (.run c))) (fun kid => onStore Y H C kid (streamed Y W kid)) i c s]
end ExactSeeds.SlotBatch.Joined.Proof
