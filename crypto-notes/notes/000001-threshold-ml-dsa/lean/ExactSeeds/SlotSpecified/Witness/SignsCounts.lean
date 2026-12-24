import ExactSeeds.SlotSpecified.Witness.SignsPlan
import ExactSeeds.SlotSpecified.Proof.CountWhole
/-! # The calls of the coordinator -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Few)
open SeedEngine.Specified.Witness (untilVerdict via_none pages_count)
open Specified.Proof (Handed Tally)

section Tools
variable {Q α β γ : Type} {R : Q → Type}
theorem calls_unmap {o : Q → Bool} {f : α → β} {p : Prog Q R α} {n} (h : (f <$> p).Calls o n) : p.Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem few_then {t : (c : Q) → R c → Option γ} {f : α → β} {p : Prog Q R α} {δ : Type} {k : α → Prog Q R δ} {m T}
    (h : Few t m (f <$> p) T) (hk : ∀ a T, #T ≤ m → Few t m (k a) T) : Few t m (p >>= k) T := by
  induction p generalizing T with
  | ret a => exact hk a T h
  | draw l u ih => exact fun b => ih b (h b)
  | ask c u ih => exact fun r => ih r (h r)
theorem few_idle {t : (c : Q) → R c → Option γ} {o : Q → Bool} (ho : ∀ c r, (t c r).isSome → o c) {p : Prog Q R α} (h : p.Calls o 0)
    {m T} (hT : #T ≤ m) : Few t m p T := by
  induction p with
  | ret a => exact hT
  | draw l u ih => exact fun b => ih b (h b)
  | ask c u ih =>
    intro r
    have e : t c r = none := by
      by_contra n
      have := h.1
      simp [ho c r (Option.isSome_iff_ne_none.2 n)] at this
    rw [e, Option.toFinset_none, union_empty]
    exact ih r ((h.2 r).mono (Nat.sub_le ..))
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {A : Mat}
theorem raise_calls (β : G.H → (Z.Y A).Beside) {b : ℕ} (hb : ∑ k, (Z.Y A).first.count k ≤ b) (c) :
    (raise β c).Calls (fun _ => true) ((1 + b) * true.toNat) := by
  rw [Bool.toNat_true, mul_one]
  have hh (w) : (call (R := Under.Ans (Z := Z) (A := A)) (.hash w)).Calls (fun _ => true) 1 := .call_one _
  rcases c with (h | _) | c
  · rcases h with _ | _ | ⟨_, _ | _, _⟩ | _ <;> simp only [raise, SeedEngine.Specified.Hashing.expand,
      SeedEngine.Specified.Hashing.ask, via_map, via_call, via_bind]
    case coin.false => exact .bind (hh _) fun _ => .map ((pages_count (b := 1) (fun _ _ => hh _) _ _).mono (by omega))
    all_goals first | exact (hh _).mono (by omega) | exact .map ((hh _).mono (by omega))
  · exact (Prog.Calls.call_one _).mono (by omega)
  · cases c <;> exact (Prog.Calls.call_one _).mono (by omega)
/-- Calls for time. -/
def isClock : Under Z A → Bool
  | .clock .. => true
  | _ => false
theorem raise_clock (β : G.H → (Z.Y A).Beside) (c) : (raise β c).Calls isClock 0 := by
  rcases c with (h | _) | c
  · exact via_none (fun _ => .call_zero rfl _) _
  · exact .call_zero rfl _
  · cases c <;> exact .call_zero rfl _
variable {β : G.H → (Z.Y A).Beside} {x : (S.J A).Session} {pk : Online.Key} {b n : ℕ}
theorem raised_calls (hb : ∑ k, (Z.Y A).first.count k ≤ b) (h : (x.sign H pk).Calls (fun _ => true) n) :
    (raised H β x pk).Calls (fun _ => true) ((1 + b) * n) := .map (.via (raise_calls β hb) h)
theorem raised_clock : (raised H β x pk).Calls isClock 0 := .map (via_none (raise_clock β) _)
/-- The same count for all classes of calls. -/
def even (m : ℕ) : Counts := ⟨⟨m, m, m, m, m⟩, m, m, m, m⟩
theorem handed_tally {α : Type} {p : Prog (Under Z A) Under.Ans α} (h : p.Calls (fun _ => true) n)
    (hc : p.Calls isClock 0) (told y) : Tally (handed told y p) (even n) 0 := by
  have all (o : Handed Z A → Bool) : (handed told y p).Calls o n :=
    (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (by simp)
  refine ⟨all _, all _, all _, all _, by simpa [even] using Few.of_calls (fun _ _ _ => rfl) (all fun _ => true) ∅,
    all _, all _, (Prog.Calls.via (k := 1) (fun c => ?_) hc).mono (by simp)⟩
  rw [one_mul]
  cases c <;> exact .call _

variable {P : SeedEngine.Setup.Setting} {B β' : Type} {RB : B → Type} {p : S.E.Plan} {wrap : S.E.H → ℕ → S.E.Msg → S.E.Str}
  {z : S.E.H → Z.Y₀.Beside} {pre : Prog B RB β'} {run : S.E.H → P.Id}
  {K : (kid : S.Kid) → Prog (Under Z (mat kid)) Under.Ans (Bytes × Sig)}
variable (p wrap z pre run) in
/-- The first phase. -/
def opening : Prog (Act Z P B) (Act.Ans RB) S.Kid := do
  let _ ← pre.via fun c => call (R := Act.Ans RB) (.setup (.inl c))
  admits run (univ \ S.E.corrupt).toList
  (fun y => keyOf p y.2 y.1.2.1) <$> ((untilVerdict S.X p wrap).serve Joined.Witness.Keygen.mirror (copy₀ S)).via (lift fun j _ => z j)
variable (K) in
/-- The second phase. -/
def closing (kid : S.Kid) : Attacker Z P RB :=
  (kid, ·) <$> (K kid).via fun x => (·.getD (spare x)) <$> call (R := Act.Ans RB) (.under kid x)
theorem leads_eq : leads p wrap z pre run K = opening p wrap z pre run >>= closing K := by
  simp only [leads, opening, closing, LawfulMonad.bind_assoc, bind_map_left]
theorem forger_eq : forger (fun j _ => z j) H p wrap pre run = solved H <$> opening p wrap z pre run := by
  simp only [forger, opening, _root_.map_bind, Functor.map_map]
theorem leads_calls {o : Act Z P B → Bool} {a c : ℕ} (h : (forger (fun j _ => z j) H p wrap pre run).Calls o a)
    (hk : ∀ kid, (K kid).Calls (fun x => o (.under kid x)) c) : (leads p wrap z pre run K).Calls o (a + c) := by
  rw [leads_eq]
  rw [forger_eq] at h
  exact (calls_unmap h).bind fun kid => .map ((Prog.Calls.via (k := 1) (fun x => by rw [one_mul]; exact .map (.call _)) (hk kid)).mono
    (by simp))
/-- The coordinator keeps to the small counts. -/
theorem leads_keeps {a c : ℕ} (h : Keeps (forger (fun j _ => z j) H p wrap pre run) ⟨a, a, a, a, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ 0)
    (ha : a ≤ 2 ^ 64) (hc : c ≤ 2 ^ 64) (all : ∀ kid, (K kid).Calls (fun _ => true) c)
    (clock : ∀ kid, (K kid).Calls isClock 0) : Keeps (leads p wrap z pre run K) (small 1) smallUnder 0 := by
  have up {o : Act Z P B → Bool} (k : (forger (fun j _ => z j) H p wrap pre run).Calls o a) (e : ∀ kid x, o (.under kid x) = false) :
      (leads p wrap z pre run K).Calls o (2 ^ 64) :=
    (leads_calls (c := 0) k fun kid => (Prog.Calls.none _ 0).of_le fun x t => by simp [e] at t).mono ha
  have down {o : Act Z P B → Bool} (k : (forger (fun j _ => z j) H p wrap pre run).Calls o 0) : (leads p wrap z pre run K).Calls o (2 ^ 64) :=
    (leads_calls k fun kid => (all kid).of_le fun _ _ => rfl).mono (by omega)
  refine ⟨up h.1 fun _ _ => rfl, up h.2 fun _ _ => rfl, up h.3 fun _ _ => rfl, up h.4 fun _ _ => rfl, ?_, down h.6, down h.7, down h.8,
    down h.9, ?_, down h.11, down h.12, down h.13, down h.14, leads_calls (c := 0) h.15 fun kid => (clock kid).of_le fun x t => ?_⟩
  · rw [leads_eq]
    refine few_then (forger_eq (H := H) ▸ h.5) fun kid T hT => few_idle (o := fun | .start .. => true | _ => false)
      (fun c r k => by cases c <;> first | rfl | cases k) (.map (via_none (fun _ => .map (.call_zero rfl _)) _)) hT
  · simpa [smallUnder, small] using Few.of_calls (f := Act.takenUnder) (o := Act.asks fun | .start .. | .join .. | .round .. => true | _ => false)
      (fun c r k => by
        cases c <;> try cases k
        rename_i x
        cases x <;> try cases k
        rename_i y
        cases y <;> first | rfl | cases k) (down h.7) ∅
  · cases x <;> first | rfl | cases t
/-- The run with the parties makes no more calls of the set-up than the coordinator. -/
theorem tested_looks {φ} {A : Attacker Z P RB} (o : B ⊕ P.Look → Bool) {q : ℕ} (h : A.Calls (fun | .setup c => o c | _ => false) q) :
    (tested H ∅ φ A).Calls (Sum.elim o fun _ => false) q :=
  have := Specified.Proof.whole_looks (H := H) (C := ∅) o h 0 false
  (calls_unmap (Specified.Proof.CountWhole.whole_eq (H := H) (C := ∅) 0 false A ▸ this)).map
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
