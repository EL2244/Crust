import Sponge.PermDef
/-! Steps of any machine that has the instructions, the calls of the shell and the permutation. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

/-- The call c with other hooks. -/
def Call.hooked (c : Call) (H : List (Nat × Dom × Nat)) (b : Bool) : Call := { c with I := { c.I with hooks := H }, ideal := b }
def NoHash (l : Events) : Prop := ∀ d p o, Ev.hash d p o ∉ l
/-- N has the steps of the call c from the memory m0 on, with π at byte k. R n s gives the events of at most n steps from s of a
machine that shows φ of the events of N. -/
structure Drives (π : Sponge.St → Sponge.St) (c : Call) (k : Nat) (tbl : Nat → Option Info) (m0 : Array Nat) (N : Next)
    (R : Nat → State → Events) (φ : Events → Events) : Prop where
  covers : Covers (c.hooked [(k, .shake256, 0)] true) N
  out : Calls c N
  perm : ∀ i, tbl kf = some i → Permuting π c N m0 i
  plain : ∀ s n l s', N s n l s' → NoHash l
  step : ∀ s n l s' j t, N s n l s' → R j s' = φ t → R (n + j) s = φ (l ++ t)
  last : ∀ s x j, s.ip = c.P.back → c.last s = [.leak x] → R (j + 1) s = φ [.leak x]

variable {c : Call} {H : List (Nat × Dom × Nat)} {b : Bool} {s0 : State} {ins : List Bytes}
theorem Call.Ready.hooked (h : c.Ready s0 ins) (H b) : (c.hooked H b).Ready s0 ins :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩
theorem Enters.unhooked {m0 i fp sp ra vs s m} (h : Enters (c.hooked H b) m0 i fp sp ra vs s m) : Enters c m0 i fp sp ra vs s m :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩
theorem Leaves.hooked {fp sp ra s s' m m'} (h : Leaves c fp sp ra s s' m m') (H b) : Leaves (c.hooked H b) fp sp ra s s' m m' :=
  ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem Runs.hooked {N m0 i g vs fp s t z v s'} (h : Runs c N m0 i g vs fp s t z v s') (H b) :
    Runs (c.hooked H b) N m0 i g vs fp s t z v s' := fun sp ra m en =>
  have ⟨n, u, m', h1, h2, h3, h4⟩ := h sp ra m en.unhooked
  ⟨n, u, m', h1, h2, h3.hooked H b, h4⟩
theorem NoHash.append {l l' : Events} (h : NoHash l) (h' : NoHash l') : NoHash (l ++ l') := fun d p o m =>
  (List.mem_append.1 m).elim (h d p o) (h' d p o)
theorem NoHash.words {u : Events} (h : NoHash u) (hq : noLeak u = []) : (words u).map .leak = u := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    cases e with
    | leak w => exact congrArg (_ :: ·) (ih (fun d p o m => h d p o (List.mem_cons_of_mem _ m)) hq)
    | hash d p o => exact absurd List.mem_cons_self (h d p o)
    | _ => cases hq
theorem replace_plain (G) {l : Events} (h : NoHash l) {t : Events} (ht : ∀ d p o, t.head? ≠ some (.hash d p o)) :
    (∀ d p o, (l ++ t).head? ≠ some (.hash d p o)) ∧ replace G (l ++ t) = l ++ replace G t := by
  induction l with
  | nil => exact ⟨ht, rfl⟩
  | cons e l ih =>
    obtain ⟨a, b⟩ := ih fun d p o m => h d p o (List.mem_cons_of_mem _ m)
    exact ⟨fun d p o k => h d p o (Option.some.inj k ▸ List.mem_cons_self), by rw [List.cons_append, replace_cons _ _ _ a, b]; rfl⟩

variable {π : Sponge.St → Sponge.St} {k : Nat} {tbl m0} {N : Next} {R φ} {n : Nat} {s s' : State} {u : Events}
theorem Steps.noHash (hN : ∀ s n l s', N s n l s' → NoHash l) (h : Steps N n s u s') : NoHash u := by
  induction h with
  | refl => exact nofun
  | step a _ ih => exact (hN _ _ _ _ a).append ih
theorem Drives.steps (d : Drives π c k tbl m0 N R φ) (h : Steps N n s u s') {j t} (e : R j s' = φ t) : R (n + j) s = φ (u ++ t) := by
  induction h with
  | refl => simpa using e
  | step a _ ih => rw [Nat.add_assoc, List.append_assoc]; exact d.step _ _ _ _ _ _ a (ih e)
theorem Drives.lumped (d : Drives π c k tbl m0 N R φ) {G} (h : Steps (lump N G) n s u s') {j t}
    (ht : ∀ d p o, t.head? ≠ some (.hash d p o)) (e : R j s' = φ (replace G t)) :
    (∀ d p o, (u ++ t).head? ≠ some (.hash d p o)) ∧ R (n + j) s = φ (replace G (u ++ t)) := by
  induction h with
  | refl => exact ⟨ht, by simpa using e⟩
  | step a _ ih =>
    obtain ⟨i1, i2⟩ := ih e
    rw [List.append_assoc, Nat.add_assoc]
    rcases a with a | ⟨w, x, p, o, rfl, a⟩
    · obtain ⟨j1, j2⟩ := replace_plain G (d.plain _ _ _ _ a) i1
      exact ⟨j1, by rw [j2]; exact d.step _ _ _ _ _ _ a i2⟩
    · exact ⟨nofun, by simp only [List.cons_append, List.nil_append, replace]; exact d.steps a i2⟩
end Small
