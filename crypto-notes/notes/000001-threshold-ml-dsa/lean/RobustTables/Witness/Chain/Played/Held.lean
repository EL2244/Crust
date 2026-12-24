import RobustTables.Witness.Chain.Played.Frame
import RobustTables.Witness.Chain.Played.Prepare

/-! # The preparers hold no attempt beyond those of their request -/
noncomputable section
namespace RobustTables.Chain.Witness.Played
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open RobustTools.Witness.Batch (Fn Sure)
open RobustTables.Batch RobustTables.Batch.Witness.Run
open RobustTables.Batch.Leaves (zero_bind)
namespace Holding
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {X : Batch.Rules F ∅ C'} {α β : Type}
  {Q : Type} {A : Q → Type} {N n : ℕ} {late : Bool} {W : Ports E Q A} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds} {g : Fn E} {h : Host E A}
  {c : Choice Y E} {s : Home Y} {e : E.Mem × E.Held}

/-- Runs make at most `n` nonces, and each held attempt has an index below `n`. -/
def Few (n : ℕ) (s : Home Y) : Prop :=
  (∀ j m rid o, s.runs j m = some (rid, o) → o.nonces ≤ n) ∧ ∀ j a, .attempt a ∈ s.has j → ∃ rid S, ∃ i : F.Index, a = Y.name rid S i ∧ i.val < n
variable (X n) in
/-- The moves that the player does not make. -/
def flag : Bytes ⊕ Batch.Turn Y E → Bool
  | .inr (.move _) | .inr (.cover _) => true
  | .inr (.start _ t) => decide (∃ o, X.request t = some o ∧ n < o.nonces)
  | _ => false
theorem rooted_few (k : Few n s) (j m rid o) : Leaves (fun r => Few n r.2) (rooted late W key s j m rid o) := by
  unfold rooted
  cases late
  · exact leaves_then fun _ => leaves_then fun _ => leaves_bind (leaves_map (leaves_all fun _ => leaves_then fun _ => k))
  · exact leaves_bind (leaves_map (leaves_all fun _ => leaves_then fun _ => k))
theorem turn_few {x : Batch.Turn Y E} (hx : flag X n (.inr x) = false) (k : Few n s) : Leaves (fun r => Few n r.2) (Batch.turn X N late W key υ x s) := by
  cases x <;> simp only [Batch.turn]
  case hash => exact leaves_map (leaves_all fun _ => k)
  case key => show Few n (ite .. : _ × Home Y).2; split_ifs <;> exact k
  case fix => split_ifs; exacts [k, leaves_map (leaves_all fun _ => k)]
  case read => exact k
  case draw => split_ifs; exacts [k, leaves_map (leaves_all fun _ => by dsimp only; split <;> exact k)]
  case start j t =>
    split_ifs
    swap
    · exact k
    refine leaves_map (leaves_all fun _ => ?_)
    dsimp only
    split
    swap
    · exact k
    rename_i rid _ o ho
    refine ⟨fun i m rid' o' z => ?_, k.2⟩
    by_cases w : i = j ∧ m = s.salts j
    · obtain ⟨rfl, rfl⟩ := w
      simp only [update_self, Option.some.injEq, Prod.mk.injEq] at z
      exact z.2 ▸ not_lt.1 fun lt => of_decide_eq_false hx ⟨o, ho, lt⟩
    · refine k.1 i m rid' o' (Eq.trans ?_ z)
      dsimp only
      by_cases v : i = j
      · subst v; rw [update_self, update_of_ne fun u => w ⟨rfl, u⟩]
      · rw [update_of_ne v]
  case post j m z =>
    refine leaves_then fun g => ?_
    split
    · split_ifs; exacts [leaves_map (rooted_few k ..), k]
    · exact k
  case collect j m =>
    cases hy : s.runs j m with
    | none => exact k
    | some y =>
      have more (i a) (z : Item.attempt a ∈ update s.has j (s.has j ∪ {z | y.2.Makes Y y.1 z}) i) : ∃ rid S, ∃ i : F.Index, a = Y.name rid S i ∧ i.val < n := by
        by_cases v : i = j
        · subst v
          rw [update_self] at z
          rcases z with z | ⟨l, u | u | u, lt⟩
          · exact k.2 i a z
          all_goals cases u
          exact ⟨_, _, l, rfl, Nat.lt_of_lt_of_le lt (k.1 i m y.1 y.2 hy)⟩
        · exact k.2 i a (by rwa [update_of_ne v] at z)
      dsimp only [Option.elim]
      split_ifs
      all_goals first | exact k | refine leaves_then fun g => ?_
      all_goals split
      all_goals first | exact k | exact ⟨k.1, more⟩ | exact leaves_bind (leaves_map (leaves_all fun _ => ⟨k.1, more⟩))
  all_goals cases hx
theorem serve_few {S : Batch.Player Y E α} (hS : Prog.Calls (flag X n) S 0) (k : Few n s) : Leaves (fun r => Few n r.2) (S.serve (turns X N late W key υ) s) := by
  induction S generalizing s with
  | ret a => exact k
  | draw l f ih => exact fun b => ih b (hS b) k
  | ask z f ih =>
    change Leaves _ (turns X N late W key υ z s >>= fun r => (f r.1).serve _ r.2)
    have no : flag X n z = false := by_contra fun u => by have := hS.1; simp_all
    have rest (r) : Prog.Calls (flag X n) (f r) 0 := by simpa [no] using hS.2 r
    rcases z with z | x
    · exact leaves_bind (leaves_map (leaves_all fun r => ih r (rest r) k))
    · exact leaves_bind (leaves_mono (turn_few no k) fun r u => ih r.1 (rest _) u)
theorem always_and {x : Code Y Q A α} {Φ} {P : α → Prop} (a : Batch.Witness.Run.Always g h x e Φ) (l : Leaves P x) :
    Batch.Witness.Run.Always g h x e fun r e => Φ r e ∧ P r := by
  induction x generalizing e with
  | ret b => exact ⟨a, l⟩
  | draw μ k ih => exact fun b => ih b (a b) (l b)
  | ask z k ih => rcases z with z | z; exacts [Sure.mono a fun r u => ih r.1 u (l _), fun r => ih r (a r) (l r)]

/-! ## The coordinator starts one request -/
theorem few_all {S : Finset p.Party} {z : p.Party → β} {f : p.Party → Batch.Player Y E β} (k : ∀ j, Prog.Calls (flag X n) (f j) 0) :
    Prog.Calls (flag X n) (Batch.Witness.Run.all S z f) 0 := by
  rw [Batch.Witness.Run.all]
  induction S.toList generalizing z with
  | nil => trivial
  | cons j l ih => rw [List.foldlM_cons]; exact zero_bind (Calls.map (k j)) fun _ => ih
theorem few_post (j : p.Party) (z : Post E) : Prog.Calls (flag X n) (post (Y := Y) j z) 0 := Calls.map (Calls.call_zero rfl 0)
theorem few_tally (κ o) : Prog.Calls (flag X n) (Batch.Witness.Run.tally c κ o) 0 :=
  zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (few_all fun _ => few_post ..) fun _ => few_all fun _ => few_post ..
theorem few_rounds (notes) : ∀ m r d o, Prog.Calls (flag X n) (Batch.Witness.Run.rounds X c notes m r d o) 0
  | 0, _, _, _ => trivial
  | m + 1, _, _, _ => zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (few_all fun _ => few_post ..) fun _ => few_rounds notes m ..
theorem few_preparing (fits : c.Fits X) : Prog.Calls (flag X c.o.nonces) (preparing X c) 0 :=
  have go (ν j) : flag (Y := Y) (E := E) X c.o.nonces (.inr (.start j (c.ask { c.o with salt := ν }))) = false :=
    decide_eq_false fun ⟨o, u, lt⟩ => by cases (fits.asks ν).symm.trans u; exact lt_irrefl _ lt
  zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (few_all fun _ => Calls.map (Calls.call_zero rfl 0)) fun ν =>
    zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (few_all fun j => Calls.call_zero (go ν j) 0) fun _ => zero_bind (few_tally ..) fun _ =>
      zero_bind (few_rounds ..) fun _ => zero_bind (few_tally ..) fun _ => zero_bind (few_all fun _ => few_post ..) fun _ =>
        zero_bind (few_all fun _ => Calls.call_zero rfl 0) fun _ => trivial
/-- After the batch, each held attempt has an index that the request makes. -/
theorem goes_few (fits : c.Fits X) {Φ} (a : Goes X N late W key υ g h (preparing X c) {} e Φ) :
    Goes X N late W key υ g h (preparing X c) {} e fun y s e => Φ y s e ∧ Few c.o.nonces s :=
  always_and a (serve_few (few_preparing fits) ⟨nofun, nofun⟩)
end Holding

end RobustTables.Chain.Witness.Played
