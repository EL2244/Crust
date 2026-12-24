import Graupel.Turns.Crew.Proof.FollowBase
/-! # Graupel by turns: Graupel's code on the cells at its views, and the logs after a start or a message -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (serve_then)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α : Type} {g : (c : Cells) → c.Ans}

theorem apart_of {l l' : List (HashInput E)} (h : Apart F.toPrimitives l') (s : l ⊆ l') : Apart F.toPrimitives l :=
  fun x a y b => h x (s a) y (s b)
theorem hashesOf_append (l l' : List (Call E)) : hashesOf (l ++ l') = hashesOf l ++ hashesOf l' := List.filterMap_append

/-! ## Code with no draw -/
/-- By turns, as long as the list does not collide. -/
theorem fixed_placing {p : Secrets} {v : Digest} {x : Graupel.Input} {q : Graupel.Code E α} (h : NoDraw q) (l : List (HashInput E)) :
    let ans := told F C (oraOf g) (fun c => cellAt (cellOf g) c (lowView F v x (viewIn c.2))) p
    let l' := (hashesOf (Hop.asked ans q)).flatMap (twins v) ++ l
    Apart F.toPrimitives l' → fixed g (q.serve (placing F C call lowCell p v x) l) = .pure (eval ans q, l') := by
  intro ans
  induction q generalizing l with
  | ret a => exact fun _ => rfl
  | draw _ _ _ => exact h.elim
  | ask c k ih =>
    intro l' ap
    have e : l' = (hashesOf (Hop.asked ans (k (ans c)))).flatMap (twins v) ++ ((hashesOf [c]).flatMap (twins v) ++ l) := by
      simp only [l', Hop.asked, hashesOf_append, List.flatMap_append, List.append_assoc]
    have one : fixed g (placing F C call lowCell p v x c l) = .pure (ans c, (hashesOf [c]).flatMap (twins v) ++ l) := by
      rcases c with z | y | ⟨j, y⟩
      · rfl
      · exact congrArg (fun m => PMF.pure (F.hash y, m ++ l)) (List.append_nil _).symm
      · have here : Apart F.toPrimitives l := apart_of ap (List.subset_append_right ..)
        simp only [placing, ans, told, here, if_true]
        split_ifs
        · rfl
        · cases y <;> rfl
    show fixed g (placing F C call lowCell p v x c l >>= fun r => (k r.1).serve _ r.2) = _
    rw [fixed_bind, one, PMF.pure_bind, e]
    exact ih _ (h _) _ (e ▸ ap)

/-! ## Logs -/
variable {table : Table} {handle : Digest} {c : Config (scheme F Z)} {u : Late} {γ γ' : Ghost E} {d : Low F Z}
  {i : Party} {r : ℕ} {x : Command types ⊕ Graupel.Input} {m : Command Graupel.types ⊕ Graupel.Input}
/-- The move m of Graupel's game passes the start or the message x on. -/
def Passes (x : Command types ⊕ Graupel.Input) (m : Command Graupel.types ⊕ Graupel.Input) : Prop :=
  (∃ t, x = .inl (.other (.start t)) ∧ m = .inl (.other (.inl t))) ∨ ∃ y y', x = .inr y ∧ m = .inr y'
theorem Passes.counts (h : Passes x m) (logs : Logs F Z C table handle c u γ d) (y y' n n') :
    Graupel.blocks F.toPrimitives _ _ (d.log.add (.step i r m y' n')) ≤ blocks F Z (c.log.add (.step i r x y n)) ∧
    Graupel.attempts F.toPrimitives _ _ (d.log.add (.step i r m y' n')) ⊆ attempts F Z (c.log.add (.step i r x y n)) := by
  refine ⟨?_, fun z ⟨j, r', q, I, ⟨o, k, mem⟩, e⟩ => attempts_add _ _ (logs.attempts ⟨j, r', q, I, ⟨o, k, ?_⟩, e⟩)⟩
  · have := logs.blocks
    rcases h with ⟨t, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
    exacts [Nat.add_le_add_left this _, Nat.add_le_add_left this 0]
  · rcases List.mem_cons.1 mem with e' | e'
    · rcases h with ⟨t, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> cases e'
    · exact e'
theorem Passes.allowed (h : Passes x m) (logs : Logs F Z C table handle c u γ d) (ok : Allowed F Z c.log i r x) :
    Out.Allowed F.toPrimitives _ _ d i r m := by
  have := h.counts (i := i) (r := r) logs (Output.other .refused) Graupel.Output.refused [] []
  refine allowed_of logs ok this.1 this.2 fun left => ?_
  rcases h with ⟨t, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
  exacts [rfl, left]
theorem Stands.mono {c' : Config (scheme F Z)} {j r' a y} (h : Stands F Z C table handle c u γ j r' a y)
    (sub : c.log.events ⊆ c'.log.events) (o : γ'.opened = γ.opened) (s : γ'.seen = γ.seen) :
    Stands F Z C table handle c' u γ' j r' a y := by
  rcases a with a | a
  · simpa only [Stands, o, s] using h
  · refine ⟨h.1, fun a b e e' => ?_, fun a b e e' => ?_⟩
    · obtain ⟨⟨v, k⟩, rest⟩ := h.2.1 a b e e'
      exact ⟨⟨v, sub k⟩, o ▸ rest⟩
    · obtain ⟨v, k⟩ := h.2.2 a b e e'
      exact ⟨v, sub k⟩
/-- The log by turns gains a step, and Graupel's log is d'. -/
theorem Logs.add (logs : Logs F Z C table handle c u γ d) {c' : Config (scheme F Z)} {d' : Low F Z} {y}
    (log : c'.log = c.log.add (.step i r x y [])) (o : γ'.opened = γ.opened) (s : γ'.seen = γ.seen)
    (low : d'.log = d.log ∨ ∃ m y', Passes x m ∧ d'.log = d.log.add (.step i r m y' (notes y')) ∧
      Stands F Z C table handle c' u γ' i r m y') : Logs F Z C table handle c' u γ' d' := by
  have sub : c.log.events ⊆ c'.log.events := log ▸ List.subset_cons_self ..
  have bad (j : Party) : c'.log.Corrupt j ↔ j ∈ C := by
    rw [log, ← logs.corrupt.1 j]; exact List.mem_cons.trans (or_iff_right nofun)
  have old {j r' t} (b : d.log.Started j r' t) : ∃ t', c'.log.Started j r' t' :=
    let ⟨t', k, n, b⟩ := logs.started j r' t b; ⟨t', k, n, sub b⟩
  have quiet (j r' a b n) (mem : .step j r' a b n ∈ c'.log.events) : n = [] := by
    rw [log] at mem
    rcases List.mem_cons.1 mem with e | e
    exacts [by cases e; rfl, logs.quiet _ _ _ _ _ e]
  have pub : c'.log.pub = table := log ▸ logs.pub.1
  rcases low with low | ⟨m, y', pass, low, new⟩
  · refine ⟨⟨pub, low ▸ logs.pub.2⟩, ⟨bad, low ▸ logs.corrupt.2⟩, quiet, fun j r' t b => old (low ▸ b), ?_, ?_,
      fun j r' a b n mem => ?_, fun e mem => let ⟨cmd, a, k, h1, h2, h3⟩ := logs.records e (o ▸ mem); ⟨cmd, a, k, h1, sub h2, h3⟩,
      o ▸ logs.unique, fun a mem => let ⟨j, r', D, msg, v, h1, h2⟩ := logs.approvals a mem; ⟨j, r', D, msg, v, sub h1, s ▸ h2⟩⟩
    · rw [low, log]; exact logs.blocks.trans (blocks_add ..)
    · rw [low, log]; exact logs.attempts.trans (attempts_add ..)
    · rw [low] at mem; exact (logs.events _ _ _ _ _ mem).imp_right (·.mono sub o s)
  · have counts := pass.counts (i := i) (r := r) logs y y' [] (notes y')
    rw [← log, ← low] at counts
    refine ⟨⟨pub, low ▸ logs.pub.2⟩, ⟨bad, fun j => ?_⟩, quiet, fun j r' t ⟨a, n, b⟩ => ?_, counts.1, counts.2,
      fun j r' a b n mem => ?_, fun e mem => let ⟨cmd, a, k, h1, h2, h3⟩ := logs.records e (o ▸ mem); ⟨cmd, a, k, h1, sub h2, h3⟩,
      o ▸ logs.unique, fun a mem => let ⟨j, r', D, msg, v, h1, h2⟩ := logs.approvals a mem; ⟨j, r', D, msg, v, sub h1, s ▸ h2⟩⟩
    · rw [low, ← logs.corrupt.2 j]; exact List.mem_cons.trans (or_iff_right nofun)
    · rw [low] at b
      rcases List.mem_cons.1 b with e | e
      · cases e
        rcases pass with ⟨t, rfl, -⟩ | ⟨_, _, -, e⟩
        · exact ⟨_, y, [], by rw [log]; exact List.mem_cons_self ..⟩
        · cases e
      · exact old ⟨a, n, e⟩
    · rw [low] at mem
      rcases List.mem_cons.1 mem with e | e
      · cases e; exact ⟨rfl, new⟩
      · exact (logs.events _ _ _ _ _ e).imp_right (·.mono sub o s)
end Graupel.Turns.Crew.Follow
