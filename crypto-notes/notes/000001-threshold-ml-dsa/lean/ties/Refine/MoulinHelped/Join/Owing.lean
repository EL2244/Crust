import Refine.MoulinHelped.Join.SettlePost
import Refine.MoulinHelped.Join.Step
import Refine.MoulinHelped.Join.TakeArc
import Refine.MoulinHelped.Join.TakePre
import MoulinHelped.Proof.BytePack
open Moulin MoulinMajority MoulinHelped
/-! # What the link of a batch owes after its last reply -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick) {b : GameState G × Safe G × KemState G} {f : Feed} {l : Link G} {H : Here G}

/-- The stream with party j on the context y, with its sign. -/
def signedAt (H : Here G) (y : Bytes) (j : Party G) : Vals := fun n =>
  let one (h : Bool) : ℕ := Engine.nth (drawnOf h (X.prfOf (H.keys j) "pad"
    (y :: (if H.l.party < j then [H.l.party, j] else [j, H.l.party]).map H.l.task.part ++ [le 8 (modulus h)]))) n
  (if H.l.party < j then 1 else -1 : Twin) * ((one false : Fp), (one true : Fq))
theorem padsOnAt_eq {S : Finset (Party G)} (h : H.l.party ∈ S) (y : Bytes) :
    H.padsOnAt X S y = (((S.erase H.l.party).sort (· ≤ ·)).map (signedAt X H y)).sum := by
  unfold Here.padsOnAt; dsimp only; rw [List.filter_eq_self.2 fun _ _ => decide_eq_true h]; rfl
theorem runC_signed (ht : l.task = H.l.task) (hs : l.party = H.l.party) {j} (key : b.2.1.pairs.getD (l.keys j) [] = H.keys j) (y : Bytes) :
    runC ch (vaultH k X ch) (l.signed y j) b f = (signedAt X H y j, b, f) := by
  have e : [y, l.task.part (min l.party j), l.task.part (max l.party j)] = y :: (if H.l.party < j then [H.l.party, j] else [j, H.l.party]).map H.l.task.part := by
    rw [ht, hs]; split
    · rw [min_eq_left (le_of_lt ‹_›), max_eq_right (le_of_lt ‹_›)]; rfl
    · rw [min_eq_right (not_lt.1 ‹_›), max_eq_left (not_lt.1 ‹_›)]; rfl
  have one (h : Bool) : runC ch (vaultH k X ch) (safely (.onlinePad (l.keys j) [y, l.task.part (min l.party j), l.task.part (max l.party j)] h) : Low G MoulinHelped.Drawn) b f =
      (drawnOf h (X.prfOf (H.keys j) "pad" (y :: (if H.l.party < j then [H.l.party, j] else [j, H.l.party]).map H.l.task.part ++ [le 8 (modulus h)])), b, f) := by
    rw [runC_safely, safeAt_late, key, e]; simp only [Tables.prfOf, Tables.call]
  unfold Link.signed
  dsimp only
  rw [seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, Msg.runC_bind, one]
  dsimp only
  rw [pure_bind, map_eq_pure_bind, Msg.runC_bind, one, hs]
  unfold signedAt
  dsimp only
  generalize drawnOf false _ = u
  generalize drawnOf true _ = v
  rfl
/-- The link after owing, once its batch is loaded. -/
def owedW (l : Link G) (H : Here G) : Link G := let y := ctxOf X l.sid fun n => (l.masked n).1
  { l with ctx := y, owed := (((H.l.task.parties.erase H.l.party).sort (· ≤ ·)).map fun j => signedAt X H y j - signedAt X H H.l.sid j).sum }
theorem runW_owing (hS : Same l H.l) (hSec : ∀ j ∈ l.task.parties.erase l.party, b.2.1.pairs.getD (l.keys j) [] = H.keys j) (hn : l.Loaded) (r : Broadcast G) (w : Wires G) :
    Msg.runW k X ch (l.owing r) w b f = ((some (owedW X l H), w), b, f) := by
  rw [Link.owing, if_pos hn, Msg.runW_bind]
  unfold Hash
  erw [Msg.runW_sec, safeAt_hash]
  dsimp only
  rw [runW_map, runW_down, vaultAt_eq]
  simp only [Vault.answer, Link.repad]
  rw [map_eq_pure_bind, Msg.runC_bind, Msg.runC_mapM_still ch _ _ _ (fun j => signedAt X H (ctxOf X l.sid fun n => (l.masked n).1) j - signedAt X H H.l.sid j)]
  · rw [owedW, hS.t, hS.party]; rfl
  intro j hj
  have key := hSec j ((mem_sort _).1 hj)
  rw [Msg.runC_bind, runC_signed k X ch (H := H) (by exact hS.t) (by exact hS.party) (by exact key)]
  simp only [Bool.false_eq_true, not_false_eq_true, true_or, if_true, map_eq_pure_bind]
  rw [Msg.runC_bind, runC_signed k X ch (H := H) (by exact hS.t) (by exact hS.party) (by exact key), ← hS.rid]
  rfl
theorem ctxOf_congr (sid : Bytes) {d d' : ℕ → Fp} (h : ∀ n < 2816, d n = d' n) : ctxOf X sid d = ctxOf X sid d' := by
  unfold ctxOf
  rw [Byte.pack_congr [(false, 2816)] _ (ofP fun n => slot d' (n / 256) (n % 256))
    (fun n hn => by
      show slot d (n / 256) (n % 256) = slot d' (n / 256) (n % 256)
      exact congrArg (ntt · _) (funext fun i => h _ (by have := i.2; have : n < 2816 := hn; omega))) fun n hn => absurd hn (Nat.not_lt_zero n)]
theorem owedW_owed (hS : Same l H.l) (hm : H.l.party ∈ H.l.task.parties) {p : ReadyBatch} (h : Masks l.masked (some p)) : (owedW X l H).owed = owedOf X H p.maskedKey := by
  rw [owedOf, padsOnAt_eq X hm, padsOnAt_eq X hm, owedW, ctxOf_congr X l.sid (d' := p.maskedKey) h, hS.rid]
  dsimp only
  induction (H.l.task.parties.erase H.l.party).sort (· ≤ ·) with
  | nil => simp
  | cons j L ih => simp only [List.map_cons, List.sum_cons, ih]; abel
theorem Same.owed {l l' : Link G} (h : Same l l') (y : Bytes) (e : Vals) : Same { l with ctx := y, owed := e } l' := { h with }
/-- Outside a four-round phase, owing sets the context and the debt of a loaded batch, and does nothing else. -/
theorem owe_long (hS : Same l H.l) (hSec : Secrets b.2.1 l H) (hl : l.fast = false) (c t x r bad) (w : Wires G) : ∃ y e,
    Msg.runW k X ch (replyOwe c t l x r bad) w b f = Msg.runW k X ch (replyPost c t { l with ctx := y, owed := e } x r bad) w b f ∧
    (l.Loaded → ∀ p, Masks l.masked (some p) → H.l.party ∈ H.l.task.parties → e = owedOf X H p.maskedKey) := by
  by_cases hn : l.Loaded
  · exact ⟨_, _, by
      rw [replyOwe, Msg.runW_bind, runW_owing k X ch hS (fun j hj => (hSec.keys j (List.mem_append_left _ ((mem_sort _).2 (mem_of_mem_erase hj)))
        (ne_of_mem_erase hj) (.inl (by rw [hn.1]; omega))).1) hn]; rfl, fun _ _ m o => owedW_owed X hS o m⟩
  · exact ⟨l.ctx, l.owed, by rw [owe_idle (.inl hl) hn], fun h => absurd h hn⟩
theorem owe_any (hl : l.fast = false ∨ l.attempts = 0) (c t x r bad) (w : Wires G) : ∃ y e,
    Msg.runW k X ch (replyOwe c t l x r bad) w b f = Msg.runW k X ch (replyPost c t { l with ctx := y, owed := e } x r bad) w b f := by
  by_cases hn : l.Loaded
  · exact ⟨_, _, by
      rw [replyOwe, Msg.runW_bind, runW_owing k X ch (H := { l := l, keys := fun j => b.2.1.pairs.getD (l.keys j) [] })
        (by constructor <;> rfl) (fun _ _ => rfl) hn]; rfl⟩
  · exact ⟨l.ctx, l.owed, by rw [owe_idle hl hn]⟩
end Refine.Helped
