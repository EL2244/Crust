import LargeTables.Proof.Wire.Ends.Relay.Sem
import LargeTables.Proof.Wire.Ends.Always

/-! # The hosts below the two sides, and steps of the book with other records -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares Position lookUp KeyTest)
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both)
open LargeTables.Signer.Using (baseOf tossed listed Lists)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {α : Type}

/-! ## The left side -/
theorem below_post (x : Post R) (t) : lawWith (below C C') (post x) t =
    (lawWith (low C C') (leanO C C' x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem low_opens (U) (u : Side R × Cells R) : lawWith (low C C') (op (.opens U)) u = .pure ((), u) := by
  simp only [op, lawWith_call, low, under, first, lawWith_pure, PMF.pure_map]
theorem below_send {j l J chals} {B : Rec R} (N : Mem R) (h : B.Allows C (.send j l J chals)) (u) :
    lawWith (below C C') (post (.send j l J chals)) ((B, N), u) =
      (lawWith (low C C') (lockSend C C' byTraces j l J chals B N) u).map fun r => (r.1.1, (B.sent C j l J chals, r.1.2), r.2) := by
  rw [below_post]
  simp only [leanO, board, if_pos h, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
  exact congrArg _ (funext fun a => (congrArg (PMF.bind · _) (low_opens _ a.2)).trans (PMF.pure_bind ..))
/-- Beside the last board the record follows the allowed posts. -/
theorem post_record {x : Post R} {B : Rec R} {N : Mem R} (h : B.Allows C x) {u r} (e : r ∈ (below C C' x ((B, N), u)).support) :
    r.2.1.1 = B.after C x r.1 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  simp only [leanO, board, if_pos h] at hy
  cases x with
  | hash z | test | «show» =>
    rw [lawWith_map] at hy
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
  | send j l J chals =>
    obtain ⟨a, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨b, -, hy⟩ := mem_lawWith_seq.1 hy
    rw [mem_lawWith_pure.1 hy]; rfl
theorem always_support {D : Env R α} {B : Rec R} {N : Mem R} {Φ : α → Rec R → Prop} (h : Always C D B Φ) (u : Side R × Cells R) :
    ∀ r ∈ (lawWith (below C C') D ((B, N), u)).support, Φ r.1 r.2.1.1 := by
  induction D generalizing B N u with
  | ret a => intro r e; rw [mem_lawWith_pure.1 e]; exact h
  | draw l k ih => intro r e; obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih b (h b hb) u r e
  | ask x k ih =>
    intro r e
    obtain ⟨⟨y, ⟨B', N'⟩, u'⟩, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    obtain rfl : B' = B.after C x y := post_record h.1 hb
    exact ih y (h.2 y trivial) u' r e

/-! ## The right side -/
theorem above_call (x : Call p) (u : Tbl R × Book p × Vault p) : lawWith (above g C Q ν key) (pass x) u =
    (lawWith (sampledBy g ν key) (Book.step C Q x u.2.1) u.2.2).map fun o => (o.1.1, u.1, o.1.2, o.2) := by
  simp only [pass, lawWith_call, above, both, ideal', PMF.map_comp]; rfl
theorem above_pure {x : Call p} {T : Tbl R} {B V r B'} (h : Book.step C Q x B = pure (r, B')) :
    lawWith (above g C Q ν key) (pass x) (T, B, V) = .pure (r, T, B', V) := by rw [above_call, h, lawWith_pure, PMF.pure_map]

/-! ## Other records -/
/-- The book with the records ρ. -/
def swap (B : Book p) (ρ : Name → Option (Record p)) : Book p := { B with records := ρ }
/-- The calls that ask nothing and read no record. -/
def Plain' (x : Call p) : Prop := (∃ j a w, x = .take j a w) ∨ (∃ j n, x = .close j n) ∨ (∃ j y, x = .spend j y) ∨ (∃ j, x = .restart j) ∨ ∃ j y, x = .hold j y
theorem step_plain {x : Call p} (hx : Plain' x) (B : Book p) (ρ) : Book.step C Q x (swap B ρ) = pure (x.refuse, swap (still C Q B x) ρ) := by
  cases e : B.key with
  | none =>
    rw [still_none e (by rintro rfl; simp [Plain'] at hx)]
    have e' : (swap B ρ).key = none := e
    rcases hx with ⟨j, a, w, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, y, rfl⟩ | ⟨j, rfl⟩ | ⟨j, y, rfl⟩ <;> simp only [Book.step, e']
  | some k =>
    have e' : (swap B ρ).key = some k := e
    rcases hx with ⟨j, a, w, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, y, rfl⟩ | ⟨j, rfl⟩ | ⟨j, y, rfl⟩ <;> rw [still_act e rfl] <;> simp only [Book.step, e', act]
    · exact congrArg (fun B => pure ((), B)) (by rw [apply_ite (fun D => swap D ρ)]; rfl)
    · rfl
    · refine congrArg (fun B => pure ((), B)) ?_
      show (match B.mark j y with | some (.listed n) => _ | some _ => _ | none => _) = _
      split <;> simp_all <;> rfl
    · rfl
    · exact congrArg (fun B => pure ((), B)) (by rw [apply_ite (fun D => swap D ρ)]; rfl)
theorem copy_eq {M : Notes R} {x : Call p} {r B'} (h : quiet (Book.step C Q x M.desk.book) = some (r, B')) : M.copy C Q x = M.onBook B' := by
  simp only [Notes.copy, h, Option.map_some, Option.getD_some]

end LargeTables.Wire.Ends.Relay
