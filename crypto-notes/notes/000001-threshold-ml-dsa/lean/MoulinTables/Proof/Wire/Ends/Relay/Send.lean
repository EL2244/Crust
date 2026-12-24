import MoulinTables.Proof.Wire.Ends.Relay.Walk

/-! # One message on both sides -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

def lockSend (j : p.Party) (l : Label p) (J : Job R) (M : Notes R) : Code' R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) :=
  fake C C' J.setting (J.notes C M l) j l >>= fun r =>
    (r.1, ·) <$> match l with | .step v => (List.finRange 16).foldlM (askL C C' J v) r.2 | _ => pure r.2
def relaySend (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) : Relay R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) :=
  fake C C' σ M j l >>= fun r => (r.1, ·) <$> match l with | .step v => (List.finRange 16).foldlM (askR C C' σ v) r.2 | _ => pure r.2
theorem below_send {j l} {J : Job R} {Bd : Board R} (h : Bd.Allows C (.send j l J)) (u) : lawWith (below g C C') (post (.inr (.send j l J))) (Bd, u) =
    (lawWith (both Table.law (byG g)) (lockSend C C' j l J Bd.toNotes) u).map fun r => (r.1.1, Bd.note r.1.2 j l J, r.2) := by
  rw [below_call, lockBoard, board]
  simp only [if_pos h, lawWith_map, PMF.map_comp]
  congr 2
  cases l <;> rfl
theorem notes_alike (J : Job R) {M M' : Notes R} (m : Alike M M') (l) : Alike (J.notes C M l) M' := by
  cases l <;> exact ⟨m.who, m.sent, m.points, m.passed, m.set⟩
theorem note_notes (Bd : Board R) (M j l J) : (Bd.note M j l J).toNotes = M := by cases l <;> rfl
theorem Alike.note {M M' : Notes R} (m : Alike M M') (Bd : Board R) (j l J) : Alike (Bd.note M j l J).toNotes M' := (note_notes Bd M j l J).symm ▸ m
/-- The two sides after a message of `j` under `l`. -/
def Sent (B : Book p) (V : Vault p) (M : Notes R) (j : p.Party) (l : Label p) (a : ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) × Cells R × Unit)
    (b : ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) × Cells R × Book p × Vault p) : Prop :=
  a.1.1 = b.1.1 ∧ Alike a.1.2 b.1.2 ∧ a.2.1 = b.2.1 ∧ b.2.2.2 = V ∧ (∃ ρ, b.2.2.1 = swap B ρ ∧ Same ρ B.records) ∧ b.2.2.1.Sound C C' ∧
    Known g C key b.2.2.1 V b.1.2 rest ∧ b.1.2.sums = M.sums ∧ b.1.2.who = update M.who l (insert j (M.who l))

variable {g C C' Q key} {B : Book p} {V : Vault p} {M M' : Notes R} {j : p.Party} {l : Label p} {J : Job R} {σ : Setting R}
theorem Known.notes {e} (k : Known g C key B V M e) (n : Knows M M') (ps : M'.passed = M.passed) : Known g C key B V M' e :=
  k.quiet rfl (fun _ e => e) (fun _ _ _ _ _ => Iff.rfl) (.grown (.refl V)) n ps
/-- A message after which nothing is asked for. -/
theorem send_idle (a : ∀ v, l = .step v → Agree v J.setting σ) (m : Alike M M') (e : msgOf C C' J.setting (J.notes C M l) j l = msgOf C C' σ M' j l)
    (h : B.Sound C C') (k : Known g C key B V M' rest) (no : ∀ v, l = .step v → ¬ v.list.signers \ C ⊆ insert j (M'.who l)) (T) :
    Coupled (Sent g C C' key B V M' j l) 1 0 (lawWith (both Table.law (byG g)) (lockSend C C' j l J M) (T, ()))
      (lawWith (above g C C' Q key) (relaySend C C' σ M' j l) (T, B, V)) := by
  rw [lockSend, relaySend, lawWith_seq, lawWith_seq]
  refine bind_rel ((twin_fake C C' a (notes_alike C J m l) e).coupled _ _ T _ _) ?_
  rintro ⟨r, T₁, ⟨⟩⟩ ⟨r', _, _⟩ ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, rfl, -, rfl⟩
  have out : Sent g C C' key B V M' j l (r, T₁, ()) (r', T₁, B, V) := ⟨a₁, a₂, rfl, rfl, ⟨_, rfl, fun _ => Iff.rfl⟩, h, k.notes a₃ a₄, a₃.sums, a₅⟩
  cases l with
  | step v =>
    have := walk_idle (C' := C') J σ (v := v) (by rw [a₅, update_self]; exact no v rfl) a₂ (List.finRange 16)
    simp only [this.1, this.2]; exact .pure out
  | _ => exact .pure out
/-- The last message on a view. -/
theorem send_walk {W : Desk R} {v : View p} {cs} (hj : j ∈ v.list.signers \ C) (pk : Picked g key V v cs) (sh : v.total ≤ v.list.positions.length)
    (s16 : v.list.positions.length ≤ 16) (m : Alike M M')
    (e : msgOf C C' (listJob key W V v.list cs).setting ((listJob key W V v.list cs).notes C M (.step v)) j (.step v) =
      msgOf C C' (W.setting cs) M' j (.step v))
    (h : B.Sound C C') (hk : B.key ≠ none) (ch : Chain B) (ag : B.Agreed C v)
    (mx : ∀ u ∈ B.called j, u.list.coin = v.list.coin → u.steps.length ≤ v.steps.length) (k : Known g C key B V M' (upto v.list.coin 0))
    (all : v.list.signers \ C ⊆ insert j (M'.who (.step v))) (T) :
    Coupled (Sent g C C' key B V M' j (.step v)) 1 0 (lawWith (both Table.law (byG g)) (lockSend C C' j (.step v) (listJob key W V v.list cs) M) (T, ()))
      (lawWith (above g C C' Q key) (relaySend C C' (W.setting cs) M' j (.step v)) (T, B, V)) := by
  rw [lockSend, relaySend, lawWith_seq, lawWith_seq]
  refine bind_rel ((twin_fake C C' (fun _ e => by cases e; exact job_agree sh) (notes_alike C _ m _) e).coupled _ _ T _ _) ?_
  rintro ⟨r, T₁, ⟨⟩⟩ ⟨r', _, _⟩ ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, rfl, -, rfl⟩
  simp only [lawWith_map]
  refine Coupled.map ((walk hj pk sh (List.finRange 16) 0 (by simp [List.range_eq_range']) h hk ch ag mx (by rw [a₅, update_self]; exact all) a₂
    (k.notes a₃ a₄) T₁).mono (fun x y ⟨b₁, b₂, b₃, ⟨ρ, b₄, b₅⟩, b₆, b₇, b₈, b₉⟩ => ?_) le_rfl le_rfl)
  refine ⟨a₁, b₁, b₂, b₃, ⟨ρ, b₄, b₅⟩, b₆, b₇.shift fun n r w c d => ?_, b₈.sums.trans a₃.sums, b₉.trans a₅⟩
  suffices upto v.list.coin (0 + (List.finRange 16).length) n w = rest n w from ⟨this.le, fun _ _ => this.symm⟩
  by_cases u : n = v.list.coin
  · obtain ⟨r', c', -, b⟩ := b₇.at b₆ (by rw [b₄]; exact ch) hj (by rw [b₄]; exact ag) (by rw [b₄]; exact mx)
    obtain rfl : r' = r := Option.some.inj (by rw [← c', ← u, c])
    exact upto_ends _ ((done_total w).trans (d.total.symm.trans_le (b.total.trans_le (sh.trans s16)))) n
  · exact if_neg u

end MoulinTables.Wire.Ends.Relay
