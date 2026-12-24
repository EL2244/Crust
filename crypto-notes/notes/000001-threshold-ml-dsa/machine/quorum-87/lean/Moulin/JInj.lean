import Moulin.JPtDef
import Moulin.JInjA
/-! The byte strings of Enc are one to one. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical

theorem encP_inj {a b : List FP} (hl : a.length = b.length) (h : encP a = encP b) : a = b := encP_inj' hl h
theorem key_inj {k k' : Key} (h : k.pk ++ encQ k.t = k'.pk ++ encQ k'.t) : k = k' := key_inj' h

theorem encPub_inj {c c' : PCall} (h : Wf (.pub c)) (h' : Wf (.pub c')) (e1 : (encPub c).1 = (encPub c').1)
    (e : (encPub c).2 = (encPub c').2) : c = c' := by
  cases c <;> cases c' <;> dsimp only [encPub] at e1 e <;> first | exact absurd e1 (by decide) | skip
  case claim.claim => rw [encClaim_inj h h' e]
  case claim.ctx | claim.rowd | ctx.claim | rowd.claim | ctx.rowd | rowd.ctx => exact absurd (List.cons.inj e).1 (by decide)
  case ctx.ctx =>
    simp only [List.append_assoc, List.cons_append, List.cons.injEq, true_and] at e
    replace e := le_pre (n := 8) h h' e; obtain ⟨rfl, e⟩ := e
    replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    rw [bytesOf_inj e]
  case rowd.rowd =>
    simp only [List.cons_append, List.cons.injEq, true_and] at e
    replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    obtain ⟨a, e⟩ := List.cons.inj e
    rw [Fin.ext a, flat_inj (enc := id) (Ok := Octs 64) (n := 64) (by decide) (fun _ x => x.1) (fun _ _ _ _ x => x) h h'
      (by rw [List.flatMap_id, List.flatMap_id]; exact e)]
  all_goals simp only [Wf] at h h'
  all_goals try simp only [List.append_assoc, List.cons_append] at e
  · replace e := encTask_pre h h' e; obtain ⟨rfl, rfl, e⟩ := e
    rw [flatY_inj e]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    have l := congrArg List.length e
    simp only [List.length_append, length_flatY] at l
    obtain ⟨a, b⟩ := List.append_inj e (by rw [length_flatY, length_flatY]; omega)
    rw [flatY_inj a, flatY_inj b]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    rw [view_inj h h' e]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    (replace e := List.cons.inj e; obtain ⟨a, e⟩ := e)
    obtain ⟨rfl, rfl⟩ := (Pre.fixed (enc := le 2) (Ok := (· < 2 ^ 16)) 2 (fun _ _ => by simp [le, tab]) fun _ _ x y z =>
      (le_pre (n := 2) (r := []) (r' := []) x y (by rw [z])).1).flat a h.2.1 h'.2.1 e
    rfl
  · obtain ⟨rfl, rfl, -⟩ := encTask_pre (r := []) (r' := []) h h' (by rw [e])
    rfl
  · obtain ⟨rfl, rfl⟩ := y_pre e
    rfl
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    replace e := encP_pre (h.1.trans h'.1.symm) e; obtain ⟨rfl, e⟩ := e
    cases e; rfl

/-- The length of the key of a call with this label. -/
def keyLen (l : Nat) : Nat := if l = 72 then 32 else if l = 82 ∨ l = 83 then 64 else if l = 84 ∨ l = 85 then 0 else 64
theorem key_len {k : Bytes} {c : KCall K} (h : Wf (.key k c)) : k.length = keyLen (encKeyed c).1 ∧ 72 ≤ (encKeyed c).1 := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> simp only [Wf] at h <;>
    refine ⟨?_, by dsimp only [encKeyed]; decide⟩ <;> first | exact h.1 | exact h.1.1 | exact congrArg List.length h.1
theorem pub_label (c : PCall) : (encPub c).1 ≤ 71 := by cases c <;> dsimp only [encPub] <;> decide

theorem encKeyed_inj {k k' : Bytes} {c c' : KCall K} (h : Wf (.key k c)) (h' : Wf (.key k' c')) (e1 : (encKeyed c).1 = (encKeyed c').1)
    (e : (encKeyed c).2 = (encKeyed c').2) : c = c' := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;>
    rcases c' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;>
    dsimp only [encKeyed] at e1 e <;> first | exact absurd e1 (by decide) | skip
  all_goals simp only [Wf] at h h'
  all_goals try simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
  · obtain ⟨a, b, e⟩ := e
    replace e := cx_pre _ _ _ _ h.2.1 h'.2.1 e; obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, rfl⟩ := octs_pre h.2.2.1 h'.2.2.1 e
    rw [Fin.ext a, Fin.ext b]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, Fin.ext e.2]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    (replace e := List.cons.inj e; obtain ⟨a, e⟩ := e)
    (replace e := List.cons.inj e; obtain ⟨b, e⟩ := e)
    replace e := encTn_pre _ _ _ _ h.2.1 h'.2.1 e; obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, -⟩ := encV_pre _ _ [] [] h.2.2 h'.2.2 (by rw [e])
    rw [Fin.ext a, Fin.ext b]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, Fin.ext e.2.1, toNat_inj e.2.2]
  · rw [labByte_inj e.1, Fin.ext e.2.1, Fin.ext e.2.2.1, toNat_inj e.2.2.2]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, Fin.ext e.2]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, e.2]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    replace e := octs_pre h.2.1 h'.2.1 e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, e.2]
  · rfl
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, Fin.ext e.2.1, wtByte_inj e.2.2]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, wtByte_inj e.2]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, Fin.ext e.2]
  · rw [h.2.1, h'.2.1, flat_inj (enc := id) (Ok := Octs 1568) (n := 1568) (by decide) (fun _ x => x.1) (fun _ _ _ _ x => x) h.2.2 h'.2.2
      (by rw [List.flatMap_id, List.flatMap_id]; exact e)]
  · obtain ⟨a, e⟩ := e
    (replace e := List.append_inj e a; obtain ⟨rfl, e⟩ := e)
    obtain ⟨rfl, rfl, -⟩ := encR_pre (r := []) (r' := []) h.2.2 h'.2.2 (by rw [e])
    rfl
  · obtain ⟨a, b, e⟩ := e
    cases drawByte_inj h.2.1 h'.2.1 a
    replace e := le_pre (n := 8) h.2.2 h'.2.2 e; obtain ⟨rfl, e⟩ := e
    rw [toNat_inj b, bytesOf_inj e]
  · obtain ⟨rfl, rfl⟩ := le_pre (n := 8) h.2.2 h'.2.2 e
    rfl
  · obtain ⟨rfl, rfl⟩ := le_pre (n := 8) h.2.2 h'.2.2 e
    rfl
  · obtain ⟨a, b, e⟩ := e
    replace e := octs_pre h.2.1 h'.2.1 e; obtain ⟨rfl, e⟩ := e
    obtain ⟨x, y, -⟩ := encTask_pre (r := []) (r' := []) h.2.2 h'.2.2 (by rw [e])
    rw [Fin.ext a, Fin.ext b, Prod.ext x y]
  · replace e := y_pre e; obtain ⟨rfl, e⟩ := e
    simp only [List.cons.injEq, and_true] at e
    rw [Fin.ext e.1, e.2]

theorem input_inj {c c' : RCall} {b b' : Nat} (h : Wf c) (h' : Wf c') (hb : b < 2 ^ 16) (hb' : b' < 2 ^ 16) (e : input c b = input c' b') :
    c = c' ∧ b = b' := by
  cases c <;> cases c' <;> simp only [input, List.cons_append, List.append_assoc] at e <;> (replace e := List.cons.inj e; obtain ⟨e1, e⟩ := e) <;>
    (replace e := le_pre (n := 2) hb hb' e; obtain ⟨rfl, e⟩ := e)
  · rw [encPub_inj h h' e1 e]; exact ⟨rfl, rfl⟩
  · have := pub_label ‹_›; have := (key_len h').2; omega
  · have := pub_label ‹_›; have := (key_len h).2; omega
  · (replace e := List.append_inj e (by rw [(key_len h).1, (key_len h').1, e1]); obtain ⟨rfl, e⟩ := e)
    rw [encKeyed_inj h h' e1 e]; exact ⟨rfl, rfl⟩
theorem junk_inj {p p' : XQ} (h : junk p = junk p') : p = p' := by
  obtain ⟨d, x, i⟩ := p; obtain ⟨d', x', i'⟩ := p'
  simp only [junk, E2E.RO.Call.key.injEq, and_true, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨a, rfl, b, c⟩ := h
  obtain ⟨rfl, -⟩ := List.append_inj c b
  cases d <;> cases d' <;> first | rfl | exact absurd a (by decide)
theorem junk_not_wf (p : XQ) : ¬ Wf (junk p) := fun h => by
  have : _ = 64 := h.1
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at this
  omega
theorem blocks_small (u : Use) : u.blocks ≤ 2 ^ 13 := by cases u <;> decide
theorem route_named {c : RCall} {t j : Nat} (h : Wf c) (ht : t < (use c).blocks) (hj : j < 64) :
    route (.cshake, input c t, j) = (.ro c, fun b => chunkOf (use c) b t j) := by
  have x : ∃ x, Named (.cshake, input c t, j) x := ⟨(c, t), h, ht, rfl, rfl, hj⟩
  have y := choose_spec x
  have := blocks_small (use c); have := blocks_small (use (choose x).1); have := y.2.1
  obtain ⟨a, b⟩ := input_inj h y.1 (by omega) (by omega) y.2.2.2.1
  rw [route, if_neg (fun z => nomatch z.1), dif_pos x, ← a, ← b]
end Threshold.Moulin
