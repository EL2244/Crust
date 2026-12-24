import GyreHelped.Links.Proof.Follow.StepProc
/-! # Moves that change a signing batch's process: what stays of `Rel` -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ}

theorem Named.later {r V kid pk} (h : Named X w r V kid pk) (le : w.c.Le w'.c) : Named X w' r V kid pk := by
  obtain ⟨dg, h1, h2, h3⟩ := h
  exact ⟨dg, le.hashed _ h1, h2, le.get _ _ h3⟩
theorem LastEcho.later {j r V kid x o} (h : LastEcho X w j r V kid x o) (le : w.c.Le w'.c) (keys : w'.I.keys = w.I.keys)
    (said : w.I.said <:+ w'.I.said) : LastEcho X w' j r V kid x o := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rw [Engine.State.keyProc, keys]; exact h1, h2, h3, h4.later le, said.subset h5, fun e => le.kids _ _ (h6 e)⟩
theorem KeyTie.later {x} (h : KeyTie X w x) (le : w.c.Le w'.c) (ends : w'.b.ends = w.b.ends) (keys : w'.I.keys = w.I.keys)
    (said : w.I.said <:+ w'.I.said) : KeyTie X w' x :=
  ⟨h.rid, by rw [ends]; exact h.linked, le.get _ _ h.dg, h.streams, h.own, h.made, fun a j e =>
    ⟨fun k c => ⟨said.subset ((h.said a j e).1 k c).1, ((h.said a j e).1 k c).2⟩, fun v k c => said.subset ((h.said a j e).2 v k c)⟩,
    fun kid e => let ⟨j, V, o, a, b⟩ := h.kid kid e; ⟨j, V, o, a, b.later le keys said⟩,
    fun e => let ⟨k, a, b⟩ := h.passed e; ⟨k, le.kids _ _ a, b⟩⟩
theorem BatchTie.later {x} (h : BatchTie X w x) (le : w.c.Le w'.c) (said : w.I.said <:+ w'.I.said) : BatchTie X w' x :=
  ⟨let ⟨k, a, b⟩ := h.kid; ⟨k, le.kids _ _ a, b⟩, h.made, h.unjoined, fun rid e =>
    let ⟨ns, a, b, c, d⟩ := h.joined rid e; ⟨ns, le.get _ _ a, le.get _ _ b, c, fun m j e => said.subset (d m j e)⟩⟩
theorem TakeTie.later {y lb} (h : TakeTie X w y lb) (le : w.c.Le w'.c) : TakeTie X w' y lb := { h with label := le.label h.label }
theorem batchProc_joined {c : Core p} {x : Proc p L p.κ} {rid b} (e : x.rid = some rid) (g : c.get rid = some (.batch b [])) :
    c.batchProc x = x.ideal (some b.nonces) := by simp [Core.batchProc, e, g]
theorem batchProc_unjoined {c : Core p} {x : Proc p L p.κ} (e : x.rid = none) : c.batchProc x = x.ideal none := by
  simp [Core.batchProc, e]
theorem BatchTie.batchProc {x} (h : BatchTie X w x) (le : w.c.Le w'.c) : w'.c.batchProc x = w.c.batchProc x := by
  cases e : x.rid with
  | none => rw [batchProc_unjoined e, batchProc_unjoined e]
  | some rid =>
    obtain ⟨ns, a, -⟩ := h.joined rid e
    rw [batchProc_joined e a, batchProc_joined e (le.get _ _ a)]

/-- `Rel` after a move that changes the batch processes and the log alone. -/
theorem Rel.batchMove (F : Facts X) {s t : State p L} (h : Rel X w s t) (hw : Wire X w') (le : w.c.Le w'.c)
    (nonces : w'.c.nonces = w.c.nonces) (kids : w'.c.kids = w.c.kids) (ends : w'.b.ends = w.b.ends)
    (aft : After X w.I w'.I) (bs : List (Proc p L p.κ)) {l} (hI : w'.I = { w.I with batches := bs.map w'.c.batchProc, said := l })
    (starts : (w'.c.starts.map fun e => (Sum.inl e.1, e.2)) = bs.map fun x => (x.core.party, x.core.run, x.nonce))
    (cap : bs.length ≤ X.cap.n) (tie : ∀ x ∈ bs, BatchTie X w' x)
    (made : ∀ r a b z, .tag r a b z ∈ w'.b.made → .tag r a b z ∈ w.b.made ∨
      ∃ j, j ∉ p.Ch ∧ a = party (.inl j) ∧ Vouches X w' r j b z) :
    Rel X w' { s with batches := bs } { t with batches := bs.map Proc.face } := by
  have keys : w'.I.keys = w.I.keys := by rw [hI]
  have said := aft.ext.said
  have lab : ∀ y ∈ s.takes, w'.c.label y.lab = w.c.label y.lab := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨-, tt, -⟩ := (List.forall₂_iff_get.1 h.takes).2 i hi (h.takes.length_eq ▸ hi)
    simp only [List.get_eq_getElem] at tt
    rw [tt.label, le.label tt.label]
  refine ⟨hw, { h.shadow with batches := rfl }, aft.reached, aft.coins, by rw [hI], by rw [hI]; exact h.keys,
    by rw [hI]; exact h.born, by rw [hI]; exact h.spent, by rw [hI]; exact h.nonces, by rw [hI]; exact h.accepted, ?_, starts,
    nonces ▸ h.issued, ⟨cap, h.caps.2⟩, tie, fun x hx => (h.key x hx).later le ends keys said, fun r k e => ?_, fun e he => ?_,
    h.storedOnce, fun r a b z e => ?_, fun y hy lb e g l => ?_, fun a m e => ?_, h.begun, ⟨h.order.1, ?_⟩, h.dealt⟩
  · rw [hI]; exact h.takes.imp fun _ _ e => ⟨e.1, e.2.1.later le, e.2.2⟩
  · obtain ⟨j, a, x, o, b⟩ := h.kids r k (kids ▸ e)
    exact ⟨j, a, x, o, b.later le keys said⟩
  · obtain ⟨a, V, b⟩ := h.stored e he
    exact ⟨F.stored _ _ h.reached aft.reached aft.ext _ _ _ a, V, le.kids _ _ b⟩
  · refine (made r a b z e).elim (fun e => ?_) id
    obtain ⟨j, a, b, c⟩ := h.made r a b z e
    exact ⟨j, a, b, F.vouchMono _ _ _ _ _ _ h.reached le aft.ext c⟩
  · rw [hI]; exact h.rounds y hy lb (lab y hy ▸ e) g l
  · obtain ⟨lb, a, b⟩ := h.chain a m e
    exact ⟨lb, le.label a, le.get _ _ b⟩
  · rw [hI]; exact h.order.2
end GyreHelped.Links
