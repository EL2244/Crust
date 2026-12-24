import OutsideTables.Proof.Wire.Ends.Relay.Defs

/-! # Reads of the translator's own oracles are fixed values -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Fp)
variable {p : Profile} {R : Rings p} {Q τ β γ : Type} {A : Q → Type} {o : (z : Own R) → z.Val}
  {G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)} (h : Owns o G) (M : Notes R) (t : τ)

/-- The value of `G`, with the values that were set. -/
def readOf (o : (z : Own R) → z.Val) (set : (z : Oracle R) → Option z.Val) (z : Oracle R) : z.Val := (set z).getD (o (.oracle z))
theorem law_eachOf {n : ℕ} {f : Fin n → Making R Q A β} {v : Fin n → β} (e : ∀ i, lawWith G (f i) t = .pure (v i, t)) :
    lawWith G (each n f) t = .pure (v, t) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih fun i => e i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, t)) (Fin.cons_self_tail v)
theorem law_mapM {f : γ → Making R Q A β} {v : γ → β} (e : ∀ i, lawWith G (f i) t = .pure (v i, t)) (l : List γ) :
    lawWith G (l.mapM f) t = .pure (l.map v, t) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind, lawWith_pure, List.map_cons]
include h
theorem law_mine (z : Own R) : lawWith G (mine z) t = .pure (o z, t) := (lawWith_call ..).trans (h z t)
theorem law_read (z : Oracle R) : lawWith G (M.read z) t = .pure (readOf o M.set z, t) := by
  unfold Notes.read readOf
  cases M.set z with
  | none => exact law_mine h t _
  | some v => rfl
theorem law_rowsOf (z : Home p) (a : p.Helper) :
    lawWith G (rowsOf z a) t = .pure (fun k => if k.group = z.group ∧ a ∈ R.senders z k then o (.rows z) a k else 0, t) := by
  rw [rowsOf, lawWith_map, law_mine h, PMF.pure_map]
theorem law_reads (z : Seeds p) (n : Name) (k : (p.Place → Long) → β) : let c (y : p.Place) : Long := readOf o M.set (.commit n (p.keeper (.coin n) y) (z y))
    lawWith G (M.reads z n k) t = .pure ((k c, { M with log := M.log.notes n (p.keeper (.coin n)) z c (List.finRange _) }), t) := by
  intro c
  rw [Notes.reads, lawWith_map, law_eachOf t (v := c) fun y => law_read h M t _, PMF.pure_map, fold_hears]
omit h

theorem readPair : ReadPair := fun _ _ _ _ _ _ _ M t h => ⟨law_mine h t, law_read h M t, law_rowsOf h t, fun _ _ _ _ => law_eachOf t, fun _ z n k c e => by
  obtain rfl := funext e
  exact law_reads h M t z n k⟩

end OutsideTables.Wire.Ends
