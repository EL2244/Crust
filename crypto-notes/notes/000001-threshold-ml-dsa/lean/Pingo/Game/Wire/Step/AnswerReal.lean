import Pingo.Game.Wire.Support
import Pingo.Game.Inner.Ledger.Merge

/-! # Pingo: the value of the real vault in the step Answer -/
noncomputable section
namespace Pingo.Game.Answer
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β : Type} {X : Ctx Γ} {i : Party Γ} {z : Ideal Γ}

/-- The real code has the certain value `a`, and it leaves the resources as they are. -/
def Val (X : Ctx Γ) (i : Party Γ) (z : Ideal Γ) (c : Code Γ α) (a : α) : Prop := X.real i c z = .pure (a, z)
/-- The tapes as party `i` reads them. -/
def seen (i : Party Γ) (T : Tapes Γ) : Tapes Γ := fun G c => if i ∈ G then T G c else default
namespace Val
theorem pure (a : α) : Val X i z (pure a) a := rfl
theorem bind {c : Code Γ α} {f : α → Code Γ β} {a b} (h : Val X i z c a) (h' : Val X i z (f a) b) : Val X i z (c >>= f) b := by
  unfold Val Ctx.real at *
  rw [serve_seq, M.fixed_seq, h, PMF.pure_bind, h']
theorem map {c : Code Γ α} {a} (f : α → β) (h : Val X i z c a) : Val X i z (f <$> c) (f a) := by
  rw [← bind_pure_comp]; exact h.bind (pure _)
theorem of_eq {c : Code Γ α} {a a'} (h : Val X i z c a) (e : a = a') : Val X i z c a' := e ▸ h
theorem ite {P : Prop} [Decidable P] {c c' : Code Γ α} {a a'} (h : Val X i z c a) (h' : Val X i z c' a') :
    Val X i z (if P then c else c') (if P then a else a') := by split <;> assumption
theorem each : ∀ {n : ℕ} {f : Fin n → Code Γ α} {v : Fin n → α}, (∀ l, Val X i z (f l) (v l)) → Val X i z (each n f) v
  | 0, _, _, _ => (pure _).of_eq (Subsingleton.elim _ _)
  | _ + 1, _, v, h => (h 0).bind ((each (v := Fin.tail v) fun l => h l.succ).bind ((pure _).of_eq (Fin.cons_self_tail v)))
theorem every {ι : Type} [Fintype ι] {f : ι → Code Γ α} {v : ι → α} (h : ∀ l, Val X i z (f l) (v l)) : Val X i z (every f) v :=
  ((each fun n => h ((Fintype.equivFin ι).symm n)).map _).of_eq (funext fun l => by simp)
theorem read (G : Finset (Party Γ)) (c : Cell Γ) : Val X i z (ask (.read G c)) (seen i z.tapes G c) := by
  show PMF.pure (_, z) = _
  simp [seen, Ideal.answer]
theorem ora (y : Other Γ) : Val X i z (ora y) (X.g (.other y)) := rfl
attribute [local irreducible] Val Pingo.every
variable (Y : Layout Γ)
theorem cells (c : Cell Γ) : Val X i z (cells Y c) (cellsAt (seen i z.tapes) Y c) := every fun _ => read _ _
theorem pieces (x : Masked Γ) : Val X i z (pieces Y x) (piecesAt (seen i z.tapes) Y x) := (cells Y _).map _
theorem bits (pid b k) (p : Place Γ) : Val X i z (bits Y pid b k p) (bitsAt (seen i z.tapes) Y pid b k p) := every fun _ => cells Y _
theorem foldsOf (n : Name Γ) : Val X i z (foldsOf Y n) (foldsAt (seen i z.tapes) Y n) := every fun _ => cells Y _
attribute [local irreducible] Pingo.cells Pingo.pieces Pingo.bits Pingo.foldsOf
theorem masksOf (n : Name Γ) (j p : Place Γ) : Val X i z (masksOf Y n (turnOf j n.b) p) (masksAt (seen i z.tapes) Y n p) := by
  unfold Pingo.masksOf
  exact (every fun _ => pieces Y _).bind <| (every fun _ => pieces Y _).bind <| (every fun _ => pieces Y _).bind <|
    (bits Y _ _ _ _).bind (pure _)
attribute [local irreducible] Pingo.masksOf
theorem point (j : Place Γ) (x : Item Γ) : Val X i z (x.point Y j) (x.pointAt (seen i z.tapes) Y j) := by
  unfold Item.point
  exact (masksOf Y _ _ _).bind <| (foldsOf Y _).bind (pure _)
theorem pairs (j : Place Γ) (c : Cell Γ) : Val X (Y.S j) z (pairs Y j c) (pairAt z.tapes Y c j) :=
  every fun l => (read _ _).of_eq (if_pos (mem_insert_self _ _))
end Val

section Seen
variable {T : Tapes Γ} {Y : Layout Γ} {j : Place Γ}
theorem cellsAt_seen (c : Cell Γ) {U : Sets Γ.row.T Γ.row.f} (h : j ∉ U.1) : cellsAt (seen (Y.S j) T) Y c U = cellsAt T Y c U :=
  if_pos (mem_group.2 h)
theorem point_congr {p p' : Sets Γ.row.T Γ.row.f → F} (h : ∀ U, j ∉ U.1 → p U = p' U) : Γ.places.point p j = Γ.places.point p' j :=
  sum_congr rfl fun U m => by rw [h U (mem_filter.1 m).2]
theorem point_without {p p' : Sets Γ.row.T Γ.row.f → F} (q : Place Γ) (h : ∀ U, j ∉ U.1 → p U = p' U) :
    Γ.places.point (without q p) j = Γ.places.point (without q p') j := point_congr fun U m => by simp only [without, h U m]
theorem pointAt_seen (x : Item Γ) : x.pointAt (seen (Y.S j) T) Y j = x.pointAt T Y j := by
  have a : ∀ m, Γ.places.point (without x.p (foldsAt (seen (Y.S j) T) Y x.name m)) j =
      Γ.places.point (without x.p (foldsAt T Y x.name m)) j := fun m => point_without _ fun U => cellsAt_seen _
  have b : ∀ v, Relation.points Γ.places x.p (masksAt (seen (Y.S j) T) Y x.name x.p) v j =
      Relation.points Γ.places x.p (masksAt T Y x.name x.p) v j := fun v => by
    have e : ∀ y : Masked Γ, Γ.places.point (without x.p fun U => (piecesAt (seen (Y.S j) T) Y y U : F)) j =
        Γ.places.point (without x.p fun U => (piecesAt T Y y U : F)) j := fun y => point_without _ fun U m => by
      rw [piecesAt, cellsAt_seen _ m, piecesAt]
    have e' : ∀ l, Γ.places.point (without x.p fun U => (((bitsAt (seen (Y.S j) T) Y x.name.pid x.name.b x.name.k x.p l U).toNat : ℤ) : F)) j =
        Γ.places.point (without x.p fun U => (((bitsAt T Y x.name.pid x.name.b x.name.k x.p l U).toNat : ℤ) : F)) j := fun l =>
      point_without _ fun U m => by rw [bitsAt, cellsAt_seen _ m, bitsAt]
    simp only [Relation.points, Shared.map, masksAt, e, e']
  simp only [Item.pointAt, Item.check, a, b]
theorem pads_across {R : Type} [AddCommGroup R] (A : Finset (Place Γ)) (m : Place Γ → Place Γ → R) (h : ∀ l, m l j = m j l) :
    Seeds.pads A (across j (m j)) j = Seeds.pads A m j :=
  pads_congr fun l _ => ⟨fun _ => if_pos rfl, fun e => (if_neg e.ne).trans (h l).symm⟩
end Seen

/-- The response of place `j` on the nonce `y`, with the lock `u`. -/
def responseAt (T : Tapes Γ) (Y : Layout Γ) (j : Place Γ) (vw : Dig) (b : Serial) (u : Vec 5 Fq) (y : Nonce) (c : Challenge)
    (share : Vec 5 Fq) : Vec 5 Fq :=
  Seeds.response (Γ.actives b) (Γ.keepers b) (pairAt T Y (.mask vw)) u (modq (JointTest.parts y).1 + scale c share) j
/-- The lock of place `j` on the table. -/
def lockOn (g : Table Γ) (T : Tapes Γ) (Y : Layout Γ) (j : Place Γ) (vw : Dig) (b : Serial) : Vec 5 Fq :=
  if j ∈ Γ.keepers b then g (.other (.lock vw (Y.S j) (keyAt T Y vw j))) else 0

theorem lockOn_pos {g : Table Γ} {T Y j vw} {b : Serial} (h : j ∈ Γ.keepers b) :
    lockOn g T Y j vw b = g (.other (.lock vw (Y.S j) (keyAt T Y vw j))) := if_pos h
theorem lockOn_neg {g : Table Γ} {T Y j vw} {b : Serial} (h : j ∉ Γ.keepers b) : lockOn g T Y j vw b = 0 := if_neg h
attribute [local irreducible] Val Pingo.every Pingo.cells Pingo.pairs Item.point
theorem answer_val (A : Mat) (part : Finset (Party Γ) → Part) (Y : Layout Γ) (j : Place Γ) (vw ct b k c γ x) (v : Vault Γ) :
    Val X (Y.S j) z (v.answer A part Y j (.answer vw ct b k c γ x))
      ((fun p => if Keeps p then some (Scene.partAt z.tapes Y ⟨ct, k, γ, x⟩ vw (Γ.seat j b p) j) else none,
        if Γ.Active b j then some (responseAt z.tapes Y j vw b (lockOn X.g z.tapes Y j vw b) ((v.att b k).elim 0 (·.nonce)) c
          (part (Y.team b)).share) else none), v) := by
  have tail : ∀ r : Option (Vec 5 Fq), Val X (Y.S j) z (do
      let Δ ← every fun p => (x p).point Y j
      (fun y => ((y, r), v)) <$> every fun p => if Keeps p then do
        let key ← cells Y (.elem (.key vw (Y.S (Γ.seat j b p)))); let blind ← cells Y (.elem (.blind vw (Y.S (Γ.seat j b p))))
        let pad ← pairs Y j (.elem (.pad vw (Y.S (Γ.seat j b p))))
        pure (some (Seeds.part Γ.places (Γ.seat j b p) key blind (across j pad) j (Folding.total γ Δ)))
      else pure none)
      ((fun p => if Keeps p then some (Scene.partAt z.tapes Y ⟨ct, k, γ, x⟩ vw (Γ.seat j b p) j) else none, r), v) := fun r => by
    refine (Val.every fun p => Val.point Y j (x p)).bind (Val.map (fun y => ((y, r), v)) (Val.every fun p => ?_))
    refine Val.ite ((Val.cells Y _).bind ((Val.cells Y _).bind ((Val.pairs Y j _).bind ((Val.pure _).of_eq ?_)))) (.pure _)
    simp only [Scene.partAt, Seeds.part, pointAt_seen]
    rw [point_without _ fun U => cellsAt_seen _, point_congr fun U => cellsAt_seen (.elem (.blind _ _)),
      pads_across _ (pairAt z.tapes Y (.elem _)) fun l => pairAt_comm _ _ _]
  have key : value (without j (cellsAt (seen (Y.S j) z.tapes) Y (.elem (.key vw (Y.S j))))) = keyAt z.tapes Y vw j :=
    congrArg value (funext fun U => by unfold without; split_ifs with m; exacts [rfl, cellsAt_seen _ m])
  have resp (u : Vec 5 Fq) (y : Vec 5 Fq) : Seeds.response (Γ.actives b) (Γ.keepers b) (across j (pairAt z.tapes Y (.mask vw) j)) u y j =
      Seeds.response (Γ.actives b) (Γ.keepers b) (pairAt z.tapes Y (.mask vw)) u y j := by
    unfold Seeds.response
    rw [pads_across _ (pairAt z.tapes Y (.mask vw)) fun l => pairAt_comm _ _ _]
  simp only [Vault.answer, responseAt]
  split_ifs with _ hk
  · refine (Val.pairs Y j _).bind ((Val.cells Y _).bind ?_)
    rw [key, ← resp, lockOn_pos hk]
    exact (Val.ora _).bind ((Val.pure _).bind (tail _))
  · rw [← resp, lockOn_neg hk]
    exact (Val.pairs Y j _).bind ((Val.pure _).bind ((Val.pure _).bind (tail _)))
  · exact (Val.pure _).bind (tail _)
end Pingo.Game.Answer
