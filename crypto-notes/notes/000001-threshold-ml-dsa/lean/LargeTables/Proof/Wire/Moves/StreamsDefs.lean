import LargeTables.Proof.Wire.Moves.Sim

/-! # Wraps and locks that are set late: the relation, and the reads that move -/
noncomputable section
namespace LargeTables.Wire.Moves.Streams
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal Blur coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (each_held each_leaves)
open LargeTables.Wire.Rare (toCells coversC Held held_of_run covers_via cell_run)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) {α β : Type}

/-- The covers and MACs that a message of step 2 reads. -/
def early (j : p.Party) (J : Job R) (chals : List Chal) : Label p → Ops R Unit
  | .number v => do let z ← coversO v; let _ ← ops (macs C v j (J.numbersOf C' chals v (J.masked chals z) j)); pure ()
  | _ => pure ()
/-- What follows the terms in the last sender. -/
def tail (j : p.Party) (l : Label p) (J : Job R) (chals : List Chal) (B : Rec R) (M : Mem R) (m : l.Msg R) : Ops R ((l.Msg R × l.Shut R) × Mem R) := do
  let z ← sample (l.noise R); let b ← bodiesO j l; let M := M.keep j l m z
  let M ← match l with
    | .number v => if B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin then do unwrapO C C' J chals v (← byCovers J chals v) M else pure M
    | .release v => (List.finRange 16).foldlM (fun M (i : Fin 16) => if B.Shows C J chals j v i.val ∧ J.Passes v i then unlockO C C' J chals v i M else pure M) M
    | _ => pure M
  pure ((m, z) + b, M)
def eagerSend : Sender R := fun j l J chals B M => do
  let total ← namedTotal C B j J chals l; let u ← sample (l.any R)
  early C C' j J chals l
  tail C C' j l J chals B M (completed C B M j l J total u)
theorem drop_early (F : Fine (R := R) C C') : Le (R := R) C C' (eagerSend C C') (lockSend C C' byCovers) :=
  blur_le F fun B _ M j l J chals _ _ => by
    have e : lockSend C C' byCovers j l J chals B M = namedTotal C B j J chals l >>= fun total => sample (l.any R) >>= fun u =>
      tail C C' j l J chals B M (completed C B M j l J total u) := by cases l <;> rfl
    simp only [sendC, e, eagerSend, via_bind]
    exact Blur.right _ fun _ => Blur.right _ fun _ => Blur.drop _ _

/-! ## Cells other than the streams of wraps and locks -/
def Plain : Cell R → Prop | .spot (.wrap ..) | .spot (.lock ..) => False | _ => True
/-- The tables K and K' agree on plain cells, and K holds T with no new stream. -/
structure Near (T K K' : Cells R) : Prop where
  off : ∀ c, Plain c → K c = K' c
  keep : ∀ c, ¬ Plain c → K c = T c
  grows : Grows T K
variable {C C'} {T T' K K' : Cells R}
theorem Near.trans {L L' : Cells R} (a : Near T K K') (b : Near K L L') : Near T L L' :=
  ⟨b.off, fun c h => (b.keep c h).trans (a.keep c h), fun c v e => b.grows c v (a.grows c v e)⟩
theorem near_on {q : OnCells R α} (h : Reads Plain q) (e : ∀ c, Plain c → T c = T' c) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Near T r.2 r'.2 ∧ r' ∈ (law q T').support) 1 0 (law q T) (law q T') :=
  (Thin.same_on h e).mono (fun r r' k => ⟨k.1.1, ⟨k.1.2.1, k.1.2.2, fun c v x => by
    by_cases a : Plain c
    · rw [k.1.2.1 c a]; exact Swap.grows q T' r' k.2 c v (e c a ▸ x)
    · rw [k.1.2.2 c a]; exact x⟩, k.2⟩) le_rfl le_rfl
theorem front {γ : Type} {Rel : β × Cells R → γ × Cells R → Prop} {q : OnCells R α} {k : α → OnCells R β} {k' : α → OnCells R γ} (h : Reads Plain q)
    (e : ∀ c, Plain c → T c = T' c) (next : ∀ a K K', Near T K K' → (a, K') ∈ (law q T').support → Coupled Rel 1 0 (law (k a) K) (law (k' a) K')) :
    Coupled Rel 1 0 (law (q >>= k) T) (law (q >>= k') T') := by
  simp only [law, lawWith_seq]
  refine coupled_seq (near_on h e) ?_
  rintro ⟨a, K⟩ ⟨_, K'⟩ ⟨rfl, n, m⟩
  exact next a K K' n m

/-! ## Reads of MACs and keys -/
variable (C) in
def macsC (v : View p) (j : p.Party) (y : Numbers R) : OnCells R (Terms R) :=
  each p.N fun g => if g ∈ (keepers v.list.signers \ C).erase j then cell (.table (.mac v j g y)) else pure 0
theorem macs_via (v : View p) (j : p.Party) (y : Numbers R) : (ops (macs C v j y)).via toCells = macsC C v j y := by
  simp only [ops, macs, macsC, via_each, via_ite, via_pure, look, via_call, op, toCells]
variable (C) in
/-- The table holds the MACs t. -/
def Macs (K : Cells R) (v : View p) (j : p.Party) (y : Numbers R) (t : Terms R) : Prop :=
  ∀ g, if g ∈ (keepers v.list.signers \ C).erase j then K (.table (.mac v j g y)) = some (t g) else t g = 0
theorem Macs.keep {v j y t} (h : Macs C K v j y t) (g : Grows K K') : Macs C K' v j y t := fun i => by
  have := h i; split_ifs at this ⊢; exacts [g _ _ this, this]
theorem Macs.run {v j y t} (h : Macs C K v j y t) : law (macsC C v j y) K = .pure (t, K) := each_held fun i => by
  have := h i; split_ifs at this ⊢
  · exact (cell_run _ _).trans (ro_some _ this)
  · rw [this]; rfl
theorem macs_of_run {v j y r} (hr : r ∈ (law (macsC C v j y) K).support) : Macs C r.2 v j y r.1 := fun i =>
  each_leaves (P := fun (g : p.Party) a (K : Cells R) => if g ∈ (keepers v.list.signers \ C).erase j then K (.table (.mac v j g y)) = some a else a = 0)
    (fun i K r hr => by
      split_ifs at hr ⊢
      · rw [cell_run] at hr; rw [(mem_ro _ hr).1, update_self]
      · cases mem_lawWith_pure.1 hr; rfl)
    (fun i a K K' m e => by split_ifs at e ⊢; exacts [m _ _ e, e]) hr i
theorem reads_macs (v : View p) (j : p.Party) (y : Numbers R) : Reads Plain (macsC C v j y) :=
  Thin.reads_each fun _ => Thin.reads_ite ⟨trivial, fun _ => trivial⟩ trivial
theorem reads_covers (v : View p) : Reads Plain (coversC (R := R) v) := Thin.reads_each fun _ => Thin.reads_ite ⟨trivial, fun _ => trivial⟩ trivial

/-! ## The relation -/
variable (C C') in
structure Rel (B : Rec R) (U : Set (KeyAt p)) (M M' : Mem R) (T T' : Cells R) : Prop where
  off : ∀ c, Plain c → T c = T' c
  mem : M.sent = M'.sent ∧ M.shut = M'.shut ∧ M.set = fun _ => none
  wrap : ∀ v j, if j ∈ B.who (.number v) then ∃ J chals z t, B.jobs (.number v) = some (J, chals) ∧ Held T v z ∧
      Macs C T v j (J.numbersOf C' chals v (J.masked chals z) j) t ∧
      T (.spot (.wrap v j)) = some (M.shut (.number v) j - (J.numbersOf C' chals v (J.masked chals z) j, t)) else T (.spot (.wrap v j)) = none
  lock : ∀ v (i : Fin 16) j, if j ∈ B.who (.release v) ∧ Released v i then ∃ J chals, B.jobs (.release v) = some (J, chals) ∧
      T (.spot (.lock v i j)) = some ((M.shut (.release v) j : Fin 16 → Vec 5 Fq) i - J.responseAt C' chals v i j) else T (.spot (.lock v i j)) = none
  drawnW : ∀ v j, (⟨.wrap, v, 0, j⟩ : KeyAt p) ∈ U → T (.table (.key .wrap v 0 j)) ≠ none
  drawnL : ∀ v (i : Fin 16) j, (⟨.lock, v, i, j⟩ : KeyAt p) ∈ U → T (.table (.key .lock v i j)) ≠ none
  setW : ∀ v j k, M'.set (.wrap v j k) =
    if (⟨.wrap, v, 0, j⟩ : KeyAt p) ∈ U ∧ T (.table (.key .wrap v 0 j)) = some k then T (.spot (.wrap v j)) else none
  setL : ∀ v (i : Fin 16) j k, M'.set (.lock v i j k) =
    if (⟨.lock, v, i, j⟩ : KeyAt p) ∈ U ∧ T (.table (.key .lock v i j)) = some k then T (.spot (.lock v i j)) else none
  setB : ∀ v i j k, M'.set (.body v i j k) = none
theorem grown_iff {c : Cell R} {x} (g : Grows T K) (h : T c ≠ none) : K c = some x ↔ T c = some x := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [g c y e, e]
theorem Rel.move {B : Rec R} {U M M'} (h : Rel C C' B U M M' T T') (n : Near T K K') : Rel C C' B U M M' K K' := by
  refine ⟨n.off, h.mem, fun v j => ?_, fun v i j => ?_, fun v j u => Swap.Grows.ne_none n.grows (h.drawnW v j u),
    fun v i j u => Swap.Grows.ne_none n.grows (h.drawnL v i j u), fun v j k => ?_, fun v i j k => ?_, h.setB⟩
  · have := h.wrap v j
    rw [n.keep _ id]
    split_ifs at this ⊢
    · obtain ⟨J, chals, z, t, a, b, c, d⟩ := this
      exact ⟨J, chals, z, t, a, b.keep n.grows, c.keep n.grows, d⟩
    · exact this
  · rw [n.keep _ id]; exact h.lock v i j
  · rw [h.setW, n.keep (.spot (.wrap v j)) id]
    exact if_congr (and_congr_right fun u => (grown_iff n.grows (h.drawnW v j u)).symm) rfl rfl
  · rw [h.setL, n.keep (.spot (.lock v i j)) id]
    exact if_congr (and_congr_right fun u => (grown_iff n.grows (h.drawnL v i j u)).symm) rfl rfl

end LargeTables.Wire.Moves.Streams
