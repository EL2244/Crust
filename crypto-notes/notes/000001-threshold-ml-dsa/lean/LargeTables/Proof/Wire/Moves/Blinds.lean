import LargeTables.Proof.Wire.Moves.BlindsLaw
import LargeTables.Proof.Wire.Moves.Sim

/-! # A blind that is read once is a fresh draw -/
noncomputable section
namespace LargeTables.Wire.Moves
namespace Blinds
open Common Finset Function Classical
open MoulinTables (Name)
open MoulinCores (Chal Blur coupled_seq coupled_maps)
open MoulinCores.Wire.Locks (Reads)
open LargeTables.Wire.Rare (toCells Still still_op still_each still_sample)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Rec R} {U : Set (KeyAt p)} {j : p.Party} {J : Job R} {chals : List Chal}

def Dry : Cell R → Prop | .blind _ => False | _ => True
/-- The tables agree off blinds, and the blinds that were drawn lie in X. -/
def Near (X : Set Name) (T T' : Cells R) : Prop := (∀ c, Dry c → T c = T' c) ∧ ∀ a, T (.blind a) ≠ none → a ∈ X
theorem Near.mono {X Y : Set Name} {T T' : Cells R} (h : Near X T T') (s : X ⊆ Y) : Near Y T T' := ⟨h.1, fun a e => s (h.2 a e)⟩
theorem dry_run {α : Type} {q : OnCells R α} (hq : Reads Dry q) {X T T'} (h : Near X T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Near X r.2 r'.2) 1 0 (law q T) (law q T') :=
  (Thin.same_on hq h.1).mono (fun _ _ ⟨⟨a, b, c⟩, _⟩ => ⟨a, b, fun x e => h.2 x (c (.blind x) id ▸ e)⟩) le_rfl le_rfl

theorem still_keys (S : Finset p.Party) (u : Use) (v : View p) (i : ℕ) : Still Dry (keysO (R := R) C S u v i) :=
  still_each fun l => by split_ifs; exacts [still_op trivial, trivial]
theorem still_rest (l : Label p) (M : Mem R) (t) : Still Dry (rest C C' j l J chals B M t) := by
  refine (still_sample _).bind fun u => Still.bind ?_ fun z => Still.bind ?_ fun _ => trivial
  · cases l with
    | number v =>
      refine Still.bind (still_each fun _ => by split_ifs; exacts [still_op trivial, trivial]) fun z => ?_
      exact (Rare.still_macs fun _ => trivial).bind fun _ => Still.bind (still_op (by trivial)) fun _ => trivial
    | release v => exact still_each fun _ => by split_ifs; exacts [Still.map _ (still_op (by trivial)), trivial]
    | _ => trivial
  · cases l with
    | release v => exact Still.map _ (still_each fun _ => by split_ifs; exacts [still_op trivial, trivial])
    | _ => trivial
theorem still_tail (v : View p) (i : ℕ) (b) : Still Dry (tail C B j J chals v i b) := by
  unfold tail; split_ifs
  exacts [Still.map _ ((still_keys ..).bind fun _ => (still_keys ..).bind fun _ => trivial), still_sample _]
theorem reads_allTrue (l : List (KeyAt p × R.K)) : Reads Dry (allTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih => exact ⟨trivial, fun _ => ih.bind fun _ => trivial⟩
theorem reads_hash (z : Hash R) (M : Mem R) (S : Side R) : Reads Dry (hashC C C' z M S) := by
  have one (c : Cell R) (h : Dry c) : Reads Dry (cell c) := ⟨h, fun _ => trivial⟩
  unfold hashC
  cases M.set z with
  | some y => trivial
  | none =>
    simp only [Option.elim_none, second]
    split_ifs
    · split
      · exact Reads.map _ (one _ (by trivial))
      · exact (reads_allTrue _).bind fun _ => by split_ifs <;> exact Reads.map _ (one _ (by trivial))
    · exact Reads.map _ (one _ (by trivial))

theorem single (P : Prop) [Decidable P] (a : Name) {X : Set Name} {T T' : Cells R} (h : Near X T T') (new : P → a ∉ X) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Near {x | x ∈ X ∨ P ∧ x = a} r.2 r'.2) 1 0
      (law (if P then (fromCells (R := R) a).via toCells else pure 0) T) (law (if P then (fresh a).via toCells else pure 0) T') := by
  split_ifs with c
  · have e : T (.blind a) = none := by_contra fun e => new c (h.2 _ e)
    simp only [fromCells, fresh, op, via_call, toCells, via_sample, law, lawWith_sample]
    rw [Rare.cell_run, ro_none _ e]
    refine coupled_maps _ fun y _ => ⟨rfl, fun x d => ?_, fun x d => ?_⟩
    · exact (update_of_ne (by rintro rfl; exact d) _ _).trans (h.1 x d)
    · by_cases k : x = a
      · exact .inr ⟨c, k⟩
      · exact .inl (h.2 x fun z => d ((update_of_ne (by simpa using k) _ _).trans z))
  · exact Coupled.pure ⟨rfl, h.mono fun _ m => .inl m⟩
/-- New blinds at distinct names. -/
theorem block {n : ℕ} (P : Fin n → Prop) (a : Fin n → Name) (inj : ∀ i k, P i → P k → a i = a k → i = k) {X : Set Name} {T T' : Cells R}
    (h : Near X T T') (new : ∀ i, P i → a i ∉ X) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Near {x | x ∈ X ∨ ∃ i, P i ∧ x = a i} r.2 r'.2) 1 0
      (law (each n fun i => if P i then (fromCells (a i)).via toCells else pure 0) T) (law (each n fun i => if P i then (fresh (a i)).via toCells else pure 0) T') := by
  induction n generalizing X T T' with
  | zero => exact Coupled.pure ⟨rfl, h.mono fun _ m => .inl m⟩
  | succ n ih =>
    have one := single (P 0) (a 0) h (new 0)
    simp only [law, each_succ, lawWith_seq] at one ih ⊢
    refine coupled_seq one ?_
    rintro ⟨y, K⟩ ⟨_, K'⟩ ⟨rfl, k⟩
    refine coupled_seq (ih (fun i => P i.succ) (fun i => a i.succ) (fun i k s t e => Fin.succ_injective _ (inj _ _ s t e)) k fun i s m => ?_) ?_
    · exact m.elim (new _ s) fun m => Fin.succ_ne_zero i (inj _ _ s m.1 m.2)
    · rintro ⟨w, L⟩ ⟨_, L'⟩ ⟨rfl, l⟩
      exact Coupled.pure ⟨rfl, l.mono fun x m => m.elim (fun m => m.imp_right fun m => ⟨0, m⟩) fun ⟨i, m⟩ => .inr ⟨i.succ, m⟩⟩
theorem attempts_apart (v : View p) (h : v.list.items.Nodup) {i k : ℕ} (hi : i < v.list.positions.length) (hk : k < v.list.positions.length)
    (e : (position v i).attempt = (position v k).attempt) : i = k := by
  have w := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  rw [position, position, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at e
  rcases lt_trichotomy i k with c | c | c
  · exact (w i k hi hk c (a := .attempt v.list.positions[i].attempt) (by simp) (by simp [e])).elim
  · exact c
  · exact (w k i hk hi c (a := .attempt v.list.positions[i].attempt) (by simp [e]) (by simp)).elim

theorem total_fresh (h : Good C B U) {l : Label p} (a : B.Allows C (.send j l J chals)) (f : B.Fresh C (.send j l J chals)) {T T' : Cells R}
    (n : Near B.blinds T T') : Coupled (fun r r' => r.1 = r'.1 ∧ Near (B.sent C j l J chals).blinds r.2 r'.2) 1 0
      (law ((total C B j J chals fromCells l).via toCells) T) (law ((total C B j J chals fresh l).via toCells) T') := by
  cases l with
  | commit _ => exact Coupled.pure ⟨rfl, n⟩
  | list _ => exact Coupled.pure ⟨rfl, n⟩
  | number v =>
    have n' : Near (B.sent C j (.number v) J chals).blinds T T' := n.mono fun _ m => .inl m
    simp only [total]
    split_ifs with last t
    · exact dry_run (still_keys ..).reads n'
    · have new := f last
      rw [if_neg t] at new
      have b := single True (position v 0).attempt n fun _ => new
      rw [if_pos trivial, if_pos trivial] at b
      simp only [via_bind, law, lawWith_seq]
      refine coupled_seq b ?_
      rintro ⟨y, K⟩ ⟨y', K'⟩ ⟨rfl, k⟩
      exact dry_run ((still_keys ..).map _).reads (k.mono fun x m => m.imp_right fun m => ⟨last, t, m.2⟩)
    · exact Coupled.pure ⟨rfl, n'⟩
  | release v =>
    have len (i : Fin 16) (s : B.Shows C J chals j v i.val) : i.val < v.list.positions.length := s.1.2.trans_le a.2.2.2.2.2.2.1
    simp only [total, via_bind, via_each, via_ite, via_pure, law, lawWith_seq]
    refine coupled_seq (block (fun i : Fin 16 => B.Shows C J chals j v i.val) (fun i => (position v i).attempt)
      (fun i k s t e => Fin.ext (attempts_apart v (h.of_release a).2.2.2.2 (len i s) (len k t) e)) n fun i s => f i s) ?_
    rintro ⟨y, K⟩ ⟨_, K'⟩ ⟨rfl, k⟩
    exact dry_run (Thin.reads_each fun i => (still_tail ..).reads) (k.mono fun x m => m.imp_right fun ⟨i, m⟩ => ⟨i, m⟩)

theorem dry_of_probed {c : Cell R} (k : Probed c) : Dry c := by
  cases c with
  | blind _ => exact k
  | _ => trivial
theorem send_fresh (h : Good C B U) {l : Label p} (a : B.Allows C (.send j l J chals)) (f : B.Fresh C (.send j l J chals)) (M : Mem R) {T T' : Cells R}
    (n : Near B.blinds T T') : Coupled (fun r r' => r.1 = r'.1 ∧ Near (B.sent C j l J chals).blinds r.2 r'.2) 1 0
      (law (sendC (send C C' fromCells) j l J chals B M) T) (law (sendC (send C C' fresh) j l J chals B M) T') := by
  rw [sendC, sendC, send, send, via_bind, via_bind, law, law, lawWith_seq, lawWith_seq]
  refine coupled_seq (total_fresh h a f n) ?_
  rintro ⟨t, K⟩ ⟨_, K'⟩ ⟨rfl, k⟩
  exact dry_run (still_rest l M t).reads k
def Rel (B : Rec R) (_ : Set (KeyAt p)) (M M' : Mem R) (T T' : Cells R) : Prop := M = M' ∧ Near B.blinds T T'
theorem steps : Steps C C' (send (R := R) C C' fromCells) (send C C' fresh) Rel := by
  refine ⟨⟨rfl, fun _ _ => rfl, fun _ e => (e rfl).elim⟩, fun h c k => h.2.1 c (dry_of_probed k), fun _ h a b _ _ => ⟨h.1, fun c d => ?_, fun x e => ?_⟩,
    fun z _ h => ?_, fun j l J chals g a f h => ?_⟩
  · by_cases k : Probed c
    · exact a c k
    · exact (b c k).1.trans ((h.2.1 c d).trans (b c k).2.symm)
  · exact h.2.2 x fun z => e ((b (.blind x) id).1.trans z)
  · obtain ⟨rfl, n⟩ := h
    exact (dry_run (reads_hash z _ _) n).mono (fun _ _ k => ⟨k.1, rfl, k.2⟩) le_rfl le_rfl
  · obtain ⟨rfl, n⟩ := h
    exact (send_fresh g a f _ n).mono (fun _ _ k => ⟨congrArg Prod.fst k.1, congrArg Prod.snd k.1, k.2⟩) le_rfl le_rfl
end Blinds

theorem stepBlinds : StepBlinds := fun _ _ _ _ F =>
  (blur_le F fun B _ M j l J chals _ _ => Blinds.blur_first B M j l J chals).trans
    ((Blinds.steps.le F).trans (blur_le F fun _ _ M _ _ _ _ g a => Blinds.blur_last g M a))

end LargeTables.Wire.Moves
