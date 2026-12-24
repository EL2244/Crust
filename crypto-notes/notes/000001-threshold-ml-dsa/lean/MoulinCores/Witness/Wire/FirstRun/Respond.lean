import MoulinCores.Witness.Wire.FirstRun.Hosts
import MoulinCores.Witness.Play

/-! # The first kind: deposits, answers and the response -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Run
open Common Common.KeyOnly Finset Function Classical Ends
open Wire.Witness.Run (lawWith_each_pure)
open MoulinCores.Witness (only_bind only_map only_call only_mapM only_pure)
variable {p : Profile} {R : Rings p} {α : Type} {panel : p.Crew → Finset p.Party} {H : Bytes → Out} {g : (z : Table R) → z.Val}
  {C' : Finset p.Party} {N : Counts} {key : Key} {c : p.Crew} {ν : Name} {named : ℕ → Named R}

theorem only_each {Q : Type} {A : Q → Type} {P : Q → Prop} {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => rw [each_zero]; trivial
  | succ n ih => rw [each_succ]; exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem respond_aside (a v o) : Only Aside (respond panel c ν named a v o) := by
  have col (y : Lot) : Only Aside (collect panel c named y) := only_map _ (only_mapM (fun _ => only_map _ (only_call trivial)) _)
  exact only_bind (col _) fun _ => only_bind (col _) fun _ => only_bind (col _) fun _ =>
    only_bind (only_mapM (fun _ => only_map _ (only_call trivial)) _) fun _ => only_bind (only_each fun _ => only_call trivial) fun _ =>
    only_bind (only_each fun _ => only_call trivial) fun _ => trivial

/-- A loop over a set whose steps are determined, and mark their members in a set of records. -/
theorem run_marks {Q σ ι κ β : Type} {A : Q → Type} [AddCommMonoid β] (K : (x : Q) → σ → PMF (A x × σ)) (St : Set κ → σ) (tag : ι → κ)
    (inj : Injective tag) (f : ι → Prog Q A β) (val : ι → β) (l : List ι) (hl : l.Nodup)
    (step : ∀ j ∈ l, ∀ D, tag j ∉ D → lawWith K (f j) (St D) = .pure (val j, St (insert (tag j) D))) (D : Set κ) (hD : ∀ j ∈ l, tag j ∉ D) :
    lawWith K (l.mapM f) (St D) = .pure (l.map val, St (D ∪ tag '' {j | j ∈ l})) := by
  induction l generalizing D with
  | nil => simp; rfl
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.mapM_cons, lawWith_seq, step j (by simp) D (hD j (by simp)), PMF.pure_bind, lawWith_seq,
      ih hl.2 (fun i hi => step i (by simp [hi])) _ fun i hi x => x.elim (fun e => hl.1 (inj e ▸ hi)) (hD i (by simp [hi])), PMF.pure_bind,
      lawWith_pure]
    refine congrArg (fun D => PMF.pure (val j :: l.map val, St D)) ?_
    ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image, Set.mem_setOf_eq, List.mem_cons]; grind

theorem name_same {W : Desk R} {n} (h : W.named n ≠ none) : W.name n named = W := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 h
  simp only [Desk.name, e, Option.getD_some]; rw [← e, update_eq_self]
/-- The state with other records of deposits and answers. -/
def marked (s : State R) (D : Set (p.Party × Lot)) (A : Set (Name × p.Party)) : State R :=
  { s with desk := { s.desk with deposited := D, answered := A } }

variable (panel c ν) in
/-- All signers have opened on the view `v`, and all that deposits read stands. -/
structure Opened (s : State R) (a : Name) (v : View) (r : Request p) : Prop where
  keyed : s.desk.book.key ≠ none
  names : s.desk.named none ≠ none ∧ s.desk.named (some v.kit.1) ≠ none ∧ s.desk.named (some ν.1) ≠ none
  pool : s.desk.program v.kit.1 = some (.kits, c) ∧ .kit v.kit ∈ s.desk.book.made ∧ s.desk.pool ν.1 = v.kit.1
  nonce : s.desk.program ν.1 = some (.nonces, c) ∧ .nonce ν ∈ s.desk.book.made ∧ r.nonce a.2 = ν
  request : s.desk.book.requests[a.1]? = some r
  released : ∀ j ∈ p.signers c, s.desk.book.releases a j = some v

variable {s : State R} {a : Name} {v : View} {r : Request p}
theorem deposit_run (h : Opened c ν s a v r) {y : Lot} (hy : y = .pool v.kit.1 ∨ y = .kit v.kit ∨ y = .nonce ν) {j}
    (hj : j ∈ panel c \ p.signers c) (D A) (hD : (j, y) ∉ D) :
    onWire panel H g C' N key (.inr (.deposit j y named)) (marked s D A) = .pure (some (given panel g ∅ C'
      (jobAt key s.desk s.vault s.noise c a ν v.kit) v.kit j y), marked s (insert (j, y) D) A) := by
  have dep : (marked s D A).desk.Deposits panel ∅ j y c := by
    refine ⟨by simpa using hj, hD, h.keyed, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact h.pool.1
    · exact ⟨h.pool.1, h.pool.2.1⟩
    · exact ⟨h.nonce.1, h.nonce.2.1, (congrArg s.desk.program h.pool.2.2).trans h.pool.1, fun e => h.names.2.1 (h.pool.2.2 ▸ e)⟩
  have ex : ∃ c, (marked s D A).desk.Deposits panel ∅ j y c := ⟨c, dep⟩
  have ec : ex.choose = c := by
    have d := ex.choose_spec.2.2.2
    have d' := dep.2.2.2
    rcases hy with rfl | rfl | rfl
    · exact (Prod.mk.inj (Option.some.inj (d.symm.trans d'))).2
    · exact (Prod.mk.inj (Option.some.inj (d.1.symm.trans d'.1))).2
    · exact (Prod.mk.inj (Option.some.inj (d.1.symm.trans d'.1))).2
  have nm : ((marked s D A).desk.name none named).name y.batch named = (marked s D A).desk := by
    rw [name_same (W := (marked s D A).desk) h.names.1]
    rcases hy with rfl | rfl | rfl
    exacts [name_same h.names.2.1, name_same h.names.2.1, name_same h.names.2.2]
  simp only [onWire, gameHost, move, dif_pos ex, ec, nm]
  rcases hy with rfl | rfl | rfl
  · rw [← values_at key _ c]; rfl
  · rw [← values_at key _ c]; rfl
  · dsimp only; rw [← values_at key _ c, show (marked s D A).desk.pool ν.1 = v.kit.1 from h.pool.2.2]; rfl
theorem collect_run (h : Opened c ν s a v r) {y : Lot} (hy : y = .pool v.kit.1 ∨ y = .kit v.kit ∨ y = .nonce ν) (D A) (hD : ∀ j, (j, y) ∉ D) :
    lawWith (onWire panel H g C' N key) (collect panel c named y) (marked s D A) = .pure (∑ j ∈ panel c \ p.signers c, given panel g ∅ C'
      (jobAt key s.desk s.vault s.noise c a ν v.kit) v.kit j y, marked s (D ∪ (·, y) '' {j | j ∈ (panel c \ p.signers c).toList}) A) := by
  rw [collect, lawWith_map, run_marks _ (marked s · A) (·, y) (fun _ _ e => (Prod.mk.inj e).1) _
    (fun j => given panel g ∅ C' (jobAt key s.desk s.vault s.noise c a ν v.kit) v.kit j y) _ (nodup_toList _)
    (fun j hj D hD => by rw [lawWith_map, play, lawWith_call, deposit_run h hy (mem_toList.1 hj) D A hD, PMF.pure_map]; rfl) D fun j _ => hD j,
    PMF.pure_map, sum_map_toList]
theorem crew_eq (h : Opened c ν s a v r) (D A e) : (marked s D A).desk.crew r (.answer a v e) = c := by
  simp only [Desk.crew]; rw [show (marked s D A).desk.program v.kit.1 = _ from h.pool.1]; rfl
theorem answer_run (h : Opened c ν s a v r) (e : Twin R) {j} (hj : j ∈ p.signers c) (D A) (hA : (a, j) ∉ A) :
    onWire panel H g C' N key (.inr (.answer a j e)) (marked s D A) = .pure (some (sent panel g ∅ C'
      (jobAt key s.desk s.vault s.noise c a ν v.kit) j (.answer a v e)), marked s D (insert (a, j) A)) := by
  have e₁ : (marked s D A).desk.book.releases a j = some v := h.released j hj
  have e₂ : (marked s D A).desk.book.requests[a.1]? = some r := h.request
  simp only [onWire, gameHost, move, e₁, e₂, if_neg (show (a, j) ∉ (marked s D A).desk.answered from hA), Threshold.Witness.fixed_bind]
  erw [fixed_sends]
  simp only [PMF.pure_bind, Ends.jobOf, if_pos (show Masks (Label.answer a v e) from trivial), crew_eq h, Label.attempt, Label.kit, h.nonce.2.2]
  rfl

theorem takeOff_run (t : State R) (e m d) : lawWith (onWire panel H g C' N key) (takeOff c a v e m d) t =
    .pure (unlocked (fun z => g (.hash z)) (p.signers c) a v e m d, t) := by
  have look (z : Hash R) : lawWith (onWire panel H g C' N key) (play (.inr (.hash z))) t = .pure (g (.hash z), t) := by
    rw [play, lawWith_call]; rfl
  have wrap (j k) : lawWith (onWire panel H g C' N key) (play (.inr (.hash (.wrap a v e j k))) : Player R (p.Party → R.Λ .pass)) t =
    .pure (g (.hash (.wrap a v e j k)), t) := look _
  have lock (j k) : lawWith (onWire panel H g C' N key) (play (.inr (.hash (.lock a v e j k))) : Player R (Vec 5 Fq)) t =
    .pure (g (.hash (.lock a v e j k)), t) := look _
  simp only [takeOff, lawWith_seq]
  rw [lawWith_each_pure _ _ _ _ fun j => wrap j _, PMF.pure_bind, lawWith_each_pure _ _ _ _ fun j => lock j _, PMF.pure_bind, lawWith_pure]
  rfl
/-- With no deposit and no answer so far, the clerk gets the value that the sums give. -/
theorem respond_run (h : Opened c ν s a v r) (o : Twin R) : let J := jobAt key s.desk s.vault s.noise c a ν v.kit
    let e := o + (kept panel g ∅ C' J v.kit).weigh v
    ∃ s', lawWith (onWire panel H g C' N key) (respond panel c ν named a v o) (marked s ∅ ∅) = .pure (unlocked (fun z => g (.hash z))
      (p.signers c) a v e (∑ j ∈ p.signers c, sent panel g ∅ C' J j (.answer a v e)) (kept panel g ∅ C' J v.kit).screened, s') := by
  intro J e
  have k : kept panel g ∅ C' J v.kit = joined (∑ j ∈ panel c \ p.signers c, given panel g ∅ C' J v.kit j (.pool v.kit.1))
      (∑ j ∈ panel c \ p.signers c, given panel g ∅ C' J v.kit j (.kit v.kit)) (∑ j ∈ panel c \ p.signers c, given panel g ∅ C' J v.kit j (.nonce ν)) := by
    simp only [kept, sdiff_empty, inter_empty, sum_empty, add_zero, Places.join, Prod.fst_sum, Prod.snd_sum]; rfl
  simp only [respond, lawWith_seq]
  rw [collect_run h (.inl rfl) _ _ (by simp), PMF.pure_bind, collect_run h (.inr (.inl rfl)) _ _ (by simp), PMF.pure_bind,
    collect_run h (.inr (.inr rfl)) _ _ (by simp), PMF.pure_bind]
  dsimp only
  rw [← k, run_marks _ (marked s _ ·) (a, ·) (fun _ _ e => (Prod.mk.inj e).2) _ (fun j => sent panel g ∅ C' J j (.answer a v e)) _ (nodup_toList _)
    (fun j hj A hA => by rw [lawWith_map, play, lawWith_call, answer_run h _ (mem_toList.1 hj) _ A hA, PMF.pure_map]; rfl) ∅ (by simp), PMF.pure_bind, takeOff_run]
  simp only [sum_map_toList]
  exact ⟨_, rfl⟩

end MoulinCores.Wire.First.Witness.Run
