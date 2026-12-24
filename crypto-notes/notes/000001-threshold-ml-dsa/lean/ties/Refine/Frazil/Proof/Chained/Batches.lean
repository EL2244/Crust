import Refine.Frazil.Proof.Chained.Counts
import Refine.Frazil.Proof.Batch
import Refine.Frazil.Proof.Profile.Facts
/-! # The invariant of a batch -/
noncomputable section
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open seed_engine.program (Plan Wire)
open seed_engine.run (Run)
open seed_engine.keys (Keys)
open frazil.profile (Profile)
open frazil.key (Share)
open Refine.Frazil.Batch
variable {r : Run} {aes : Cipher} {p : Profile} {G : Plan} {sh : Share} {k : Keys} {B : batch.Batch} {t : ℕ} {past : List Run}

/-- The nonces are formed after t rounds of work. -/
def Grown (p : Profile) (G : Plan) (B : batch.Batch) (t : ℕ) : Prop :=
  if ∃ l ∈ B.layout.nonces.val, (node G l.x.val).ready.val < t then Formed p B else B.x.val.val = []
/-- The points of the nonces are those of the round in which they were due. -/
def Kept (p : Profile) (G : Plan) (B : batch.Batch) (past : List Run) (t : ℕ) : Prop :=
  ∀ l ∈ B.layout.nonces.val, (node G l.x.val).ready.val < t → ∃ x ∈ past, x.done = (node G l.x.val).ready ∧ B.x.val.val = formed p B.order B.layout x
structure Inv (aes : Cipher) (sh : Share) (k : Keys) (B : batch.Batch) (past : List Run) : Prop where
  fits : Serves k.terms sh.group.profile ∧ Admits sh.group.profile B.order
  laid : Laid sh.group.profile B.order B.layout B.run.plan
  due : ∀ l ∈ B.layout.nonces.val, (node B.run.plan l.x.val).ready.val ≤ rounds B.run
  plain : B.run.firm = none
  me : B.run.me = sh.me
  phase : B.run.stage = .Joined ∧ B.run.done.val = 0 ∧ B.x.val.val = [] ∨
    (B.run.stage = .Sent ∨ B.run.stage = .Verdict ∧ B.run.done.val = rounds B.run) ∧
    (ofBatch aes k (bytes B.run.rid.val)).Drew sh.group.profile B.order B.drawn ∧ Drawn sh.group.profile k.me.val B ∧
    Grown sh.group.profile B.run.plan B (B.run.done.val + 1) ∧ Kept sh.group.profile B.run.plan B past (B.run.done.val + 1)
theorem mem_zipIdx {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i, (a, i) ∈ l.zipIdx := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, List.mem_zipIdx_iff_getElem?.2 (by simp [hi])⟩
theorem grown_le (h : Grown p G B t) (s : Shaped p B.order B.layout) (row : Loose p) : B.x.val.val.length < 2 ^ 30 := by
  have := row.sizes
  unfold Grown at h; split at h
  · rw [h.1, s.slots.1]; omega
  · simp [h]
theorem give_frame (l : List (Wire × List ℕ)) (r : Run) : Same r (l.foldl give r) ∧ (l.foldl give r).done = r.done := by
  induction l generalizing r with
  | nil => exact ⟨.refl r, rfl⟩
  | cons g l ih => exact ih (give r g)
/-- The work of a round keeps Grown. -/
theorem grown_next (row : Loose sh.group.profile) (o : Admits sh.group.profile B.order) (l : Laid sh.group.profile B.order B.layout r.plan)
    (g : Grown sh.group.profile r.plan B r.done.val) (no : ¬ Refuses B.layout r) (d r') :
    Grown sh.group.profile r.plan { worked sh B d r with run := r' } (r.done.val + 1) := by
  have F := Batch.Proof.forms_holds sh B d r row o l
  have due {y} : y ∈ dueNonces B.layout r ↔ y ∈ B.layout.nonces.val.zipIdx ∧ (node r.plan y.1.x.val).ready.val = r.done.val := by
    simp only [dueNonces, List.mem_filter, decide_eq_true_eq, and_congr_right_iff]
    exact fun _ => ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  unfold Grown at g ⊢
  split at F
  · rename_i none
    have same : (∃ l ∈ B.layout.nonces.val, (node r.plan l.x.val).ready.val < r.done.val + 1) ↔
        ∃ l ∈ B.layout.nonces.val, (node r.plan l.x.val).ready.val < r.done.val := by
      refine exists_congr fun y => and_congr_right fun hy => ⟨fun t => ?_, fun t => by omega⟩
      obtain ⟨i, m⟩ := mem_zipIdx hy
      have : (node r.plan y.x.val).ready.val ≠ r.done.val := fun c => by simpa [none] using (due (y := (y, i))).2 ⟨m, c⟩
      omega
    show if ∃ l ∈ B.layout.nonces.val, _ then _ else _
    simp only [same]
    split
    · rename_i c; rw [if_pos c] at g
      exact ⟨F ▸ g.1, fun y hy => g.2 y (F ▸ hy)⟩
    · rename_i c; rw [if_neg c] at g
      exact F ▸ g
  · rename_i some
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨m, t⟩ := due.1 hy
    have my := List.fst_mem_of_mem_zipIdx m
    rw [if_neg fun ⟨z, hz, c⟩ => by rw [l.level z hz _ my] at c; omega] at g
    exact (if_pos ⟨y.1, my, by omega⟩).mpr (F g no)
/-- The work of a round keeps Kept. -/
theorem kept_next (row : Loose sh.group.profile) (o : Admits sh.group.profile B.order) (l : Laid sh.group.profile B.order B.layout r.plan)
    (g : Grown sh.group.profile r.plan B r.done.val) (h : Kept sh.group.profile r.plan B past r.done.val) (d r') :
    Kept sh.group.profile r.plan { worked sh B d r with run := r' } (r :: past) (r.done.val + 1) := by
  have F := Batch.Proof.forms_holds sh B d r row o l
  intro y hy t
  change y ∈ B.layout.nonces.val at hy
  by_cases c : (node r.plan y.x.val).ready.val = r.done.val
  · refine ⟨r, by simp, UScalar.eq_of_val_eq c.symm, ?_⟩
    unfold Grown at g
    rw [if_neg fun ⟨z, hz, q⟩ => by rw [l.level z hz _ hy] at q; omega] at g
    have := row.sizes; have := l.shaped.slots.1
    have le : (formed sh.group.profile B.order B.layout r).length ≤ B.layout.nonces.val.length := by
      rw [formed, List.length_map]
      exact (List.takeWhile_sublist _).length_le.trans ((List.length_filter_le ..).trans (by simp))
    show (Script.vec (B.x.val.val ++ _)).val = _
    rw [g, List.nil_append]; exact toVec_val (by omega)
  · obtain ⟨x, hx, e, f⟩ := h y hy (by omega)
    have none : dueNonces B.layout r = [] := List.filter_eq_nil_iff.2 fun z hz q => c (by
      rw [l.level y hy _ (List.fst_mem_of_mem_zipIdx hz), of_decide_eq_true q])
    rw [if_pos none] at F
    exact ⟨x, by simp [hx], e, F ▸ f⟩
/-- The profile for the batch of a body is a row too, and it serves and admits what the stored profile does. -/
theorem asked_loose (h : Loose p) {b x} (e : asked p b = .ok x) : Loose x.1 ∧ ∀ t o, Serves t x.1 ∧ Admits x.1 o → Serves t p ∧ Admits p o := by
  unfold asked at e
  dsimp only at e
  split at e
  · cases e; exact ⟨h, fun _ _ => id⟩
  rename_i c
  split at e
  · cases e
  split at e
  swap
  · cases e
  rename_i q
  cases e
  have g := (not_not.1 c).guarded
  have lt : number (b.drop 8) < 2 ^ 32 := q.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by have := h.sizes; omega))
  exact ⟨⟨⟨h.row, h.kind, h.seeds, h.signers, h.approval, fun e => absurd (h.firm e).2.1 g, fun _ => ⟨(h.guards g).1, (h.guards g).2.1, fun _ =>
    ⟨((h.guards g).2.2 (not_not.1 c)).1, .inr (show Quorum p (number (b.drop 8) % 2 ^ 32) from (Nat.mod_eq_of_lt lt).symm ▸ q)⟩⟩, fun e => absurd g (h.levers e).2.2.2.1⟩, h.loose⟩,
    fun _ _ => id⟩

variable [X : Ext]
theorem Inv.take (h : Inv aes sh k B past) {b} (e : Run.take B.run k b = ok (.Ok (), r)) : Same B.run r ∧
    (r.done.val ≠ 0 → (ofBatch aes k (bytes r.rid.val)).Drew sh.group.profile B.order B.drawn ∧ Drawn sh.group.profile k.me.val B) ∧
    Grown sh.group.profile r.plan B r.done.val ∧ Kept sh.group.profile r.plan B past r.done.val := by
  obtain ⟨s, -, t⟩ := (take_if h.plain k b).out e
  dsimp only at s t
  refine ⟨s, ?_⟩
  rw [s.1, s.2.1]
  rcases t with ⟨a, d⟩ | ⟨a, d⟩ <;> rcases h.phase with ⟨a', d', z⟩ | ⟨a', D, D', g⟩
  · rw [d, d']; exact ⟨fun c => absurd rfl c, by simpa [Grown] using z, nofun⟩
  · rcases a' with a' | ⟨a', -⟩ <;> cases a.symm.trans a'
  · cases a.symm.trans a'
  · exact ⟨fun _ => ⟨D, D'⟩, d ▸ g⟩
theorem reaches_inv (A : Real X aes) (hs : ShareOn Loose sh) (hk : Seeded k) (h : Reaches sh k B past) : Inv aes sh k B past := by
  induction h with
  | start s q held o w B out e l due =>
    rw [Batch.Proof.starts_holds A.words _ _ _ _ _ _ _ hs.group.row] at e
    split at e
    · cases ok_eq e
    rename_i p' body ea
    obtain ⟨row, back⟩ := asked_loose hs.group.row ea
    obtain ⟨c, hc, -⟩ := spec_imp_exists (Tables.Proof.laws_holds p'.row)
    obtain ⟨x, ex, e⟩ := Tables.Proof.bind_inv e
    obtain ⟨L, G⟩ | _ := x
    swap
    · cases ok_eq e
    have plain : p'.firm = false := Bool.eq_false_iff.2 fun z => by
      rw [Batch.new_refuses (.inr z)] at ex; cases ok_eq ex
    have lay := (Batch.layoutsOn_holds A.words p' c k.terms o w.1 row plain hc).1
    have fits : Serves k.terms sh.group.profile ∧ Admits sh.group.profile o := back _ _ (by
      by_contra n
      rw [lay, if_neg n] at ex; cases ok_eq ex)
    dsimp only at e
    split at e
    swap
    · cases ok_eq e
    rename_i u
    obtain ⟨y, ey, e⟩ := Tables.Proof.bind_inv e
    obtain ⟨r, out'⟩ | _ := y
    swap
    · cases ok_eq e
    cases ok_eq e
    obtain ⟨-, m, a, d, f, -⟩ := (start_if ..).out ey r _ rfl
    exact ⟨fits, l, due, f, m.trans u.2.1, .inl ⟨a, d, toVec_val (by simp)⟩⟩
  | step B past b r out B' _ et took e ih =>
    obtain ⟨s, D, g, kp⟩ := ih.take et
    have me : r.me = sh.me := s.2.2.1.trans ih.me
    have S := Batch.Proof.steps_holds aes A sh k B b _ r hs hk ih.fits.1 ih.fits.2 et fun _ => me
    have l : Laid _ B.order B.layout r.plan := s.1 ▸ ih.laid
    obtain ⟨d, hd, D', S⟩ := S l took (fun c => (D c).2) (grown_le g l.shaped hs.group.row)
    split at S
    · cases ok_eq (e.symm.trans S)
    rename_i no
    obtain ⟨⟨y, r'⟩, es, e'⟩ := Tables.Proof.bind_inv (S.symm.trans e)
    cases ok_eq e'
    obtain ⟨s1, d1⟩ : Same r (worked sh B d r).run ∧ (worked sh B d r).run.done = r.done := by
      simpa only [worked, if_neg no] using give_frame _ r
    obtain ⟨s2, d2, st⟩ := (send_if (s1.plain took.loose) k).out es
    dsimp only at s2 d2 st
    have pl : r'.plan = r.plan := s2.1.trans s1.1
    have rd : rounds (worked sh B d r).run = rounds r' := by rw [rounds, rounds, s2.1]
    refine ⟨ih.fits, pl ▸ l, fun y hy => by rw [rounds]; erw [pl, s.1]; exact ih.due y hy, s2.plain (s1.plain took.loose),
      s2.2.2.1.trans (s1.2.2.1.trans me), .inr ⟨?_, ?_, D', ?_, ?_⟩⟩
    · split at st
      · rename_i c; exact .inr ⟨st, by rw [← rd, ← c]; exact congrArg (·.val) d2⟩
      · exact .inl st
    · show (ofBatch aes k (bytes r'.rid.val)).Drew _ B.order d
      rw [s2.2.1, s1.2.1]
      split at hd
      · exact hd
      · rename_i c; exact hd ▸ (D c).1
    · show Grown _ r'.plan _ (r'.done.val + 1)
      rw [pl, d2, d1]
      exact grown_next hs.group.row ih.fits.2 l g no d r'
    · show Kept _ r'.plan _ _ (r'.done.val + 1)
      rw [pl, d2, d1]
      exact kept_next hs.group.row ih.fits.2 l g kp d r'
theorem batches_holds : Batches := by
  intro aes A sh k B past b _ hs hk h
  have h := reaches_inv A hs hk h
  refine ⟨h.fits.1, h.fits.2, fun r e => ?_, fun g r e => ?_⟩
  · obtain ⟨s, D, g, -⟩ := h.take e
    exact ⟨s.1 ▸ h.laid, fun c => (D c).2, grown_le g h.laid.shaped hs.group.row⟩
  · obtain ⟨s, -, v, -⟩ := (finish_if h.plain b).out e
    dsimp only at s
    rcases h.phase with ⟨t, -⟩ | ⟨t | ⟨-, d⟩, D, D', g, kp⟩
    · cases v.symm.trans t
    · cases v.symm.trans t
    refine ⟨h.laid.shaped, D', ?_, s.2.1 ▸ D, fun y hy => s.1 ▸ kp y hy (by have := h.due y hy; omega)⟩
    unfold Grown at g
    split at g
    · exact g
    · rename_i no
      have : B.layout.nonces.val = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => no ⟨y, hy, by have := h.due y hy; omega⟩
      exact ⟨by simp [g, this], by simp [g]⟩

end Refine.Frazil.Chained
