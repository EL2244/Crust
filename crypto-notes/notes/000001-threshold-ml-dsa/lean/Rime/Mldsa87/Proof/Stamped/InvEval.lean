import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.Stamped.InvSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Z α β : Type} {V : Z → Type} (g : Table ρ W) (act named : Bool)

theorem readAt_cm (b : Book ρ W) (gid i sd) : readAt g act b (.commit gid i sd) =
    (b.cells ((gid, i), sd)).getD ((g (.s (.commit gid i sd))).1, g (.pad gid i (g (.s (.commit gid i sd))).1)) := by
  simp only [readAt, reads]; cases b.cells _ <;> simp
theorem readAt_stamp (b : Book ρ W) (gid S cms total pads) : readAt g act b (.stamp gid S cms total pads) =
    (b.stamps (.stamp gid S cms total pads)).getD (g (.s (.stamp gid S cms total pads))) := by
  simp only [readAt, reads]; cases b.stamps _ <;> simp
def entryOf (b : Book ρ W) (D : Dig) : Option (Plan ρ W) := if act then b.under D else none
theorem readAt_ct (b : Book ρ W) (D mu) :
    readAt g act b (.session D mu) = (entryOf act b D).elim (g (.s (.session D mu))) fun P => g (.ct P.n mu) := by
  simp only [readAt, reads, entryOf]; cases (if act = true then b.under D else none) <;> rfl
theorem readAt_digits (b : Book ρ W) (D mu k) :
    readAt g act b (.digits D mu k) = (entryOf act b D).elim (g (.s (.digits D mu k))) fun P => g (.digits P.n mu k) := by
  simp only [readAt, reads, entryOf]; cases (if act = true then b.under D else none) <;> rfl
theorem readAt_offset (b : Book ρ W) (D mu k) :
    readAt g act b (.offset D mu k) = (entryOf act b D).elim (g (.s (.offset D mu k))) fun P => g (.offset P.n mu k) := by
  simp only [readAt, reads, entryOf]; cases (if act = true then b.under D else none) <;> rfl
theorem hashAt_eq (b : Book ρ W) (y) : hashAt g act named b y = (if act then b.over y else none).elim (g (.f y)) fun P =>
    let o := g (.mu P.n (blanked y)); if named then renamed o (Box.tag P.n + g (.gm (B.take 55 o))) else o := by
  simp only [hashAt, hashes]
  cases (if act = true then b.over y else none) with
  | none => rfl
  | some P => cases named <;> simp
theorem hashAt_none {b : Book ρ W} {y} (h : b.over y = none) : hashAt g act named b y = g.f y := by
  rw [hashAt_eq, h, ite_self]; rfl
def slotsAt (b : Book ρ W) (gid : Dig) (i : Fin ρ.n) (a : Tok ρ W) (cms : Fin ρ.n → Dig) (j : Fin ρ.n) : Fin W.qC ⊕ Dig :=
  if j = i then .inl a.n else if j ∈ a.S.1 then (b.find j (cms j)).elim (.inr (g (.pad gid j (cms j)))) .inl else .inr 0
theorem eval_slots (t : (z : Z) → V z) (low : (z : Low ρ W) → Prog Z V z.Ans) (b gid i a cms) :
    Hop.eval t (slots low b gid i a cms) = slotsAt (fun z => Hop.eval t (low z)) b gid i a cms := by
  funext j; simp only [slots, eval_each, slotsAt]
  split_ifs
  · rfl
  · cases b.find j (cms j) <;> simp
  · rfl
theorem mark_readAt {b : Book ρ W} {x : Pt ρ W} (h : ¬ b.written x) : mark x (readAt g act b x) = valueAt g act named b (.s x) := by
  cases x <;> try rfl
  · simp only [Book.written, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [valueAt, readAt_cm, h, mark, Book.empty]
  · simp only [Book.written, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [valueAt, readAt_stamp, h, mark, Book.empty]

variable {g act named}
variable (g act named)
def heard (p : P α) (K : Kept ρ W) : Kept ρ W := { K with
  log := (asked (hashAt g act named K.book) p).map (fun y => (.f y, B.take 64 (hashAt g act named K.book y))) ++ K.log }
theorem mem_heard {p : P α} {y} (K : Kept ρ W) (h : y ∈ asked (hashAt g act named K.book) p) :
    (Low.f y, B.take 64 (hashAt g act named K.book y)) ∈ (heard g act named p K).log :=
  List.mem_append_left _ (List.mem_map_of_mem h)
theorem fixed_hash (μ : Masking ρ W) (b y) : fixed g ((phase μ act named).f b y) = .pure (hashAt g act named b y) :=
  fixed_eval g (noDraw_hashes noDraw_call ..)
theorem fixed_read (μ : Masking ρ W) (b x) : fixed g ((phase μ act named).h b x) = .pure (readAt g act b x) :=
  fixed_eval g (noDraw_reads noDraw_call ..)
theorem fixed_onF (μ : Masking ρ W) {p : P α} (h : NoDraw p) (K : Kept ρ W) :
    fixed g (onF (phase μ act named) p K) = .pure (Hop.eval (hashAt g act named K.book) p, heard g act named p K) := by
  induction p generalizing K with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask y k ih =>
    have := ih (hashAt g act named K.book y) (h _) (K.note (.f y) (B.take 64 (hashAt g act named K.book y)))
    show fixed g (_ >>= _) = _
    rw [fixed_bind, fixed_map, fixed_hash, PMF.pure_map, PMF.pure_bind]
    refine this.trans ?_
    simp [heard, asked, Kept.note]
def looked (x : Pt ρ W) (K : Kept ρ W) : Kept ρ W :=
  if marked x ∧ ¬ K.book.written x then K.note (.s x) (valueAt g act named K.book (.s x)) else K
theorem mem_looked {x : Pt ρ W} {K : Kept ρ W} (m : marked x) (h : ¬ K.book.written x) :
    (Low.s x, mark x (readAt g act K.book x)) ∈ (looked g act named x K).log := by
  rw [looked, if_pos ⟨m, h⟩, mark_readAt g act named h]; exact List.mem_cons_self ..
theorem fixed_look (μ : Masking ρ W) (x : Pt ρ W) (K : Kept ρ W) :
    fixed g (look (phase μ act named) x K) = .pure (readAt g act K.book x, looked g act named x K) := by
  simp only [look, fixed_map, fixed_read, PMF.pure_map, looked]
  congr 2
  split_ifs with h
  · rw [mark_readAt g act named h.2]
  · rfl
theorem fixed_kbind {p : KS ρ W (Low.Ans (ρ := ρ) (W := W)) α} {f : α → KS ρ W (Low.Ans (ρ := ρ) (W := W)) β} {K} :
    fixed g ((p >>= f) K) = (fixed g (p K)).bind fun y => fixed g (f y.1 y.2) := fixed_bind ..
theorem fixed_row {n : ℕ} {f : Fin n → KS ρ W (Low.Ans (ρ := ρ) (W := W)) α} {v : Book ρ W → Fin n → α}
    {T : Fin n → Book ρ W → List (Low ρ W × Dig)} (h : ∀ j K, fixed g (f j K) = .pure (v K.book j, { K with log := T j K.book ++ K.log }))
    (K : Kept ρ W) : ∃ l, (∀ e, e ∈ l ↔ ∃ j, e ∈ T j K.book) ∧ fixed g (each n f K) = .pure (v K.book, { K with log := l ++ K.log }) := by
  induction n generalizing K with
  | zero => exact ⟨[], by simp, congrArg (fun v => PMF.pure (v, K)) (funext fun j => j.elim0)⟩
  | succ n ih =>
    obtain ⟨l, m, e⟩ := ih (f := fun j => f j.succ) (v := fun b j => v b j.succ) (T := fun j => T j.succ) (fun j => h j.succ)
      { K with log := T 0 K.book ++ K.log }
    refine ⟨l ++ T 0 K.book, fun x => by simp [m, Fin.exists_fin_succ, or_comm], ?_⟩
    show fixed g ((_ >>= fun _ => _ >>= fun _ => _ : KS ρ W _ _) K) = _
    rw [fixed_kbind, h, PMF.pure_bind, fixed_kbind]
    erw [e]
    rw [PMF.pure_bind, List.append_assoc]
    exact congrArg (fun v => PMF.pure (v, _)) (funext fun j => by cases j using Fin.cases <;> rfl)
theorem fixed_plain {n : ℕ} {Y : Type} {f : Fin n → KS ρ W (Low.Ans (ρ := ρ) (W := W)) Y} {v : Book ρ W → Fin n → Y}
    (h : ∀ j K, fixed g (f j K) = .pure (v K.book j, K)) (K : Kept ρ W) : fixed g (each n f K) = .pure (v K.book, K) := by
  obtain ⟨l, m, e⟩ := fixed_row g (T := fun _ _ => []) h K
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 (by simpa using m)
  exact e
theorem fixed_digits (μ : Masking ρ W) (D mu : Dig) (K : Kept ρ W) : fixed g ((each ρ.K fun j => look (phase μ act named)
    (.digits D mu j) : KS ρ W _ _) K) = .pure (fun j => readAt g act K.book (.digits D mu j), K) :=
  fixed_plain g (v := fun b j => readAt g act b (.digits D mu j)) (fun j K => fixed_look g act named μ (.digits D mu j) K) K
theorem fixed_offsets (μ : Masking ρ W) (D mu : Dig) (K : Kept ρ W) : fixed g ((each ρ.K fun j => look (phase μ act named)
    (.offset D mu j) : KS ρ W _ _) K) = .pure (fun j => readAt g act K.book (.offset D mu j), K) :=
  fixed_plain g (v := fun b j => readAt g act b (.offset D mu j)) (fun j K => fixed_look g act named μ (.offset D mu j) K) K
def padsAt (gid : Dig) (S : SignerSet (Gs ρ W)) (c : Batch ρ) (sd : Fin ρ.n → Seed) (b : Book ρ W) : Fin ρ.n → Dig × Dig :=
  fun j => if j ∈ S.1 then readAt g act b (.commit gid j (sd j)) else (c.cms j, 0)
theorem fixed_pads (μ : Masking ρ W) (gid : Dig) (S : SignerSet (Gs ρ W)) (c : Batch ρ) (sd : Fin ρ.n → Seed) (K : Kept ρ W) :
    ∃ l, (∀ e, e ∈ l ↔ ∃ j ∈ S.1, K.book.cells ((gid, j), sd j) = none ∧ e = (.s (.commit gid j (sd j)), (g (.s (.commit gid j (sd j)))).1)) ∧
    fixed g ((each ρ.n fun j => if j ∈ S.1 then look (phase μ act named) (.commit gid j (sd j)) else pure (c.cms j, 0) : KS ρ W _ _) K) =
      .pure (padsAt g act gid S c sd K.book, { K with log := l ++ K.log }) := by
  obtain ⟨l, m, e⟩ := fixed_row g (v := padsAt g act gid S c sd) (f := fun j => if j ∈ S.1 then look (phase μ act named)
    (.commit gid j (sd j)) else pure (c.cms j, 0)) (T := fun j b => if j ∈ S.1 ∧ b.cells ((gid, j), sd j) = none then
      [(.s (.commit gid j (sd j)), (g (.s (.commit gid j (sd j)))).1)] else []) (fun j K => by
    by_cases hj : j ∈ S.1
    · simp only [hj, if_true, padsAt, true_and]
      refine (fixed_look g act named μ (.commit gid j (sd j)) K).trans ?_
      simp only [looked, marked, Book.written]
      cases K.book.cells ((gid, j), sd j) <;> simp [Kept.note, valueAt, readAt_cm, mark, Book.empty]
    · simp only [hj, if_false, padsAt, false_and]; rfl) K
  exact ⟨l, fun x => by simp [m, and_assoc], e⟩
def planAt (G : Group (Gs ρ W)) (i : Fin ρ.n) (a : Tok ρ W) (c : Batch ρ) (b : Book ρ W) : Plan ρ W :=
  ⟨a.n, a.S, c, slotsAt g b G.gid i a c.cms, B.take 64 (hashAt g act named b G.pk.encode), g (.dig a.n)⟩
theorem fixed_plan (μ : Masking ρ W) (G i a c) (K : Kept ρ W) : fixed g ((phase μ act named).plan G i a c K) =
    .pure ((), if K.book.Opens i a then K.planned G (planAt g act named G i a c K.book) else K) := by
  show fixed g (planning _ _ G i a c K) = _
  unfold planning
  split_ifs
  · rw [fixed_eval g (noDraw_bind (noDraw_hashes noDraw_call ..) fun _ => noDraw_bind (noDraw_slots noDraw_call ..) fun _ =>
      noDraw_bind (noDraw_call _) fun _ => noDraw_pure _)]
    simp only [eval_bind, eval_slots, eval_call, eval_pure]; rfl
  · rfl
end Rime.Mldsa87.Share
