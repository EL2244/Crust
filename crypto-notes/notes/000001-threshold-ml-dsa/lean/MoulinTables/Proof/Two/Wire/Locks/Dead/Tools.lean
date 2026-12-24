import MoulinTables.Proof.Two.Wire.Locks.Dead.Defs
import MoulinTables.Proof.Two.Wire.Locks.Facts
import MoulinTables.Proof.Wire.Locks.Both
import MoulinTables.Proof.Two.Calls

/-! # Bodies with no answer: sums of terms, and small laws -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Dead
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_binds coupled_seq coupled_maps coupled_left coupled_right)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β γ : Type} {j : p.Party} {v : View p} {J : Job R} {M : Notes R}

abbrev run (x : Code R α) (K : Cells R) : PMF (α × Cells R) := lawWith (ro Slot.law) x K
theorem law_pull (μ : PMF α) (x : Code R β) (f : α → β → Code R γ) (K : Cells R) :
    run (sample μ >>= fun u => x >>= f u) K = (run x K).bind fun r => run (sample μ >>= fun u => f u r.1) r.2 := by
  simp only [run, lawWith_sample_seq]; simp only [lawWith_seq]; exact PMF.bind_comm _ _ _
theorem law_drop (μ : PMF α) (x : Code R β) (K : Cells R) : run (sample μ >>= fun _ => x) K = run x K := by
  simp only [run, lawWith_sample_seq]; exact PMF.bind_const _ _
theorem run_sample (μ : PMF α) (f : α → Code R β) (K : Cells R) : run (sample μ >>= f) K = μ.bind fun a => run (f a) K := rfl
theorem run_pure (a : α) (f : α × Cells R → PMF β) (K : Cells R) : (run (pure a) K).bind f = f (a, K) := PMF.pure_bind _ _
theorem run_cell (c : Slot R) (K : Cells R) : run (cell c) K = ro Slot.law c K := lawWith_call _ _ _
theorem each_fixed {n : ℕ} {f : Fin n → Code R α} {P : Fin n → α → Prop} {K : Cells R} (h : ∀ i, ∀ r ∈ (run (f i) K).support, r.2 = K ∧ P i r.1) :
    ∀ r ∈ (run (each n f) K).support, r.2 = K ∧ ∀ i, P i (r.1 i) := by
  induction n with
  | zero => intro r hr; cases mem_lawWith_pure.1 hr; exact ⟨rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨e, a⟩ := h 0 x hx
    rw [e] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    obtain ⟨e', b⟩ := ih (P := fun i => P i.succ) (fun i => h i.succ) y hy
    exact ⟨e', fun i => by cases i using Fin.cases; exacts [a, b _]⟩

theorem leaves_via {P : α → Prop} {d : Ops R α} (h : Leaves P d) (g : (x : Op R) → Code R x.Val) : Leaves P (d.via g) := by
  induction d with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact MoulinTables.Counted.after _ fun r => ih r (h r)

/-! ## Entries of a message on a view -/
/-- The entries of a body that are sent. -/
def cut (v : View p) (i : ℕ) : Body R →+ Body R where
  toFun b := if Released v i then (b.1, fun l => if l ∈ R.garblers (attemptAt v i) then b.2 l else 0) else 0
  map_zero' := by split_ifs; exacts [Prod.ext rfl (funext fun _ => ite_self _), rfl]
  map_add' a b := by
    split_ifs
    · exact Prod.ext rfl (funext fun l => by by_cases h : l ∈ R.garblers (attemptAt v i) <;> simp [h])
    · exact (add_zero _).symm
theorem cut_cut (i : ℕ) (b : Body R) : cut v i (cut v i b) = cut v i b := by
  by_cases r : Released v i
  · simp only [cut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos r]
    exact Prod.ext rfl (funext fun l => by by_cases h : l ∈ R.garblers (attemptAt v i) <;> simp [h])
  · simp only [cut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_neg r]
theorem cut_off {i : ℕ} (r : ¬ Released v i) (b : Body R) : cut v i b = 0 := if_neg r
/-- The entries toward the keys `ξ` that are sent. -/
def front (v : View p) (x : p.Party → R.K) : p.Party → R.K := fun l => if v.steps.length = 1 ∧ l ∈ v.list.signers then x l else 0
theorem front_zero : front (R := R) v 0 = 0 := funext fun _ => ite_self _
theorem msg_ext {a b : (Label.step v).Msg R} (h₁ : a.1 = b.1) (h₂ : ∀ i, a.2 i = b.2 i) : a = b := Prod.ext h₁ (funext h₂)
theorem add_fst (a b : (Label.step v).Msg R) : (a + b).1 = a.1 + b.1 := rfl
theorem add_snd (a b : (Label.step v).Msg R) (i) : (a + b).2 i = a.2 i + b.2 i := rfl
theorem bodies_fst (b : Fin 16 → Body R) : (bodies j v b).1 = 0 := front_zero
theorem bodies_snd (b : Fin 16 → Body R) (i) : (bodies j v b).2 i = cut v i (b i) := rfl
/-- What the corrupt signers add. -/
def known (C C' : Finset p.Party) (ω : Kept R) (J : Job R) (v : View p) : (Label.step v).Msg R :=
  ∑ i ∈ v.list.signers ∩ C, term C' J.setting {} 0 (secs ω (.step v)) i (.step v) v.list.signers
def goal (C C' : Finset p.Party) (ω : Kept R) (J : Job R) (v : View p) : (Label.step v).Msg R := J.total C C' (secs ω (.step v)) (.step v) - known C C' ω J v
theorem sum_fst (s : Finset p.Party) (f : p.Party → (Label.step v).Msg R) : (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := Prod.fst_sum
theorem sum_snd (s : Finset p.Party) (f : p.Party → (Label.step v).Msg R) (i) : (∑ k ∈ s, f k).2 i = ∑ k ∈ s, (f k).2 i :=
  (congrFun Prod.snd_sum i).trans (Finset.sum_apply _ _ _)
theorem before_fst (u) : (terms C C' ω before' J M j (.step v) u).1 = front v (if Dead.Last C M j v then
    (goal C C' ω J v).1 - ∑ k ∈ (v.list.signers \ C).erase j, (M.sent (.step v) k).1 else u.1) := by
  by_cases h : Dead.Last C M j v
  · rw [if_pos h, ← sum_fst]; simp only [terms, Bool.false_eq_true, if_false, Label.gather, if_pos h]; rfl
  · rw [if_neg h]; simp only [terms, Bool.false_eq_true, if_false, Label.gather, if_neg h]; rfl
theorem before_snd (u i) : (terms C C' ω before' J M j (.step v) u).2 i = cut v i (if Dead.Last C M j v then
    (goal C C' ω J v).2 i - ∑ k ∈ (v.list.signers \ C).erase j, (M.sent (.step v) k).2 i else u.2 i) := by
  by_cases h : Dead.Last C M j v
  · rw [if_pos h, ← sum_snd]; simp only [terms, Bool.false_eq_true, if_false, Label.gather, if_pos h]; rfl
  · rw [if_neg h]; simp only [terms, Bool.false_eq_true, if_false, Label.gather, if_neg h]; rfl
theorem opening_step (M : Notes R) : (opening C J M j (.step v)).toss v.list.coin = J.coin ∧ ∀ i, (opening C J M j (.step v)).answers v i =
    if Released v i ∧ Dead.Last C M j v ∧ J.Live v i then some (J.number v i, J.answer v i) else none :=
  ⟨update_self .., fun i => by simp only [opening, Job.answered, update_self]; exact if_congr Iff.rfl rfl rfl⟩
theorem after_fst (u) : (terms C C' ω after' J (opening C J M j (.step v)) j (.step v) u).1 = front v (if Dead.Last C M j v then
    (goal C C' ω J v).1 - ∑ k ∈ (v.list.signers \ C).erase j, (M.sent (.step v) k).1 else u.1) := by
  have t : ((opening C J M j (.step v)).total C' J.setting (secs ω (.step v)) (.step v)).1 = (J.total C C' (secs ω (.step v)) (.step v)).1 := by
    simp only [Notes.total, Job.total, (opening_step M).1, Job.notes, update_self]
  by_cases h : Dead.Last C M j v
  · rw [if_pos h, ← sum_fst]; simp only [terms, if_true, Label.gather, Notes.hide, if_pos (show Dead.Last C (opening C J M j (.step v)) j v from h)]
    show front v (_ - _ - _) = front v (_ - _ - _)
    rw [t]; rfl
  · rw [if_neg h]; simp only [terms, if_true, Label.gather, Notes.hide, if_neg (show ¬ Dead.Last C (opening C J M j (.step v)) j v from h)]; rfl
theorem after_snd (u i) : (terms C C' ω after' J (opening C J M j (.step v)) j (.step v) u).2 i = cut v i (if Dead.Last C M j v ∧ J.Live v i then
    (goal C C' ω J v).2 i - ∑ k ∈ (v.list.signers \ C).erase j, (M.sent (.step v) k).2 i else u.2 i) := by
  by_cases r : Released v i
  swap; · rw [cut_off r]; exact if_neg r
  have a := (opening_step (C := C) (J := J) (j := j) (v := v) M).2 i
  show cut v i (if (opening C J M j (.step v)).answers v i = none then u.2 i else _) = _
  by_cases h : Dead.Last C M j v ∧ J.Live v i
  · rw [if_pos ⟨r, h⟩] at a
    rw [if_pos h, if_neg (by rw [a]; nofun), if_pos (show Dead.Last C (opening C J M j (.step v)) j v from h.1), ← sum_snd]
    show cut v i (Option.elim ((opening C J M j (.step v)).answers v i) _ _ - _ - _) = _
    rw [a]; rfl
  · rw [if_neg fun c => h c.2] at a
    rw [if_neg h, if_pos a]

/-! ## Commit and List -/
theorem commit_terms {a : Name} {x} (h : ∀ k, (x (.commit a) k).1 = (M.sent (.commit a) k).1 ∧ (x (.commit a) k).2.1 = (M.sent (.commit a) k).2.1) (u) :
    let m := terms C C' ω before' J (opening C J M j (.commit a)) j (.commit a) u
    let m' := terms C C' ω after' J (opening C J (resent M x) j (.commit a)) j (.commit a) u
    m'.1 = m.1 ∧ m'.2.1 = m.2.1 := by
  have s₁ (s : Finset p.Party) (f : p.Party → (Label.commit a).Msg R) : (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := Prod.fst_sum
  have s₂ (s : Finset p.Party) (f : p.Party → (Label.commit a).Msg R) : (∑ k ∈ s, f k).2.1 = ∑ k ∈ s, (f k).2.1 :=
    (congrArg Prod.fst Prod.snd_sum).trans Prod.fst_sum
  have e (O : Finset p.Party) :
      let f (N : Notes R) (t : (Label.commit a).Msg R) := if (O \ C).erase j ⊆ M.who (.commit a) then
        t - ∑ i ∈ O ∩ C, term C' J.setting {} 0 (secs ω (.commit a)) i (.commit a) O - ∑ i ∈ (O \ C).erase j, N.sent (.commit a) i else u
      let y := f M (J.total C C' (secs ω (.commit a)) (.commit a))
      let y' := f (resent M x) ((opening C J (resent M x) j (.commit a)).total C' J.setting (secs ω (.commit a)) (.commit a))
      y'.1 = y.1 ∧ y'.2.1 = y.2.1 := by
    dsimp only
    split_ifs
    swap; · exact ⟨rfl, rfl⟩
    have t : (opening C J (resent M x) j (.commit a)).sums a = J.sums C a := update_self ..
    constructor
    · exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg (Prod.fst : Vec 5 Fq × Vec 6 Fq → _) t) rfl) ((s₁ _ _).trans ((sum_congr rfl fun k _ => (h k).1).trans (s₁ _ _).symm))
    · exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg (Prod.snd : Vec 5 Fq × Vec 6 Fq → _) t) rfl) ((s₂ _ _).trans ((sum_congr rfl fun k _ => (h k).2).trans (s₂ _ _).symm))
  exact ⟨funext fun i => if_congr Iff.rfl (congrFun (e _).1 i) rfl, funext fun i => if_congr Iff.rfl (congrFun (e _).2 i) rfl⟩
theorem list_terms {l : Listing p} {x} (h : ∀ k, x (.list l) k = M.sent (.list l) k) (u) :
    terms C C' ω after' J (opening C J (resent M x) j (.list l)) j (.list l) u = terms C C' ω before' J (opening C J M j (.list l)) j (.list l) u := by
  have t : (opening C J (resent M x) j (.list l)).toss l.coin = J.coin := update_self ..
  have s : (opening C J (resent M x) j (.list l)).sent (.list l) = (opening C J M j (.list l)).sent (.list l) := funext h
  simp only [terms, if_true, Bool.false_eq_true, if_false, Label.gather, Notes.hide, Notes.total, Job.total, t, s]
  rfl
theorem dress_commit (d d' : Bool) {a : Name} {m m' : (Label.commit a).Msg R} (h : m'.1 = m.1 ∧ m'.2.1 = m.2.1) (s w) :
    dress C C' ⟨true, d', false⟩ J s w j (.commit a) m' = dress C C' ⟨true, d, false⟩ J s w j (.commit a) m := by
  simp only [dress, if_true, h.1, h.2]
/-- A message under another label, with the tail. -/
theorem send_tail (d : Bool) (l : Label p) (B : Board R) (S : Side R) : sendC C C' ω ⟨true, d, false⟩ j l J B S = (do
    let S := S.naming J l; let M := opening C J B.toNotes j l
    let u ← sample (uniform l); let w ← sample (unif (Fin 16 → Vec 5 Fq))
    let m := terms C C' ω ⟨true, d, false⟩ J M j l u
    let r ← (dress C C' ⟨true, d, false⟩ J (secs ω l) w j l m).via (still ω S)
    tailC C C' ω j l J B S r.1 (noted M j l m r.2)) := rfl
theorem noted_resent (M : Notes R) (x l m m' z) : noted (opening C J (resent M x) j l) j l m' z =
    resent (noted (opening C J M j l) j l m z) (update x l (update (x l) j m')) := by cases l <;> rfl
/-- What the tail leaves. -/
theorem tail_post {B : Board R} {S : Side R} (h : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) (m z out) (K : Cells R) :
    ∀ r ∈ (run (tailC C C' ω j l J B (S.naming J l) out (noted (opening C J B.toNotes j l) j l m z)) K).support,
      r.1.1 = out ∧ Inv C r.1.2.1 r.1.2.2 ∧ S.opened ⊆ r.1.2.2.opened ∧ r.1.2.1.who = update B.who l (insert j (B.who l)) ∧
      r.1.2.1.jobs = update B.jobs l (some J) ∧ r.1.2.1.sent = update B.sent l (update (B.sent l) j m) := by
  intro r hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  obtain ⟨lv, s, -⟩ := lawWith_leaves (leaves_via (unlocks_leave before' h a m z) (still ω (S.naming J l))) K y hy
  refine ⟨rfl, h.send a lv, fun c hc => (h.closing a lv).1 ▸ .inl hc, ?_, ?_, ?_⟩
  · exact Eq.trans (by cases l <;> rfl) lv.who
  · cases l <;> rfl
  · exact Eq.trans (by cases l <;> rfl) (s.trans (by cases l <;> rfl))
/-- The calls that send no message. -/
def Idle (C : Finset p.Party) (B : Board R) (x : Post R) : Prop := ¬ (B.Allows C x ∧ ¬ B.broken) ∨ ∀ j l J, x ≠ .send j l J
theorem idle_rebase {B : Board R} {x : Post R} (h : Idle C B x) (d d' : Bool) (S : Side R) (y) : full C C' ω ⟨true, d', false⟩ x (rebase B y, S) =
    (fun r => (r.1, rebase r.2.1 y, r.2.2)) <$> full C C' ω ⟨true, d, false⟩ x (B, S) ∧
    Leaves (fun r => r.2.1.who = B.who ∧ r.2.1.jobs = B.jobs ∧ r.2.1.sent = B.sent) (full C C' ω ⟨true, d, false⟩ x (B, S)) := by
  by_cases a : B.Allows C x ∧ ¬ B.broken
  swap
  · rw [full_refuse a, full_refuse fun c => a ⟨(allows_rebase C B y x).1 c.1, c.2⟩]; exact ⟨rfl, rfl, rfl, rfl⟩
  cases x with
  | send j l J => exact (h.elim (· a) fun n => n j l J rfl).elim
  | hash z =>
    rw [full_hash a.2, full_hash (B := rebase B y) a.2]
    show (B.set z).elim _ _ = _ ∧ _
    cases B.set z with
    | none => exact ⟨by simp only [Option.elim_none, Functor.map_map], MoulinTables.Counted.mapped _ fun _ => ⟨rfl, rfl, rfl⟩⟩
    | some y => exact ⟨rfl, rfl, rfl, rfl⟩
  | «show» j b k =>
    rw [full_show a, full_show (B := rebase B y) a]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem mid_idle {B : Board R} {x : Post R} (h : Idle C B x ∨ ∀ j v J, x ≠ .send j (.step v) J) (e : Bool) (S : Side R) :
    midRun C C' ω e x (B, S) = full C C' ω after' x (B, S) := by
  rcases x with z | ⟨j, _ | _ | v, J⟩ | _
  exacts [rfl, rfl, rfl, if_neg fun a => h.elim (fun h => h.elim (· a) fun n => n _ _ _ rfl) fun n => n _ _ _ rfl, rfl]
theorem sim_under {σ τ : Type} {Rel : σ × Cells R → τ × Cells R → Prop} {k : (x : Post R) → σ → Code R (x.Reply × σ)}
    {k' : (x : Post R) → τ → Code R (x.Reply × τ)} (h : ∀ x s K t K', Rel (s, K) (t, K') →
      Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 (run (k x s) K) (run (k' x t) K')) :
    MoulinCores.Sim Rel (under (ro Slot.law) k) (under (ro Slot.law) k') := fun x s t e => Coupled.map (h x s.1 s.2 t.1 t.2 e)
theorem rebase_notes (B : Board R) (x) : (rebase B x).toNotes = resent B.toNotes x := rfl
theorem inv_rebase {B : Board R} {S : Side R} (x) : Inv C (rebase B x) S ↔ Inv C B S :=
  ⟨fun h => h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, fun h => h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

end MoulinTables.Two.Wire.Locks.Dead
