import MoulinTables.Proof.Wire.Locks.Rare.Tools

/-! # A message of the last board on given secrets -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

def fakeS (s : Secrets R) (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) : Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let u ← sample (uniform l); let w ← sample (unif (Fin 16 → Vec 5 Fq))
  let m := l.gather j fun O => l.hide (if (O \ C).erase j ⊆ M.who l then
    M.total C' σ s l - ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
  let z ← match l with
    | .step v => if j ∈ C' then lockedO C' σ {} s j l else pure fun i : Fin 16 => if Released v i then w i else 0
    | _ => pure 0
  let b ← streamsO C' σ s j l
  pure ((if ∃ v, l = .step v ∧ Apart C' v.list.signers j then m else m + b.1, z + b.2), { M with
    who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z) })
/-- The stream of one keeper is set. -/
def setBody (s : Secrets R) (σ : Setting R) (v : View p) (i : Fin 16) (z : Option (Vec 5 Fq)) (M : Notes R) (g : p.Party) : Ops R (Notes R) := do
  let l := Label.step v; let S := v.list.signers; let n := σ.kit v i
  let total (g : p.Party) := if z.isSome then n.accept C' (s.2 i) g else (n.seeds C' (s.2 i) g).1
  let y := Hash.body v i g (σ.chain C' v s i g)
  let rest : Terms R := ∑ k ∈ S ∩ C, term C' σ {} 0 s k l S + ∑ k ∈ (S \ C).erase g, M.sent l k
  let b : y.Val ← op (.own (.body v i g))
  pure { M with set := update M.set y (some (fun k => if k ∈ S then (M.sent l g).2.2.2 i k - (total k - rest.2.2.2 i k) else b.1 k, b.2)) }
def setLocks (s : Secrets R) (σ : Setting R) (v : View p) (i : Fin 16) (z : Option (Vec 5 Fq)) (M : Notes R) : Notes R :=
  z.elim M fun z => { M with
    passed := insert (v.list, i.val) M.passed
    set := (v.list.signers \ C').toList.foldl (fun set j => update set (.lock v i j ((σ.kit v i).accept C' (s.2 i) j))
      (some (M.points (.step v) j i - σ.response C' v { μ := fun _ => z } i j))) M.set }
def unlockS (s : Secrets R) (σ : Setting R) (v : View p) (i : Fin 16) (z : Option (Vec 5 Fq)) (M : Notes R) : Ops R (Notes R) := do
  let M ← {g ∈ v.list.signers | Apart C' v.list.signers g}.toList.foldlM (setBody C C' s σ v i z) M
  pure (setLocks C' s σ v i z M)
def askS (s : Secrets R) (J : Job R) (v : View p) (M : Notes R) (i : Fin 16) : Ops R (Notes R) :=
  if Released v i ∧ v.list.signers \ C ⊆ M.who (.step v) ∧ J.Live v i then unlockS C C' s J.setting v i (J.answer v i) M else pure M
/-- A later request, before its keys are opened. -/
def core (s : Secrets R) (j : p.Party) (v : View p) (J : Job R) (M : Notes R) : Ops R ((Terms R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let r ← fakeS C C' s J.setting (J.notes C M (.step v)) j (.step v)
  let M ← (List.finRange 16).foldlM (askS C C' s J v) r.2
  pure (r.1, M)
theorem fakeO_eq (σ : Setting R) (M j l) : fakeO C C' σ M j l = secretsO l >>= fun s => fakeS C C' s σ M j l := rfl
theorem unlockO_eq (σ : Setting R) (v i z M) : unlockO C C' σ v i z M = op (.secrets v) >>= fun s => unlockS C C' s σ v i z M := rfl

/-! ## Operations that read streams alone -/
def Plain : Op R → Prop | .own _ => True | .hash z => owner z ∈ C' | _ => False
def IsSpot : Cell p → Prop | .spot _ => True | _ => False
variable {C C'}
theorem only_bind {Q α β : Type} {A : Q → Type} {P : Q → Prop} {q : Prog Q A α} {f : α → Prog Q A β} (h : Only P q) (h' : ∀ a, Only P (f a)) :
    Only P (q >>= f) := by
  induction q with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_each {Q α : Type} {A : Q → Type} {P : Q → Prop} {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_fold {Q α β : Type} {A : Q → Type} {P : Q → Prop} {f : β → α → Prog Q A β} (h : ∀ b a, Only P (f b a)) (l : List α) (b : β) :
    Only P (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => exact only_bind (h b a) ih
theorem plain_locked (σ : Setting R) (o s j l) : Only (Plain C') (lockedO C' σ o s j l) := by
  cases l with
  | step v =>
    refine only_each fun i => ?_
    split_ifs with a b
    exacts [⟨b, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, trivial]
  | _ => trivial
theorem plain_streams (σ : Setting R) (s j l) : Only (Plain C') (streamsO C' σ s j l) := by
  cases l with
  | step v =>
    refine only_bind (only_each fun i => ?_) fun _ => trivial
    split_ifs with a b
    exacts [⟨b, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, trivial]
  | _ => trivial
theorem plain_fake (s : Secrets R) (σ M j l) : Only (Plain C') (fakeS C C' s σ M j l) := by
  refine only_bind (q := sample _) (fun _ _ => trivial) fun u => only_bind (q := sample _) (fun _ _ => trivial) fun w => ?_
  cases l with
  | step v =>
    dsimp only; split_ifs <;>
    first
    | exact only_bind (plain_locked ..) fun _ => only_bind (plain_streams ..) fun _ => trivial
    | exact only_bind (q := pure _) trivial fun _ => only_bind (plain_streams ..) fun _ => trivial
  | _ => exact only_bind (q := pure _) trivial fun _ => only_bind (plain_streams ..) fun _ => trivial
theorem plain_set (s : Secrets R) (σ v i z M g) : Only (Plain C') (setBody C C' s σ v i z M g) := ⟨trivial, fun _ => trivial⟩
theorem plain_unlock (s : Secrets R) (σ v i z M) : Only (Plain C') (unlockS C C' s σ v i z M) :=
  only_bind (only_fold (plain_set s σ v i z) _ _) fun _ => trivial
theorem plain_ask (s : Secrets R) (J v M i) : Only (Plain C') (askS C C' s J v M i) := by
  unfold askS; split_ifs; exacts [plain_unlock .., trivial]
theorem plain_core (s : Secrets R) (j v J M) : Only (Plain C') (core C C' s j v J M) :=
  only_bind (plain_fake s _ _ j _) fun _ => only_bind (only_fold (plain_ask s J v) _ _) fun _ => trivial

/-- Such code reads streams alone, and keeps the open keys and the log. -/
theorem plain_serve {α : Type} {E : Ops R α} (h : Only (Plain C') E) (S : Side R) (K : Cells R) :
    ∀ r ∈ (lawWith (ro (Cell.law R)) (E.serve (onCells C' false) S) K).support,
      r.1.2.opened = S.opened ∧ r.1.2.log = S.log ∧ ∀ c, ¬ IsSpot c → r.2 c = K c := by
  induction E generalizing S K with
  | ret a => intro r hr; cases mem_lawWith_pure.1 hr; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) S K r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have : y.1.2.opened = S.opened ∧ y.1.2.log = S.log ∧ ∀ c, ¬ IsSpot c → y.2 c = K c := by
      cases x with
      | own z =>
        have rd : Reads IsSpot (onCells (R := R) C' false (.own z) S) := ⟨trivial, fun _ => trivial⟩
        refine ⟨?_, ?_, fun c hc => reads_off rd hy hc⟩ <;>
        · obtain ⟨a, -, hy⟩ := mem_lawWith_seq.1 hy; cases mem_lawWith_pure.1 hy; rfl
      | hash z =>
        simp only [onCells, if_pos (Or.inl h.1 : owner z ∈ C' ∨ _), apartCall] at hy
        obtain ⟨a, ha, hy⟩ := mem_lawWith_seq.1 hy; cases mem_lawWith_pure.1 hy
        exact ⟨rfl, rfl, fun c hc => reads_off (reads_sample (A := IsSpot) _) ha hc⟩
      | _ => exact h.1.elim
    obtain ⟨a, b, c⟩ := ih y.1.1 (h.2 _) y.1.2 y.2 r hr
    exact ⟨a.trans this.1, b.trans this.2.1, fun z hz => (c z hz).trans (this.2.2 z hz)⟩
/-- The same code with its draws cut to their supports reads streams alone. -/
theorem plain_couple {α : Type} {E : Ops R α} (h : Only (Plain C') E) (S : Side R) {K K' : Cells R} (e : ∀ c, IsSpot c → K c = K' c) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ c, IsSpot c → r.2 c = r'.2 c) ∧ ∀ c, ¬ IsSpot c → r.2 c = K c ∧ r'.2 c = K' c) 1 0
      (lawWith (ro (Cell.law R)) (E.serve (onCells C' false) S) K) (lawWith (ro (Cell.law R)) (E.serve (onCells C' false) S) K') := by
  induction E generalizing S K K' with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw l k ih => exact MoulinCores.coupled_binds l fun b hb => ih b (h b hb) S e
  | ask x k ih =>
    have rd : Reads IsSpot (onCells (R := R) C' false x S) := by
      cases x with
      | own z => exact ⟨trivial, fun _ => trivial⟩
      | hash z => simp only [onCells, if_pos (Or.inl h.1 : owner z ∈ C' ∨ _)]; exact fun _ => trivial
      | _ => exact h.1.elim
    show Coupled _ 1 0 (lawWith _ (onCells C' false x S >>= _) K) (lawWith _ (onCells C' false x S >>= _) K')
    rw [lawWith_seq, lawWith_seq]
    refine MoulinCores.coupled_seq (reads_couple rd e) ?_
    rintro ⟨a, T⟩ ⟨_, T'⟩ ⟨rfl, e₁, e₂⟩
    exact (ih a.1 (h.2 _) a.2 e₁).mono (fun r r' c => ⟨c.1, c.2.1, fun z hz =>
      ⟨(c.2.2 z hz).1.trans (e₂ z hz).1, (c.2.2 z hz).2.trans (e₂ z hz).2⟩⟩) le_rfl le_rfl

/-! ## Who has sent -/
theorem leaves_bind {Q α β : Type} {A : Q → Type} {P : α → Prop} {P' : β → Prop} {q : Prog Q A α} {f : α → Prog Q A β} (h : Leaves P q)
    (h' : ∀ a, P a → Leaves P' (f a)) : Leaves P' (q >>= f) := by
  induction q with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_all {Q α : Type} {A : Q → Type} (q : Prog Q A α) : Leaves (fun _ => True) q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_fold {Q α β : Type} {A : Q → Type} {P : β → Prop} {f : β → α → Prog Q A β} (h : ∀ b a, P b → Leaves P (f b a)) (l : List α) (b : β)
    (hb : P b) : Leaves P (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih => exact leaves_bind (h b a hb) ih
theorem who_fake (s : Secrets R) (σ M j l) : Leaves (fun r => r.2.who = update M.who l (insert j (M.who l))) (fakeS C C' s σ M j l) := by
  refine leaves_bind (q := sample _) (leaves_all _) fun u _ => leaves_bind (q := sample _) (leaves_all _) fun w _ => ?_
  cases l with
  | step v => dsimp only; split_ifs <;> exact leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => show _ = _ from rfl
  | _ => exact leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => show _ = _ from rfl
theorem who_set (s : Secrets R) (σ v i z W) (M : Notes R) (g) (h : M.who = W) : Leaves (·.who = W) (setBody C C' s σ v i z M g) := fun _ => h
theorem who_ask (s : Secrets R) (J v) (W) (M : Notes R) (i) (h : M.who = W) : Leaves (·.who = W) (askS C C' s J v M i) := by
  unfold askS; split_ifs
  · refine leaves_bind (P := (·.who = W)) (leaves_fold (who_set s _ v i _ W) _ _ h) fun M hM => ?_
    show (setLocks C' s _ v i _ M).who = W
    unfold setLocks; cases J.answer v i <;> exact hM
  · exact h
theorem who_core (s : Secrets R) (j v J M) :
    Leaves (fun r => r.2.who = update M.who (.step v) (insert j (M.who (.step v)))) (core C C' s j v J M) :=
  leaves_bind (who_fake s _ _ j _) fun _ h => leaves_bind (leaves_fold (who_ask s J v _) _ _ h) fun _ h => h
theorem serve_leaves {α : Type} {P : α → Prop} {E : Ops R α} (h : Leaves P E) (S : Side R) (K : Cells R) :
    ∀ r ∈ (lawWith (ro (Cell.law R)) (E.serve (onCells C' false) S) K).support, P r.1.1 := by
  induction E generalizing S K with
  | ret a => intro r hr; cases mem_lawWith_pure.1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) S K r hr
  | ask x k ih => intro r hr; obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr; exact ih _ (h _) _ _ r hr

end MoulinTables.Wire.Locks
