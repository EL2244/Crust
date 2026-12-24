import MoulinTables.Proof.Wire.Locks.Facts

/-! # Loops of reads, tables that agree, and the secrets that a table holds -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal

section General
variable {Q Z α β σ W : Type} {A : Q → Type} {V : Z → Type} {h : (x : Q) → σ → PMF (A x × σ)} {ν : (z : Z) → PMF (V z)}

theorem each_pure {n : ℕ} {rd : Fin n → Prog Q A β} {b : Fin n → β} {s : σ} (e : ∀ i, lawWith h (rd i) s = .pure (b i, s)) :
    lawWith h (each n rd) s = .pure (b, s) := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih =>
    rw [each, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih fun i => e i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail b) rfl)
/-- The state after the updates at the indices that meet `P`. -/
def folds : {n : ℕ} → (Fin n → Prop) → (Fin n → W → σ → σ) → (Fin n → W) → σ → σ
  | 0, _, _, _, s => s
  | _ + 1, P, u, b, s => folds (fun i => P i.succ) (fun i => u i.succ) (fun i => b i.succ) (if P 0 then u 0 (b 0) s else s)
theorem each_new {n : ℕ} (μ : PMF W) (rd : Fin n → Prog Q A β) (g : Fin n → W → β) (d : β) (P : Fin n → Prop) (u : Fin n → W → σ → σ)
    (F : Fin n → σ → Prop) (hs : ∀ i s, P i → F i s → lawWith h (rd i) s = μ.map fun w => (g i w, u i w s))
    (hk : ∀ i j w s, i ≠ j → F j s → F j (u i w s)) (s : σ) (h0 : ∀ i, P i → F i s) :
    lawWith h (each n fun i => if P i then rd i else pure d) s =
      (each n fun _ => μ).map fun b => (fun i => if P i then g i (b i) else d, folds P u b s) := by
  induction n generalizing s with
  | zero =>
    refine Eq.trans ?_ (PMF.pure_map _ _).symm
    exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih =>
    have e : lawWith h (if P 0 then rd 0 else pure d) s = μ.map fun w => (if P 0 then g 0 w else d, if P 0 then u 0 w s else s) := by
      split_ifs with c
      · exact hs 0 s c (h0 0 c)
      · exact (PMF.map_const _ _).symm
    rw [each, each, lawWith_seq, e, PMF.bind_map]
    refine Eq.trans (congrArg μ.bind (funext fun w => ?_)) (PMF.map_bind ..).symm
    have := ih (fun i => rd i.succ) (fun i => g i.succ) (fun i => P i.succ) (fun i => u i.succ) (fun i => F i.succ) (fun i => hs i.succ)
      (fun i j w s n => hk _ _ w s fun e => n (Fin.succ_injective _ e)) (if P 0 then u 0 w s else s) fun i c => by
        split_ifs
        · exact hk 0 _ w s (Fin.succ_ne_zero i).symm (h0 _ c)
        · exact h0 _ c
    simp only [comp_def, lawWith_seq, this, PMF.bind_map, lawWith_pure]
    refine Eq.trans (congrArg _ (funext fun b => ?_)) (PMF.map_bind ..).symm
    rw [show (pure (Fin.cons w b) : PMF (Fin (n + 1) → W)) = PMF.pure _ from rfl, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
    cases i using Fin.cases <;> rfl
theorem folds_update {n : ℕ} (P : Fin n → Prop) (z : Fin n → Z) (inj : Injective z) (put : ∀ i, W → V (z i)) (b : Fin n → W) (S : σ) (K : Tab V) :
    ∃ K', folds P (fun i w (s : σ × Tab V) => (s.1, update s.2 (z i) (some (put i w)))) b (S, K) = (S, K') ∧
      (∀ i, P i → K' (z i) = some (put i (b i))) ∧ ∀ c, (∀ i, P i → z i ≠ c) → K' c = K c := by
  induction n generalizing K with
  | zero => exact ⟨K, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨K', e, a, b'⟩ := ih (fun i => P i.succ) (fun i => z i.succ) (inj.comp (Fin.succ_injective _)) (fun i => put i.succ) (fun i => b i.succ)
      (if P 0 then update K (z 0) (some (put 0 (b 0))) else K)
    refine ⟨K', Eq.trans ?_ e, fun i c => ?_, fun c n => (b' c fun i => n i.succ).trans ?_⟩
    · rw [folds]; split_ifs <;> rfl
    · cases i using Fin.cases with
      | zero => rw [b' _ fun i _ e => Fin.succ_ne_zero i (inj e), if_pos c, update_self]
      | succ i => exact a i c
    · split_ifs with c'
      · exact update_of_ne (n 0 c').symm ..
      · rfl

/-- What was drawn stays. -/
def Widens (K K' : Tab V) : Prop := ∀ c x, K c = some x → K' c = some x
theorem grows (p : Prog Z V α) (K : Tab V) : ∀ r ∈ (lawWith (ro ν) p K).support, Widens K r.2 :=
  lawWith_inv (Inv := Widens K) (fun z T g r hr c x e => by
    obtain ⟨e₁, e₂⟩ := mem_ro _ hr
    rw [e₁]
    by_cases n : c = z
    · subst n; rw [update_self, e₂ x (g c x e)]
    · rw [update_of_ne n]; exact g c x e) p fun _ _ e => e
theorem each_post {n : ℕ} {rd : Fin n → Prog Z V β} (Post : Fin n → β → Tab V → Prop) (mono : ∀ i b K K', Widens K K' → Post i b K → Post i b K')
    (hp : ∀ i K, ∀ r ∈ (lawWith (ro ν) (rd i) K).support, Post i r.1 r.2) (K : Tab V) :
    ∀ r ∈ (lawWith (ro ν) (each n rd) K).support, ∀ i, Post i (r.1 i) r.2 := by
  induction n generalizing K with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r hr i
    rw [each] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    cases i using Fin.cases with
    | zero => exact mono _ _ _ _ (grows _ _ b hb) (hp 0 K a ha)
    | succ i => exact ih (fun i => Post i.succ) (fun i => mono i.succ) (fun i => hp i.succ) _ b hb i
theorem reads_all {n : ℕ} {B : Z → Prop} {rd : Fin n → Prog Z V β} (e : ∀ i, Reads B (rd i)) : Reads B (each n rd) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).bind fun _ => trivial
/-- Code that reads cells on which two tables agree. -/
theorem reads_agree {B : Z → Prop} {p : Prog Z V α} (hp : Reads B p) {K K' : Tab V} (e : ∀ c, B c → K c = K' c) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ c, B c → r.2 c = r'.2 c) ∧ (∀ c, ¬ B c → r.2 c = K c ∧ r'.2 c = K' c) ∧
      r ∈ (lawWith (ro ν) p K).support ∧ r' ∈ (lawWith (ro ν) p K').support) 1 0 (lawWith (ro ν) p K) (lawWith (ro ν) p K') := by
  induction p generalizing K K' with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩, by simp [lawWith], by simp [lawWith]⟩
  | draw l k ih =>
    refine coupled_binds l fun b hb => (ih b (hp b) e).mono (fun r r' c => ⟨c.1, c.2.1, c.2.2.1, ?_, ?_⟩) le_rfl le_rfl
    · exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, c.2.2.2.1⟩
    · exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, c.2.2.2.2⟩
  | ask z k ih =>
    have one : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ c, B c → r.2 c = r'.2 c) ∧ (∀ c, ¬ B c → r.2 c = K c ∧ r'.2 c = K' c) ∧
        r ∈ (ro ν z K).support ∧ r' ∈ (ro ν z K').support) 1 0 (ro ν z K) (ro ν z K') := by
      rcases c : K z with _ | y
      · have c' := (e z hp.1).symm.trans c
        rw [ro_none _ c, ro_none _ c']
        refine coupled_maps _ fun y hy => ⟨rfl, fun x b => ?_, fun x b => ?_, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩,
          (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩⟩
        · by_cases n : x = z
          · subst n; simp only [update_self]
          · simp only [update_of_ne n, e x b]
        · have n : x ≠ z := fun n => b (n ▸ hp.1)
          exact ⟨update_of_ne n .., update_of_ne n ..⟩
      · rw [ro_some _ c, ro_some _ ((e z hp.1).symm.trans c)]
        exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩, by simp, by simp⟩
    refine coupled_seq one ?_
    rintro ⟨y, T⟩ ⟨_, T'⟩ ⟨rfl, a, b, m, m'⟩
    refine (ih y (hp.2 y) a).mono (fun r r' c => ⟨c.1, c.2.1, fun x n => ⟨(c.2.2.1 x n).1.trans (b x n).1, (c.2.2.1 x n).2.trans (b x n).2⟩, ?_, ?_⟩)
      le_rfl le_rfl
    · exact (PMF.mem_support_bind_iff ..).2 ⟨_, m, c.2.2.2.1⟩
    · exact (PMF.mem_support_bind_iff ..).2 ⟨_, m', c.2.2.2.2⟩
end General

variable {p : Profile} {R : Rings p}
abbrev rd {α : Type} (c : Code R α) (K : Cells R) : PMF (α × Cells R) := lawWith (ro (Cell.law R)) c K
theorem rd_cell (c : Cell p) (K : Cells R) : rd (cell c) K = ro (Cell.law R) c K := lawWith_call _ _ _
theorem rd_some {c : Cell p} {K : Cells R} {x} (e : K c = some x) : rd (cell c) K = .pure (x, K) := (rd_cell c K).trans (ro_some _ e)
theorem rd_seq {α : Type} {c : Cell p} {K : Cells R} {x} (e : K c = some x) (f : c.Val R → Code R α) : rd (cell c >>= f) K = rd (f x) K := by
  have := rd_some e
  unfold rd at this ⊢
  rw [lawWith_seq, this, PMF.pure_bind]
theorem mem_cell {c : Cell p} {K : Cells R} {r} (hr : r ∈ (rd (cell c) K).support) : r.2 c = some r.1 := by
  rw [rd_cell] at hr; rw [(mem_ro _ hr).1, update_self]
/-- The cell is no spot. -/
def Cell.Plain : Cell p → Prop | .spot _ => False | _ => True
def CoinDrawn (K : Cells R) (n : Name) (l : p.Party) (s : R.K × R.K × R.K) : Prop := K (.key (.gate n l)) = some s.1 ∧ K (.blind n l) = some s.2
def KitDrawn (K : Cells R) (κ : Name) (l : p.Party) (s : (R.K × R.K) × R.L × R.L) : Prop :=
  K (.key (.rej κ l)) = some s.1.1 ∧ K (.key (.acc κ l)) = some (s.1.1 + s.1.2) ∧ K (.key (.guard κ l)) = some s.2.1 ∧ K (.shade κ l) = some s.2.2
/-- The table holds the secrets `s` of the view. -/
def Has (K : Cells R) (v : View p) (s : Secrets R) : Prop :=
  (∀ l, CoinDrawn K v.list.coin l (s.1 l)) ∧ ∀ (i : Fin 16) l, KitDrawn K (position v i).kit l (s.2 i l)
theorem Has.mono {K K' : Cells R} {v s} (h : Has K v s) (g : ∀ c, c.Plain → ∀ x, K c = some x → K' c = some x) : Has K' v s :=
  ⟨fun l => ⟨g _ (by trivial) _ (h.1 l).1, g _ (by trivial) _ (h.1 l).2⟩, fun i l => let ⟨a, b, c, d⟩ := h.2 i l
    ⟨g _ (by trivial) _ a, g _ (by trivial) _ b, g _ (by trivial) _ c, g _ (by trivial) _ d⟩⟩
theorem kit_has (κ : Name) (K : Cells R) : ∀ r ∈ (rd (kitCells κ) K).support, ∀ l, KitDrawn r.2 κ l (r.1 l) := by
  refine each_post (fun l s K => KitDrawn K κ l s) (fun _ _ _ _ g ⟨a, b, c, d⟩ => ⟨g _ _ a, g _ _ b, g _ _ c, g _ _ d⟩) (fun l K r hr => ?_) K
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  exact ⟨grows _ _ d hd _ _ (grows _ _ c hc _ _ (grows _ _ b hb _ _ (mem_cell ha))),
    (grows _ _ d hd _ _ (grows _ _ c hc _ _ (mem_cell hb))).trans (congrArg some (add_sub_cancel ..).symm), grows _ _ d hd _ _ (mem_cell hc), mem_cell hd⟩
theorem secrets_has (v : View p) (K : Cells R) : ∀ r ∈ (rd (secretCells v) K).support, Has r.2 v r.1 := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  refine ⟨fun l => ?_, each_post (fun (i : Fin 16) (s : KitKeys R) K => ∀ l, KitDrawn K (position v i).kit l (s l))
    (fun _ _ _ _ g h l => let ⟨a, b, c, d⟩ := h l; ⟨g _ _ a, g _ _ b, g _ _ c, g _ _ d⟩) (fun i K => kit_has _ K) _ b hb⟩
  have := each_post (ν := Cell.law R) (fun l s K => CoinDrawn K v.list.coin l s) (fun _ _ _ _ g ⟨a, b⟩ => ⟨g _ _ a, g _ _ b⟩) (fun l K r hr => by
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    exact ⟨grows _ _ b hb _ _ (mem_cell ha), mem_cell hb⟩) K a ha l
  exact ⟨grows _ _ b hb _ _ this.1, grows _ _ b hb _ _ this.2⟩
theorem secrets_pure {v : View p} {K : Cells R} {s} (h : Has K v s) : rd (secretCells v) K = .pure (s, K) := by
  have a : rd (coinCells v.list.coin) K = .pure (s.1, K) := each_pure fun l => (rd_seq (h.1 l).1 _).trans (rd_seq (h.1 l).2 _)
  have b : rd (each 16 fun i : Fin 16 => kitCells (position v i).kit) K = .pure (s.2, K) := each_pure fun i => each_pure fun l => by
    obtain ⟨a, b, c, d⟩ := h.2 i l
    refine (rd_seq a _).trans ((rd_seq b _).trans ((rd_seq c _).trans ((rd_seq d _).trans ?_)))
    rw [add_sub_cancel_left]; rfl
  unfold rd secretCells at *
  rw [lawWith_seq, a, PMF.pure_bind, lawWith_seq, b, PMF.pure_bind]; rfl
theorem reads_kit (κ : Name) : Reads Cell.Plain (kitCells (R := R) κ) :=
  reads_all fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
theorem reads_secrets (v : View p) : Reads Cell.Plain (secretCells (R := R) v) :=
  Reads.bind (p := coinCells v.list.coin) (reads_all fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩) fun _ =>
    (reads_all fun _ => reads_kit _).bind fun _ => trivial
theorem reads_every (l : List (Guess R)) : Reads Cell.Plain (allTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih => exact ⟨trivial, fun _ => ih.bind fun _ => trivial⟩
theorem reads_any (l : List (Guess R)) : Reads Cell.Plain (anyTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih => exact ⟨trivial, fun _ => ih.bind fun _ => trivial⟩
/-- All guesses are the values of drawn cells. -/
def TrueAt (K : Cells R) (l : List (Guess R)) : Prop := ∀ g ∈ l, K (.key g.1) = some g.2
theorem allTrue_mem (l : List (Guess R)) (K : Cells R) : ∀ r ∈ (rd (allTrue l) K).support, r.1 → TrueAt r.2 l := by
  induction l generalizing K with
  | nil => exact fun _ _ _ _ h => nomatch h
  | cons g l ih =>
    intro r hr t
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr] at t ⊢
    exact List.forall_mem_cons.2 ⟨t.1 ▸ grows _ _ b hb _ _ (mem_cell ha), ih _ b hb t.2⟩
theorem allTrue_pure {l : List (Guess R)} {K : Cells R} (h : TrueAt K l) : rd (allTrue l) K = .pure (True, K) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 h
    refine (rd_seq a _).trans ?_
    unfold rd at ih ⊢
    rw [lawWith_seq, ih b, PMF.pure_bind, lawWith_pure]
    exact congrArg PMF.pure (Prod.ext (by simp) rfl)

end MoulinTables.Wire.Locks
