import MoulinTables.Proof.Two.Wire.Pads.Message

/-! # The terms of rows, drawn ahead

At the first message on an attempt the pads of its rows map to uniform values for all honest members of the panel but one garbler. -/
noncomputable section
namespace MoulinTables.Two.Wire.Pads
open Common Common.KeyOnly SeedEngine SeedEngine.Proof MoulinTables.Two.Wire.Sums Finset Function Classical
open MoulinCores (Under Blur coupled_maps coupled_seq coupled_right)
open MoulinCores.Wire.Pads (ro_eq coupled_and coupled_of_law)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

abbrev secrets (l : Label p) : Prog (Z R) (V R) (Secrets R) := secretsOf l
/-- The bare parts and the streams over a message. -/
def covered (J : Job R) (s : Secrets R) (j : p.Party) (l : Label p) (m : l.Msg R) : Prog (Z R) (V R) (l.Msg R × Bare R) := do
  pure ((m, ← bare C C' J.setting J.values s j l) + (← streams C C' J.setting s j l))
/-- The same, with rows drawn ahead. -/
def early (J : Job R) (s : Secrets R) (j : p.Party) (l : Label p) (m : l.Msg R) : Prog (Z R) (V R) (l.Msg R × Bare R) :=
  ahead C C' J s j l m >>= covered C C' J s j l
theorem send_eq (J : Job R) (j l) : send C C' J.setting J.values (J.noise j) j l =
    secrets l >>= fun s => look (.pads l) >>= fun w => covered C C' J s j l (plain C C' J s j l w) := rfl
/-- The messages of the protocol, but for the rows. -/
def aheadBoard : Host R := board C C' (fun j l J M => (·, { M with who := update M.who l (insert j (M.who l)) }) <$>
  (secrets l >>= fun s => look (.pads l) >>= fun w => early C C' J s j l (plain C C' J s j l w))) fun _ _ _ => True

/-- The table holds the hidden values of an attempt. -/
def Holds (T : Tab (V R)) (a : Name) (s : Hidden R) : Prop := T (.inr (.keys a)) = some s.1 ∧ T (.inr (.deltas (R.batch a))) = some s.2
theorem Holds.grow {T U : Tab (V R)} {a s} (h : Holds T a s) (g : ∀ z v, T z = some v → U z = some v) : Holds U a s := ⟨g _ _ h.1, g _ _ h.2⟩
theorem Holds.unique {T : Tab (V R)} {a s s'} (h : Holds T a s) (h' : Holds T a s') : s = s' :=
  Prod.ext (Option.some.inj (h.1.symm.trans h'.1)) (Option.some.inj (h.2.symm.trans h'.2))
/-- The table holds the secrets of the label. -/
def Has (T : Tab (V R)) : Label p → Secrets R → Prop
  | .commit a, s => s.1 = 0 ∧ ∀ i, Holds T a (s.2 i)
  | .list _, s => s = 0
  | .step v, s => T (.inr (.coinKeys v.list.coin)) = some s.1 ∧ ∀ i : Fin 16, Holds T (attemptAt v i) (s.2 i)
theorem Has.grow {T U : Tab (V R)} {l s} (h : Has T l s) (g : ∀ z v, T z = some v → U z = some v) : Has U l s := by
  cases l with
  | commit a => exact ⟨h.1, fun i => (h.2 i).grow g⟩
  | list l => exact h
  | step v => exact ⟨g _ _ h.1, fun i => (h.2 i).grow g⟩
theorem Has.unique {T : Tab (V R)} {l s s'} (h : Has T l s) (h' : Has T l s') : s = s' := by
  cases l with
  | commit a => exact Prod.ext (h.1.trans h'.1.symm) (funext fun i => (h.2 i).unique (h'.2 i))
  | list l => exact h.trans h'.symm
  | step v => exact Prod.ext (Option.some.inj (h.1.symm.trans h'.1)) (funext fun i => (h.2 i).unique (h'.2 i))
theorem read_one (z : Z R) (T : Tab (V R)) : ∀ r ∈ (ro (ν R) z T).support, r.2 z = some r.1 ∧ ∀ y v, T y = some v → r.2 y = some v := by
  intro r hr
  rw [ro_eq, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  refine ⟨by simp, fun y v e => ?_⟩
  by_cases a : y = z
  · subst a; rw [e] at hw; simpa using hw
  · dsimp only; rw [update_of_ne a, e]
theorem read_hidden (a : Name) (T : Tab (V R)) : ∀ r ∈ (lawWith (ro (ν R)) (hidden a : Prog (Z R) (V R) (Hidden R)) T).support,
    Holds r.2 a r.1 ∧ ∀ y v, T y = some v → r.2 y = some v := by
  intro r hr
  simp only [hidden, look, mem_lawWith_seq, lawWith_call, mem_lawWith_pure] at hr
  obtain ⟨a', ha, b, hb, rfl⟩ := hr
  obtain ⟨a₁, a₂⟩ := read_one (.inr (.keys a)) T a' ha
  obtain ⟨b₁, b₂⟩ := read_one (.inr (.deltas (R.batch a))) _ b hb
  exact ⟨⟨b₂ _ _ a₁, b₁⟩, fun y v e => b₂ _ _ (a₂ _ _ e)⟩
theorem read_all {n : ℕ} (κ : Fin n → Name) (T : Tab (V R)) :
    ∀ r ∈ (lawWith (ro (ν R)) (each n fun i => (hidden (κ i) : Prog (Z R) (V R) (Hidden R))) T).support,
      (∀ i, Holds r.2 (κ i) (r.1 i)) ∧ ∀ y v, T y = some v → r.2 y = some v := by
  induction n generalizing T with
  | zero => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨fun i => i.elim0, fun _ _ e => e⟩
  | succ n ih =>
    intro r hr
    simp only [each, mem_lawWith_seq, mem_lawWith_pure] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    obtain ⟨a₁, a₂⟩ := read_hidden (κ 0) T a ha
    obtain ⟨b₁, b₂⟩ := ih _ _ b hb
    exact ⟨fun i => Fin.cases (a₁.grow b₂) b₁ i, fun y v e => b₂ _ _ (a₂ _ _ e)⟩
theorem has_secrets (l : Label p) (T : Tab (V R)) : ∀ r ∈ (lawWith (ro (ν R)) (secrets l) T).support, Has r.2 l r.1 := by
  intro r hr
  cases l with
  | commit a =>
    simp only [secrets, secretsOf, lawWith_map, PMF.mem_support_map_iff] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    exact ⟨rfl, fun _ => (read_hidden a T b hb).1⟩
  | list l => rw [mem_lawWith_pure.1 hr]; rfl
  | step v =>
    simp only [secrets, secretsOf, mem_lawWith_seq, mem_lawWith_pure] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    rw [look, lawWith_call] at ha
    obtain ⟨b₁, b₂⟩ := read_all _ _ b hb
    exact ⟨b₂ _ _ (read_one (.inr (.coinKeys v.list.coin)) T a ha).1, b₁⟩

/-! ## What the rules of the board give -/
/-- The last view of a party is on a list that it signs, and the job of a list has the value of its coin. -/
def Sound (B : Board R) : Prop := (∀ j n v, B.last j n = some v → j ∈ v.list.signers ∧ #v.list.signers = p.T) ∧
  ∀ l J, B.bases l = some J → J.values.toss l.coin = R.enc J.coin
theorem before_list (v : View p) : (before v).list = v.list := by unfold before; split_ifs <;> rfl
variable {C C'}
theorem Sound.facts {B : Board R} (h : Sound B) {j l J} (ok : B.Allows C (.send j l J)) :
    Sender j l ∧ Ready J l ∧ ∀ M, Sound (B.note C M j l J) := by
  cases l with
  | commit a => exact ⟨trivial, ok.2.2.2.1, fun _ => h⟩
  | list l =>
    obtain ⟨-, -, -, -, -, a, -, b, -, -, -, -, d, -⟩ := ok
    refine ⟨a, ⟨b, d⟩, fun M => ⟨fun i n v e => ?_, fun l' J' e => ?_⟩⟩
    · by_cases k : i = j ∧ n = l.coin
      · obtain ⟨rfl, rfl⟩ := k
        simp only [Board.note, update_self, Option.some.injEq] at e
        subst e; exact ⟨a, b⟩
      · refine h.1 i n v (e ▸ ?_)
        by_cases k' : i = j
        · subst k'; simp only [Board.note, update_self]; rw [update_of_ne fun e => k ⟨rfl, e⟩]
        · simp only [Board.note, update_of_ne k']
    · by_cases k : l' = l
      · subst k
        simp only [Board.note, update_self, Option.some.injEq] at e
        exact e ▸ d
      · exact h.2 l' J' (by simpa only [Board.note, update_of_ne k] using e)
  | step v =>
    obtain ⟨-, -, -, -, -, -, a, -, b, -⟩ := ok
    have k := h.1 _ _ _ a
    rw [before_list] at k
    refine ⟨k.1, ⟨k.2, h.2 _ J.base b⟩, fun M => ⟨fun i n w e => ?_, h.2⟩⟩
    by_cases k₀ : i = j ∧ n = v.list.coin
    · obtain ⟨rfl, rfl⟩ := k₀
      simp only [Board.note, update_self, Option.some.injEq] at e
      subst e; exact k
    · refine h.1 i n w (e ▸ ?_)
      by_cases k' : i = j
      · subst k'; simp only [Board.note, update_self]; rw [update_of_ne fun e => k₀ ⟨rfl, e⟩]
      · simp only [Board.note, update_of_ne k']
theorem note_notes (B : Board R) (M j l J) : (B.note C M j l J).toNotes = M := by cases l <;> rfl
theorem note_jobs (B : Board R) (M j l J) : (B.note C M j l J).jobs = update B.jobs l (some J) := by cases l <;> rfl


/-! ## Reading the values of all parties -/
def putRows (a : Name) : {n : ℕ} → (Fin n → p.Party) → (Fin n → Rows R) → Tab (V R) → Tab (V R)
  | 0, _, _, T => T
  | _ + 1, κ, y, T => putRows a (fun i => κ i.succ) (fun i => y i.succ) (update T (.inr (.rows a (κ 0))) (some (y 0)))
theorem putRows_other (a : Name) {n : ℕ} (κ : Fin n → p.Party) (y) (T : Tab (V R)) {z : Z R} (h : ∀ i, z ≠ .inr (.rows a (κ i))) :
    putRows a κ y T z = T z := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih => rw [putRows, ih _ _ _ fun i => h i.succ, update_of_ne (h 0)]
theorem putRows_cell (a : Name) {n : ℕ} {κ : Fin n → p.Party} (inj : Injective κ) (y) (T : Tab (V R)) (i : Fin n) :
    putRows a κ y T (.inr (.rows a (κ i))) = some (y i) := by
  induction n generalizing T with
  | zero => exact i.elim0
  | succ n ih =>
    rw [putRows]
    cases i using Fin.cases with
    | zero => rw [putRows_other _ _ _ _ fun i e => Fin.succ_ne_zero i (inj (by simpa using e.symm)), update_self]
    | succ i => exact ih (inj.comp (Fin.succ_injective n)) _ _ i
theorem fresh_rows (a : Name) {n : ℕ} {κ : Fin n → p.Party} (inj : Injective κ) (T : Tab (V R)) (h : ∀ i, T (.inr (.rows a (κ i))) = none) :
    lawWith (ro (ν R)) (each n fun i => (look (.rows a (κ i)) : Prog (Z R) (V R) (Rows R))) T =
      (unif (Fin n → Rows R)).map fun y => (y, putRows a κ y T) := by
  induction n generalizing T with
  | zero =>
    refine ext_mean fun g => ?_
    rw [mean_map, each, mean_lawWith_pure, ← mean_const (unif (Fin 0 → Rows R)) (g _)]
    exact mean_congr _ fun y _ => congrArg g (Prod.ext (funext fun i => i.elim0) rfl)
  | succ n ih =>
    refine ext_mean fun g => ?_
    rw [mean_map, unif_pi, each, each, look, mean_lawWith_call_seq, ro_eq, h 0, Option.elim_none, mean_map, ← unif_pi]
    refine Eq.trans ?_ (mean_bind _ _ _).symm
    refine mean_congr _ fun v _ => Eq.trans ?_ (mean_bind _ _ _).symm
    rw [mean_lawWith_seq]
    have := ih (inj.comp (Fin.succ_injective n)) (update T (.inr (.rows a (κ 0))) (some v)) fun i => by
      rw [update_of_ne fun e => Fin.succ_ne_zero i (inj (by simpa using e))]; exact h _
    simp only [Function.comp] at this
    rw [this, mean_map]
    exact mean_congr _ fun y _ => (mean_lawWith_pure ..).trans
      (mean_pure (Fin.cons v y : Fin (n + 1) → Rows R) fun y => g (y, putRows a κ y T)).symm
theorem known_rows (a : Name) {n : ℕ} (κ : Fin n → p.Party) (y : Fin n → Rows R) (T : Tab (V R)) (h : ∀ i, T (.inr (.rows a (κ i))) = some (y i)) :
    lawWith (ro (ν R)) (each n fun i => (look (.rows a (κ i)) : Prog (Z R) (V R) (Rows R))) T = PMF.pure (y, T) := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (funext fun i => i.elim0) rfl)
  | succ n ih =>
    rw [each, lawWith_seq, look, lawWith_call, ro_some _ (h 0), PMF.pure_bind, lawWith_seq, ih (fun i => κ i.succ) (fun i => y i.succ) fun i => h i.succ,
      PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail y) rfl)

/-! ## Code that reads neither the pads of Commit nor the rows -/
def Quiet (z : Z R) : Prop := (∀ a, z ≠ .inr (.pads (.commit a))) ∧ ∀ a n, z ≠ .inr (.rows a n)
section Only
variable {α β : Type} {P : Z R → Prop}
theorem only_bind {d : Prog (Z R) (V R) α} {f : α → Prog (Z R) (V R) β} (h : Only P d) (hf : ∀ a, Only P (f a)) : Only P (d >>= f) := by
  induction d with
  | ret a => exact hf a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_map {d : Prog (Z R) (V R) α} {f : α → β} (h : Only P d) : Only P (f <$> d) := only_bind (f := fun a => pure (f a)) h fun _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog (Z R) (V R) α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_all {ι : Type} [Fintype ι] {f : ι → Prog (Z R) (V R) α} (h : ∀ i, Only P (f i)) : Only P (all f) := only_map (only_each fun _ => h _)
theorem only_ite {c : Prop} [Decidable c] {d d' : Prog (Z R) (V R) α} (h : Only P d) (h' : Only P d') : Only P (if c then d else d') := by
  split <;> assumption
theorem only_call {z : Z R} (h : P z) : Only P (call (R := V R) z) := ⟨h, fun _ => trivial⟩
end Only
theorem quiet_hash (z : Hash R) : Only Quiet (look (.hash z) : Prog (Z R) (V R) _) := only_call ⟨by simp, by simp⟩
theorem quiet_hidden (a : Name) : Only Quiet (hidden a : Prog (Z R) (V R) _) :=
  only_bind (only_call ⟨by simp, by simp⟩) fun _ => only_bind (only_call ⟨by simp, by simp⟩) fun _ => trivial
theorem quiet_secrets (l : Label p) : Only Quiet (secrets (R := R) l) := by
  cases l with
  | commit a => exact only_map (quiet_hidden a)
  | list l => trivial
  | step v => exact only_bind (only_call ⟨by simp, by simp⟩) fun _ => only_bind (only_each fun _ => quiet_hidden _) fun _ => trivial
theorem quiet_covered (J : Job R) (s j l m) : Only Quiet (covered C C' J s j l m) := by
  refine only_bind ?_ fun _ => only_bind ?_ fun _ => trivial
  · cases l with
    | commit a =>
      exact only_ite (only_map (only_bind (only_all fun _ => only_map (quiet_hash _)) fun _ => only_bind (only_all fun _ => only_map (quiet_hash _))
        fun _ => only_bind (only_all fun _ => only_map (quiet_hash _)) fun _ => trivial)) trivial
    | list l => trivial
    | step v => exact only_map (only_each fun _ => only_ite (only_map (quiet_hash _)) trivial)
  · cases l with
    | commit a => exact only_ite (only_map (only_all fun _ => quiet_hash _)) trivial
    | list l => trivial
    | step v => exact only_map (only_each fun _ => only_ite (quiet_hash _) trivial)
/-- The tables agree at quiet points, and have changed nowhere else. -/
def Moved (T₀ T₀' T T' : Tab (V R)) : Prop :=
  (∀ z, Quiet z → T' z = T z) ∧ (∀ z, ¬ Quiet z → T z = T₀ z ∧ T' z = T₀' z) ∧ ∀ z v, T₀ z = some v → T z = some v
theorem quiet_run {α : Type} {q : Prog (Z R) (V R) α} (hq : Only Quiet q) {T₀ T₀' T T' : Tab (V R)} (h : Moved T₀ T₀' T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Moved T₀ T₀' r.2 r'.2) 1 0 (lawWith (ro (ν R)) q T) (lawWith (ro (ν R)) q T') := by
  induction q generalizing T T' with
  | ret a => exact Coupled.pure ⟨rfl, h⟩
  | draw l k ih => exact MoulinCores.coupled_binds l fun b hb => ih b (hq b hb) h
  | ask z k ih =>
    refine coupled_seq (Rel := fun r r' => r.1 = r'.1 ∧ Moved T₀ T₀' r.2 r'.2) ?_ ?_
    · rw [ro_eq, ro_eq, h.1 z hq.1]
      refine coupled_maps _ fun v hv => ⟨rfl, fun y hy => ?_, fun y hy => ?_, fun y w e => ?_⟩
      · by_cases e : y = z
        · subst e; simp
        · dsimp only; rw [update_of_ne e, update_of_ne e, h.1 y hy]
      · have e : y ≠ z := fun e => hy (e ▸ hq.1)
        dsimp only; rw [update_of_ne e, update_of_ne e]; exact h.2.1 y hy
      · by_cases a : y = z
        · subst a
          rw [h.2.2 y w e] at hv
          simpa using hv
        · dsimp only; rw [update_of_ne a, h.2.2 y w e]
    · rintro ⟨v, U⟩ ⟨_, U'⟩ ⟨rfl, k'⟩
      exact ih v (hq.2 v) k'

/-! ## The change of variables -/
variable (C C')
/-- The terms of rows of a member of the panel, under its pads. -/
def raw (J : Job R) (s : Secrets R) (a : Name) (ω : Sym2 p.Party → (Label.commit a).Msg R) (j : p.Party) : Rows R :=
  (term C' J.setting J.values (J.noise j) s j (.commit a) (R.panel a) + ∑ i ∈ (R.panel a \ C).erase j, signed j i (ω s(j, i))).2.2
/-- The pads agree off the rows, and the values drawn ahead are the terms of rows. -/
def Tied (J : Job R) (s : Secrets R) (a : Name) (ω ω' : Sym2 p.Party → (Label.commit a).Msg R) (y : p.Party → Rows R) : Prop :=
  (∀ e, (ω e).1 = (ω' e).1 ∧ (ω e).2.1 = (ω' e).2.1) ∧ ∀ j ∈ R.panel a \ C, ¬ Apart C' (R.garblers a) j → y j = raw C C' J s a ω j
variable {C C'}
theorem apart_unique {S : Finset p.Party} {g g' : p.Party} (h : Apart C' S g) (h' : Apart C' S g') : g = g' := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
theorem exists_apart {ε : ℝ} (hR : R.Ok ε) (hf : #C' = p.f) (a : Name) : ∃ g, Apart C' (R.garblers a) g := by
  have ne : (R.garblers a \ C').Nonempty := by
    have := (hR.roles a).1; have := le_card_sdiff C' (R.garblers a)
    exact card_pos.1 (by omega)
  exact ⟨_, min'_mem _ ne, fun l hl => min'_le _ l hl⟩
theorem tied_out {ε : ℝ} (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) {J : Job R} {s a ω ω' y} (bits : J.Bits)
    (h : Tied C C' J s a ω ω' y) {j : p.Party} (hj : j ∉ C) : plain C C' J s j (.commit a) ω =
      Label.gather j (.commit a) fun _ => ((plain C C' J s j (.commit a) ω').1, (plain C C' J s j (.commit a) ω').2.1,
        if Apart C' (R.garblers a) j then (J.total C C' s (.commit a) -
          ∑ i ∈ R.panel a ∩ C, term C' J.setting {} 0 s i (.commit a) (R.panel a) : (Label.commit a).Msg R).2.2 - ∑ i ∈ (R.panel a \ C).erase j, y i
        else y j) := by
  have one (i : p.Party) : (signed j i (ω s(j, i))).1 = (signed j i (ω' s(j, i))).1 ∧ (signed j i (ω s(j, i))).2.1 = (signed j i (ω' s(j, i))).2.1 := by
    unfold signed; split_ifs <;> simp [h.1]
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun t => funext fun l => ?_)) <;> simp only [plain, Label.gather] <;>
    refine ite_congr rfl (fun c => ?_) fun _ => rfl
  · simp only [if_pos c, Prod.fst_add, Prod.fst_sum, (one _).1]
  · simp only [if_pos c, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, (one _).2]
  · have mem : j ∈ R.panel a \ C := mem_sdiff.2 ⟨c.1, hj⟩
    show raw C C' J s a ω j t l = _
    split_ifs with ap
    · have rest : ∑ i ∈ (R.panel a \ C).erase j, y i = ∑ i ∈ (R.panel a \ C).erase j, raw C C' J s a ω i :=
        sum_congr rfl fun i hi => h.2 i (mem_of_mem_erase hi) fun k => ne_of_mem_erase hi (apart_unique k ap)
      have all : ∑ i ∈ R.panel a \ C, raw C C' J s a ω i =
          (∑ i ∈ R.panel a \ C, term C' J.setting J.values (J.noise i) s i (.commit a) (R.panel a)).2.2 := by
        simp only [raw, ← Prod.snd_sum, sum_add_distrib, Pad.sum_signed, add_zero]
      have tot := congrArg (fun m : (Label.commit a).Msg R => m.2.2 t l) (sum_terms J hp hR hC hf s (.commit a) bits (R.panel a))
      simp only [Sums.entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk, c.2, and_self, if_true, Prod.snd_add, Pi.add_apply] at tot
      rw [← add_sum_erase _ _ mem] at all
      have all' := congrFun (congrFun all t) l
      simp only [rest, Prod.snd_sub, Pi.sub_apply, Pi.add_apply] at all' ⊢
      rw [← tot, ← all']; ring
    · rw [h.2 j mem ap]
/-- The shift of the pads that moves the terms of rows by `δ`. -/
def star (C : Finset p.Party) (a : Name) (g : p.Party) (δ : p.Party → Rows R) (e : Sym2 p.Party) : (Label.commit a).Msg R :=
  ∑ j ∈ (R.panel a \ C).erase g, if e = s(j, g) then signed j g (0, 0, δ j) else 0
theorem star_off (a g δ e) : (star (R := R) C a g δ e).1 = 0 ∧ (star C a g δ e).2.1 = 0 := by
  simp only [star, Prod.fst_sum, Prod.snd_sum]
  constructor <;> refine sum_eq_zero fun j _ => ?_ <;> split_ifs <;> first | rfl | (unfold signed; split_ifs <;> simp)
theorem raw_star (J : Job R) (s a ω) {g j : p.Party} (hg : g ∈ R.panel a \ C) (hj : j ∈ (R.panel a \ C).erase g) (δ) :
    raw C C' J s a (ω + star C a g δ) j = raw C C' J s a ω j + δ j := by
  have ne := ne_of_mem_erase hj
  have e : ∑ i ∈ (R.panel a \ C).erase j, signed j i (star C a g δ s(j, i)) = (0, 0, δ j) := by
    rw [sum_eq_single_of_mem g (mem_erase.2 ⟨ne.symm, hg⟩) fun i _ k => ?_]
    · rw [star, sum_eq_single_of_mem j hj fun i _ k => if_neg fun e => k (Sym2.congr_left.1 e).symm, if_pos rfl, Pad.signed_signed]
    · rw [star, sum_eq_zero fun n _ => if_neg fun e => ?_, Pad.signed_zero]
      rcases Sym2.eq_iff.1 e with e | e
      exacts [k e.2, ne e.1]
  simp only [raw, Pi.add_apply, Pad.signed_add, sum_add_distrib, e, ← add_assoc, Prod.snd_add]
theorem first_law (J : Job R) (s a) (g : p.Party) {n : ℕ} (e : p.Party ≃ Fin n) (G : (Sym2 p.Party → (Label.commit a).Msg R) → ℝ≥0∞) :
    mean (unif (Sym2 p.Party → (Label.commit a).Msg R)) G = mean (unif (Sym2 p.Party → (Label.commit a).Msg R)) fun ω =>
      mean (unif (Fin n → Rows R)) fun y => G (ω + star C a g fun j => y (e j) - raw C C' J s a ω j) := by
  have one (ω) : mean (unif (Fin n → Rows R)) (fun y => G (ω + star C a g fun j => y (e j) - raw C C' J s a ω j)) =
      mean (unif (Fin n → Rows R)) fun y => G (ω + star C a g fun j => y (e j)) := by
    rw [← mean_unif_equiv (Equiv.addRight fun i => raw C C' J s a ω (e.symm i))]
    exact mean_congr _ fun y _ => by simp
  simp only [one]
  rw [mean_comm, ← mean_const (unif (Fin n → Rows R)) (mean _ G)]
  exact mean_congr _ fun y _ => (mean_unif_equiv (Equiv.addRight _) G).symm

theorem coupled_pair {A B D X Y : Type} {Rel : A → B × D → Prop} {Rel₂ : X → Y → Prop} {μ : PMF A} {μ' : PMF B} {κ : PMF D} {f : A → PMF X}
    {g : B → D → PMF Y} (c : Coupled Rel 1 0 μ (μ'.bind fun b => κ.map (b, ·))) (h : ∀ a b d, Rel a (b, d) → Coupled Rel₂ 1 0 (f a) (g b d)) :
    Coupled Rel₂ 1 0 (μ.bind f) (μ'.bind fun b => κ.bind (g b)) := by
  have := coupled_seq c (f := f) (g := fun x => g x.1 x.2) fun a x r => h a x.1 x.2 r
  rw [PMF.bind_bind] at this
  simp only [PMF.bind_map] at this
  exact this

/-! ## The two boards -/
variable (C C') in
/-- The pads and rows of an attempt are both undrawn, or tied. -/
def Linked (B : Board R) (T T' : Tab (V R)) (a : Name) : Prop :=
  (T (.inr (.pads (.commit a))) = none ∧ T' (.inr (.pads (.commit a))) = none ∧ ∀ n, T' (.inr (.rows a n)) = none) ∨
  ∃ J s ω ω' y, B.jobs (.commit a) = some J ∧ Has T (.commit a) s ∧ T (.inr (.pads (.commit a))) = some ω ∧
    T' (.inr (.pads (.commit a))) = some ω' ∧ (∀ n, T' (.inr (.rows a n)) = some (y n)) ∧ Tied C C' J s a ω ω' y
variable (C C') in
structure Link (B : Board R) (T : Tab (V R)) (B' : Board R) (T' : Tab (V R)) : Prop where
  same : B' = B
  sound : Sound B
  quiet : ∀ z, Quiet z → T' z = T z
  rows : ∀ a, Linked C C' B T T' a
theorem Linked.move {B B₁ : Board R} {T T' U U' : Tab (V R)} {a} (h : Linked C C' B T T' a) (jobs : ∀ J, B.jobs (.commit a) = some J → B₁.jobs (.commit a) = some J)
    (p₁ : U (.inr (.pads (.commit a))) = T (.inr (.pads (.commit a)))) (p₂ : U' (.inr (.pads (.commit a))) = T' (.inr (.pads (.commit a))))
    (p₃ : ∀ n, U' (.inr (.rows a n)) = T' (.inr (.rows a n))) (grow : ∀ z v, T z = some v → U z = some v) : Linked C C' B₁ U U' a := by
  rcases h with h | ⟨J, s, ω, ω', y, a₁, a₂, a₃, a₄, a₅, a₆⟩
  · exact .inl ⟨p₁.trans h.1, p₂.trans h.2.1, fun n => (p₃ n).trans (h.2.2 n)⟩
  · exact .inr ⟨J, s, ω, ω', y, jobs _ a₁, a₂.grow grow, p₁.trans a₃, p₂.trans a₄, fun n => (p₃ n).trans (a₅ n), a₆⟩
theorem Link.grow {B B₁ : Board R} {T T' U U' : Tab (V R)} (h : Link C C' B T B T') (k : Moved T T' U U') (sound : Sound B₁)
    (jobs : ∀ a J, B.jobs (.commit a) = some J → B₁.jobs (.commit a) = some J) : Link C C' B₁ U B₁ U' :=
  ⟨rfl, sound, k.1, fun a => (h.rows a).move (jobs a) (k.2.1 _ fun q => q.1 a rfl).1 (k.2.1 _ fun q => q.1 a rfl).2
    (fun n => (k.2.1 _ fun q => q.2 a n rfl).2) k.2.2⟩
theorem Link.moved {B : Board R} {T T' : Tab (V R)} (h : Link C C' B T B T') : Moved T T' T T' := ⟨h.quiet, fun _ _ => ⟨rfl, rfl⟩, fun _ _ e => e⟩
/-- A step that runs one piece of quiet code on both sides. -/
theorem Link.run {β γ : Type} {B B₁ : Board R} {T T' : Tab (V R)} (h : Link C C' B T B T') (sound : Sound B₁)
    (jobs : ∀ a J, B.jobs (.commit a) = some J → B₁.jobs (.commit a) = some J) {q : Prog (Z R) (V R) β} (hq : Only Quiet q) (f : β → γ) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Link C C' r.1.2 r.2 r'.1.2 r'.2) 1 0
      (lawWith (ro (ν R)) ((fun b => (f b, B₁)) <$> q) T) (lawWith (ro (ν R)) ((fun b => (f b, B₁)) <$> q) T') := by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((quiet_run hq h.moved).mono (fun _ _ e => ⟨congrArg f e.1, h.grow e.2 sound jobs⟩) le_rfl le_rfl)

theorem ahead_sim {ε : ℝ} (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) :
    MoulinCores.Sim (fun u u' => Link C C' u.1 u.2 u'.1 u'.2) (under (ro (ν R)) (host (realBoard C C'))) (under (ro (ν R)) (host (aheadBoard C C'))) := by
  rintro x ⟨B, T⟩ ⟨B', T'⟩ h
  obtain rfl : B' = B := h.same
  refine Coupled.map ?_
  dsimp only at h ⊢
  have broke : Link C C' { B' with broken := True } T { B' with broken := True } T' := ⟨rfl, h.sound, h.quiet, h.rows⟩
  rcases x with _ | z | z | ⟨j, l, J⟩ | ⟨j, a, k⟩
  · exact Coupled.pure ⟨rfl, h⟩
  · exact h.run h.sound (fun _ _ e => e) (only_call (z := .inl z) ⟨by simp, by simp⟩) id
  · simp only [host, inner, realBoard, aheadBoard, board]
    split_ifs
    · rcases B'.set z with _ | v
      · exact h.run h.sound (fun _ _ e => e) (quiet_hash z) id
      · exact Coupled.pure ⟨rfl, h⟩
    · exact Coupled.pure ⟨rfl, broke⟩
  · simp only [host, inner, realBoard, aheadBoard, board]
    split_ifs with ok
    swap
    · exact Coupled.pure ⟨rfl, broke⟩
    replace ok := ok.1
    obtain ⟨-, ready, sound⟩ := h.sound.facts ok
    have jobs (M : Notes R) (a I) (e : B'.jobs (.commit a) = some I) : (B'.note C M j l J).jobs (.commit a) = some I := by
      rw [note_jobs]
      by_cases k : Label.commit a = l
      · subst k
        rcases ok.2.2.1 with z | z <;> rw [z] at e
        · cases e
        · rw [update_self, e]
      · rw [update_of_ne k, e]
    simp only [send_eq, Functor.map_map]
    by_cases kind : ∃ a, l = .commit a
    swap
    · have e (s m) : early C C' J s j l m = covered C C' J s j l m := by
        cases l with
        | commit a => exact (kind ⟨a, rfl⟩).elim
        | _ => rfl
      simp only [e]
      exact h.run (sound _) (jobs _) (only_bind (quiet_secrets l) fun s => only_bind
        (only_call ⟨fun a k => kind ⟨a, by simpa using k⟩, by simp⟩) fun _ => quiet_covered ..) id
    obtain ⟨a, rfl⟩ := kind
    simp only [map_bind]
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (coupled_and (quiet_run (quiet_secrets _) h.moved) (has_secrets (.commit a) T')) ?_
    rintro ⟨s, U⟩ ⟨_, U'⟩ ⟨⟨rfl, k⟩, has⟩
    dsimp only at k has ⊢
    replace h := h.grow k h.sound fun _ _ e => e
    replace has : Has U (.commit a) s := ⟨has.1, fun i => ⟨(h.quiet _ ⟨by simp, by simp⟩).symm.trans (has.2 i).1,
      (h.quiet _ ⟨by simp, by simp⟩).symm.trans (has.2 i).2⟩⟩
    simp only [early, ahead, all, look, map_bind, bind_assoc, pure_bind, bind_map_left]
    rcases h.rows a with fresh | ⟨J', s', ω, ω', y, a₁, a₂, a₃, a₄, a₅, a₆⟩
    · obtain ⟨g, hg⟩ := exists_apart hR hf a
      have hg' : g ∈ R.panel a \ C := mem_sdiff.2 ⟨(hR.roles a).2.1 (mem_sdiff.1 hg.1).1, fun k => (mem_sdiff.1 hg.1).2 (hC k)⟩
      let e := Fintype.equivFin p.Party
      rw [lawWith_seq, lawWith_seq, lawWith_call, lawWith_call, ro_eq, ro_eq, fresh.1, fresh.2.1, Option.elim_none, law_pads, PMF.bind_map, PMF.bind_map]
      have step (ω' : Sym2 p.Party → (Label.commit a).Msg R) := fresh_rows a (κ := fun n => e.symm n) e.symm.injective
        (update U' (.inr (.pads (.commit a))) (some ω')) fun n => by rw [update_of_ne (by simp)]; exact fresh.2.2 _
      simp only [look] at step
      simp only [Function.comp_def, lawWith_seq, e] at step ⊢
      simp only [step, PMF.bind_map]
      have pair := coupled_of_law (μ := unif (Sym2 p.Party → (Label.commit a).Msg R))
        (μ' := (unif (Sym2 p.Party → (Label.commit a).Msg R)).bind fun ω => (unif (Fin (Fintype.card p.Party) → Rows R)).map (ω, ·))
        id (fun x => x.1 + star C a g fun j => x.2 (e j) - raw C C' J s a x.1 j) fun G => by
          rw [mean_bind]; simp only [mean_map]; exact first_law J s a g e G
      refine coupled_pair pair ?_
      rintro ω ω' y (rfl : ω = _)
      have tied : Tied C C' J s a (ω' + star C a g fun j => y (e j) - raw C C' J s a ω' j) ω' fun n => y (e n) :=
        ⟨fun x => by simp [star_off], fun i hi k => by rw [raw_star J s a ω' hg' (mem_erase.2 ⟨fun q : i = g => k (q ▸ hg), hi⟩)]; simp⟩
      dsimp only [Function.comp]
      rw [tied_out hp hR hC hf ready tied ok.1]
      refine Link.run (B := B'.note C _ j (.commit a) J) ⟨rfl, sound _, fun z q => ?_, fun b => ?_⟩ (sound _) (fun _ _ e => e) (quiet_covered ..) id
      · rw [putRows_other _ _ _ _ fun _ => q.2 _ _, update_of_ne (q.1 a), update_of_ne (q.1 a), h.quiet z q]
      · have grow (z v) (q : U z = some v) : update U (.inr (.pads (.commit a))) (some (ω' + star C a g fun j => y (e j) - raw C C' J s a ω' j)) z = some v := by
          have ne : z ≠ .inr (.pads (.commit a)) := fun k => by subst k; rw [fresh.1] at q; cases q
          rw [update_of_ne ne, q]
        by_cases k : b = a
        · subst k
          refine .inr ⟨J, s, _, ω', _, by rw [note_jobs, update_self], has.grow grow, update_self .., ?_, fun n => ?_, tied⟩
          · rw [putRows_other _ _ _ _ (by simp), update_self]
          · have := putRows_cell b (κ := fun n => e.symm n) e.symm.injective y (update U' (.inr (.pads (.commit b))) (some ω')) (e n)
            rwa [e.symm_apply_apply] at this
        · refine (h.rows b).move (jobs _ b) (update_of_ne (by simp [k]) ..) ?_ (fun n => ?_) grow
          · rw [putRows_other _ _ _ _ (by simp), update_of_ne (by simp [k])]
          · rw [putRows_other _ _ _ _ (by simp [k]), update_of_ne (by simp)]
    · obtain rfl : J' = J := by
        rcases ok.2.2.1 with z | z <;> rw [z] at a₁
        · cases a₁
        · exact (Option.some.inj a₁).symm
      obtain rfl := a₂.unique has
      have step := known_rows a (fun n => (Fintype.equivFin p.Party).symm n) (fun n => y _) U' fun n => a₅ _
      simp only [look] at step
      rw [lawWith_seq, lawWith_seq, lawWith_call, lawWith_call, ro_some _ a₃, ro_some _ a₄, PMF.pure_bind, PMF.pure_bind, lawWith_seq, step, PMF.pure_bind]
      simp only [Equiv.symm_apply_apply]
      rw [tied_out hp hR hC hf ready a₆ ok.1]
      exact h.run (sound _) (jobs _) (quiet_covered ..) id
  · simp only [host, inner, realBoard, aheadBoard, board]
    split_ifs
    · exact h.run h.sound (fun _ _ e => e) (quiet_hidden a) _
    · exact Coupled.pure ⟨rfl, broke⟩

end MoulinTables.Two.Wire.Pads
