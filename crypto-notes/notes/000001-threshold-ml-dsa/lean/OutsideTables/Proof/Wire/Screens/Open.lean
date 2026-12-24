import OutsideTables.Proof.Wire.Screens.Hosts

/-! # The sums under Open are uniform, and the screens follow from them -/
noncomputable section
namespace OutsideTables.Wire.Screens
open Common SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp)
open MoulinCores (Sim coupled_binds coupled_seq coupled_left coupled_maps)
open MoulinTables.Wire.Locks (reads_couple keeps_drawn each_leaves)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}
attribute [-instance] instDecidableEqSum

variable (R) in
abbrev Cells := Tab (Cell.Val R)
abbrev cells : (c : Cell R) → Cells R → PMF (c.Val R × Cells R) := ro (Cell.law R)
def Grows (T K : Cells R) : Prop := ∀ c y, T c = some y → K c = some y
def Agree (T T' : Cells R) : Prop := ∀ c, Free c → T c = T' c
theorem with_support {α β : Type} {Rel : α → β → Prop} {P : α → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') (h : ∀ a ∈ μ.support, P a) :
    Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun F F' h1 hF => by
  rw [mean_congr μ (g' := fun a => if P a then F a else 0) fun a ha => by rw [if_pos (h a ha)]]
  refine c _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with e
  exacts [h1 a, zero_le_one, hF a b ⟨r, e⟩, zero_le]
/-- Code on the other cells. -/
theorem free_couple {α : Type} {q : Work R α} (f : Frees q) {T T' : Cells R} (e : Agree T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Agree r.2 r'.2 ∧ (∀ c, ¬ Free c → r.2 c = T c ∧ r'.2 c = T' c) ∧ r ∈ (lawWith cells q T).support) 1 0
      (lawWith cells q T) (lawWith cells q T') :=
  (with_support (reads_couple f e) fun _ h => h).mono (fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩) le_rfl le_rfl
theorem grows {α : Type} {q : Work R α} {T K : Cells R} {a} (h : (a, K) ∈ (lawWith cells q T).support) : Grows T K := fun _ _ => keeps_drawn h
theorem lock_bound : ¬ Free (lockCell : Cell R) := fun h => h.1 rfl
theorem guard_bound (κ) : ¬ Free (guardCell κ : Cell R) := fun h => h.2 κ rfl
/-- A post that runs the same code on two boards. -/
theorem same_couple {op op' : OpenSum R} {an an' : AnswerSum R} {B : Board R} {x} (i : Inv C Cs cap B)
    (h : host C Cs cap op an x B = host C Cs cap op' an' x B ∧ Frees (host C Cs cap op an x B)) {T T' : Cells R} (e : Agree T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Agree r.2.2 r'.2.2 ∧ (∀ c, ¬ Free c → r.2.2 c = T c ∧ r'.2.2 c = T' c) ∧ Grows T r.2.2 ∧
        Inv C Cs cap r.2.1 ∧ Next B r.2.1 ∧ ∀ l, Done Cs r.2.1 l → Done Cs B l ∨ ∃ j, x = .send j l ∧ Last C Cs cap B j l) 1 0
      (under cells (host C Cs cap op an) x (B, T)) (under cells (host C Cs cap op' an') x (B, T')) := by
  unfold under
  rw [← h.1]
  refine Coupled.map ((free_couple h.2 e).mono (fun r r' k => ?_) le_rfl le_rfl)
  exact ⟨congrArg (·.1) k.1, congrArg (·.2) k.1, k.2.1, k.2.2.1, grows (a := r.1) (K := r.2) k.2.2.2, lawWith_leaves (keeps i x) T r k.2.2.2⟩

/-- The rows of a position stand in the table. -/
def RowsAt (T : Cells R) (l : Listing p) (i : ℕ) (r : Fin 3 → p.Helper → Rows R) : Prop := ∀ g, T (rowCell l i g) = some (r g)
theorem RowsAt.grow {T K : Cells R} {l i r} (h : RowsAt T l i r) (g : Grows T K) : RowsAt K l i r := fun x => g _ _ (h x)
theorem RowsAt.unique {T : Cells R} {l i r r'} (h : RowsAt T l i r) (h' : RowsAt T l i r') : r = r' :=
  funext fun g => Option.some.inj ((h g).symm.trans (h' g))
theorem rest_at {W : Desk R} {l i π v} {T : Cells R} {x} (h : x ∈ (lawWith cells (rest C W (.open l i π v) : Work R _) T).support) :
    ∃ r, RowsAt x.2 l i r ∧ x.1 = restOf C W (.open l i π v) r := by
  rw [rest_eq] at h
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h
  refine ⟨y.1, each_leaves (P := fun g a (K : Cells R) => K (rowCell l i g) = some a) (fun g K r hr => ?_) (fun _ _ _ _ m e => m _ _ e) hy, rfl⟩
  have hr : r ∈ (lawWith cells (call (rowCell l i g)) K).support := hr
  rw [lawWith_call] at hr
  exact (congrFun (mem_ro _ hr).1 _).trans (update_self ..)
theorem body_at {B : Board R} {l i π v e} {T : Cells R} {x} (h : x ∈ (lawWith cells (body C B l i π v e) T).support) :
    ∃ r, RowsAt x.2 l i r ∧ x.1.2.2.1 = restOf C B.desk (.open l i π v) r := by
  obtain ⟨_, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨_, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨z, hz, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  obtain ⟨r, a, b⟩ := rest_at hy
  exact ⟨r, a.grow (grows (a := z.1) (K := z.2) hz), b⟩
theorem read_drawn {α : Type} (z : Table R) {T : Cells R} {y} (h : T (.inl (.inr z)) = some y) (f : z.Val → Work R α) :
    lawWith cells (tab z >>= f) T = lawWith cells (f y) T := by
  refine (lawWith_call_seq (h := cells) (.inl (.inr z)) f T).trans ?_
  exact (congrArg (PMF.bind · _) (ro_some (Cell.law R) h)).trans (PMF.pure_bind _ _)
theorem read_fresh {α : Type} (κ : Name) {T : Cells R} (h : T (guardCell κ) = none) (f : Guard R → Work R α) :
    lawWith cells (tab (.guards κ) >>= f) T = (unif (Guard R)).bind fun g => lawWith cells (f g) (update T (guardCell κ) (some g)) := by
  refine (lawWith_call_seq (h := cells) (guardCell κ) f T).trans ?_
  exact (congrArg (PMF.bind · _) (ro_none (Cell.law R) h)).trans (PMF.bind_map _ _ _)
theorem Last.opened {B : Board R} (h : Inv C Cs cap B) {j l i π v e} (a : Last C Cs cap B j (.answer l i π v e)) : Done Cs B (.open l i π v) :=
  ⟨⟨j, a.1.2.1⟩, fun k hk => if c : k = j then c ▸ a.1.2.1 else (h.answered _ _ _ _ _ _ (a.2.2 (mem_erase.2 ⟨c, hk⟩))).1⟩

variable (C Cs) in
/-- The guard of a kit is not drawn before its Open is complete. From then on the factors agree, and the screens are those that the sums show. -/
def At (lock : R.L × R.K) (B : Board R) (T T' : Cells R) (κ : Name) : Prop :=
  ((∀ l i π v, Done Cs B (.open l i π v) → (l.at i).kit ≠ κ) → T (guardCell κ) = none ∧ T' (guardCell κ) = none) ∧
  ∀ l i π v, Done Cs B (.open l i π v) → (l.at i).kit = κ → ∃ (g g' : Guard R) (r : _), T (guardCell κ) = some g ∧ T' (guardCell κ) = some g' ∧
    g.1.2 = g'.1.2 ∧ g.2.2 = g'.2.2 ∧ RowsAt T l i r ∧ screens g = inner B l i π v lock - told Cs B l i π v (restOf C B.desk (.open l i π v) r)
theorem At.keep {lock : R.L × R.K} {B B' : Board R} {T T' K K' : Cells R} {κ} (h : At C Cs lock B T T' κ) (i : Inv C Cs cap B) (n : Next B B')
    (g : Grows T K) (e : K (guardCell κ) = T (guardCell κ) ∧ K' (guardCell κ) = T' (guardCell κ))
    (d : ∀ l i π v, Done Cs B' (.open l i π v) → (l.at i).kit = κ → Done Cs B (.open l i π v)) : At C Cs lock B' K K' κ := by
  refine ⟨fun a => ?_, fun l x π v a k => ?_⟩
  · rw [e.1, e.2]; exact h.1 fun l x π v b => a l x π v (n.done b)
  · have a := d _ _ _ _ a k; have s := i.done_stands a; have y := s.key i.jobs
    obtain ⟨u, u', r, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.2 l x π v a k
    exact ⟨u, u', r, e.1.trans h₁, e.2.trans h₂, h₃, h₄, h₅.grow g, by rw [n.inner y s, n.told a, n.rest y s, h₆]⟩
variable (C Cs cap) in
def Rel₁ (lock : R.L × R.K) (s t : Board R × Cells R) : Prop :=
  s.1 = t.1 ∧ Inv C Cs cap s.1 ∧ Agree s.2 t.2 ∧ s.2 lockCell = some lock ∧ ∀ κ, At C Cs lock s.1 s.2 t.2 κ

/-- A fresh guard against a uniform sum and a fresh guard. -/
theorem screens_couple (c : R.L × R.K) : Coupled (fun (g : Guard R) (y : (R.L × R.K) × Guard R) =>
    screens g = c - y.1 ∧ g.1.2 = y.2.1.2 ∧ g.2.2 = y.2.2.2) 1 0 (unif _) (unif _) := fun F F' _ hF => by
  let e : Guard R × (R.L × R.K) ≃ (R.L × R.K) × Guard R :=
    { toFun x := (c - screens x.1, (x.2.1, x.1.1.2), x.2.2, x.1.2.2), invFun y := ((((c - y.1).1, y.2.1.2), (c - y.1).2, y.2.2.2), y.2.1.1, y.2.2.1)
      left_inv x := by simp [screens], right_inv y := Prod.ext (sub_sub_cancel c y.1) rfl }
  rw [one_mul, add_zero, ← mean_unif_congr e, mean_unif_prod (α := Guard R) (β := R.L × R.K)]
  exact mean_mono _ fun g _ => le_mean _ fun a _ => hF g (e (g, a)) ⟨(sub_sub_cancel c (screens g)).symm, rfl, rfl⟩
theorem told_note {B : Board R} {j l i π v} (hj : j ∈ l.signers \ Cs) (u r : R.L × R.K) :
    told Cs (B.note j (.open l i π v) (u - ∑ k ∈ (l.signers \ Cs).erase j, B.sent (.open l i π v) k)) l i π v r = u + r := by
  refine congrArg (· + r) ?_
  rw [← add_sum_erase _ _ hj]
  simp only [Board.note, update_self]
  rw [sum_congr rfl fun k hk => update_of_ne (ne_of_mem_erase hk) _ _, sub_add_cancel]
theorem guard_ne {κ κ' : Name} (h : κ ≠ κ') : (guardCell κ : Cell R) ≠ guardCell κ' := fun e => h (by cases e; rfl)

theorem sim_open (lock : R.L × R.K) :
    Sim (Rel₁ C Cs cap lock) (under cells (host C Cs cap (op₁ C) (an₁ C))) (under cells (host C Cs cap (op₂ C) (an₂ C Cs lock))) := by
  rintro x ⟨B, T⟩ ⟨_, T'⟩ ⟨rfl, inv, ag, lk, at'⟩
  by_cases c : ∀ j l, x = .send j l → Last C Cs cap B j l → ¬ Hot l
  · refine (same_couple inv (cold c) ag).mono ?_ le_rfl le_rfl
    rintro r r' ⟨a, b, e, o, g, i, n, d⟩
    refine ⟨a, b, i, e, (o _ lock_bound).1.trans lk, fun κ => (at' κ).keep inv n g (o _ (guard_bound κ)) fun l x π v h _ => (d _ h).elim id ?_⟩
    rintro ⟨j, e, k⟩; exact absurd trivial (c j _ e k)
  push Not at c
  obtain ⟨j, l, rfl, la, ho⟩ := c
  have nx (m) := next_note la.2.1 m
  have nw {l'} {m} (h : Done Cs (B.note j l m) l') (k : l' ≠ l) : Done Cs B l' :=
    ⟨h.1.imp fun _ y => (mem_note.1 y).resolve_right fun y => k y.2, fun _ y => (mem_note.1 (h.2 y)).resolve_right fun y => k y.2⟩
  unfold under
  refine Coupled.map ?_
  dsimp only
  rw [hot la, hot la, lawWith_sample_seq, lawWith_sample_seq]
  cases l with
  | list | mask | respond => exact ho.elim
  | «open» l i π v =>
    have hm : j ∈ B.who (.mask l i π) := la.1.2.1
    have fresh := (at' (l.at i).kit).1 fun l' i' π' v' d k => la.1.2.2 v' (inv.one_open (v := v) hm d k).2.2.2.2
    simp only [total, op₁, op₂, bind_assoc, pure_bind, lawWith_seq cells (rest C B.desk _)]
    rw [PMF.bind_const, PMF.bind_comm]
    refine coupled_seq (free_couple (free_rest C B.desk (.open l i π v)) ag) ?_
    rintro ⟨y, K⟩ ⟨_, K'⟩ ⟨rfl, ag', o, hs⟩
    obtain ⟨r, ra, hy⟩ := rest_at hs
    have f₁ := (o _ (guard_bound _)).1.trans fresh.1; have f₂ := (o _ (guard_bound _)).2.trans fresh.2
    dsimp only at *
    rw [read_drawn .locks ((o _ lock_bound).1.trans lk), read_fresh _ f₁]
    simp only [read_fresh _ f₂]
    have := coupled_seq (screens_couple (inner B l i π v lock - y)) (Rel₂ := fun (a : ((R.L × R.K) × Board R) × Cells R) b =>
        a.1.1 = b.1.1 ∧ Rel₁ C Cs cap lock (a.1.2, a.2) (b.1.2, b.2))
      (f := fun g => let m := term (B.held (.open l i π v) lock g) 0 0 (.open l i π v : Label R) - y - ∑ k ∈ (l.signers \ Cs).erase j, B.sent (.open l i π v) k
        PMF.pure ((m, B.note j (.open l i π v) m), update K (guardCell (l.at i).kit) (some g)))
      (g := fun z => let m := z.1 - ∑ k ∈ (l.signers \ Cs).erase j, B.sent (.open l i π v) k
        PMF.pure ((m, B.note j (.open l i π v) m), update K' (guardCell (l.at i).kit) (some z.2))) ?_
    · rw [unif_prod (α := R.L × R.K), PMF.bind_bind] at this
      simp only [PMF.bind_map, comp_def] at this
      exact this
    rintro g ⟨u, g'⟩ ⟨s, e₁, e₂⟩
    have t : term (B.held (.open l i π v) lock g) 0 0 (.open l i π v : Label R) - y = u := by rw [term_open (inv.stands hm).2, s]; abel
    rw [t]
    have gr : Grows K (update K (guardCell (l.at i).kit) (some g)) := fun c z e => by
      rw [update_of_ne fun k => by subst k; cases f₁.symm.trans e]; exact e
    refine Coupled.pure ⟨rfl, rfl, inv.note la.1 _, fun c f => ?_, gr _ _ ((o _ lock_bound).1.trans lk), fun κ => ?_⟩
    · have := f.2 (l.at i).kit
      simp only [update_of_ne this]; exact ag' c f
    by_cases k : κ = (l.at i).kit
    · subst k
      have dn : Done Cs (B.note j (.open l i π v) (u - ∑ k ∈ (l.signers \ Cs).erase j, B.sent (.open l i π v) k)) (.open l i π v) :=
        ⟨⟨j, mem_note.2 (.inr ⟨rfl, rfl⟩)⟩, fun k hk => mem_note.2 (if c : k = j then .inr ⟨c, rfl⟩ else .inl (la.2.2 (mem_erase.2 ⟨c, hk⟩)))⟩
      refine ⟨fun a => absurd rfl (a _ _ _ _ dn), fun l' i' π' v' d k => ?_⟩
      obtain ⟨rfl, rfl, rfl, e, -⟩ := (inv.note la.1 _).one_open (v := v) ((nx _).who _ hm) d k
      cases e (mem_note.2 (.inr ⟨rfl, rfl⟩))
      dsimp only
      refine ⟨g, g', r, update_self .., update_self .., e₁, e₂, ra.grow gr, ?_⟩
      rw [told_note (l := l') la.1.1, s, hy]
      exact (sub_sub _ _ _).trans (by rw [add_comm]; rfl)
    · refine (at' κ).keep inv (nx _) (fun c z e => gr c z (grows hs c z e)) ?_ fun l' i' π' v' d k' => nw d fun e => k (by cases e; exact k'.symm)
      simp only [update_of_ne (guard_ne k)]; exact o _ (guard_bound κ)
  | answer l i π v e =>
    have dn := la.opened inv
    obtain ⟨g, g', r, h₁, h₂, h₃, h₄, h₅, h₆⟩ := (at' _).2 l i π v dn rfl
    refine coupled_binds _ fun u _ => ?_
    simp only [total, an₁, an₂, bind_assoc, pure_bind, lawWith_seq cells (body C B l i π v e)]
    refine coupled_seq (free_couple (free_body C B l i π v e) ag) ?_
    rintro ⟨y, K⟩ ⟨_, K'⟩ ⟨rfl, ag', o, hs⟩
    obtain ⟨r', ra, hy⟩ := body_at hs
    cases ra.unique (h₅.grow (grows hs))
    dsimp only at *
    rw [read_drawn .locks ((o _ lock_bound).1.trans lk), read_drawn (.guards _) ((o _ (guard_bound _)).1.trans h₁),
      read_drawn (.guards _) ((o _ (guard_bound _)).2.trans h₂), term_answer (inv.done_stands dn).2, h₆, ← hy]
    have : ∀ z, sums y.1 y.2.1 g z lock.2 = sums y.1 y.2.1 g' z lock.2 := fun z => by unfold sums; rw [h₃, h₄]
    rw [this]
    exact Coupled.pure ⟨rfl, rfl, inv.note la.1 _, ag', (o _ lock_bound).1.trans lk, fun κ =>
      (at' κ).keep inv (nx _) (grows hs) (o _ (guard_bound κ)) fun l' i' π' v' d _ => nw d nofun⟩

end OutsideTables.Wire.Screens
