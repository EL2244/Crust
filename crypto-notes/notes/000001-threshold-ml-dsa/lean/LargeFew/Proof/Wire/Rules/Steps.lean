import LargeFew.Proof.Wire.Rules.Wp
import LargeFew.Proof.Use.Once

/-! # What one step of the book gives, beside the true vault -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Fit)
open LargeTables (Long statistic index)
open OutsideTables (After Runs)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {gate : Prop} {e : Word}
  {B B' : Book p} {V V' : Vault p} {α : Type}
attribute [local irreducible] pick

variable (g C Cs Q key) in
/-- The step can end in this reply, book and vault. -/
def Ran (gate : Prop) (x : Call p) (e : Word) (B : Book p) (V : Vault p) (r : x.Reply) (B' : Book p) (V' : Vault p) : Prop :=
  ((r, B'), V') ∈ (lawWith (whole g key e) (B.step C Cs Q gate x) V).support
theorem Wp.step {ρ : Type} {L : Rules _ _ ρ} {x : Call p} {s : State R} {Φ} {D : ρ}
    (h : ∀ r B' V', Ran g C Cs Q key gate x e s.book s.vault r B' V' → Φ (r, { s with book := B', vault := V' }) D) : Wp L Φ (s.step g C Cs Q key gate x e) D := by
  intro b m
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact h _ _ _ hu
/-- The true vault as a host of claims. -/
def really (g : Bytes → Out) (key : Key) (e : Word) : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) (Vault p) :=
  fun x V Φ => ∀ r ∈ (whole g key e x V).support, Φ r.1 r.2
theorem really_mono : (really (p := p) g key e).Mono := fun _ _ _ _ h a r m => h _ _ (a r m)
theorem support_of_runs {Φ} {c : Code p α} (h : Runs (really g key e) Φ c V) : ∀ r ∈ (lawWith (whole g key e) c V).support, Φ r.1 r.2 := by
  induction c generalizing V with
  | ret a => intro r m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact h
  | draw q k ih => intro r m; obtain ⟨b, -, y⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) r y
  | ask x k ih => intro r m; obtain ⟨b, u, y⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b.1 (h b u) r y
theorem runs_of_leaves {Φ} {c : Code p α} (h : Leaves Φ c) : Runs (really g key e) (fun a _ => Φ a) c V := by
  induction c generalizing V with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r _ => ih r.1 (h r.1)
theorem really_hash (x) (V : Vault p) (Φ : Out → Vault p → Prop) (h : ∀ r, True → Φ r V) : really g key e (.inl x) V Φ := fun r m => by
  rw [(PMF.mem_support_pure_iff ..).1 m]; exact h _ trivial
/-- The values of items that are made, and the noise of names that are committed, stay. -/
structure Kept (B : Book p) (V V' : Vault p) : Prop where
  (nonces : ∀ a, .attempt a ∈ B.made → V'.nonces a = V.nonces a) (kits : ∀ κ, .kit κ ∈ B.made → V'.kits κ = V.kits κ)
  noise : ∀ x a, (x, a) ∈ B.committed → V'.noise x a = V.noise x a
theorem Kept.rfl : Kept B V V := ⟨fun _ _ => .refl _, fun _ _ => .refl _, fun _ _ _ => .refl _⟩
/-- The noise is zero at corrupt makers, and its first part outside R₁. -/
def Quietly (C : Finset p.Helper) (x : p.Req) (a : Name) (y : Fin p.T₂ → Pair) : Prop := ∀ t, (p.maker x a t ∈ C → y t = 0) ∧ (p.T₁ ≤ t.val → (y t).1 = 0)
theorem each_mem {n : ℕ} {f : Fin n → PMF α} {y} (h : y ∈ (each n f).support) (i) : y i ∈ (f i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, u, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, w, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    rw [(PMF.mem_support_pure_iff ..).1 h]
    exact Fin.cases u (ih w) i
theorem really_commit {x a} {split : LargeTables.Split p.makers} {Φ : Vec 6 Fq → Vault p → Prop}
    (h : ∀ y, Quietly C x a y → Φ (image key.1.2 (∑ t, y t)) { V with noise := update V.noise x (update (V.noise x) a y) }) :
    really g key e (.inr (.commit x a (corrupt C x a) split)) V Φ := fun r m => by
  obtain ⟨y, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [(PMF.mem_support_pure_iff ..).1 m]
  refine h y fun t => ?_
  have := each_mem u t
  by_cases c : p.maker x a t ∈ C
  · rw [if_pos (by simpa [corrupt] using c)] at this
    rw [(PMF.mem_support_pure_iff ..).1 this]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · refine ⟨fun z => (c z).elim, fun lt => funext fun i => ?_⟩
    rw [if_neg (by simpa [corrupt] using c)] at this
    obtain ⟨y₁, u₁, this⟩ := (PMF.mem_support_bind_iff ..).1 this
    obtain ⟨y₂, -, this⟩ := (PMF.mem_support_bind_iff ..).1 this
    rw [(PMF.mem_support_pure_iff ..).1 this]
    have := each_mem u₁ i
    rw [if_neg (by simpa using lt)] at this
    exact (PMF.mem_support_pure_iff ..).1 this
theorem really_plus {s l i} {Φ : MoulinTables.Plus → Vault p → Prop} (h : ∀ y T, Φ y { V with shifts := T }) : really g key e (.inr (.plus s l i)) V Φ := fun r m => by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h _ _
theorem picks_kept (k l s) (is : List ℕ) : Runs (really g key e) (fun _ V' => Kept B V V') (is.mapM (pick k l s)) V :=
  (runs_mapM really_mono _ (fun _ _ V' => Kept B V V') (fun _ _ _ _ h => pick_runs really_mono (fun _ _ => True) really_hash
    (really_plus fun _ _ _ _ _ _ _ _ _ => ⟨h.nonces, h.kits, h.noise⟩)) is [] V .rfl)

/-- The moves of calls that no board follows. -/
inductive Soft (x : Call p) (B : Book p) : Book p → Prop
  | same : Soft x B B
  | key {k} : B.key = none → Soft x B { B with key := k, keyed := True }
  | made {y} : (∀ κ, y = .kit κ → x = .kit κ) → Soft x B { B with made := insert y B.made }
  | batch {k b y} : Soft x B (B.filed k b y)
  | hold {a k b} : Soft x B (B.holding a k b)
  | erase {a} : Soft x B { B with stock := update B.stock a ∅ }
  | forget {j} : Soft x B (B.forgot j)
  | seeds {j n v e} : B.lists j n = some v → v.seeds = none → Soft x B (B.put j { v with seeds := some e })
  | leave {j n keep} : Soft x B (B.leave j n keep)
  | spend {j y} : Soft x B (B.setMarks j (update (B.mark j) y .spent))
  | restart {j} : Soft x B (B.restarted j)
def Softly : Call p → Prop | .respond .. | .show .. | .seeds .. => True | x => Plain x
theorem onList_soft {x j n f} (h : ∀ o B', B.lists j n = some o → f o = some B' → Soft x B B') : Soft x B (B.onList j n f).2 := by
  unfold onList
  rcases e : B.lists j n with _ | o
  · exact .same
  · rcases e' : f o with _ | B'
    · simp only [Option.elim, e']; exact .leave
    · simp only [Option.elim, e']; exact h o B' e e'
theorem soft_step {x : Call p} (hx : Softly x) : Leaves (fun o => Soft x B o.2) (B.step C Cs Q gate x) := by
  unfold Book.step
  split
  case h_2 e =>
    split
    · split_ifs; exacts [.same, fun _ => .key e]
    · exact .same
  cases x with
  | key => exact .same
  | nonce => simp only [act]; split_ifs; exacts [.same, fun _ => .made nofun]
  | kit => simp only [act]; split_ifs; exacts [.same, fun _ => .made fun _ e => by cases e; rfl]
  | plus => exact fun _ => .same
  | batch => show Soft _ _ (Prod.snd (ite ..)); split_ifs; exacts [.batch, .same]
  | hold => show Soft _ _ (Prod.snd (ite ..)); split_ifs; exacts [.hold, .same]
  | erase => exact .erase
  | close => exact .leave
  | spend => show Soft _ _ _; dsimp only; split; exacts [.leave, .leave, .spend]
  | restart => exact .restart
  | respond => exact onList_soft fun o B' _ h => by split_ifs at h; cases h; exact .same
  | «show» => exact onList_soft fun o B' _ h => by split_ifs at h; cases h; exact .leave
  | seeds => exact onList_soft fun o B' ho h => by split_ifs at h with a; cases h; exact .seeds ho a.1
  | _ => exact hx.elim

/-- Before the key shows, nothing is held. -/
def Keyed (B : Book p) : Prop := B.key = none → (∀ j, B.newest j = none ∧ ∀ n, B.lists j n = none) ∧ B.handed = ∅
theorem keyed_step {x : Call p} (h : Keyed B) : Leaves (fun o => Keyed o.2 ∧ (B.key ≠ none → o.2.key ≠ none)) (B.step C Cs Q gate x) := by
  by_cases e : B.key = none
  · unfold Book.step; rw [e]; dsimp only; split
    · split_ifs; exacts [⟨h, fun z => (z rfl).elim⟩, fun _ => ⟨fun _ => h e, fun z => (z rfl).elim⟩]
    · exact ⟨h, fun z => (z rfl).elim⟩
  · refine leaves_mono (step_next gate x B) fun r q => ?_
    have : r.2.key = B.key := by
      generalize r.2 = B' at q
      cases q with
      | quiet q => exact q.rest.2.2.2.1
      | key z => exact (e z).elim
      | _ => dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
    exact ⟨fun z => (e (this ▸ z)).elim, fun _ => this ▸ e⟩
variable (Cs) in
/-- The book after a List that is allowed. -/
def afterList (B : Book p) (j : p.Signer) (l : Listing p) (named : Seeds p) (e : Word) : Book p :=
  if (B.marked j l).Agreed Cs (base l) then (if B.barred l = none then B.completed Cs j l e named else B.voided j l e) else B.listed j l e

namespace Ran
theorem leaves {x : Call p} {r} (h : Ran g C Cs Q key gate x e B V r B' V') {P} (l : Leaves P (B.step C Cs Q gate x)) : P (r, B') :=
  support_of_runs (runs_of_leaves l) _ h
theorem next {x : Call p} {r} (h : Ran g C Cs Q key gate x e B V r B' V') : Next C Cs Q (fun y => y = x ∧ gate) B B' := h.leaves (step_next gate x B)
theorem soft {x : Call p} {r} (h : Ran g C Cs Q key gate x e B V r B' V') (hx : Softly x) : Soft x B B' := h.leaves (soft_step hx)
theorem keyed {x : Call p} {r} (h : Ran g C Cs Q key gate x e B V r B' V') (a : Keyed B) : Keyed B' ∧ (B.key ≠ none → B'.key ≠ none) := h.leaves (keyed_step a)
theorem kept {x : Call p} {r} (h : Ran g C Cs Q key gate x e B V r B' V') : Kept B V V' := by
  have same {z : Ask p} {Φ : z.Reply → Vault p → Prop} (a : ∀ r ∈ (whole g key e (.inr z) V).support, r.2 = V) (b : ∀ r, Φ r V) : really g key e (.inr z) V Φ :=
    fun r m => (a r m).symm ▸ b r.1
  have pure' {β : Type} {a : β} : ∀ r ∈ (PMF.pure (a, V)).support, r.2 = V := fun r m => by rw [(PMF.mem_support_pure_iff ..).1 m]
  refine support_of_runs (Φ := fun _ V' => Kept B V V') (Asks.call (Φ := fun _ V' => Kept B V V') really_mono ⟨fun _ _ => .rfl, fun _ _ => same pure' fun _ => .rfl,
    fun a _ new r m => ?_, fun κ _ new r m => ?_, fun x a _ _ _ _ new => really_commit fun y _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun x' a' m => ?_⟩,
    fun _ _ _ => really_plus fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => same pure' fun _ => .rfl,
    fun _ _ _ _ _ _ _ => same pure' fun _ => .rfl, fun _ _ _ _ _ _ => same pure' fun _ => .rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => (picks_kept ..).mono really_mono fun _ _ k => ⟨fun _ => k, fun _ _ _ _ => k⟩,
    fun _ _ _ _ _ _ _ => same pure' fun _ => .rfl, fun _ _ _ _ _ _ _ => same pure' fun _ => .rfl⟩) _ h
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨fun b z => update_of_ne (by rintro rfl; exact new z) .., fun _ _ => rfl, fun _ _ _ => rfl⟩
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨fun _ _ => rfl, fun b z => update_of_ne (by rintro rfl; exact new z) .., fun _ _ _ => rfl⟩
  · show update V.noise x _ x' a' = _
    by_cases u : x' = x
    · subst u; rw [update_self, update_of_ne]; rintro rfl; exact new m
    · rw [update_of_ne u]
theorem pure {x : Call p} {r o} (h : Ran g C Cs Q key gate x e B V r B' V') (a : B.step C Cs Q gate x = pure o) : r = o.1 ∧ B' = o.2 ∧ V' = V := by
  rw [Ran, a] at h; cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, rfl⟩
theorem hand {a x r} (h : Ran g C Cs Q key gate (.hand a x) e B V r B' V') :
    V' = V ∧ ((r ∧ B.key ≠ none ∧ B.Hands Q a x ∧ B' = B.handing a x) ∨ (¬ r ∧ B' = B)) := by
  rcases k : B.key with _ | k
  · obtain ⟨rfl, rfl, rfl⟩ := h.pure (by simp only [Book.step, k]; rfl); exact ⟨rfl, .inr ⟨id, rfl⟩⟩
  · obtain ⟨u, w, rfl⟩ := h.pure (by simp only [Book.step, k]; rfl)
    split_ifs at u w with c
    exacts [⟨rfl, .inl ⟨Eq.mpr u trivial, nofun, c, w⟩⟩, ⟨rfl, .inr ⟨Eq.mp u, w⟩⟩]
theorem draw {j c r} (h : Ran g C Cs Q key gate (.draw j c) e B V r B' V') :
    (r = some (B.salts j + 1) ∧ j ∉ Cs ∧ c ≤ p.most ∧ B' = B.drawn j c) ∨ (r = none ∧ B' = B) := by
  rcases k : B.key with _ | k
  · obtain ⟨rfl, rfl, rfl⟩ := h.pure (by simp only [Book.step, k]; rfl); exact .inr ⟨rfl, rfl⟩
  · obtain ⟨u, w, rfl⟩ := h.pure (by simp only [Book.step, k]; rfl)
    split_ifs at u w with c
    exacts [.inl ⟨u, c.1, c.2, w⟩, .inr ⟨u, w⟩]
theorem take {j x w r} (h : Ran g C Cs Q key gate (.take j x w) e B V r B' V') (k : B.key ≠ none) (t : B.Takes j x) :
    (gate ∧ B' = B.taken j x w) ∨ B' = B.forgot j := by
  obtain ⟨k, k'⟩ := Option.ne_none_iff_exists'.1 k
  obtain ⟨-, w, rfl⟩ := h.pure (by simp only [Book.step, k']; rfl)
  rw [if_pos t] at w; dsimp only at w
  split_ifs at w with c
  exacts [.inl ⟨c, w⟩, .inr w]
theorem void {l j r} (h : Ran g C Cs Q key gate (.void l j) e B V r B' V') (k : B.key ≠ none) :
    B' = if ¬ B.Agreed Cs (base l) ∧ B.barred l = none ∧ j ∈ l.signers \ Cs then B.barring l j else B := by
  obtain ⟨k, k'⟩ := Option.ne_none_iff_exists'.1 k
  obtain ⟨-, w, rfl⟩ := h.pure (by simp only [Book.step, k']; rfl)
  rw [w]; split_ifs <;> rfl
theorem list {j n msg root pairs named r} (h : Ran g C Cs Q key gate (.list j n msg root pairs named) e B V r B' V') (k : B.key ≠ none)
    (t : B.Lists j (B.listing j n msg root pairs)) : B' = afterList Cs B j (B.listing j n msg root pairs) named e := by
  obtain ⟨k, k'⟩ := Option.ne_none_iff_exists'.1 k
  simp only [Ran, Book.step, k', act_list, if_pos t] at h
  unfold afterList
  split_ifs at h ⊢ <;> simp only [lawWith_map, vault, lawWith_call, whole, PMF.pure_map] at h <;> cases (PMF.mem_support_pure_iff ..).1 h <;> rfl
theorem respond {j n i r} (h : Ran g C Cs Q key gate (.respond j n i) e B V r B' V') (a : r) : B' = B ∧ ∃ v, B.lists j n = some v ∧ i < v.answered := by
  rcases k : B.key with _ | k
  · obtain ⟨rfl, -⟩ := h.pure (by simp only [Book.step, k]; rfl); exact a.elim
  · obtain ⟨u, w, rfl⟩ := h.pure (by simp only [Book.step, k]; rfl)
    unfold onList at u w
    rcases o : B.lists j n with _ | v <;> simp only [o, Option.elim] at u w
    · exact (Eq.mp u a).elim
    · split_ifs at u w with c
      exacts [⟨w, v, rfl, c⟩, (Eq.mp u a).elim]
theorem commit {x a split r} (h : Ran g C Cs Q key gate (.commit x a split) e B V r B' V') (k : B.key ≠ none) :
    (((∃ h, (h, x) ∈ B.handed) ∧ a ∈ x.allAttempts ∧ (x, a) ∉ B.committed) ∧ ∃ y, Quietly C x a y ∧ r = some (image key.1.2 (∑ t, y t)) ∧
      B' = { B with committed := insert (x, a) B.committed } ∧ V' = { V with noise := update V.noise x (update (V.noise x) a y) }) ∨
    (¬ ((∃ h, (h, x) ∈ B.handed) ∧ a ∈ x.allAttempts ∧ (x, a) ∉ B.committed) ∧ r = none ∧ B' = B ∧ V' = V) := by
  obtain ⟨k, k'⟩ := Option.ne_none_iff_exists'.1 k
  by_cases c : (∃ h, (h, x) ∈ B.handed) ∧ a ∈ x.allAttempts ∧ (x, a) ∉ B.committed
  · refine .inl ⟨c, support_of_runs (Φ := fun (o : Option (Vec 6 Fq) × Book p) V' => ∃ y, Quietly C x a y ∧ o.1 = some (image key.1.2 (∑ t, y t)) ∧
      o.2 = { B with committed := insert (x, a) B.committed } ∧ V' = { V with noise := update V.noise x (update (V.noise x) a y) }) ?_ _ h⟩
    simp only [Book.step, k', act, if_pos c]
    exact really_commit fun y u => ⟨y, u, rfl, by rw [← k'], rfl⟩
  · exact .inr ⟨c, h.pure (o := (none, B)) (by simp only [Book.step, k', act, if_neg c])⟩
theorem step {j n numbers count said r} (h : Ran g C Cs Q key gate (.step j n numbers count said) e B V r B' V') :
    (r ∧ gate ∧ ∃ v picks, B.Steps j n v numbers count ∧ picks.length = count ∧ B' = B.stepped j n v count ⟨numbers, picks, said⟩) ∨
    (¬ r ∧ (B' = B ∨ B' = B.close j n)) := by
  refine h.leaves (P := fun o : Prop × Book p => (o.1 ∧ gate ∧ ∃ v picks, B.Steps j n v numbers count ∧ picks.length = count ∧
    o.2 = B.stepped j n v count ⟨numbers, picks, said⟩) ∨ (¬ o.1 ∧ (o.2 = B ∨ o.2 = B.close j n))) ?_
  unfold Book.step
  split
  case h_2 => exact .inr ⟨id, .inl rfl⟩
  simp only [act]
  rcases ho : B.lists j n with _ | o
  · exact .inr ⟨id, .inl rfl⟩
  simp only [Option.elim]
  split
  case h_2 => exact .inr ⟨id, .inr rfl⟩
  case h_1 c hc =>
  split_ifs with a
  swap; · exact .inr ⟨id, .inr rfl⟩
  refine Runs.leaves (Runs.bind OutsideTables.anyReply_mono ((runs_and OutsideTables.anyReply_mono (OutsideTables.runs_any _) (picks_fit ..)).mono
    OutsideTables.anyReply_mono fun c _ ⟨_, len, _⟩ => ?_))
  split_ifs with z
  · exact .inr ⟨id, .inr rfl⟩
  · exact .inl ⟨trivial, a.1, o, _, ⟨ho, by simp [hc], a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩, by rw [← length_filterMap z] at len; simpa using len, rfl⟩
theorem number {n i π r r₀} (h : Ran g C Cs Q key gate (.number n i π) e B V r B' V') (k : B.key ≠ none) (hr : B.records n = some r₀) (t : B.Numbers Cs r₀ i π) :
    let D := statistic key.2 (V.nonces (r₀.list.at i).attempt) π.chal + (V.kits (r₀.list.at i).kit).mask
    r = some D ∧ B' = B.numbered r₀ i π D ∧ V' = V := by
  obtain ⟨k, k'⟩ := Option.ne_none_iff_exists'.1 k
  simp only [Ran, Book.step, k', act, hr, Option.elim, if_pos (show _ ∧ _ from t), lawWith_map, vault, lawWith_call, whole, Vault.answer] at h
  obtain ⟨u, m, z⟩ := (PMF.mem_support_map_iff ..).1 h
  cases (PMF.mem_support_pure_iff ..).1 m; cases z; exact ⟨rfl, rfl, rfl⟩
theorem ask {v r r₀} (h : Ran g C Cs Q key gate (.ask v) e B V r B' V') (k : B.key ≠ none) (hr : B.records v.list.coin = some r₀) :
    V' = V ∧ ((∃ y, r₀.numbers r₀.asked = some y ∧ B.Asking Cs r₀ v ∧ let x := r₀.list.at r₀.asked
      ∃ z, z = (if (V.kits x.kit).Passes (index y.2) then some (modq (∑ t, V.noise r₀.list.coin.1 x.attempt t).1 + modq (scale y.1.chal key.2.1)) else none) ∧
        r = some z ∧ B' = B.asked r₀ z.isSome) ∨ (¬ (r₀.numbers r₀.asked ≠ none ∧ B.Asking Cs r₀ v) ∧ r = none ∧ B' = B)) := by
  obtain ⟨k, k'⟩ := Option.ne_none_iff_exists'.1 k
  rcases hy : r₀.numbers r₀.asked with _ | y
  · obtain ⟨a, b, c⟩ := h.pure (o := (none, B)) (by simp only [Book.step, k', act, hr, hy, Option.elim])
    exact ⟨c, .inr ⟨fun u => u.1 rfl, a, b⟩⟩
  by_cases t : B.Asking Cs r₀ v
  · simp only [Ran, Book.step, k', act, hr, hy, Option.elim, if_pos (show _ ∧ _ from t), lawWith_map, vault, lawWith_call, whole, Vault.answer] at h
    obtain ⟨u, m, z⟩ := (PMF.mem_support_map_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 m; cases z
    refine ⟨rfl, .inl ⟨y, rfl, t, _, rfl, rfl, ?_⟩⟩
    split_ifs <;> rfl
  · obtain ⟨a, b, c⟩ := h.pure (o := (none, B)) (by simp only [Book.step, k', act, hr, hy, Option.elim, if_neg (show ¬ (_ ∧ _) from t)])
    exact ⟨c, .inr ⟨fun u => t u.2, a, b⟩⟩
end Ran

end LargeFew.Wire
