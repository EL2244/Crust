import Gyre.Party.Statement.Linked
import Gyre.Party.Proof.SeedAll
import Gyre.Party.Proof.SeedTools
import Gyre.Party.Proof.SeedTie
import Gyre.Party.Bridge.Proof.Top
import Gyre.Party.Bridge.Proof.Couple
/-! # Derived link seeds are drawn ones -/
noncomputable section
namespace Gyre.Party.Linked
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Seeds
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {g : Table} {M : Machine} {ids : Fin p.N → Seed} {α : Type}

abbrev plainHost (κ : Fixed) (g : Table) (M : Machine) (ids links : Fin p.N → Seed) (x : Move) (s : State M) :=
  Env.closed.law (Party.answer p κ g M ids links x s)
/-- A move keeps the linked parties, links the party of a link, and sets a record only when all honest parties have linked. -/
theorem after {links x s r} (h : r ∈ (plainHost κ g M ids links x s).support) : s.linked ⊆ r.2.linked ∧
    (∀ i ∈ r.2.linked, i ∈ s.linked ∨ ∃ u, x = .link i u ∧ u.length < 2 ^ 62) ∧
    (∀ i u, x = .link i u → Honest p i → u.length < 2 ^ 62 → i ∈ r.2.linked) ∧
    (r.2.record ≠ none → s.record ≠ none ∨ ∀ i, Honest p i → i ∈ s.linked) ∧ ∀ c ∈ s.record, r.2.record = some c := by
  have same {y : State M} (a : y.linked = s.linked) (b : y.record = s.record) (c : ∀ i u, x ≠ .link i u) : s.linked ⊆ y.linked ∧
      (∀ i ∈ y.linked, i ∈ s.linked ∨ ∃ u, x = .link i u ∧ u.length < 2 ^ 62) ∧ (∀ i u, x = .link i u → Honest p i → u.length < 2 ^ 62 → i ∈ y.linked) ∧
      (y.record ≠ none → s.record ≠ none ∨ ∀ i, Honest p i → i ∈ s.linked) ∧ ∀ c ∈ s.record, y.record = some c :=
    ⟨a ▸ fun _ h => h, fun i h => .inl (a ▸ h), fun i u e => absurd e (c i u), fun h => .inl (b ▸ h), fun _ h => b.trans h⟩
  cases x <;> simp only [plainHost, Party.answer] at h
  case link i u =>
    split at h <;> rename_i c
    · rw [Env.law_map] at h; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨fun _ h => .tail _ h, fun k h => (List.mem_cons.1 h).elim (fun e => .inr ⟨u, e ▸ rfl, c.2.2⟩) .inl,
        fun _ _ e _ _ => by cases e; exact .head _, .inl, fun _ h => h⟩
    · rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h
      exact ⟨fun _ h => h, fun _ => .inl, fun _ _ e a b => by cases e; by_contra d; exact c ⟨a, d, b⟩, .inl, fun _ h => h⟩
  case record c =>
    rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h
    split <;> rename_i d
    · exact ⟨fun _ h => h, fun _ => .inl, fun _ _ e => (by cases e), fun _ => .inr fun i hi => (d.2.2.2.2.2.2 i hi).1,
        fun _ h => by rw [d.1] at h; cases h⟩
    · exact same rfl rfl (by simp)
  case hash => rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h; exact same rfl rfl (by simp)
  case join =>
    split at h
    · split at h
      · rw [Env.law_map] at h; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
        generalize M.join _ _ _ _ _ _ _ = o; cases o <;> exact same rfl rfl (by simp)
      · rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h; exact same rfl rfl (by simp)
    · rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h; exact same rfl rfl (by simp)
  case deliver n b =>
    rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h
    split; exact same rfl rfl (by simp)
    cases s.procs[n]? <;> exact same rfl rfl (by simp)
  case approve =>
    rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h
    split; exact same rfl rfl (by simp)
    split
    · generalize s.stored _ _ = o; cases o <;> exact same rfl rfl (by simp)
    · exact same rfl rfl (by simp)
  case endorse i name _ =>
    split at h
    · rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h; exact same rfl rfl (by simp)
    cases e : s.stored i name <;> simp only [e, Option.elim] at h
    · rw [Env.law_pure] at h; cases (PMF.mem_support_pure_iff ..).1 h; exact same rfl rfl (by simp)
    · rw [Env.law_map] at h; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact same rfl rfl (by simp)
abbrev St (p : Setup) (M : Machine) := (State M × (Fin p.N → Seed)) × List Input
variable (κ g M ids) in
/-- The game with a log of the calls of the new label. -/
def host (t : Input → Seed) (w : Fin p.N → Bytes → Seed) : (x : Move ⊕ Input) → St p M → PMF (Reply x × St p M)
  | .inl x, u => (plainHost κ g M ids (linking p w u.1.1.linked u.1.2 x) x u.1.1).map fun y => (y.1, (y.2, linking p w u.1.1.linked u.1.2 x), u.2)
  | .inr x, u => .pure (t x, u.1, x :: u.2)
/-- Only the values of parties that have not linked are read. -/
theorem host_congr {t w w'} (x) (u : St p M) (h : ∀ j, j.val + 1 ∉ u.1.1.linked → w j = w' j) : host κ g M ids t w x u = host κ g M ids t w' x u := by
  rcases x with x | x
  · have : linking p w u.1.1.linked u.1.2 x = linking p w' u.1.1.linked u.1.2 x := by
      cases x <;> try rfl
      funext j; simp only [linking]; split
      · rename_i c; rw [h j (c.1 ▸ c.2.1.2)]
      · rfl
    simp only [host, this]
  · rfl
theorem host_grows {t w x} {u : St p M} {r} (h : r ∈ (host κ g M ids t w x u).support) : u.1.1.linked ⊆ r.2.1.1.linked := by
  rcases x with x | x
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact (after hy).1
  · cases (PMF.mem_support_pure_iff ..).1 h; exact fun _ h => h
theorem run_congr {t w w'} (c : Prog (Move ⊕ Input) Reply α) (u : St p M) (h : ∀ j, j.val + 1 ∉ u.1.1.linked → w j = w' j) :
    lawWith (host κ g M ids t w) c u = lawWith (host κ g M ids t w') c u :=
  lawWith_congr (Inv := fun u : St p M => ∀ j, j.val + 1 ∉ u.1.1.linked → w j = w' j) (fun x u h => host_congr x u h)
    (fun _ _ h _ hr j hj => h j fun c => hj (host_grows hr c)) c h
/-- One value of one party is uniform and independent of the values of the others. -/
def Once {Ω : Type} (μ : PMF Ω) (W : Ω → Fin p.N → Bytes → Seed) : Prop := ∀ j u, u.length < 2 ^ 62 → ∀ G : Seed → (Fin p.N → Bytes → Seed) → ℝ≥0∞,
  (∀ c w w', (∀ k ≠ j, w k = w' k) → G c w = G c w') → mean μ (fun ω => G (W ω j u) (W ω)) = mean (unif Seed) fun c => mean μ fun ω => G c (W ω)
theorem once {Ω Ω' : Type} {μ : PMF Ω} {μ' : PMF Ω'} {W W'} (h : Once (p := p) μ W) (h' : Once μ' W') (t) (c : Prog (Move ⊕ Input) Reply α)
    (F : α × St p M → ℝ≥0∞) (u : St p M) :
    mean μ (fun ω => mean (lawWith (host κ g M ids t (W ω)) c u) F) = mean μ' fun ω => mean (lawWith (host κ g M ids t (W' ω)) c u) F := by
  induction c generalizing u with
  | ret a => simp only [lawWith, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm, mean_comm μ']; exact mean_congr _ fun b _ => ih b u
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have still (w₀) (e : ∀ w, host κ g M ids t w x u = host κ g M ids t w₀ x u) : (mean μ fun ω => mean (host κ g M ids t (W ω) x u) fun r =>
        mean (lawWith (host κ g M ids t (W ω)) (k r.1) r.2) F) = mean μ' fun ω => mean (host κ g M ids t (W' ω) x u) fun r =>
        mean (lawWith (host κ g M ids t (W' ω)) (k r.1) r.2) F := by
      simp only [e]; rw [mean_comm, mean_comm μ']; exact mean_congr _ fun r _ => ih r.1 r.2
    by_cases c : ∃ (j : Fin p.N) (v : Bytes), x = .inl (.link (j.val + 1) v) ∧ j ∉ p.C ∧ v.length < 2 ^ 62
    swap
    · refine still 0 fun w => ?_
      rcases x with x | x; swap; · rfl
      have : linking p w u.1.1.linked u.1.2 x = linking p 0 u.1.1.linked u.1.2 x := by
        cases x <;> try rfl
        funext j; simp only [linking]; split
        · rename_i d; exact absurd ⟨j, _, by rw [d.1], d.2.1.1, d.2.2⟩ c
        · rfl
      simp only [host, this]
    obtain ⟨j, v, rfl, hj, c2⟩ := c
    have one (w : Fin p.N → Bytes → Seed) : host κ g M ids t w (.inl (.link (j.val + 1) v)) u =
        host κ g M ids t (fun _ _ => w j v) (.inl (.link (j.val + 1) v)) u := by
      have : linking p w u.1.1.linked u.1.2 (.link (j.val + 1) v) = linking p (fun _ _ => w j v) u.1.1.linked u.1.2 (.link (j.val + 1) v) := by
        funext l; simp only [linking]; split
        · rename_i d; rw [show l = j from Fin.ext (by omega)]
        · rfl
      simp only [host, this]
    have free (c : Seed) (w w' : Fin p.N → Bytes → Seed) (e : ∀ k ≠ j, w k = w' k) :
        (mean (host κ g M ids t (fun _ _ => c) (.inl (.link (j.val + 1) v)) u) fun r => mean (lawWith (host κ g M ids t w) (k r.1) r.2) F) =
          mean (host κ g M ids t (fun _ _ => c) (.inl (.link (j.val + 1) v)) u) fun r => mean (lawWith (host κ g M ids t w') (k r.1) r.2) F :=
      mean_congr _ fun r hr => by
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        rw [run_congr _ _ fun l hl => e l fun d => hl (by rw [d]; exact (after hy).2.2.1 _ _ rfl ⟨j, hj, rfl⟩ c2)]
    rw [mean_congr μ fun ω _ => by rw [one (W ω)], mean_congr μ' fun ω _ => by rw [one (W' ω)], h j v c2 _ free, h' j v c2 _ free]
    refine mean_congr _ fun c _ => ?_
    rw [mean_comm, mean_comm μ']; exact mean_congr _ fun r _ => ih r.1 r.2
theorem once_drawn : Once (p := p) (unif (Fin p.N → Seed)) fun L j _ => L j := fun j u _ G hG => by
  rw [mean_update j, mean_comm]
  exact mean_congr _ fun c _ => mean_congr _ fun L _ => by
    simp only [update_self]; exact hG _ _ _ fun k hk => funext fun _ => update_of_ne hk ..
def cell (κ : Fixed) (g : Table) (ids fresh : Fin p.N → Seed) (j : Fin p.N) (u : Bytes) : Bytes :=
  (identity p κ ids (j.val + 1) []).coins ++ (oracles κ g).digest 10 (identity p κ ids (j.val + 1) []).vk ++ u ++ List.ofFn (fresh j)
def Ends (v : Seed) (x : Input) : Prop := List.ofFn v <:+ x.1
def Hd (v : Fin p.N → Seed) : Set Input := {x | ∃ j, Ends (v j) x}
theorem Ends.eq {v v' x} (h : Ends v x) (h' : Ends v' x) : v = v' :=
  List.ofFn_injective ((List.suffix_of_suffix_length_le h h' (by simp)).eq_of_length (by simp))
theorem once_derived {v : Fin p.N → Seed} (inj : Injective v) : Once (p := p) (unif (Input → Seed)) fun t => seedOf p κ g ids t v := fun j u hu G hG => by
  have len : (cell κ g ids v j u).length < 2 ^ 64 := by
    have := ck_len κ g ids (j.val + 1); simp only [ck] at this; simp only [cell, List.length_append, List.length_ofFn] at this ⊢; omega
  rw [mean_update (⟨_, len⟩ : Input), mean_comm]
  refine mean_congr _ fun c _ => mean_congr _ fun t _ => ?_
  beta_reduce
  rw [show seedOf p κ g ids (update t ⟨_, len⟩ c) v j u = c from (dif_pos len).trans (update_self ..)]
  refine hG _ _ _ fun k hk => funext fun u' => ?_
  simp only [seedOf]; split
  · refine update_of_ne (fun e => hk (inj (Ends.eq (x := ⟨_, len⟩) (by rw [← e]; exact List.suffix_append _ _) (List.suffix_append _ _)))) ..
  · rfl
/-- Until a call ends in fresh bytes, the adversary reads `t` and the parties read `a`. -/
theorem split_le (v : Fin p.N → Seed) (a t : Input → Seed) (c : Prog (Move ⊕ Input) Reply α) (φ : α → State M → Prop) (s) :
    let T := (Hd v).piecewise a t
    mean (lawWith (fun x u => Env.closed.law (answer p κ g M ids T (seedOf p κ g ids T v) x u)) c s) (fun r => ind (φ r.1 r.2.1)) ≤
      mean (lawWith (host κ g M ids t (seedOf p κ g ids a v)) c (s, [])) fun r => ind (φ r.1 r.2.1.1 ∨ ∃ x ∈ r.2.2, ∃ j, Ends (v j) x) := by
  intro T
  have e : seedOf p κ g ids T v = seedOf p κ g ids a v := by
    funext j u; simp only [seedOf]; split
    · exact Set.piecewise_eq_of_mem (Hd v) _ _ ⟨j, List.suffix_append _ _⟩
    · rfl
  rw [e]
  have : Bridge.Width := ⟨false⟩
  refine le_trans (by exact le_rfl) <| mean_le_of_coupled (F := fun r => ind (φ r.1 r.2.1)) (Bridge.run_or_bad (Inv := fun s (u : St p M) => s = u.1) (Bad := fun u => ∃ x ∈ u.2, ∃ j, Ends (v j) x)
    (fun x s u hs _ => ?_) (fun x u hu r hr => ?_) c (.inl rfl)) (fun _ => ind_le_one _) fun l r h => ind_mono fun w =>
      h.elim .inr fun h => .inl (by rw [← h.1, ← h.2]; exact w)
  · subst hs
    rcases x with x | x
    · simp only [answer, host, Env.law_map]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ e => e ▸ .inr ⟨rfl, rfl⟩) le_rfl le_rfl)
    · simp only [answer, host, Env.law_pure]
      refine Coupled.pure ((Classical.em (∃ j, Ends (v j) x)).imp (fun h => ⟨x, .head _, h⟩) fun h => ⟨Set.piecewise_eq_of_notMem (Hd v) _ _ h, rfl⟩)
  · obtain ⟨y, hy, e⟩ := hu
    rcases x with x | x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨y, hy, e⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨y, .tail _ hy, e⟩
theorem log_le {t w} {c : Prog (Move ⊕ Input) Reply α} {Q} (h : c.Calls Sum.isRight Q) (u : St p M) :
    ∀ r ∈ (lawWith (host κ g M ids t w) c u).support, r.2.2.length ≤ u.2.length + Q := by
  induction c generalizing u Q with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact Nat.le_add_right ..
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) u r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have := ih y.1 (h.2 _) y.2 r hb; have h1 := h.1
    rcases x with x | x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; simp at this; omega
    · cases (PMF.mem_support_pure_iff ..).1 hy; simp at this h1; omega
/-- With drawn values, the links that are read are those of the plain game. -/
theorem drawn_le (t : Input → Seed) (L : Fin p.N → Seed) (c : Prog (Move ⊕ Input) Reply α) (φ : α → State M → Prop) :
    mean (lawWith (host κ g M ids t fun j _ => L j) c ((⟨[], none, [], [], []⟩, 0), [])) (fun r => ind (φ r.1 r.2.1.1)) ≤
      mean (lawWith (Keyed.Typed.fixedly t (plainHost κ g M ids L)) c ⟨[], none, [], [], []⟩) fun r => ind (φ r.1 r.2) := by
  refine mean_le_of_coupled (runs_rel (Inv := fun (u : St p M) s => u.1.1 = s ∧ (∀ j ∉ p.C, j.val + 1 ∈ s.linked → u.1.2 j = L j) ∧
    (s.record ≠ none → ∀ i, Honest p i → i ∈ s.linked)) (fun x u s ⟨e, h1, h2⟩ => ?_) c ⟨rfl, by simp, by simp⟩) (fun _ => ind_le_one _)
    fun l r h => ind_mono fun w => by rw [← h.1, ← h.2.1]; exact w
  subst e
  rcases x with x | x
  swap; · exact Coupled.pure ⟨rfl, rfl, h1, h2⟩
  have nth (f : Fin p.N → Seed) (j : Fin p.N) : Circuit.nth f (j.val + 1 - 1) = f j := by simp [Circuit.nth]
  have same : plainHost κ g M ids (linking p (fun j _ => L j) u.1.1.linked u.1.2 x) x u.1.1 = plainHost κ g M ids L x u.1.1 := by
    cases x <;> try rfl
    case link i v =>
      simp only [plainHost, Party.answer]; split <;> rename_i d
      · obtain ⟨j, hj, rfl⟩ := d.1
        simp only [nth, linking, hj, d.2.1, d.2.2, not_false_eq_true, and_self, if_true]
      · rfl
    case join i job =>
      simp only [plainHost, Party.answer, linking]; split
      · rename_i c₀ e; split <;> rename_i d
        · obtain ⟨j, hj, rfl⟩ := d.1
          simp only [nth, h1 j hj (h2 (by simp [e]) _ d.1)]
        · rfl
      · rfl
  simp only [host, same, Keyed.Typed.fixedly]
  intro F F' _ hF
  rw [one_mul, add_zero, mean_map]
  refine mean_mono _ fun y hy => hF _ _ ?_
  obtain ⟨a1, a2, -, a4, -⟩ := after hy
  refine ⟨rfl, rfl, fun j hj hl => ?_, fun e i hi => a1 ((a4 e).elim (h2 · i hi) (· i hi))⟩
  by_cases old : j.val + 1 ∈ u.1.1.linked
  · have : linking p (fun j _ => L j) u.1.1.linked u.1.2 x j = u.1.2 j ∨ linking p (fun j _ => L j) u.1.1.linked u.1.2 x j = L j := by
      cases x <;> simp only [linking, true_or]; split <;> simp
    exact this.elim (·.trans (h1 j hj old)) id
  · obtain ⟨v, rfl, hv⟩ := (a2 _ hl).resolve_left old
    exact if_pos ⟨rfl, ⟨hj, old⟩, hv⟩
theorem real_eq' (machine : Table → Machine) (H E NG N) (𝒜 : Adversary) : game p κ machine H E NG N 𝒜 = (mean (unif Table) fun g =>
    mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin p.N → Seed)) fun v => mean (unif (Input → Seed)) fun t =>
      mean (lawWith (fun x u => Env.closed.law (answer p κ g (machine g) ids t (seedOf p κ g ids t v) x u)) (𝒜 (keysOf κ ids))
        (⟨[], none, [], [], []⟩, 0)) fun r => ind (Wins (p := p) H E NG N r.1 r.2.1)).toReal := by
  unfold game Env.Pr; rw [← mean_ind_true]
  simp only [Env.law_sample_seq, closed_bind, closed_serve, mean_bind]
  refine congrArg _ (mean_congr _ fun g _ => mean_congr _ fun ids _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ =>
    mean_congr _ fun ⟨⟨name, m, σ⟩, s, _⟩ _ => ?_)
  unfold Wins; dsimp only
  cases s.disk.find? fun x => ((machine g).sharing x.2).name = name with
  | none => simp [Env.law_pure]
  | some h =>
    obtain ⟨P, e⟩ := accepts_pure H (.of (((machine g).sharing h.2).rho, E ((machine g).sharing h.2).rho) ((machine g).sharing h.2).t) m σ
    simp only [e, pure_bind, Option.mem_def, Option.some.injEq, exists_eq_left', pure_true, closed_bind]
    simp only [Env.law_pure, PMF.pure_bind, mean_pure]
theorem guess_le (l : List Input) (Q : ℕ) (h : l.length ≤ Q) :
    mean (unif (Fin p.N → Seed)) (fun v => ind (∃ x ∈ l, ∃ j, Ends (v j) x)) ≤ Q * (p.N * μ₂) := by
  refine (list_le _ _ _ (fun _ => p.N * μ₂) fun x _ => some_le _ _ fun j =>
    coord_le (i := j) fun f => by simp only [update_self]; exact one64 _ fun _ _ a b => a.eq b).trans ?_
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]; gcongr
theorem clash_le : mean (unif (Fin p.N → Seed)) (fun v => ind (¬ Injective v)) ≤ p.N ^ 2 * μ₂ :=
  (mean_ind_mono (E' := fun f => ∃ i j, i ≠ j ∧ f i = f j) _ fun f _ c => by
    simp only [Injective, not_forall] at c; obtain ⟨i, j, e, n⟩ := c; exact ⟨i, j, n, e⟩).trans (pairs_le _ _ fun i j n =>
    coord_le (i := i) fun f => by simp only [update_self, update_of_ne n.symm]; exact one64 _ fun _ _ a b => a.trans b.symm)
theorem first_le (v : Fin p.N → Seed) (c : Prog (Move ⊕ Input) Reply α) (φ : α → State M → Prop) (s) :
    (mean (unif (Input → Seed)) fun t => mean (lawWith (fun x u => Env.closed.law (answer p κ g M ids t (seedOf p κ g ids t v) x u)) c s)
      fun r => ind (φ r.1 r.2.1)) ≤ (mean (unif (Input → Seed)) fun t => mean (unif (Fin p.N → Seed)) fun L =>
      mean (lawWith (host κ g M ids t fun j _ => L j) c (s, [])) fun r => ind (φ r.1 r.2.1.1 ∨ ∃ x ∈ r.2.2, ∃ j, Ends (v j) x)) + ind (¬ Injective v) := by
  by_cases inj : Injective v
  swap; · exact (mean_le_one _ fun _ => mean_ind_le_one ..).trans ((ind_pos inj).ge.trans le_add_self)
  refine le_trans ?_ le_self_add
  refine (Links.mean_piecewise (Hd v) _).trans_le ((mean_comm ..).trans_le (mean_mono _ fun t _ => ?_))
  refine le_trans (mean_mono _ fun a _ => ?_) (once (once_derived (κ := κ) (g := g) (ids := ids) inj) once_drawn t c _ (s, [])).le
  exact split_le v a t c φ s
theorem all_le (c : Prog (Move ⊕ Input) Reply α) {Q} (hQ : c.Calls Sum.isRight Q) (φ : α → State M → Prop) :
    (mean (unif (Fin p.N → Seed)) fun v => mean (unif (Input → Seed)) fun t => mean (lawWith (fun x u => Env.closed.law
      (answer p κ g M ids t (seedOf p κ g ids t v) x u)) c (⟨[], none, [], [], []⟩, 0)) fun r => ind (φ r.1 r.2.1)) ≤
    (mean (unif (Fin p.N → Seed)) fun L => mean (lawWith (plainHost κ g M ids L) (aside (fun _ => unif Seed) c) ⟨[], none, [], [], []⟩)
      fun r => ind (φ r.1 r.2)) + (Q * (p.N * μ₂) + p.N ^ 2 * μ₂) := by
  have : Bridge.Width := ⟨false⟩
  refine (mean_mono _ fun v _ => first_le v c φ _).trans ?_
  rw [mean_add, ← add_assoc]
  refine add_le_add ?_ clash_le
  rw [mean_comm]
  refine le_trans (b := mean (unif (Input → Seed)) fun t => (mean (unif (Fin p.N → Seed)) fun L => mean (lawWith (Keyed.Typed.fixedly t
    (plainHost κ g M ids L)) c ⟨[], none, [], [], []⟩) fun r => ind (φ r.1 r.2)) + Q * (p.N * μ₂)) (mean_mono _ fun t _ => ?_) (le_of_eq ?_)
  · rw [mean_comm, ← mean_add_const]; refine mean_mono _ fun L _ => ?_
    refine le_trans ?_ (add_le_add (drawn_le t L c φ) le_rfl)
    rw [mean_comm, ← mean_add_const]; refine mean_mono _ fun r hr => ?_
    exact (mean_ind_or_le ..).trans (add_le_add (mean_const ..).le (guess_le _ _ (by simpa using log_le hQ _ r hr)))
  · rw [mean_add_const, mean_comm]
    refine congrArg (· + _) (mean_congr _ fun L _ => ?_)
    rw [Keyed.Typed.asideLazily, mean_map]
    exact Bridge.whole_lazily (V := fun _ : Input => Seed) _ c _ (fun _ => none) fun r => ind (φ r.1 r.2)
theorem derives : Derives := by
  intro p κ machine H E NG N 𝒜 Q hQ
  rw [real_eq', real_eq]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) (by positivity) ?_
  have num : ENNReal.ofReal ((p.N * Q + p.N ^ 2) / 2 ^ 512) = Q * (p.N * μ₂) + p.N ^ 2 * μ₂ := by
    rw [div_eq_mul_one_div, ENNReal.ofReal_mul (by positivity), show ENNReal.ofReal (1 / 2 ^ 512) = μ₂ by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp,
      show ((p.N : ℝ) * Q + p.N ^ 2) = ((p.N * Q + p.N ^ 2 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    generalize μ₂ = y; push_cast; ring
  rw [num, ← mean_add_const]
  refine mean_mono _ fun g _ => ?_
  rw [← mean_add_const]
  exact mean_mono _ fun ids _ => all_le _ (hQ _) (Wins (p := p) H E NG N)
end Gyre.Party.Linked
