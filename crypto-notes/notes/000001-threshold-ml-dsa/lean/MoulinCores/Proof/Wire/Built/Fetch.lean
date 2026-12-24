import MoulinCores.Proof.Wire.Built.Send

/-! # Built messages: the deposits that the translator keeps -/
noncomputable section
namespace MoulinCores.Wire.First.Built
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical Mid.Lift Ends
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (key : Key)
attribute [-instance] instDecidableEqSum

def Fitted (W : Desk R) : Prop := ∀ n f, W.named n = some f → ∃ g : ℕ → Named R, f = fun i => fit (g i)
def Kits : Lot → Prop | .nonce _ => False | _ => True
def kitName : Lot → Name | .pool n => (n, 0) | .kit κ => κ | .nonce ν => ν
/-- The helper may deposit for a pool or a kit, if it has not done so. -/
def Ready (W : Desk R) (j : p.Party) (y : Lot) (c : p.Crew) : Prop := j ∈ (panel c \ p.signers c) \ C ∧ W.book.key ≠ none ∧
  W.program y.batch = some (.kits, c) ∧ ∀ κ, y = .kit κ → .kit κ ∈ W.book.made
def worth (s : State R) (c : p.Crew) (j : p.Party) (y : Lot) (hid : Hidden R) : y.Msg R :=
  (products C' (panel c) (s.desk.points 0 0 (kitName y)) hid (values key s 0 0 (kitName y)) j).part y
def Cached (s : State R) (T : Tb R) (j : p.Party) (y : Lot) (d : y.Msg R) : Prop := ∃ c hid, ∃ t : p.Party → p.Party → y.Msg R,
  Ready panel C s.desk j y c ∧ s.desk.named (some y.batch) ≠ none ∧ s.desk.named none ≠ none ∧ Has T (kitName y) hid ∧
    T (.inr (.hands y)) = some t ∧ d = worth panel C' key s c j y hid + ∑ l ∈ p.signers c \ C, t j l
/-- The model's side: its state, the memory of the translator and its table. -/
structure Good (s : State R) (M : Memo R) (T : Tb R) : Prop where
  held : Held C N s.desk s.vault s.noise
  fitted : Fitted s.desk
  born : ∀ κ, .kit κ ∈ s.desk.book.made → ∃ c, s.desk.program κ.1 = some (.kits, c)
  requests : M.requests = s.desk.book.requests
  got : ∀ j y, (j, y) ∈ s.desk.deposited ↔ M.got j y ≠ none
  given : ∀ j y, (j, y) ∈ M.given → M.got j y ≠ none
  nonce : ∀ j ν, M.got j (.nonce ν) ≠ none → (j, .nonce ν) ∈ M.given
  cached : ∀ j y d, Kits y → M.got j y = some d → Cached panel C C' key s T j y d

variable {panel C C' N key} {s s' : State R} {M M' : Memo R} {T T' : Tb R} {j : p.Party} {y : Lot}
theorem deposits_iff {W : Desk R} (hy : Kits y) {c} : W.Deposits panel C j y c ↔ Ready panel C W j y c ∧ (j, y) ∉ W.deposited := by
  cases y with
  | pool n => simp only [Desk.Deposits, Ready, Lot.batch]; tauto
  | kit κ => simp only [Desk.Deposits, Ready, Lot.batch, Lot.kit.injEq, forall_eq']; tauto
  | nonce => exact hy.elim
theorem Ready.unique {W : Desk R} {c c' j'} {y' : Lot} (a : Ready panel C W j y c) (b : Ready panel C W j' y' c') (e : y.batch = y'.batch) : c = c' :=
  (Prod.mk.inj (Option.some.inj (a.2.2.1.symm.trans (e ▸ b.2.2.1)))).2
theorem program_stays {W W' : Desk R} {V V' y y'} (st : Stays W V y W' V' y') {n x} (h : W.program n = some x) : W'.program n = some x := by
  obtain ⟨r, a, b⟩ := Option.map_eq_some_iff.1 h
  exact Option.map_eq_some_iff.2 ⟨r, st.still.requests n r a, b⟩
theorem Cached.next {d} (h : Cached panel C C' key s T j y d) (hy : Kits y) (k : Held C N s.desk s.vault s.noise)
    (st : Stays s.desk s.vault s.noise s'.desk s'.vault s'.noise) (g : Grows T T') : Cached panel C C' key s' T' j y d := by
  obtain ⟨c, hid, t, r, n₁, n₀, has, e, rfl⟩ := h
  refine ⟨c, hid, t, ⟨r.1, by rw [st.grows.key r.2.1 (k.kept.keyed r.2.1)]; exact r.2.1, program_stays st r.2.2.1,
    fun κ e => st.grows.made (r.2.2.2 κ e)⟩, by rwa [st.named _ n₁], by rwa [st.named _ n₀], has.grow g, g _ _ e, ?_⟩
  congr 1
  cases y with
  | pool n =>
    simp only [worth, products, Products.part, Rings.Outputs.zip, Desk.points, kitName, values, Wire.values, st.at' n₀,
      st.at' (k := some n) n₁]
  | kit κ =>
    simp only [worth, products, Products.part, Rings.Outputs.zip, Desk.points, kitName, values, Wire.values, st.at' (k := some κ.1) n₁,
      st.still.kits κ (r.2.2.2 κ rfl)]
    rfl
  | nonce => exact hy.elim
theorem name_settled {W : Desk R} {n : ℕ} (n₁ : W.named (some n) ≠ none) (n₀ : W.named none ≠ none) (named) :
    (W.name none named).name n named = W := by
  obtain ⟨a, ea⟩ := Option.ne_none_iff_exists'.1 n₀
  obtain ⟨b, eb⟩ := Option.ne_none_iff_exists'.1 n₁
  have e : W.name none named = W := by simp only [Desk.name, ea, Option.getD_some]; rw [← ea, update_eq_self]
  rw [e]; simp only [Desk.name, eb, Option.getD_some]; rw [← eb, update_eq_self]
theorem Fitted.name {W : Desk R} (h : Fitted W) (n) (g : ℕ → Named R) : Fitted (W.name n fun i => fit (g i)) := fun k f e => by
  by_cases x : k = n
  · subst x
    simp only [Desk.name, update_self, Option.some.injEq] at e
    rcases z : W.named k with _ | f'
    · exact ⟨g, by rw [← e, z]; rfl⟩
    · exact h k f (by rw [z, ← e, z]; rfl)
  · exact h k f ((update_of_ne x ..).symm.trans e)
theorem gave_stays {W : Desk R} {V u} (k : Held C N W V u) (j y named) : Held C N (gave W j y named) V u ∧ Stays W V u (gave W j y named) V u := by
  have hn (n) (e : W.named n ≠ none) : (gave W j y named).named n = W.named n := names_stay W named _ n e
  have hb (n) (e : (base W).named n ≠ none) : (base (gave W j y named)).named n = (base W).named n :=
    congrArg (Option.map _) (hn n fun x => e (by simp [base, x]))
  exact ⟨⟨{ k.kept with named := fun j n e => by rw [hb _ (k.kept.named j n e).1, hb _ (k.kept.named j n e).2]; exact k.kept.named j n e },
    k.once, k.pooled, k.crews⟩, ⟨fun _ _ e => e, hb, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩, hn,
    fun _ _ => rfl, .refl⟩

/-- What a fetch leaves. -/
structure Fetched (named : ℕ → Named R) (j : p.Party) (y : Lot) (s : State R) (M : Memo R) (s' : State R) (M' : Memo R) : Prop where
  memo : M' = { M with got := M'.got }
  old : ∀ j y d, M.got j y = some d → M'.got j y = some d
  ready : (∃ c, Ready panel C s.desk j y c) ↔ M'.got j y ≠ none
  yes : (∃ c, Ready panel C s.desk j y c) →
    s' = { s with desk := { (s.desk.name none named).name y.batch named with deposited := s'.desk.deposited } }
  no : (¬ ∃ c, Ready panel C s.desk j y c) → s' = s ∧ M' = M
theorem fetch_run (G : Good panel C C' N key s M T) (hy : Kits y) {named : ℕ → Named R}
    (hn : (∃ g : ℕ → Named R, named = fun i => fit (g i)) ∨ s.desk.named (some y.batch) ≠ none ∧ s.desk.named none ≠ none)
    {t : p.Party → p.Party → y.Msg R} (e : T (.inr (.hands y)) = some t) {hid} (has : Has T (kitName y) hid) :
    ∃ s' M', law ((fetch j y named M).serve (gameHost panel C C' N key) s) T = .pure ((M', s'), T) ∧ Good panel C C' N key s' M' T ∧
      Fetched (panel := panel) (C := C) named j y s M s' M' := by
  rcases hg : M.got j y with _ | d
  swap
  · obtain ⟨c, -, -, r, n₁, n₀, -⟩ := G.cached j y d hy hg
    refine ⟨s, M, by rw [fetch, if_neg (by simp [hg])]; rfl, G, rfl, fun _ _ _ e => e, by simp [hg]; exact ⟨c, r⟩, fun _ => ?_, fun h => ⟨rfl, rfl⟩⟩
    rw [name_settled n₁ n₀]
  have nd : (j, y) ∉ s.desk.deposited := fun h => (G.got j y).1 h hg
  rw [fetch, if_pos hg]
  simp only [pass, serve_map, serve_call, gameHost, law, lawWith_map, First.move]
  by_cases h : ∃ c, s.desk.Deposits panel C j y c
  swap
  · have same : ({ M with got := update M.got j (update (M.got j) y none) } : Memo R) = M := by rw [← hg, update_eq_self, update_eq_self]
    have nr : ¬ ∃ c, Ready panel C s.desk j y c := fun ⟨c, r⟩ => h ⟨c, (deposits_iff hy).2 ⟨r, nd⟩⟩
    rw [dif_neg h, lawWith_pure, PMF.pure_map, same]
    exact ⟨s, M, rfl, G, rfl, fun _ _ _ e => e, by simp [hg, nr], fun x => (nr x).elim, fun _ => ⟨rfl, rfl⟩⟩
  have r := ((deposits_iff hy).1 h.choose_spec).1
  let s₁ : State R := { s with desk := gave s.desk j y named }
  let d := worth panel C' key s₁ h.choose j y hid + ∑ l ∈ p.signers h.choose \ C, t j l
  obtain ⟨k', st⟩ := gave_stays G.held j y named
  have n₀ : s₁.desk.named none ≠ none := by simp [s₁, gave, Desk.name]
  have n₁ : s₁.desk.named (some y.batch) ≠ none := by simp [s₁, gave, Desk.name]
  refine ⟨s₁, { M with got := update M.got j (update (M.got j) y (some d)) }, ?_,
    ⟨k', ?_, G.born, G.requests, fun j' y' => ?_, fun j' y' x => ?_, fun j' ν x => ?_, fun j' y' d' hy' x => ?_⟩,
    rfl, fun j' y' d' x => ?_, by simp; exact ⟨_, r⟩, fun _ => rfl, fun x => (x ⟨_, r⟩).elim⟩
  · rw [dif_pos h]
    cases y with
    | pool n => exact (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (give_drawn e has)))).trans (by simp only [PMF.pure_map]; rfl)
    | kit κ => exact (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (give_drawn e has)))).trans (by simp only [PMF.pure_map]; rfl)
    | nonce => exact hy.elim
  · rcases hn with ⟨g, rfl⟩ | ⟨a, b⟩
    · exact (G.fitted.name none g).name _ g
    · intro n f x; refine G.fitted n f ?_; rw [← x]; simp only [s₁, gave, name_settled a b]
  all_goals dsimp only at *
  · show (j', y') ∈ insert (j, y) s.desk.deposited ↔ _
    by_cases x : (j', y') = (j, y)
    · cases x; simp
    · rw [Set.mem_insert_iff, G.got, or_iff_right x]
      by_cases a : j' = j
      · subst a; rw [update_self, update_of_ne fun b => x (by rw [b])]
      · rw [update_of_ne a]
  · have := G.given j' y' x
    by_cases a : j' = j
    · subst a
      by_cases b : y' = y
      · subst b; simp
      · rwa [update_self, update_of_ne b]
    · rwa [update_of_ne a]
  · refine G.nonce j' ν ?_
    by_cases a : j' = j
    · subst a; rwa [update_self, update_of_ne (by rintro rfl; exact hy)] at x
    · rwa [update_of_ne a] at x
  · by_cases z : (j', y') = (j, y)
    · cases z
      simp only [update_self, Option.some.injEq] at x
      exact ⟨_, hid, t, r, n₁, n₀, has, e, x.symm⟩
    · refine (G.cached j' y' d' hy' ?_).next hy' G.held (s' := s₁) st fun _ _ e => e
      by_cases a : j' = j
      · subst a; rwa [update_self, update_of_ne fun b => z (by rw [b])] at x
      · rwa [update_of_ne a] at x
  · by_cases a : j' = j
    · subst a; rwa [update_self, update_of_ne (by rintro rfl; rw [hg] at x; cases x)]
    · rwa [update_of_ne a]

/-- The states differ in the record of deposits alone. -/
def Near (s s' : State R) : Prop := s' = { s with desk := { s.desk with deposited := s'.desk.deposited } }
theorem Near.trans {s'' : State R} (a : Near s s') (b : Near s' s'') : Near s s'' := by rw [Near, b, a]
theorem Near.ready (a : Near s s') {c} : Ready panel C s'.desk j y c ↔ Ready panel C s.desk j y c := by rw [a]; rfl
theorem Near.named (a : Near s s') : s'.desk.named = s.desk.named := by rw [a]
theorem Fetched.near {named} (f : Fetched (panel := panel) (C := C) named j y s M s' M') (n₁ : s.desk.named (some y.batch) ≠ none)
    (n₀ : s.desk.named none ≠ none) : Near s s' := by
  by_cases h : ∃ c, Ready panel C s.desk j y c
  · have := f.yes h; rwa [name_settled n₁ n₀] at this
  · rw [(f.no h).1]; rfl
theorem fetch_all {κ : Name} (L : List p.Party) (G : Good panel C C' N key s M T) (n₁ : s.desk.named (some κ.1) ≠ none) (n₀ : s.desk.named none ≠ none)
    {o : PoolPads R} {t : KitPads R} (e₁ : T (.inr (.hands (.pool κ.1))) = some o) (e₂ : T (.inr (.hands (.kit κ))) = some t) {h₁ h₂}
    (a₁ : Has T (κ.1, 0) h₁) (a₂ : Has T κ h₂) :
    ∃ s' M', law ((L.foldlM (fun M j => fetch j (.pool κ.1) (fun _ => {}) M >>= fetch j (.kit κ) fun _ => {}) M).serve (gameHost panel C C' N key) s) T =
        .pure ((M', s'), T) ∧ Good panel C C' N key s' M' T ∧ Near s s' ∧ M' = { M with got := M'.got } ∧
      (∀ j y d, M.got j y = some d → M'.got j y = some d) ∧
      ∀ j ∈ L, ∀ c, Ready panel C s.desk j (.kit κ) c → M'.got j (.pool κ.1) ≠ none ∧ M'.got j (.kit κ) ≠ none := by
  induction L generalizing s M with
  | nil => exact ⟨s, M, rfl, G, rfl, rfl, fun _ _ _ e => e, nofun⟩
  | cons j L ih =>
    obtain ⟨s₁, M₁, l₁, G₁, f₁⟩ := fetch_run (j := j) (y := .pool κ.1) (named := fun _ => {}) G trivial (.inr ⟨n₁, n₀⟩) e₁ a₁
    have m₁ := f₁.near n₁ n₀
    obtain ⟨s₂, M₂, l₂, G₂, f₂⟩ := fetch_run (j := j) (y := .kit κ) (named := fun _ => {}) G₁ trivial (.inr ⟨m₁.named ▸ n₁, m₁.named ▸ n₀⟩) e₂ a₂
    have m₂ := m₁.trans (f₂.near (m₁.named ▸ n₁) (m₁.named ▸ n₀))
    obtain ⟨s₃, M₃, l₃, G₃, m₃, x₃, o₃, all⟩ := ih G₂ (m₂.named ▸ n₁) (m₂.named ▸ n₀)
    have up {j y} (h : M₂.got j y ≠ none) : M₃.got j y ≠ none := by
      obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 h; rw [o₃ _ _ _ e]; simp
    refine ⟨s₃, M₃, ?_, G₃, m₂.trans m₃, by rw [x₃, f₂.memo, f₁.memo], fun j y d e => o₃ _ _ _ (f₂.old _ _ _ (f₁.old _ _ _ e)), fun i hi c r => ?_⟩
    · simp only [List.foldlM_cons, serve_seq, law, lawWith_seq] at l₁ l₂ l₃ ⊢
      simp only [l₁, l₂, l₃, PMF.pure_bind]
    · rcases List.mem_cons.1 hi with rfl | hi
      · obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 (f₁.ready.1 ⟨c, r.1, r.2.1, r.2.2.1, nofun⟩)
        exact ⟨up (by rw [f₂.old _ _ _ e]; simp), up (f₂.ready.1 ⟨c, m₁.ready.2 r⟩)⟩
      · exact all i hi c (m₂.ready.2 r)

/-! ## What the kept deposits hold -/
variable (hs : ∀ t s, (R.pts t).Slot (R.slot t s))
theorem at_fit {W : Desk R} (h : Fitted W) {n} (hn : W.named n ≠ none) (i : ℕ) : ∃ m, W.at' n i = fit m := by
  obtain ⟨f, e⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨g, rfl⟩ := h n f e
  exact ⟨g i, by simp [Desk.at', e]⟩
theorem shown_pool (F : Fitted s.desk) (n₀ : s.desk.named none ≠ none) (n c hid) (o : PoolPads R) :
    worth panel C' key s c j (.pool n) hid + ∑ l ∈ p.signers c \ C, poolOf o j l =
      M.shown j (.pool n) (worth panel C' key s c j (.pool n) hid + ∑ l ∈ p.signers c \ C, o j l) := by
  obtain ⟨m, e⟩ := at_fit F n₀ 0
  have : even (worth panel C' key s c j (.pool n) hid).1 = (worth panel C' key s c j (.pool n) hid).1 := even_of_odd fun i hi => by
    have := gamma_odd C' j m key.2.1 i hi
    simp only [worth, products, Products.part, Rings.Outputs.zip, Desk.points, values, Wire.values, e, this, mul_neg]
    rfl
  refine Prod.ext ?_ ?_
  · simp only [Memo.shown, Prod.fst_add, Prod.fst_sum, even_add, even_sum, this, poolOf]
  · simp only [Memo.shown, Prod.snd_add, Prod.snd_sum, poolOf]
include hs in
theorem excess_eq (G : Good panel C C' N key s M T) {κ : Name} {c} {o : PoolPads R} {t : KitPads R} (e₁ : T (.inr (.hands (.pool κ.1))) = some o)
    (e₂ : T (.inr (.hands (.kit κ))) = some t) (hc : s.desk.program κ.1 = some (.kits, c)) (a : M.got j (.pool κ.1) ≠ none)
    (b : M.got j (.kit κ) ≠ none) : M.excess κ j = ∑ l ∈ p.signers c \ C, eta o t j l := by
  obtain ⟨d₁, g₁⟩ := Option.ne_none_iff_exists'.1 a
  obtain ⟨d₂, g₂⟩ := Option.ne_none_iff_exists'.1 b
  obtain ⟨c₁, h₁, t₁, r₁, -, -, a₁, u₁, rfl⟩ := G.cached _ (.pool κ.1) _ trivial g₁
  obtain ⟨c₂, h₂, t₂, r₂, n₁, -, a₂, u₂, rfl⟩ := G.cached _ (.kit κ) _ trivial g₂
  obtain rfl : c₁ = c := (Prod.mk.inj (Option.some.inj (r₁.2.2.1.symm.trans hc))).2
  obtain rfl : c₂ = c₁ := (Prod.mk.inj (Option.some.inj (r₂.2.2.1.symm.trans hc))).2
  obtain rfl : t₁ = o := Option.some.inj (u₁.symm.trans e₁)
  obtain rfl : t₂ = t := Option.some.inj (u₂.symm.trans e₂)
  have bl : h₁.blind = h₂.blind := Option.some.inj (a₁.2.2.symm.trans a₂.2.2)
  obtain ⟨m, e⟩ := at_fit G.fitted n₁ κ.2
  have : ∑ x, (worth panel C' key s c₂ j (.kit κ) h₂).2.1 x = (worth panel C' key s c₂ j (.pool κ.1) h₁).2.2 := by
    have one := sum_points hs C' j m (Outer.cell_lt (s.vault.kits κ))
    simp only [worth, products, Products.part, Rings.Outputs.zip, Desk.points, values, Wire.values, kitName, bl]
    rw [show s.desk.at' (some κ.1) κ.2 = fit m from e]
    exact (mul_sum ..).symm.trans ((congrArg _ one).trans (mul_one _))
  simp only [Memo.excess, g₁, g₂, Option.elim_some, Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
    sum_add_distrib, this, eta, sum_sub_distrib]
  rw [sum_comm]; ring
theorem excess_zero (G : Good panel C C' N key s M T) {κ : Name} {c} (hc : s.desk.program κ.1 = some (.kits, c))
    (hj : j ∉ (panel c \ p.signers c) \ C) : M.excess κ j = 0 := by
  have no (y : Lot) (hy : Kits y) (e : y.batch = κ.1) : M.got j y = none := by
    rcases g : M.got j y with _ | d
    · rfl
    obtain ⟨c', -, -, r, -⟩ := G.cached _ _ _ hy g
    obtain rfl : c' = c := (Prod.mk.inj (Option.some.inj (r.2.2.1.symm.trans (e ▸ hc)))).2
    exact (hj r.1).elim
  simp [Memo.excess, no (.kit κ) trivial rfl, no (.pool κ.1) trivial rfl]

end MoulinCores.Wire.First.Built
