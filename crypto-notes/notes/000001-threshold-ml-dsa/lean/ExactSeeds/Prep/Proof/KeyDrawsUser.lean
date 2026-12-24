import ExactSeeds.Prep.Proof.KeyDrawsPage
/-! # Calls of honest parties, and the choice among draws -/
noncomputable section
namespace ExactSeeds.Prep.Key.Draws
open Classical Finset Function Common KeyBatch
open SeedEngine (Setting)
open SeedEngine.Setting (put User Adv Both Hash user adversary)
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {L : Reading G} {A : Rho → Mat} {c g : ℕ}
  {K : Link G c g} {when : G.Place → ℕ} {Good : G.Dg → Prop} {Side : G.Func → Tb G → Prop} {seed : ℕ}
  {book : Book G c g} {l : List G.Dg} {s : G.Func} {v : G.Dg → Option (Rho × Pair)} {T : Tb G}

/-- What a call of an honest party does to salts, stands and records. -/
def Does (X : G.Profile) (s s' : G.Func) (T' : Tb G) : (x : G.User) → User.Ans G x → Prop
  | .draw i, some _ => i ∉ G.corrupt ∧ s'.count = update s.count i (s.count i + 1) ∧ (∀ j ≠ i, s'.salt j = s.salt j) ∧
      s'.stand = s.stand ∧ s'.records = s.records
  | .start i _ _, none => s'.count = s.count ∧ (∀ j, s'.salt j = s.salt j ∨ j = i ∧ s'.salt j = none) ∧ s'.stand = s.stand ∧
      s'.records = s.records
  | .start i x _, some a => a.2 = s.count i ∧ s.salt i ≠ none ∧ T' (.name x) = some a.1 ∧ s'.count = s.count ∧
      s'.salt = update s.salt i none ∧ s'.stand = put s.stand i a.2 (.joined a.1) ∧ ∃ y ∈ X.parse x, ∃ B p, B.x = x ∧
        (s.records a.1 = some B ∨ s.records a.1 = none ∧ B.req = y) ∧ s'.records = update s.records a.1 (some { B with priv := p })
  | _, _ => s'.count = s.count ∧ s'.salt = s.salt ∧ s'.stand = s.stand ∧ s'.records = s.records
theorem user_does (x : G.User) {r} (m : r ∈ (lawWith (ro (Hash.law G)) (user X x s) T).support) : Does X s r.1.2 r.2 x r.1.1 := by
  cases x with
  | draw i =>
    simp only [user] at m
    split_ifs at m with h
    · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 m
      exact ⟨h.1, rfl, fun j e => update_of_ne e .., rfl, rfl⟩
    · rw [mem_lawWith_pure.1 m]
      exact ⟨rfl, rfl, rfl, rfl⟩
  | start i x priv =>
    have no : Does X s s T (.start i x priv) none := ⟨rfl, fun _ => .inl rfl, rfl, rfl⟩
    simp only [user] at m
    split at m
    · rw [mem_lawWith_pure.1 m]
      exact no
    next y hy =>
    split_ifs at m with h
    swap
    · rw [mem_lawWith_pure.1 m]
      exact no
    obtain ⟨a, ha, m⟩ := mem_lawWith_seq.1 m
    rw [lawWith_call] at ha
    rw [mem_lawWith_pure.1 m]
    dsimp only
    split_ifs with e
    · refine ⟨rfl, h.2.1.trans_ne nofun, (grows_call ha).2, rfl, rfl, rfl, y, hy, _, _, e.1, ?_, rfl⟩
      cases s.records a.1
      exacts [.inr ⟨rfl, rfl⟩, .inl rfl]
    · refine ⟨rfl, fun j => ?_, rfl, rfl⟩
      by_cases u : j = i
      exacts [.inr ⟨u, u ▸ update_self ..⟩, .inl (update_of_ne u ..)]
  | _ =>
    rw [mem_lawWith_pure.1 m]
    exact ⟨rfl, rfl, rfl, rfl⟩
theorem Does.records {s' T' x a} (h : Does X s s' T' x a) (hX : ∀ x y, X.parse x = some y → y.prog.round = when)
    (old : ∀ rid R, s.records rid = some R → R.req.prog.round = when) :
    (∀ rid R, s.records rid = some R → ∃ R', s'.records rid = some R' ∧ (R.spoiled → R'.spoiled)) ∧
    ∀ rid R, s'.records rid = some R → R.req.prog.round = when := by
  by_cases e : s'.records = s.records
  · rw [e]
    exact ⟨fun _ R h => ⟨R, h, id⟩, old⟩
  unfold Does at h
  split at h
  · exact (e h.2.2.2.2).elim
  · exact (e h.2.2.2).elim
  swap
  · exact (e h.2.2.2).elim
  rename_i a
  obtain ⟨-, -, -, -, -, -, y, hy, B, p, -, b, e⟩ := h
  rw [e]
  refine ⟨fun n R h => ?_, fun n R h => ?_⟩ <;> by_cases u : n = a.1
  · subst u
    rcases b with b | b
    · cases h.symm.trans b
      exact ⟨_, update_self .., id⟩
    · cases h.symm.trans b.1
  · exact ⟨R, (update_of_ne u ..).trans h, id⟩
  · subst u
    rw [update_self] at h
    cases h
    exact b.elim (old _ B) fun b => b.2 ▸ hX _ _ hy
  · exact old n R (update_of_ne u _ s.records ▸ h)

variable (X M L A K) in
def mid : (x : G.Both) → Book G c g × Low G → PMF (Both.Ans G x × Book G c g × Low G) := under (low X M L A) (layer K M)
theorem mid_adv (hS : Stays Side) (hK : ∀ P, K.seed P = seed) {x u} (due : Due when Good seed u.2.1.1.stand x)
    (h : Inv when Good Side book u) : ∀ r ∈ (mid X M L A K (.inr x) (book, u)).support, Inv when Good Side r.2.1 r.2.2 :=
  fun _ m => (simulator_runs hS hK x due h).right.mem _ (mem_under m)
theorem mid_user (hX : ∀ x y, X.parse x = some y → y.prog.round = when) {x} (h : Inv when Good Side book (l, (s, v), T)) {r}
    (m : r ∈ (mid X M L A K (.inl x) (book, l, (s, v), T)).support) : ∃ s' T', r.2 = (book, l, (s', v), T') ∧ Does X s s' T' x r.1 ∧
      Grows T T' ∧ ∀ {Good' Side'}, (∀ n, Good n → Good' n) → Side' s' T' → Inv when Good' Side' book (l, (s', v), T') := by
  obtain ⟨a, ha, e⟩ := mem_lawWith_map.1 (mem_under m)
  rw [lawWith_call, low_user, PMF.mem_support_map_iff] at ha
  obtain ⟨y, hy, rfl⟩ := ha
  obtain ⟨_, _, _⟩ := r
  cases e
  have d := user_does x hy
  obtain ⟨f, b⟩ := d.records hX h.record
  refine ⟨_, _, rfl, d, grows _ _ _ hy, fun i j => ⟨h.nodup, fun n m => i n (h.good n m), h.seen, fun n e => ?_, h.page, b, j⟩⟩
  obtain ⟨R, a, o⟩ := h.keyed n e
  obtain ⟨R', a', o'⟩ := f n R a
  exact ⟨R', a', o.imp_right (And.imp_left o')⟩

/-! ## The choice -/

/-- The potential: a key of the list lies in the set, or a further draw may bring one. -/
def weight (S : Rho × Pair → Prop) (n : ℕ) (u : Low G) : ℝ≥0∞ := if u.1.length ≤ n then
  ind (∃ rid ∈ u.1, ∃ k ∈ u.2.1.2 rid, S k) + (n - u.1.length : ℕ) * mean one fun k => ind (S k) else 0
variable {S : Rho × Pair → Prop} {n : ℕ}
theorem weight_low (x u) (h : Fresh x u) : mean (low X M L A x u) (fun r => weight S n r.2) ≤ weight S n u := by
  obtain ⟨l, ⟨s, v⟩, T⟩ := u
  rcases x with x | a
  · rw [low_user, mean_map]
    exact mean_le _ fun _ _ => le_rfl
  by_cases q : Quiet a
  · refine mean_le _ fun r m => ?_
    obtain ⟨a, -, b, -⟩ := low_quiet q m
    simp only [weight, a, b, le_refl]
  cases a
  case draw rid =>
    have new : v rid = none := h.2 rid rfl
    by_cases len : l.length + 1 ≤ n
    swap
    · refine mean_le _ fun r m => ?_
      rw [low_ask, PMF.mem_support_map_iff] at m
      obtain ⟨y, -, rfl⟩ := m
      exact (if_neg len).trans_le (zero_le)
    have cast : ((n - l.length : ℕ) : ℝ≥0∞) = 1 + (n - (l.length + 1) : ℕ) := by
      rw [show n - l.length = 1 + (n - (l.length + 1)) by omega, Nat.cast_add, Nat.cast_one]
    rw [weight, if_pos (Nat.le_of_succ_le len), cast, add_mul, one_mul, ← add_assoc]
    by_cases j : ∃ R ∈ s.records rid, R.Joined
    · rw [low_draw j new, mean_map]
      simp only [weight, List.length_cons, if_pos len]
      rw [mean_add_const]
      gcongr
      refine le_trans (mean_mono _ fun k _ => ?_) ((mean_add_const one (fun k => ind (S k)) _).le.trans (add_comm ..).le)
      refine (ind_mono ?_).trans (ind_or_le ..)
      rintro ⟨m, hm, k', e, hk⟩
      by_cases u : m = rid
      · subst u
        rw [update_self] at e
        cases e
        exact .inl hk
      · exact .inr ⟨m, (List.mem_cons.1 hm).resolve_left u, k', update_of_ne u _ v ▸ e, hk⟩
    · rw [low_draw' j, mean_pure]
      simp only [weight, List.length_cons, if_pos len]
      gcongr
      refine (ind_mono ?_).trans le_self_add
      rintro ⟨m, hm, k', e, hk⟩
      exact ⟨m, (List.mem_cons.1 hm).resolve_left fun u => by simp [u, new] at e, k', e, hk⟩
  case spoil rid =>
    refine mean_le _ fun r m => ?_
    rcases low_spoil m with rfl | ⟨R, k, -, old, rfl⟩
    · exact le_rfl
    simp only [weight]
    split_ifs
    swap
    · exact le_rfl
    gcongr
    refine ind_mono ?_
    rintro ⟨m, hm, k', e, hk⟩
    refine ⟨m, hm, k', ?_, hk⟩
    by_cases u : m = rid
    · subst u
      rw [update_self] at e
      cases e
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (h.1 _ hm)
      exact old z hz ▸ hz
    · exact update_of_ne u _ v ▸ e
  all_goals exact (q trivial).elim
theorem due_true (stand x) : Due when (fun _ => True) seed stand x := by
  unfold Due
  split <;> simp
/-- No program on the calls of the functionality raises the potential. -/
theorem weight_mid (hK : ∀ P, K.seed P = seed) (hX : ∀ x y, X.parse x = some y → y.prog.round = when) {α : Type}
    (E : Prog G.Both (Both.Ans G) α) {u : Book G c g × Low G} (h : Inv when (fun _ => True) (fun _ _ => True) u.1 u.2) :
    mean (lawWith (mid X M L A K) E u) (fun r => weight S n r.2.2) ≤ weight S n u.2 := by
  let I (u : Book G c g × Low G) := Inv when (fun _ => True) (fun _ _ => True) u.1 u.2
  refine ((Walk.any (ok := fun _ => True) (fun _ => trivial) E).runs (h := mid X M L A K) (pre := fun _ => I) (I := I)
    (fun x ⟨book, l, ⟨s, v⟩, T⟩ _ i => ⟨i, fun r m => ?_⟩) h).mean_le' (Φ := fun u => weight S n u.2) fun x ⟨book, u⟩ i => ?_
  · rcases x with x | x
    · obtain ⟨s', T', e, -, -, j⟩ := mid_user hX i m
      rw [e]
      exact j (fun _ => id) trivial
    · exact mid_adv (fun _ _ _ _ _ _ => id) hK (due_true ..) i r m
  · rw [mid, under, mean_map]
    rcases x with x | x
    · exact (Runs.map (S := fun _ _ => True) (.call ⟨fun n m => (i.seen n m).1, nofun⟩ fun _ _ => trivial)).mean_le' weight_low
    · exact (simulator_runs (fun _ _ _ _ _ _ => id) hK x (due_true ..) i).right.mean_le' weight_low
end ExactSeeds.Prep.Key.Draws
