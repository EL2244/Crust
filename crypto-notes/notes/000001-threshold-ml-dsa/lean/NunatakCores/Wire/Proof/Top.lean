import NunatakCores.Wire.Proof.Check
/-! # The whole run, and the counts -/
noncomputable section
namespace NunatakCores.Wire
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ} {bad : Γ.Party → R.Keys}

variable (C' Q) in
def outer : (x : Bytes ⊕ Move p R) → (Book p Γ × Notes p R) × (Γ.Party → R.Keys) →
    Adversary p (Two (fun _ => Out) Move.Shows x × (Book p Γ × Notes p R) × (Γ.Party → R.Keys))
  | .inl x, s => (·, s) <$> hash x
  | .inr x, s => (fun o => ((o.1, o.2.1), o.2, named s.1.1 s.2 x)) <$> relay C' Q s.2 x s.1
/-- The reduction keeps the rules. -/
theorem relay_runs (ok : Γ.Ok) (x : Bytes ⊕ Move p R) (t : (Book p Γ × Notes p R) × (Γ.Party → R.Keys)) (s V) (i : Inv Q g key t.1.1 s V) :
    Runs Q g key (fun o s V => Inv Q g key o.2.1.1 s V) (outer C' Q x t) s V := by
  obtain ⟨⟨B, M⟩, bad⟩ := t
  rcases x with x | ⟨x, N⟩
  · exact i
  rw [outer, Runs.map_iff]
  rcases call_cases x with ⟨n, a, j, ψ, rfl⟩ | h
  · simp only [relay]
    split
    · split_ifs
      rotate_left 2
      · exact i
      all_goals
        refine (Runs.seq_iff ..).2 ((i.step ok _).mono fun o s V i => ?_)
        obtain ⟨_ | z, B'⟩ := o
        · exact i
      exacts [fun _ => i, i]
    · exact i
  · rw [relay_other h]
    exact (Runs.seq_iff ..).2 ((i.step ok _).mono fun o s V i _ => i)

/-- Before the key nothing is sent, and the key stays. -/
theorem relay_key {x : Move p R} {s : Base p Γ} {M : Notes p R} {r} (h : r ∈ (relayOn C' Q g key bad (.inr x) (s, M)).support) :
    (s.1.key = none → r.2.2 = M) ∧ (r.2.1.1.key = none → s.1.key = none) := by
  obtain ⟨x, N⟩ := x
  have one {x : Call p Γ} {o} (ho : o ∈ (base Q g key x s).support) : (s.1.key = none → sends o.2.1 x o.1 = none ∧ (Finishes x → HEq o.1 (none : Option (Option (Vec 5 ℤ))))) ∧
      (o.2.1.key = none → s.1.key = none) := by
    refine ⟨fun e => ?_, fun e => by_contra fun z => ?_⟩
    · cases x with
      | act n y =>
        have : Book.step Q (.act n y) s.1 = pure (none, s.1) := by simp only [Book.step, e]
        rw [base, whole, this] at ho
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
        exact ⟨by cases y <;> rfl, fun f => by cases y <;> first | rfl | exact f.elim⟩
      | _ => exact ⟨rfl, False.elim⟩
    · rcases (leaves_fixed (leaves_serve (key_step (Q := Q) x s.1) _ _) _ _ (mem_base ho)).1 z with y | rfl
      · exact z (y.symm.trans e)
      · rw [(PMF.mem_support_pure_iff _ _).1 (show o ∈ (PMF.pure (some key.pub, { s.1 with key := some key.pub }, s.2)).support from ho)] at e; cases e
  obtain ⟨r, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  clear h; rename' h' => h
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | no
  · simp only [relay] at h
    split at h
    · split_ifs at h
      rotate_left 2
      · rw [(PMF.mem_support_pure_iff _ _).1 h]; exact ⟨fun _ => rfl, id⟩
      all_goals
        rw [serve_step] at h
        obtain ⟨⟨_ | z, o⟩, ho, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
        · rw [(PMF.mem_support_pure_iff _ _).1 h]; exact ⟨fun _ => rfl, (one ho).2⟩
      · rw [serve_draw] at h
        obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
        exact ⟨fun e => (by cases ((one ho).1 e).2 trivial), (one ho).2⟩
      · rw [(PMF.mem_support_pure_iff _ _).1 h]; exact ⟨fun _ => rfl, (one ho).2⟩
    · rw [(PMF.mem_support_pure_iff _ _).1 h]; exact ⟨fun _ => rfl, id⟩
  · rw [relay_other no, serve_step] at h
    obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    rw [serve_draw] at h
    obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    refine ⟨fun e => ?_, (one ho).2⟩
    rw [((one ho).1 e).1] at hm
    rw [(PMF.mem_support_pure_iff _ _).1 hm]
theorem hid_empty {k k' : Γ.Party → R.Keys} {s : Base p Γ} {M : Notes p R} (e : ∀ l, M.who l = ∅) (h) : hid C' key k s M h = hid C' key k' s M h := by
  have (k : Γ.Party → R.Keys) : keptOf key k s M h = 0 := by funext a v j; simp [keptOf, e]
  simp only [hid, this, e, sum_empty]

variable (C' Q key) in
def front (k : Γ.Party → R.Keys) : (x : Bytes ⊕ Move p R) → State p R × (Γ.Party → R.Keys) → P (Two (fun _ => Out) Move.Shows x × State p R × (Γ.Party → R.Keys))
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => (fun o => ((o.1, o.2.1.1), o.2, named s.1.1.1 s.2 x)) <$> move C' Q key (keys s.2 k) x s.1
theorem fixed_host (k : Γ.Party → R.Keys) (x : Bytes ⊕ Move p R) (s) : fixed (V := fun _ => Out) g (front C' Q key k x s) =
    banded (·.1.1) (fun b => shown (·.1.1) (moveOn Links.send Links.kept C' Q g key (keys b k))) x s := by
  rcases x with x | x
  · simp only [banded, shown, moveOn, PMF.pure_map]; rfl
  · simp only [front, fixed_fmap, fixed_move, banded, shown, PMF.map_comp, comp_def, Sum.elim_inr]

theorem fixed_le (G : Given R C' ε) (A : Player p R (Bytes × Sig)) {m : ℕ} (hm : Law.Calls Sum.isRight A m) (g : Bytes → Out) :
    fixed (V := fun _ => Out) g (game C' Q A) True ≤ fixed (V := fun _ => Out) g (NunatakCores.game Q (simulate C' Q A)) True + m * .ofReal ε := by
  simp only [game, NunatakCores.game, play, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]
  rw [← mean_const (ideal Stock.key) (m * .ofReal ε), ← mean_add]
  refine mean_mono _ fun key _ => ?_
  let φ (a : Bytes × Sig) (l : List Bytes) := mean (fixed (V := fun _ => Out) g (accepts call 55 key.pub.pk a.1 a.2)) fun b => ind (b ∧ a.1 ∉ l)
  have one (a l) : φ a l ≤ 1 := mean_ind_le_one _ _
  let b₀ := ({} : Named R).bad
  have e1 (k) := mean_le_until (Doom := fun _ => False) (F := fun r => φ r.1 r.2.1.1.1.signed) (F' := fun r => φ r.1 r.2.1.1.1.signed)
    (h := banded (·.1.1) fun b => shown (·.1.1) (moveOn Links.send Links.kept C' Q g key (keys b k)))
    (h' := banded (·.1.1) fun b => shown (·.1.1) (moveOn Gaps.send Gaps.kept C' Q g key (keys b k)))
    (Rel := fun s t => s.2 = t.2 ∧ s.1.1 = t.1.1 ∧ Open (crowd s.1.1.1) s.1.2 t.1.2) (fun _ _ d => d.elim) (by
      rintro x ⟨s, b⟩ ⟨t, _⟩ ⟨rfl, h⟩ -
      refine .map ?_
      rcases x with x | x
      exacts [(pads_step (C' := C') (Q := Q) (key := key) (k := keys b k) (.inl x) s t h).mono (fun _ _ e => .inr ⟨e.1, rfl, e.2⟩) le_rfl le_rfl,
        .map ((pads_step (.inr x) s t h).mono (fun _ _ e => .inr ⟨Prod.ext e.1 (congrArg (·.1) e.2.1), congrArg (fun z : Base p Γ => named z.1 b x) h.1, e.2⟩) le_rfl le_rfl)])
    (fun _ => one ..) (fun _ _ d => d.elim) (fun a s t h => by rw [h.2.1]) A
    (s := ((({}, {}, {}), {}), b₀)) (t := ((({}, {}, {}), {}), b₀)) ⟨rfl, rfl, rfl, rfl, fun _ => ⟨empty_subset _, rfl⟩⟩
  have e2 (k) := congrArg (mean · fun r => φ r.1 r.2.1.2.1.1.signed)
    (lawWith_abs (h := banded (·.1.1) fun b => shown (·.1.1) (moveOn Gaps.send Gaps.kept C' Q g key (keys b k)))
    (h' := banded (·.2.1.1) fun b => shown (·.2.1.1) (gapsOn C' Q g key b)) (fun s => ((k, s.1), s.2)) (by
      rintro (x | x) s <;> simp only [banded, shown, gapsOn, PMF.map_comp, comp_def]) A ((({}, {}, {}), {}), b₀))
  have e3 := posterior (h := banded (·.2.1.1) fun b => shown (·.2.1.1) (gapsOn C' Q g key b))
    (h' := banded (·.1.1) fun b => shown (·.1.1) (relayOn C' Q g key b)) (fun t ω => (join C' key t.2 t.1 ω, t.2))
    (fun μ t => Good Q g key μ t.1 ∧ (t.1.1.1.key = none → ∀ l, t.1.2.who l = ∅)) (o := Sum.isRight) (ε := .ofReal ε) (by
      rintro (x | ⟨x, N⟩) μ ⟨⟨s, M⟩, bad⟩ ⟨good, quiet⟩
      · refine ⟨fun _ => μ, fun r hr => ?_, fun F _ => by
          simp only [banded, shown, gapsOn, moveOn, relayOn, mean_map, mean_pure]; exact le_self_add⟩
        simp only [banded, shown, relayOn, PMF.pure_map] at hr
        rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨good, quiet⟩
      obtain ⟨ν, a, b⟩ : ∃ ν : Move.Reply (x, N) × Base p Γ × Notes p R → PMF _,
          (∀ r ∈ (relayOn C' Q g key bad (.inr (x, N)) (s, M)).support, Good Q g key (ν r) r.2) ∧ ∀ F, (∀ r, F r ≤ 1) →
          mean μ (fun ω => mean (gapsOn C' Q g key bad (.inr (x, N)) (join C' key bad (s, M) ω)) F) ≤
            mean (relayOn C' Q g key bad (.inr (x, N)) (s, M)) (fun r => mean (ν r) fun ω => F (r.1, join C' key bad r.2 ω)) + .ofReal ε := by
        rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
        · exact step_finish G n i j ψ N good
        · obtain ⟨ν, a, b⟩ := step_other G h N good
          exact ⟨ν, a, fun F _ => (b F).trans_le le_self_add⟩
      refine ⟨fun r => ν (r.1.1, r.2.1), fun r hr => ?_, fun F one => ?_⟩
      · obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        obtain ⟨r, hr'', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
        have k := relay_key hr''
        exact ⟨a r hr'', fun e => k.1 (k.2 e) ▸ quiet (k.2 e)⟩
      · simp only [banded, shown, mean_map, Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, one_mul, Sum.elim_inr]
        refine (b (fun o => F ((o.1, o.2.2.1.1), o.2, named s.1 bad (x, N))) fun _ => one _).trans (add_le_add (le_of_eq ?_) le_rfl)
        refine mean_congr _ fun r hr => mean_congr _ fun ω _ => ?_
        by_cases e : named s.1 bad (x, N) = bad
        · rw [e]; rfl
        · have : s.1.key = none := by_contra fun z => e (by cases x <;> simp [named, z])
          simp only [join, (relay_key hr).1 this, hid_empty (k := keys bad ω.1) (k' := keys (named s.1 bad (x, N)) ω.1) (quiet this)])
    (φ := fun r => φ r.1 r.2.1.2.1.1.signed) (φ' := fun r => φ r.1 r.2.1.1.1.signed) (fun _ => one ..) (fun _ _ _ => le_rfl) A hm
    (μ := pair (.pure 0)) (t := ((({}, {}, {}), {}), b₀)) ⟨⟨_, rfl, fun _ _ h => absurd rfl h, .start, nofun, nofun⟩, fun _ _ => rfl⟩
  have start (k) : join C' key b₀ ((({}, {}, {}) : Base p Γ), ({} : Notes p R)) (k, 0) = (k, ({}, {}, {}), {}) := by
    have : keptOf key (keys b₀ k) (({}, {}, {}) : Base p Γ) ({} : Notes p R) 0 = 0 := by funext a v j; simp [keptOf]
    simp only [join, hid, this]
    congr 3; funext l; cases l <;> simp [lift]
  have run := (Runs.serve (Q := Q) (g := g) (key := key) (fun t : (Book p Γ × Notes p R) × _ => Inv Q g key t.1.1) (outer C' Q)
    (relay_runs G.ok) A (({}, {}), b₀) {} {} .start).same
  simp only [mean_pair, mean_pure, start, mean_map] at e2 e3
  refine le_trans (mean_mono _ fun k _ => Eq.trans_le ?_ ((e1 k).trans_eq (e2 k))) (e3.trans (add_le_add (le_of_eq ?_) le_rfl))
  · rw [fixed_serve]
    simp only [fixed_ret, mean_pure]
    congr 2
    funext x s
    exact fixed_host k x s
  · have := mean_lawWith_serve (fun x s => fixed (V := fun _ => Out) g (keeper key x s)) (outer C' Q) A
      (({}, {}), b₀) ({}, {}) fun r => φ r.1.1 r.1.2.1.1.signed
    rw [← fixed_serve] at this
    rw [simulate, serve_map, fixed_fmap, mean_map]
    simp only [fixed_ret, mean_pure, and_true]
    refine Eq.trans ?_ (this.symm.trans ((mean_congr _ fun r hr => ?_).trans (congrArg (mean · _) run.1)))
    · have := congrArg (mean · fun r => φ r.1 r.2.1.1.1.signed) (lawWith_abs (h := under (fun x s => fixed (V := fun _ => Out) g (keeper key x s)) (outer C' Q))
        (h' := banded (·.1.1) fun b => shown (·.1.1) (relayOn C' Q g key b)) (fun u => (((u.1.1.1, u.2), u.1.1.2), u.1.2)) (by
          rintro (x | x) u
          · have : lawWith (fun x s => fixed (V := fun _ => Out) g (keeper key x s)) (outer C' Q (.inl x) u.1) u.2 = .pure ((g x, u.1), u.2) := by
              rw [← fixed_serve]; rfl
            simp only [under, this, banded, shown, relayOn, PMF.pure_map, Sum.elim_inl]
          · simp only [under, ← fixed_serve, outer, serve_map, fixed_fmap, banded, shown, relayOn, PMF.map_comp, comp_def, Sum.elim_inr])
        A ((({}, {}), b₀), {}, {}))
      rw [mean_map] at this
      exact this.symm
    · rw [(run.2 _ hr).linked.signed]

theorem costs_simulate {α : Type} {c : Bytes ⊕ Ask p → ℕ} {j n : ℕ} (four : ∀ x, c (.inl x) ≤ j) (hj : 4 * j ≤ n) (one : ∀ x, c (.inr x) ≤ n)
    {A : Player p R α} {h m : ℕ} (hl : Law.Calls Sum.isLeft A h) (hr : Law.Calls Sum.isRight A m) :
    MoulinCores.Costs c (simulate C' Q A) (j * h + n * m) := by
  refine (MoulinCores.Costs.serve ?_ (MoulinCores.Costs.two hl hr j n) _).map
  rintro (x | ⟨x, N⟩) ⟨⟨B, M⟩, bad⟩
  · exact .map (.call (four x))
  refine .map ?_
  rcases call_cases x with ⟨a, i, l, ψ, rfl⟩ | f
  · simp only [relay]
    split
    · refine .ite (.bind (b := 0) (costs_step four hj one _ _) (fun o => ?_) le_rfl) trivial
      obtain ⟨_ | z, B'⟩ := o
      exacts [trivial, .ite (.map (.sample _ _)) trivial]
    · trivial
  · simp only [relay_other f]
    exact .bind (b := 0) (costs_step four hj one _ _) (fun _ => .map (.sample _ _)) le_rfl

theorem realizes : Realizes := fun p Γ R C' Q A h m ε ok rings sub card hl hr => by
  have e : 0 ≤ ε := le_trans (by positivity) rings.large
  refine ⟨?_, MoulinCores.costs_iff.1 ((costs_simulate (j := 1) (n := 4) (fun _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) hl hr).le (by omega)),
    MoulinCores.costs_iff.1 ((costs_simulate (j := 0) (n := 1) (fun _ => le_rfl) (by omega) (fun _ => le_rfl) hl hr).le (by omega))⟩
  have := pr_add_le (game C' Q A) (pure False) (NunatakCores.game Q (simulate C' Q A)) (pure False) (d := m * ε) (by positivity) fun g => by
    rw [add_right_comm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact add_le_add (fixed_le ⟨ok, rings, sub, card⟩ A hr g) le_rfl
  linarith
theorem unforgeable (core : NunatakCores.Unforgeable) : Unforgeable := fun p Γ R C' Q A h m ε okp ok rings sub card hl hr =>
  let r := realizes p Γ R C' Q A h m ε ok rings sub card hl hr
  r.1.trans (add_le_add (core p Q _ _ _ okp r.2) le_rfl)
theorem inNumbers (core : NunatakCores.InNumbers) : InNumbers := fun p Γ R C' Q A h m ε okp ok rings sub card hl hr hQ hh hm masks =>
  let r := realizes p Γ R C' Q A h m _ ok rings sub card hl hr
  r.1.trans (add_le_add (core p Q _ _ _ ε okp r.2 hQ hh hm masks) (le_of_eq (mul_one_div ..)))
end NunatakCores.Wire
