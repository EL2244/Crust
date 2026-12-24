import LowerBounds.Rounds.Statement.Entry
import LowerBounds.Rounds.Proof.Few
/-! Causality, the list and the bound on delays when the message enters at a set of hosts. The steps are those of
`Proof/Network` and `Proof/Few`. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
namespace Entry
variable {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} (N : Entry n Ω Key St Msg M W Y C Z) (μ : M) (R : W → Y)

/-- The network before tick `r`. -/
def cfg (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) : Config n St Msg := (N.upTo μ A st r).run R
/-- The result of host `h`'s turn at tick `r`. -/
def turn (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) (h : Fin n) : St × (Fin n → Option Msg) :=
  if A r h ∧ N.wakes (N.cfg μ R A st r) h then
    (N.step μ h ((N.cfg μ R A st r).st h) (N.inbox (N.cfg μ R A st r) h)).run R
  else ((N.cfg μ R A st r).st h, fun _ => none)
/-- The queries of host `h` at tick `r`. -/
def asks (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) (h : Fin n) : List (W × Fin n) :=
  if A r h ∧ N.wakes (N.cfg μ R A st r) h then
    ((N.step μ h ((N.cfg μ R A st r).st h) (N.inbox (N.cfg μ R A st r) h)).tr R).map fun q => (q.1, h)
  else []

theorem cfg_succ (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) : N.cfg μ R A st (r + 1) =
    ⟨fun h => (N.turn μ R A st r h).1, N.wakes (N.cfg μ R A st r), fun h => (N.turn μ R A st r h).2⟩ := by
  have : ∀ h, Tree.run R (if A r h ∧ N.wakes (N.cfg μ R A st r) h then
      (N.step μ h ((N.cfg μ R A st r).st h) (N.inbox (N.cfg μ R A st r) h)).relabel (fun _ => h) id
      else .ret ((N.cfg μ R A st r).st h, fun _ => none)) = N.turn μ R A st r h := fun h => by
    unfold turn; split_ifs
    · rw [Tree.run_relabel]; rfl
    · rfl
  rw [cfg, upTo, Tree.run_bind, Network.tick, Tree.run_map, Tree.run_all]
  simp only [← this]; rfl

theorem tr_succ (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) : (N.upTo μ A st (r + 1)).tr R =
    (N.upTo μ A st r).tr R ++ (List.ofFn (N.asks μ R A st r)).flatten := by
  rw [upTo, Tree.tr_bind, Network.tick, Tree.tr_map, Tree.tr_all]
  congr 3; funext h
  change Tree.tr R (if A r h ∧ N.wakes (N.cfg μ R A st r) h then _ else _) = _
  unfold asks; split_ifs
  · rw [Tree.tr_relabel]; rfl
  · rfl

theorem mem_tr {A : ℕ → Fin n → Prop} {st : Fin n → St} {w : W} {g : Fin n} : ∀ r,
    (w, g) ∈ (N.upTo μ A st r).tr R ↔ ∃ r' < r, (w, g) ∈ N.asks μ R A st r' g
  | 0 => by simp [upTo, Tree.tr]
  | r + 1 => by
    rw [tr_succ, List.mem_append, mem_tr r, List.mem_flatten]
    constructor
    · rintro (⟨r', h, hm⟩ | ⟨l, hl, hm⟩)
      · exact ⟨r', by omega, hm⟩
      · obtain ⟨h, rfl⟩ := List.mem_ofFn.1 hl
        have : h = g := by
          unfold asks at hm; split_ifs at hm
          · obtain ⟨q, -, e⟩ := List.mem_map.1 hm; exact (Prod.mk.inj e).2
          · simp at hm
        exact ⟨r, by omega, this ▸ hm⟩
    · rintro ⟨r', h, hm⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact Or.inl ⟨r', h, hm⟩
      · exact Or.inr ⟨_, List.mem_ofFn.2 ⟨g, rfl⟩, hm⟩

/-- Nothing wakes a host before the message can reach it. -/
theorem wakes_le (A : ℕ → Fin n → Prop) (st : Fin n → St) : ∀ r h,
    N.wakes (N.cfg μ R A st r) h → ∃ i, N.enters i ∧ N.G.dist i h ≤ r
  | 0, h, hw => by
    rcases hw with hw | ⟨a, ha⟩
    · exact ⟨h, hw, by simp⟩
    · exact absurd (by simp [Network.inbox, cfg, upTo, Tree.run]) ha
  | r + 1, h, hw => by
    rw [cfg_succ] at hw
    rcases hw with hw | ⟨a, ha⟩
    · exact (wakes_le A st r h hw).imp fun i hi => ⟨hi.1, hi.2.trans (Nat.le_succ r)⟩
    · simp only [Network.inbox] at ha
      split_ifs at ha with hadj
      · have hwa : N.wakes (N.cfg μ R A st r) a := by
          by_contra hn
          exact ha (by simp [turn, hn])
        obtain ⟨i, hi, this⟩ := wakes_le A st r a hwa
        have t := N.connected.dist_triangle (u := i) (v := a) (w := h)
        rw [N.dist_adj hadj] at t
        exact ⟨i, hi, by omega⟩
      · exact absurd rfl ha

theorem closed_both (D : ℕ) (J : Fin n → Prop) : N.Closed fun r h => N.Useful D r h ∧ N.Clean J r h := fun r h hu => by
  obtain ⟨h1, h2⟩ := N.closed_useful D r h hu.1
  refine ⟨⟨h1, fun j hj i hi => by have := hu.2 j hj i hi; omega⟩, fun a ha => ⟨h2 a ha, fun j hj i hi => ?_⟩⟩
  have hc := hu.2 j hj i hi
  have t := N.connected.dist_triangle (u := j) (v := a) (w := h)
  rw [N.dist_adj ha] at t; omega

section Cone
variable {A A' : ℕ → Fin n → Prop} {st st' : Fin n → St} {J : Fin n → Prop}

/-- What host `h` reads before tick `r` is the same in the two runs. -/
def Agree (A A' : ℕ → Fin n → Prop) (st st' : Fin n → St) (J : Fin n → Prop) (r : ℕ) (h : Fin n) : Prop :=
  (¬J h → (N.cfg μ R A st r).st h = (N.cfg μ R A' st' r).st h) ∧
  ((N.cfg μ R A st r).awake h ↔ (N.cfg μ R A' st' r).awake h) ∧
  N.inbox (N.cfg μ R A st r) h = N.inbox (N.cfg μ R A' st' r) h

theorem Agree.turn (hsub : ∀ r h, A r h → A' r h) (hJ : ∀ r h, J h → A r h → ∀ i, N.enters i → r < N.G.dist i h) {r : ℕ}
    {h : Fin n} (ha : A r h) (H : N.Agree μ R A A' st st' J r h) :
    (N.wakes (N.cfg μ R A st r) h ↔ N.wakes (N.cfg μ R A' st' r) h) ∧
    (¬J h → (N.turn μ R A st r h).1 = (N.turn μ R A' st' r h).1) ∧
    (N.turn μ R A st r h).2 = (N.turn μ R A' st' r h).2 ∧ N.asks μ R A st r h = N.asks μ R A' st' r h := by
  have hw : N.wakes (N.cfg μ R A st r) h ↔ N.wakes (N.cfg μ R A' st' r) h := by
    unfold Network.wakes; rw [H.2.1, H.2.2]
  by_cases hk : N.wakes (N.cfg μ R A st r) h
  · have hj : ¬J h := fun hj => (N.wakes_le μ R A st r h hk).elim fun i hi => absurd (hJ r h hj ha i hi.1) (not_lt.2 hi.2)
    simp only [Entry.turn, asks, ha, hsub r h ha, hk, hw.1 hk, and_self, if_true, H.1 hj, H.2.2, implies_true]
  · have hk' : ¬N.wakes (N.cfg μ R A' st' r) h := fun h' => hk (hw.2 h')
    simp only [Entry.turn, asks, hk, hk', and_false, if_false, and_self, and_true, true_and]
    exact H.1

theorem cone (hA : N.Closed A) (hsub : ∀ r h, A r h → A' r h) (hst : ∀ h, ¬J h → st h = st' h)
    (hJ : ∀ r h, J h → A r h → ∀ i, N.enters i → r < N.G.dist i h) : ∀ r h, A r h → N.Agree μ R A A' st st' J r h
  | 0, h, _ => ⟨hst h, Iff.rfl, rfl⟩
  | r + 1, h, ha => by
    obtain ⟨h1, h2⟩ := hA r h ha
    have t := (cone hA hsub hst hJ r h h1).turn N μ R hsub hJ h1
    unfold Agree
    rw [cfg_succ, cfg_succ]
    refine ⟨t.2.1, t.1, funext fun a => ?_⟩
    simp only [Network.inbox]
    split_ifs with hadj
    · rw [((cone hA hsub hst hJ r a (h2 a hadj)).turn N μ R hsub hJ (h2 a hadj)).2.2.1]
    · rfl

theorem tr_sublist (hA : N.Closed A) (hsub : ∀ r h, A r h → A' r h) (hst : ∀ h, ¬J h → st h = st' h)
    (hJ : ∀ r h, J h → A r h → ∀ i, N.enters i → r < N.G.dist i h) : ∀ r,
    ((N.upTo μ A st r).tr R).Sublist ((N.upTo μ A' st' r).tr R)
  | 0 => List.Sublist.refl _
  | r + 1 => by
    rw [tr_succ, tr_succ]
    refine (tr_sublist hA hsub hst hJ r).append (Network.flatten_sublist fun h => ?_)
    by_cases ha : A r h
    · rw [((N.cone μ R hA hsub hst hJ r h ha).turn N μ R hsub hJ ha).2.2.2]
    · simp [asks, ha]
end Cone

theorem blank_asleep (D : ℕ) (J : Fin n → Prop) (r : ℕ) (h : Fin n) (hj : J h)
    (ha : N.Useful D r h ∧ N.Clean J r h) : ∀ i, N.enters i → r < N.G.dist i h := fun i hi => by
  simpa using ha.2 h hj i hi

theorem useful_run (D : ℕ) (st : Fin n → St) :
    (N.session μ (N.Useful D) st D).run R = (N.session μ (fun _ _ => True) st D).run R := by
  have hc : N.Useful D D N.coord := by simp [Network.Useful]
  have t := ((N.cone μ R (A' := fun _ _ => True) (st := st) (st' := st) (J := fun _ => False) (N.closed_useful D)
    (fun _ _ _ => trivial) (fun _ _ => rfl) (fun _ _ h => h.elim) D _ hc).turn N μ R (fun _ _ _ => trivial)
    (fun _ _ h => h.elim) hc).2.1 not_false
  simp only [session, Tree.run_map]
  change N.out ((N.cfg μ R _ st (D + 1)).st _) = N.out ((N.cfg μ R _ st (D + 1)).st _)
  rw [cfg_succ, cfg_succ]
  exact congrArg N.out t

theorem clean_finds [Inhabited St] (D : ℕ) (J : Fin n → Prop) (g : Fin n) (st : Fin n → St)
    (hD : ∀ j, J j → N.Below D j g) (w : W) (hw : (w, g) ∈ (N.session μ (N.Useful D) st D).tr R) :
    (w, g) ∈ (N.session μ (fun r h => N.Useful D r h ∧ N.Clean J r h)
      (fun h => if J h then default else st h) D).tr R := by
  simp only [session, Tree.tr_map, mem_tr] at hw ⊢
  obtain ⟨r, hr, hm⟩ := hw
  have hu : N.Useful D r g := by
    by_contra hn; simp [asks, hn] at hm
  have ha : N.Useful D r g ∧ N.Clean J r g := ⟨hu, fun j hj i hi => by
    have := hD j hj i hi
    unfold Network.Useful at hu; omega⟩
  refine ⟨r, hr, ?_⟩
  rw [((N.cone μ R (J := J) (N.closed_both D J) (fun _ _ h => h.1) (Network.blank_eq st J)
    (N.blank_asleep D J) r g ha).turn N μ R (fun _ _ h => h.1) (N.blank_asleep D J) ha).2.2.2]
  exact hm

variable [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
/-- The chance that the session signs at a point which a host of `F` queries in a useful step. -/
def hashes (D : ℕ) (F : Fin n → Prop) (E : Ω → (W → Y) → W → Prop) (μ : M) : ℝ :=
  pr fun x : Ω × (W → Y) => ∃ w, (N.fmt (N.key x.1)).Lands x.2 (N.sig D μ x.1 x.2) w ∧ E x.1 x.2 w ∧
    N.Asks D F μ x.1 x.2 w

omit [Inhabited St] [Nonempty Ω] in
theorem someone_hashes (D q : ℕ) (F : Fin n → Prop) (E : Ω → (W → Y) → W → Prop) (μ : M)
    (hq : ∀ ω R, ((N.session μ (N.Useful D) (N.init ω) D).tr R).length ≤ q) :
    N.signs D E μ - N.omitted D F q μ ≤ N.hashes D F E μ := by
  rw [sub_le_iff_le_add]
  simp only [Entry.signs, Entry.omitted, Entry.hashes, pr_eq, avg_prod (α := Ω)]
  rw [← avg_sum, ← avg_add]
  refine avg_mono fun ω => ?_
  have om := omitted_query_proof (Fin n) W Y C Z (N.fmt (N.key ω)) F (N.session μ (N.Useful D) (N.init ω) D) q
    fun R => List.countP_le_length.trans (hq ω R)
  simp only [pr_eq] at om
  refine le_trans ?_ (add_le_add le_rfl om)
  rw [← avg_add]
  refine avg_mono fun R => ?_
  have c1 := N.useful_run μ R D (N.init ω)
  by_cases hs : ∃ w, (N.fmt (N.key ω)).Lands R (N.sig D μ ω R) w ∧ E ω R w
  swap
  · rw [ind_neg hs]; exact add_nonneg ind_nonneg ind_nonneg
  rw [ind_pos hs]
  obtain ⟨w, h1, h2⟩ := hs
  by_cases hg : N.Asks D F μ ω R w
  · rw [ind_pos ⟨w, h1, h2, hg⟩]
    exact le_add_of_nonneg_right ind_nonneg
  · rw [ind_pos (p := ∃ w, _ ∧ ∀ l, F l → _) ⟨w, c1 ▸ h1, fun l hl hm => hg ⟨l, hl, hm⟩⟩]
    exact le_add_of_nonneg_left ind_nonneg

omit [Nonempty Ω] [Nonempty Y] in
theorem listing (D K q : ℕ) (J F : Fin n → Prop) (T : Convert (Key × (Fin n → St)) W C Z Cl)
    (hD : ∀ j g, J j → F g → N.Below D j g) (hb : N.Bounded D J F T.cls K q) :
    ∃ Λ : Lister (N.against D J) K q, Λ.prog = N.lister D J F T.cls ∧
      ∀ μ, N.hashes D F (N.Moves D J T μ) μ ≤ ends Λ T μ := by
  have sub : ∀ ω μ R, ((N.session μ (fun r h => N.Useful D r h ∧ N.Clean J r h)
      ((N.against D J).view ω).2 D).tr R).Sublist ((N.session μ (N.Useful D) (N.init ω) D).tr R) := fun ω μ R => by
    simp only [Entry.session, Tree.tr_map]
    exact N.tr_sublist μ R (J := J) (N.closed_both D J) (fun _ _ h => h.1) (Network.blank_eq _ J)
      (N.blank_asleep D J) _
  have mem : ∀ v μ R e, e ∈ (N.lister D J F T.cls v μ).run R ↔ (∃ g, F g ∧ (e.1, g) ∈ (N.session μ
      (fun r h => N.Useful D r h ∧ N.Clean J r h) v.2 D).tr R) ∧ T.cls v e.1 ≠ none ∧ e.2 = R e.1 := by
    intro v μ R e
    simp only [Entry.lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, comp_id, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h1, h2⟩, rfl⟩
      exact ⟨⟨x.2, h1, hx⟩, h2, rfl⟩
    · rintro ⟨⟨g, h0, h1⟩, h2, h3⟩
      exact ⟨_, ⟨⟨_, h1, rfl⟩, h0, h2⟩, Prod.ext rfl h3.symm⟩
  refine ⟨⟨N.lister D J F T.cls, fun ω μ R => ?_, fun ω μ R => ?_, fun ω μ R e he => ?_⟩, rfl, fun μ => ?_⟩
  · simp only [Entry.lister, Tree.tr_relabel, Tree.tr_map, Tree.tr_logged, comp_id, List.length_map]
    exact (sub ω μ R).length_le.trans (hb ω μ R).1
  · simp only [Entry.lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, comp_id, List.length_map,
      ← List.countP_eq_length_filter, List.countP_map]
    exact (sub ω μ R).countP_le.trans (hb ω μ R).2
  · obtain ⟨⟨g, -, h1⟩, -, h3⟩ := (mem _ μ R e).1 he
    refine ⟨?_, h3⟩
    simp only [Entry.lister, Tree.tr_relabel, Tree.tr_map, Tree.tr_logged, comp_id]
    exact List.mem_map.2 ⟨_, h1, rfl⟩
  · refine pr_mono ?_
    rintro ⟨ω, R⟩ ⟨w, h1, h2, g, hg, hm⟩
    exact ⟨w, h1, h2, (mem _ μ R (w, R w)).2 ⟨⟨g, hg, N.clean_finds μ R D J g (N.init ω)
      (fun j hj => hD j g hj hg) w hm⟩, Convert.Moves.cls_ne h2, rfl⟩⟩

end Entry

theorem entry_walks_proof : EntryWalks := by
  intro n Ω Key St Msg M W Y C Z N j g hg hjg
  have p2 := N.connected.pos_dist_of_ne hjg
  have p3 := N.connected.pos_dist_of_ne hg
  refine ⟨fun i _ => by omega, fun hG hj h => ?_, fun hj i hi => by
    have := N.connected.pos_dist_of_ne (u := i) (v := j) fun e => hj (e ▸ hi)
    omega⟩
  have := h j hj
  rw [N.dist_adj (a := j) (b := g) (by rw [hG]; exact hjg), N.dist_adj (a := g) (b := N.coord) (by rw [hG]; exact hg)]
    at this
  simp at this

theorem entry_delays65_proof : EntryDelays65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ N D K q Q j g T σ η P B m m' μ μ' hinj hD hb hB hK0 hKq hQ hη
    hσ hom hbits
  obtain ⟨Λ, hΛ, hp⟩ := N.listing D K q (· = j) (· = g) T (by rintro _ _ rfl rfl; exact hD) hb
  refine ⟨Λ, hΛ, levels_proof.1 Ω _ M W Y C Z Cl _ K q Q Λ T (σ - η) μ μ' hinj (fun v => hB v.1) hK0 hKq
    hQ (sub_pos.2 hη) ?_ hbits⟩
  calc (m : ℝ) * (σ - η) = ∑ _i : Fin m, (σ - η) := by simp [mul_sub]
    _ ≤ _ := sum_le_sum fun i _ => ((sub_le_sub (hσ _) (hom _)).trans
      (N.someone_hashes D q _ _ _ fun ω R => (hb ω _ R).1)).trans (hp _)

theorem entry65_proof : Entry65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ N f D K q Q T σ η P B m m' sets μ μ' hinj hD hb hB hf hfn hK0 hKq
    hQ hη hσ hom hbits
  let G : Finset (Fin n) := univ.erase N.coord
  have hGn : G.card = n - 1 := by simp only [G, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hG : (G.card : ℝ) = n - 1 := by rw [hGn, Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (0 : ℝ) < n - 1 := by rw [← hG]; exact_mod_cast (by omega : 0 < G.card)
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  obtain ⟨F₀, hF₀⟩ : sets.Nonempty := powersetCard_nonempty.2 (by change f ≤ G.card; omega)
  let a : Finset (Fin n) → M → ℝ := fun F ν => N.hashes D (· ∈ F) (N.Moves D (N.outside F) T ν) ν
  have hsum : ∀ ν, sets.card * (f * (σ - η) / (n - 1)) ≤ ∑ F ∈ sets, a F ν := fun ν => by
    have h1 := (sub_le_sub (hσ ν) (hom ν)).trans (N.someone_hashes D q _ _ _
      fun ω R => (hb F₀ hF₀ ω _ R).1)
    calc sets.card * (f * (σ - η) / (n - 1)) = sets.card * f / (n - 1) * (σ - η) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    simp only [a, Entry.hashes, pr_eq]
    rw [← avg_mul_left, ← avg_sum]
    refine avg_mono fun x => ?_
    by_cases hx : ∃ w, (N.fmt (N.key x.1)).Lands x.2 (N.sig D ν x.1 x.2) w ∧
        (∀ F ∈ sets, N.Asks D (· ∈ F) ν x.1 x.2 w → N.Moves D (N.outside F) T ν x.1 x.2 w) ∧
        N.Asks D (· ≠ N.coord) ν x.1 x.2 w
    swap
    · rw [ind_neg hx, mul_zero]; exact sum_nonneg fun _ _ => ind_nonneg
    rw [ind_pos hx, mul_one]
    obtain ⟨w, hl, h2, g, hg, hm⟩ := hx
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
    have hc : (G.card : ℝ) * (sets.filter (g ∈ ·)).card = sets.card * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_holding G (mem_erase.2 ⟨hg, mem_univ _⟩) k
    calc (sets.card : ℝ) * ((k + 1 : ℕ) : ℝ) / (n - 1) = (sets.filter (g ∈ ·)).card := by
          rw [← hc, hG]; field_simp
      _ = ∑ F ∈ sets, ind (g ∈ F) := by
          rw [card_filter]; push_cast
          exact sum_congr rfl fun F _ => by unfold ind; split_ifs <;> rfl
      _ ≤ _ := sum_le_sum fun F hF => ind_mono fun h => ⟨w, hl, h2 F hF ⟨g, h, hm⟩, g, h, hm⟩
  obtain ⟨F, hF, hbest⟩ : ∃ F ∈ sets, m * (f * (σ - η) / (n - 1)) ≤ ∑ i, a F (μ i) := by
    refine exists_le_of_sum_le ⟨F₀, hF₀⟩ ?_
    rw [sum_const, nsmul_eq_mul, sum_comm]
    calc (sets.card : ℝ) * (m * (f * (σ - η) / (n - 1))) = ∑ _i : Fin m, sets.card * (f * (σ - η) / (n - 1)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i _ => hsum _
  obtain ⟨Λ, hΛ, hp⟩ := N.listing D K q (N.outside F) (· ∈ F) T
    (fun j g hj hg => hD j g hj.1 (mem_erase.1 ((mem_powersetCard.1 hF).1 hg)).1 fun e => hj.2 (e ▸ hg)) (hb F hF)
  exact ⟨F, hF, Λ, hΛ, levels_proof.1 Ω _ M W Y C Z Cl _ K q Q Λ T _ μ μ' hinj (fun v => hB v.1) hK0 hKq hQ
    (div_pos (mul_pos hf' (sub_pos.2 hη)) hn') (hbest.trans (sum_le_sum fun i _ => hp _)) hbits⟩

end LowerBounds.Rounds
