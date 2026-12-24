import RangeKeys.Witness.HashedStatement
import RangeKeys.Witness.ListsRun
import RangeKeys.Proof.HashedPlan
/-! # Proofs of the controls on names that are digests -/
noncomputable section
namespace RangeKeys.Hashed.Play
open Common ShortLived RangeKeys.Lists Classical Finset Function Witness
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α β : Type} {g : Functions B X} {a : Rho × Mat} {sk : Fin B.n → G.Γ.SK}

/-! ## Runs under fixed functions -/
abbrev Actor (B : Book G) (X : Full.Dealing G) := Prog (Move B X) Move.Reply
/-- The function for `H`, and the digest of a list. -/
abbrev hashAt (g : Functions B X) (x : Bytes) : Out := g (.inl (.h x))
abbrev listAt (g : Functions B X) (x : Members B ⊕ Bytes) : Dig := g (.inr (.list x))
section Hosts
variable {Q σ : Type} {R : Q → Type} {t : (x : Q) → σ → Upper B X (R x × σ)}
/-- The run of a program under the host `t` and fixed functions. -/
def sem (g : Functions B X) (t : (x : Q) → σ → Upper B X (R x × σ)) (sk : Fin B.n → G.Γ.SK) (p : Prog Q R α) (s : σ) : PMF (α × σ) :=
  fixed g ((p.serve t s).via (below sk))
theorem sem_bind (p : Prog Q R α) (f : α → Prog Q R β) (s) :
    sem g t sk (p >>= f) s = (sem g t sk p s).bind fun r => sem g t sk (f r.1) r.2 := by
  simp only [sem, serve_seq, Common.via_bind, Witness.fixed_bind]
theorem sem_then {p : Prog Q R α} {s x s'} (e : sem g t sk p s = .pure (x, s')) (f : α → Prog Q R β) :
    sem g t sk (p >>= f) s = sem g t sk (f x) s' := by rw [sem_bind, e, PMF.pure_bind]
theorem sem_each {I : σ → Prop} {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop}
    (h : ∀ k s, I s → ∀ r ∈ (sem g t sk (f k) s).support, I r.2 ∧ P k r.1) {s} (hs : I s) :
    ∀ r ∈ (sem g t sk (each n f) s).support, I r.2 ∧ ∀ k, P k (r.1 k) := by
  induction n generalizing s with
  | zero => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨hs, fun i => i.elim0⟩
  | succ n ih =>
    intro r hr
    rw [each_succ, sem_bind] at hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [sem_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e1, e2⟩ := ih (P := fun k => P k.succ) (fun k => h k.succ) (h 0 s hs x hx).1 y hy
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨e1, Fin.cases (h 0 s hs x hx).2 e2⟩
theorem sem_each_notes {I : σ → Prop} {M : Type} (log : σ → List M) {n : ℕ} {f : Fin n → Prog Q R α} {N : Fin n → M → Prop}
    (h : ∀ k s, I s → ∀ r ∈ (sem g t sk (f k) s).support, I r.2 ∧ log s ⊆ log r.2 ∧ ∃ m ∈ log r.2, N k m) {s} (hs : I s) :
    ∀ r ∈ (sem g t sk (each n f) s).support, log s ⊆ log r.2 ∧ ∀ k, ∃ m ∈ log r.2, N k m := by
  induction n generalizing s with
  | zero => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨List.Subset.refl _, fun i => i.elim0⟩
  | succ n ih =>
    intro r hr
    rw [each_succ, sem_bind] at hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [sem_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨a1, a2, m, a3, a4⟩ := h 0 s hs x hx
    obtain ⟨e1, e2⟩ := ih (N := fun k => N k.succ) (fun k => h k.succ) a1 y hy
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨List.Subset.trans a2 e1, Fin.cases ⟨m, e1 a3, a4⟩ e2⟩
theorem fixed_onH (p : P α) : fixed g (onH p) = fixed (hashAt g) p := fixed_via g (fun _ => rfl) p
theorem at_end {test : Test B} {𝒜 : (Rho × Mat) × (Fin B.n → G.Γ.PK) → Prog Q R (Forgery B)} {s₀ : σ} {mk : Forgery B → Prop → σ → β}
    {P : β → Prop} (h : ∀ k : Fin B.n → G.Γ.PK × G.Γ.SK, (∀ j, k j ∈ (fixed (hashAt g) G.Γ.keygen).support) →
      ∀ r ∈ (sem g t (fun j => (k j).2) (𝒜 (a, fun j => (k j).1)) s₀).support,
      ∀ ok ∈ (fixed (hashAt g) (test a (fun j => (k j).1) r.1 (listAt g (.inl r.1.L)))).support, P (mk r.1 ok r.2)) :
    At g P (do
      let k ← each B.n fun _ => onH G.Γ.keygen
      let y ← ((𝒜 (a, fun j => (k j).1)).serve t s₀).via (below fun j => (k j).2)
      let d : Dig ← call (Sum.inr (Name.list (.inl y.1.L)))
      pure (mk y.1 (← onH (test a (fun j => (k j).1) y.1 d)) y.2) : Code B X β) := by
  refine At.bind (P := fun k => ∀ j, k j ∈ (fixed (hashAt g) G.Γ.keygen).support) (fun k hk j => ?_) fun k hk =>
    At.bind (P := (· ∈ (sem g t (fun j => (k j).2) (𝒜 (a, fun j => (k j).1)) s₀).support)) (fun _ => id) fun r hr => ?_
  · rw [fixed_each', PMF.mem_support_iff, each_apply] at hk
    rw [← fixed_onH]; exact prod_ne_zero_iff.1 hk j (mem_univ j)
  · exact At.bind (g := g) (p := onH (test a (fun j => (k j).1) r.1 (listAt g (.inl r.1.L))))
      (P := fun ok => P (mk r.1 ok r.2)) (fun ok hok => h k hk r hr ok (fixed_onH (g := g) _ ▸ hok)) fun _ => At.pure
end Hosts
/-- The chance of `E` at the end of `p`, on a uniform matrix and random oracles. -/
abbrev rate (E : Rho × Mat → α → Prop) (p : Rho × Mat → Code B X α) : ℝ :=
  (lazy Point.law (do let a ← sample (unif (Rho × Mat)); E a <$> p a : Code B X Prop) (fun _ => none) True).toReal
theorem rate_one {E : Rho × Mat → α → Prop} {p : Rho × Mat → Code B X α} (h : ∀ g a, At g (E a) (p a)) : rate E p = 1 :=
  Control.sure_of_at _ fun g => At.any _ fun a => At.bind (h g a) fun _ u => At.pure u
theorem rate_zero {E : Rho × Mat → α → Prop} {p : Rho × Mat → Code B X α} (h : ∀ g a, At g (¬ E a ·) (p a)) : rate E p = 0 := by
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (by_contra fun ne => ?_))
  obtain ⟨g, -, u⟩ := exists_fixed _ _ _ ((PMF.mem_support_iff _ _).2 ne)
  exact At.any (P' := (¬ ·)) _ (fun a => At.bind (h g a) fun _ u => At.pure u) True u trivial
theorem rate_pos {E : Rho × Mat → α → Prop} {p : Rho × Mat → Code B X α} (g : Functions B X) (a : Rho × Mat)
    (h : At g (E a) (p a)) : 0 < rate E p := by
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Run.mem_lazy _ g (fun z => by
    rcases z with z | z
    · cases z <;> exact PMF.mem_support_uniformOfFintype _
    · exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ e => by cases e) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨e, he⟩ := (fixed g (p a)).support_nonempty
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨a, PMF.mem_support_uniformOfFintype _, ?_⟩
  have : True ∈ (fixed g (E a <$> p a)).support := by
    rw [Hop.fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨e, he, eq_true (h e he)⟩
  exact this
theorem fixed_signs (u : Front B) (j x pk terms o) (φ : Option G.Γ.Sig × Front B → α) : ∀ r ∈ (fixed g ((φ <$>
      signs (fun y => named (.list y)) (fun j m => call (Sum.inr (j, m))) u j x pk terms o : Upper B X _).via (below sk))).support,
    ∃ v ∈ (fixed (hashAt g) (G.Γ.sign (sk j) (B.str (listAt g x) pk terms))).support,
      r = φ (v, { u with signed := ⟨j, x, listAt g x, pk, terms, o⟩ :: u.signed }) := by
  intro r hr
  replace hr : r ∈ (fixed g ((φ <$> (·, { u with signed := ⟨j, x, listAt g x, pk, terms, o⟩ :: u.signed }) <$>
      (call (Sum.inr (j, B.str (listAt g x) pk terms)) : Upper B X _)).via (below sk))).support := hr
  rw [Common.via_map, Common.via_map, Common.via_call, Hop.fixed_map, Hop.fixed_map, below, fixed_onH] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact ⟨v, hv, rfl⟩
theorem sem_open (x : Start B) (s : State B) : sem g (host a) sk (call (Move.open x)) s =
    .pure ((), { s with toFront := s.begin (nameAt g x) x, clash := s.clash ∨ ∃ x' ∈ s.opened (nameAt g x), x' ≠ x }) := rfl
theorem begin_none {x : Start B} (h : x.1.Sound) (hm : 0 < B.most) (κ) :
    (Front.begin ⟨fun _ => none, []⟩ κ x).opened = update (fun _ => none) κ (some x) := by
  rw [Front.begin, if_pos ⟨rfl, h, by simpa using hm⟩]
theorem begin_empty {x : Start B} (h : x.1.Sound) (hm : 0 < B.most) (κ) :
    ((State.empty : State B).begin κ x).opened = update (fun _ => none) κ (some x) := begin_none h hm κ
/-- All but the notes of signed vouches stay. -/
def Still (s s' : State B) : Prop := s'.opened = s.opened ∧ s'.steps = s.steps ∧ s'.passed = s.passed ∧ s'.clash = s.clash
theorem at_last {test : Test B} {𝒜 : Adversary B X} {P : Last B → Prop}
    (h : ∀ k : Fin B.n → G.Γ.PK × G.Γ.SK, (∀ j, k j ∈ (fixed (hashAt g) G.Γ.keygen).support) →
      ∀ r ∈ (sem g (host a) (fun j => (k j).2) (𝒜 (a, fun j => (k j).1)) .empty).support,
      ∀ ok ∈ (fixed (hashAt g) (test a (fun j => (k j).1) r.1 (listAt g (.inl r.1.L)))).support, P ⟨r.1, ok, r.2⟩) :
    At g P (lastOf test a 𝒜) := at_end (mk := Last.mk) h
theorem agrees : Agrees := fun _ _ _ 𝒜 => by
  simp only [odds, chance, game, lastOf, _root_.map_bind, map_pure]; rfl
theorem odds_one {test : Test B} {E} {𝒜 : Adversary B X} (h : ∀ g a, At g (E a) (lastOf test a 𝒜)) : odds test E 𝒜 = 1 :=
  rate_one (p := (lastOf test · 𝒜)) h
theorem odds_zero {test : Test B} {E} {𝒜 : Adversary B X} (h : ∀ g a, At g (¬ E a ·) (lastOf test a 𝒜)) : odds test E 𝒜 = 0 :=
  rate_zero (p := (lastOf test · 𝒜)) h

/-! ## The verifier -/
variable {H : Bytes → Out} {pub : Fin B.n → G.Γ.PK} {f : Forgery B} {d : Dig}
theorem passes_eq : passes a pub f d = (f.L.Sound ∧ ·) <$> trusting a pub f d := by
  simp only [passes, trusting, _root_.map_bind, map_pure]
theorem trusting_cases {ok} (h : ok ∈ (fixed H (trusting a pub f d)).support) : ∃ card : Fin G.D → Prop,
    (∀ i, card i ∈ (fixed H ((f.L.1 (f.who i)).elim (pure True) fun j =>
      G.Γ.verify (pub j) (B.str d f.pk f.terms) (f.vouches i))).support) ∧
    ∃ l ∈ (fixed H (f.sigs.mapM (accepts call 55 f.pk f.msg) : P _)).support,
      ok = ((∀ i, card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧ ∀ b ∈ l, b) := by
  simp only [trusting, Witness.fixed_bind] at h
  obtain ⟨card, hc, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨l, hl, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  rw [fixed_each', PMF.mem_support_iff, each_apply] at hc
  exact ⟨card, fun i => prod_ne_zero_iff.1 hc i (mem_univ i), l, hl, (PMF.mem_support_pure_iff _ _).1 h⟩
theorem trusting_one {σ} (hs : f.sigs = [σ]) (hA : f.pk.A = a.2)
    (card : ∀ i j, f.L.1 (f.who i) = some j → fixed H (G.Γ.verify (pub j) (B.str d f.pk f.terms) (f.vouches i)) = .pure True)
    (sig : fixed H (accepts call 55 f.pk f.msg σ : P Prop) = .pure True) : ∀ ok ∈ (fixed H (trusting a pub f d)).support, ok := by
  intro ok h
  obtain ⟨c, hc, l, hl, rfl⟩ := trusting_cases h
  simp only [hs, List.mapM_cons, List.mapM_nil, Witness.fixed_bind, sig, PMF.pure_bind, Hop.fixed_pure] at hl
  rw [(PMF.mem_support_pure_iff _ _).1 hl, hs]
  refine ⟨fun i => ?_, fun _ => hA, List.nodup_singleton _, by simp⟩
  have := hc i
  cases e : f.L.1 (f.who i) with
  | none => rw [e] at this; exact (PMF.mem_support_pure_iff _ _).1 this ▸ trivial
  | some j => rw [e, Option.elim_some, card i j e] at this; exact (PMF.mem_support_pure_iff _ _).1 this ▸ trivial
theorem passes_cases {ok} (h : ok ∈ (fixed H (passes a pub f d)).support) :
    ∃ ok' ∈ (fixed H (trusting a pub f d)).support, ok = (f.L.Sound ∧ ok') := by
  rw [passes_eq, Hop.fixed_map] at h
  obtain ⟨ok', u, e⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨ok', u, e.symm⟩
theorem some_honest {L : Members B} (h : L.Sound) (who : Fin G.D ↪ Party G) : ∃ i j, L.1 (who i) = some j := by
  by_contra c
  have : univ.map who ⊆ L.bad := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact mem_filter.2 ⟨mem_univ _, Option.eq_none_iff_forall_ne_some.2 fun j e => c ⟨i, j, e⟩⟩
  have := (card_le_card this).trans h.1
  rw [card_map, card_univ, Fintype.card_fin] at this
  exact Nat.not_succ_le_self _ this
theorem passes_fails {σ : G.Γ.Sig} (bad : Fails σ) (e : ∀ i, f.vouches i = σ) : ∀ ok ∈ (fixed H (passes a pub f d)).support, ¬ ok := by
  intro ok h z
  obtain ⟨ok', h', rfl⟩ := passes_cases h
  obtain ⟨c, hc, l, -, rfl⟩ := trusting_cases h'
  obtain ⟨i, j, u⟩ := some_honest z.1 f.who
  have := hc i
  rw [u, Option.elim_some, e, bad] at this
  exact (PMF.mem_support_pure_iff _ _).1 this ▸ z.2.1 i
theorem held_empty {s : State B} (h : s.passed = ∅) : s.held a f = ∅ :=
  filter_eq_empty_iff.2 fun _ _ z => by rw [h] at z; exact z.1

/-! ## The key 0 -/
/-- The output of `stranger`. -/
def strange (H : Bytes → Out) (a : Rho × Mat) (L : Members B) (who : Fin G.D ↪ Party G) (σ : Fin G.D → G.Γ.Sig) : Forgery B :=
  ⟨L, [], ⟨a.1, a.2, 0⟩, who, σ, [], [⟨take 48 (H (take 64 (H (take 64 (H (⟨a.1, a.2, 0⟩ : PK).encode) ++ [])) ++ w1Encode 0)), 0, 0⟩]⟩
theorem sem_stranger (L : Members B) (who σ pub s) :
    sem g (host a) sk (stranger L who σ (a, pub)) s = .pure (strange (hashAt g) a L who σ, s) := rfl
theorem strange_passes {L : Members B} {who σ}
    (card : ∀ i j, L.1 (who i) = some j → fixed H (G.Γ.verify (pub j) (B.str d ⟨a.1, a.2, 0⟩ []) (σ i)) = .pure True) :
    ∀ ok ∈ (fixed H (trusting a pub (strange H a L who σ) d)).support, ok := by
  refine trusting_one rfl rfl card ?_
  refine (Nilas.fixed_accepts ..).trans (congrArg PMF.pure (eq_true ⟨⟨?_, ?_⟩, by simp [weight]⟩))
  · rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
  · exact congrArg (fun w => take 48 (H (_ ++ w1Encode w))) ((w1At_zero a _ (H _)).symm.trans (w1At_eq ..))
theorem wins_idle {L : Members B} {who σ} {ok : Prop} {s : State B} (h : s.passed = ∅) (z : ok) :
    Wins a ⟨strange H a L who σ, ok, s⟩ := .inl ⟨z, by rw [held_empty h]; exact Nat.one_pos⟩
theorem unbound : Unbound := by
  intro G B X L who σ 𝒜
  refine ⟨⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ _ => le_rfl⟩,
    fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨(le_rfl : 1 ≤ 1), fun _ => trivial⟩⟩⟩,
    fun hL all => ?_, fun bad => ?_⟩ <;> rw [← agrees]
  · refine odds_one fun g a => at_last fun k _ r hr ok hok => ?_
    rw [sem_stranger] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    obtain ⟨ok', h, rfl⟩ := passes_cases hok
    exact wins_idle rfl ⟨hL, strange_passes (fun _ _ _ => by rw [all]; rfl) ok' h⟩
  · refine odds_zero fun g a => at_last fun k _ r hr ok hok => ?_
    rw [sem_stranger] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact fun z => z.elim (fun z => passes_fails bad (fun _ => rfl) ok hok z.1) id

/-! ## Vouches outside sessions -/
theorem sem_borrower {L : Members B} {x who σ₀ pub} : ∀ r ∈ (sem g (host a) sk (borrower L x who σ₀ (a, pub)) .empty).support,
    Still .empty r.2 ∧ ∃ σ : Fin G.D → Option G.Γ.Sig, r.1 = strange (hashAt g) a L who (fun k => (σ k).getD σ₀) ∧
      ∀ k, (¬ Foreign x → σ k = none) ∧ (Foreign x → ∀ j, L.1 (who k) = some j →
        σ k ∈ (fixed (hashAt g) (G.Γ.sign (sk j) (B.str (listAt g x) ⟨a.1, a.2, 0⟩ []))).support) := by
  intro r hr
  rw [borrower, sem_bind] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rw [sem_stranger] at hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  refine (sem_each (I := Still .empty) (P := fun k o => (¬ Foreign x → o = none) ∧ (Foreign x → ∀ j, L.1 (who k) = some j →
    o ∈ (fixed (hashAt g) (G.Γ.sign (sk j) (B.str (listAt g x) ⟨a.1, a.2, 0⟩ []))).support)) (fun k s hs r hr => ?_)
    ⟨rfl, rfl, rfl, rfl⟩ y hy).imp_right fun u => ⟨y.1, rfl, u⟩
  cases e : L.1 (who k) with
  | none =>
    rw [e] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨hs, fun _ => rfl, fun _ _ c => nomatch c⟩
  | some j =>
    rw [e, Option.elim_some, sem, serve_call, host] at hr
    by_cases c : Foreign x
    · rw [if_pos c] at hr
      obtain ⟨v, u, rfl⟩ := fixed_signs _ j x _ _ _ _ r hr
      exact ⟨hs, fun z => absurd c z, fun _ _ z => Option.some.inj z ▸ u⟩
    · rw [if_neg c] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨hs, fun _ => rfl, fun z => absurd z c⟩
theorem borrowed : Borrowed := by
  intro G B X L who σ₀ well 𝒜
  have good (g : Functions B X) (a : Rho × Mat) {x} (c : Foreign x) {d} (e : B.str (listAt g x) = B.str d)
      {k : Fin B.n → G.Γ.PK × G.Γ.SK} (hk : ∀ j, k j ∈ (fixed (hashAt g) G.Γ.keygen).support) {σ : Fin G.D → Option G.Γ.Sig}
      (u : ∀ i, (¬ Foreign x → σ i = none) ∧ (Foreign x → ∀ j, L.1 (who i) = some j →
        σ i ∈ (fixed (hashAt g) (G.Γ.sign (k j).2 (B.str (listAt g x) ⟨a.1, a.2, 0⟩ []))).support)) :
      ∀ ok ∈ (fixed (hashAt g) (trusting a (fun j => (k j).1) (strange (hashAt g) a L who fun i => (σ i).getD σ₀) d)).support, ok :=
    strange_passes fun i j z => by
      obtain ⟨s, e1, e2⟩ := well _ _ (hk j) _ _ ((u i).2 c j z)
      rw [e1, ← e]; exact e2
  refine ⟨fun hL => ⟨?_, ?_⟩, fun hL => ⟨fun drop y => ?_, fun bad => ?_⟩⟩
  · refine odds_one fun g a => at_last fun k hk ⟨f, s⟩ hr ok hok => ?_
    obtain ⟨st, σ, rfl, u⟩ := sem_borrower _ hr
    exact wins_idle st.2.2.1 (good g a (x := .inl L) (fun _ e => Sum.inl.inj e ▸ hL) rfl hk u ok hok)
  · rw [← agrees]
    refine odds_zero fun g a => at_last fun k hk ⟨f, s⟩ hr ok hok => ?_
    obtain ⟨st, σ, rfl, u⟩ := sem_borrower _ hr
    obtain ⟨ok', h, rfl⟩ := passes_cases hok
    exact fun z => z.elim (fun z => hL z.1.1) st.2.2.2.mp
  · rw [← agrees]
    refine odds_one fun g a => at_last fun k hk ⟨f, s⟩ hr ok hok => ?_
    obtain ⟨st, σ, rfl, u⟩ := sem_borrower _ hr
    obtain ⟨ok', h, rfl⟩ := passes_cases hok
    exact wins_idle st.2.2.1 ⟨hL, good g a (x := .inr y) (fun _ e => nomatch e) (drop _ _) hk u ok' h⟩
  · rw [← agrees]
    refine odds_zero fun g a => at_last fun k hk ⟨f, s⟩ hr ok hok => ?_
    obtain ⟨st, σ, rfl, u⟩ := sem_borrower _ hr
    refine fun z => z.elim (fun z => passes_fails bad (fun i => ?_) ok hok z.1) st.2.2.2.mp
    show (σ i).getD σ₀ = σ₀
    rw [(u i).1 fun c => c L rfl hL]; rfl

/-! ## Terms -/
theorem host_opened {p : Start B → Prop} (x : Move B X) (s : State B) (hx : opens p x = false)
    (hs : ∀ κ y, s.opened κ = some y → ¬ p y) : Leaves (fun r => ∀ κ y, r.2.opened κ = some y → ¬ p y) (host a x s) := by
  cases x with
  | hash | commit | draw | name => exact RangeKeys.leaves_map _ fun _ => hs
  | «open» x =>
    intro _ d κ y
    show (s.begin (B.index d) x).opened κ = some y → _
    unfold Front.begin; split
    · by_cases q : κ = B.index d
      · subst q; intro e; obtain rfl : x = y := by simpa using e
        simpa [opens] using hx
      · exact fun e => hs κ y (by simpa [q] using e)
    · exact hs κ y
  | turn κ S t => simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => hs, hs]
  | vouch κ i pk =>
    simp only [host]; split
    · split; exacts [fun _ _ => hs, hs]
    · exact hs
  | other j x pk terms => simp only [host]; split; exacts [fun _ _ => hs, hs]
  | sign j m => simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => hs, hs]
theorem termsNeeded : TermsNeeded := by
  intro G B X drop terms 𝒜 never
  rw [← agrees]
  refine congrArg (fun p => (lazy Point.law p (fun _ => none) True).toReal) (congrArg (Prog.bind _) (funext fun a => ?_))
  simp only [lastOf, _root_.map_bind, map_pure, retermed, serve_map, Common.via_map, bind_map_left]
  refine congrArg (Prog.bind _) (funext fun k => ?_)
  have inv := Control.serve_never (host_opened (a := a) (p := (·.2.1 = terms))) (never (a, fun j => (k j).1)) (s := .empty)
    fun _ _ e => nomatch e
  refine Control.bind_congr_leaves (leaves_via inv _) fun y hy => congrArg (Prog.bind _) (funext fun d => ?_)
  have e : passes a (fun j => (k j).1) { y.1 with terms := terms } d = passes a (fun j => (k j).1) y.1 d := by
    simp only [passes, drop d y.1.pk terms y.1.terms]
  have z : y.2.held a { y.1 with terms := terms } = ∅ := filter_eq_empty_iff.2 fun _ _ ⟨_, κ, more, o, _⟩ => hy κ _ o rfl
  rw [e]
  refine congrArg (Prog.bind _) (funext fun ok => congrArg pure ?_)
  simp only [Wins, z, card_empty, List.length_pos_iff]

/-! ## Two sessions under one name -/
theorem lazy_sure {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} {T : Tab V} {b : α}
    (h : ∀ g, (∀ z v, T z = some v → g z = v) → At g (· = b) p) : lazy ν p T = .pure b := by
  have h1 : (lazy ν p T).support = {b} := (Set.Nonempty.subset_singleton_iff (PMF.support_nonempty _)).1 fun x hx =>
    let ⟨g, u, v⟩ := exists_fixed _ _ _ hx; h g u x v
  ext x
  by_cases c : x = b
  · rw [c, (PMF.apply_eq_one_iff _ _).2 h1, PMF.pure_apply_self]
  · rw [(PMF.apply_eq_zero_iff _ _).2 (h1 ▸ c), PMF.pure_apply_of_ne _ _ c]
theorem clashes : Clashes := by
  intro G B X L y y' f hL hm ne hf
  let z₀ : Point B X := .inr (.list (.inl L))
  let z (d : Dig) (y : Bytes × Bytes) : Point B X := .inr (.session (d, y))
  let put (T : Tab (Point.Ans (B := B) (X := X))) (z : Point B X) (v : z.Ans) : Tab Point.Ans :=
    @update _ _ (fun a b => propDecidable (a = b)) T z (some v)
  have here (T z v) : put T z v z = some v := @update_self _ _ (fun a b => propDecidable (a = b)) ..
  have off (T z v y) (c : y ≠ z) : put T z v y = T y := @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ c ..
  let T (d v v' : Dig) := put (put (put (fun _ => none) z₀ d) (z d y) v) (z d y') v'
  have n1 (d y) : z d y ≠ z₀ := fun e => nomatch Sum.inr.inj e
  have n2 (d) : z d y' ≠ z d y := fun e => ne (by simpa [z] using e.symm)
  have sure (d v v' : Dig) : lazy Point.law (game (twice (X := X) (L, y) (L, y') f)) (T d v v') = .pure (v = v') := by
    refine lazy_sure _ fun g u => ?_
    have e0 : g z₀ = d := u _ _ ((off _ _ _ _ (n1 _ _).symm).trans ((off _ _ _ _ (n1 _ _).symm).trans (here ..)))
    have e1 : g (z d y) = v := u _ _ ((off _ _ _ _ (n2 d).symm).trans (here ..))
    have e2 : g (z d y') = v' := u _ _ (here ..)
    have k1 : nameAt g (L, y) = B.index v := by rw [← e1, ← e0]; rfl
    have k2 : nameAt g (L, y') = B.index v' := by rw [← e2, ← e0]; rfl
    have : game (twice (X := X) (L, y) (L, y') f) =
        sample (unif (Rho × Mat)) >>= fun a => Wins a <$> lastOf passes a (twice (X := X) (L, y) (L, y') f) := by
      simp only [game, lastOf, _root_.map_bind, map_pure]; rfl
    rw [this]
    refine At.any _ fun a => At.bind (P := fun e => Wins a e = (v = v')) (at_last fun k _ r hr ok _ => ?_) fun _ u => At.pure u
    rw [twice, sem_then (sem_open ..), sem_then (sem_open ..)] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    simp only [Wins, hf, k1, k2, begin_empty (x := (L, y)) hL hm]
    by_cases c : v = v'
    · subst c; simp [ne]
    · simp [c, update_of_ne (B.index.injective.ne (Ne.symm c)), State.empty]
  have all : lazy Point.law (game (twice (X := X) (L, y) (L, y') f)) (fun _ => none) =
      (unif Dig).bind fun _ => (unif Dig).bind fun v => (unif Dig).bind fun v' => .pure (v = v') := by
    refine (fill _ (z := z₀) rfl).symm.trans (congrArg _ (funext fun d => ?_))
    refine (fill _ (z := z d y) (off _ z₀ d _ (n1 _ _))).symm.trans (congrArg _ (funext fun v => ?_))
    refine (fill _ (z := z d y') ((off _ (z d y) v _ (n2 d)).trans (off _ z₀ d _ (n1 _ _)))).symm.trans ?_
    exact congrArg _ (funext fun v' => sure d v v')
  have one (v : Dig) : ((unif Dig).bind fun v' => PMF.pure (v = v')) True = (2 ^ 512)⁻¹ := by
    rw [PMF.bind_apply, tsum_eq_single v fun v' c => by simp [c.symm], PMF.uniformOfFintype_apply, card_Dig]; simp
  rw [chance, all, PMF.bind_const, PMF.bind_apply]
  simp only [one, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]
theorem opens_name : Opens := by
  intro G B X x hx hm g a sk r hr
  replace hr : r ∈ (sem g (host a) sk _ .empty).support := hr
  rw [sem_then (sem_open ..)] at hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨rfl, (congrFun (begin_empty hx hm _) _).trans (update_self ..), by simp [State.empty]⟩
end RangeKeys.Hashed.Play
