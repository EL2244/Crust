import Nunatak.Engine.Keygen.Proof.Coupling.Deliver
/-! # The coupling of the two games over one table

For each value `x` of what the runs fix by their end, the two games are coupled ask by ask until the simulator's game leaves
`x`, forges a keyed hash or passes a false statement. At the end exactly one `x` fits each game, and the chances add up. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

theorem mean_le_of_cond {α β C : Type} (μ : PMF α) (ν : PMF β) (P : C → α → Prop) (P' : C → β → Prop)
    (hex : ∀ a, ∃ c, P c a) (huniq : ∀ b c c', P' c b → P' c' b → c = c') (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞)
    (h : ∀ c, mean μ (fun a => ind (P c a) * F a) ≤ mean ν fun b => ind (P' c b) * F' b) : mean μ F ≤ mean ν F' := by
  have e : ∀ {γ : Type} (p : PMF γ) (g : C → γ → ℝ≥0∞), mean p (fun a => ∑' c, g c a) = ∑' c, mean p (g c) := fun p g => by
    unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
  calc mean μ F ≤ mean μ fun a => ∑' c, ind (P c a) * F a := mean_mono _ fun a _ => by
        obtain ⟨c, hc⟩ := hex a
        exact le_trans (by rw [ind_pos hc, one_mul]) (ENNReal.le_tsum c)
    _ ≤ mean ν fun b => ∑' c, ind (P' c b) * F' b := by rw [e, e]; exact ENNReal.tsum_le_tsum h
    _ ≤ mean ν F' := mean_mono _ fun b _ => by
        by_cases hb : ∃ c, P' c b
        · obtain ⟨c, hc⟩ := hb
          rw [tsum_eq_single c fun c' h' => by rw [ind_neg fun h => h' (huniq b _ _ h hc), zero_mul], ind_pos hc, one_mul]
        · simp [fun c => ind_neg (not_exists.1 hb c)]

variable {G : FieldQ} {κ : Kem} {Yb : Type} (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

/-- What the states of a run fix: its roles, the names and keys formed, and a corrupt dealer's dealing. -/
def baseOf : Option (Run G κ Yb) → Roles × (Party → Option (Str64 × (Party → Str32))) × Option Dealt
  | none => (Equiv.refl _, fun _ => none, none)
  | some r => (r.roles, fun i => if i ≠ c ∧ 3 ≤ (r.party i).stage then some ((r.party i).sid, (r.party i).keys) else none,
      if c = r.roles 0 then A.dealtTwoAtE₂ (r.party (r.roles 2)) else none)
/-- The runs and the table end with the values `x`. -/
def EndsIn (x : ℕ → Ctx G) (s : List (Run G κ Yb)) (T : Table G κ Yb) : Prop :=
  ∀ k, (x k).base = baseOf c s[k]? ∧ (x k).Reads F c T k
theorem exists_endsIn (s : List (Run G κ Yb)) (T : Table G κ Yb) : ∃ x, EndsIn F c x s T := by
  choose y h using fun k => exists_reads F c (⟨(baseOf c s[k]?).1, (baseOf c s[k]?).2.1, (baseOf c s[k]?).2.2, 0, 0,
    fun _ => ⟨0, 0, 0, 0⟩⟩ : Ctx G) T k
  exact ⟨y, h⟩
theorem endsIn_unique {x y : ℕ → Ctx G} {s : List (Run G κ Yb)} {T : Table G κ Yb} (a : EndsIn F c x s T) (b : EndsIn F c y s T) :
    x = y := funext fun k => reads_unique F c ((a k).1.trans (b k).1.symm) (b k).2 (a k).2
theorem fits_of_base {y : Ctx G} {r : Run G κ Yb} (h : y.base = baseOf c (some r)) : Fits c y r := by
  simp only [Ctx.base, baseOf, Prod.mk.injEq] at h
  exact ⟨h.1.symm, fun i hi h3 => by rw [h.2.1]; exact if_pos ⟨hi, h3⟩, fun hc o e => by rw [h.2.2, if_pos hc, e]⟩
theorem Core.base {y : Ctx G} {k N} {T T' : Table G κ Yb} {r r' : Run G κ Yb} (C : Core F c expandA y k N T T' r r') :
    baseOf c (some r') = baseOf c (some r) := by
  simp only [baseOf, C.roles, C.stage]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
  · dsimp only; split_ifs with h
    · rw [(C.keyed i h.2).1, (C.keyed i h.2).2]
    · rfl
  · dsimp only; split_ifs with h
    · unfold A.dealtTwoAtE₂; rw [C.good.roles, C.good'.roles, C.roles, ← h, C.gotc]
    · rfl

/-- Every run meets `Good`. -/
def AllGood (s : List (Run G κ Yb)) (T : Table G κ Yb) : Prop := ∀ k r, s[k]? = some r → Good c T k r
/-- The simulator's game has left the values `x`, forged a keyed hash or passed a false statement. -/
def Dead (x : ℕ → Ctx G) (u : List (Run G κ Yb) × Table G κ Yb) : Prop :=
  AllGood c u.1 u.2 ∧ (DeadT F c x u.2 ∨ (∃ k r, u.1[k]? = some r ∧ ¬ Fits c (x k) r) ∨ FalseIn F c u.1 u.2)
/-- The relation between the states of the two games. -/
structure Both (x : ℕ → Ctx G) (u : List (Run G κ Yb) × Table G κ Yb)
    (u' : (List (SRun G κ Yb) × (ℕ → IRun Yb)) × Table G κ Yb) : Prop where
  tab : TabRel F c x u.2 u'.2
  len : u'.1.1.length = u.1.length
  runs : ∀ k r sr, u.1[k]? = some r → u'.1.1[k]? = some sr → RunRel F c expandA (x k) k u.2 u'.2 r sr (u'.1.2 k) none
  beyond : ∀ k, u.1.length ≤ k → (u'.1.2 k).named = none ∧ ∀ i, (u'.1.2 k).kept i = false

variable {F c expandA}
theorem Both.right {x : ℕ → Ctx G} {u u'} (B : Both (κ := κ) F c expandA x u u') {k : ℕ} {r} (h : u.1[k]? = some r) :
    ∃ sr, u'.1.1[k]? = some sr := by
  have := (List.getElem?_eq_some_iff.1 h).1
  exact ⟨_, List.getElem?_eq_getElem (B.len ▸ this)⟩
theorem Both.good {x : ℕ → Ctx G} {u u'} (B : Both (κ := κ) F c expandA x u u') : AllGood c u.1 u.2 := fun k r h => by
  obtain ⟨sr, h'⟩ := B.right h; exact (B.runs k r sr h h').core.good
theorem Both.none {x : ℕ → Ctx G} {u u'} (B : Both (κ := κ) F c expandA x u u') {k : ℕ} (h : u.1[k]? = none) :
    u'.1.1[k]? = none := by rw [List.getElem?_eq_none_iff] at *; rw [B.len]; exact h

variable [Fintype Yb] [Nonempty Yb]

theorem mem_draw {Q : Type} {R : Q → Type} {σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {roles : Roles} {s : σ}
    {o : Run G κ Yb × σ} (ho : o ∈ (lawWith h (Run.draw roles) s).support) : o.2 = s ∧ ∃ (fresh : Party → Str32) (coins : Party → Party → κ.Coins) (key : Str32),
      o.1 = ⟨roles, coins, fun i => .init i roles (fresh i), key, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩ := by
  unfold Run.draw at ho
  simp only [lawWith_sample_seq, lawWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨f, -, co, -, k, -, rfl⟩ := ho
  exact ⟨rfl, f, co, k, rfl⟩

/-- An ask in the simulator's game keeps `Good`, and each run goes on. -/
theorem simHost_step (y : Call G κ ⊕ Ask G κ Yb) {s : List (Run G κ Yb)} {T : Table G κ Yb} (g : AllGood c s T) :
    ∀ o ∈ (lawWith table (simHost F c expandA y s) T).support, AllGood c o.1.2 o.2 ∧
      ∀ (k : ℕ) (r : Run G κ Yb), s[k]? = some r → ∃ r₁, o.1.2[k]? = some r₁ ∧ Later r r₁ := by
  intro o ho
  have e := run_extends _ _ _ _ o ho
  have same : o.1.2 = s → AllGood c o.1.2 o.2 ∧ ∀ (k : ℕ) (r : Run G κ Yb), s[k]? = some r → ∃ r₁, o.1.2[k]? = some r₁ ∧ Later r r₁ :=
    fun h => by rw [h]; exact ⟨fun k r h => (g k r h).mono e, fun k r h => ⟨r, h, Later.refl r⟩⟩
  rcases y with y | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, y⟩ | ⟨k, i⟩ <;> simp only [simHost] at ho
  · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 ho; exact same rfl
  · obtain ⟨a, ha, ho⟩ := mem_lawWith_seq.1 ho
    obtain ⟨-, fr, co, ke, ea⟩ := mem_draw ha
    rw [mem_lawWith_pure.1 ho] at e ⊢
    refine ⟨fun k r h => ?_, fun k r h => ⟨r, ?_, Later.refl r⟩⟩
    · rcases lt_or_ge k s.length with l | l
      · rw [List.getElem?_append_left l] at h; exact (g k r h).mono e
      · rw [List.getElem?_append_right l, List.getElem?_singleton] at h
        split_ifs at h; cases h; rw [ea]; exact Good.init ..
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  · split at ho
    · exact same (by rw [mem_lawWith_pure.1 ho])
    rename_i r hr
    split_ifs at ho with h
    · exact same (by rw [mem_lawWith_pure.1 ho])
    obtain ⟨a, ha, ho⟩ := mem_lawWith_seq.1 ho
    rw [mem_lawWith_pure.1 ho] at e ⊢
    have l := (List.getElem?_eq_some_iff.1 hr).1
    refine ⟨fun k' r' h' => ?_, fun k' r' h' => ?_⟩
    · by_cases ek : k = k'
      · subst ek; rw [List.getElem?_set_self l] at h'; cases h'
        exact (g k r hr).step F expandA (not_or.1 h).1 false _ bad honest a ha
      · rw [List.getElem?_set_ne ek] at h'; exact (g k' r' h').mono e
    · by_cases ek : k = k'
      · subst ek; rw [hr] at h'; cases h'
        exact ⟨_, List.getElem?_set_self l,
          Later.after (g k r hr) (lawWith_leaves (leaves_pStep F c expandA false k r i _ _) _ a ha) _⟩
      · exact ⟨r', by rw [List.getElem?_set_ne ek]; exact h', Later.refl r'⟩
  · exact same (by rw [mem_lawWith_pure.1 ho])
  · split at ho
    · exact same (by rw [mem_lawWith_pure.1 ho])
    split_ifs at ho
    · exact same (by rw [mem_lawWith_pure.1 ho])
    · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 ho; exact same rfl
    · exact same (by rw [mem_lawWith_pure.1 ho])
  · exact same (by rw [mem_lawWith_pure.1 ho])

theorem dead_sticky (x : ℕ → Ctx G) : Sticky (under table (simHost (κ := κ) F c expandA)) (Dead F c x) := by
  rintro y ⟨s, T⟩ ⟨g, d⟩ _ hr
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨g', l⟩ := simHost_step y g o ho
  have e := run_extends _ _ _ _ o ho
  refine ⟨g', d.imp (fun d => d.mono F c x e) (Or.imp ?_ ?_)⟩
  · rintro ⟨k, r, h, n⟩
    obtain ⟨r₁, h₁, l⟩ := l k r h
    exact ⟨k, r₁, h₁, fun f => n (f.earlier l)⟩
  · rintro ⟨k, r, h, p, n⟩
    obtain ⟨r₁, h₁, l⟩ := l k r h
    exact ⟨k, r₁, h₁, false_later (g k r h) l e p n⟩

theorem Both.mono {x : ℕ → Ctx G} {s s' T T' U U'} (B : Both (κ := κ) F c expandA x (s, T) (s', T')) (e : Extends T U)
    (e' : Extends T' U') (R : TabRel F c x U U') : Both F c expandA x (s, U) (s', U') :=
  ⟨R, B.len, fun k r sr h h' => (B.runs k r sr h h').mono e e', B.beyond⟩

/-- Each ask is answered alike in both games. -/
theorem until_host (hE : 2 ^ 16 < Fintype.card G.E) {x : ℕ → Ctx G} (y : Call G κ ⊕ Ask G κ Yb) {s : List (Run G κ Yb)}
    {s' : List (SRun G κ Yb) × (ℕ → IRun Yb)} {T T' : Table G κ Yb} (B : Both F c expandA x (s, T) (s', T'))
    (f : ∀ (k : ℕ) (r : Run G κ Yb), s[k]? = some r → Fits c (x k) r) (hf : ¬ FalseIn F c s T) :
    Until table table (DeadT F c x) (fun o o' => (∃ (k : ℕ) (r : Run G κ Yb), o.1.2[k]? = some r ∧ ¬ Fits c (x k) r) ∨
      (o.1.1 = o'.1.1 ∧ Both F c expandA x (o.1.2, o.2) (o'.1.2, o'.2)))
      (simHost F c expandA y s) T (idealHost' F c expandA true y s') T' := by
  have D := deadT_sticky (κ := κ) F c x
  rcases y with y | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, y⟩ | ⟨k, i⟩ <;> simp only [simHost, idealHost']
  · exact Until.map ((until_shared hE B.tab (z := .pub y) trivial).mono_support fun o ho o' ho' _ ⟨e, R⟩ =>
      Or.inr ⟨e, B.mono (run_extends _ _ _ _ o ho) (run_extends _ _ _ _ o' ho') R⟩)
  · refine Until.bind D (Rel := fun o o' => o.1 = o'.1 ∧ o.2 = T ∧ o'.2 = T' ∧ o ∈ (lawWith table (Run.draw roles) T).support)
      ?_ fun o o' _ ho => Until.pure (Or.inr ⟨trivial, ?_⟩)
    · refine Until.mono_support (Rel := fun o o' => o.1 = o'.1) ?_ fun o ho o' ho' _ e =>
        ⟨e, (mem_draw ho).1, (mem_draw ho').1, ho⟩
      unfold Run.draw
      refine Until.bind D (Rel := fun o o' => o.1 = o'.1) (Until.sample (Joint.refl _ fun _ _ => rfl)) fun _ _ _ e => ?_
      rw [e]
      refine Until.bind D (Rel := fun o o' => o.1 = o'.1) (Until.sample (Joint.refl _ fun _ _ => rfl)) fun _ _ _ e => ?_
      rw [e]
      refine Until.bind D (Rel := fun o o' => o.1 = o'.1) (Until.sample (Joint.refl _ fun _ _ => rfl)) fun _ _ _ e => ?_
      rw [e]
      exact Until.pure rfl
    obtain ⟨e1, e2, e3, ho⟩ := ho
    obtain ⟨-, fr, co, ke, ea⟩ := mem_draw ho
    rw [e2, e3, ← e1, ea]
    have hl : s'.1.length = s.length := B.len
    refine ⟨B.tab, by simp [hl], fun k r sr h h' => ?_, fun k l => B.beyond k (by simp at l ⊢; omega)⟩
    rcases lt_or_ge k s.length with l | l
    · rw [List.getElem?_append_left l] at h; rw [List.getElem?_append_left (hl ▸ l)] at h'; exact B.runs k r sr h h'
    rw [List.getElem?_append_right l, List.getElem?_singleton] at h
    rw [List.getElem?_append_right (hl ▸ l), List.getElem?_singleton, hl] at h'
    split_ifs at h h'; cases h; cases h'
    obtain ⟨b1, b2⟩ := B.beyond k l
    exact ⟨⟨Good.init .., Good.init .., rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => .none⟩,
      fun _ => ⟨b1, fun _ _ => Nat.zero_le _, nofun⟩, nofun, fun j _ => ⟨b2 j, (idealShare_none (b2 j)).symm⟩⟩
  · rcases hr : s[k]? with _ | r
    · rw [B.none hr]; exact Until.pure (Or.inr ⟨rfl, B⟩)
    obtain ⟨sr, hr'⟩ := B.right hr
    have R := B.runs k r sr hr hr'
    rw [hr']; dsimp only
    have hd : (sr.run.party i).done ↔ (r.party i).done := by rw [PState.done, PState.done, R.core.stage, R.core.stopped]
    by_cases h : i = c ∨ (r.party i).done
    · rw [if_pos h, if_pos (by rw [hd]; exact h)]; exact Until.pure (Or.inr ⟨rfl, B⟩)
    rw [if_neg h, if_neg (by rw [hd]; exact h)]
    have l := (List.getElem?_eq_some_iff.1 hr).1
    have l' := (List.getElem?_eq_some_iff.1 hr').1
    refine Until.of_law ((until_deliver hE R B.tab (f k r hr) (fun hp => not_not.1 fun n => hf ⟨k, r, hr, hp, n⟩) (not_or.1 h).1
      (not_or.1 h).2 bad honest (fun o => (o.map fun x => showAll c x.1, s.set k (r.after i (r.party i).stage o)))
      fun a o => (o.map fun x => showAll c x.1, (s'.1.set k { a.1 with run := sr.run.after i (sr.run.party i).stage o },
        update s'.2 k (keepIf a.2 i o)))).mono_support fun o ho o' ho' _ ⟨a, a', b, e, e', h⟩ => ?_) rfl (by split_ifs <;> rfl)
    rw [e, e']
    refine h.imp (fun n => ⟨k, _, List.getElem?_set_self l, n⟩) fun ⟨RT, hs, R'⟩ => ⟨hs, RT, by simpa using B.len,
      fun k' r' sr' h₁ h₂ => ?_, fun k' l₁ => ?_⟩
    · by_cases ek : k = k'
      · subst ek
        rw [List.getElem?_set_self l] at h₁; rw [List.getElem?_set_self l'] at h₂
        cases h₁; cases h₂; simpa using R'
      · rw [List.getElem?_set_ne ek] at h₁ h₂
        simpa [update_of_ne (Ne.symm ek)] using
          (B.runs k' r' sr' h₁ h₂).mono (run_extends _ _ _ _ o ho) (run_extends _ _ _ _ o' ho')
    · have l₂ : s.length ≤ k' := by simpa using l₁
      have : k' ≠ k := by omega
      simpa [update_of_ne this] using B.beyond k' l₂
  · refine Until.pure (Or.inr ⟨?_, B⟩)
    dsimp only; split_ifs with h
    · rfl
    rcases hr : s[k]? with _ | r
    · exact (idealShare_none ((B.beyond k (List.getElem?_eq_none_iff.1 hr)).2 i)).symm
    · obtain ⟨sr, hr'⟩ := B.right hr; exact ((B.runs k r sr hr hr').kept i h).2
  · rcases hr : s[k]? with _ | r
    · rw [(B.beyond k (List.getElem?_eq_none_iff.1 hr)).1]; exact Until.pure (Or.inr ⟨rfl, B⟩)
    obtain ⟨sr, hr'⟩ := B.right hr
    have R := B.runs k r sr hr hr'
    dsimp only at R ⊢
    by_cases h : i = c ∨ p = i ∨ (r.party i).kept.isNone
    · rw [if_pos h]
      split
      · exact Until.pure (Or.inr ⟨rfl, B⟩)
      rw [if_pos (by
        by_cases hi : i = c
        · exact Or.inl hi
        · rw [(R.kept i hi).1]; simpa using h)]
      exact Until.pure (Or.inr ⟨rfl, B⟩)
    rw [if_neg h]
    simp only [not_or] at h
    obtain ⟨hi, hp, hk⟩ := h
    have hk' : (r.party i).kept.isSome = true := by simpa [Option.isSome_iff_ne_none] using hk
    have h10 := (R.core.good.kept i).1 hk'
    have hfx : sr.fixed := by by_contra hf; have := (R.unset hf).2.1 i hi; omega
    obtain ⟨v, v', a, st, -⟩ := R.set hfx
    obtain ⟨ks, n1, n2⟩ := st.named
    rw [n1]; dsimp only
    rw [if_neg (show ¬ (i = c ∨ p = i ∨ ¬ (s'.2 k).kept i) by rw [(R.kept i hi).1]; simp [hi, hp, hk'])]
    split_ifs with hc
    · have hs : (r.party i).sid = (x k).sid (c + 1) := by
        rw [(st.formed i hi).2, (f k r hr).sid (succ_ne c).1 (st.formed _ (succ_ne c).1).1]
      rw [hs]
      refine Until.map (Until.call (x := Pt.batch k ((x k).sid (c + 1)) y) (x' := Pt.idealBatch k y) ?_)
      have e := B.tab.batch k y
      rcases h : T (.batch k ((x k).sid (c + 1)) y) with _ | w
      · rw [table, seen_none _ _ h, seen_none _ _ (e.symm.trans h)]
        exact Joint.of_map (unif Yb) _ _ fun w _ => Or.inr (Or.inr ⟨rfl, B.mono (extends_update (Or.inr h))
          (extends_update (Or.inr (e.symm.trans h))) (B.tab.batch_update k y w)⟩)
      · rw [table, seen_some _ _ h, seen_some _ _ (e.symm.trans h)]
        exact Joint.pure (Or.inr (Or.inr ⟨rfl, B⟩))
    · rw [n2 i hi, ← eq_third hi hp hc]; exact Until.pure (Or.inr ⟨rfl, B⟩)
  · refine Until.pure (Or.inr ⟨?_, B⟩)
    dsimp only
    rcases hr : s[k]? with _ | r
    · rw [B.none hr]; rfl
    · obtain ⟨sr, hr'⟩ := B.right hr
      have C := (B.runs k r sr hr hr').core
      rw [hr']
      simp only [Option.bind_some, linkOf, C.stage i]
      by_cases h3 : i ≠ c ∧ 3 ≤ (r.party i).stage
      · rw [if_pos h3, if_pos h3, (C.keyed i h3.2).1, (C.keyed i h3.2).2]
      · rw [if_neg h3, if_neg h3]

variable (F c expandA)
theorem main (hE : 2 ^ 16 < Fintype.card G.E) (A : Adversary G κ Yb) : MainClaim F c expandA A := by
  unfold MainClaim simTab idealTab
  refine mean_le_of_cond _ _ (fun x r => EndsIn F c x r.1.2 r.2) (fun x r => EndsIn F c x (r.1.2.1.map (·.run)) r.2)
    (fun r => exists_endsIn F c _ _) (fun _ _ _ => endsIn_unique F c) _ _ fun x => ?_
  rw [mean_lawWith_serve, mean_lawWith_serve]
  have start : Both F c expandA x (([] : List (Run G κ Yb)), fun _ => none) (([], fun _ => .init), fun _ => none) :=
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl, nofun, fun _ _ => Or.inl ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩, rfl, nofun,
      fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  refine Joint.mean_le (Until.run (dead_sticky x) (Inv := Both F c expandA x) (fun y u u' d B => ?_) A start)
    fun o o' h => ?_
  · obtain ⟨s, T⟩ := u; obtain ⟨s', T'⟩ := u'
    have d' := fun h => d ⟨B.good, h⟩
    refine Joint.map (Joint.mono_support (until_host hE y B (fun k r h => not_not.1 fun n => d' (Or.inr (Or.inl ⟨k, r, h, n⟩)))
      fun h => d' (Or.inr (Or.inr h))) fun o ho o' _ h => ?_)
    have g := (simHost_step y B.good o ho).1
    rcases h with h | h | h
    exacts [Or.inl ⟨g, Or.inl h⟩, Or.inl ⟨g, Or.inr (Or.inl h)⟩, Or.inr h]
  by_cases hx : EndsIn F c x o.2.1 o.2.2 ∧ o.1 ∧ ¬ FalseIn F c o.2.1 o.2.2 ∧ ¬ Forged o.2.2
  swap
  · rw [← ind_and, ind_neg hx]; exact zero_le
  obtain ⟨he, ha, hf, hg⟩ := hx
  rcases h with ⟨-, (d | d) | ⟨k, r, h, n⟩ | d⟩ | ⟨e, B⟩
  · exact absurd ⟨_, Extends.refl _, fun k => (he k).2⟩ d
  · exact absurd d hg
  · exact absurd (fits_of_base c (h ▸ (he k).1)) n
  · exact absurd d hf
  rw [ind_pos (e ▸ ha : o'.1), ind_pos (show EndsIn F c x (o'.2.1.1.map (·.run)) o'.2.2 from fun k =>
    ⟨(he k).1.trans ?_, B.tab.reads k (he k).2⟩), one_mul]
  · exact mul_le_one' (ind_le_one _) (ind_le_one _)
  rw [List.getElem?_map]
  rcases hr : o.2.1[k]? with _ | r
  · rw [B.none hr]; rfl
  · obtain ⟨sr, hr'⟩ := B.right hr
    rw [hr']; exact ((B.runs k r sr hr hr').core.base F c expandA).symm

end Nunatak.Engine.Keygen.Couple
