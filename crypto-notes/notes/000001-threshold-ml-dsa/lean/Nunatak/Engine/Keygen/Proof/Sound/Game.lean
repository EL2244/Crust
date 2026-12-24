import Nunatak.Engine.Keygen.Proof.Sound.Step
import Nunatak.Engine.Keygen.Proof.Sound.Passed
/-! # The potential along the game

Each call of the adversary and each start of a run pays its cost from the budget, and a start sets aside the calls of the
run's two honest parties: 200 for each of their ten steps. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb : Type} [Fintype Yb] [Nonempty Yb]
variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

/-- The steps that a party may still take. -/
def rem (st : PState G κ) : ℕ := if st.done then 0 else 10 - st.stage
/-- The calls that the honest parties of a run may still make. -/
def pendRun (r : Run G κ Yb) : ℕ := 200 * (rem (r.party (c + 1)) + rem (r.party (c + 2)))
/-- The calls that the honest parties of all runs may still make. -/
def pend (s : List (Run G κ Yb)) : ℕ := (s.map (pendRun c)).sum
/-- The game's answers to the adversary, on the runs and the oracles' table. -/
def play (x : Call G κ ⊕ Ask G κ Yb) (u : List (Run G κ Yb) × Table G κ) :
    PMF (Two Call.Reply Ask.Reply x × List (Run G κ Yb) × Table G κ) :=
  under base (host (RX := NoOuter) F c expandA fun _ => .sim) x u
/-- The invariant of the game with `m` left of the adversary's budget: the calls so far and to come number at most `t`, and
each run has its histories. -/
def GInv (t m : ℕ) (u : List (Run G κ Yb) × Table G κ) : Prop :=
  Tab.size u.2 + (u.1.length + pend c u.1 + m : ℕ) ≤ t ∧ ∀ r ∈ u.1, RunInv F c expandA r u.2
/-- The potential of the game with `m` left of the adversary's budget. -/
def Ψ (t m : ℕ) (u : List (Run G κ Yb) × Table G κ) : ℝ≥0∞ := Φ F c (u.1.map (view c)) u.2 + B G t (pend c u.1 + m)
/-- The starts of runs among the adversary's asks. -/
def isStart : Call G κ ⊕ Ask G κ Yb → Bool
  | .inr (.start _) => true
  | _ => false
/-- The weight of an ask: one for a call of an oracle, and `2^12` for a start. -/
def weight (x : Call G κ ⊕ Ask G κ Yb) : ℕ := x.isLeft.toNat + 4096 * (isStart x).toNat

variable {F c expandA}
omit [Fintype Yb] [Nonempty Yb] in
theorem pend_set {s : List (Run G κ Yb)} {k : ℕ} {r : Run G κ Yb} (h : s[k]? = some r) (r' : Run G κ Yb) :
    pend c (s.set k r') + pendRun c r = pend c s + pendRun c r' := by
  induction s generalizing k with
  | nil => simp at h
  | cons a s ih =>
    cases k with
    | zero => obtain rfl : a = r := by simpa using h
              simp only [pend, List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ k => have := ih (k := k) (by simpa using h)
                simp only [pend, List.set_cons_succ, List.map_cons, List.sum_cons] at this ⊢; omega
omit [Fintype Yb] [Nonempty Yb] in
theorem pend_after {r : Run G κ Yb} {i : Party} (hi : i ≠ c) (hd : ¬ (r.party i).done) {ib : Outbox G κ}
    {τ : (x : PCall G κ) → x.Reply → Prop} {o : Option (Outbox G κ × PState G κ)}
    (ho : Ev τ ((r.party i).step (fun _ => none) expandA ib).run o) (s : ℕ) : pendRun c (r.after i s o) + 200 ≤ pendRun c r := by
  have h1 : rem ((r.after i s o).party i) + 1 ≤ rem (r.party i) := by
    have l : ¬ 10 ≤ (r.party i).stage := fun l => hd (.inr l)
    rw [rem, rem, if_neg hd]
    rcases o with _ | ⟨out, st'⟩
    · rw [if_pos (.inl (by simp only [Run.after, update_self]; rfl))]; omega
    · have := (post_step _ _ _ _ _ _ ho).2.1
      simp only [Run.after, update_self] at this ⊢
      split_ifs <;> omega
  have h2 : ∀ j, j ≠ i → (r.after i s o).party j = r.party j := fun j e => by
    rcases o with _ | ⟨out, st'⟩ <;> exact update_of_ne e _ _
  have : ∀ i c : Party, i ≠ c → (c + 1 = i ∧ c + 2 ≠ i) ∨ (c + 2 = i ∧ c + 1 ≠ i) := by decide
  unfold pendRun
  rcases this i c hi with ⟨e, ne⟩ | ⟨e, ne⟩ <;> rw [h2 _ ne, e] <;> omega

theorem deliver_law {s : List (Run G κ Yb)} {k : ℕ} {r : Run G κ Yb} (h : s[k]? = some r) {i : Party}
    (hi : ¬ (i = c ∨ (r.party i).done)) (bad : Option (Msg G κ)) (honest : Bool) (T : Table G κ) :
    play F c expandA (.inr (.deliver k i bad honest)) (s, T) =
      (lawWith (ans F c r i) ((r.party i).step (fun _ => none) expandA (inboxOf c r i bad honest)).run (r.tables, T)).map
        fun o => (o.1.map fun x => showAll c x.1, s.set k (Run.after { r with tables := o.2.1 } i (r.party i).stage o.1), o.2.2) := by
  refine ext_mean fun φ => ?_
  simp only [play, under, host, h, if_neg hi, runStep, mean_map, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure,
    mean_lawWith_serve]
  rfl
theorem batch_law {s : List (Run G κ Yb)} {k : ℕ} {r : Run G κ Yb} (h : s[k]? = some r) {i p : Party} (x : Str64) (T : Table G κ) :
    (∃ a, play F c expandA (.inr (.batch k i p x)) (s, T) = .pure (a, s, T)) ∨
      play F c expandA (.inr (.batch k i p x)) (s, T) =
        (lawWith base (valsRec (κ := κ) (RX := NoOuter) F .random ((r.party i).keys p) (r.party i).sid (.inl x) r.tables) T).map
          fun o => (some o.1.1.1, s.set k { r with tables := o.1.2 }, o.2) := by
  simp only [play, under, host, h]
  split_ifs
  · exact .inl ⟨_, PMF.pure_map _ _⟩
  · refine .inr (ext_mean fun φ => ?_)
    simp only [mean_map, mean_lawWith_seq, mean_lawWith_pure]
    rfl
  · exact .inl ⟨_, PMF.pure_map _ _⟩
theorem start_law (s : List (Run G κ Yb)) (roles : Roles) (T : Table G κ) (φ) :
    mean (play F c expandA (.inr (.start roles)) (s, T)) φ = mean (unif (Party → Str32)) fun fresh =>
      mean (unif (Party → Party → κ.Coins)) fun coins => mean (unif Str32) fun key => φ ((), s ++
        [⟨roles, coins, fun i => .init i roles (fresh i), key, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩], T) := by
  simp only [play, under, host, Run.draw, mean_map, bind_assoc, pure_bind, mean_lawWith_sample_seq, mean_lawWith_pure]
theorem still {x : Ask G κ Yb} {u : List (Run G κ Yb) × Table G κ}
    (h : (∃ k i, x = .share k i) ∨ (∃ k i b e, x = .deliver k i b e ∧ ∀ r, u.1[k]? = some r → i = c ∨ (r.party i).done) ∨
      ∃ k i p y, x = .batch k i p y ∧ u.1[k]? = none) : ∃ a, play F c expandA (.inr x) u = .pure (a, u) := by
  rcases h with ⟨k, i, rfl⟩ | ⟨k, i, b, e, rfl, h⟩ | ⟨k, i, p, y, rfl, h⟩
  · exact ⟨_, PMF.pure_map _ _⟩
  · rcases hr : u.1[k]? with _ | r
    · simp only [play, under, host, hr]; exact ⟨_, PMF.pure_map _ _⟩
    · simp only [play, under, host, hr, if_pos (h r hr)]; exact ⟨_, PMF.pure_map _ _⟩
  · simp only [play, under, host, h]; exact ⟨_, PMF.pure_map _ _⟩

omit [Fintype Yb] [Nonempty Yb] in
theorem all_set {s : List (Run G κ Yb)} {T T' : Table G κ} (h : ∀ r ∈ s, RunInv F c expandA r T)
    (g : ∀ x y, T x = some y → T' x = some y) {k : ℕ} {r' : Run G κ Yb} (hr : RunInv F c expandA r' T') :
    ∀ r ∈ s.set k r', RunInv F c expandA r T' := fun r hm =>
  (List.mem_or_eq_of_mem_set hm).elim (fun hm => (h r hm).grow ⟨g, fun _ _ _ e => e⟩) fun e => e ▸ hr
omit [Fintype Yb] [Nonempty Yb] in
theorem map_set_self {s : List (Run G κ Yb)} {k : ℕ} {r : Run G κ Yb} (h : s[k]? = some r) :
    (s.map (view c)).set k (view c r) = s.map (view c) := by
  rw [← List.map_set]
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.set_getElem_self]

/-- Each answer of the game keeps the invariant, and the potential in the mean. -/
theorem play_step (hE : 2 ^ 16 < Fintype.card G.E) {t : ℕ} (x : Call G κ ⊕ Ask G κ Yb) (u : List (Run G κ Yb) × Table G κ)
    (m : ℕ) (l : weight x ≤ m) (h : GInv F c expandA t m u) :
    (∀ o ∈ (play F c expandA x u).support, GInv F c expandA t (m - weight x) o.2) ∧
      mean (play F c expandA x u) (fun o => Ψ F c t (m - weight x) o.2) ≤ Ψ F c t m u := by
  obtain ⟨s, T⟩ := u
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have same : ∀ {y : Ask G κ Yb}, weight (.inr y) = 0 → (∃ a, play F c expandA (.inr y) (s, T) = .pure (a, s, T)) →
      (∀ o ∈ (play F c expandA (.inr y) (s, T)).support, GInv F c expandA t (m - weight (.inr y)) o.2) ∧
      mean (play F c expandA (.inr y) (s, T)) (fun o => Ψ F c t (m - weight (.inr y)) o.2) ≤ Ψ F c t m (s, T) := by
    rintro y w ⟨a, e⟩
    rw [e, w, mean_pure]
    exact ⟨fun o ho => by rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact ⟨h1, h2⟩, le_rfl⟩
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · have e : play F c expandA (.inl x) (s, T) = (ro Call.law x T).map fun o => (o.1, s, o.2) := by
      refine ext_mean fun φ => ?_
      simp only [play, under, host, mean_map, mean_lawWith_map, base_oracle]
    have w : weight (G := G) (κ := κ) (Yb := Yb) (.inl x) = 1 := rfl
    rw [w] at l
    rw [e, w]
    refine ⟨fun o ho => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      refine ⟨le_trans ?_ h1, fun r hr => (h2 r hr).grow ⟨(ro_grows ha).2, fun _ _ _ e => e⟩⟩
      calc _ ≤ Tab.size T + (1 : ℕ) + (s.length + pend c s + (m - 1) : ℕ) := by gcongr; exact ro_size _ ha
        _ = _ := by rw [add_assoc, ← Nat.cast_add]; congr 2; omega
    · simp only [mean_map, Ψ, mean_add_const]
      refine (add_le_add_left (Φ_oracle hE (size_le h1 (x := pend c s + m) (by omega)) x) _).trans ?_
      rw [add_assoc]
      exact add_le_add_right (B_step (by omega)) _
  · have w : weight (G := G) (κ := κ) (Yb := Yb) (.inr (.start roles)) = 4096 := rfl
    have pd : ∀ (fresh : Party → Str32) coins key, pend c (s ++ [(⟨roles, coins, fun i => .init i roles (fresh i), key, fun _ _ _ => none,
        (fun _ => none, fun _ _ => none)⟩ : Run G κ Yb)]) = pend c s + 4000 := fun fresh coins key => by
      simp [pend, pendRun, rem, PState.done, PState.init]
    rw [w] at l ⊢
    refine ⟨fun o ho => ?_, ?_⟩
    · by_contra hn
      refine (mean_ind_eq_zero _ fun o => ¬ GInv F c expandA t (m - 4096) o.2).1 ?_ o ho hn
      rw [start_law]
      refine nonpos_iff_eq_zero.1 (mean_le _ fun fresh _ => mean_le _ fun coins _ => mean_le _ fun key _ =>
        (ind_neg (not_not.2 ⟨le_trans ?_ h1, fun r hr => ?_⟩)).le)
      · dsimp only
        rw [pd, List.length_append, List.length_singleton]
        exact add_le_add_right (Nat.cast_le.2 (by omega)) _
      · rcases List.mem_append.1 hr with hr | hr
        · exact h2 r hr
        · rw [List.mem_singleton.1 hr]; exact runInv_init _ _ _ _ _
    · rw [start_law, mean_comm]
      refine mean_le _ fun coins _ => ?_
      simp only [Ψ, pd]
      simp only [List.map_append, List.map_singleton, view, PState.init, mean_const, mean_add_const]
      rw [mean_two (c := c) fun f => Φ F c (s.map (view c) ++ [(⟨roles, coins, f, fun _ _ => none⟩ : View G κ Yb)]) T]
      have hm : Tab.size T + (s.map (view c)).length ≤ (t - (pend c s + m) : ℕ) := by
        obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top t) (le_self_add.trans h1))
        rw [← hb] at h1 ⊢
        rw [List.length_map]
        norm_cast at h1 ⊢
        omega
      refine (add_le_add_left (Φ_start hm roles coins) _).trans ?_
      rw [add_assoc]
      exact add_le_add_right (B_step (by omega)) _
  · have w : weight (G := G) (κ := κ) (Yb := Yb) (.inr (.deliver k i bad honest)) = 0 := rfl
    by_cases hs : ∀ r, s[k]? = some r → i = c ∨ (r.party i).done
    · exact same w (still (.inr (.inl ⟨k, i, bad, honest, rfl, hs⟩)))
    push Not at hs
    obtain ⟨r, hr, hi, hd⟩ := hs
    have hk : k < s.length := (List.getElem?_eq_some_iff.1 hr).1
    have ev := ev_of_mem (h := ans F c r i) Grows.refl Grows.trans (τ := fun u => allowed F c r.coins i u.1.2 u.2)
      (fun a b g => allowed_mono g r.coins i) (fun x u o ho => (mem_ans x u o ho).1)
      ((r.party i).step (fun _ => none) expandA (inboxOf c r i bad honest)).run (r.tables, T)
    have pd : ∀ o ∈ (lawWith (ans F c r i) ((r.party i).step (fun _ => none) expandA (inboxOf c r i bad honest)).run
        (r.tables, T)).support, pend c (s.set k (Run.after { r with tables := o.2.1 } i (r.party i).stage o.1)) + 200 ≤
          pend c s := fun o ho => by
      have h3 := pend_set (c := c) hr (Run.after { r with tables := o.2.1 } i (r.party i).stage o.1)
      have h4 := pend_after (r := { r with tables := o.2.1 }) hi hd (ev o ho).2 (r.party i).stage
      change _ ≤ pendRun c r at h4
      omega
    have p200 : 200 ≤ pend c s := by
      obtain ⟨o, ho⟩ := PMF.support_nonempty (lawWith (ans F c r i)
        ((r.party i).step (fun _ => none) expandA (inboxOf c r i bad honest)).run (r.tables, T))
      have := pd o ho; omega
    rw [deliver_law hr (not_or.2 ⟨hi, hd⟩), w, Nat.sub_zero]
    refine ⟨fun o ho => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      refine ⟨le_trans ?_ h1, all_set h2 (ev a ha).1.1
        (((h2 r (List.mem_of_getElem? hr)).grow (ev a ha).1).after hi hd (ev a ha).2)⟩
      have sz := lawWith_grows (h := ans F c r i) (μ := fun u => Tab.size u.2) (k := 1) (fun x u o ho => (mem_ans x u o ho).2)
        (step_calls (r.party i) (fun _ => none) expandA (inboxOf c r i bad honest)).law (r.tables, T) a ha
      have := pd a ha
      dsimp only at sz ⊢
      rw [List.length_set]
      refine (add_le_add_left sz _).trans ?_
      refine le_trans ?_ (add_le_add_right (Nat.cast_le.2 (by omega : 200 + (s.length + pend c (s.set k (Run.after
        { r with tables := a.2.1 } i (r.party i).stage a.1)) + m) ≤ s.length + pend c s + m)) _)
      rw [add_assoc, ← Nat.cast_add]
    · rw [mean_map]
      have st := Φ_step (F := F) (c := c) hE (vs := s.map (view c)) (j := k) (by simpa using hk) (view c r) (r := r) (i := i)
        (step_calls (r.party i) (fun _ => none) expandA (inboxOf c r i bad honest)) (t := t) (M := pend c s - 200 + m)
        (r.tables, T) (le_trans (add_le_add_right (Nat.cast_le.2 (by omega)) _) h1)
      refine le_trans (mean_mono _ fun o ho => ?_) (st.trans (le_of_eq ?_))
      · have := pd o ho
        simp only [Ψ, List.map_set]
        rw [view_after (r := { r with tables := o.2.1 }) hi (ev o ho).2]
        exact add_le_add_right (B_mono (by omega)) _
      · rw [Ψ, show 200 + (pend c s - 200 + m) = pend c s + m by omega]
        exact congrArg (fun vs => Φ F c vs T + _) (map_set_self hr)
  · exact same rfl (still (.inl ⟨k, i, rfl⟩))
  · have w : weight (G := G) (κ := κ) (Yb := Yb) (.inr (.batch k i p x)) = 0 := rfl
    rcases hr : s[k]? with _ | r
    · exact same w (still (.inr (.inr ⟨k, i, p, x, rfl, hr⟩)))
    rcases batch_law (F := F) (c := c) (expandA := expandA) hr (i := i) (p := p) x T with e | e
    · exact same w e
    have hk : k < s.length := (List.getElem?_eq_some_iff.1 hr).1
    have pd : ∀ tb, pend c (s.set k { r with tables := tb }) = pend c s := fun tb =>
      Nat.add_right_cancel (pend_set (c := c) hr { r with tables := tb })
    rw [e, w, Nat.sub_zero]
    refine ⟨fun o ho => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      obtain ⟨e1, -, g⟩ := mem_vals ha
      refine ⟨?_, all_set h2 g.1 ((h2 r (List.mem_of_getElem? hr)).grow g)⟩
      dsimp only
      rwa [List.length_set, pd, e1]
    · simp only [mean_map, Ψ, pd, List.map_set, mean_add_const]
      refine add_le_add_left ((Φ_vals (by simpa using hk) (view c r) _ _ _ r.tables T).trans (le_of_eq ?_)) _
      exact congrArg (fun vs => Φ F c vs T) (map_set_self hr)
  · exact same rfl (by simp only [play, under, host]; exact ⟨_, PMF.pure_map _ _⟩)

/-- **The chance that a false statement passes** is at most the cost of `t` calls, for an adversary whose asks weigh at most
`t`. -/
theorem false_le (hE : 2 ^ 16 < Fintype.card G.E) {A : Adversary G κ Yb} {m t : ℕ} (hA : A.Spent weight m) (l : m ≤ t) :
    (Env.random Call.law).law ((fun o => ∃ r ∈ o.2, FalsePassed F c r) <$> simRun F c expandA A) True ≤ B G t t := by
  have e : (Env.random Call.law).law ((fun o => ∃ r ∈ o.2, FalsePassed F c r) <$> simRun F c expandA A) True =
      mean (lawWith (play F c expandA) A ([], fun _ => none)) fun o => ind (∃ r ∈ o.2.1, FalsePassed F c r) := by
    rw [Env.law_true]
    refine (mean_pure _ _).trans ((mean_lawWith_map (ro Call.law) _ _ _ _).trans ?_)
    rw [simRun, lawWith_via]
    refine Eq.trans ?_ (mean_lawWith_serve base _ A [] (fun _ => none) fun o => ind (∃ r ∈ o.1.2, FalsePassed F c r))
    congr 2
    funext x T
    rcases x with x | x
    · exact lawWith_call _ x T
    · exact x.elim
  rw [e]
  refine (mean_le_budget (h := play F c expandA) (Inv := GInv F c expandA t) (Ψ := Ψ F c t)
    (fun x u m l h => (play_step hE x u m l h).1) (fun x u m l h => (play_step hE x u m l h).2) (fun m a u h => ?_) hA
    ⟨?_, fun _ h => absurd h List.not_mem_nil⟩).trans ?_
  · by_cases hf : ∃ r ∈ u.1, FalsePassed F c r
    · obtain ⟨r, hr, hf⟩ := hf
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hr
      rw [Ψ, Φ_of_bad (bad_of_false hE (k := k) (by rw [List.getElem?_map, hk]; rfl) (h.2 r hr) hf)]
      exact (ind_le_one _).trans le_self_add
    · exact (ind_neg hf).le.trans zero_le
  · simpa [Tab.size, Tab.dom, pend] using l
  · rw [Ψ, List.map_nil, Φ_nil, zero_add]
    exact B_mono (by simpa [pend] using l)

end Nunatak.Engine.Keygen.Sound
