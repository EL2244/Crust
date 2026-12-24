import Resets.Proof.Opened
import Resets.Proof.Kept
/-! # The bound for the sealed form -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
open scoped ENNReal
variable {τ : Types} {O α β σ σ' : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ}
  {lead : U.Head → Option P.Round}

/-- Two hosts that agree, on the calls that the program makes, until the first goes bad. -/
theorem coupled_run₀ {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}
    {Inv : σ → σ' → Prop} {Bad : σ → Prop} {o : Q → Bool} (agree : ∀ x, o x = false → ∀ s t, Inv s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r.2) 1 0 (h x s) (h' x t))
    (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (p : Prog Q R α) (hp : p.Calls o 0) {s : σ} {t : σ'}
    (hs : Inv s t) : Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inl ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (hp b) hs
    simpa [lawWith] using this
  | ask x k ih =>
    have f : o x = false := by have := hp.1; cases c : o x <;> simp_all
    have := (agree x f s t hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with ⟨e1, e2⟩ | b
        · have := ih r.1 ((hp.2 r.1).mono (Nat.sub_le ..)) e2; rwa [e1] at this ⊢
        · exact coupled_of_support _ fun a ha _ => .inr (lawWith_inv (Inv := Bad) stay _ b a ha)
    simpa [lawWith] using this

theorem upd_ne {A : Type} {B : A → Type} {d : DecidableEq A} {f : (a : A) → B a} {a a' : A} {v : B a'} (h : a ≠ a') :
    @update A B d f a' v a = f a := update_of_ne h v f
variable (ν : (x : O) → PMF (RO x))
abbrev wide (P : Sessions τ O RO) (U : Headers τ) : (x : O ⊕ τ.Id × P.Node U) → PMF (P.Wide U x)
  | .inl x => ν x | .inr _ => P.coins
def Near (c : τ.Id × P.Node U → Option P.Coins) (T : Tab (P.Wide U)) (T' : Tab RO) : Prop :=
  (∀ o, T (.inl o) = T' o) ∧ ∀ z, T (.inr z) = c z
theorem near_call {c} (o : O) (T : Tab (P.Wide U)) (T') (n : Near c T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Near c r.2 r'.2) 1 0 (ro (wide ν P U) (.inl o) T) (ro ν o T') := by
  rcases e : T' o with _ | v
  · rw [ro_none _ ((n.1 o).trans e), ro_none _ e]
    refine coupled_maps (ν o) _ _ fun v _ => ⟨rfl, fun o' => ?_, fun z =>
      by dsimp only; rw [upd_ne Sum.inr_ne_inl]; exact n.2 z⟩
    by_cases d : o' = o
    · subst d; simp
    · dsimp only; rw [upd_ne fun y => d (Sum.inl.inj y), upd_ne d]; exact n.1 o'
  · rw [ro_some _ ((n.1 o).trans e), ro_some _ e]; exact Coupled.pure ⟨rfl, n⟩
theorem near_run {c} (p : Prog O RO α) {T : Tab (P.Wide U)} {T'} (n : Near c T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Near c r.2 r'.2) 1 0 (lawWith (ro (wide ν P U)) (onOracles p) T) (lawWith (ro ν) p T') := by
  rw [onOracles, lawWith_via]
  exact (coupled_run (Bad := fun _ => False) (fun x s t i => by
    rw [lawWith_call]; exact (near_call ν x s t i).mono (fun _ _ => .inl) le_rfl le_rfl) (fun _ _ b => b.elim) p n).mono
    (fun _ _ y => y.resolve_right id) le_rfl le_rfl
theorem coin_none {z} {T : Tab (P.Wide U)} {T'} (n : Near (fun z => T (.inr z)) T T') (e : T (.inr z) = none) :
    Coupled (fun r c => r.1 = c ∧ Near (update (fun z => T (.inr z)) z (some c)) r.2 T') 1 0
      (ro (wide ν P U) (.inr z) T) P.coins := by
  rw [ro_none _ e, ← PMF.map_id P.coins]
  refine coupled_maps P.coins _ id fun v _ => ⟨rfl, fun o => 
    (by dsimp only; rw [upd_ne Sum.inl_ne_inr]; exact n.1 o),
    fun z' => ?_⟩
  by_cases d : z' = z
  · subst d; simp
  · dsimp only; rw [upd_ne fun y => d (Sum.inr.inj y), upd_ne d]

theorem unsealed_add (w : Log (P.sealed U lead)) (i r x a n) : unsealed (w.add (.step i r x a n)) =
    (unsealed w).add (.step i r (x.map id (·.elim id fun _ => .go 0)) a n) := rfl
theorem unsealed_started {w : Log (P.sealed U lead)} {i r t} : (unsealed w).Started i r t ↔ w.Started i r t := by
  refine exists₂_congr fun o n => ⟨fun a => ?_, fun a => List.mem_map.2 ⟨_, a, rfl⟩⟩
  obtain ⟨_ | _, a1, a2⟩ := List.mem_map.1 a <;> simp only [Event.step.injEq, reduceCtorEq] at a2
  rename_i x _ _
  obtain ⟨rfl, rfl, e, rfl, rfl⟩ := a2
  cases x <;> cases e; exact a1
theorem unsealed_noted {w : Log (P.sealed U lead)} {i r y} : (unsealed w).Noted i r y ↔ w.Noted i r y :=
  ⟨fun ⟨_, _, _, a, hy⟩ => by
    obtain ⟨_ | _, a1, a2⟩ := List.mem_map.1 a <;> cases a2
    exact ⟨_, _, _, a1, hy⟩, fun ⟨_, _, _, a, hy⟩ => ⟨_, _, _, List.mem_map.2 ⟨_, a, rfl⟩, hy⟩⟩
theorem unsealed_corrupt {w : Log (P.sealed U lead)} {i} : (unsealed w).Corrupt i ↔ w.Corrupt i :=
  ⟨fun a => by obtain ⟨_ | _, a1, a2⟩ := List.mem_map.1 a <;> cases a2; exact a1, fun a => List.mem_map.2 ⟨_, a, rfl⟩⟩

variable (C : Finset τ.Id) (st : τ.Id → P.Store)
structure Paired (u : Lazy P U lead × Tab (P.Wide U)) (v : Seals P U × Config P.plain × Tab RO) : Prop where
  books : v.1 = { u.1.2.1 with coins := v.1.coins }
  tab : ∀ o, u.2 (.inl o) = v.2.2 o
  coins : ∀ z : τ.Id × P.Node U, z.1 ∈ C → u.2 (.inr z) = v.1.coins z
  pub : v.2.1.log.pub = u.1.1.pub
  cor : ∀ i, u.1.1.Corrupt i ↔ i ∈ C
  cor' : ∀ i, v.2.1.log.Corrupt i ↔ i ∈ C
  store : ∀ i, (v.2.1.state i).1 = st i
  wait : ∀ z ∈ u.1.2.1.done, u.1.2.1.sent z = none → z ∈ u.1.2.1.waiting
  still : ∀ i ∈ C, stepsOf (unsealed u.1.1) i = (fun _ _ _ _ => False) ∧ stepsOf v.2.1.log i = fun _ _ _ _ => False
  loc : ∀ i ∉ C, ∃ top, Slow lead i (fun k => (i, k) ∈ u.1.2.1.begun) (u.1.2.1.desk i) (fun n => (i, n) ∈ u.1.2.1.done)
    (fun n => u.1.2.1.sent (i, n)) (stepsOf (unsealed u.1.1) i) (stepsOf v.2.1.log i) u.1.2.1.echoed (fun n => u.1.2.2 (i, n))
    (v.2.1.state i).2 (fun n => u.2 (.inr (i, n))) top

namespace Paired
variable {C st} {w : Log (P.sealed U lead)} {b : Seals P U} {m : τ.Id × P.Node U → P.Mem} {T : Tab (P.Wide U)}
  {c : τ.Id × P.Node U → Option P.Coins} {gb : Config P.plain} {T' : Tab RO}
  (J : Paired C st ((w, b, m), T) ({ b with coins := c }, gb, T'))
include J
theorem logs : Match w gb.log := by
  have dead : ∀ i ∈ C, (∀ r x o n, .step i r x o n ∉ (unsealed w).events) ∧ ∀ r x o n, .step i r x o n ∉ gb.log.events :=
    fun i c => ⟨fun r x o n a => (congrFun (congrFun (congrFun (congrFun (J.still i c).1 r) x) o) n).mp a,
      fun r x o n a => (congrFun (congrFun (congrFun (congrFun (J.still i c).2 r) x) o) n).mp a⟩
  refine ⟨⟨fun i => by rw [show gb.log.pub = w.pub from J.pub], fun k x => by rw [show gb.log.pub = w.pub from J.pub]; exact x,
    rfl, fun i => (J.cor' i).trans (J.cor i).symm, fun i r t ⟨o, n, x⟩ => ?_⟩, fun i t y => ?_, fun i y => ?_⟩ <;>
    simp only [← unsealed_started, ← unsealed_noted] <;> by_cases e : i ∈ C
  · exact ((dead i e).2 _ _ _ _ x).elim
  · obtain ⟨top, I⟩ := J.loc i e
    obtain ⟨H, k, -, a⟩ := I.started x
    exact ⟨k, (I.armed k t).1 a⟩
  · exact ⟨fun ⟨_, ⟨_, _, x⟩, _⟩ => ((dead i e).2 _ _ _ _ x).elim, fun ⟨_, ⟨_, _, x⟩, _⟩ => ((dead i e).1 _ _ _ _ x).elim⟩
  · obtain ⟨top, I⟩ := J.loc i e
    constructor
    · rintro ⟨r, ⟨o, n, x⟩, x', o', n', a, hy⟩
      obtain ⟨H, k, e1, a1⟩ := I.started x
      obtain ⟨H', k', x'', o'', e2, a2⟩ := I.noted a
      obtain rfl : k = k' := (Nat.pair_eq_pair.1 (e1.symm.trans e2)).2
      exact ⟨k, (I.armed k t).1 a1, x'', o'', n', a2, hy⟩
    · rintro ⟨k, a1, x, o, n, a2, hy⟩
      obtain ⟨r, x', o', a3, a4⟩ := I.noted' a2 hy
      exact ⟨r, a4 t ((I.armed k t).2 a1), x', o', n, a3, hy⟩
  · exact ⟨fun ⟨_, _, _, _, x, _⟩ => ((dead i e).2 _ _ _ _ x).elim, fun ⟨_, _, _, _, x, _⟩ => ((dead i e).1 _ _ _ _ x).elim⟩
  · obtain ⟨top, I⟩ := J.loc i e
    constructor
    · rintro ⟨r, x', o', n', a, hy⟩
      obtain ⟨H', k', x'', o'', -, a2⟩ := I.noted a
      exact ⟨k', x'', o'', n', a2, hy⟩
    · rintro ⟨k, x, o, n, a2, hy⟩
      obtain ⟨r, x', o', a3, -⟩ := I.noted' a2 hy
      exact ⟨r, x', o', n, a3, hy⟩
theorem chain {H : U.Head} (hb : #(U.signers H) + #{j ∈ U.signers H | ¬ Good (unsealed w) j (U.string H j)} < 2 * U.quorum H)
    {l l' : List P.Round} (h1 : U.quorum H ≤ #{j ∈ U.signers H | (j, H, l) ∈ b.echoed})
    (h2 : U.quorum H ≤ #{j ∈ U.signers H | (j, H, l') ∈ b.echoed}) : l <:+ l' ∨ l' <:+ l := by
  set A := {j ∈ U.signers H | (j, H, l) ∈ b.echoed}
  set B := {j ∈ U.signers H | (j, H, l') ∈ b.echoed}
  have h3 : #(A ∪ B) ≤ #(U.signers H) := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h4 := card_union_add_card_inter A B
  obtain ⟨j, hj, hg⟩ := exists_mem_notMem_of_card_lt_card
    (s := {j ∈ U.signers H | ¬ Good (unsealed w) j (U.string H j)}) (t := A ∩ B) (by omega)
  rw [mem_inter, mem_filter, mem_filter] at hj
  have good : Good (unsealed w) j (U.string H j) := by_contra fun n => hg (mem_filter.2 ⟨hj.1.1, n⟩)
  obtain ⟨top, I⟩ := J.loc j fun c => good.1 (unsealed_corrupt.2 ((J.cor j).2 c))
  obtain ⟨p, v, a1, rfl, a3⟩ := I.own _ _ hj.1.2
  obtain ⟨p', v', b1, b2, b3⟩ := I.own _ _ hj.2.2
  obtain ⟨r, x, n, a4⟩ := (I.proc p v a1).2
  obtain ⟨r', x', n', b4⟩ := (I.proc p' v' b1).2
  rw [b2] at b4
  obtain rfl := good.2 p p' r r' x x' n n' a4 b4
  obtain rfl := Option.some.inj (a1.symm.trans b1)
  exact List.suffix_or_suffix_of_suffix a3 b3
theorem stepped {i run x a ns} {b' : Seals P U} {m' T₁ gb' T₁'} (hi : i ∉ C) (tab : ∀ o, T₁ (.inl o) = T₁' o)
    (hT : ∀ j ≠ i, ∀ n, T₁ (.inr (j, n)) = T (.inr (j, n))) (pub : gb'.log.pub = gb.log.pub)
    (cor : ∀ j, gb'.log.Corrupt j ↔ gb.log.Corrupt j) (hs : (gb'.state i).1 = (gb.state i).1) (hz : b.echoed ⊆ b'.echoed)
    (hw : ∀ z ∈ b'.done, b'.sent z = none → z ∈ b'.waiting) (others : ∀ j ≠ i, (∀ n, (j, n) ∈ b'.echoed → (j, n) ∈ b.echoed) ∧ (∀ k, (j, k) ∈ b'.begun ↔ (j, k) ∈ b.begun) ∧
      b'.desk j = b.desk j ∧ (∀ n, (j, n) ∈ b'.done ↔ (j, n) ∈ b.done) ∧ (∀ n, b'.sent (j, n) = b.sent (j, n)) ∧
      (∀ n, m' (j, n) = m (j, n)) ∧ gb'.state j = gb.state j ∧ stepsOf gb'.log j = stepsOf gb.log j)
    (I : ∃ top, Slow lead i (fun k => (i, k) ∈ b'.begun) (b'.desk i) (fun n => (i, n) ∈ b'.done) (fun n => b'.sent (i, n))
      ((stepsOf (unsealed w) i).add run (x.map id (·.elim id fun _ => .go 0)) a ns) (stepsOf gb'.log i) b'.echoed
      (fun n => m' (i, n)) (gb'.state i).2 (fun n => T₁ (.inr (i, n))) top) :
    Paired C st ((w.add (.step i run x a ns), b', m'), T₁) ({ b' with coins := c }, gb', T₁') where
  books := rfl
  tab := tab
  coins z hz := (hT z.1 (fun d => hi (d ▸ hz)) z.2).trans (J.coins z hz)
  pub := pub.trans J.pub
  cor j := (corrupt_add ..).trans (J.cor j)
  cor' j := (cor j).trans (J.cor' j)
  store j := by
    by_cases d : j = i
    · subst d; exact hs.trans (J.store j)
    · exact (congrArg Prod.fst (others j d).2.2.2.2.2.2.1).trans (J.store j)
  wait := hw
  still j e := have d : j ≠ i := fun d => hi (d ▸ e)
    ⟨(stepsOf_ne _ d ..).trans (J.still j e).1, (others j d).2.2.2.2.2.2.2.trans (J.still j e).2⟩
  loc j e := by
    by_cases d : j = i
    · subst d; simp only [unsealed_add, stepsOf_self]; exact I
    · obtain ⟨top, K⟩ := J.loc j e
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := others j d
      simp only [unsealed_add, stepsOf_ne _ d, a2, a3, a4, a5, a6, a7, a8, hT j d]
      exact ⟨top, K.around hz a1⟩
end Paired

theorem late_grows (x : Move (P.sealed U lead)) (s : Lazy P U lead) :
    Leaves (fun r => ∀ y ∈ (unsealed s.1).events, y ∈ (unsealed r.2.1).events) (late C st x s) := by
  obtain ⟨w, b, m⟩ := s
  cases x with
  | oracle x => exact fun _ _ h => h
  | corrupt => exact fun _ h => h
  | ideal c x => simp only [late]; split_ifs <;> exact fun _ h => h
  | step i run x =>
    simp only [late]
    repeat' split
    all_goals first | exact fun _ h => h | exact fun _ h => List.mem_cons_of_mem _ h |
      exact Leaves.bind (leaves_true _) fun _ _ _ h => List.mem_cons_of_mem _ h

theorem late_agree (f) (x : Move (P.sealed U lead)) (hx : ∀ z, x = .oracle (.inr z) → z.1 ∈ C) (u) (v) (J : Paired C st u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Paired C st r.2 r'.2 ∨ ¬ Budget (unsealed r.2.1.1)) 1 0
      (under (ro (wide ν P U)) (late C st) x u)
      (under (under (ro ν) (Model.static f : Model P.plain).answer) (opener C) x v) := by
  obtain ⟨⟨w, b, m⟩, T⟩ := u
  obtain ⟨b₂, gb, T'⟩ := v
  obtain ⟨c, rfl⟩ : ∃ c, b₂ = { b with coins := c } := ⟨_, J.books⟩
  have near : Near (fun z => T (.inr z)) T T' := ⟨J.tab, fun _ => rfl⟩
  rcases x with (o | z) | ⟨i, run, x⟩ | i | ⟨cl, x⟩
  · simp only [under, late, opener, Model.answer, lawWith_map, lawWith_call, PMF.map_comp]
    refine Coupled.map ((near_call ν o T T' near).mono (fun r r' y => .inl ⟨y.1, ?_⟩) le_rfl le_rfl)
    exact { J with tab := y.2.1, coins := fun z hz => (y.2.2 z).trans (J.coins z hz)
                   loc := fun i hi => by simpa only [comp, y.2.2] using J.loc i hi }
  · have hz := hx z rfl
    have e : T (.inr z) = c z := J.coins z hz
    simp only [under, late, opener, lawWith_map, lawWith_call, PMF.map_comp]
    rcases k : c z with _ | a
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      refine Coupled.map ((coin_none ν near (e.trans k)).mono (fun r a y => .inl ⟨y.1, ?_⟩) le_rfl le_rfl)
      refine { J with books := rfl, tab := y.2.1, coins := fun z' hz' => (y.2.2 z').trans ?_, loc := fun i hi => ?_ }
      · by_cases d : z' = z
        · subst d; simp
        · simp only [comp, update_of_ne d]; exact J.coins z' hz'
      · have : ∀ n, r.2 (.inr (i, n)) = T (.inr (i, n)) := fun n =>
          (y.2.2 _).trans (update_of_ne (f := fun z => T (.inr z)) (fun d => hi (by rw [← d] at hz; exact hz)) _)
        simpa only [comp, this] using J.loc i hi
    · rw [ro_some _ (e.trans k), PMF.pure_map, lawWith_pure, PMF.pure_map]
      exact Coupled.pure (.inl ⟨rfl, J⟩)
  rotate_left
  · rw [under_ret (a := (none, w, b, m)) rfl, under_ret (a := (none, _)) rfl]; exact Coupled.pure (.inl ⟨rfl, J⟩)
  · by_cases d : ∀ i ∈ cl, i ∈ C
    · rw [under_ret (a := (some (x.serve cl b.echoed).1, w, { b with echoed := (x.serve cl b.echoed).2 }, m))
        (by simp only [late]; rw [if_pos d]; rfl), under_ret (a := (some (x.serve cl b.echoed).1,
          { b with echoed := (x.serve cl b.echoed).2, coins := c })) (by simp only [opener]; rw [if_pos d]; rfl)]
      refine Coupled.pure (.inl ⟨rfl, { J with books := rfl, loc := fun j hj => ?_ }⟩)
      obtain ⟨top, K⟩ := J.loc j hj
      refine ⟨top, K.around ?_ fun n y => ?_⟩
      · cases x <;> cases cl <;> simp [Sessions.Echo.serve]
      · cases x <;> cases cl <;> simp [Sessions.Echo.serve] at y d <;> try exact y
        exact y.resolve_left fun y => hj (y.1 ▸ d)
    · rw [under_ret (a := (none, w, b, m)) (by simp only [late]; rw [if_neg d]; rfl),
        under_ret (a := (none, { b with coins := c })) (by simp only [opener]; rw [if_neg d]; rfl)]
      exact Coupled.pure (.inl ⟨rfl, J⟩)
  by_cases d : i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun
  · rw [under_ret (a := (none, w, b, m)) (by simp only [late]; rw [if_pos d]; rfl),
      under_ret (a := (none, { b with coins := c })) (by simp only [opener]; rw [if_pos d]; rfl)]
    exact Coupled.pure (.inl ⟨rfl, J⟩)
  have hi : i ∉ C := fun a => d (.inl a)
  obtain ⟨top, I⟩ : ∃ top, Slow lead i (fun k => (i, k) ∈ b.begun) (b.desk i) (fun n => (i, n) ∈ b.done) (fun n => b.sent (i, n))
    (stepsOf (unsealed w) i) (stepsOf gb.log i) b.echoed (fun n => m (i, n)) (gb.state i).2 (fun n => T (.inr (i, n))) top :=
    J.loc i hi
  have quiet : ∀ {a ns} {b' : Seals P U}, late C st (.step i run x) (w, b, m) = .ret (some (a, ns), w.add (.step i run x a ns), b', m) →
      opener C (.step i run x) { b with coins := c } = .ret (some (a, ns), { b' with coins := c }) → b'.sent = b.sent →
      b.echoed ⊆ b'.echoed → (∀ z ∈ b'.done, b.sent z = none → z ∈ b'.waiting) → (∀ j ≠ i, (∀ n, (j, n) ∈ b'.echoed → (j, n) ∈ b.echoed) ∧
        (∀ k, (j, k) ∈ b'.begun ↔ (j, k) ∈ b.begun) ∧ b'.desk j = b.desk j ∧ ∀ n, (j, n) ∈ b'.done ↔ (j, n) ∈ b.done) →
      Slow lead i (fun k => (i, k) ∈ b'.begun) (b'.desk i) (fun n => (i, n) ∈ b'.done) (fun n => b.sent (i, n))
        ((stepsOf (unsealed w) i).add run (x.map id (·.elim id fun _ => .go 0)) a ns) (stepsOf gb.log i) b'.echoed
        (fun n => m (i, n)) (gb.state i).2 (fun n => T (.inr (i, n))) top →
      Coupled (fun r r' => r.1 = r'.1 ∧ Paired C st r.2 r'.2 ∨ ¬ Budget (unsealed r.2.1.1)) 1 0
        (under (ro (wide ν P U)) (late C st) (.step i run x) ((w, b, m), T))
        (under (under (ro ν) (Model.static f : Model P.plain).answer) (opener C) (.step i run x)
          ({ b with coins := c }, gb, T')) := by
    intro a ns b' e1 e2 h0 h1 hw h2 K
    rw [under_ret e1, under_ret e2]
    exact Coupled.pure (.inl ⟨rfl, J.stepped hi J.tab (fun _ _ _ => rfl) rfl (fun _ => .rfl) rfl h1 (h0 ▸ hw)
      (fun j e => ⟨(h2 j e).1, (h2 j e).2.1, (h2 j e).2.2.1, (h2 j e).2.2.2, fun _ => by rw [h0], fun _ => rfl, rfl, rfl⟩)
      ⟨top, by rw [h0]; exact K⟩⟩)
  have same : ∀ j ≠ i, (∀ n, (j, n) ∈ b.echoed → (j, n) ∈ b.echoed) ∧ (∀ k, (j, k) ∈ b.begun ↔ (j, k) ∈ b.begun) ∧
      b.desk j = b.desk j ∧ ∀ n, (j, n) ∈ b.done ↔ (j, n) ∈ b.done := fun _ _ => ⟨fun _ y => y, fun _ => .rfl, rfl, fun _ => .rfl⟩
  have orders : ∀ y : Command τ ⊕ P.Order U, x = y.map id .inl →
      late C st (.step i run x) (w, b, m) = .ret (some ((b.take i run y).1, []),
        w.add (.step i run x (b.take i run y).1 []), (b.take i run y).2, m) →
      opener C (.step i run x) { b with coins := c } =
        .ret ((Seals.take { b with coins := c } i run y).map (fun a => some (a, [])) id) →
      Coupled (fun r r' => r.1 = r'.1 ∧ Paired C st r.2 r'.2 ∨ ¬ Budget (unsealed r.2.1.1)) 1 0
        (under (ro (wide ν P U)) (late C st) (.step i run x) ((w, b, m), T))
        (under (under (ro ν) (Model.static f : Model P.plain).answer) (opener C) (.step i run x)
          ({ b with coins := c }, gb, T')) := by
    intro y hy e1 e2
    rcases take_cases i run (b.desk i) y with ⟨t, rfl, k⟩ | ⟨o, rfl, k | ⟨p, H, k1, k⟩ | ⟨p, p', v, k1, k2, k⟩ |
      ⟨p, H, past, X, k1, k2, k⟩ | ⟨p, H, past, X, rfl, k1, rfl, k⟩⟩ <;> subst hy <;> simp only [Seals.take, k] at e1 e2
    · refine quiet e1 e2 rfl subset_rfl J.wait (fun j e => ⟨fun _ y => y, by simp [e], update_of_ne e .., fun _ => .rfl⟩) ?_
      simpa only [update_self, Sum.isLeft_inl, if_true, List.mem_cons, Prod.mk.injEq, true_and, Sum.map_inl, id] using
        I.arm t fun y => d (.inr ⟨rfl, y⟩)
    · refine quiet e1 e2 rfl subset_rfl J.wait (fun j e => ⟨fun _ y => y, fun _ => .rfl, update_of_ne e .., fun _ => .rfl⟩) ?_
      simp only [update_self]; exact I.still (.inl rfl)
    · refine quiet e1 e2 rfl subset_rfl J.wait (fun j e => ⟨fun _ y => y, fun _ => .rfl, update_of_ne e .., fun _ => .rfl⟩) ?_
      simp only [update_self]
      exact (I.still (.inl rfl)).put (v := ⟨H, [], none⟩) subset_rfl (fun _ y => by rw [k1] at y; cases y)
        (fun _ y => by cases y) ⟨_, _, _, .inl ⟨rfl, rfl, rfl, rfl⟩⟩ (fun _ _ y => .inl y) I.did
    · refine quiet e1 e2 rfl subset_rfl J.wait (fun j e => ⟨fun _ y => y, fun _ => .rfl, update_of_ne e .., fun _ => .rfl⟩) ?_
      simp only [update_self]
      exact (I.still (.inl rfl)).put subset_rfl (fun _ y => by rw [k2] at y; cases y) (I.proc p v k1).1
        ⟨_, _, _, .inl ⟨rfl, rfl, rfl, rfl⟩⟩ (fun _ _ y => .inl y) I.did
    · refine quiet e1 e2 rfl (Set.subset_insert _ _) J.wait (fun j e => ⟨fun _ y => y.resolve_left fun y => e (Prod.mk.inj y).1,
        fun _ => .rfl, update_of_ne e .., fun _ => .rfl⟩) ?_
      simp only [update_self]
      have K := I.still (run := run) (o := o) (a := .done) (.inl rfl)
      exact K.put (v := ⟨H, past, some X⟩) (Set.subset_insert _ _)
        (fun _ y => by cases k1.symm.trans y; exact ⟨rfl, List.suffix_cons _ _⟩) (fun _ y => by cases y; exact k2)
        (K.proc p _ k1).2 (fun _ _ y => y.symm.imp_right fun y => by cases y; exact ⟨rfl, List.suffix_rfl⟩) I.did
    · refine quiet e1 e2 rfl subset_rfl
        (fun z y e => List.mem_cons.2 (y.imp_right fun y => J.wait z y e)) (fun j e => ⟨fun _ y => y, fun _ => .rfl, update_of_ne e .., by simp [e]⟩) ?_
      simp only [update_self]
      have K := I.still (run := (X i).1) (o := .go p) (a := .done) (.inl rfl)
      exact K.put (v := ⟨H, X :: past, none⟩) subset_rfl
        (fun _ y => by cases k1.symm.trans y; exact ⟨rfl, List.suffix_rfl⟩) (fun _ y => by cases y) (K.proc p _ k1).2
        (fun _ _ y => .inl y) fun H' X' past' y => y.elim (fun y => by cases y; exact (I.proc p _ k1).1 X rfl) (I.did _ _ _)
  rcases x with t | o | ⟨H, _ | ⟨X, past⟩⟩
  · exact orders (.inl t) rfl (by simp only [late]; rw [if_neg d]; rfl) (by simp only [opener]; rw [if_neg d]; rfl)
  · exact orders (.inr o) rfl (by simp only [late]; rw [if_neg d]; rfl) (by simp only [opener]; rw [if_neg d]; rfl)
  · exact quiet (b' := b) (by simp only [late]; rw [if_neg d]; rfl) (by simp only [opener]; rw [if_neg d]; rfl) rfl
      subset_rfl J.wait same (I.still (.inl rfl))
  by_cases o : Opens lead b i run H X past
  swap
  · exact quiet (b' := b) (by simp only [late]; rw [if_neg d, if_neg o]; rfl)
      (by simp only [opener]; rw [if_neg d, if_neg (by exact o)]; rfl) rfl subset_rfl J.wait same (I.still (.inl rfl))
  rcases hs : b.sent (i, H, X :: past) with _ | y
  swap
  · exact quiet (b' := b) (by simp only [late]; rw [if_neg d, if_pos o, hs]; rfl)
      (by simp only [opener]; rw [if_neg d, if_pos (by exact o), hs]; rfl) rfl subset_rfl J.wait same
      (I.still (.inr ⟨H, X, past, y.1, hs, o.2.1.symm⟩))
  obtain ⟨o1, rfl, q⟩ := id o
  have left : under (ro (wide ν P U)) (late C st) (.step i (X i).1 (.inr (.inr (H, X :: past)))) ((w, b, m), T) =
      (ro (wide ν P U) (.inr (i, H, X :: past)) T).bind fun a => (lawWith (ro (wide ν P U))
        (onOracles (P.next i (st i) (m (i, H, past)) (U.number H) (X i) a.1)) a.2).map fun r =>
        (some (.ran H r.1.1.1, r.1.1.2), (w.add (.step i (X i).1 (.inr (.inr (H, X :: past))) (.ran H r.1.1.1) r.1.1.2),
          { b with sent := update b.sent (i, H, X :: past) (some r.1.1), waiting := b.waiting.erase (i, H, X :: past) },
          update m (i, H, X :: past) r.1.2), r.2) := by
    simp only [under, late]; rw [if_neg d, if_pos o, hs]
    simp only [round, lawWith_bind, lawWith_call, lawWith, PMF.map_bind, PMF.bind_bind, PMF.pure_map]; rfl
  rw [left]
  by_cases B : #(U.signers H) + #{j ∈ U.signers H | ¬ Good (unsealed w) j (U.string H j)} < 2 * U.quorum H
  swap
  · refine coupled_of_support _ fun r hr _ => .inr fun B' => B ?_
    simp only [PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hr
    obtain ⟨_, -, r', -, rfl⟩ := hr
    refine lt_of_le_of_lt (Nat.add_le_add_left (card_le_card fun j hj => ?_) _) (B' H i _ _ _ _ List.mem_cons_self)
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, fun y => hj.2 ⟨fun c => y.1 (List.mem_cons_of_mem _ c), fun p p' r r' x x' n n' a b =>
      y.2 p p' r r' x x' n n' (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b)⟩⟩
  obtain rfl : past = top H := by
    have s1 : past <:+ top H := q.before.elim (fun c => c ▸ List.nil_suffix) fun c => ((I.line _ _).1 c).2
    by_cases e : top H = []
    · rw [e] at s1 ⊢; exact List.suffix_nil.1 s1
    have n1 : ¬ X :: past <:+ top H := fun y => (I.line H _).2 ⟨by simp, y⟩ hs
    rcases q with ⟨rfl, q⟩ | ⟨q, o4⟩
    · obtain ⟨y, c1⟩ := Option.ne_none_iff_exists'.1 ((I.line H [(top H).getLast e]).2
        ⟨by simp, (List.singleton_suffix_iff_getLast?_eq_some ..).2 (List.getLast?_eq_some_getLast e)⟩)
      obtain ⟨_, _, c2, -, c3, -⟩ := I.cache _ _ _ c1
      cases c2
      rcases c3 with ⟨-, c3⟩ | ⟨-, ⟨-, c3⟩ | c3⟩
      · cases q.symm.trans c3; cases hs.symm.trans c1
      · cases q.symm.trans c3
      · exact (c3 rfl).elim
    obtain ⟨y, c1⟩ := Option.ne_none_iff_exists'.1 ((I.line H _).2 ⟨e, List.suffix_rfl⟩)
    obtain ⟨Y, l, c0, -, ⟨rfl, c2⟩ | ⟨c2, -⟩, -⟩ := I.cache _ _ _ c1
    · rcases o4 with ⟨-, o4⟩ | o4
      · cases o4.symm.trans c2
      · rw [c0] at s1 ⊢
        exact (List.suffix_cons_iff.1 s1).resolve_right fun y => ((I.line _ _).1 o4).1 (List.suffix_nil.1 y)
    rcases List.suffix_cons_iff.1 ((J.chain B q c2).resolve_left n1) with c3 | c3
    · exact (n1 (c3 ▸ List.suffix_rfl)).elim
    · exact s1.eq_of_length_le c3.length_le
  have plain := answer_step f (g := gb) (i := i) (run := Nat.pair (U.number H) (X i).1) (x := (X i).2)
    ⟨fun c => hi ((J.cor' i).1 c), fun y t ⟨o, n, a⟩ => by
      obtain ⟨t', e⟩ := Sum.isLeft_iff.1 y
      exact I.unbegun (I.did _ _ _ o1) (Prod.ext rfl e) a⟩
  have right : under (under (ro ν) (Model.static f : Model P.plain).answer) (opener (lead := lead) C)
      (.step i (X i).1 (.inr (.inr (H, X :: top H)))) ({ b with coins := c }, gb, T') = P.coins.bind fun a =>
      (lawWith (ro ν) (P.next i (st i) (m (i, H, top H)) (U.number H) (X i) a) T').map fun r =>
        (some (.ran H r.1.1.1, r.1.1.2), { b with
            sent := update b.sent (i, H, X :: top H) (some r.1.1), waiting := b.waiting.erase (i, H, X :: top H), coins := c },
          ⟨gb.log.add (.step i (Nat.pair (U.number H) (X i).1) (X i).2 r.1.1.1 r.1.1.2),
            update gb.state i ((gb.state i).1, update (gb.state i).2 (U.number H) r.1.2), gb.shared⟩, r.2) := by
    simp only [under, opener]; rw [if_neg d, if_pos ⟨o1, trivial, q⟩, hs]
    simp only []
    rw [if_pos (J.wait _ o1 hs)]
    simp only [lawWith_map, lawWith_call, under, plain, lawWith, lawWith_bind, Nat.unpair_pair,
      show (gb.state i).2 (U.number H) = _ from I.tip H, show (gb.state i).1 = _ from J.store i, PMF.map_bind,
      PMF.map_comp, PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun c => ?_)
    rw [serve_onOracles (S := P.plain)]
    simp only [lawWith_bind, lawWith_map, lawWith, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  rw [right]
  refine ((coin_none ν near (I.empty _ hs)).bind (k₂ := 1) (ε₂ := 0) fun a k ⟨y1, y2⟩ => ?_).mono (fun _ _ y => y)
    (by simp) (by simp)
  rw [y1]
  refine Coupled.map ((near_run ν _ y2).mono (fun r r' ⟨z1, z2⟩ => .inl ⟨by rw [z1], ?_⟩) le_rfl le_rfl)
  have hT : ∀ z, z ≠ (i, H, X :: top H) → r.2 (.inr z) = T (.inr z) := fun z e =>
    (z2.2 z).trans (update_of_ne (f := fun z => T (.inr z)) e _)
  have e4 : ∀ {γ : Type} (F : τ.Id × P.Node U → γ) v, (fun n => update F (i, H, X :: top H) v (i, n)) =
      update (fun n => F (i, n)) (H, X :: top H) v := fun F v => funext fun n => by
    by_cases c : n = (H, X :: top H)
    · subst c; simp
    · rw [update_of_ne c, update_of_ne fun y => c (Prod.mk.inj y).2]
  rw [← z1]
  refine J.stepped (b' := { b with
      sent := update b.sent (i, H, X :: top H) (some r.1.1), waiting := b.waiting.erase (i, H, X :: top H) }) hi z2.1
    (fun j e n => hT _ fun y => e (Prod.mk.inj y).1) rfl (fun j => corrupt_add ..) (by simp) subset_rfl
    (fun z y e => by
      have d : z ≠ (i, H, X :: top H) := fun d => by simp [d] at e
      exact (List.mem_erase_of_ne d).2 (J.wait z y ((update_of_ne d ..).symm.trans e)))
    (fun j e => ⟨fun _ y => y, fun _ => .rfl, rfl, fun _ => .rfl, fun _ => update_of_ne (fun y => e (Prod.mk.inj y).1) ..,
      fun _ => update_of_ne (fun y => e (Prod.mk.inj y).1) .., update_of_ne e .., stepsOf_ne _ e ..⟩)
    ⟨update top H (X :: top H), ?_⟩
  simp only [e4, update_self, stepsOf_self]
  exact I.first (I.did _ _ _ o1) hs (q.imp_right fun r => ⟨r.1, r.2.imp_right fun y => ((I.line _ _).1 y).1⟩) fun n e => hT _ fun y => e (Prod.mk.inj y).2

theorem sealed_keeps (i run x c) (s : P.Sealer U) :
    Leaves (fun r => r.2.store = s.store) ((P.sealed U lead).step i run x c s) := by
  simp only []
  repeat' split
  all_goals first | exact rfl | exact fun _ => rfl | 
    (refine leaves_via _ (leaves_after _ fun _ => leaves_after _ fun _ => ?_); exact rfl) |
    (intro _; dsimp only [Prog.bind, Leaves, pure]; repeat' split) <;> rfl

theorem sealed_le (f) (A : Adversary (P.sealed U lead) α) (hA : Blind C A) (V : α → τ.Pub → Prog O RO Prop)
    (W : α → Log (P.sealed U lead) → (τ.Id → P.Store) → Prop) (W' : α → Log P.plain → (τ.Id → P.Store) → Prop)
    {win win'} (hw : ∀ a g, win a g = (· ∧ W a g.log fun i => (g.state i).store) <$> onOracles (V a g.log.pub))
    (hw' : ∀ a g, win' a g = (· ∧ W' a g.log fun i => (g.state i).1) <$> V a g.log.pub)
    (hW : ∀ a w w' s, Match w w' → W a w s → W' a w' s) :
    (Model.static f).adv (.random (wide ν P U)) C (withinSeals win) A ≤
      (Model.static f).adv (.random ν) C win' (unwrap C A) := by
  unfold Model.adv
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  refine ((mean_pure _ _).le.trans ?_).trans (Eq.ge (mean_pure _ _))
  change mean (lawWith (ro (wide ν P U)) _ _) _ ≤ mean (lawWith (ro ν) _ _) _
  simp only [Model.game, Model.play, bind_assoc, bind_map_left]
  refine ((mean_lawWith_seq ..).le.trans ?_).trans (mean_lawWith_seq ..).ge
  refine (near_run ν P.setup (c := fun _ => none) ⟨fun _ => rfl, fun _ => rfl⟩ _ _
    (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨⟨pub, st⟩, T⟩ ⟨_, T'⟩ ⟨⟨⟩, n⟩
  replace n : Near (fun _ => none) T T' := n
  let b₀ : Seals P U := ⟨⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none⟩, ∅, [], fun _ => none⟩
  refine (ahead_le (C := C) (st := st) f (wide ν P U) (fun a w => (fun ok => (ok ∧ W a w st) ∧ Budget (unsealed w)) <$>
    onOracles (V a w.pub))
    (A (pub, fun i => if i ∈ C then some ⟨st i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩ else none))
    (g := ⟨⟨pub, C.toList.map .corrupt⟩, fun i => ⟨st i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩, ∅⟩)
    (T := T) (l := (⟨pub, C.toList.map .corrupt⟩, b₀, fun _ => P.fresh)) ⟨rfl, by simp [Log.Corrupt], by simp [Log.Started, b₀], rfl,
      fun i _ => ⟨rfl, rfl, fun _ => P.fresh, by constructor <;> simp [b₀]⟩⟩).trans' (le_of_eq ?_) |>.trans ?_
  · refine congrArg (fun p => mean (lawWith _ p T) _) 
      (kept (S := P.sealed U lead) _ Sessions.Sealer.store sealed_keeps _ _ fun r e => ?_)
    simp only [withinSeals, hw, e, bind_assoc, pure_bind, map_eq_pure_bind]
  have e1 : (fun i => Option.map (fun s : P.Store × (ℕ → P.Mem) =>
      (⟨s.1, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩ : P.Sealer U))
        (if i ∈ C then some (st i, fun _ => P.fresh) else none)) =
      fun i => if i ∈ C then some ⟨st i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩ else none :=
    funext fun i => by split_ifs <;> rfl
  simp only [unwrap, serve_map, e1, bind_map_left]
  refine ((mean_lawWith_seq ..).le.trans ?_).trans (mean_lawWith_seq ..).ge
  refine ((mean_lawWith_serve ..).le.trans ?_).trans ((mean_lawWith_serve ..).trans (mean_lawWith_serve ..)).ge
  refine (coupled_run₀ (Inv := Paired C st) (Bad := fun u => ¬ Budget (unsealed u.1.1))
    (fun x hx => late_agree ν C st f x fun z e => by subst e; simpa using hx) (fun x u b r hr B => ?_) _ (hA _)
    (t := (b₀, ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, fun _ => P.fresh), ()⟩, T'))
    ⟨rfl, n.1, fun z _ => n.2 z, rfl, by simp [Log.Corrupt], by simp [Log.Corrupt], fun _ => rfl,
      by simp [b₀], fun i _ => ⟨by funext r x o n; simp [stepsOf, unsealed], by funext r x o n; simp [stepsOf]⟩,
      fun i _ => ⟨fun _ => [], by constructor <;> simp [stepsOf, unsealed, b₀, n.2]⟩⟩ _ _
    (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  · simp only [under, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr, rfl⟩ := hr
    exact b (Budget.mono (lawWith_leaves (late_grows C st x u.1) _ r' hr) B)
  rintro ⟨a, ⟨w, b, m⟩, T₁⟩ ⟨a', b₂, gb, T₁'⟩ (⟨rfl, J⟩ | B)
  · obtain ⟨c, rfl⟩ : ∃ c, b₂ = { b with coins := c } := ⟨_, J.books⟩
    simp only [hw', mean_lawWith_map, show gb.log.pub = w.pub from J.pub,
      show (fun i => (gb.state i).1) = st from funext J.store]
    refine le_trans ?_ (mean_lawWith_map ..).ge
    refine (near_run ν _ (c := fun z => T₁ (.inr z)) ⟨J.tab, fun _ => rfl⟩ _ _ (fun _ => ind_le_one _) ?_).trans
      (by rw [one_mul, add_zero])
    rintro r r' ⟨e, -⟩
    exact ind_mono fun y => ⟨e ▸ y.1.1, hW _ _ _ _ J.logs y.1.2⟩
  · simp only [mean_lawWith_map]
    exact (mean_le _ fun _ _ => (ind_neg fun y => B y.2).le).trans zero_le

theorem opener_calls (x : Move (P.sealed U lead)) (b : Seals P U) :
    (opener C x b).Calls isStep (1 * (isStep x).toNat) ∧ (opener C x b).Calls Move.isOracle (1 * x.isOracle.toNat) := by
  rcases x with (o | z) | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · simp only [opener]; split
    exacts [⟨trivial, trivial⟩, ⟨fun _ => trivial, fun _ => trivial⟩]
  · simp only [opener]
    constructor <;> repeat' split
    all_goals first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

theorem opener_steps (p : Prog (Move (P.sealed U lead)) Move.Reply α) {n} (b : Seals P U)
    (h : p.Calls (fun | .step _ _ (.inr (.inl _)) => true | _ => false) n) :
    (p.serve (opener C) b).Calls isStep (n + b.waiting.length) := by
  induction p generalizing n b with
  | ret a => trivial
  | draw l k ih => exact fun a => ih a b (h a)
  | ask x k ih =>
    have same : ∀ {m} a (b' : Seals P U), (k a).Calls (fun | .step _ _ (.inr (.inl _)) => true | _ => false) m →
        m + b'.waiting.length ≤ n + b.waiting.length → ((k a).serve (opener C) b').Calls isStep (n + b.waiting.length) :=
      fun a b' h e => (ih a b' h).mono e
    have h1 := h.1
    rcases x with (o | z) | ⟨i, run, t | o | ⟨H, _ | ⟨X, past⟩⟩⟩ | _ | ⟨_, x⟩ <;> simp only [Prog.serve, opener]
    · exact ⟨Nat.zero_le _, fun a => ih a b (h.2 a)⟩
    · split
      exacts [ih _ b (h.2 _), fun _ => ih _ _ (h.2 _)]
    · split
      exacts [ih _ b (h.2 _), ih _ _ (h.2 _)]
    · split
      · exact same _ b (h.2 _) (by simp)
      · refine same _ _ (h.2 _) ?_
        have : (b.take i run (.inr o)).2.waiting.length ≤ b.waiting.length + 1 := by
          simp only [Seals.take]; split <;> simp
        simp only [Bool.toNat_true] at h1 ⊢
        change n - 1 + (b.take i run (.inr o)).2.waiting.length ≤ _
        omega
    · split <;> exact ih _ b (h.2 _)
    · repeat' split
      all_goals try exact ih _ b (h.2 _)
      rename_i w
      have := List.length_pos_of_mem w
      refine ⟨by simp only [isStep, Bool.toNat_true]; omega, fun a => (ih _ _ (h.2 _)).mono ?_⟩
      simp only [List.length_erase_of_mem w, isStep, Bool.toNat_true, Bool.toNat_false]; omega
    · exact ih _ b (h.2 _)
    · split <;> exact ih _ _ (h.2 _)

theorem sealed_holds : Sealed := by
  intro τ O RO P U lead f ν C
  refine ⟨fun A l hA => ?_, fun β secret A hA => sealed_le ν C f A hA (fun _ _ => pure True)
    (fun a w s => (Model.static f).Protects w false a.1 ∧ secret s a.1 a.2)
    (fun a w s => (Model.static f).Protects w false a.1 ∧ secret s a.1 a.2) (fun a g => ?_) (fun a g => ?_)
    fun a w w' s m y => ⟨m.protects f y.1, y.2⟩, fun α A => ⟨fun n =>
    ⟨fun h x => Prog.Calls.map (by simpa using Prog.Calls.serve (fun x b => (opener_calls C x b).1) (h _) _),
      fun h x => Prog.Calls.map (by simpa using Prog.Calls.serve (fun x b => (opener_calls C x b).2) (h _) _)⟩,
    fun n h x => Prog.Calls.map (opener_steps C _ _ (h _))⟩⟩
  · have key : ∀ (W : Log (P.sealed U lead) → Forgery τ → Prop) (W' : Log P.plain → Forgery τ → Prop),
        (∀ w w' a, Match w w' → W w a → W' w' a) →
        (Model.static f).adv (.random (wide ν P U)) C (withinSeals ((Model.static f).forged l W)) A ≤
          (Model.static f).adv (.random ν) C ((Model.static f).forged l W') (unwrap C A) := fun W W' hW =>
      sealed_le ν C f A hA (fun a pub => P.verify pub a.origin.key a.msg a.sig)
        (fun a w _ => (Model.static f).Protects w (strictAt l) a.origin ∧ W w a)
        (fun a w _ => (Model.static f).Protects w (strictAt l) a.origin ∧ W' w a)
        (fun a g => by simp only [Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        (fun a g => by simp only [Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        fun a w w' _ m y => ⟨m.protects f y.1, hW _ _ _ m y.2⟩
    exact ⟨key _ _ fun w w' a m => m.new f fun _ _ => m.approved,
      key _ _ fun w w' a m => m.new f fun c r => (m.answered c r).1,
      key _ _ fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)⟩
  all_goals exact congrArg Prog.ret (true_and _).symm
end Resets
