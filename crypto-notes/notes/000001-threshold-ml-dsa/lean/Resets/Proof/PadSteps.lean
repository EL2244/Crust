import Resets.Proof.Laced
/-! # Steps that keep the relation for the padded form -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Keyed
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {τ : Types} {O α β : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {K T : Type}
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  {lead : U.Head → Option P.Round} {tell : τ.Id → P.Node U → List τ.Mark} {ν : (x : O) → PMF (RO x)} {C : Finset τ.Id}

theorem coupled_support {γ δ : Type} {Rel : γ → δ → Prop} {p : PMF γ} {p' : PMF δ} (c : Coupled Rel 1 0 p p') :
    Coupled (fun a b => Rel a b ∧ b ∈ p'.support) 1 0 p p' := fun F F' h1 h => by
  have := c F (fun b => if b ∈ p'.support then F' b else 1) h1 fun a b r => by
    split_ifs with s
    exacts [h a b ⟨r, s⟩, h1 a]
  rwa [mean_congr p' (g' := F') fun b s => if_pos s] at this
theorem coupled_bind {γ δ γ' δ' : Type} {Rel : γ → δ → Prop} {Rel' : γ' → δ' → Prop} {p : PMF γ} {p' : PMF δ} {f f'}
    (c : Coupled Rel 1 0 p p') (h : ∀ a b, Rel a b → Coupled Rel' 1 0 (f a) (f' b)) :
    Coupled Rel' 1 0 (p.bind f) (p'.bind f') := (c.bind h).mono (fun _ _ y => y) (by simp) (by simp)
theorem law_fetch {Q σ Z : Type} {R : Q → Type} {V : Z → Type} (H : (x : Q) → σ → PMF (R x × σ)) (μ : (z : Z) → PMF (V z))
    (z) (t) (u : σ) : lawWith H (fetch μ z t) u = (ro μ z t).map (·, u) := by
  rcases c : t z with _ | v
  · simp only [fetch, c, ro_none _ c, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [fetch, c, ro_some _ c, lawWith_pure, PMF.pure_map]
/-- One value read from two tables that agree at the two places. -/
theorem ro_pair {Z Z' V₀ : Type} {V : Z → Type} {V' : Z' → Type} (μ : (z : Z) → PMF (V z)) (μ' : (z : Z') → PMF (V' z))
    {z z'} (e : V z = V₀) (e' : V' z' = V₀) (hμ : HEq (μ z) (μ' z')) {t : Tab V} {t' : Tab V'} (h : HEq (t z) (t' z')) :
    Coupled (fun r r' => HEq r.1 r'.1 ∧ (∀ y, y ≠ z → r.2 y = t y) ∧ (∀ y, y ≠ z' → r'.2 y = t' y) ∧ r.2 z = some r.1 ∧
      r'.2 z' = some r'.1) 1 0 (ro μ z t) (ro μ' z' t') := by
  have cast' : ∀ {A B : Type} (_ : A = B) (p : PMF A) (p' : PMF B), HEq p p' → Coupled (fun a b => HEq a b) 1 0 p p' := by
    rintro A _ rfl p _ ⟨⟩; exact (Coupled.refl p).mono (fun _ _ y => heq_of_eq y) le_rfl le_rfl
  have opt : ∀ {A B : Type} (_ : A = B) (a : Option A) (b : Option B), HEq a b →
      a = none ∧ b = none ∨ ∃ x y, a = some x ∧ b = some y ∧ HEq x y := by
    rintro A _ rfl a _ ⟨⟩
    cases a
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, rfl, rfl, .rfl⟩]
  rcases opt (e.trans e'.symm) _ _ h with ⟨c, c'⟩ | ⟨x, y, c, c', d⟩
  · rw [ro_none _ c, ro_none _ c']
    exact Coupled.map ((cast' (e.trans e'.symm) _ _ hμ).mono (fun a b y =>
      ⟨y, fun _ d => upd_ne' d, fun _ d => upd_ne' d, by simp, by simp⟩) le_rfl le_rfl)
  · rw [ro_some _ c, ro_some _ c']; exact Coupled.pure ⟨d, fun _ _ => rfl, fun _ _ => rfl, c, c'⟩
theorem back_run (p : Prog O RO α) {s : Tab RO} {W : Tab (P.Wide U)} (n : ∀ o, W (.inl o) = s o) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ o, r'.2 (.inl o) = r.2 o) ∧ ∀ z, r'.2 (.inr z) = W (.inr z)) 1 0
      (lawWith (ro ν) p s) (lawWith (ro (wide ν P U)) (onOracles p) W) := by
  rw [onOracles, lawWith_via]
  refine Coupled.exact (Inv := fun (s : Tab RO) (W' : Tab (P.Wide U)) => (∀ o, W' (.inl o) = s o) ∧ ∀ z, W' (.inr z) = W (.inr z))
    (fun o s W' i => ?_) p ⟨n, fun _ => rfl⟩
  rw [lawWith_call]
  refine (ro_pair ν (wide ν P U) (z := o) (z' := .inl o) rfl rfl .rfl (heq_of_eq (i.1 o).symm)).mono
    (fun r r' ⟨y1, y2, y3, y4, y5⟩ => ⟨eq_of_heq y1, fun o' => ?_, fun z => (y3 _ Sum.inr_ne_inl).trans (i.2 z)⟩) le_rfl le_rfl
  by_cases d : o' = o
  · subst d; rw [y4, y5, eq_of_heq y1]
  · rw [y2 _ d, y3 _ fun y => d (Sum.inl.inj y), i.1]
theorem leaves_onOracles {Z : Type} {V : Z → Type} {G : α → Prop} {p : Prog O RO α} (h : Leaves G p) :
    Leaves G (onOracles (Ask := Z) (Ans := V) p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
variable (key : Slot τ → K)
theorem place_eq (j i) (n : P.Node U) : place C key j i n =
    ((j, some i), if Hid C (j, some i) then none else some (key (j, some i)), n) := by
  unfold place Hid
  by_cases a : j ∈ C <;> by_cases b : i ∈ C <;> simp [a, b]
/-- The tables after reads of tags. -/
def Retab (t tb t' tb' : Tb P U K T) (new : τ.Id → τ.Id → P.Node U → Prop) : Prop :=
  (∀ z, z.1.2 ≠ none ∨ z.2.1 ≠ none → t' z = tb' z) ∧ (∀ j n, t' ((j, none), none, n) = t ((j, none), none, n)) ∧
  ∀ j i n, tb' ((j, some i), none, n) ≠ none → tb ((j, some i), none, n) ≠ none ∨ new j i n
theorem rd_retab {t tb : Tb P U K T} (h : ∀ z, z.1.2 ≠ none ∨ z.2.1 ≠ none → t z = tb z) (z) (hz : z.1.2 ≠ none ∨ z.2.1 ≠ none) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Retab t tb r.2 r'.2 (fun j i n => z = ((j, some i), none, n)) ∧ Grows tb r'.2) 1 0
      (rd (P.val T) z t) (rd (P.val T) z tb) := by
  refine (coupled_support (ro_pair _ _ (z := z) (z' := z) rfl rfl .rfl (heq_of_eq (h z hz)))).mono
    (fun r r' ⟨⟨y1, y2, y3, y4, y5⟩, y6⟩ => ⟨eq_of_heq y1, ⟨fun y c => ?_, fun j n => y2 _ ?_, fun j i n c => ?_⟩,
      (rd_grows y6).1⟩) le_rfl le_rfl
  · by_cases d : y = z
    · subst d; rw [y4, y5, eq_of_heq y1]
    · rw [y2 _ d, y3 _ d, h y c]
  · rintro rfl; simp at hz
  · by_cases d : ((j, some i), none, n) = z
    · exact .inr d.symm
    · exact .inl (y3 _ d ▸ c)
variable (C) in
def tagFetch {Q : Type} {R : Q → Type} (i : τ.Id) (n : P.Node U) (j : τ.Id) (t : Tb P U K T) : Prog Q R (T × Tb P U K T) :=
  fetch (fun z => P.val T z.1) (place C key j i n) t
theorem law_total {Q σ : Type} {R : Q → Type} (H : (x : Q) → σ → PMF (R x × σ)) (u : σ) (i n) (l : List τ.Id) (tb : Tb P U K T) :
    lawWith H ((sumOver (fun j => call (R := fun _ => T) j) l).serve (tagFetch C key i n) tb) u =
      (total C key (fun _ => none) i n l tb).map (·, u) := by
  induction l generalizing tb with
  | nil => simp only [sumOver, total, serve_pure, lawWith_pure, PMF.pure_map]
  | cons j l ih =>
    have e : lawWith H (tagFetch C key i n j tb) u = (rd (P.val T) ((j, some i),
        if Hid C (j, some i) then none else some (key (j, some i)), n) tb).map (·, u) := by
      refine (law_fetch H _ _ tb u).trans ?_
      unfold place
      rw [show (if j ∈ C ∨ i ∈ C then some (key (j, some i)) else none) = _ from (Prod.mk.inj (Prod.mk.inj
        (place_eq (P := P) (C := C) key j i n)).2).1]
    simp only [sumOver, total, serve_seq, serve_call, serve_pure, lawWith_seq, lawWith_pure, e, PMF.bind_map, comp_def, ih,
      PMF.map_bind, PMF.map_comp]
    rfl
theorem total_retab {i n} (l : List τ.Id) {t tb : Tb P U K T} (h : ∀ z, z.1.2 ≠ none ∨ z.2.1 ≠ none → t z = tb z)
    (full : ∀ j ∈ l, Hid C (j, some i) → tb ((j, some i), none, n) ≠ none) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Retab t tb r.2 r'.2 fun _ _ _ => False) 1 0
      (total C key (fun _ => none) i n l t) (total C key (fun _ => none) i n l tb) := by
  induction l generalizing t tb with
  | nil => exact Coupled.pure ⟨rfl, h, fun _ _ => rfl, fun _ _ _ => .inl⟩
  | cons j l ih =>
    refine coupled_bind (rd_retab h _ (.inl (by simp))) fun r r' ⟨y1, y2, y3⟩ => ?_
    refine Coupled.map ((ih y2.1 fun j' a b c => ?_).mono (fun a b ⟨z1, z3⟩ => ⟨by rw [y1, z1], z3.1,
      fun j n => (z3.2.1 j n).trans (y2.2.1 j n), fun j' i' n' c => ?_⟩) le_rfl le_rfl)
    · obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 (full j' (List.mem_cons_of_mem _ a) b)
      rw [y3 _ _ e] at c; cases c
    · refine .inl ((y2.2.2 j' i' n' ((z3.2.2 j' i' n' c).resolve_right id)).elim id fun e => ?_)
      by_cases d : Hid C (j, some i)
      · rw [if_pos d] at e; cases e; exact full _ List.mem_cons_self d
      · rw [if_neg d] at e; cases e

namespace Laced
variable {w : Log (P.padded U K T lead tell)} {c : τ.Id → P.Padder U} {t : Tb P U K T} {X : Cells P U T} {s : Tab RO}
  {b : Pads P U K T} {g : Config (P.sealed U lead)} {W : Tab (P.Wide U)} (J : Laced ν C ((w, c), t, X, s) (b, g, W))
include J
theorem retab {t' tb' new} (r : Retab t b.table t' tb' new) (h : ∀ j i n, new j i n → (j, n) ∈ b.posted) :
    Laced ν C ((w, c), t', X, s) ({ b with table := tb' }, g, W) :=
  { J with
    coins := fun i hi n => (J.coins i hi n).trans (r.2.1 i n).symm
    table := r.1
    given := fun j i n y => (r.2.2 j i n y).elim (J.given j i n) (h j i n) }
theorem cells {X' : Cells P U T} {hs pd} (h1 : ∀ i n k, X' (i, n, some k) = hs (i, n, k))
    (h2 : ∀ i ∉ C, Own ν C w i (g.state i) b.posted (fun n => pd (i, n)) (fun n => b.sent (i, n)) (fun n => X' (i, n, none)) W) :
    Laced ν C ((w, c), t, X', s) ({ b with hash := hs, pad := pd }, g, W) := { J with hash := h1, own := h2 }
/-- A step that the ideal game does not see. -/
theorem alone {i run x o} : Laced ν C ((w.add (.step i run (.inr x) o []), update c i (c i)), t, X, s) (b, g, W) :=
  { J with
    cor := fun j => (corrupt_add ..).trans (J.cor j)
    core := by simpa only [update_eq_self] using J.core
    begun := fun j r => (J.begun j r).trans (by simp [Log.Started, Log.add])
    own := fun j hj => (J.own j hj).later _ subset_rfl (Keeps.refl _)
    shown := fun j r x a ns e => (J.shown j r x a ns e).add _
    quiet := fun j r y ⟨x, o, n, a, hy⟩ => by
      rcases List.mem_cons.1 a with a | a
      · cases a; cases hy
      · exact J.quiet j r y ⟨x, o, n, a, hy⟩ }
/-- A step that both games take. -/
theorem stepped {i run} {y : Command τ ⊕ P.Order U} {o a ns} {m : P.Sealer U} {t' : Tb P U K T} {X' : Cells P U T} {s' W' ps z sn}
    (hi : i ∉ C) (tab : ∀ o, W' (.inl o) = s' o) (k : Keeps (ro (wide ν P U)) W W')
    (coins : ∀ j ∉ C, ∀ n, W' (.inr (j, n)) = t' ((j, none), none, n))
    (table : ∀ z, z.1.2 ≠ none ∨ z.2.1 ≠ none → t' z = t z) (hX : ∀ j n k, j ≠ i ∨ k ≠ none → X' (j, n, k) = X (j, n, k))
    (hsn : ∀ j ≠ i, ∀ n, sn (j, n) = b.sent (j, n)) (h1 : b.posted ⊆ ps) (h2 : ps ⊆ z)
    (h3 : ∀ j ≠ i, ∀ n, (j, n) ∈ ps → (j, n) ∈ b.posted)
    (h4 : ∀ H Y past, (i, H, Y :: past) ∈ ps → (past = [] ∨ (i, H, past) ∈ ps) ∧ ¬ Astray lead (H, Y :: past))
    (I : Own ν C (w.add (.step i run (y.map id .inl) (.inl o) ns)) i m ps (fun n => b.pad (i, n)) (fun n => sn (i, n))
      (fun n => X' (i, n, none)) W')
    (sh : Shown (w.add (.step i run (y.map id .inl) (.inl o) ns)) i run (y.map id .inl) a []) (q : ∀ x ∈ ns, ∃ m, x = .release m) :
    Laced ν C ((w.add (.step i run (y.map id .inl) (.inl o) ns), update c i ⟨m.store, m.desk, m.mem, {n | (i, n) ∈ ps}⟩), t', X', s')
      (⟨update b.desk i m.desk, if y.isLeft then (i, run) :: b.begun else b.begun, ps, b.table, b.hash, sn, b.pad⟩,
        ⟨g.log.add (.step i run (y.map id .inl) a []), update g.state i m, z⟩, W') where
  tab := tab
  coins := coins
  table z hz := (table z hz).trans (J.table z hz)
  hash j n k := (hX j n _ (.inr (by simp))).trans (J.hash j n k)
  pub := J.pub
  cor j := (corrupt_add ..).trans (J.cor j)
  cor' j := (corrupt_add ..).trans (J.cor' j)
  core j hj := by
    by_cases d : j = i
    · subst d; simp only [update_self, and_self]
    · have e : {n | (j, n) ∈ ps} = {n | (j, n) ∈ b.posted} := Set.ext fun n => ⟨h3 j d n, fun y => h1 y⟩
      simp only [update_of_ne d, e]; exact J.core j hj
  begun j r := by
    have := J.begun j r
    rcases y with y | y <;> simp [Log.Started, Log.add, exists_or] at this ⊢ <;> simp [this]
  posted := h2
  chain j H Y past e := by
    by_cases d : j = i
    · subst d; exact h4 H Y past e
    · exact (J.chain j H Y past (h3 j d _ e)).imp_left (·.imp_right (h1 ·))
  given j i n y := h1 (J.given j i n y)
  own j hj := by
    by_cases d : j = i
    · subst d; simp only [update_self]; exact I
    · simp only [update_of_ne d, hsn j d, hX j _ _ (.inl d)]; exact (J.own j hj).later _ h1 k
  shown j r x a' ns' e := by
    rcases List.mem_cons.1 e with e | e
    · cases e; exact sh
    · exact (J.shown j r x a' ns' e).add _
  quiet j r x := fun ⟨x', o', n, a, hy⟩ => by
    rcases List.mem_cons.1 a with a | a
    · cases a; exact .inl (q x hy)
    · exact (J.quiet j r x ⟨x', o', n, a, hy⟩).imp_right (·.imp_right fun ⟨k, x, a, n, h1, h2⟩ =>
        ⟨k, x, a, n, List.mem_cons_of_mem _ h1, h2⟩)
theorem logs : Loose w g.log where
  card i := by rw [show g.log.pub = w.pub from J.pub]
  given k x := by rw [show g.log.pub = w.pub from J.pub]; exact x
  echo := rfl
  corrupt i := (J.cor' i).trans (J.cor i).symm
  started i r t := fun ⟨_, _, a⟩ => ⟨r, (J.shown _ _ _ _ _ a).2.2.2.2 t rfl⟩
  released i t y := fun ⟨r, ⟨_, _, a⟩, _, _, _, a', hy⟩ =>
    ⟨r, (J.shown _ _ _ _ _ a).2.2.2.2 t rfl, (J.shown _ _ _ _ _ a').2.1 y hy⟩
  quiet := J.quiet
  keyless i r k := fun ⟨_, _, _, a, hy⟩ => (J.shown _ _ _ _ _ a).1 k hy
theorem budget (B : Budget (unpadded w)) : Budget (unsealed g.log) := by
  have back : ∀ {i r x a n}, .step i r x a n ∈ (unsealed g.log).events → ∃ x', Shown w i r x' a n := fun e => by
    obtain ⟨_ | _, a1, a2⟩ := List.mem_map.1 e <;> cases a2
    exact ⟨_, J.shown _ _ _ _ _ a1⟩
  intro H i r x y n e
  obtain ⟨r', x', y', n', e'⟩ := (back e).elim fun _ s => s.2.2.1 H y rfl
  refine lt_of_le_of_lt (Nat.add_le_add_left (card_le_card fun j hj => ?_) _) (B H i r' x' y' n' e')
  rw [mem_filter] at hj ⊢
  refine ⟨hj.1, fun gd => hj.2 ⟨fun c => gd.1 ?_, fun p p' r r' x x' n n' a a' => ?_⟩⟩
  · exact List.mem_filterMap.2 ⟨.corrupt j, (J.cor j).2 ((J.cor' j).1 (unsealed_corrupt.1 c)), rfl⟩
  · obtain ⟨_, _, _, a⟩ := (back a).elim fun _ s => s.2.2.2.1 _ _ rfl
    obtain ⟨_, _, _, a'⟩ := (back a').elim fun _ s => s.2.2.2.1 _ _ rfl
    exact gd.2 p p' _ _ _ _ _ _ a a'
/-- A round with its coins, on both sides. -/
theorem round_pair {i} (hi : i ∉ C) (st m H Y past) : Coupled (fun (l : _ × Tb P U K T × Tab RO) r =>
      l.1 = r.1 ∧ (∀ o, r.2 (.inl o) = l.2.2 o) ∧
      (∀ j ∉ C, ∀ n, r.2 (.inr (j, n)) = l.2.1 ((j, none), none, n)) ∧ ∀ z, z.1.2 ≠ none ∨ z.2.1 ≠ none → l.2.1 z = t z) 1 0
    ((rd (P.val T) ((i, none), none, H, Y :: past) t).bind fun a =>
      (lawWith (ro ν) (P.next i st m (U.number H) (Y i) a.1) s).map fun r => (r.1, a.2, r.2))
    (lawWith (ro (wide ν P U)) (round i st m H Y past) W) := by
  rw [round, lawWith_bind, lawWith_call]
  refine coupled_bind (ro_pair _ (wide ν P U) (z := ((i, none), none, H, Y :: past)) (z' := .inr (i, H, Y :: past)) rfl rfl .rfl
    (heq_of_eq (J.coins i hi _).symm)) fun a a' ⟨y1, y2, y3, y4, y5⟩ => ?_
  rw [← show a.1 = a'.1 from eq_of_heq y1, ← PMF.map_id (lawWith (ro (wide ν P U)) _ _)]
  refine Coupled.map ((back_run _ fun o => (y3 _ Sum.inl_ne_inr).trans (J.tab o)).mono (fun r r' ⟨z1, z2, z3⟩ =>
    ⟨z1, z2, fun j hj n => (z3 _).trans ?_, fun z hz => y2 z ?_⟩) le_rfl le_rfl)
  · by_cases d : (j, n) = (i, H, Y :: past)
    · cases d; exact y5.trans ((congrArg some (eq_of_heq y1).symm).trans y4.symm)
    · exact (y3 _ fun y => d (Sum.inr.inj y)).trans ((J.coins j hj n).trans (y2 _ fun y => d (by cases y; rfl)).symm)
  · rintro rfl; simp at hz
end Laced
theorem Shown.more {w : Log (P.padded U K T lead tell)} {j k o y ns ts i r x a n}
    (s : Shown (w.add (.step j k (.inr (.inl o)) (.inl y) ns)) i r x a n) :
    Shown (w.add (.step j k (.inr (.inl o)) (.inl y) (ns ++ ts))) i r x a n := by
  have up : ∀ {i r x a n}, .step i r x a n ∈ (unpadded (w.add (.step j k (.inr (.inl o)) (.inl y) ns))).events →
      ∃ n', .step i r x a n' ∈ (unpadded (w.add (.step j k (.inr (.inl o)) (.inl y) (ns ++ ts)))).events := fun e => by
    rcases List.mem_cons.1 e with e | e
    · cases e; exact ⟨_, List.mem_cons_self⟩
    · exact ⟨_, List.mem_cons_of_mem _ e⟩
  refine ⟨s.1, fun m e => ?_, fun H y e => ?_, fun p u e => ?_, fun t e => ?_⟩
  · obtain ⟨x', o', n', h1, h2⟩ := s.2.1 m e
    rcases List.mem_cons.1 h1 with h1 | h1
    · cases h1; exact ⟨_, _, _, List.mem_cons_self, List.mem_append_left _ h2⟩
    · exact ⟨_, _, _, List.mem_cons_of_mem _ h1, h2⟩
  · obtain ⟨_, _, _, _, h⟩ := s.2.2.1 H y e; exact ⟨_, _, _, up h⟩
  · obtain ⟨_, _, _, h⟩ := s.2.2.2.1 p u e; exact ⟨_, _, up h⟩
  · obtain ⟨_, _, h⟩ := s.2.2.2.2 t e
    exact ⟨_, _, List.mem_cons_of_mem _ ((List.mem_cons.1 h).resolve_left (by simp))⟩
/-- The last step also notes tokens that the ideal game has noted. -/
theorem Laced.more {w : Log (P.padded U K T lead tell)} {c t X s b} {g : Config (P.sealed U lead)} {W j k o y ns ts}
    (J : Laced ν C ((w.add (.step j k (.inr (.inl o)) (.inl y) ns), c), t, X, s) (b, g, W))
    (h : ∀ x ∈ ts, ∃ k, g.log.Noted j k x) :
    Laced ν C ((w.add (.step j k (.inr (.inl o)) (.inl y) (ns ++ tokens ts)), c), t, X, s) (b, g, W) :=
  { J with
    cor := fun i => (corrupt_add ..).trans ((corrupt_add ..).symm.trans (J.cor i))
    begun := fun i r => (J.begun i r).trans (by simp [Log.Started, Log.add])
    own := fun i hi => { J.own i hi with vault := fun H Y past v e => ((J.own i hi).vault H Y past v e).imp_right (·.more) }
    shown := fun i r x a n e => (J.shown i r x a n e).more
    quiet := fun i r x ⟨x', o', n, a, hx⟩ => by
      rcases List.mem_cons.1 a with a | a
      · cases a
        rcases List.mem_append.1 hx with hx | hx
        · exact J.quiet _ _ x ⟨_, _, _, List.mem_cons_self, hx⟩
        · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
          exact .inr ⟨by cases x <;> simp at h2 ⊢, h x h1⟩
      · exact J.quiet i r x ⟨x', o', n, List.mem_cons_of_mem _ a, hx⟩ }

end Resets

namespace Resets
open Classical Function Common Common.Threshold
variable {τ : Types} {O : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {ν : (x : O) → PMF (RO x)}
theorem Det.put {i s W} (d : Det (P := P) (U := U) ν i s W) {p p' v v'} (h : s.desk.procs p = some v)
    (e : v'.head = v.head ∧ v'.past = v.past) :
    Det ν i { s with desk := { s.desk with procs := update s.desk.procs p' (some v') }, mem := update s.mem p' (s.mem p) } W :=
  let ⟨μ, d⟩ := d; ⟨μ, d.put (by rw [e.1, e.2]; exact (d.proc p v h).1) (by rw [e.1, e.2]; exact (d.proc p v h).2)⟩
theorem take_cases' (i : τ.Id) (run : ℕ) (d : P.Desk U) (o : P.Order U) : d.take i run (.inr o) = (d, .refused, .none) ∨
    (∃ p H, i ∈ U.signers H ∧ d.take i run (.inr o) = ({ d with procs := update d.procs p (some ⟨H, [], none⟩) },
      .holds p (U.string H i), .fresh p)) ∨
    (∃ p p' v, d.procs p = some v ∧ d.take i run (.inr o) =
      ({ d with procs := update d.procs p' (some v) }, .holds p' (U.string v.head i), .clone p p')) ∨
    (∃ p H past X, d.procs p = some ⟨H, past, none⟩ ∧ d.take i run (.inr o) =
      ({ d with procs := update d.procs p (some ⟨H, past, some X⟩) }, .done, .post (H, X :: past))) ∨
    ∃ p H past X, o = .go p ∧ d.procs p = some ⟨H, past, some X⟩ ∧ run = (X i).1 ∧ d.take i run (.inr o) =
      ({ d with procs := update d.procs p (some ⟨H, X :: past, none⟩) }, .done, .run p H past X) := by
  rcases take_cases i run d (.inr o) with ⟨_, e, -⟩ | ⟨_, e, k | ⟨p, H, -, k⟩ | ⟨p, p', v, a, -, k⟩ | ⟨p, H, past, X, a, -, k⟩ |
    ⟨p, H, past, X, rfl, a, b, k⟩⟩ <;> cases e
  · exact .inl k
  · refine .inr (.inl ⟨p, H, ?_, k⟩)
    have := congrArg (·.2) k
    rcases o with ⟨p', H'⟩ | _ | _ | _ <;> simp only [Sessions.Desk.take] at k this <;> (repeat' split at this) <;>
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, false_and] at this
    rename_i c
    obtain ⟨-, ⟨⟩⟩ := this
    rw [if_pos c] at k
    have := congrFun (congrArg Sessions.Desk.procs (Prod.mk.inj k).1) p
    simp only [update_self, Option.some.injEq, Sessions.View.mk.injEq] at this
    exact this.1 ▸ c.2
  · exact .inr (.inr (.inl ⟨p, p', v, a, k⟩))
  · exact .inr (.inr (.inr (.inl ⟨p, H, past, X, a, k⟩)))
  · exact .inr (.inr (.inr (.inr ⟨p, H, past, X, rfl, a, b.symm, k⟩)))
/-- The machine after a round. -/
def after (s : P.Sealer U) (p : ℕ) (H : U.Head) (Y : P.Round) (past : List P.Round) (r : (P.Out × List (Note τ)) × P.Mem) :
    P.Sealer U :=
  { s with desk := { s.desk with procs := update s.desk.procs p (some ⟨H, Y :: past, none⟩) }
           mem := update s.mem p r.2, vault := update s.vault (H, Y :: past) (some r.1) }
theorem after_self (s : P.Sealer U) (p H Y past r) : (after s p H Y past r).vault (H, Y :: past) = some r.1 := update_self ..
theorem after_ne (s : P.Sealer U) (p H Y past r) {n} (h : n ≠ (H, Y :: past)) : (after s p H Y past r).vault n = s.vault n :=
  update_of_ne h ..
theorem sealed_go {lead : U.Head → Option P.Round} (f) {g : Config (P.sealed U lead)} {i p H past Y} (c : ¬ g.log.Corrupt i)
    (k : (g.state i).desk.take i (Y i).1 (.inr (.go p)) = ({ (g.state i).desk with
      procs := update (g.state i).desk.procs p (some ⟨H, Y :: past, none⟩) }, .done, .run p H past Y)) :
    (Model.static f : Model (P.sealed U lead)).answer (.step i (Y i).1 (.inr (.inl (.go p)))) g = .draw (.pure ()) fun _ =>
      (round i (g.state i).store ((g.state i).mem p) H Y past).bind fun r => .ret (some (.done, []),
        ⟨g.log.add (.step i (Y i).1 (.inr (.inl (.go p))) .done []), update g.state i (after (g.state i) p H Y past r),
          g.shared⟩) := by
  refine (answer_step f ⟨c, fun l => by cases l⟩).trans (congrArg _ (funext fun _ => ?_))
  simp only [k]
  rw [serve_onOracles (S := P.sealed U lead)]
  simp only [round, Prog.bind_eq, Prog.bind_assoc]; rfl
theorem Det.round {i s W} (d : Det (P := P) (U := U) ν i s W) {p H Y past} (h : s.desk.procs p = some ⟨H, past, some Y⟩) {r}
    (hr : r ∈ (lawWith (ro (wide ν P U)) (round i s.store (s.mem p) H Y past) W).support) :
    Keeps (ro (wide ν P U)) W r.2 ∧ (∀ y, s.vault (H, Y :: past) = some y → r.1.1 = y) ∧
    Det ν i (after s p H Y past r.1) r.2 := by
  obtain ⟨μ, d⟩ := d
  have R := repeats_random (wide ν P U)
  have k := R.keeps _ _ r hr
  rw [show s.mem p = μ (H, past) from (d.proc p _ h).1] at hr
  rcases hv : s.vault (H, Y :: past) with _ | y
  · refine ⟨k, fun _ y => (by cases y), update μ (H, Y :: past) r.1.2, ?_⟩
    have := d.seal h hv k (R.settled (round_plain i _ _ H Y past) _ r hr)
    exact { this with done := fun _ => .rfl }
  · obtain ⟨_, _, e1, -, e2⟩ := d.vault _ _ _ hv
    cases e1
    rw [e2.law, PMF.mem_support_pure_iff] at hr
    subst hr
    refine ⟨k, fun _ e => Option.some.inj e, μ, ?_⟩
    have := d.put (p := p) (v := ⟨H, Y :: past, none⟩) rfl (.inr (by rw [show _ = some y from hv]; simp))
    simp only [after, ← hv, update_eq_self]
    exact this
end Resets
