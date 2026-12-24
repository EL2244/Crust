import Graupel.Keygen.Joins.Proof.Sides.MiddlePrf
open Common Common.Hop Graupel.Proof
/-! # Resharing beside a second PRF: from real secrets of capsules to random functions -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Function Common Graupel.Proof.Hops.Tool _root_.Graupel.Reshare.Keys
open Common (Tab avg laws Game Layer)
open Graupel.Proof.Text (serve_along map_twice map_then then_assoc leaves_then)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Z W σ α : Type} {V : W → Type} {γ : Key → kem.CT → Z → Key}
  (F : Prims E L (kem.showing γ).CT) (C : Finset (Seat L))

/-! ## True tables -/
def Tabled (k : Lasts L (kem.showing γ)) : Prop := ∀ d c z, (k.1 d).2 c z = γ (kem.decaps (k.2 d).dk c) c z
theorem avg_tabled {φ ψ : Lasts L (kem.showing γ) → ℝ≥0∞} (h : ∀ k, Tabled k → φ k ≤ ψ k) :
    avg (fixed (fun _ => ()) (rings L (kem.showing γ))) φ ≤ avg (fixed (fun _ => ()) (rings L (kem.showing γ))) ψ := by
  rw [avg_rings, avg_rings]
  refine avg_le_avg fun k m => avg_le_avg fun _ _ => avg_le_avg fun _ _ => h _ fun d c z => ?_
  obtain ⟨y, -, e⟩ := (PMF.mem_support_map_iff ..).1 (pairs_support m d)
  show (k d.1 d.2).1.2 c z = γ (kem.decaps (k d.1 d.2).2 c) c z
  rw [← e]
def realSide (k : Lasts L (kem.showing γ)) (y : Side L kem Z) (_ : σ) : Prog W V Key := pure (γ (kem.decaps (k.2 y.1).dk y.2.1) y.2.1 y.2.2)
theorem ran_tables {k : Lasts L (kem.showing γ)} (t : Tabled k) (h : (x : StoreCall L kem.CT) → σ → Prog W V (x.Ans × σ)) (fin p s) :
    ran h fin (Prog.via (byTables k.1) p) s = ran (α := α) (ext h (realSide (kem := kem) k)) fin p s := by
  rw [ran, ran, Text.serve_via]
  congr 2; funext x s
  rcases x with x | ⟨d, c, z⟩
  · exact Text.bind_done _
  · show Prog.ret ((k.1 d).2 c z, s) = _
    rw [t]; rfl
theorem kept_ext {D : σ → Prop} {h : (x : StoreCall L kem.CT) → σ → Prog W V (x.Ans × σ)} {side : Side L kem Z → σ → Prog W V Key}
    (a : ∀ x s, D s → Leaves (D ·.2) (h x s)) (x s) (d : D s) : Leaves (D ·.2) (ext h side x s) := by
  rcases x with x | y
  exacts [a x s d, leaves_then (leaves_true _) fun _ _ => d]
variable (b : Bool) (k : Lasts L (kem.showing γ)) (use : Keys.Use L kem.CT V)
theorem hostAt_forward : hostAt F C false b k use = kemHost F C b k use := by
  funext ⟨s, x⟩ t; cases x <;> rfl
theorem kemSide_true : kemSide (W := W) (V := V) C true k = realSide (kem := kem) k := by
  funext y t; simp [kemSide, realSide]

/-! ## Forward -/
theorem first_le {B B'} (r : Reads C B B') : wins lawL (kemRun F C true useL B) (fun _ => none) ≤
    wins lawL (kemRunAt F C false true (finK false true) B') fun _ => none := by
  rw [kemRun, kemRunAt, wins_first, wins_first]
  refine avg_tabled fun k t => le_of_eq ?_
  rw [r k, ran_tables t, hostAt_forward, kemSide_true]
  rfl
def Shut (t : Vault L kem.CT × Made L kem.CT) : Prop := ∀ e ∈ t.2, e.1.1 ∉ C
theorem shut_kept (back x t) (h : Shut C t) : Leaves (Shut C ·.2) (hostAt F C back b k use x t) := by
  have plain (x) : Leaves (Shut C ·.2) (plainAt F C back b k use x t) := leaves_then (leaves_true _) fun _ _ => h
  obtain ⟨s, x⟩ := x
  cases x
  case send =>
    rw [hostAt]; split_ifs with c
    any_goals exact plain _
    all_goals first
      | exact fun _ e m => (List.mem_cons.1 m).elim (fun u => u ▸ c.2) (h e)
      | exact fun _ _ e m => (List.mem_cons.1 m).elim (fun u => u ▸ c.2) (h e)
  all_goals exact plain _
theorem side_cases {t : Vault L kem.CT × Made L kem.CT} {caps : List (Seat L × kem.CT)} (e : t.2.map (·.1) = caps) (h : Shut C t) (y : Side L kem Z) :
    ((y.1, y.2.1) ∉ caps ∧ kemSide (W := W) (V := V) C false k y t = realSide (kem := kem) k y t) ∨
    (y.1, y.2.1) ∈ caps ∧ ∃ w, ((y.1, y.2.1), w) ∈ t.2 ∧ kemSide (W := W) (V := V) C false k y t = pure (γ w y.2.1 y.2.2) := by
  cases f : t.2.lookup (y.1, y.2.1) with
  | none =>
    refine .inl ⟨fun u => ?_, by simp [kemSide, realSide, f]⟩
    obtain ⟨x, m, i⟩ := List.mem_map.1 (e ▸ u : (y.1, y.2.1) ∈ t.2.map (·.1))
    simpa [i] using List.lookup_eq_none_iff.1 f x m
  | some w =>
    have m : ((y.1, y.2.1), w) ∈ t.2 := by
      obtain ⟨l₁, l₂, i, -⟩ := List.lookup_eq_some_iff.1 f; simp [i]
    exact .inr ⟨e ▸ List.mem_map.2 ⟨_, m, rfl⟩, w, m, by simp only [kemSide, f, if_neg (show y.1 ∉ C from h _ m)]; rfl⟩
theorem second_le (B : Caller L γ) : wins lawL (kemRunAt F C false false (finK false false) B) (fun _ => none) ≤
    wins lawR (runAt F C (useR F 4) (keyR γ) B) fun _ => none := by
  rw [kemRunAt, runAt, wins_first, wins_first]
  refine avg_le_avg fun k _ => ran_le (fun t T v' T' => RelFour (kem := kem.showing γ) t T v' T' ∧ Shut C t) Twice
    (kept_ext (hostAt_forward F C false (bared k) useL ▸ twice_stays F C false (bared k) useL))
    (fun _ _ h => by simp [finK, show ¬ _ from h]) (fun a t _ v' _ r h => ?_) (fun x t T v' T' r => ?_) _ _ _ _ _
    ⟨⟨tie_start C _ (fun _ h => h.trans_le (by omega)) (by simp [lev]) (by omega) .., fun _ _ => rfl, rfl, nofun, fun _ _ => rfl⟩, nofun⟩
  · simp only [finK, verdictAt, fitting, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, if_false] at h
    refine (r.1.tie.fin a).2 ?_
    simp only [sound, Bool.and_eq_true]
    exact ⟨h.1.1, decide_eq_true ⟨h.1.2, by rw [← r.1.caps, List.map_map]; exact h.2⟩⟩
  rcases x with x | y
  · have s := step_four F C (bared k) x t T v' T' r.1
    rw [← hostAt_forward] at s
    exact (s.leaves (shut_kept F C false _ useL false x t r.2) (leaves_true _)).mono fun _ _ _ _ u =>
      u.1.imp_left fun w => ⟨w.1, w.2, u.2.1⟩
  refine Le.map ?_
  rcases side_cases (V := PrfAsk.Ans (L := L) (CT := kem.CT)) C (bared k) (r.1.caps.trans r.1.tie.caps) r.2 y with ⟨n, e⟩ | ⟨n, w, m, e⟩
  · rw [e, sideOn, if_neg n]; exact .pure (.inl ⟨rfl, r⟩)
  · rw [e, sideOn, if_pos n]
    exact Le.mapR (Le.callR (a := γ w y.2.1 y.2.2) (r.1.old _ m) (.inl ⟨rfl, r⟩))

/-! ## Back -/
theorem le_right (p : Prog _ (PrfAsk.Ans (L := L) (CT := kem.CT)) α) : ∀ (T : TR L kem.CT) (T' : TL L kem.CT), (∀ z, T (.inr z) = T' z) →
    Le lawR lawL (p.via fun c => id <$> call (Sum.inr c)) T p T' fun a U b U' =>
      a = b ∧ (∀ z, U (.inr z) = U' z) ∧ ∀ n, U (.inl n) = T (.inl n) := by
  induction p with
  | ret a => exact fun T T' e => .pure ⟨rfl, e, fun _ => rfl⟩
  | draw q f ih => exact fun T T' e => Le.draw (f := fun b => (f b).via _) (f' := f) fun b => ih b T T' e
  | ask z f ih =>
    intro T T' e
    have old {T : TR L kem.CT} {T' : TL L kem.CT} (e : ∀ z, T (.inr z) = T' z) {v} (o : T' z = some v) :
        Le lawR lawL ((Prog.ask z f).via fun c => id <$> call (Sum.inr c)) T (.ask z f) T' fun a U b U' =>
          a = b ∧ (∀ z, U (.inr z) = U' z) ∧ ∀ n, U (.inl n) = T (.inl n) :=
      fun k k' w => (wins_old (z := Sum.inr z) ((e z).trans o) fun b =>
        ((f b).via fun c => id <$> call (R := Keys.Both.Ans) (Sum.inr c)) >>= k).trans_le
          ((ih v T T' e k k' w).trans_eq (wins_old o fun b => f b >>= k').symm)
    cases o : T' z with
    | some v => exact old e o
    | none =>
      refine Le.fill (z := Sum.inr z) ((e z).trans o) o id (PMF.map_id _) fun v => (old (fun y => ?_) (set_self ..)).mono
        fun _ _ _ _ u => ⟨u.1, u.2.1, fun n => (u.2.2 n).trans (set_ne _ _ Sum.inl_ne_inr)⟩
      by_cases q : y = z
      · subst q; exact (set_self T (Sum.inr y) v).trans (set_self T' y v).symm
      · exact (set_ne _ _ fun i => q (Sum.inr.inj i)).trans ((e y).trans (set_ne _ _ q).symm)
theorem vault_four {l : Made L kem.CT} {v : Vault L kem.CT} (e : b = true ∨ l.map (·.1) = v.caps) (x) :
    vault F C 4 false (kemMeans b k use l) x v = vault F C 4 false (means k use) x v := by
  obtain ⟨s, x⟩ := x
  cases x
  case link r me j tid got =>
    rw [vault_link, vault_link]
    congr 1; funext y; congr 1
    unfold linkKey
    refine ite_congr rfl (fun _ => rfl) fun _ => congrArg (· >>= _) ?_
    refine ite_congr rfl (fun _ => rfl) fun n => congrArg (_ <$> pure ·) ?_
    rcases e with rfl | e
    · simp
    cases f : l.lookup (s, got) with
    | none => rfl
    | some w =>
      obtain ⟨l₁, l₂, i, -⟩ := List.lookup_eq_some_iff.1 f
      exact (n ⟨le_rfl, e ▸ List.mem_map.2 ⟨((s, got), w), by simp [i], rfl⟩⟩).elim
  all_goals rfl
theorem caps_same {level} (m : Means L (kem.showing γ) V) (s x v) (no : ∀ r me f j tid dest, x = .send r me f j tid dest → ¬ (s ∉ C ∧ dest ∉ C)) :
    Leaves (·.2.caps = v.caps) (vault F C level false m (s, x) v) := by
  cases x
  case link =>
    rw [vault_link]
    cases Option.filter (fun _ => decide (s ∉ C)) _
    exacts [rfl, leaves_then (leaves_true _) fun _ _ => rfl]
  case send => exact leaves_then (leaves_true _) fun _ _ => if_neg (no _ _ _ _ _ _ rfl)
  case test => rw [vault_test, if_neg (by simp)]; exact leaves_then (leaves_true _) fun _ _ => rfl
  all_goals exact leaves_then (leaves_true _) fun _ _ => rfl
structure RelBack (v : Vault L kem.CT) (T : TR L kem.CT) (t : Vault L kem.CT × Made L kem.CT) (T' : TL L kem.CT) : Prop where
  (same : t.1 = v) (agree : ∀ z, T (.inr z) = T' z) (caps : t.2.map (·.1) = v.caps) (shut : Shut C t)
  (old : ∀ e ∈ t.2, T (.inl (.capsule e.1.2)) = some e.2) (new : ∀ c ∉ t.2.map (·.1.2), T (.inl (.capsule c)) = none)
theorem step_back (x v T t T') (r : RelBack C v T t T') : Le lawR lawL (vault F C 4 false (means k (useR F 0)) x v) T
    (hostAt F C true false k useL x t) T' fun a U b U' => a.1 = b.1 ∧ RelBack C a.2 U b.2 U' ∨ Clash a.2 := by
  obtain ⟨v', l⟩ := t
  obtain rfl : v' = v := r.same
  obtain ⟨s, x⟩ := x
  have plain (no : ∀ r me f j tid dest, x = .send r me f j tid dest → ¬ (s ∉ C ∧ dest ∉ C)) :
      Le lawR lawL (vault F C 4 false (means k (useR F 0)) (s, x) v') T (plainAt F C true false k useL (s, x) (v', l)) T'
        fun a U b U' => a.1 = b.1 ∧ RelBack C a.2 U b.2 U' ∨ Clash a.2 := by
    have e : vault F C 4 false (means k (useR F 0)) (s, x) v' =
        (vault F C 4 false (means k useL) (s, x) v').via fun c => id <$> call (Sum.inr c) := by
      rw [vault_via, ← useR_zero]; rfl
    rw [e, plainAt]
    erw [vault_four F C false k useL (.inr r.caps)]
    refine Le.mapR (((le_right _ T T' r.agree).leaves (leaves_true _) (caps_same F C _ s x v' no)).mono ?_)
    rintro a U _ U' ⟨⟨rfl, i, j⟩, -, c⟩
    exact .inl ⟨rfl, rfl, i, r.caps.trans c.symm, r.shut, fun e m => (j _).trans (r.old e m), fun e m => (j _).trans (r.new e m)⟩
  cases x
  case send q me fresh j tid dest =>
    rw [hostAt]
    by_cases c : s ∉ C ∧ dest ∉ C
    swap; · rw [if_neg c]; exact plain fun _ _ _ _ _ _ u => by cases u; exact c
    rw [if_pos c, vault_send, if_pos ⟨by omega, c⟩]
    simp only [if_pos (And.intro (le_refl 4) c)]
    refine .mapL (Le.draw (f := fun u => pure (kem.encaps (k.1 dest).1 u)) fun u => ?_)
    by_cases old : (kem.encaps (k.1 dest).1 u).1 ∈ l.map (·.1.2)
    · refine .all (D := (· = kem.encaps (k.1 dest).1 u)) rfl ?_
      rintro _ _ _ _ rfl
      refine .inr fun w => ?_
      rw [afterSend] at w
      dsimp only at w
      rw [if_pos c, ← r.caps, List.map_cons, List.map_map] at w
      exact (List.nodup_cons.1 w).1 old
    have n := r.new _ old
    refine Le.fillDraw (z := Sum.inl (.capsule (kem.encaps (k.1 dest).1 u).1)) n fun w => .pure (.inl ⟨rfl, rfl,
      fun z => (set_ne _ _ Sum.inr_ne_inl).trans (r.agree z), ?_, fun e m => ?_, fun e m => ?_, fun y m => ?_⟩)
    · exact (congrArg (_ :: ·) r.caps).trans (if_pos c).symm
    · exact (List.mem_cons.1 m).elim (fun i => i ▸ c.2) (r.shut e)
    · exact (List.mem_cons.1 m).elim (fun i => i ▸ set_self ..) fun m => ext_set n _ _ _ (r.old e m)
    · exact (set_ne _ _ fun i => m (List.mem_cons.2 (.inl (Name.capsule.inj (Sum.inl.inj i))))).trans
        (r.new y fun i => m (List.mem_cons_of_mem _ i))
  all_goals exact plain nofun
theorem third_le (B : Caller L γ) : wins lawR (runAt F C (useR F 0) (keyR γ) B) (fun _ => none) ≤
    wins lawL (kemRunAt F C true false (fun a t => sound a t.1) B) fun _ => none := by
  rw [kemRunAt, runAt, wins_first, wins_first]
  refine avg_le_avg fun k _ => ran_le (RelBack C) Clash
    (kept_ext fun x v h => leaves_imp (vault_grows F C 4 false _ x v) fun _ g => g.clash h)
    (fun _ _ h => by simp [sound, show ¬ _ from h]) (fun a _ _ _ _ r h => r.same ▸ h) (fun x v T t T' r => ?_) _ _ _ _ _
    ⟨rfl, fun _ => rfl, rfl, nofun, nofun, fun _ _ => rfl⟩
  rcases x with x | y
  · exact step_back F C _ x v T t T' r
  refine Le.map ?_
  rcases side_cases (V := PrfAsk.Ans (L := L) (CT := kem.CT)) C (bared k) r.caps r.shut y with ⟨n, e⟩ | ⟨n, w, m, e⟩
  · rw [e, sideOn, if_neg n]; exact .pure (.inl ⟨rfl, r⟩)
  · rw [e, sideOn, if_pos n]
    exact Le.mapL (Le.callL (b := γ w y.2.1 y.2.2) (r.old _ m) (.inl ⟨rfl, r⟩))
theorem last_le {B B'} (r : Reads C B B') : wins lawL (kemRunAt F C true true (fun a t => sound a t.1) B') (fun _ => none) ≤
    wins lawL (storeRun F C 4 false useL (finAt 4) B) fun _ => none := by
  rw [storeRun, kemRunAt, wins_first, wins_first]
  refine avg_tabled fun k t => le_of_eq (congrArg (wins lawL · _) ?_)
  rw [r k, ran_tables t, kemSide_true, ran, ran]
  refine Eq.symm ((congrArg (· >>= fun r : Bool × Vault L kem.CT => pure (finAt 4 r.1 r.2)) (serve_along
    (H := ext (kem := kem) (vault (kem := kem.showing γ) F C 4 false (means k useL)) (realSide (kem := kem) k))
    (h := ext (kem := kem) (hostAt (kem := kem) (γ := γ) F C true true (bared (kem := kem) k) useL) (realSide (kem := kem) (bared (kem := kem) k))) Prod.fst ?_
    (B' (issued C (bared k))) (Vault.start (kem := kem.showing γ) C 4 k.2, []))).trans (map_then ..))
  rintro (⟨s, x⟩ | y) t
  swap; · rfl
  have plain : vault F C 4 false (means k useL) (s, x) t.1 = (fun r => (r.1, r.2.1)) <$> plainAt F C true true (bared k) useL (s, x) t := by
    rw [plainAt, map_twice]
    erw [vault_four F C true (bared k) useL (.inl rfl)]
    exact (id_map _).symm
  show vault F C 4 false (means k useL) (s, x) t.1 = _ <$> hostAt F C true true (bared k) useL (s, x) t
  cases x
  case send q me fresh j tid dest =>
    rw [hostAt]
    by_cases c : s ∉ C ∧ dest ∉ C
    · rw [if_pos c, vault_send, if_pos ⟨by omega, c⟩]
      simp only [if_pos (And.intro (le_refl 4) c)]
      rfl
    · rw [if_neg c]; exact plain
  all_goals exact plain

/-! ## The complement -/
theorem wins_not (back b) (B : Caller L γ) {f g : Bool → Vault L kem.CT × Made L kem.CT → Bool} :
    let p (f) := (wins lawL (kemRunAt F C back b f B) fun _ => none).toReal
    ((∀ a t, f a t = true → g a t = false) → p f + p g ≤ 1) ∧ ((∀ a t, f a t = false → g a t = true) → 1 ≤ p f + p g) := by
  intro p
  let q : Prog _ (PrfAsk.Ans (L := L) (CT := kem.CT)) _ := closed (rings L (kem.showing γ)) >>= fun k => (B (issued C (bared k))).serve
    (ext (hostAt F C back b (bared k) useL) (kemSide C b (bared k))) (Vault.start (kem := kem.showing γ) C (lev back) k.2, [])
  have form (f) : wins lawL (kemRunAt F C back b f B) (fun _ => none) = avg (Common.lazyT lawL q fun _ => none) fun r => indB (f r.1.1 r.1.2) := by
    rw [show kemRunAt F C back b f B = q >>= fun r => pure (f r.1 r.2) from (then_assoc ..).symm, wins_bind]
    exact congrArg _ (funext fun _ => wins_pure ..)
  have sum : p f + p g = (avg (Common.lazyT lawL q fun _ => none) fun r => indB (f r.1.1 r.1.2) + indB (g r.1.1 r.1.2)).toReal := by
    refine (ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).symm.trans (congrArg _ ?_)
    refine (congrArg₂ _ (form f) (form g)).trans ?_
    simp only [avg, mul_add, ENNReal.tsum_add]
  have top : avg (Common.lazyT lawL q fun _ => none) (fun r => indB (f r.1.1 r.1.2) + indB (g r.1.1 r.1.2)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) ((avg_le_avg (F' := fun _ => 2) fun r _ => by
      cases f r.1.1 r.1.2 <;> cases g r.1.1 r.1.2 <;> simp [indB, one_add_one_eq_two]).trans_eq (avg_const ..))
  rw [sum]
  refine ⟨fun h => ENNReal.toReal_le_of_le_ofReal zero_le_one ((avg_le_avg (F' := fun _ => 1) fun r _ => ?_).trans_eq
    ((avg_const ..).trans ENNReal.ofReal_one.symm)), fun h => ENNReal.toReal_one.symm.trans_le (ENNReal.toReal_mono top
      ((avg_const _ 1).symm.trans_le (avg_le_avg fun r _ => ?_)))⟩
  · have := h r.1.1 r.1.2
    revert this; cases f r.1.1 r.1.2 <;> cases g r.1.1 r.1.2 <;> simp [indB]
  · have := h r.1.1 r.1.2
    revert this; cases f r.1.1 r.1.2 <;> cases g r.1.1 r.1.2 <;> simp [indB]
theorem middle : Middle := fun _ L kem _ γ F C B B' r => by
  have a := toReal_le (first_le F C r)
  have b := toReal_le (second_le F C B')
  have c := toReal_le (third_le F C B')
  have d := toReal_le (last_le F C r)
  have e := (wins_not F C true false B' (f := finK true false) (g := fun a t => sound a t.1)).1 fun a t h => by
    simp only [finK, verdictAt, if_true, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
  have f := (wins_not F C true true B' (f := finK true true) (g := fun a t => sound a t.1)).2 fun a t h => by
    simpa [finK, verdictAt] using h
  have g (back) := le_abs_self ((both F true).chance (fun _ => (toBoth F C back).run B' ()) -
    (both F false).chance fun _ => (toBoth F C back).run B' ())
  have h := neg_le_abs ((both F true).chance (fun _ => (toBoth F C true).run B' ()) -
    (both F false).chance fun _ => (toBoth F C true).run B' ())
  have i := g false
  rw [kems_eq, prfs_false, Fintype.sum_bool]
  simp only [kems_at, advantage, both_true, both_false, if_true, Bool.false_eq_true, if_false] at h i e f ⊢
  linarith
end Graupel.Reshare.Joins.Sides
