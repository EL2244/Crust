import Refine.Nilas.Proof.Game.Defer
import Refine.Nilas.Proof.Game.Back
/-! # The relay that draws at a corruption, under any host

Two hosts stand between the eager relay and the relay of the statement. Both read the permutations from a private table at a
corruption, and `earlyStep` also reads each one when its lot is made. -/
noncomputable section
namespace Refine.Nilas.Code
open Common Rust nilas Classical Function
open scoped ENNReal

abbrev Spot := ℕ × Option ℕ
abbrev Tab := Spot → Option (Equiv.Perm Fresh)
abbrev Shown := Drawn × (ℕ → Option Drawn)
abbrev Priv := Prog Spot fun _ => Equiv.Perm Fresh
def lotLaw (Y : Setting) : Spot → PMF (Equiv.Perm Fresh) | (_, none) => keeping Y.shareFrom | (_, some _) => keeping Y.nonceFrom
variable {Y : Setting}
def lot {β : Type} (z : Spot) (f : Fresh → β) (back : β → PMF Fresh) (v : β) : Priv Fresh :=
  if v ∈ Set.range f then (fun π => π (invFun f v)) <$> call (R := fun _ => Equiv.Perm Fresh) z else sample (back v)
def Note.reads (ℓ : ℕ) (r : Note) (m : Nilas.Run Bytes Y.row.b) : Priv Shown := do
  let D ← lot (ℓ, none) Y.shareFrom Y.shareBack (m.s, m.op)
  let ns ← each r.made fun n => match r.nonces n.val, (m.nonces n.val).or ((r.spent.zip m.spent).lookup n.val) with
    | some seed, some e => (fun D => some (seed, D)) <$> lot (ℓ, some n.val) Y.nonceFrom Y.nonceBack (e.y, e.op)
    | _, _ => pure none
  pure ((r.share, D), fun n => if h : n < r.made then ns ⟨n, h⟩ else none)
def shows (mine : List ((ℕ × Note) × Nilas.Run Bytes Y.row.b)) : Priv (List Shown) :=
  mine.mapM fun x => x.1.2.shown.elim (x.1.2.reads x.1.1 x.2) pure
variable {σ : Type} (h : (x : Nilas.Move Y.P Y.I) → σ → PMF (x.Reply × σ))
def lateStep (x : Move Y) (u : Notes × σ) : PMF (x.Reply × Notes × σ) :=
  (lawWith h (relay x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
def readStep : (x : Move Y) → Notes × Tab × σ → PMF (x.Reply × Notes × Tab × σ)
  | .corrupt p, u => (h (.corrupt p) u.2.2).bind fun r => match r.1 with
    | some v => (lawWith (read (lotLaw Y)) (shows ((u.1.runsOf p).zip v.2)) u.2.1).map fun w =>
        (some (v.1, coinsOf p u.1.coins, w.1), u.1.showing p ((((u.1.runsOf p).zip v.2).map (·.1.1)).zip w.1), w.2, r.2)
    | none => PMF.pure (none, u.1, u.2.1, r.2)
  | x, u => (lateStep h x (u.1, u.2.2)).map fun r => (r.1, r.2.1, u.2.1, r.2.2)
def newSpot : (x : Move Y) → Notes → x.Reply → Option Spot
  | .offer .., t, some _ => some (t.next, none)
  | .commit ℓ, t, some (.Ok _) => (t.runs ℓ).map fun r => (ℓ, some r.made)
  | _, _, _ => none
def earlyStep (x : Move Y) (u : Notes × Tab × σ) : PMF (x.Reply × Notes × Tab × σ) :=
  (readStep h x u).bind fun w => (newSpot x u.1 w.1).elim (PMF.pure w) fun z =>
    (read (lotLaw Y) z w.2.2.1).map fun v => (w.1, w.2.1, v.2, w.2.2.2)
theorem readStep_other {x : Move Y} (hx : ∀ p, x ≠ .corrupt p) (u) :
    readStep h x u = (lateStep h x (u.1, u.2.2)).map fun r => (r.1, r.2.1, u.2.1, r.2.2) := by
  cases x <;> first | rfl | exact absurd rfl (hx _)

theorem idle_mean {α Z V : Type} {ν : Z → PMF V} (p : PMF α) {Φ : α → (Z → Option V) → ℝ≥0∞} (hΦ : ∀ a, Idle ν (Φ a)) :
    Idle ν fun T => mean p (Φ · T) := fun z T => by rw [mean_comm]; exact mean_congr _ fun a _ => hΦ a z T
theorem step_idle (x : Move Y) (t s) (Φ : x.Reply × Notes × Tab × σ → ℝ≥0∞) (hΦ : ∀ r t s, Idle (lotLaw Y) fun T => Φ (r, t, T, s)) :
    (Idle (lotLaw Y) fun T => mean (readStep h x (t, T, s)) Φ) ∧
      ∀ T, mean (earlyStep h x (t, T, s)) Φ = mean (readStep h x (t, T, s)) Φ := by
  refine ⟨?_, fun T => ?_⟩
  · by_cases c : ∃ p, x = .corrupt p
    · obtain ⟨p, rfl⟩ := c
      simp only [readStep, mean_bind]
      refine idle_mean _ fun r => ?_
      cases r.1 with
      | none => simpa only [mean_pure] using hΦ _ _ _
      | some v => simp only [mean_map]; exact idle_run _ _ (fun a T => Φ (some (v.1, coinsOf p t.coins, a),
          t.showing p ((((t.runsOf p).zip v.2).map (·.1.1)).zip a), T, r.2)) fun a => hΦ _ _ _
    · simp only [readStep_other h fun p e => c ⟨p, e⟩, mean_map]
      exact idle_mean _ fun r => hΦ _ _ _
  · rw [earlyStep, mean_bind]
    refine mean_congr _ fun w _ => ?_
    cases newSpot x t w.1 with
    | none => exact mean_pure ..
    | some z => rw [Option.elim_some, mean_map]; exact (hΦ _ _ _ z _).symm

/-! ## A first read is the written draw -/
theorem Once.map {Z V α β : Type} {ν : Z → PMF V} {q : Prog Z (fun _ => V) α} {p A} (h : Once ν q p A) (f : α → β) :
    Once ν (f <$> q) (f <$> p) A := (h.bind (fun a => Once.ret (f a)) (Set.disjoint_empty _)).mono (by rw [Set.union_empty])
theorem once_lot {β : Type} {z : Spot} {f : Fresh → β} {back : β → PMF Fresh} (e : lotLaw Y z = keeping f)
    (law : ∀ v ∈ Set.range f, (keeping f).map (fun π => π (invFun f v)) = back v) (v : β) :
    Once (lotLaw Y) (lot z f back v) (back v) {z} := by
  unfold lot; split
  · next c => rw [← law v c, ← e]; exact Once.one z _
  · exact (Once.draw _).mono (Set.empty_subset _)
theorem once_reads (ok : Y.Ok) (ℓ : ℕ) (r : Note) (m : Nilas.Run Bytes Y.row.b) :
    Once (lotLaw Y) (r.reads ℓ m) (r.draws m) {z | z.1 = ℓ} := by
  refine ((once_lot (z := (ℓ, none)) rfl (fun _ => shareBack_eq ok) _).bind (fun D => (Once.each r.made (fun n => (ℓ, some n))
    (fun _ _ e => by simpa using e) fun n => ?_).bind (fun _ => Once.ret _) (Set.disjoint_empty _)) ?_).mono ?_
  · cases r.nonces n.val <;> cases (m.nonces n.val).or ((r.spent.zip m.spent).lookup n.val)
    exacts [(Once.ret _).mono (Set.empty_subset _), (Once.ret _).mono (Set.empty_subset _), (Once.ret _).mono (Set.empty_subset _),
      (once_lot (z := (ℓ, some n.val)) rfl (fun _ => nonceBack_eq ok) _).map _]
  · rw [Set.union_empty, Set.disjoint_singleton_left]; rintro ⟨i, c⟩; cases c
  · rw [Set.union_empty]; rintro _ (rfl | ⟨i, rfl⟩) <;> rfl
/-- The table holds only lots of runs that a corruption has shown. -/
def Unread (t : Notes) (T : Tab) : Prop := ∀ z, T z ≠ none → z.1 < t.next ∧ ∃ y, t.runs z.1 = some y ∧ y.shown ≠ none
theorem mem_runsOf {t : Notes} {p x} (hx : x ∈ t.runsOf p) : x.1 < t.next ∧ t.runs x.1 = some x.2 := by
  obtain ⟨ℓ, hℓ, e⟩ := List.mem_filterMap.1 hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨List.mem_range.1 hℓ, (Option.filter_eq_some_iff.1 hy).1⟩
theorem zip_sub {α β : Type} : ∀ (l : List α) (l' : List β), ((l.zip l').map Prod.fst).Sublist l
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: l, _ :: l' => (zip_sub l l').cons₂ _
theorem lookup_zip {β : Type} {a : ℕ} : ∀ {l : List ℕ} {l' : List β}, a ∈ l → l.length ≤ l'.length → (l.zip l').lookup a ≠ none
  | b :: l, c :: l', hl, e => by
    rw [List.zip_cons_cons, List.lookup_cons]
    by_cases d : a = b
    · simp [d]
    · rw [beq_false_of_ne d]; exact lookup_zip ((List.mem_cons.1 hl).resolve_left d) (Nat.le_of_succ_le_succ e)
theorem relay_shown {x : Move Y} (hx : ∀ p, x ≠ .corrupt p) (t : Notes) : Leaves (fun r => t.next ≤ r.2.next ∧
    ∀ ℓ < t.next, (r.2.runs ℓ).map (·.shown) = (t.runs ℓ).map (·.shown)) (relay x t) := by
  have up : ∀ {ℓ y} (y' : Note), t.runs ℓ = some y → y'.shown = y.shown → ∀ j,
      (update t.runs ℓ (some y') j).map (·.shown) = (t.runs j).map (·.shown) := fun {ℓ y} y' e e' j => by
    by_cases c : j = ℓ
    · subst c; rw [update_self, e]; exact congrArg some e'
    · rw [update_of_ne c]
  have noted : ∀ {ℓ fits} {f : Note → Below Y (Said × Notes)} {P : Said × Notes → Prop}, P (none, t) →
      (∀ y, t.runs ℓ = some y → Leaves P (f y)) → Leaves P (onNote ℓ t fits f) := fun {ℓ fits f P} a b => by
    unfold onNote; split
    · next y e => split; exacts [b y e, a]
    · exact a
  cases x with
  | point x => exact fun _ => ⟨le_rfl, fun _ _ => rfl⟩
  | offer p l i =>
    simp only [relay]; split
    · exact fun _ r => by cases r; exacts [⟨le_rfl, fun _ _ => rfl⟩, ⟨Nat.le_succ _, fun ℓ c => by dsimp only; rw [update_of_ne c.ne]⟩]
    · exact ⟨le_rfl, fun _ _ => rfl⟩
  | «open» ℓ r τ =>
    refine noted ⟨le_rfl, fun _ _ => rfl⟩ fun y e => ?_
    dsimp only; split; · exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
    split; · exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
    split; · exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
    exact fun r => by cases r <;> exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
  | commit ℓ => exact noted ⟨le_rfl, fun _ _ => rfl⟩ fun y e _ r => by cases r <;> exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
  | finish ℓ r =>
    refine noted ⟨le_rfl, fun _ _ => rfl⟩ fun y e => ?_
    split; · exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
    exact fun r => by cases r <;> exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
  | reveal ℓ n r c M =>
    refine noted ⟨le_rfl, fun _ _ => rfl⟩ fun y e => ?_
    dsimp only; split; · exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
    split; · exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
    exact fun r => by cases r <;> exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
  | answer ℓ n r =>
    refine noted ⟨le_rfl, fun _ _ => rfl⟩ fun y e => ?_
    dsimp only; split; · exact ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩
    exact fun r => by cases r; exacts [⟨le_rfl, fun j _ => up _ e (by dsimp only; split <;> rfl) j⟩, ⟨le_rfl, fun j _ => up _ e (by rfl) j⟩]
  | other p c M => exact fun r => by cases r <;> exact ⟨le_rfl, fun _ _ => rfl⟩
  | corrupt p => exact absurd rfl (hx p)
abbrev Mine (Y : Setting) := List ((ℕ × Note) × Nilas.Run Bytes Y.row.b)
def drawAll (l : Mine Y) : PMF (List Shown) := l.mapM fun x => x.1.2.shown.elim (x.1.2.draws x.2) PMF.pure
theorem once_shows (ok : Y.Ok) (t : Notes) (p : ℕ) (v : List (Nilas.Run Bytes Y.row.b)) :
    Once (lotLaw Y) (shows ((t.runsOf p).zip v)) (drawAll ((t.runsOf p).zip v))
      {z | ∃ x ∈ (t.runsOf p).zip v, z ∈ {z : Spot | z.1 = x.1.1 ∧ x.1.2.shown = none}} := by
  have pw₀ : (t.runsOf p).Pairwise fun x y => x.1 ≠ y.1 := List.Pairwise.filterMap _ (fun a a' (n : a ≠ a') b hb b' hb' => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb'
    exact n) List.nodup_range
  have pw : ((t.runsOf p).zip v).Pairwise fun x y => x.1.1 ≠ y.1.1 :=
    (List.pairwise_map (f := Prod.fst) (R := fun x y : ℕ × Note => x.1 ≠ y.1)).1 (pw₀.sublist (zip_sub _ v))
  refine Once.mapM (A := fun x : (ℕ × Note) × Nilas.Run Bytes Y.row.b => {z : Spot | z.1 = x.1.1 ∧ x.1.2.shown = none})
    (fun x => ?_) _ (pw.imp fun n => Set.disjoint_left.2 fun z a b => n (a.1.symm.trans b.1))
  cases x.1.2.shown with
  | none => rw [Option.elim_none, Option.elim_none]; exact (once_reads ok _ _ _).mono fun z c => ⟨c, rfl⟩
  | some d => rw [Option.elim_some, Option.elim_some]; exact (Once.ret _).mono (Set.empty_subset _)
theorem late_corrupt (p : ℕ) (t : Notes) (s : σ) : lateStep h (.corrupt p) (t, s) = (h (.corrupt p) s).bind fun r => match r.1 with
    | some v => (drawAll ((t.runsOf p).zip v.2)).map fun ds =>
        (some (v.1, coinsOf p t.coins, ds), t.showing p ((((t.runsOf p).zip v.2).map (·.1.1)).zip ds), r.2)
    | none => PMF.pure (none, t, r.2) := by
  have one : ∀ {α β γ : Type} (P : PMF α) (k : α → β) (f : β × σ → γ) (s : σ), (lawWith h (sample P >>= fun a => pure (k a)) s).map f =
      P.map fun a => f (k a, s) := fun P k f s => PMF.map_comp (fun a => (k a, s)) P f
  rw [lateStep, relay, lawWith_bind, show lawWith h (ask (.corrupt p)) s = h (.corrupt p) s from PMF.bind_pure _, PMF.map_bind]
  refine congrArg _ (funext fun ⟨r, s'⟩ => ?_)
  cases r with
  | none => exact PMF.pure_map _ _
  | some v => exact one _ _ _ _
theorem step_once (ok : Y.Ok) (x : Move Y) (t T s) (j : Unread t T) :
    Coupled (fun u v => u.1 = v.1 ∧ (u.2.1, u.2.2.2) = v.2 ∧ Unread u.2.1 u.2.2.1) 1 0 (readStep h x (t, T, s)) (lateStep h x (t, s)) := by
  by_cases c : ∃ p, x = .corrupt p
  swap
  · have hx := fun p e => c ⟨p, e⟩
    rw [readStep_other h hx, lateStep, PMF.map_comp]
    refine Coupled.map ((coupled_supp (Coupled.refl _)).mono (fun u v e => ?_) le_rfl le_rfl)
    obtain ⟨rfl, hu, -⟩ := e
    have := lawWith_leaves h (relay_shown hx t) s u hu
    refine ⟨rfl, rfl, fun z hz => ?_⟩
    obtain ⟨l, y, e, n⟩ := j z hz
    have k := this.2 _ l
    rw [e] at k
    obtain ⟨y', e', k⟩ := Option.map_eq_some_iff.1 k
    exact ⟨l.trans_le this.1, y', e', k ▸ n⟩
  obtain ⟨p, rfl⟩ := c
  rw [late_corrupt, readStep]
  refine coupled_each _ fun ⟨r, s'⟩ => ?_
  rcases r with _ | v
  · exact Coupled.pure ⟨rfl, rfl, j⟩
  have one := once_shows ok t p v.2 T (by
    rintro z ⟨x, hx, e, n⟩
    by_contra c
    obtain ⟨-, y, e', n'⟩ := j z c
    rw [e, (mem_runsOf (List.of_mem_zip hx).1).2] at e'
    exact n' (Option.some.inj e' ▸ n))
  refine Coupled.map ((coupled_supp one).mono (fun u ds e => ?_) le_rfl le_rfl)
  obtain ⟨⟨rfl, e⟩, -, hs⟩ := e
  refine ⟨rfl, rfl, fun z hz => ?_⟩
  rcases e z hz with c | ⟨x, hx, c, -⟩
  · obtain ⟨l, y, e', n⟩ := j z c
    exact ⟨l, _, congrArg (Option.map _) e', fun k => n (Option.or_eq_none_iff.1 k).2⟩
  · obtain ⟨l, e'⟩ := mem_runsOf (List.of_mem_zip hx).1
    rw [← c] at l e'
    exact ⟨l, _, congrArg (Option.map _) e', fun k => lookup_zip (List.mem_map.2 ⟨x, hx, c.symm⟩)
      (by rw [List.length_map, mapM_length _ _ _ hs]) (Option.or_eq_none_iff.1 k).1⟩

/-! ## A host inside a larger state -/
theorem lawWith_frame {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {e : σ → τ} (k : ∀ x s, h' x (e s) = (h x s).map fun w => (w.1, e w.2)) (p : Prog Q R α) (s : σ) :
    lawWith h' p (e s) = (lawWith h p s).map fun w => (w.1, e w.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun w : α × σ => (w.1, e w.2)) (a, s)).symm
  | draw p f ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x f ih => simp only [lawWith, k, PMF.map_bind, PMF.bind_map, comp_def, ih]
theorem earlyStep_frame {τ : Type} {h' : (x : Nilas.Move Y.P Y.I) → τ → PMF (x.Reply × τ)} {e : σ → τ}
    (k : ∀ x s, h' x (e s) = (h x s).map fun w => (w.1, e w.2)) (x : Move Y) (t T s) :
    earlyStep h' x (t, T, e s) = (earlyStep h x (t, T, s)).map fun w => (w.1, w.2.1, w.2.2.1, e w.2.2.2) := by
  have a : readStep h' x (t, T, e s) = (readStep h x (t, T, s)).map fun w => (w.1, w.2.1, w.2.2.1, e w.2.2.2) := by
    by_cases c : ∃ p, x = .corrupt p
    · obtain ⟨p, rfl⟩ := c
      rw [readStep, readStep, k, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun ⟨r, s'⟩ => ?_)
      cases r with
      | none => dsimp only [comp]; rw [PMF.pure_map]
      | some v => dsimp only [comp]; rw [PMF.map_comp]; rfl
    · have hx := fun p e => c ⟨p, e⟩
      simp only [readStep_other _ hx, lateStep, lawWith_frame k, PMF.map_comp]; rfl
  rw [earlyStep, earlyStep, a, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun w => ?_)
  dsimp only [comp]
  cases newSpot x t w.1 with
  | none => rw [Option.elim_none, Option.elim_none, PMF.pure_map]
  | some z => rw [Option.elim_some, Option.elim_some, PMF.map_comp]; rfl
end Refine.Nilas.Code
