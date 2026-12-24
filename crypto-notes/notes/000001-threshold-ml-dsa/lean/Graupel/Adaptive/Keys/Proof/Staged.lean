import Graupel.Adaptive.Keys.Proof.Plan
import Graupel.Adaptive.Whole.Proof.MemoryGood
import Graupel.Adaptive.Whole.Proof.Sim
/-! # Tools for layers in three stages -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Proof.Up (Fix beside)
open Graupel.Proof.Whole (Pays sided costs_map costs_call costs_via)
open scoped ENNReal
variable {I I' I'' Q Q' Q'' α α' α'' β C D D' Z Z' σ σ' τ τ' μ μ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V' : Z' → Type}

/-! ## After the change -/
/-- The program with each further change and choice refused. -/
def drop (p : Prog ((Q ⊕ D) ⊕ C) (Staged R D C) α) : Prog Q R α :=
  p.via fun | .inl (.inl x) => call x | .inl (.inr _) => pure () | .inr _ => pure none
theorem val_after {H : (x : (Q ⊕ D) ⊕ C) → μ → PMF (Staged R D C x × μ)} {H₁ : (x : Q) → μ' → PMF (R x × μ')} (φ : μ' → μ)
    (h1 : ∀ x s, H (.inl (.inl x)) (φ s) = (H₁ x s).map fun r => (r.1, φ r.2)) (h2 : ∀ d s, H (.inl (.inr d)) (φ s) = .pure ((), φ s))
    (h3 : ∀ c s, H (.inr c) (φ s) = .pure (none, φ s)) (fin : α → μ → ℝ≥0∞) (p : Prog _ (Staged R D C) α) :
    ∀ s, val H fin p (φ s) = val H₁ (fun a s => fin a (φ s)) (drop p) s := by
  induction p with
  | ret a => exact fun s => (val_ret ..).trans (val_ret H₁ (fun a s => fin a (φ s)) a s).symm
  | draw q k ih => exact fun s => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x k ih =>
    intro s; rw [val_ask]
    rcases x with (x | d) | c
    · rw [h1, avg_map]; exact (congrArg _ (funext fun (r : R x × μ') => ih r.1 r.2)).trans (val_ask H₁ _ x (fun r => drop (k r)) s).symm
    · rw [h2, avg_pure]; exact ih _ s
    · rw [h3, avg_pure]; exact ih _ s
/-- A simulation whose step may read the rest of the run. -/
theorem val_le_rest {H : (x : Q) → μ → PMF (R x × μ)} {H' : (x : Q) → μ' → PMF (R x × μ')} {fin : α → μ → ℝ≥0∞} {fin' : α → μ' → ℝ≥0∞}
    (Pre : μ → μ' → Prop) (last : ∀ a s t, Pre s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (k : R x → Prog Q R α), Pre s t → (∀ r s' t', Pre s' t' → val H fin (k r) s' ≤ val H' fin' (k r) t') →
      (avg (H x s) fun r => val H fin (k r.1) r.2) ≤ avg (H' x t) fun r => val H' fin' (k r.1) r.2) (p : Prog Q R α) :
    ∀ s t, Pre s t → val H fin p s ≤ val H' fin' p t := by
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih => intro s t e; rw [val_ask, val_ask]; exact step x s t k e ih
/-- A program that calls a game in three stages by widen runs on the host of the present stage. -/
theorem lawWith_widen {H : (x : (Q' ⊕ D') ⊕ C) → μ → PMF (Staged R' D' C x × μ)} {H₁ : (x : Q') → μ' → PMF (R' x × μ')} (φ : μ' → μ)
    (h : ∀ x s, H (.inl (.inl x)) (φ s) = (H₁ x s).map fun r => (r.1, φ r.2)) (g : (z : Z) → V z)
    (p : Prog (Q' ⊕ Z) (Two R' V) α) (t : μ') :
    lawWith (beside g H) (p.via widen) (φ t) = (lawWith (beside g H₁) p t).map fun r => (r.1, φ r.2) := by
  induction p generalizing t with
  | ret a => exact (PMF.pure_map (fun r => (r.1, φ r.2)) (a, t)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b t)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    rcases y with x | z
    · refine (congrArg (PMF.bind · _) (h x t)).trans ((PMF.bind_map ..).trans ?_)
      exact (congrArg _ (funext fun (r : R' x × μ') => ih r.1 r.2)).trans (PMF.map_bind ..).symm
    · refine (PMF.pure_bind ..).trans ((ih _ t).trans (congrArg _ (Eq.symm ?_)))
      exact PMF.pure_bind ..

section
variable {ν : (z : Z) → PMF (V z)} {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α'}
  {lost : α'} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
  {choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (Bodies × τ)} {move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)}
theorem serve_after (p : Prog _ (Staged R D C) β) (b : Bool) : ∀ s,
    p.serve (staged ν host last lost first early choose move).host (.inr (b, s)) =
      (fun r => (r.1, .inr (b, r.2))) <$> (drop p).serve host s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun c => ih c s)
  | ask x k ih =>
    intro s
    rcases x with (x | d) | c
    · refine (bind_map_left _ (host x s) _).trans ?_
      exact (bind_congr fun (r : R x × σ) => ih r.1 r.2).trans (_root_.map_bind ..).symm
    · exact ih _ s
    · exact ih _ s
/-- The value of the last stage: host and last over the host H, from the state s and the state t below. -/
def rest (H : (y : Q' ⊕ Z) → μ → PMF (Two R' V y × μ)) (fin : α' → μ → ℝ≥0∞) (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ))
    (last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α') (p : Prog Q R α) (s : σ) (t : μ) : ℝ≥0∞ :=
  val (fun x (s : σ × μ) => (lawWith H (host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)) (fun a s => val H fin (last a s.1) s.2) p (s, t)
/-- For a layer L this is its value over M. -/
theorem rest_under (M : Fix I' R' α') (L : Layer I R α I' R' α') (g p s t) :
    rest (beside g M.host) M.fin L.host L.last p s t = val (M.under L g).host (M.under L g).fin p (s, t) := rfl
/-- A part of the state that no step changes. -/
theorem rest_kept {X : Type} (H : (y : Q' ⊕ Z) → μ → PMF (Two R' V y × μ)) (fin : α' → μ → ℝ≥0∞)
    (host : X → (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (last : X → α → σ → Prog (Q' ⊕ Z) (Two R' V) α') (k : X) (p s t) :
    rest H fin (fun x (s : X × σ) => (fun r => (r.1, s.1, r.2)) <$> host s.1 x s.2) (fun a s => last s.1 a s.2) p (k, s) t =
      rest H fin (host k) (last k) p s t := by
  unfold rest
  induction p generalizing s t with
  | ret a => exact (val_ret ..).trans (Eq.symm (val_ret ..))
  | draw q f ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s t)).trans (val_draw ..).symm)
  | ask x f ih =>
    rw [val_ask, val_ask, lawWith_map, avg_map, avg_map, avg_map]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
variable (M : Fix I' R' α') (g : (z : Z) → V z)
theorem under_after (p : Prog _ (Staged R D C) α) (b : Bool) (s t) :
    val (M.under (staged ν host last lost first early choose move) g).host (M.under (staged ν host last lost first early choose move) g).fin
      p (.inr (b, s), t) = rest (beside g M.host) M.fin host (fun a s => if b then last a s else pure lost) (drop p) s t := by
  refine (val_after (H := (M.under (staged ν host last lost first early choose move) g).host)
    (H₁ := fun x (s : σ × M.σ) => (lawWith (beside g M.host) (host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)) (fun (s : σ × M.σ) => (.inr (b, s.1), s.2))
    (fun x s => ?_) (fun d s => ?_) (fun c s => ?_) _ p (s, t)).trans ?_
  · exact (congrArg (PMF.map _) (lawWith_map ..)).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..)))
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · cases b <;> rfl
theorem rest_lost {H : (y : Q' ⊕ Z) → μ → PMF (Two R' V y × μ)} {fin : α' → μ → ℝ≥0∞} (z : ∀ t, fin lost t = 0) (p : Prog Q R α) (s t) :
    rest H fin host (fun _ _ => pure lost) p s t = 0 :=
  Up.val_lost (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ s _ => (val_ret ..).trans (z s.2)) p _ trivial
variable {ν' : (z : Z') → PMF (V' z)} {host' : (x : Q) → σ' → Prog (Q'' ⊕ Z') (Two R'' V') (R x × σ')}
  {last' : α → σ' → Prog (Q'' ⊕ Z') (Two R'' V') α''} {lost' : α''} {first' : I'' → Prog (Q'' ⊕ Z') (Two R'' V') (I × τ')}
  {early' : (x : Q) → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (R x × τ')} {choose' : C → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (Bodies × τ')}
  {move' : D → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (Bool × σ')} (M' : Fix I'' R'' α'') (g' : (z : Z') → V' z)
/-- Two layers in three stages over fixed tables, from related states before the change. Pre reads whether the choice was
made. At the change, a pass on the left gives a pass on the right and an order on the last stages. -/
theorem staged_val (Pre : Bool → τ → τ' → M.σ × M'.σ → Prop) (zero : ∀ t, M.fin lost t = 0)
    (e : ∀ b x t t' w, Pre b t t' w → (simJudge (beside g M.host) (beside g' M'.host)).J w (early x t) (early' x t')
      fun a a' w => a.1 = a'.1 ∧ Pre b a.2 a'.2 w)
    (c : ∀ y t t' w, Pre false t t' w → (simJudge (beside g M.host) (beside g' M'.host)).J w (choose y t) (choose' y t')
      fun a a' w => a.1 = a'.1 ∧ Pre true a.2 a'.2 w)
    (m : ∀ d t t' w, Pre true t t' w → (simJudge (beside g M.host) (beside g' M'.host)).J w (move d t) (move' d t')
      fun a a' w => a.1 → a'.1 ∧ ∀ p, rest (beside g M.host) M.fin host last p a.2 w.1 ≤ rest (beside g' M'.host) M'.fin host' last' p a'.2 w.2)
    (p) (b t t' u u') (h : Pre b t t' (u, u')) :
    val (M.under (staged ν host last lost first early choose move) g).host (M.under (staged ν host last lost first early choose move) g).fin
      p (.inl (b, t), u) ≤ val (M'.under (staged ν' host' last' lost' first' early' choose' move') g').host
      (M'.under (staged ν' host' last' lost' first' early' choose' move') g').fin p (.inl (b, t'), u') := by
  let L := staged ν host last lost first early choose move; let L' := staged ν' host' last' lost' first' early' choose' move'
  refine val_le_rest (H := (M.under L g).host) (H' := (M'.under L' g').host)
    (fun s s' => ∃ b t t', s.1 = .inl (b, t) ∧ s'.1 = .inl (b, t') ∧ Pre b t t' (s.2, s'.2)) ?_ ?_ p _ _ ⟨b, t, t', rfl, rfl, h⟩
  · rintro a ⟨_, u⟩ ⟨_, u'⟩ ⟨b, t, t', rfl, rfl, -⟩
    exact ((val_ret ..).trans (zero u)).trans_le zero_le
  rintro x ⟨_, u⟩ ⟨_, u'⟩ k ⟨b, t, t', rfl, rfl, h⟩ ih
  refine (Up.avg_under M L g ..).trans_le (le_of_le_of_eq ?_ (Up.avg_under M' L' g' ..).symm)
  have same {r} : val (M.under L g).host (M.under L g).fin (k r) (.inl (b, t), u) ≤
    val (M'.under L' g').host (M'.under L' g').fin (k r) (.inl (b, t'), u') := ih r _ _ ⟨b, t, t', rfl, rfl, h⟩
  let j := simJudge (beside g M.host) (beside g' M'.host)
  rcases x with (x | d) | y
  · refine j.map (e b x t t' _ h) (post := fun a a' w => val (M.under L g).host (M.under L g).fin (k a.1) (a.2, w.1) ≤
      val (M'.under L' g').host (M'.under L' g').fin (k a'.1) (a'.2, w.2)) (fun a a' w r => ?_) _ _ fun _ _ l => l
    rw [← r.1]; exact ih _ _ _ ⟨b, _, _, rfl, rfl, r.2⟩
  · cases b
    · exact (val_ret ..).trans_le (same.trans_eq (Eq.symm (val_ret ..)))
    refine j.map (m d t t' _ h) (post := fun a a' w => val (M.under L g).host (M.under L g).fin (k a.1) (a.2, w.1) ≤
      val (M'.under L' g').host (M'.under L' g').fin (k a'.1) (a'.2, w.2)) (fun ⟨b, s⟩ ⟨b', s'⟩ w r => ?_) _ _ fun _ _ l => l
    refine (under_after M g _ b s w.1).trans_le (le_of_le_of_eq ?_ (under_after M' g' _ b' s' w.2).symm)
    cases b
    · exact (rest_lost zero ..).trans_le zero_le
    · obtain ⟨rfl, l⟩ := r rfl; exact l _
  · cases b
    swap; · exact (val_ret ..).trans_le (same.trans_eq (Eq.symm (val_ret ..)))
    refine j.map (c y t t' _ h) (post := fun a a' w => val (M.under L g).host (M.under L g).fin (k a.1) (a.2, w.1) ≤
      val (M'.under L' g').host (M'.under L' g').fin (k a'.1) (a'.2, w.2)) (fun a a' w r => ?_) _ _ fun _ _ l => l
    rw [← r.1]; exact ih _ _ _ ⟨true, _, _, rfl, rfl, r.2⟩

/-! ## Counts -/
variable {w : Q → ℕ} {w' : Q' → ℕ} {e a b k : ℕ}
theorem pays_staged (h0 : ∀ i, Whole.Costs (sided w' e) (first i) a) (h1 : ∀ x s, Whole.Costs (sided w' e) (host x s) (w x))
    (h2 : ∀ x t, Whole.Costs (sided w' e) (early x t) (w x)) (h3 : ∀ c t, Whole.Costs (sided w' e) (choose c t) k)
    (h4 : ∀ d t, Whole.Costs (sided w' e) (move d t) k) (h5 : ∀ y s, Whole.Costs (sided w' e) (last y s) b) :
    Pays (staged ν host last lost first early choose move) w' e (rate w k) a b := by
  refine ⟨fun i => costs_map (h0 i), ?_, ?_⟩
  · rintro ((x | d) | c) (⟨_ | _, t⟩ | s)
    exacts [costs_map (h2 ..), costs_map (h2 ..), costs_map (h1 ..), trivial, costs_map (h4 ..), trivial, costs_map (h3 ..), trivial, trivial]
  · rintro y (_ | ⟨_ | _, s⟩)
    exacts [trivial, trivial, h5 ..]
theorem costs_widen {p : Prog (Q' ⊕ Z) (Two R' V) β} {n g : ℕ} (h : Whole.Costs (sided w' e) p n) :
    Whole.Costs (sided (rate (D := D') (C := C) w' g) e) (p.via widen) n :=
  costs_via (fun | .inl _ => costs_call _ le_rfl | .inr _ => costs_call _ le_rfl) h
theorem pays_through {out : α → α'} {store : Bodies → τ → τ} {down : D → D'} {move : D → τ → σ} {g : ℕ} (l : g ≤ k)
    (h0 : ∀ i, Whole.Costs (sided w' e) (first i) a) (h1 : ∀ x s, Whole.Costs (sided w' e) (host x s) (w x))
    (h2 : ∀ x t, Whole.Costs (sided w' e) (early x t) (w x)) :
    Pays (through (C := C) ν host out lost first early store down move) (rate w' g) e (rate w k) a 0 :=
  pays_staged (fun i => costs_widen (h0 i)) (fun x s => costs_widen (h1 x s)) (fun x t => costs_widen (h2 x t))
    (fun _ _ => costs_map (costs_call _ l)) (fun _ _ => costs_map (costs_call _ l)) fun _ _ => trivial
end

/-! ## The memory before the change -/
open Wide
variable {E : Evaluator} (P : Setting E) (c : Wide.Code R E σ)
/-- The empty memory with the parties of C corrupted, and with the keys K shown. -/
def fresh (C : Finset Party) (K : Picked := fun _ => none) : Memory E :=
  { Memory.start with book := { Book.start with marked := C }, keys := K }
theorem before_ora (C z s) : beforeChange P c (.ora z) (fresh C, s) = (fun r => (r.1, fresh C, r.2.2)) <$> c.oracle P (fresh C) s z := by
  show c.oracle P (fresh C) s z = _
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  case inr => simp only [Wide.Code.oracle]; rw [if_neg nofun]; exact Eq.symm (Functor.map_map ..)
  all_goals exact Eq.symm (Functor.map_map ..)
theorem before_mark (C i s) : beforeChange P c (.mark i) (fresh C, s) = if i ∉ C ∧ #C + 1 < P.n then
    (fun r => (some r.1, fresh (insert i C), r.2)) <$> c.mark i s else pure (none, fresh C, s) := by
  simp only [beforeChange, Wide.Code.serve]
  by_cases h : i ∉ C ∧ #C + 1 < P.n
  · rw [if_pos h, if_pos ⟨⟨rfl, h.1⟩, h.2⟩]; exact Functor.map_map ..
  · rw [if_neg h, if_neg fun u => h ⟨u.1.2, u.2⟩]; rfl
theorem good_fresh {C : Finset Party} (few : #C < P.n) (d : Change) : Good P (fresh C) ∧ Good P (fresh C (picked d C)) := by
  have all (K : Picked) (h : ∀ p, (K p).isSome → p.1 ∈ C ∨ p.2 ∈ C) : Good P (fresh C K) := by
    refine ⟨⟨nofun, nofun, nofun, zero_le, nofun, nofun, nofun, nofun, nofun, ∅, nofun, nofun, le_rfl⟩, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩,
      ⟨fun _ => empty_subset _, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, nofun, nofun, few, nofun, nofun, nofun, nofun⟩,
      nofun, nofun, nofun, nofun, fun _ _ _ => ⟨nofun, nofun⟩, fun p u => (h p u).imp (⟨·, nofun⟩) (⟨·, nofun⟩)⟩
  refine ⟨all _ nofun, all _ fun p h => ?_⟩
  unfold picked at h; split_ifs at h with u
  · cases h
  · tauto
section
variable (j : Judge R R') (c' : Wide.Code R' E σ') (Rel : ℕ → Finset Party → σ → σ' → j.W → Prop) (o b : ℕ)
/-- The parts of two codes that run before the change keep the relation, which may read the corrupted parties, for the price
o of an oracle call and b of a corruption. -/
structure Before : Prop where
  less : ∀ k k' C s s' w, k ≤ k' → Rel k' C s s' w → Rel k C s s' w
  up : ∀ C s s' z, j.Still (Rel · C s s') o (c.up z) (c'.up z)
  commit : ∀ C s s' st x, j.Still (Rel · C s s') o (c.commit st x s) (c'.commit st x s')
  coin : ∀ C tid L pieces k s s' w, Rel (k + o) C s s' w →
    j.J w (c.coin (fresh C) tid L pieces s) (c'.coin (fresh C) tid L pieces s') fun a a' w => a.1 = a'.1 ∧ Rel k C a.2 a'.2 w
  gate : ∀ C s s' d i κ a, j.Still (Rel · C s s') o (c.gate d i κ a s) (c'.gate d i κ a s')
  other : ∀ C s s' k x, j.Still (Rel · C s s') o (c.other k x) (c'.other k x)
  mark : ∀ C i k s s' w, i ∉ C → Rel (k + b) C s s' w →
    j.J w (c.mark i s) (c'.mark i s') fun a a' w => a.1 = a'.1 ∧ Rel k (insert i C) a.2 a'.2 w
variable {c j c' Rel o b}
theorem Before.of {Rel ρ} (h : Follows j c c' Rel ρ) : Before c j c' (fun k _ => Rel k (fun _ => none, [])) ρ.o ρ.b :=
  ⟨fun _ _ _ _ _ _ => h.less _ _ _ _ _ _, fun _ s s' z k w r => h.up _ s s' z k w (h.less _ _ _ _ _ _ (Nat.add_le_add_left h.low k) r),
    fun _ => h.commit _, fun C _ _ _ k s s' w r => h.coin (fresh C) _ _ _ k s s' w (h.less _ _ _ _ _ _ (Nat.add_le_add_left h.low' k) r),
    fun _ => h.gate _, fun _ _ _ _ _ => h.other _ _ _ _ _ nofun, fun _ i k s s' w _ => h.mark _ i k s s' w⟩
/-- The rules before the change keep it too, and the memory keeps its form. The two settings have the same threshold. -/
theorem Before.serve (h : Before c j c' Rel o b) {P' : Setting E} (e : P'.n = P.n) (x : Wide.Call E) {C k s s' w} (few : #C < P.n)
    (r : Rel (k + if x.isOra then o else b) C s s' w) :
    j.J w (beforeChange P c x (fresh C, s)) (beforeChange P' c' x (fresh C, s')) fun a a' w => a.1 = a'.1 ∧
      ∃ C', #C' < P.n ∧ a.2.1 = fresh C' ∧ a'.2.1 = fresh C' ∧ Rel k C' a.2.2 a'.2.2 w := by
  have less := h.less _ _ _ _ _ _ (Nat.le_add_right k _) r
  cases x
  case ora z =>
    have still {α β : Type} {p : Prog Q R α} {p'} (f : α → β) (u : j.Still (Rel · C s s') o p p') :
        j.J w ((fun y => (f y, fresh C, s)) <$> p) ((fun y => (f y, fresh C, s')) <$> p')
          fun (a : β × Memory E × σ) (a' : β × Memory E × σ') w => a.1 = a'.1 ∧
            ∃ C', #C' < P.n ∧ a.2.1 = fresh C' ∧ a'.2.1 = fresh C' ∧ Rel k C' a.2.2 a'.2.2 w :=
      j.map (u k w r) fun _ _ _ e => ⟨congrArg f e.1, C, few, rfl, rfl, e.2⟩
    rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
    any_goals first | exact still id (h.up _ _ _ _) | exact still id (h.gate _ _ _ _ _ _ _) | skip
    · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (h.commit _ _ _ _ _)
    · exact j.map (h.coin C _ _ _ k s s' w r) fun _ _ _ e => ⟨e.1, C, few, rfl, rfl, e.2⟩
    · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (h.commit _ _ _ _ _)
    · simp only [beforeChange, Wide.Code.serve, Wide.Code.oracle]
      rw [if_neg nofun, if_neg nofun]; exact still id (h.other _ _ _ _ _)
  case mark i =>
    rw [before_mark, before_mark, e]
    split_ifs with u
    · exact j.map (h.mark C i k s s' w u.1 r) fun _ _ _ e =>
        ⟨congrArg some e.1, _, by rw [card_insert_of_notMem u.1]; exact u.2, rfl, rfl, e.2⟩
    · exact j.ret ⟨rfl, C, few, rfl, rfl, less⟩
  all_goals exact j.ret ⟨rfl, C, few, rfl, rfl, less⟩
end

/-! ## Whole layers -/
section
variable {X X' : Type} (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code₀ : Setting E → Dealt → Wide.Code (Two R V) E σ}
  {code : X → Setting E → Dealt → Wide.Code (Two R V) E σ} {s₀ : σ} {ok : σ → Prop} {load : Picked → σ → Prog (Q ⊕ Z) (Two R V) (X × σ)}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)}
  {code₀' : Setting E → Dealt → Wide.Code (Two R' V') E σ'} {code' : X' → Setting E → Dealt → Wide.Code (Two R' V') E σ'} {s₀' : σ'}
  {ok' : σ' → Prop} {load' : Picked → σ' → Prog (Q' ⊕ Z') (Two R' V') (X' × σ')}
theorem rest_vault (M : Fix Unit R Bool) (g : (z : Z) → V z) (h : Digest × X) (p) (s : Dealt × Memory E × σ) (t) :
    let L (h : Digest × X) := Wide.vault (named F h.1) n N rel ν up (code h.2) s₀ ok
    rest (σ := (Digest × X) × Dealt × Memory E × σ) (beside g M.host) M.fin (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2)
      (fun o s => (L s.1).last o s.2) p (h, s) t = val (M.under (L h) g).host (M.under (L h) g).fin p (s, t) :=
  rest_kept (σ := Dealt × Memory E × σ) _ _ (fun h : Digest × X => (Wide.vault (named F h.1) n N rel ν up (code h.2) s₀ ok).host)
    (fun h : Digest × X => (Wide.vault (named F h.1) n N rel ν up (code h.2) s₀ ok).last) h p s t
attribute [local irreducible] Tamper.Change.passes in
/-- Two layers over two boxes at fixed tables. They follow each other before the
change, and after the two loads the layers Wide.vault are in order from the new memory. -/
theorem vault_le (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) {t₀ t₀'}
    (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (n1 : 1 ≤ n) (zero : ∀ t, M.fin false t = 0)
    (Rel : Finset Party → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel ∅ s₀ s₀') 0 (up z) (up' z))
    (before : ∀ P κ, Before (code₀ P κ) (simJudge (beside g M.host) (beside g' M'.host)) (code₀' P κ) (fun _ => Rel) 0 0)
    (start : Rel ∅ s₀ s₀' (t₀, t₀'))
    (loads : ∀ C d s s' w, #C < n → Rel C s s' w → (simJudge (beside g M.host) (beside g' M'.host)).J w
      (load (picked d C) s) (load' (picked d C) s') fun a a' w => ∀ h κ p,
        let L := M.under (Wide.vault (named F h) n N rel ν up (code a.1) s₀ ok) g
        let L' := M'.under (Wide.vault (named F h) n N rel ν' up' (code' a'.1) s₀' ok') g'
        val L.host L.fin p ((κ, fresh C (picked d C), a.2), w.1) ≤ val L'.host L'.fin p ((κ, fresh C (picked d C), a'.2), w.2)) (B) :
    (M.under (vault S F n N rel ν up code₀ code s₀ ok load) g).worth B ≤
      (M'.under (vault S F n N rel ν' up' code₀' code' s₀' ok' load') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault S F n N rel ν up code₀ code s₀ ok load; let L' := vault S F n N rel ν' up' code₀' code' s₀' ok' load'
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w =>
      ∃ κ, a = (b.1, .inl (false, κ, fresh ∅, s₀)) ∧ b.2 = .inl (false, κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w := by
    have s := Judge.Still.start (j := j) (T := fun _ => Rel ∅ s₀ s₀') (fun _ _ _ _ r => r) ups 0 (t₀, t₀') start
    refine j.map (j.map (j.bind s (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, s₀) ∧ b.2 = (κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w) ?_)
      (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, s₀) ∧ b.2 = (κ, fresh ∅, s₀') ∧ Rel ∅ s₀ s₀' w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j.draw _ fun a _ => j.ret ⟨_, rfl, rfl, r⟩
    all_goals rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨κ, rfl, rfl, r⟩
  refine (Up.first_under M L g _).trans_le (le_of_le_of_eq ?_ (Up.first_under M' L' g' _).symm)
  rw [e, e', avg_pure, avg_pure]
  refine first _ _ ?_
  rintro ⟨_, t⟩ ⟨⟨i, _⟩, t'⟩ ⟨κ, rfl, rfl, r⟩
  refine staged_val M g M' g' (fun _ a b w => ∃ κ C s s', #C < n ∧ a = (κ, fresh C, s) ∧ b = (κ, fresh C, s') ∧ Rel C s s' w) zero
    ?_ ?_ ?_ _ _ _ _ _ _ ⟨κ, ∅, _, _, n1, rfl, rfl, r⟩
  · rintro _ x _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    refine j.map ((before _ κ).serve ⟨F, n, N, .above κ.1.table⟩ (k := 0) rfl x few r) ?_
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨u, C', few, rfl, rfl, r⟩
    exact ⟨u, κ, C', _, _, few, rfl, rfl, r⟩
  · rintro c _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    exact j.draw _ fun y _ => j.ret ⟨rfl, _, C, s, s', few, rfl, rfl, r⟩
  · rintro d _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    refine j.map (loads C d s s' w few r) fun a a' w l u => ⟨u, fun p => ?_⟩
    let h := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
    exact (rest_vault F n N rel M g (h, a.1) p (κ', fresh C (picked d C), a.2) w.1).trans_le ((l h κ' p).trans_eq
      (rest_vault F n N rel M' g' (h, a'.1) p (κ', fresh C (picked d C), a'.2) w.2).symm)
theorem spent_map {w : Q → ℕ} {p : Prog Q R α} {f : α → β} {k : ℕ} {P : α → ℕ → Prop} {P' : β → ℕ → Prop} (h : Spent w p k P)
    (u : ∀ a m, P a m → P' (f a) m) : Spent w (f <$> p) k P' := h.bind u
/-- The price of a call in three stages. -/
abbrev priced (ρ : Rates) (l : ℕ) : (Wide.Call E ⊕ Change) ⊕ S.Choice → ℕ := rate ρ.of l
/-- The weight of the calls below such a layer, where the load costs at most l. -/
theorem vault_costs {w : Q → ℕ} (ρ : Rates) (l : ℕ) (n1 : 1 ≤ n) (Rel₀ : ℕ → Finset Party → σ → σ → ℕ → Prop)
    (Rel : X → ℕ → View → σ → σ → ℕ → Prop) (ups₀ : ∀ z, (countJudge (sided w 0)).Still (Rel₀ · ∅ s₀ s₀) ρ.u (up z) (up z))
    (ups : ∀ x v s s' z, (countJudge (sided w 0)).Still (Rel x · v s s') ρ.u (up z) (up z))
    (before : ∀ P κ, Before (code₀ P κ) (countJudge (sided w 0)) (code₀ P κ) Rel₀ ρ.o ρ.b)
    (follows : ∀ x P κ, Follows (countJudge (sided w 0)) (code x P κ) (code x P κ) (Rel x) ρ) (start : ∀ k, Rel₀ k ∅ s₀ s₀ k)
    (loads : ∀ C d k s s' m, Rel₀ (k + l) C s s' m →
      Spent (sided w 0) (load (picked d C) s) m fun a m => ∃ s', Rel a.1 k (picked d C, []) a.2 s' m)
    {B : Asker S E} {K : ℕ} (hB : ∀ i, Whole.Costs (priced S ρ l) (B i) K) :
    Whole.Costs w ((vault S F n N rel ν up code₀ code s₀ ok load).run B ()) (11 * ρ.u + K) := by
  obtain ⟨κ₀⟩ : Nonempty Dealt := ⟨((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)⟩
  let P₀ : Setting E := ⟨F, n, N, .above κ₀.1.table⟩
  have less₀ := (before P₀ κ₀).less
  have less (x) := (follows x P₀ κ₀).less
  refine costs_run (vault S F n N rel ν up code₀ code s₀ ok load) (fun k s m => match s with
      | .inl t => ∃ C s', #C < n ∧ t.2.2.1 = fresh C ∧ Rel₀ k C t.2.2.2 s' m
      | .inr t => ∃ s', Rel t.2.1.2 k t.2.2.2.1.view t.2.2.2.2 s' m) (b := 8 * ρ.u) ?_ ?_ ?_ hB () ?_
  · rintro _ _ (_ | _) _ u
    exacts [fun ⟨C, s', a, b, r⟩ => ⟨C, s', a, b, less₀ _ _ _ _ _ _ u r⟩, fun ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ _ u r⟩]
  · rintro ((x | d) | c) k (⟨b, κ, _, s⟩ | ⟨b, h, κ, m, s⟩) left
    · rintro ⟨C, s', few, rfl, r⟩
      refine spent_map (spent_map ((before _ κ).serve ⟨F, n, N, .above κ.1.table⟩ (k := k) (s' := s') rfl x few (less₀ _ _ _ _ _ _ ?_ r))
        (P' := fun (a : _ × Dealt × Memory E × σ) m => ∃ C s', #C < n ∧ a.2.2.1 = fresh C ∧ Rel₀ k C a.2.2.2 s' m) ?_) fun _ _ u => u
      · simp only [priced, rate, Rates.of]; split_ifs <;> omega
      · exact fun _ _ ⟨b, _, C', few, u, _, r⟩ => ⟨C', _, few, u, r⟩
    · rintro ⟨s', r⟩
      exact spent_map (spent_map (spent_map ((follows _ _ κ).serve x m k s s' left r)
        (P' := fun (a : _ × Dealt × Memory E × σ) m => ∃ s', Rel h.2 k a.2.2.1.view a.2.2.2 s' m) fun _ _ ⟨b, v⟩ => ⟨b.2.2, v.2.2⟩)
        (P' := fun (a : _ × (Digest × X) × Dealt × Memory E × σ) m => ∃ s', Rel a.2.1.2 k a.2.2.2.1.view a.2.2.2.2 s' m)
        fun _ _ u => u) fun _ _ u => u
    · rintro ⟨C, s', few, rfl, r⟩
      cases b
      · exact ⟨C, s', few, rfl, less₀ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
      · exact spent_map (spent_map (loads C d k s s' left r)
          (P' := fun (a : _ × (Digest × X) × Dealt × Memory E × σ) m => ∃ s', Rel a.2.1.2 k a.2.2.2.1.view a.2.2.2.2 s' m)
          fun _ _ u => u) fun _ _ u => u
    · exact fun ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
    · rintro ⟨C, s', few, rfl, r⟩
      cases b
      exacts [fun _ _ => ⟨C, s', few, rfl, less₀ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩, ⟨C, s', few, rfl, less₀ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩]
    · exact fun ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
  · rintro o (_ | ⟨_ | _, h, κ, m, s⟩) left u
    exacts [trivial, trivial, u.elim fun s' r => costs_map (Spent.costs (Judge.Still.forges (j := countJudge (sided w 0))
      (T := (Rel h.2 · m.view s s')) (fun _ _ _ => less _ _ _ _ _ _ _) (ups _ _ _ _) _ o _ 0 left (by simpa using r)))]
  · have := start (8 * ρ.u + K + 3 * ρ.u)
    rw [show 11 * ρ.u + K = 8 * ρ.u + K + 3 * ρ.u by omega]
    exact spent_map (spent_map (Spent.bind (Judge.Still.start (j := countJudge (sided w 0)) (T := (Rel₀ · ∅ s₀ s₀))
      (fun _ _ _ => less₀ _ _ _ _ _ _) ups₀ (8 * ρ.u + K) _ this)
      (P' := fun (a : _ × Dealt × Memory E × σ) m => a.2.2 = (fresh ∅, s₀) ∧ Rel₀ (8 * ρ.u + K) ∅ s₀ s₀ m) fun _ _ ⟨_, v⟩ _ _ => ⟨rfl, v.2⟩)
      (P' := fun (a : _ × Dealt × Memory E × σ) m => a.2.2 = (fresh ∅, s₀) ∧ Rel₀ (8 * ρ.u + K) ∅ s₀ s₀ m) fun _ _ u => u)
      fun ⟨_, _, _⟩ _ ⟨u, v⟩ => by cases u; exact ⟨∅, s₀, n1, rfl, v⟩
end

/-! ## All points of a finite type -/
theorem still_everywhere {ι : Type} [Finite ι] {j : Judge R R'} {T : ℕ → j.W → Prop} (less : ∀ k k' w, k ≤ k' → T k' w → T k w)
    {f : ι → Prog Q R β} {f' : ι → Prog Q' R' β} (h : ∀ i, j.Still T 0 (f i) (f' i)) : j.Still T 0 (everywhere f) (everywhere f') :=
  (Judge.Still.each0 less fun _ => h _).map _
theorem law_everywhere {ι : Type} [Finite ι] {H : (x : Q) → μ → PMF (R x × μ)} {f : ι → Prog Q R β} {v : ι → β} {t : μ}
    (h : ∀ i, lawWith H (f i) t = .pure (v i, t)) : lawWith H (everywhere f) t = .pure (v, t) := by
  have all : ∀ {n : ℕ} {f : Fin n → Prog Q R β} {v : Fin n → β}, (∀ i, lawWith H (f i) t = .pure (v i, t)) →
      lawWith H (each n f) t = .pure (v, t) := fun {n} => by
    induction n with
    | zero => exact fun _ => congrArg PMF.pure (Prod.ext (funext fun i => i.elim0) rfl)
    | succ n ih =>
      intro f v h
      rw [each, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih fun i => h i.succ, PMF.pure_bind]
      exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail v) rfl)
  rw [everywhere, lawWith_map, all fun _ => h _, PMF.pure_map]
  simp only [Equiv.symm_apply_apply]
variable (g : (z : Table') → z.Ans) (K : Picked)
/-- The pads and the gate values of picked pairs in the table g. -/
def padsOf (z : Edge) : Option Pads := (K z.2).map fun key => whole z.1.1 (g (.prf key (.pad z.2.1 z.2.2 z.1.1 z.1.2)))
def valuesOf (e : Falls.Gate.Edge) : Option Key := (K e.1).map fun key => g (.prf key (.gate e.1.1 e.1.2 e.2.1 e.2.2))
theorem law_padsAt (H : (x : Q) → μ → PMF (R x × μ)) (t) : lawWith (beside g H) (padsAt K) t = .pure (padsOf g K, t) :=
  law_everywhere fun z => by
    unfold padsOf; cases K z.2
    exacts [rfl, (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))]
theorem law_valuesAt (H : (x : Q) → μ → PMF (R x × μ)) (t) : lawWith (beside g H) (valuesAt K) t = .pure (valuesOf g K, t) :=
  law_everywhere fun z => by
    unfold valuesOf; cases K z.1
    exacts [rfl, (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))]
theorem part_whole (k : Masked) (v : k.Pad) : part k (whole k v) = v := by cases k <;> rfl
end Graupel.Adaptive.After
