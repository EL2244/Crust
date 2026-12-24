import Graupel.Flat.Proof.Plan.Lower
import Graupel.Flat.Proof.Peeks.Defs
import Common.Tools.Hybrid
/-! # Flat Graupel: the noise and the mask bits of a position may be drawn at its one use -/
noncomputable section
namespace Graupel.Flat.Peeking
open Classical Function Common Graupel.Flat.Signer
open Graupel.Proof.Sign (Caps)
open scoped ENNReal
variable {β γ ρ : Type} (C : Caps)

/-- The blocks and the positions used. -/
abbrev Kept (β : Type) := List β × List (ℕ × Fin 7)
/-- One use of a position whose noise and mask bits have the distribution `d`. -/
def use (d : Option (PMF Coins)) (no : ℕ) (k : Fin 7) (g : Coins → PMF ρ) (s : Kept β) : PMF (Option ρ × Kept β) :=
  if (no, k) ∉ s.2 ∧ s.2.length < C.tries then
    d.elim (.pure (none, s)) fun d => (d.bind g).map fun v => (some v, s.1, (no, k) :: s.2) else .pure (none, s)
def shown (real : Bool) (x : ℤ) (a : Coins) : PMF (Fin P4) := if real then .pure (opened x a) else unif _
/-- The host of the box on blocks of any type. -/
def host (μ : PMF β) (n : β → Fin 7 → Pair) (D : β → Fin 7 → PMF Coins) (real : Bool) :
    (x : Peek) → Kept β → PMF (x.Reply × Kept β)
  | .more nb, s => if s.1.length + nb < C.blocks then
      (each (nb + 1) fun _ => μ).map fun b => (some (List.ofFn fun i => n (b i)), s.1 ++ List.ofFn b, s.2) else .pure (none, s)
  | .whole no k, s => use C (s.1[no]?.map (D · k)) no k .pure s
  | .shifted no k x, s => use C (s.1[no]?.map (D · k)) no k (shown real x) s
def worth (μ : PMF β) (n : β → Fin 7 → Pair) (D : β → Fin 7 → PMF Coins) (real : Bool) (p : Prog Peek Peek.Reply Bool)
    (s : Kept β) : ℝ≥0∞ := mean (lawWith (host C μ n D real) p s) fun r => Hop.indB r.1

section
variable {μ : PMF β} {n : β → Fin 7 → Pair} {D : β → Fin 7 → PMF Coins} {real : Bool}
theorem worth_ret (a s) : worth C μ n D real (.ret a) s = Hop.indB a := mean_pure ..
theorem worth_draw {δ : Type} (q : PMF δ) (f s) :
    worth C μ n D real (.draw q f) s = mean q fun b => worth C μ n D real (f b) s := mean_bind ..
theorem worth_ask (x f s) :
    worth C μ n D real (.ask x f) s = mean (host C μ n D real x s) fun r => worth C μ n D real (f r.1) r.2 := mean_bind ..
end
theorem mean_use (d no k) (g : Coins → PMF ρ) (s : Kept β) (F) : mean (use C d no k g s) F =
    if (no, k) ∉ s.2 ∧ s.2.length < C.tries then
      d.elim (F (none, s)) fun d => mean d fun a => mean (g a) fun v => F (some v, s.1, (no, k) :: s.2) else F (none, s) := by
  unfold use
  split_ifs
  · cases d <;> simp
  · simp

/-! ## Used positions are not read again -/
def Agree (D : β → Fin 7 → PMF Coins) (D' : γ → Fin 7 → PMF Coins) (s : Kept β) (t : Kept γ) : Prop :=
  s.2 = t.2 ∧ s.1.length = t.1.length ∧ ∀ no k, (no, k) ∉ s.2 → s.1[no]?.map (D · k) = t.1[no]?.map (D' · k)
theorem each_mapped (μ : PMF β) (φ : β → γ) : ∀ N, each N (fun _ => μ.map φ) = (each N fun _ => μ).map (φ ∘ ·)
  | 0 => by
    show PMF.pure _ = (PMF.pure _).map _
    rw [PMF.pure_map]; exact congrArg _ (Subsingleton.elim ..)
  | N + 1 => ext_mean fun g => by
    simp only [each_cons, each_mapped μ φ N, mean_bind, mean_map, Fin.comp_cons]
theorem use_agree {D : β → Fin 7 → PMF Coins} {D' : γ → Fin 7 → PMF Coins} {s t} (h : Agree D D' s t) (no k)
    (g : Coins → PMF ρ) {F F'} (e : ∀ r s' t', Agree D D' s' t' → F (r, s') = F' (r, t')) :
    mean (use C (s.1[no]?.map (D · k)) no k g s) F = mean (use C (t.1[no]?.map (D' · k)) no k g t) F' := by
  rw [mean_use, mean_use, ← h.1]
  split_ifs with c
  · rw [← h.2.2 no k c.1, e _ _ _ h]
    refine congrArg _ (funext fun d => congrArg _ (funext fun a => congrArg _ (funext fun v => e _ _ _ ?_)))
    exact ⟨rfl, h.2.1, fun no' k' m => h.2.2 no' k' fun m' => m (List.mem_cons_of_mem _ m')⟩
  · exact e _ _ _ h
theorem agree {μ : PMF β} {n n'} {D : β → Fin 7 → PMF Coins} {D' : γ → Fin 7 → PMF Coins} {real} (φ : β → γ)
    (hn : ∀ b, n' (φ b) = n b) (hD : ∀ b, D' (φ b) = D b) (p) :
    ∀ s t, Agree D D' s t → worth C μ n D real p s = worth C (μ.map φ) n' D' real p t := by
  induction p with
  | ret a => intro s t _; rw [worth_ret, worth_ret]
  | draw q f ih => intro s t h; rw [worth_draw, worth_draw]; exact congrArg _ (funext fun b => ih b s t h)
  | ask x f ih =>
    intro s t h
    rw [worth_ask, worth_ask]
    rcases x with nb | ⟨no, k⟩ | ⟨no, k, x⟩
    · simp only [host, ← h.2.1]
      split_ifs
      · simp only [each_mapped, mean_map, comp_apply, hn]
        refine congrArg _ (funext fun b => ih _ _ _ ⟨h.1, by simp [h.2.1], fun no k m => ?_⟩)
        simp only [List.getElem?_append, ← h.2.1, ← List.map_ofFn, List.getElem?_map]
        split_ifs
        · exact h.2.2 no k m
        · simp only [Option.map_map, comp_def, hD]
      · simp only [mean_pure]; exact ih _ _ _ h
    · exact use_agree C h no k _ ih
    · exact use_agree C h no k _ ih

/-! ## Late draws -/
/-- The nonces, noises and mask bits of a block. -/
abbrev Seen := (Fin 7 → Pair) × (Fin 7 → Coins)
abbrev sure (b : Seen) (k : Fin 7) : PMF Coins := .pure (b.2 k)
variable (n : γ → Fin 7 → Pair) (D : γ → Fin 7 → PMF Coins)
def one (c : γ) : PMF Seen := (each 7 (D c)).map (n c, ·)
def fill : List γ → PMF (List Seen)
  | [] => .pure []
  | c :: t => (one n D c).bind fun b => (fill t).map (b :: ·)
theorem fill_cons (c t F) : mean (fill n D (c :: t)) F =
    mean (each 7 (D c)) fun m => mean (fill n D t) fun l => F ((n c, m) :: l) := by
  simp only [fill, one, mean_bind, mean_map]
theorem fill_append (b) : ∀ a F, mean (fill n D (a ++ b)) F =
    mean (fill n D a) fun x => mean (fill n D b) fun y => F (x ++ y)
  | [], F => by simp [fill]
  | c :: a, F => by simp only [List.cons_append, fill_cons, fill_append b a]
theorem fill_length : ∀ cs, ∀ l ∈ (fill n D cs).support, l.length = cs.length
  | [], l, h => by obtain rfl := (PMF.mem_support_pure_iff ..).1 h; rfl
  | c :: t, l, h => by
    obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨l', h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact congrArg (· + 1) (fill_length t l' h')
theorem fill_draws (μ : PMF γ) : ∀ (N) (F : List (Fin 7 → Pair) → List Seen → ℝ≥0∞),
    mean (each N fun _ => μ.bind (one n D)) (fun b => F (List.ofFn fun i => (b i).1) (List.ofFn b)) =
      mean (each N fun _ => μ) fun c => mean (fill n D (List.ofFn c)) (F (List.ofFn fun i => n (c i)))
  | 0, F => by simp [each, fill]
  | N + 1, F => by
    rw [each_cons, each_cons]
    simp only [mean_bind, mean_map, one, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, fill_cons]
    refine congrArg _ (funext fun c => ?_)
    rw [mean_comm (each N fun _ => μ)]
    exact congrArg _ (funext fun m => fill_draws μ N fun x y => F (n c :: x) ((n c, m) :: y))
theorem fill_use (k : Fin 7) (c : γ) : ∀ (cs no), cs[no]? = some c → ∀ F, mean (fill n D cs) F =
    mean (D c k) fun a => mean (fill n D cs) fun l => F (l.modify no fun b => (b.1, update b.2 k a))
  | [], no, h, F => by simp at h
  | c' :: t, 0, h, F => by
    obtain rfl : c' = c := by simpa using h
    simp only [fill_cons, List.modify_zero_cons]
    exact mean_each_update (D c') k _
  | c' :: t, no + 1, h, F => by
    simp only [fill_cons, List.modify_succ_cons]
    rw [mean_comm (D c k)]
    exact congrArg _ (funext fun m => fill_use k c t no (by simpa using h) _)
theorem use_late {f : Option ρ → Kept Seen → ℝ≥0∞} {f' : Option ρ → Kept γ → ℝ≥0∞}
    (ih : ∀ r cs u, mean (fill n D cs) (fun l => f r (l, u)) = f' r (cs, u))
    (free : ∀ r s t, Agree sure sure s t → f r s = f r t) (no k) (g : Coins → PMF ρ) (cs u) :
    mean (fill n D cs) (fun l => mean (use C (l[no]?.map (sure · k)) no k g (l, u)) fun r => f r.1 r.2) =
      mean (use C (cs[no]?.map (D · k)) no k g (cs, u)) fun r => f' r.1 r.2 := by
  simp only [mean_use]
  split_ifs with h
  · rcases e : cs[no]? with _ | c
    · refine (mean_congr _ fun l hl => ?_).trans (ih none cs u)
      rw [List.getElem?_eq_none (fill_length n D cs l hl ▸ List.getElem?_eq_none_iff.1 e)]; rfl
    · rw [fill_use n D k c cs no e]
      refine congrArg _ (funext fun a => ?_)
      simp only [← ih]
      rw [mean_comm (g a)]
      refine mean_congr _ fun l hl => ?_
      have lt : no < l.length := fill_length n D cs l hl ▸ (List.getElem?_eq_some_iff.1 e).1
      rw [List.getElem?_modify_eq, List.getElem?_eq_getElem lt]
      simp only [Option.map_eq_map, Option.map_some, Option.elim_some, sure, update_self, mean_pure]
      refine congrArg _ (funext fun v => free _ _ _ ⟨rfl, by simp, fun no' k' m => ?_⟩)
      simp only [List.getElem?_modify]
      rcases l[no']? with _ | b
      · rfl
      · by_cases z : no = no'
        · have : k' ≠ k := fun y => m (by simp [z, y])
          simp [z, sure, update_of_ne this]
        · simp [z]
  · exact ih none cs u
theorem late (μ : PMF γ) (real) (p) : ∀ cs u, mean (fill n D cs)
    (fun l => worth C (μ.bind (one n D)) Prod.fst sure real p (l, u)) = worth C μ n D real p (cs, u) := by
  have free (p s t) (h : Agree sure sure s t) : worth C (μ.bind (one n D)) Prod.fst sure real p s =
      worth C (μ.bind (one n D)) Prod.fst sure real p t := by
    simpa only [PMF.map_id] using agree C (μ := μ.bind (one n D)) (n := Prod.fst) (D := sure) (real := real) id (fun _ => rfl) (fun _ => rfl) p s t h
  induction p with
  | ret a => intro cs u; simp only [worth_ret, mean_const]
  | draw q f ih => intro cs u; simp only [worth_draw, ← ih]; exact mean_comm ..
  | ask x f ih =>
    intro cs u
    simp only [worth_ask]
    rcases x with nb | ⟨no, k⟩ | ⟨no, k, x⟩
    · refine (mean_congr _ fun l hl => by rw [host, fill_length n D cs l hl]).trans ?_
      simp only [host]
      split_ifs
      · simp only [mean_map, ← ih, fill_append]
        rw [mean_comm]
        refine (fill_draws n D μ _ fun x y => mean (fill n D cs) fun l =>
          worth C (μ.bind (one n D)) Prod.fst sure real (f (some x)) (l ++ y, u)).trans ?_
        exact congrArg _ (funext fun c => mean_comm ..)
      · simp only [mean_pure, ih]
    · exact use_late C n D ih (fun r => free (f r)) no k _ cs u
    · exact use_late C n D ih (fun r => free (f r)) no k _ cs u
end Graupel.Flat.Peeking
