import Moulin.Model.Reduction
import Moulin.Proof.Chain.DitherFill
open Common Shared.Gauss
noncomputable section
namespace Moulin.Proof.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Box
open scoped ENNReal
variable {V : Type}

abbrev Code := (u : Box.Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))
abbrev Ans (V : Type) := Attempts × Cover → PMF (Option V × Attempts × Cover)
def ans (code : Code) (g : Bytes → Out) (u : Box.Use) : Ans u.Value := fun x =>
  (fixed g (code u x)).map fun | some y => (some y.1, y.2) | none => (none, x)
def fillT (κ : Kernel) (t : Attempts) : PMF Attempts := (fillL κ t.blocks).map fun l => ⟨l, t.mus⟩
abbrev Weight := ℕ → ℕ → ℝ≥0∞
variable (κ κ' : Kernel) (W : Weight)
def Fills (f f' : Attempts × Cover → ℝ≥0∞) : Prop := ∀ t set, (keys t.blocks).Nodup →
  mean (fillT κ t) (fun u => f (u, set)) ≤ W t.blocks.length t.mus.length * mean (fillT κ' t) fun u => f' (u, set)
def Step (a a' : Ans V) : Prop := ∀ F F' : Option V × Attempts × Cover → ℝ≥0∞,
  (∀ v, Fills κ κ' W (fun x => F (v, x)) fun x => F' (v, x)) → Fills κ κ' W (fun x => mean (a x) F) fun x => mean (a' x) F'
variable {κ κ' W}

abbrev After (V : Type) := Option V × Attempt × List Bytes × Cover
abbrev Loc (V : Type) := Attempt → List Bytes → Cover → PMF (After V)
def onTry (no : ℕ) (i : Fin 4) (loc : Loc V) : Ans V := fun x => match getL x.1.blocks no i with
  | some τ => (loc τ x.1.mus x.2).map fun o => (o.1, ⟨putL x.1.blocks no i o.2.1, o.2.2.1⟩, o.2.2.2)
  | none => PMF.pure (none, x)
def Below (k k' : Attempt → PMF Attempt) (w : ℕ → ℝ≥0∞) (Ψ Ψ' : After V → ℝ≥0∞) : Prop := ∀ v a mus set,
  mean (k a) (fun b => Ψ (v, b, mus, set)) ≤ w mus.length * mean (k' a) fun b => Ψ' (v, b, mus, set)
def LocLe (k k' : Attempt → PMF Attempt) (w : ℕ → ℝ≥0∞) (loc loc' : Loc V) : Prop := ∀ Ψ Ψ', Below k k' w Ψ Ψ' → ∀ τ mus set,
  mean (k τ) (fun b => mean (loc b mus set) Ψ) ≤ w mus.length * mean (k' τ) fun b => mean (loc' b mus set) Ψ'
theorem step_try {a a' : Ans V} {no i} {loc loc' : Loc V} (e : ∀ x, (keys x.1.blocks).Nodup → a x = onTry no i loc x)
    (e' : ∀ x, (keys x.1.blocks).Nodup → a' x = onTry no i loc' x) (h : ∀ n, LocLe (κ i) (κ' i) (W n) loc loc') :
    Step κ κ' W a a' := by
  intro F F' H t set k
  beta_reduce
  have run {κ : Kernel} {a : Ans V} {loc : Loc V} (e : ∀ x, (keys x.1.blocks).Nodup → a x = onTry no i loc x) (F) :
      mean (fillT κ t) (fun u => mean (a (u, set)) F) =
      mean (fillL κ t.blocks) fun l => mean (onTry no i loc (⟨l, t.mus⟩, set)) F := by
    rw [fillT, mean_map]; exact mean_congr _ fun l hl => by rw [e _ (by rwa [keys_fill hl])]
  rw [run e, run e']
  cases hg : getL t.blocks no i with
  | none =>
    have off {κ : Kernel} (loc : Loc V) (F) : mean (fillL κ t.blocks) (fun l => mean (onTry no i loc (⟨l, t.mus⟩, set)) F) =
        mean (fillT κ t) fun u => F (none, u, set) := by
      rw [fillT, mean_map]
      refine mean_congr _ fun l hl => ?_
      have : getL l no i = none := (get_none i).2 (by rw [keys_fill hl]; exact (get_none i).1 hg)
      simp only [onTry, this, mean_pure]
    rw [off, off]; exact H none t set k
  | some τ =>
    have mem : no ∈ keys t.blocks := by_contra fun n => by rw [(get_none i).2 n] at hg; cases hg
    have one {κ : Kernel} (loc : Loc V) (F) : mean (fillL κ t.blocks) (fun l => mean (onTry no i loc (⟨l, t.mus⟩, set)) F) =
        mean (κ i τ) fun b => mean (loc b t.mus set) fun o =>
          mean (fillL κ t.blocks) fun l => F (o.1, ⟨putL l no i o.2.1, o.2.2.1⟩, o.2.2.2) := by
      rw [focus k hg]
      refine mean_congr _ fun b _ => ?_
      rw [mean_comm (loc b t.mus set)]
      refine mean_congr _ fun l hl => ?_
      simp only [onTry, get_put (show no ∈ keys l by rwa [keys_fill hl]), mean_map, put_put]
    rw [one, one]
    refine h _ (fun o => mean (fillL κ t.blocks) fun l => F (o.1, ⟨putL l no i o.2.1, o.2.2.1⟩, o.2.2.2))
      (fun o => mean (fillL κ' t.blocks) fun l => F' (o.1, ⟨putL l no i o.2.1, o.2.2.1⟩, o.2.2.2)) (fun v b mus set => ?_) τ _ _
    have := H v ⟨putL t.blocks no i b, mus⟩ set (by rwa [keys_put])
    have len : (putL t.blocks no i b).length = t.blocks.length := List.length_map _
    simpa only [fillT, mean_map, mean_put k mem, len] using this

def onBlock (C : Caps) (no : ℕ) (blk : PMF (Fin 4 → Attempt)) : Ans (Fin 4 → Pair) := fun x =>
  if x.1.blocks.lookup no = none ∧ x.1.blocks.length < C.blocks then
    blk.map fun τ => (some fun i => (τ i).e, ⟨x.1.blocks ++ [(no, τ)], x.1.mus⟩, x.2)
  else PMF.pure (none, x)
theorem step_block {C : Caps} {no} {blk blk' : PMF (Fin 4 → Attempt)} {c : ℝ≥0∞}
    (h : ∀ Ψ, mean blk Ψ ≤ c * mean blk' fun τ => mean (each 4 fun k => κ k (τ k)) Ψ)
    (e : ∀ k τ, ∀ b ∈ (κ k τ).support, b.e = τ.e) (e' : ∀ τ ∈ blk'.support, ∀ k, κ' k (τ k) = PMF.pure (τ k))
    (w : ∀ n m, n < C.blocks → c * W (n + 1) m ≤ W n m) : Step κ κ' W (onBlock C no blk) (onBlock C no blk') := by
  intro F F' H t set k
  have same {κ : Kernel} {l : Blocks} (hl : l ∈ (fillL κ t.blocks).support) :
      (l.lookup no = none ∧ l.length < C.blocks) ↔ (t.blocks.lookup no = none ∧ t.blocks.length < C.blocks) := by
    rw [lookup_none, lookup_none, ← length_keys l, keys_fill hl, length_keys]
  by_cases ok : t.blocks.lookup no = none ∧ t.blocks.length < C.blocks
  · have run {κ : Kernel} (blk : PMF (Fin 4 → Attempt)) (F) : mean (fillT κ t) (fun u => mean (onBlock C no blk (u, set)) F) =
        mean blk fun τ => mean (fillL κ t.blocks) fun l => F (some fun i => (τ i).e, ⟨l ++ [(no, τ)], t.mus⟩, set) := by
      rw [fillT, mean_map, mean_comm blk]
      exact mean_congr _ fun l hl => by simp only [onBlock, if_pos ((same hl).2 ok), mean_map]
    simp only [run]
    refine (h _).trans ?_
    refine le_trans ?_ (mul_le_mul_left (w _ t.mus.length ok.2) _)
    rw [mul_assoc, ← mean_mul blk' (W _ _)]
    refine mul_le_mul_right (mean_mono _ fun τ hτ => ?_) _
    have := H (some fun i => (τ i).e) ⟨t.blocks ++ [(no, τ)], t.mus⟩ set (by
      rw [keys, List.map_append]; exact List.Nodup.append k (List.nodup_singleton _)
        (List.disjoint_singleton.2 (lookup_none.1 ok.1)))
    simp only [fillT, mean_map, mean_append, e' τ hτ, Core.each_pmf_pure, mean_pure, List.length_append,
      List.length_singleton] at this
    refine le_trans (le_of_eq ?_) this
    rw [mean_comm (fillL κ t.blocks)]
    refine mean_congr _ fun v hv => ?_
    rw [show (fun i => (v i).e) = fun i => (τ i).e from funext fun i => e i _ _ (Core.mem_support_each hv i)]
  · have off {κ : Kernel} (blk : PMF (Fin 4 → Attempt)) (F) : mean (fillT κ t) (fun u => mean (onBlock C no blk (u, set)) F) =
        mean (fillT κ t) fun u => F (none, u, set) := by
      rw [fillT, mean_map, mean_map]
      exact mean_congr _ fun l hl => by simp only [onBlock, if_neg (mt (same hl).1 ok), mean_pure]
    simp only [off]; exact H none t set k

def first1 (C : Caps) (mu : Cover → Bytes) (body : Attempt → Cover → PMF (Vec 6 Fq × Attempt × Cover)) : Loc (Vec 6 Fq) :=
  fun τ mus set => match τ.stage with
  | .made => if mus.length < C.opens then (body τ set).map fun o => (some o.1, o.2.1, mu set :: mus, o.2.2)
    else PMF.pure (none, τ, mus, set)
  | _ => PMF.pure (none, τ, mus, set)
def second (c : Chal) (body : Attempt → PMF Fp) : Loc Fp := fun τ mus set => match τ.stage with
  | .opened mu w p => (body τ).map fun gv => (some gv, { τ with stage := .gated mu w p c gv }, mus, set)
  | _ => PMF.pure (none, τ, mus, set)
def third (body : Attempt → Vec 6 Fq → Chal → Fp → PMF (Option (Vec 5 Fq))) : Loc (Option (Vec 5 Fq)) :=
  fun τ mus set => match τ.stage with
  | .gated _ w (some p) c gv => if p.c = c then (body τ w c gv).map fun z => (some z, { τ with stage := .done }, mus, set)
    else PMF.pure (none, τ, mus, set)
  | _ => PMF.pure (none, τ, mus, set)
def Keeps (k : Attempt → PMF Attempt) : Prop := ∀ τ, ∀ b ∈ (k τ).support, b.stage = τ.stage
variable {k k' : Attempt → PMF Attempt} {w : ℕ → ℝ≥0∞} (K : Keeps k) (K' : Keeps k')
include K K'
theorem refuse {loc loc' : Loc V} {τ mus set} (e : ∀ b, b.stage = τ.stage → loc b mus set = PMF.pure (none, b, mus, set))
    (e' : ∀ b, b.stage = τ.stage → loc' b mus set = PMF.pure (none, b, mus, set)) {Ψ Ψ'} (H : Below k k' w Ψ Ψ') :
    mean (k τ) (fun b => mean (loc b mus set) Ψ) ≤ w mus.length * mean (k' τ) fun b => mean (loc' b mus set) Ψ' :=
  le_of_eq_of_le (mean_congr _ fun b hb => by rw [e b (K τ b hb), mean_pure]) ((H none τ mus set).trans_eq
    (congrArg _ (mean_congr _ fun b hb => by rw [e' b (K' τ b hb), mean_pure])))
theorem le_first {C mu body body'} (h : ∀ Ψ Ψ', Below k k' w Ψ Ψ' → ∀ τ mus set, τ.stage = .made → mus.length < C.opens →
    mean (k τ) (fun b => mean (body b set) fun o => Ψ (some o.1, o.2.1, mu set :: mus, o.2.2)) ≤ w mus.length *
      mean (k' τ) fun b => mean (body' b set) fun o => Ψ' (some o.1, o.2.1, mu set :: mus, o.2.2)) :
    LocLe k k' w (first1 C mu body) (first1 C mu body') := fun Ψ Ψ' H τ mus set => by
  by_cases ok : τ.stage = .made ∧ mus.length < C.opens
  · refine le_of_eq_of_le (mean_congr _ fun b hb => ?_) ((h Ψ Ψ' H τ mus set ok.1 ok.2).trans_eq
      (congrArg _ (mean_congr _ fun b hb => ?_)))
    · simp only [first1, K τ b hb, ok.1, if_pos ok.2, mean_map]
    · simp only [first1, K' τ b hb, ok.1, if_pos ok.2, mean_map]
  · have off {body b} (e : b.stage = τ.stage) : first1 C mu body b mus set = PMF.pure (none, b, mus, set) := by
      unfold first1; rw [e]
      cases s : τ.stage
      · exact if_neg fun l => ok ⟨s, l⟩
      all_goals rfl
    exact refuse K K' (fun _ => off) (fun _ => off) H
theorem le_second {c body body'} (h : ∀ Ψ Ψ', Below k k' w Ψ Ψ' → ∀ τ mus set mu x p, τ.stage = .opened mu x p →
    mean (k τ) (fun b => mean (body b) fun gv => Ψ (some gv, { b with stage := .gated mu x p c gv }, mus, set)) ≤ w mus.length *
      mean (k' τ) fun b => mean (body' b) fun gv => Ψ' (some gv, { b with stage := .gated mu x p c gv }, mus, set)) :
    LocLe k k' w (second c body) (second c body') := fun Ψ Ψ' H τ mus set => by
  by_cases ok : ∃ mu x p, τ.stage = .opened mu x p
  · obtain ⟨mu, x, p, s⟩ := ok
    refine le_of_eq_of_le (mean_congr _ fun b hb => ?_) ((h Ψ Ψ' H τ mus set mu x p s).trans_eq
      (congrArg _ (mean_congr _ fun b hb => ?_)))
    · simp only [second, K τ b hb, s, mean_map]
    · simp only [second, K' τ b hb, s, mean_map]
  · have off {body b} (e : b.stage = τ.stage) : second c body b mus set = PMF.pure (none, b, mus, set) := by
      unfold second; rw [e]
      cases s : τ.stage
      case opened => exact (ok ⟨_, _, _, s⟩).elim
      all_goals rfl
    exact refuse K K' (fun _ => off) (fun _ => off) H
theorem le_third {body body'} (h : ∀ Ψ Ψ', Below k k' w Ψ Ψ' → ∀ τ mus set mu x p gv, τ.stage = .gated mu x (some p) p.c gv →
    mean (k τ) (fun b => mean (body b x p.c gv) fun z => Ψ (some z, { b with stage := .done }, mus, set)) ≤ w mus.length *
      mean (k' τ) fun b => mean (body' b x p.c gv) fun z => Ψ' (some z, { b with stage := .done }, mus, set)) :
    LocLe k k' w (third body) (third body') := fun Ψ Ψ' H τ mus set => by
  by_cases ok : ∃ mu x p gv, τ.stage = .gated mu x (some p) p.c gv
  · obtain ⟨mu, x, p, gv, s⟩ := ok
    refine le_of_eq_of_le (mean_congr _ fun b hb => ?_) ((h Ψ Ψ' H τ mus set mu x p gv s).trans_eq
      (congrArg _ (mean_congr _ fun b hb => ?_)))
    · simp only [third, K τ b hb, s, if_true, mean_map]
    · simp only [third, K' τ b hb, s, if_true, mean_map]
  · have off {body b} (e : b.stage = τ.stage) : third body b mus set = PMF.pure (none, b, mus, set) := by
      unfold third; rw [e]
      rcases s : τ.stage with _ | _ | ⟨mu, x, _ | p, c, gv⟩ | _
      case gated.some => exact if_neg fun l : p.c = c => ok ⟨mu, x, p, gv, l ▸ s⟩
      all_goals rfl
    exact refuse K K' (fun _ => off) (fun _ => off) H
end Moulin.Proof.Chain.Dither
