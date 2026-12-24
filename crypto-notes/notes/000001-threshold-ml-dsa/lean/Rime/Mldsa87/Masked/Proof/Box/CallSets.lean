import Rime.Mldsa87.Masked.Proof.Box.CallNear
import Rime.Mldsa87.Masked.Proof.Box.RenyiEach
import Rime.Mldsa87.Masked.Proof.Box.StartSpec
import Rime.Mldsa87.Masked.Proof.Box.Whole
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Anew
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
variable {S I Q α β σ τ : Type} {R : Q → Type} {m : ℕ} {ε : ℝ} {G : Bytes → Out} {new : Bool}
abbrev blank : Cover := fun _ => none
def isSet : Ask S → Bool | .set .. => true | .ask _ => false
theorem host_support {x : Ask S} {t} {r} (h : r ∈ (fixed G (host m ε new x t)).support) :
    r.2.1 ≤ t.1 + (isSet x).toNat ∧ (new = false → r.2.2 = t.2) := by
  rw [← run_call] at h
  rcases x with y | ⟨p, pts, keep⟩
  · rw [run_ask, PMF.mem_support_pure_iff] at h; subst h; exact ⟨le_rfl, fun _ => rfl⟩
  by_cases u : Room m ε t.1 p pts keep
  · cases new
    · rw [run_old _ u] at h; obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨le_rfl, fun _ => rfl⟩
    · rw [run_new _ u] at h; obtain ⟨z, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨le_rfl, nofun⟩
  · rw [run_call, host, if_neg u] at h; obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨Nat.le_add_right .., fun _ => rfl⟩
theorem run_support {p : C S α} {n : ℕ} {P : α → Prop} (u : Law.Calls isSet p n) (l : Leaves P p) {t r}
    (h : r ∈ (run m ε G new p t).support) : r.2.1 ≤ t.1 + n ∧ (new = false → r.2.2 = t.2) ∧ P r.1 := by
  induction p generalizing n t with
  | ret a => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨Nat.le_add_right .., fun _ => rfl, l⟩
  | draw q k ih => obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b (u b hb) (l b) h
  | ask x k ih =>
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 ((run_bind m ε G new (call x) k t) ▸ h)
    rw [run_call] at hy
    obtain ⟨a, b⟩ := host_support hy; obtain ⟨c, d, e⟩ := ih _ (u.2 _) (l _) h
    exact ⟨by have := u.1; omega, fun z => (d z).trans (b z), e⟩
theorem run_done (f : α × ℕ × Cover → β) (a : α) (t) : PMF.pure (f (a, t)) = (run m ε G new (pure a : C S α) t).map f :=
  (PMF.pure_map f _).symm
theorem world_eq {f : PMF (I × σ)} {h : (x : Q) → σ → C S (R x × σ)} {l : α → σ → C S Bool} {f' : P (I × τ)}
    {h' : (x : Q) → τ → P (R x × τ)} {l' : α → τ → P Bool} (proj : σ → Cover → τ) (cap : σ → ℕ) (J : σ → Prop)
    (first : ∀ G, fixed G f' = f.map fun y => (y.1, proj y.2 blank)) (start : ∀ y ∈ f.support, J y.2)
    (count : ∀ x s, J s → ∃ n, Law.Calls isSet (h x s) n ∧ Leaves (fun y => cap s + n ≤ cap y.2 ∧ J y.2) (h x s))
    (step : ∀ G x s c T, J s → c ≤ cap s → (new = false → T = blank) →
      fixed G (h' x (proj s T)) = (run m ε G new (h x s) (c, T)).map fun r => (r.1.1, proj r.1.2 r.2.2))
    (last : ∀ G a s c T, fixed G (l' a (proj s T)) = (run m ε G new (l a s) (c, T)).map Prod.fst) (B : I → Prog Q R α) :
    (world m ε new f h l).chance B = (Game.on (fun _ : Bytes => unif Out) f' h' l').chance B := by
  let Rel (s : σ × ℕ × Cover) (t : τ) := t = proj s.1 s.2.2 ∧ J s.1 ∧ s.2.1 ≤ cap s.1 ∧ (new = false → s.2.2 = blank)
  have keep (G x) (s : σ × ℕ × Cover) (a : J s.1) (b : s.2.1 ≤ cap s.1) (c : new = false → s.2.2 = blank) :
      ∀ r ∈ (run m ε G new (h x s.1) s.2).support, Rel (r.1.2, r.2) (proj r.1.2 r.2.2) := fun r hr => by
    obtain ⟨n, u, v⟩ := count x s.1 a; obtain ⟨i, j, k⟩ := run_support u v hr
    exact ⟨rfl, k.2, by have := k.1; dsimp only; omega, fun z => (j z).trans (c z)⟩
  have one (y) (hy : y ∈ f.support) : Rel (y.2, 0, blank) (proj y.2 blank) := ⟨rfl, start y hy, Nat.zero_le _, fun _ => rfl⟩
  refine le_antisymm (on_le _ (fun _ => Rel) (fun G F F' u => ?_) ?_ ?_ B) (on_le _ (fun _ t s => Rel s t) (fun G F F' u => ?_) ?_ ?_ B)
  · rw [first, fixed_map, fixed_sample, avg_map, avg_map]; exact avg_le_avg fun y hy => u _ _ _ (one y hy)
  · rintro G x s _ F F' ⟨rfl, a, b, c⟩ u
    rw [step G x s.1 s.2.1 s.2.2 a b c, fixed_nest, avg_map, avg_map]; exact avg_le_avg fun r hr => u _ _ _ (keep G x s a b c r hr)
  · rintro G a s _ ⟨rfl, -⟩; rw [last G a s.1 s.2.1 s.2.2, fixed_map]; rfl
  · rw [first, fixed_map, fixed_sample, avg_map, avg_map]; exact avg_le_avg fun y hy => u _ _ _ (one y hy)
  · rintro G x _ s F F' ⟨rfl, a, b, c⟩ u
    rw [step G x s.1 s.2.1 s.2.2 a b c, fixed_nest, avg_map, avg_map]; exact avg_le_avg fun r hr => u _ _ _ (keep G x s a b c r hr)
  · rintro G a _ s ⟨rfl, -⟩; rw [last G a s.1 s.2.1 s.2.2, fixed_map]; rfl

def rd (g : Table) (U : Cover) (y : Bytes) : C S Out :=
  (U y).elim (if y.length = 64 then pure (g fun i => y.getD i 0) else call (Ask.ask y)) pure
def merge (U T : Cover) : Cover := fun y => (U y).or (if y.length = 64 then none else T y)
def seen (G : Bytes → Out) (g : Table) (U : Cover) (y : Bytes) : Out :=
  (U y).getD (if y.length = 64 then g fun i => y.getD i 0 else G y)
theorem fixed_read (g : Table) (U : Cover) (y : Bytes) : fixed G (read (some g) U y) = .pure (seen G g U y) := by
  unfold read seen base; cases U y
  · dsimp only [Option.elim, Option.getD]; split_ifs <;> rfl
  · rfl
theorem run_rd (g : Table) (U : Cover) (y : Bytes) (t) :
    run m ε G new (rd (S := S) g U y) t = .pure (seen G g (merge U t.2) y, t) := by
  unfold rd seen merge; cases U y
  · by_cases h : y.length = 64
    · simp only [h, if_true, Option.elim, Option.or, Option.getD]; rfl
    · simp only [h, if_false, Option.elim, Option.or]; exact run_ask ..
  · rfl
theorem fixed_via {r : Bytes → P Out} {v : Bytes → Out} (h : ∀ y, fixed G (r y) = .pure (v y)) (p : P α) :
    fixed G (p.via r) = fixed v p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact (fixed_bind ..).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem pointOf_via {Q : Type} {R : Q → Type} (r : Bytes → Prog Q R Out) (k a b) : (pointOf call k a b : P _).via r = pointOf r k a b := by
  simp only [via_pointOf, via_call']
theorem run_pointOf (g : Table) (U : Cover) (k a b c T) : fixed G (pointOf (read (some g) (merge U T)) k a b) =
    (run m ε G new (pointOf (rd (S := S) g U) k a b) (c, T)).map Prod.fst := by
  rw [← pointOf_via, ← pointOf_via (rd g U), run_via G new fun y => run_rd g U y _, fixed_via fun y => fixed_read g _ y,
    PMF.map_comp]
  exact (PMF.map_id _).symm
theorem cost_rd (g : Table) (U : Cover) (y : Bytes) : Cost (rd (S := S) g U y) 1 := by
  unfold rd; cases U y
  · dsimp only [Option.elim]; split_ifs; exacts [trivial, cost_call (.ask y)]
  · trivial
theorem sets_rd (g : Table) (U : Cover) (y : Bytes) : Law.Calls isSet (rd (S := S) g U y) 0 := by
  unfold rd; cases U y
  · dsimp only [Option.elim]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · trivial
theorem ora_rd (g : Table) (U : Cover) (y : Bytes) (s : σ) : (∃ r, (·, s) <$> rd (S := S) g U y = pure (r, s)) ∨
    ∃ (z : Bytes) (k : Out → Out), (·, s) <$> rd (S := S) g U y = (fun v => (k v, s)) <$> call (Ask.ask z) := by
  unfold rd; cases U y
  · dsimp only [Option.elim]; split_ifs; exacts [.inl ⟨_, rfl⟩, .inr ⟨y, id, rfl⟩]
  · exact .inl ⟨_, rfl⟩
theorem cost_pointOf (g : Table) (U : Cover) (k a b) : Cost (pointOf (rd (S := S) g U) k a b) 8 := by
  rw [← pointOf_via]; refine cost_via ?_ (cost_rd g U)
  unfold pointOf; cases Strong.sigDecode b
  · trivial
  · simp [Option.elim, verify, recompute, digest, call, Law.Calls, Bind.bind, Prog.bind, Pure.pure]

def Fits (ε : ℝ) (p : PMF S) (pts : S → Fin 8 → Bytes) (keep : Fin 8 → Prop) : Prop := (∀ z, Injective (pts z)) ∧
  ∀ y, ((p.map fun z => (listOf (pts z) keep, z)).map fun z => y ∈ z.1) True ≤ .ofReal ε
theorem Fits.room {p : PMF S} {pts keep c} (h : Fits ε p pts keep) (l : c < m) : Room m ε c p pts keep := ⟨h.1, l, h.2⟩
theorem mask_true (o : Fin 8 → Out) : mask (fun _ => True) o = o := funext fun _ => if_pos trivial
theorem puts_succ {K : ℕ} (T : Cover) (y : Fin (K + 1) → Fin 8 → Bytes) (o : Fin (K + 1) → Fin 8 → Out) :
    T.puts y o = (T.put (y 0) (some <| o 0 ·) fun _ => True).puts (fun k => y k.succ) fun k => o k.succ := by
  simp only [Cover.puts, List.finRange_succ, List.foldl_cons, List.foldl_map]
variable {K : ℕ} {p : Fin K → PMF S} {pts : Fin K → S → Fin 8 → Bytes}
def sets (p : Fin K → PMF S) (pts : Fin K → S → Fin 8 → Bytes) : C S (Fin K → Option (S × (Fin 8 → Out))) :=
  each K fun k => call (Ask.set (p k) (pts k) fun _ => True)
theorem sets_new (h : ∀ k, Fits ε (p k) (pts k) fun _ => True) {c T} (l : c + K ≤ m) : run m ε G true (sets p pts) (c, T) =
    (each K p).bind fun z => (unif _).map fun o => (fun k => some (z k, o k), c + K, T.puts (fun k => pts k (z k)) o) := by
  rw [unif_each]
  induction K generalizing c T with
  | zero =>
    simp only [sets, each, run_pure]; simp only [pure, PMF.pure_bind, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext (funext fun k : Fin 0 => k.elim0) rfl)
  | succ K ih =>
    have e := fun T => ih (p := fun k => p k.succ) (pts := fun k => pts k.succ) (fun k => h k.succ) (c := c + 1) (T := T) (by omega)
    simp only [sets] at e
    simp only [sets, each, run_bind, run_pure, run_new G ((h 0).room (m := m) (c := (c, T).1) (by dsimp only; omega))]
    simp only [bind, pure, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, mask_true, puts_succ, Fin.cons_zero, Fin.cons_succ, e]
    refine congrArg _ (funext fun a => (PMF.bind_comm ..).trans (congrArg _ (funext fun z => congrArg _ (funext fun b => congrArg _
      (funext fun o => congrArg PMF.pure (Prod.ext (funext fun k => ?_) (Prod.ext (by dsimp only; omega) rfl)))))))
    cases k using Fin.cases <;> rfl
theorem sets_old (h : ∀ k, Fits ε (p k) (pts k) fun _ => True) {c T} (l : c + K ≤ m) : run m ε G false (sets p pts) (c, T) =
    (each K p).map fun z => (fun k => some (z k, fun j => look G T (pts k (z k) j)), c + K, T) := by
  induction K generalizing c with
  | zero =>
    simp only [sets, each, run_pure]; simp only [pure, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext (funext fun k : Fin 0 => k.elim0) rfl)
  | succ K ih =>
    have e := ih (p := fun k => p k.succ) (pts := fun k => pts k.succ) (fun k => h k.succ) (c := c + 1) (by omega)
    simp only [sets] at e
    simp only [sets, each, run_bind, run_pure, run_old G ((h 0).room (m := m) (c := (c, T).1) (by dsimp only; omega))]
    simp only [bind, pure, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, mask_true, e]
    refine congrArg _ (funext fun a => congrArg _ (funext fun z => congrArg PMF.pure
      (Prod.ext (funext fun k => ?_) (Prod.ext (by dsimp only; omega) rfl))))
    cases k using Fin.cases <;> rfl
theorem cost_sets : Cost (sets p pts) (K * 8) := cost_each fun _ => cost_call (.set ..)
theorem count_sets : Law.Calls isSet (sets p pts) (K * 1) := calls_each fun _ => calls_one _
theorem merge_put (U T : Cover) {y : Fin 8 → Bytes} (l : ∀ j, (y j).length = 1088) (v) (keep : Fin 8 → Prop) :
    merge (U.put y (fun _ => none) keep) (T.put y v keep) = (merge U T).put y v keep := by
  funext x; by_cases h : ∃ j, keep j ∧ y j = x
  · have a : x.length ≠ 64 := by obtain ⟨j, -, rfl⟩ := h; rw [l]; decide
    simp only [merge, Cover.put, h, a, dif_pos, if_false, Option.or]
  · simp only [merge, Cover.put, h, dif_neg, not_false_eq_true]
theorem merge_blank_puts (T : Cover) {y : Fin K → Fin 8 → Bytes} (l : ∀ k j, (y k j).length = 1088) (o) :
    merge blank (T.puts y o) = (merge blank T).puts y o := by
  induction K generalizing T with
  | zero => rfl
  | succ K ih =>
    rw [puts_succ, puts_succ, ih _ fun k => l k.succ, ← merge_put _ _ (l 0)]
    congr 2; funext x; unfold Cover.put; split_ifs <;> rfl
theorem fits {φ : Figures} {t hidden dist widths} (H : φ.Common t hidden dist widths) (A : Mat) (mu : Dig) (off : Wrap 1)
    {q : PMF S} {w : S → Vec 8 Fq} (flat : ∀ x, q.map w x ≤ .ofReal φ.e * unif _ x) (keep : Fin 8 → Prop) :
    Fits (φ.e * φ.cell) q (fun z => points mu (cellsAt A t hidden off (w z))) keep := by
  refine ⟨fun z => points_injective .., fun y => ?_⟩
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  by_cases h : ∃ C j, points mu C j = y
  · obtain ⟨C, j, rfl⟩ := h
    let E : Set (Vec 8 Fq) := {x | ∃ i, (cellsAt A t hidden off x).w1 i = C.w1 j}
    refine ((q.toOuterMeasure.mono (s₂ := w ⁻¹' E) fun z hz => ?_).trans_eq (PMF.toOuterMeasure_map_apply ..).symm).trans ?_
    · obtain ⟨i, -, e⟩ := List.mem_map.1 (of_eq_true hz); exact ⟨i, (points_eq e).2⟩
    rw [ENNReal.ofReal_mul (zero_le_one.trans H.e.1)]
    refine le_trans ?_ (mul_le_mul_right (H.cell A off (C.w1 j)) _)
    rw [Constants.chance, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases u : x ∈ E
    · exact ((Set.indicator_of_mem u _).trans_le (flat x)).trans_eq (congrArg _ (Set.indicator_of_mem u _).symm)
    · exact (Set.indicator_of_notMem u _).trans_le zero_le
  · refine (le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun z _ hz => h ?_))).trans zero_le
    obtain ⟨i, -, e⟩ := List.mem_map.1 (of_eq_true hz); exact ⟨_, i, e⟩
end Rime.Mldsa87.MaskedForm.Core.Anew
