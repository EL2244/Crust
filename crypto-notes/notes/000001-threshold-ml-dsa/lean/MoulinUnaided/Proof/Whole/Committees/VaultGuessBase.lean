import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Proof.Whole.Committees.VaultPlan
open _root_.Common Common.Coin Shared.Circuit Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Guess
open Classical Finset
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {α β γ : Type}
variable (K : Kem) (f : Prf G T) (H : Bytes → Out) (sk : Host N → Bytes) (tab : Slot N → Bytes)

def stepAt (level : ℕ) : (x : With (Svc N T)) → Vault N T × Table N T →
    M (With.Reply (Svc.Reply (N := N) (T := T)) x × Vault N T × Table N T)
  | .base a, s => (·, s) <$> Coin.call a
  | .ora y, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (vault f level tab y s.1).serve (random K sk) s.2
theorem serve_asked {σ : Type} {h : (x : With (Ora N T)) → σ → M (With.Reply (Ora.Reply (N := N) (T := T)) x × σ)}
    (q : Asking N T β) (s : σ) : (asked q).serve h s = q.serve (fun y => h (.ora y)) s := by
  induction q generalizing s with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask y k ih => exact congrArg (h (.ora y) s >>= ·) (funext fun r => ih r.1 r.2)
theorem under_onStore (level : ℕ) (p : Over (Svc.Reply (N := N) (T := T)) Bool) (F : Table N T) :
    (onStore f level tab p).under Coin.call (random K sk) F =
      (fun r => r.1 || r.2.1.lost) <$> p.serve (stepAt K f sk tab level) (Vault.empty, F) := by
  unfold Over.under onStore
  rw [serve_bind, serve_serve, _root_.map_bind, bind_map_left, map_def]
  congr 2
  funext x u
  cases x with
  | base a => rfl
  | ora y => exact congrArg _ (serve_asked _ _)
def worthAt (level : ℕ) (p : Over (Svc.Reply (N := N) (T := T)) Bool) (s : Vault N T × Table N T) : ℝ≥0∞ :=
  mean (distM H (p.serve (stepAt K f sk tab level) s)) fun r => if r.1 || r.2.1.lost then 1 else 0
theorem worthAt_le_one (level p s) : worthAt K f H sk tab level p s ≤ 1 :=
  mean_le_one _ fun _ => by split_ifs <;> simp
theorem worthAt_ret (level b s) : worthAt K f H sk tab level (.ret b) s = if b || s.1.lost then 1 else 0 :=
  mean_pure _ _
theorem worthAt_coin (level n k s) : worthAt K f H sk tab level (.coin n k) s =
    mean (PMF.uniformOfFintype (Fin (n + 1))) fun i => worthAt K f H sk tab level (k i) s :=
  mean_bind _ _ _
theorem worthAt_base (level a k s) : worthAt K f H sk tab level (.ask (.base a) k) s =
    mean (distM H (Coin.call a)) fun r => worthAt K f H sk tab level (k r) s := by
  unfold worthAt
  rw [serve_ask, stepAt, bind_map_left, lawM_bind, mean_bind]
theorem worthAt_ora (level y k s) : worthAt K f H sk tab level (.ask (.ora y) k) s =
    mean (distM H ((vault f level tab y s.1).serve (random K sk) s.2)) fun r =>
      worthAt K f H sk tab level (k r.1.1) (r.1.2, r.2) := by
  unfold worthAt
  rw [serve_ask, stepAt, bind_map_left, lawM_bind, mean_bind]
theorem lazy_eq (fam : Public N → Prf G T) (D : Caller N T) (level : ℕ) : lazy K fam H D level =
    (mean (distM H (setup (N := N) K)) fun y =>
    let c := table K (y.1 · |>.1) y.2
    worthAt K (fam (y.1 · |>.1)) H (y.1 · |>.2) (c · |>.1) level (D (y.1 · |>.1) (c · |>.1)) (Vault.empty, fun _ => none)).toReal := by
  unfold lazy
  rw [PrM_bind]
  congr 2
  funext y
  obtain ⟨k, m⟩ := y
  dsimp only
  rw [under_onStore, ← mean_point, lawM_map, mean_map]
  exact mean_congr _ fun a _ => by congr

abbrev Spot (G : Setup) (T : Kinds) := Known G T × Heard G T
abbrev spot (w : Spot G T) : Ora N T := .named w.1 (.echo w.2)
theorem spot_inj {w w' : Spot G T} (h : spot (N := N) w = spot w') : w = w' := by
  obtain ⟨k, e⟩ := w; obtain ⟨k', e'⟩ := w'
  cases h; rfl
def put (F : Table N T) (w : Spot G T) (x : Block) : Table N T := Function.update F (spot w) (some x)
def fill : List (Spot G T) → (Table N T → ℝ≥0∞) → Table N T → ℝ≥0∞
  | [], g, F => g F
  | w :: U, g, F => mean (PMF.uniformOfFintype Block) fun x => fill U g (put F w x)
variable {U : List (Spot G T)} {g g' : Table N T → ℝ≥0∞} {F : Table N T}
theorem fill_mono (h : ∀ F', (∀ y, (∀ w ∈ U, y ≠ spot w) → F' y = F y) → g F' ≤ g' F') : fill U g F ≤ fill U g' F := by
  induction U generalizing F with
  | nil => exact h F fun _ _ => rfl
  | cons w U ih =>
    refine mean_mono _ fun x _ => ih fun F' hF => h F' fun y hy => ?_
    rw [hF y fun w' hw' => hy w' (List.mem_cons_of_mem _ hw')]
    exact Function.update_of_ne (hy w List.mem_cons_self) _ _
theorem fill_congr (h : ∀ F', (∀ y, (∀ w ∈ U, y ≠ spot w) → F' y = F y) → g F' = g' F') : fill U g F = fill U g' F :=
  le_antisymm (fill_mono fun F' hF => (h F' hF).le) (fill_mono fun F' hF => (h F' hF).ge)
theorem fill_const (c : ℝ≥0∞) : fill U (fun _ => c) F = c := by
  induction U generalizing F with
  | nil => rfl
  | cons w U ih => exact (mean_congr _ fun x _ => ih).trans (mean_const _ c)
theorem fill_le {c : ℝ≥0∞} (h : ∀ F', g F' ≤ c) : fill U g F ≤ c :=
  (fill_mono (g' := fun _ => c) fun F' _ => h F').trans (fill_const c).le
theorem fill_mean (p : PMF β) (k : β → Table N T → ℝ≥0∞) :
    fill U (fun F' => mean p fun a => k a F') F = mean p fun a => fill U (k a) F := by
  induction U generalizing F with
  | nil => rfl
  | cons w U ih => exact (mean_congr _ fun x _ => ih).trans (mean_comm _ _ _)
theorem fill_update {y : Ora N T} (hy : ∀ w ∈ U, y ≠ spot w) (o : Option y.Reply) :
    fill U (fun F' => g (Function.update F' y o)) F = fill U g (Function.update F y o) := by
  induction U generalizing F with
  | nil => rfl
  | cons w U ih =>
    refine mean_congr _ fun x _ => (ih fun w' hw' => hy w' (List.mem_cons_of_mem _ hw')).trans ?_
    unfold put
    rw [Function.update_comm (hy w List.mem_cons_self)]
theorem fill_pick {w : Spot G T} (hw : w ∈ U) :
    fill U g F = mean (PMF.uniformOfFintype Block) fun x => fill (U.erase w) g (put F w x) := by
  induction U generalizing F with
  | nil => cases hw
  | cons w' U ih =>
    by_cases e : w' = w
    · subst e; rw [List.erase_cons_head]; rfl
    · rw [List.erase_cons_tail (by simpa using e)]
      refine (mean_congr _ fun x _ => ih ((List.mem_cons.1 hw).resolve_left (Ne.symm e))).trans
        ((mean_comm _ _ _).trans (mean_congr _ fun x _ => mean_congr _ fun x' _ => ?_))
      unfold put
      rw [Function.update_comm fun h => e (spot_inj h)]
theorem mean_lazily (y : Ora N T) (F : Table N T) (k : y.Reply × Table N T → ℝ≥0∞) : mean (distM H (lazily y F)) k =
    (F y).elim (mean (PMF.uniformOfFintype y.Reply) fun x => k (x, Function.update F y (some x))) fun x => k (x, F) := by
  unfold lazily
  split
  · next v e => rw [e]; exact mean_pure _ _
  · next e => rw [e, lawM_map, lawM_unif, mean_map]; rfl
theorem fill_read {w : Spot G T} (hU : U.Nodup) (hw : F (spot w) = none) (k : Block × Table N T → ℝ≥0∞) :
    fill U (fun F' => mean (distM H (lazily (spot w) F')) k) F =
      mean (PMF.uniformOfFintype Block) fun x => fill (U.erase w) (fun F' => k (x, F')) (put F w x) := by
  have off : ∀ w' ∈ U.erase w, spot (N := N) w ≠ spot w' := fun w' hw' e =>
    (hU.mem_erase_iff.1 hw').1 (spot_inj e).symm
  by_cases hm : w ∈ U
  · rw [fill_pick hm]
    refine mean_congr _ fun x _ => fill_congr fun F' hF => ?_
    refine (mean_lazily H (spot w) F' k).trans ?_
    rw [hF _ off, put, Function.update_self]
    rfl
  · rw [List.erase_of_not_mem hm] at off ⊢
    refine (fill_congr (g' := fun F' => mean (PMF.uniformOfFintype Block) fun x => k (x, put F' w x)) fun F' hF => ?_).trans
      ((fill_mean _ _).trans (mean_congr _ fun x _ => fill_update (g := fun F' => k (x, F')) off _))
    refine (mean_lazily H (spot w) F' k).trans ?_
    rw [hF _ off, hw]
    rfl

def Only (ok : Ora N T → Prop) : Asking N T β → Prop
  | .ret _ => True
  | .coin _ k => ∀ i, Only ok (k i)
  | .ask y k => ok y ∧ ∀ r, Only ok (k r)
theorem Only.bind {ok : Ora N T → Prop} {q : Asking N T β} {k : β → Asking N T γ} (hq : Only ok q) (hk : ∀ b, Only ok (k b)) :
    Only ok (q >>= k) := by
  induction q with
  | ret b => exact hk b
  | coin n c ih => exact fun i => ih i (hq i)
  | ask y c ih => exact ⟨hq.1, fun r => ih r (hq.2 r)⟩
theorem fill_random {y : Ora N T} (hy : ∀ w ∈ U, y ≠ spot w) (k : y.Reply × Table N T → ℝ≥0∞) :
    fill U (fun F' => mean (distM H (random K sk y F')) k) F =
      mean (distM H (random K sk y F)) fun r => fill U (fun F' => k (r.1, F')) r.2 := by
  have lz : fill U (fun F' => mean (distM H (lazily y F')) k) F =
      mean (distM H (lazily y F)) fun r => fill U (fun F' => k (r.1, F')) r.2 := by
    rw [mean_lazily]
    cases e : F y with
    | some x => exact fill_congr fun F' hF => by rw [mean_lazily, hF _ hy, e]; rfl
    | none =>
      refine (fill_congr (g' := fun F' => mean (PMF.uniformOfFintype y.Reply) fun x => k (x, Function.update F' y (some x)))
        fun F' hF => ?_).trans ((fill_mean _ _).trans (mean_congr _ fun x _ => fill_update (g := fun F' => k (x, F')) hy _))
      rw [mean_lazily, hF _ hy, e]; rfl
  cases y with
  | dec a c =>
    exact (fill_congr fun F' _ => mean_pure _ _).trans
      (mean_pure (_, F) fun r : _ × Table N T => fill U (fun F' => k (r.1, F')) r.2).symm
  | table s x => exact lz
  | named n x => exact lz
theorem fill_serve {q : Asking N T β} (hq : Only (fun y => ∀ w ∈ U, y ≠ spot w) q) (k : β × Table N T → ℝ≥0∞) :
    fill U (fun F' => mean (distM H (q.serve (random K sk) F')) k) F =
      mean (distM H (q.serve (random K sk) F)) fun r => fill U (fun F' => k (r.1, F')) r.2 := by
  induction q generalizing F with
  | ret b =>
    exact (fill_congr fun F' _ => mean_pure _ _).trans
      (mean_pure (b, F) fun r : β × Table N T => fill U (fun F' => k (r.1, F')) r.2).symm
  | coin n c ih =>
    refine (fill_congr fun F' _ => mean_bind _ _ _).trans ((fill_mean _ _).trans ?_)
    exact (mean_congr _ fun i _ => ih i (hq i)).trans (mean_bind _ _ _).symm
  | ask y c ih =>
    simp only [serve_ask, lawM_bind, mean_bind]
    rw [fill_random K H sk hq.1 fun r => mean (distM H ((c r.1).serve (random K sk) r.2)) k]
    exact mean_congr _ fun r _ => ih r.1 (hq.2 r.1)
theorem grows_serve {ok : Ora N T → Prop} {q : Asking N T β} (hq : Only ok q) {r : β × Table N T}
    (hr : r ∈ (distM H (q.serve (random K sk) F)).support) : Leaf q r.1 ∧ ∀ y, (r.2 y).isSome → (F y).isSome ∨ ok y := by
  induction q generalizing F with
  | ret b => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨.ret _, fun _ => .inl⟩
  | coin n c ih =>
    obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨.coin i (ih i (hq i) hi).1, (ih i (hq i) hi).2⟩
  | ask y c ih =>
    rw [serve_ask, lawM_bind] at hr
    obtain ⟨z, hz, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ⟨.ask z.1 (ih _ (hq.2 _) hi).1, fun y' hy' => ((ih _ (hq.2 _) hi).2 y' hy').elim (fun h => ?_) .inr⟩
    by_cases e : y' = y
    · exact .inr (e ▸ hq.1)
    have lz (hz : z ∈ (distM H (lazily y F)).support) : (F y').isSome := by
      unfold lazily at hz
      split at hz
      · rwa [(PMF.mem_support_pure_iff _ _).1 hz] at h
      · rw [lawM_map] at hz
        obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
        exact (congrArg Option.isSome (Function.update_of_ne e (some x) F)).symm.trans h
    cases y with
    | dec a c => rw [(PMF.mem_support_pure_iff _ _).1 hz] at h; exact .inl h
    | table s x => exact .inl (lz hz)
    | named n x => exact .inl (lz hz)
end MoulinUnaided.Whole.Pairwise.OnHosts.Guess
