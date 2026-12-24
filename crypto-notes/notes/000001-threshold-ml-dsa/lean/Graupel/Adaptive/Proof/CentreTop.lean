import Graupel.Adaptive.Proof.CentreGames
import Graupel.LockHides.Proof.Standard
/-! # The reductions for bare centres, and the chain from the real game to the ideal game -/
noncomputable section
namespace Graupel.Adaptive.Centre
open Classical Function Common Common.Hop Graupel.Lock
open scoped ENNReal
theorem fine_whole (N : ℕ) {V V' : ℝ} (w : Lock.Whole (V' - V)) : fine N V' = fine N V := by
  obtain ⟨z, hz⟩ := w
  rw [fine, fine, show (N * P * V' : ℝ) = N * P * V + ((N * P : ℕ) * z : ℤ) by push_cast; linear_combination (N * P : ℝ) * hz,
    Int.floor_add_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
theorem fine_add (N : ℕ) [NeZero N] (V : ℝ) (r : Fin N) (k : ℤ) :
    fine N (V + (gridPoint r + k) / P) = (⌊N * P * V⌋ + (N * k + r.val) : ℤ) := by
  have : (N : ℝ) ≠ 0 := NeZero.ne _
  have : (P : ℝ) ≠ 0 := NeZero.ne _
  rw [fine, ← Int.floor_add_intCast]
  congr 2
  rw [gridPoint]; push_cast; field_simp; ring
theorem fine_uniform (N : ℕ) [NeZero N] (V : ℝ) :
    ((unif (Fin N × ZP)).bind fun w => .pure (fine N (V + (gridPoint w.1 + w.2.val) / P))) = unif (Fine N) := by
  let f (w : Fin N × ZP) : Fine N := fine N (V + (gridPoint w.1 + w.2.val) / P)
  have e (w : Fin N × ZP) : f w = (⌊N * P * V⌋ : ℤ) + ((N * w.2.val + w.1.val : ℕ) : Fine N) :=
    (fine_add N V w.1 w.2.val).trans (by push_cast; rfl)
  have inj : Injective f := fun y y' h => by
    rw [e, e, add_right_inj] at h
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt (parts_lt N _ _), Nat.mod_eq_of_lt (parts_lt N _ _)] at this
    have := parts_eq y.1.2 y'.1.2 this
    exact Prod.ext (Fin.ext this.2) (ZMod.val_injective _ this.1)
  exact unif_map_equiv (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp [ZMod.card]⟩))
section
variable {α : Type} (N : ℕ) [NeZero N] (real : Bool)
theorem hidden_at (m : Fin 5) (e : Fin (plantCount m)) (q : Request) :
    (hidden N real m).map (fun y π => y e (q.place π).divNat (q.place π).modNat) = each q.n fun _ => coin N real := by
  rw [← each_restrict _ (Fin.castLE_injective q.fits), ← each_flat, ← each_at (each 64 _) e, PMF.map_comp, PMF.map_comp]
  rfl
variable {S : Setting}
theorem placed_whole (q : Request) {M M' : LockPlace → ℝ} (h : ∀ x, Lock.Whole (M x - M' x)) : masked S q M' = masked S q M := by
  unfold masked
  refine congrArg _ (funext fun π => ?_)
  refine congrArg (PMF.map · _) (funext fun w => (fine_whole _ ?_).symm)
  obtain ⟨z, hz⟩ := h (q.place π)
  exact ⟨z, by linear_combination hz⟩
def given (m : Fin 5) (y : Hidden S.N m) : Answer S (Fin 5 → LockSecret) := fun a F q D =>
  planted S m a F (kept real m (D m) y a F) q (update D m 0)
def late (m : Fin 5) : Answer S (Fin 5 → LockSecret) := fun a F q D => (hidden S.N real m).bind fun y => given (S := S) real m y a F q D
theorem hidden_bind {β : Type} (m : Fin 5) (e : Fin (plantCount m)) (q : Request) (K : Fin q.n → Fin N × ZP → PMF β) :
    ((hidden N real m).bind fun y => each q.n fun π => K π (y e (q.place π).divNat (q.place π).modNat)) =
      each q.n fun π => (coin N real).bind (K π) := by
  rw [each_bind, ← hidden_at N real m e q, PMF.bind_map]; rfl
theorem place_real {M M' : ℝ} {c : ZP} (w : Lock.Whole (M - M' - c.val / P)) :
    ((coin N true).bind fun w => .pure (fine N (M' + (gridPoint w.1 + (c + w.2).val) / P))) =
      (realError N).map fun w => fine N (M + (gridPoint w.1 + w.2) / P) := by
  rw [coin, if_pos rfl, PMF.bind_map]
  refine congrArg _ (funext fun y => congrArg PMF.pure (fine_whole _ ?_).symm)
  obtain ⟨z, hz⟩ := w
  obtain ⟨z', hz'⟩ := whole_of_cast (y := c.val + y.2) (w := c + y.2) (by simp)
  refine ⟨z + z', ?_⟩
  rw [Int.cast_add, Int.cast_natCast] at hz'
  rw [Int.cast_add]
  linear_combination hz + hz'
variable {m : Fin 5} {a : Picked} {F : Family} {q : Request} {D : Fin 5 → LockSecret}
theorem late_own (own : lead (a.delta q.v') (a.rejected q.v') = some m) {e} (he : plantTag m a.v e = lockTag m q.v') :
    late (S := S) real m a F q D = each q.n fun π => (coin S.N real).bind fun w => .pure (fine S.N
      (Lock.mask (fun j => F (lockTag j q.v')) (update D m 0) (a.delta q.v') (a.rejected q.v') (q.place π) +
        (gridPoint w.1 + ((if real then lockDot (unit e.val • F (plantTag m a.v e) (q.place π).divNat) (fun k => (D m k : ZP))
          (q.place π).modNat else 0) + w.2).val) / P)) := by
  rw [← hidden_bind S.N real m e q, late]
  refine congrArg _ (funext fun y => (if_neg (by simp [own])).trans ((if_pos own).trans ?_))
  rw [← he, kept, (spot_injective m _).extend_apply]
  rfl
theorem late_other (own : lead (a.delta q.v') (a.rejected q.v') ≠ some m) {n : ℕ} (le : n ≤ 1) :
    late (S := S) real m a F q D = outcome S (turn m + n) a F q D := by
  rw [late, outcome]
  by_cases early : ∃ k ∈ lead (a.delta q.v') (a.rejected q.v'), turn k < turn m
  · rw [if_pos (early.imp fun k h => ⟨h.1, by omega⟩)]
    exact (congrArg _ (funext fun y => if_pos early)).trans (PMF.bind_const ..)
  have after (k) (h : lead (a.delta q.v') (a.rejected q.v') = some k) : turn m < turn k := by
    have : turn k ≠ turn m := fun e => own (by rw [h, (by decide : ∀ m k, turn m = turn k → m = k) k m e])
    have : ¬ turn k < turn m := fun l => early ⟨k, h, l⟩
    omega
  rw [if_neg fun ⟨k, h, l⟩ => by have := after k h; omega]
  refine (congrArg _ (funext fun y => (if_neg early).trans (if_neg own))).trans ((PMF.bind_const ..).trans ?_)
  refine placed_whole q fun x => ?_
  cases h : lead (a.delta q.v') (a.rejected q.v') with
  | none => exact ⟨0, by rw [(level a q.v').2.2 h, (level a q.v').2.2 h]; simp⟩
  | some k => exact (adds m).2 k (after k h) a q.v' _ D x h
theorem late_eq (m : Fin 5) : late (S := S) real m = outcome S (turn m + (!real).toNat) := by
  funext a F q D
  by_cases own : lead (a.delta q.v') (a.rejected q.v') = some m
  swap; · exact late_other real own (Bool.toNat_le _)
  obtain ⟨e, he, -⟩ := (adds m).1 a q.v' F D 0 own
  rw [late_own real own he, outcome]
  cases real
  · rw [if_pos ⟨m, own, by simp⟩, unif_each]
    refine congrArg _ (funext fun π => ?_)
    simp only [coin, Bool.false_eq_true, if_false, zero_add]
    exact fine_uniform _ _
  · rw [if_neg (by simp [own]), masked]
    refine congrArg _ (funext fun π => ?_)
    obtain ⟨e', he', w⟩ := (adds m).1 a q.v' F D (q.place π) own
    obtain rfl : e = e' := spot_injective m _ (he.trans he'.symm)
    exact place_real S.N w
end
section
variable {S : Setting} {σ E : Type} (G : Lock.Table S) (real : Bool) (m : Fin 5)
theorem moment_support (C : Rules S PMF σ E) {t : Attempts S E} {τ} (h : t.Opens τ) {x s r}
    (hr : r ∈ (C.serve (.challenge τ x) (t, s)).support) : ∃ y, r.2.1 = t.mark τ y := by
  rw [serve_opens _ h] at hr
  obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases b with
  | none => exact ⟨_, congrArg (·.2.1) ((PMF.mem_support_pure_iff ..).1 hr)⟩
  | some a => obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨_, rfl⟩
def early : (x : Call S) → Mid S × (S.Attempt → Hidden S.N m) → PMF (x.Reply × Mid S × (S.Attempt → Hidden S.N m))
  | .oracle z, s => ((middle G (late (S := S) real m)).serve (.oracle z) s.1).map fun r => (r.1, r.2, s.2)
  | .challenge τ x, s => if s.1.1.Opens τ then ((middle G (late (S := S) real m)).serve (.challenge τ x) s.1).bind fun r =>
      (hidden S.N real m).map fun y => (r.1, r.2, update s.2 τ y) else .pure (none, s)
  | .lock τ q, s => ((middle G (given (S := S) real m (s.2 τ))).serve (.lock τ q) s.1).map fun r => (r.1, r.2, s.2)
theorem early_defers (x : Call S) (s : Mid S) : Defers (hidden S.N real m) (fun s : Mid S => s.1.Waits)
    (early G real m x) ((middle G (late (S := S) real m)).serve x) s := by
  obtain ⟨t, s⟩ := s
  rcases x with z | ⟨τ, x⟩ | ⟨τ, q⟩
  · refine .inl ⟨fun _ => rfl, fun r hr k => ?_⟩
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact id
  · by_cases h : t.Opens τ
    · refine .inr (.inl ⟨τ, fun _ => if_pos h, fun r hr k hk => ?_⟩)
      obtain ⟨y, e⟩ := moment_support _ h hr
      exact waits_mark (x := y) (by rw [← e]; exact hk)
    · rw [Defers, serve_late _ h]
      refine .inl ⟨fun _ => (if_neg h).trans (by rw [pmf_pure, PMF.pure_map]), fun r hr k => ?_⟩
      rw [(PMF.mem_support_pure_iff ..).1 hr]; exact id
  · by_cases h : t.Waits τ
    · obtain ⟨c, a, e, h⟩ := h
      refine .inr (.inr ⟨τ, fun y => (middle G (given (S := S) real m y)).serve (.lock τ q) (t, s), ⟨c, a, e, h⟩, ?_, fun _ => rfl,
        fun y r hr k hk => ?_⟩)
      · simp only [serve_ready _ h]; exact PMF.map_bind ..
      · simp only [serve_ready _ h] at hr
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact waits_close hk
    · rw [Defers, serve_idle _ h]
      refine .inl ⟨fun _ => by rw [early, serve_idle _ h], fun r hr k => ?_⟩
      rw [(PMF.mem_support_pure_iff ..).1 hr]; exact id
theorem early_eq (B : Prog (Call S) (Call.Reply S) Bool) (s) (g : S.Attempt → Hidden S.N m) :
    Hop.val (early G real m) (fun b _ => indB b) B ((.start, s), g) =
      Hop.val (middle G (late (S := S) real m)).serve (fun b _ => indB b) B (.start, s) :=
  val_defer (hidden S.N real m) _ (fin := fun b _ => indB b) (fin' := fun b _ => indB b) (fun _ _ _ => rfl)
    (early_defers G real m) B (.start, s) [] g
    fun _ ⟨_, _, _, h⟩ => by cases h
def solverLaw (x : Call S) (s : Solving S) : PMF (x.Reply × Solving S) :=
  (((planting S m).told (replies G real s.2)).serve x s.1).map fun r => (r.1, r.2, s.2)
variable {D : LockSecret}
theorem solving_read (s z) : ((planting S m).told (replies G real D)).read s z = .pure (look G s.2 z) := by
  rcases z with z | c
  · exact told_call (replies G real D) (Sum.inr (Sum.inl z))
  · simp only [Rules.told, planting, readCell, look]
    cases s.2 c.1
    · exact told_call (replies G real D) (Sum.inr (Sum.inr c))
    · rfl
theorem solving_opens (τ s) : ((planting S m).told (replies G real D)).opens τ s = (values S).bind fun w =>
    (unif (Fin 16 → Family)).map fun o => (w, s.1, s.2.put (fun j => (τ, S.hash (w j))) o) := rfl
theorem solving_arm : ((planting S m).told (replies G real D)).select = armed G := by
  funext x w
  simp only [Rules.told, planting, told_via, told_call]; rfl
theorem solving_answer (k a e q s) : ((planting S m).told (replies G real D)).answer k a e q s = planted S m a e.1 e.2 q s.1 :=
  told_sample ..
theorem solving_picked (k a s) : ((planting S m).told (replies G real D)).picked k a s = (unif Family).bind fun F =>
    (hidden S.N real m).map fun y => ((F, kept real m D y a F), s.1, update s.2 k (some F)) := by
  let out (z : Family × (Fin (plantCount m) → LockMatrix)) := (hidden S.N real m).map fun y =>
    ((z.1, extend (plantTag m a.v) (fun e r => joined real (z.2 e r) D (y e r)) (blank S.N)), s.1, update s.2 k (some z.1))
  have law := congrArg (PMF.bind · out) (plant_law m a.v)
  simp only [PMF.bind_bind, PMF.bind_map, comp_def] at law
  refine Eq.trans ?_ law
  simp only [Rules.told, planting, told_bind, told_each, told_call, told_sample, told_pure, replies, rows_eq, PMF.bind_bind,
    PMF.bind_map, comp_def]
  refine Eq.trans (congrArg _ (funext fun A => PMF.bind_comm ..)) (PMF.bind_comm ..)
theorem solverLaw_eq (x : Call S) (s) :
    solverLaw G real m x (seen real m s) = (early G real m x s).map fun r => (r.1, seen real m r.2) := by
  obtain ⟨⟨t, D, T⟩, g⟩ := s
  unfold solverLaw seen
  rcases x with z | ⟨τ, x⟩ | ⟨τ, q⟩
  · simp only [early, serve_ora, solving_read, middle, pmf_map, PMF.pure_map]
  · by_cases h : t.Opens τ
    swap; · simp only [early, if_neg h, serve_late _ (mt dress_opens.1 h), pmf_pure, PMF.pure_map]
    have off (y) (τ') (e : τ' ≠ τ) : (fun _ a F => (F, kept real m (D m) (update g τ y τ') a F)) =
        fun (_ : Common.Seed) a F => (F, kept real m (D m) (g τ') a F) := by rw [update_of_ne e]
    rw [early, if_pos h, serve_opens _ h, serve_opens _ (dress_opens.2 h)]
    simp only [solving_opens, solving_arm, middle, pmf_bind, PMF.bind_bind, PMF.map_bind, PMF.bind_map, comp_def]
    refine congrArg _ (funext fun w => congrArg _ (funext fun o => congrArg _ (funext fun b => ?_)))
    cases b with
    | none =>
      simp only [Rules.after, pmf_pure, PMF.pure_map, PMF.pure_bind, PMF.map_comp, comp_def, dress_mark (off _)]
      exact (PMF.bind_const ..).symm
    | some a =>
      simp only [Rules.after, solving_picked, pmf_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def, dress_mark (off _), Stage.dress,
        update_self]
  · by_cases h : t.Waits τ
    swap; · simp only [early, serve_idle _ h, serve_idle _ (mt dress_waits.1 h), pmf_pure, PMF.pure_map]
    obtain ⟨c, a, e, h⟩ := h
    rw [early, serve_ready _ h, serve_ready _ (dress_ready h)]
    simp only [solving_answer, middle, given, pmf_map, PMF.map_comp, comp_def, dress_close]
theorem has_solver (T : Tables) (B : Caller (Call.Reply S)) : Has ((problem S.N real).chance ((reduction S m).run B))
    fun G => avg lockSecret fun D => avg secrets fun D' => Hop.val (solverLaw G real m) (fun b _ => indB b) (B ())
      ((.start, update D' m 0, fun _ => none), D) := by
  unfold problem
  rw [comp_on, chance_on]
  refine (has_sided T _ _).congr fun G => ?_
  refine (fixed_play ..).trans ((congrArg (avg · _) (?_ : _ = lockSecret.bind fun D => secrets.map fun D' =>
    ((), (.start, update D' m 0, fun _ => none), D))).trans ?_)
  · exact congrArg _ (funext fun D => rfl)
  refine (avg_then ..).trans (congrArg _ (funext fun D => (avg_push ..).trans (congrArg _ (funext fun D' => ?_))))
  refine val_congr (fun x s => ?_) (fun b s => pure_true b) _ _
  refine (fixed_map ..).trans ((congrArg _ ((fixed_told ..).trans (told_serve _ (b := replies G real s.2) ?_ _))).trans
    ((PMF.map_comp ..).trans (congrArg _ (told_code _ (planting S m) x s.1))))
  rintro (_ | z)
  · rfl
  · exact (PMF.pure_bind ..).trans (PMF.pure_map (·, s.2) (look G (fun _ => none) z)).symm
theorem has_hybrid (T : Tables) (B : Caller (Call.Reply S)) :
    Has ((problem S.N real).chance ((reduction S m).run B)) fun G => worth (secrets.map fun s => (.start, s, fun _ => none))
      (middle G (outcome S (turn m + (!real).toNat))).serve B :=
  (has_solver real m T B).congr fun G => by
    rw [worth, avg_push, ← late_eq real]
    refine Eq.trans (congrArg _ (funext fun D => congrArg _ (funext fun D' => ?_))) (mean_each_update (fun _ => lockSecret) m fun D =>
      Hop.val (middle G (late (S := S) real m)).serve (fun b _ => indB b) (B ()) (.start, D, fun _ => none)).symm
    rw [← early_eq G real m _ _ fun _ _ _ _ => (0, 0), ← val_proj (fin := fun b _ => indB b) (seen real m) (fun _ _ => rfl)
      (solverLaw_eq G real m), seen]
    simp only [update_idem, update_self]
    rfl
end
section
variable {S : Setting} {Q Z α σ E : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool} (C : Rules S (Prog Q R) σ E)
theorem calls_moment {a b d : ℕ} (ha : ∀ τ s, Law.Calls c (C.opens τ s) a) (hb : ∀ x w, Law.Calls c (C.select x w) b)
    (hd : ∀ k y s, Law.Calls c (C.picked k y s) d) (t τ x s) :
    Law.Calls c (C.opens τ s >>= fun w => C.select x w.1 >>= C.after t τ w) (a + (b + d)) :=
  calls_add (ha τ s) fun _ => calls_add (hb ..) fun | none => trivial | some _ => Law.calls_map.2 (hd ..)
theorem serve_spends {w : ℕ} (hm : ∀ t τ x s, Law.Calls c (C.opens τ s >>= fun w => C.select x w.1 >>= C.after t τ w) w)
    (hl : ∀ k a e q s, Law.Calls c (C.answer k a e q s) 0) (x : Call S) (s : Attempts S E × σ) (k : ℕ) (hx : ¬ x.isOracle)
    (h : (S.cap - s.1.count) * w ≤ k) : Law.Spends c (C.serve x s) k fun r m => (S.cap - r.2.1.count) * w ≤ m := by
  obtain ⟨t, s⟩ := s
  rcases x with z | ⟨τ, x⟩ | ⟨τ, q⟩
  · exact (hx rfl).elim
  · by_cases o : t.Opens τ
    swap; · rw [serve_late _ o]; exact h
    rw [serve_opens _ o]
    have e : (S.cap - t.count) * w = w + (S.cap - (t.count + 1)) * w := by
      rw [show S.cap - t.count = 1 + (S.cap - (t.count + 1)) by have := o.2; omega, add_mul, one_mul]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (e ▸ Nat.le_add_right ..) h : w ≤ k)
    refine ((spends_of (P := fun r => r.2.1.count = t.count + 1) (hm t τ x s) ?_).add d).imp fun r m ⟨j, a, b⟩ => ?_
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun
        | none, _ => rfl | some _, _ => leaves_map _ fun _ => rfl
    · rw [a]; dsimp only at h; omega
  · by_cases o : t.Waits τ
    swap; · rw [serve_idle _ o]; exact h
    obtain ⟨_, _, _, o⟩ := o
    rw [serve_ready _ o]
    exact Law.spends_map.2 (Law.spends_of_calls (hl ..) (Nat.zero_le _) fun _ _ l => h.trans l)
theorem near (start : PMF σ) (ans : Answer S σ) (new : Bool) (B : Caller (Call.Reply S)) (v : Gains)
    (bounds : v.Bounds Call.isOracle B) :
    Near ((Redraw.game Family new S.cap mass).chance ((layer start ans).run B))
      ((Redraw.game Family (!new) S.cap mass).chance ((layer start ans).run B))
      (v.freshX 1 S.cap S.cap mass) (v.freshE 1 S.cap S.cap mass) := by
  have prof : (layer (S := S) start ans).Profile Call.isOracle isAsk (max · 1) := fun x s hx => by
    rcases x with (z | k) | _ | _
    · exact ⟨_, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨_, rfl, fun _ => weigh_map _ (weigh_below rfl (le_max_left ..))⟩
    all_goals cases hx
  have own : (layer (S := S) start ans).Own Call.isOracle (onBelow isAsk) B S.cap := by
    refine own_of (layer start ans) _ _ (fun s => (S.cap - s.1.count) * 1) _ (fun _ _ _ => (mul_one _).le)
      (serve_spends (asking ans) (calls_moment _ (a := 0) (b := 0) (d := 1) ?_ ?_ ?_) ?_) (fun _ _ _ => trivial) B
    · exact fun _ _ => ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ _ => calls_none (fun _ => calls_call _ le_rfl) _
    · exact fun _ _ _ => Law.calls_map.2 (calls_one _)
    · exact fun _ _ _ _ _ => calls_sample _
  have pass := (Pass.passes _ _ _ _ _ _ _ _ (layer start ans) Call.isOracle isAsk _ prof).1
    ⟨(.start, start.support_nonempty.some)⟩ B v S.cap own bounds
  have := Rule.redraws fixes (Label S) (Fin 16 → S.Value) Family ((layer start ans).run B) (v.under (max · 1) S.cap) S.cap mass new
    (by unfold mass; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  simpa [Gains.under] using this
theorem host : Forwards := fun S => by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩
  refine calls_via (c := (· matches .inr _)) (k := 1) (n := 0) (Law.calls_iff.2 ((serve_spends _ (w := 0) (calls_moment _
    (a := 0) (b := 0) (d := 0) ?_ ?_ ?_) ?_ x s 0 hx (mul_zero _).le).imp fun _ _ _ => trivial)) fun z => ?_
  · exact fun _ _ => Law.calls_map.2 (calls_sample _)
  · exact fun _ _ => calls_none (fun _ => calls_call _ le_rfl) _
  · exact fun _ _ _ => trivial
  · exact fun _ _ _ _ _ => calls_sample _
  · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem solver_reads (m) : (reduction S m).Reads Call.isOracle (fun _ => false) (·.2.2) (answering S) fun _ => 1 := by
  refine ⟨fun s x hx => ?_, fun T x k hx => ?_⟩ <;> rcases x with (z | y) | _ | _ <;> try cases hx
  · rfl
  · rfl
  · exact weigh_side _ le_rfl
  · simp only [answering, readCell]; cases T y.1; exacts [weigh_side _ le_rfl, trivial]
theorem solver_steps (m w) (select : ∀ x y, Law.Calls (fun _ => true) (S.select x y) w) :
    (reduction S m).Steps Call.isOracle (Sum.elim (fun _ => false) fun _ => true) (Few S) w := by
  refine ⟨fun _ _ _ => ⟨by simp, Nat.zero_le _⟩, fun x s hx few => ?_, fun _ _ _ => trivial⟩
  obtain ⟨t, D, T⟩ := s
  rcases x with z | ⟨τ, x⟩ | ⟨τ, q⟩
  · exact (hx rfl).elim
  · by_cases o : t.Opens τ
    swap; · exact (congrArg (Law.Spends _ · w _) (serve_late _ o ..)).mpr few
    refine (congrArg (Law.Spends _ · w _) (serve_opens _ o ..)).mpr (spends_of (Law.calls_mono
      (calls_moment _ (a := 0) (b := 1 * w) (d := 0) ?_ ?_ ?_ ..) (by omega : 0 + (1 * w + 0) ≤ w)) ?_)
    · exact fun _ _ _ _ _ _ => trivial
    · exact fun _ _ => calls_via (select ..) fun _ => calls_one _
    · exact fun _ _ _ => calls_add (n := plantCount m * (64 * 0)) (m := 0)
        (calls_each fun _ => calls_each fun _ => calls_call _ le_rfl) fun _ _ _ => trivial
    · refine leaves_bind (P := fun r => ∃ o', r.2.2 = T.put (fun j => (τ, S.hash (r.1 j))) o') (fun _ _ => ⟨_, rfl⟩)
        fun ⟨y, D', T'⟩ ⟨o', e'⟩ => leaves_bind (leaves_true _) fun b _ => ?_
      obtain rfl : T' = T.put (fun j => (τ, S.hash (y j))) o' := e'
      rcases b with _ | a
      · exact ⟨few_step (fun j => (τ, S.hash (y j))) few.1 (put_keys T (fun j => (τ, S.hash (y j))) o'), o.2⟩
      refine leaves_bind (P := fun r => ∃ F, r.2.2 = update (T.put (fun j => (τ, S.hash (y j))) o') (τ, S.hash (y a.pick)) (some F))
        (leaves_bind (leaves_true _) fun _ _ _ => ⟨_, rfl⟩)
        fun r ⟨F, e⟩ => ⟨few_step (fun j => (τ, S.hash (y j))) few.1 fun k hk => ?_, o.2⟩
      by_cases i : k = (τ, S.hash (y a.pick))
      · exact .inr ⟨_, i.symm⟩
      · exact put_keys T _ o' (by simpa only [Set.mem_ofPred_eq, e, update_of_ne i] using hk)
  · by_cases o : t.Waits τ
    swap; · exact (congrArg (Law.Spends _ · w _) (serve_idle _ o ..)).mpr few
    obtain ⟨_, _, _, o⟩ := o
    exact (congrArg (Law.Spends _ · w _) (serve_ready _ o ..)).mpr fun _ _ => few
theorem solver_sends (m B) : Sends (fun _ => false) ((reduction S m).run B) (S.cap * (plantCount m * 64)) := by
  refine (Pass.passes _ _ _ _ _ _ _ _ _ _ _ _ fun x s hx =>
    ⟨_, (solver_reads m).host s x hx, fun k => (solver_reads m).weigh _ x k hx⟩).2.1 B _ ?_
  refine own_of (reduction S m) _ _ (fun s => (S.cap - s.1.count) * (plantCount m * 64)) _ (fun _ _ _ => le_rfl) (serve_spends _
    (fun t τ x s => Law.calls_mono (calls_moment _ (a := 0) (b := 0) (d := plantCount m * (64 * 1) + 0) ?_ ?_ ?_ t τ x s)
      (by omega : 0 + (0 + (plantCount m * (64 * 1) + 0)) ≤ plantCount m * 64)) ?_) (fun _ _ _ => trivial) B
  · exact fun _ _ _ _ _ _ => trivial
  · exact fun _ _ => calls_none (fun _ => calls_call _ le_rfl) _
  · exact fun _ _ _ => calls_add (calls_each fun _ => calls_each fun _ => calls_one _) fun _ _ _ => trivial
  · exact fun _ _ _ _ _ => calls_sample _
theorem cost : Cost := ⟨fun _ m => ⟨solver_reads m, solver_steps m, solver_sends m⟩, Lock.cost.2⟩
end
variable {S : Setting}
def mid (B : Caller (Call.Reply S)) (s : ℕ) : ℝ :=
  (Redraw.game Family true S.cap mass).chance ((layer secrets (outcome S s)).run B)
section
variable (fits : S.Fits) (B : Caller (Call.Reply S))
include fits
theorem mid_eq (real : Bool) (m : Fin 5) :
    (problem S.N real).chance ((reduction S m).run B) = mid B (turn m + (!real).toNat) :=
  (has_hybrid real m Moment.tables B).unique fits (has_middle fits _ _ B) fun _ => rfl
theorem mid_step (m : Fin 5) : mid B (turn m) ≤ mid B (turn m + 1) + advantage S.N ((reduction S m).run B ()) := by
  have a : (problem S.N true).chance (fun _ => (reduction S m).run B ()) = mid B (turn m) := mid_eq fits B true m
  have b : (problem S.N false).chance (fun _ => (reduction S m).run B ()) = mid B (turn m + 1) := mid_eq fits B false m
  rw [advantage, a, b]
  linarith [le_abs_self (mid B (turn m) - mid B (turn m + 1))]
theorem mid_le : mid B 0 ≤ mid B 5 + advantages S B := by
  have a : mid B 0 ≤ mid B 1 + _ := mid_step fits B 3
  have b : mid B 1 ≤ mid B 2 + _ := mid_step fits B 2
  have c : mid B 2 ≤ mid B 3 + _ := mid_step fits B 1
  have d : mid B 3 ≤ mid B 4 + _ := mid_step fits B 0
  have e : mid B 4 ≤ mid B 5 + _ := mid_step fits B 4
  rw [advantages, Fin.sum_univ_five]
  linarith
theorem real_eq : (real S).chance B = (Redraw.game Family false S.cap mass).chance ((layer secrets (outcome S 0)).run B) :=
  (has_real Moment.tables secrets B).unique fits (has_unset fits _ _ B) fun _ => rfl
theorem ideal_eq : (ideal S).chance B = (Redraw.game Family false S.cap mass).chance ((layer secrets (outcome S 5)).run B) :=
  (has_ideal Moment.tables B).unique fits (has_unset fits _ _ B) fun _ => rfl
end
theorem bound : HidesWithin := fun S fits B v bounds => by
  intro x e hx he
  have set : Near ((real S).chance B) (mid B 0) x e := real_eq fits B ▸ near secrets _ false B v bounds
  have unset : Near (mid B 5) ((ideal S).chance B) x e := ideal_eq fits B ▸ near secrets _ true B v bounds
  have L : 0 ≤ advantages S B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have first : Near ((real S).chance B) (mid B 5) x (advantages S B + e) :=
    chains.2.2.1 _ _ _ _ _ _ _ (by linarith [mid_le fits B]) le_rfl set
  have := chains.2.1 _ _ _ _ _ _ _ (chance_nonneg ..) (add_nonneg (chance_nonneg ..) he) (add_nonneg L he) hx first unset
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) (by linarith) this
theorem counted : Hides := fun S fits B n calls => by
  have pos : 0 ≤ mass := by unfold mass; positivity
  have L : 0 ≤ advantages S B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := bound S fits B (Gains.counted n) ((Pass.meets _ _ _ _ _).1 B n fun _ => calls) le_rfl
    (by simp only [Gains.counted]; positivity)
  simp only [Gains.counted, Near, mul_zero, add_zero, Nat.cast_one, one_mul] at this
  have c := chance_nonneg (ideal S) B
  rw [Real.sqrt_le_sqrt_iff (by positivity)] at this
  linarith
theorem quantum : HidesQuantum := fun S fits B n d h caps => by
  have pos : 0 ≤ mass := by unfold mass; positivity
  have := bound S fits B.shadow (Gains.quantum n d h) ((Pass.meets _ _ _ _ _).2 B n d h caps) (Real.sqrt_nonneg _)
    (by simp only [Gains.quantum]; positivity)
  simp only [Gains.quantum, Nat.cast_one, one_mul] at this
  intro e
  rwa [show (n + (S.cap + h) : ℝ) = n + h + S.cap by ring] at this
end Graupel.Adaptive.Centre
