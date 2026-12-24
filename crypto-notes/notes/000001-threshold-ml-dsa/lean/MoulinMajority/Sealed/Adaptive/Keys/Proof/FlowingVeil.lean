import MoulinMajority.Sealed.Adaptive.Proof.TablesBox
/-! # The way back in the box of hidden names, for callers that read nothing under a hidden name -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Many.Veil
open Classical Function Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (both_ask)
open Common hiding put put_self put_ne
open Common.Hop.Key (lv lv_ret lv_draw lv_now lv_cell avg_cell lazy_end who_eq who_spec planted serve_pass ind_le)
open scoped ENNReal
variable {N H X α : Type} {Y : X → Type} (may : H → X → Prop)

abbrev Kept (N H : Type) := (H → N) × List (H × N)
/-- In world true a call at a name that was not shown reads the private cell. -/
def reader (b : Bool) (s : Kept N H) (n : N) (x : X) : Option H := if u : b ∧ Key.Waits may s n x then some u.2.choose else none
def send : (c : Keyed.Call N may) → Kept N H → Key.Code N H Y (c.Reply Y may × Kept N H)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => .ret (s.1 h, s.1, s.2 ++ [(h, s.1 h)])
def isEval : Keyed.Call N may → Bool | .eval .. => true | _ => false
def world (b : Bool) : (c : Hide.Call (Keyed.Call N may) (N × X)) → Kept N H → Key.Code N H Y (c.Reply (Keyed.Call.Reply Y may) (Key.At N Y) × Kept N H)
  | .send c, s => send may c s
  | .ask p, s | .look p, s => Key.rd p.1 p.2 s (reader may b s p.1 p.2)
def direct (b : Bool) : (c : Keyed.Call N may) → Kept N H → Key.Code N H Y (c.Reply Y may × Kept N H)
  | .ask n x, s => Key.rd n x s (reader may b s n x)
  | c, s => send may c s
theorem reader_false (s : Kept N H) (n : N) (x : X) : reader may false s n x = none := dif_neg fun u => Bool.false_ne_true u.1
def mix (l : List (H × N)) (g f : H → N) : H → N := fun h => if h ∈ l.map (·.1) then g h else f h
variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))
def host : Hide.Host (Keyed.Call.Reply (N := N) Y may) (Key.At N Y) (Keyed.Cell.Ans (N := N) (H := H) Y) where
  σ := Kept N H
  ν := Keyed.Cell.law ν
  start := .draw (unif (H → N)) fun f => .ret (f, [])
  send := send may
  read b s p := Prod.fst <$> Key.rd p.1 p.2 () (reader may b s p.1 p.2)
  hit s p := .ret (decide (Key.Waits may s p.1 p.2))
theorem host_ok : (host (N := N) may ν).Ok := by
  refine ⟨fun b s p => ?_, fun _ _ => trivial, fun g s p e => ?_⟩
  · show NoDraw (Prod.fst <$> Key.rd p.1 p.2 () (reader may b s p.1 p.2))
    cases reader may b s p.1 p.2 <;> exact fun _ => trivial
  · have u : ¬ Key.Waits may s p.1 p.2 := fun u => by
      have := congrArg (· true) e
      simp [host, fixed, u] at this
    show fixed g (Prod.fst <$> Key.rd p.1 p.2 () (reader may true s p.1 p.2)) = fixed g (Prod.fst <$> Key.rd p.1 p.2 () (reader may false s p.1 p.2))
    simp only [reader, u, and_false]
theorem chance_eq (b : Bool) (D : Hide.Player (Keyed.Call.Reply (N := N) Y may) (Key.At N Y) α) (out : α → Kept N H → Bool) :
    Hide.chance (host may ν) b D (fun a s => .ret (out a s)) = (avg (unif (H → N)) fun f =>
      lv (Keyed.Cell.law ν) (world may b) (fun a s => indB (out a s)) D (f, []) fun _ => none).toReal := by
  have e : (host (N := N) may ν).answer b = world may b := by
    have (s : Kept N H) (p : N × X) : (·, s) <$> Prod.fst <$> (Key.rd p.1 p.2 () (reader may b s p.1 p.2) : Key.Code N H Y _) =
        Key.rd p.1 p.2 s (reader may b s p.1 p.2) := by cases reader may b s p.1 p.2 <;> rfl
    funext c s
    rcases c with c | p | p
    exacts [rfl, this s p, this s p]
  unfold Hide.chance
  rw [e]
  congr 1
  refine (PMF.bind_apply ..).trans (tsum_congr fun f => congrArg _ ?_)
  exact lazy_end D out

/-! ## The set is hidden -/
theorem blind (fin : α → Kept N H → ℝ≥0∞) {c : ℝ≥0∞} (last : ∀ a l g, avg (unif (H → N)) (fun f => fin a (mix l g f, l)) ≤ c)
    (p : Hide.Player (Keyed.Call.Reply (N := N) Y may) (Key.At N Y) α) : ∀ l g T,
    avg (unif (H → N)) (fun f => lv (Keyed.Cell.law ν) (world may false) fin p (mix l g f, l) T) ≤ c := by
  induction p with
  | ret a => exact fun l g T => by simp only [lv_ret]; exact last a l g
  | draw q k ih => exact fun l g T => by simp only [lv_draw]; rw [Key.avg_comm]; exact (Key.avg_mono _ fun b => ih b l g T).trans_eq (Key.avg_const _ _)
  | ask x k ih =>
    intro l g T
    have one (z : Keyed.Cell N H X) (φ : z.Ans Y → x.Reply (Keyed.Call.Reply Y may) (Key.At N Y))
        (e : ∀ f, world (Y := Y) may false x (f, l) = .ask z fun y => .ret (φ y, f, l)) :
        avg (unif (H → N)) (fun f => lv (Keyed.Cell.law ν) (world may false) fin (.ask x k) (mix l g f, l) T) ≤ c := by
      simp only [fun f => lv_cell (μ := Keyed.Cell.law ν) (fin := fin) (T := T) k (e (mix l g f))]
      rw [avg_cell]
      unfold Key.cell
      cases T z with
      | some y => exact ih _ l g T
      | none => exact (Key.avg_mono _ fun y => ih _ l g _).trans_eq (Key.avg_const _ _)
    rcases x with (⟨n, x⟩ | ⟨h, x, ok⟩ | h) | p | p
    · exact one (.base n x) id fun _ => rfl
    · exact one (.own h x) id fun _ => rfl
    · simp only [fun f => lv_now (μ := Keyed.Cell.law ν) (h := world (Y := Y) may false) (x := .send (.show h)) (fin := fin) (T := T) (s := (mix l g f, l)) k rfl]
      by_cases m : h ∈ l.map (·.1)
      · have e (f) : mix l g f = mix (l ++ [(h, g h)]) g f := funext fun a => by
          simp only [mix, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
          exact if_congr ⟨.inl, fun u => u.elim id (· ▸ m)⟩ rfl rfl
        have e' (f) : mix l g f h = g h := if_pos m
        simp only [e']
        simp only [e]
        exact ih _ _ g T
      · rw [Key.avg_redraw h]
        refine (Key.avg_mono _ fun n => ?_).trans_eq (Key.avg_const _ c)
        have e' (f : H → N) : mix l g (update f h n) h = n := (if_neg m).trans (update_self ..)
        have e (f : H → N) : mix l g (update f h n) = mix (l ++ [(h, n)]) (update g h n) f := funext fun a => by
          simp only [mix, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
          by_cases u : a = h
          · subst u; simp only [m, if_false, update_self, or_true, if_true]
          · simp only [u, or_false, update_of_ne u]
        simp only [e']
        simp only [e]
        exact ih _ _ _ T
    · exact one (.base p.1 p.2) id fun f => by simp only [world, reader_false]; rfl
    · exact one (.base p.1 p.2) id fun f => by simp only [world, reader_false]; rfl
theorem hidden (b : ℕ) (few : ∀ x, (Finset.univ.filter (may · x)).card ≤ b) : Hide.Hidden (host (N := N) may ν) (b / Fintype.card N) := fun P => by
  let out (o : Option (N × X)) (s : Kept N H) : Bool := o.any fun p => decide (Key.Waits may s p.1 p.2)
  have e : (fun (o : Option (N × X)) s => o.elim (pure false) ((host may ν).hit s)) = fun o s => .ret (out o s) := by
    funext o s; cases o <;> rfl
  unfold Hide.names
  rw [e, chance_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (blind may ν _ (fun o l g => ?_) P [] (fun _ => Classical.arbitrary N) _)
  rcases o with _ | p
  · simp [out, indB]
  calc _ ≤ avg (unif (H → N)) fun f => ∑ h ∈ Finset.univ.filter (may · p.2), indB (decide (f h = p.1)) := by
        refine Key.avg_mono _ fun f => ?_
        by_cases w : Key.Waits may (mix l g f, l) p.1 p.2
        · obtain ⟨h, u, e, m⟩ := w
          refine le_trans ?_ (Finset.single_le_sum (f := fun h => indB (decide (f h = p.1))) (fun _ _ => zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ h, m⟩))
          have : f h = p.1 := (if_neg u).symm.trans e
          simp only [indB, this, decide_true, if_true]; split <;> simp
        · simp [out, indB, w]
    _ ≤ _ := by
        rw [Key.avg_sum]
        simp only [Key.avg_name, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
        exact mul_le_mul' (by exact_mod_cast few p.2) le_rfl

/-! ## The two worlds -/
theorem free {Z : Type} {V : Z → Type} {μ : (z : Z) → PMF (V z)} (p : Prog Z V Bool) (T) (a d : ℝ≥0∞) : lazy μ p T true ≤ a + (d + (true.toNat : ℕ) * 1) :=
  (PMF.coe_le_one ..).trans (by simp only [Bool.toNat_true, Nat.cast_one, mul_one]; exact le_add_left le_add_self)
variable {may} {f : H → N}
theorem late_step (inj : Injective f) : Priced (Keyed.Cell.law ν) (Keyed.Cell.law ν) (inBox (Y := Y) may true) (direct may true)
    (fun l T t T' => t = (f, l) ∧ (∀ p ∈ l, p.2 = f p.1) ∧ Key.Rel may f T T' ∧ ∀ h x, may h x → T (.own h x) = T' (.base (f h) x)) (isEval may) 1 := by
  rintro x l T t T' W W' d ⟨rfl, fit, r, a⟩ next
  rcases x with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
  swap; · exact free ..
  all_goals refine le_trans ?_ (add_le_add le_rfl le_self_add)
  · simp only [inBox, direct, if_true]
    cases o : l.find? fun p => p.2 = n ∧ may p.1 x with
    | some p =>
      obtain ⟨e, ok⟩ : p.2 = n ∧ may p.1 x := by simpa using List.find?_some o
      have m := List.mem_of_find?_eq_some o
      obtain rfl : f p.1 = n := (fit p m).symm.trans e
      rw [reader, dif_neg fun u => let ⟨h, c, w, _⟩ := u.2; c (inj w ▸ List.mem_map_of_mem m)]
      refine both_ask (ν := Keyed.Cell.law (N := N) (H := H) ν) (ν' := Keyed.Cell.law (N := N) (H := H) ν) (z := .own p.1 x) (z' := .base (f p.1) x) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (a _ _ ok)) fun v => next _ _ _ _ _
        ⟨rfl, fit, ⟨fun h => (put_ne _ _ (by nofun)).trans (r.names h), fun n' x' => (put_ne _ _ (by nofun)).trans ((r.cells n' x').trans ?_)⟩, fun h x' ok' => ?_⟩
      · cases w : Key.who may f n' x' with
        | some h => exact (put_ne (y := Keyed.Cell.own h x') _ _ (by nofun)).symm
        | none => exact (put_ne (y := Keyed.Cell.base n' x') _ _ fun c => by cases c; rw [who_eq inj ok] at w; cases w).symm
      · by_cases c : Keyed.Cell.own (N := N) h x' = .own p.1 x
        · cases c; rw [put_self, put_self]
        · rw [put_ne _ _ c, put_ne _ _ fun w => c (by injection w with w₁ w₂; rw [inj w₁, w₂])]; exact a h x' ok'
    | none =>
      simp only [List.find?_eq_none, decide_eq_true_eq] at o
      have e : reader may true (f, l) n x = Key.who may f n x := by
        unfold reader; split
        · next u => obtain ⟨-, e, ok⟩ := u.2.choose_spec; exact ((congrArg (Key.who may f · x) e.symm).trans (who_eq inj ok)).symm
        · next u =>
          cases w : Key.who may f n x with
          | none => rfl
          | some h =>
            refine absurd ⟨rfl, h, fun m => ?_, who_spec w⟩ u
            obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
            exact o p m' ⟨(fit p m').trans (who_spec w).1, (who_spec w).2⟩
      rw [e]
      have u := r.cells n x
      cases w : Key.who may f n x with
      | some h =>
        rw [w] at u
        exact both_ask (ν := Keyed.Cell.law (N := N) (H := H) ν) (ν' := Keyed.Cell.law (N := N) (H := H) ν) (z := .base n x) (z' := .own h x) (fun v => v) (PMF.map_id _) (Option.map_id'.trans u) fun v => next _ _ _ _ _
          ⟨rfl, fit, (r.put n x v).1 h w, fun h' x' ok => (put_ne _ _ (by nofun)).trans ((a h' x' ok).trans (put_ne _ _ (by nofun)).symm)⟩
      | none =>
        rw [w] at u
        exact both_ask (ν := Keyed.Cell.law (N := N) (H := H) ν) (ν' := Keyed.Cell.law (N := N) (H := H) ν) (z := .base n x) (z' := .base n x) (fun v => v) (PMF.map_id _) (Option.map_id'.trans u) fun v => next _ _ _ _ _
          ⟨rfl, fit, (r.put n x v).2 w, fun h' x' ok => (put_ne _ _ (by nofun)).trans ((a h' x' ok).trans
            (put_ne _ _ fun c => by cases c; rw [who_eq inj ok] at w; cases w).symm)⟩
  · refine (congrArg (· true) (lazy_ask_some (z := Keyed.Cell.name h) (fun n : N => W (n, l ++ [(h, n)])) (r.names h))).trans_le
      (next _ _ _ _ _ ⟨rfl, fun p m => ?_, r, a⟩)
    rcases List.mem_append.1 m with m | m
    exacts [fit p m, by rw [List.mem_singleton.1 m]]
theorem early_step (f : H → N) : Priced (Keyed.Cell.law ν) (Keyed.Cell.law ν) (direct may false) (inBox (Y := Y) may false)
    (fun s T _ T' => s.1 = f ∧ (∀ h, T' (.name h) = some (f h)) ∧ ∀ n x, T (.base n x) = T' (.base n x)) (isEval may) 1 := by
  rintro x ⟨g, l⟩ T t T' W W' d ⟨rfl, r, a⟩ next
  rcases x with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
  swap; · exact free ..
  all_goals refine le_trans ?_ (add_le_add le_rfl le_self_add)
  · simp only [direct, reader_false]
    refine both_ask (ν := Keyed.Cell.law (N := N) (H := H) ν) (ν' := Keyed.Cell.law (N := N) (H := H) ν) (z := .base n x) (z' := .base n x) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (a n x)) fun v => next _ _ _ _ _
      ⟨rfl, fun h => (put_ne _ _ (by nofun)).trans (r h), fun n' x' => ?_⟩
    by_cases c : Keyed.Cell.base (H := H) n' x' = .base n x
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact a n' x'
  · exact (next (g h) (g, l ++ [(h, g h)]) T _ T' ⟨rfl, r, a⟩).trans_eq
      (congrArg (· true + d) (lazy_ask_some (z := Keyed.Cell.name h) (fun n : N => W' (n, t ++ [(h, n)])) (r h))).symm
variable (may)
/-- The verdict, or two equal names. -/
def wide (a : Bool) (s : Kept N H) : Bool := a || decide (¬ Injective s.1)
theorem sure (f : H → N) (u : ¬ Injective f) (p : Prog _ (Keyed.Call.Reply (N := N) Y may) Bool) : ∀ l T,
    1 ≤ lv (Keyed.Cell.law ν) (direct may true) (fun a s => indB (wide a s)) p (f, l) T := by
  induction p with
  | ret a => exact fun l T => by simp [lv_ret, wide, u, indB]
  | draw q k ih => exact fun l T => by rw [lv_draw]; exact (Key.avg_const q 1).ge.trans (Key.avg_mono _ fun b => ih b l T)
  | ask x k ih =>
    intro l T
    have one (z : Keyed.Cell N H X) (φ : z.Ans Y → x.Reply Y may) (e : direct (Y := Y) may true x (f, l) = .ask z fun y => .ret (φ y, f, l)) :
        1 ≤ lv (Keyed.Cell.law ν) (direct may true) (fun a s => indB (wide a s)) (.ask x k) (f, l) T := by
      rw [lv_cell k e]
      unfold Key.cell
      cases T z with
      | some y => exact ih _ l T
      | none => exact (Key.avg_const _ 1).ge.trans (Key.avg_mono _ fun y => ih _ l _)
    rcases x with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
    · cases o : reader may true (f, l) n x with
      | none => exact one (.base n x) id (by simp only [direct, o]; rfl)
      | some h => exact one (.own h x) id (by simp only [direct, o]; rfl)
    · exact one (.own h x) id rfl
    · rw [lv_now (h := direct (Y := Y) may true) (x := .show h) k rfl]; exact ih _ _ T
theorem back (b : ℕ) (B : Caller (Keyed.Call.Reply (N := N) Y may)) (v : Gains) (few : ∀ x, (Finset.univ.filter (may · x)).card ≤ b)
    (bounds : v.Bounds (· matches .ask ..) B) (plain : Law.Calls (isEval may) (B ()) 0) :
    Near ((boxed may ν true).chance B) ((boxed may ν false).chance B) (v.hideX 1 0 (b / Fintype.card N))
      (v.hideE 1 0 (b / Fintype.card N) + Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  have near := ((bounds 1 0).1 (b / Fintype.card N) (by positivity)).1 _ _ _ _ (Key.relay may)
    (Key.relay_fits may B (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) _ _ (host may ν)
    (fun a s => .ret (wide a s)) (host_ok may ν) (hidden may ν b few)
  rw [Key.relay_run, chance_eq may ν true _ wide, chance_eq may ν false _ wide] at near
  have thin (c : Bool) (f : H → N) : lv (Keyed.Cell.law ν) (world may c) (fun a s => indB (wide a s)) ((B ()).via (Key.pass may)) (f, []) (fun _ => none) =
      lv (Keyed.Cell.law ν) (direct may c) (fun a s => indB (wide a s)) (B ()) (f, []) fun _ => none := by
    rw [lv, serve_pass may (h' := direct may c) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl]; rfl
  simp only [thin] at near
  have boxes (c : Bool) : (boxed may ν c).chance B = (avg (unif (H → N)) fun f =>
      lv (Keyed.Cell.law ν) (inBox may c) (fun a _ => indB a) (B ()) [] (Key.plant Finset.univ f)).toReal := by
    rw [boxed, Key.box_eq, lv, planted ν _ _ Finset.univ]; rfl
  have top {σ : Type} (h : (c : Keyed.Call N may) → σ → Key.Code N H Y (c.Reply Y may × σ)) (out : Bool → σ → Bool) (s : (H → N) → σ) (T : (H → N) → Tab _) :
      avg (unif (H → N)) (fun f => lv (Keyed.Cell.law ν) h (fun a s => indB (out a s)) (B ()) (s f) (T f)) ≠ ⊤ :=
    (((Key.avg_mono _ fun _ => Key.lv_le_one _ fun _ _ => ind_le _).trans_eq (Key.avg_const _ _)).trans_lt ENNReal.one_lt_top).ne
  rw [boxes, boxes]
  refine MoulinMajority.Sealed.near_widen near (ENNReal.toReal_mono (top _ wide (·, []) _) (Key.avg_mono _ fun f => ?_)) ?_ le_rfl
  · by_cases inj : Injective f
    · have := Linking.Guess.counted (late_step ν inj) (l := fun a _ => a) (l' := wide) (fun a _ _ _ _ u => by rw [u.1]; simp [wide, inj]) (B ()) 0 []
        (Key.plant Finset.univ f) (f, []) (fun _ => none) plain
        ⟨rfl, nofun, ⟨fun h => by simp [Key.plant], fun n x => by cases Key.who may f n x <;> rfl⟩, fun _ _ _ => rfl⟩
      rw [lazy_end (out := fun a _ => a), lazy_end, Nat.cast_zero, zero_mul, add_zero] at this
      exact this
    · exact (Key.lv_le_one _ fun a _ => ind_le a).trans (sure may ν f inj _ _ _)
  · rw [add_comm (v.hideE _ _ _), ← add_assoc]
    refine add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_) le_rfl
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (top _ (fun a _ => a) (fun _ => []) _)]
    refine le_trans ?_ (add_le_add le_rfl Key.clash)
    rw [← Key.avg_add]
    refine Key.avg_mono _ fun f => ?_
    by_cases inj : Injective f
    · have := Linking.Guess.counted (early_step (may := may) ν f) (l := wide) (l' := fun a _ => a) (fun a s _ _ _ u => by simp [wide, u.1, inj]) (B ()) 0 (f, [])
        (fun _ => none) [] (Key.plant Finset.univ f) plain ⟨rfl, fun h => by simp [Key.plant], fun _ _ => rfl⟩
      rw [lazy_end (out := fun a _ => a), lazy_end, Nat.cast_zero, zero_mul, add_zero] at this
      exact this.trans le_self_add
    · exact (Key.lv_le_one _ fun a _ => ind_le _).trans (by simp only [inj, not_false_eq_true, decide_true, indB, if_true]; exact le_add_self)
end MoulinMajority.Adaptive.Sealed.Many.Veil
