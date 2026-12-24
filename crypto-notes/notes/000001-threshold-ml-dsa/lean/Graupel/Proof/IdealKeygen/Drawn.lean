import Graupel.Proof.Tamper.Counts
import Graupel.Proof.Tamper.Middle
import Graupel.Proof.Tamper.Phases
import Graupel.Statement.IdealKeygen.Layers
open Common.Hop
/-! # Layers that take a choice: composition, the run at a fixed table, and counts -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common
open Common (Game Layer Nothing Gains Sends)
open Graupel.Proof
open Graupel.Proof.Up (Fix beside Part)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays Tallied sided)
open Graupel.Tamper (mm mb bm Only only_weigh play_abs)
open scoped ENNReal
variable {I Q α I' Q' α' I₀ I₁ I'' Q'' α'' D Z σ τ τ' ρ ρ' β γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}

/-! ## Composition -/
section
variable (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (o : Q → Bool) (o' : Q' → Bool) (no : (x : Q) → R x)
  (no' : (x : Q') → R' x)
theorem host_live (first : I₀ → _) (move : D → τ → L.σ → Prog _ _ (ρ × L.σ)) (x : Q) (s : Option τ × L.σ) (h : s.1.isNone ∨ o x) :
    (drawn L o no first move).host (.inl x) s = (fun r => (r.1, s.1, r.2)) <$> L.host x s.2 := if_pos h
theorem host_refused (first : I₀ → _) (move : D → τ → L.σ → Prog _ _ (ρ × L.σ)) (x : Q) (s : Option τ × L.σ) (h : ¬ (s.1.isNone ∨ o x)) :
    (drawn L o no first move).host (.inl x) s = pure (no x, s) := if_neg h
theorem serve_widen (first : I₀ → _) (move : D → τ → L'.σ → Prog _ _ (ρ × L'.σ)) {Z₀ : Type} {V₀ : Z₀ → Type}
    (p : Prog (Q' ⊕ Z₀) (Two R' V₀) β) (b : Option τ) (h : b.isNone ∨ Only o' p) (t : L'.σ) :
    (p.via widen).serve ((drawn L' o' no' first move).inner V₀) (b, t) = (fun r => (r.1, b, r.2)) <$> p.serve (L'.inner V₀) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun c => ih c (h.imp_right (· c)) t)
  | ask y k ih =>
    rcases y with x | z
    · have e := host_live L' o' no' first move x (b, t) (h.imp_right (·.1))
      refine (congrArg (fun u => right u >>= _) e).trans ((congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm)))
      exact bind_congr fun r => ih _ (h.imp_right (·.2 _)) _
    · exact congrArg _ (funext fun v => ih v (h.imp_right (· v)) t)
/-- A layer that passes the choice on, above a layer that takes it, is one layer that takes it. -/
theorem run_relayed [Nonempty ρ'] {c} (pr : L.Profile o o' c) (only : ∀ i, Only o' (L.first i)) (ends : ∀ a s, Only o' (L.last a s))
    (shown : I → I) (up : ρ' → ρ) (store : ρ' → L.σ → L.σ)
    (first : I₀ → _) (move : D → τ → L'.σ → Prog _ _ (ρ' × L'.σ)) (A) :
    (drawn L' o' no' first move).run ((relayed L o no shown up store).run A) =
      (drawn (L.comp L') o no (fun i => right (first i) >>= fun y => (fun r => (shown r.1.1, y.2.1, r.1.2, r.2)) <$>
          (L.first y.1).serve (L'.inner L.V) y.2.2)
        fun d t s => (fun u => (up u.1, store u.1 s.1, u.2)) <$> right (move d t s.2)).run A := by
  rw [← composes]
  refine funext fun i => congrArg (aside _) (play_abs (fun s : Option τ × L.σ × L'.σ =>
    ((s.1.map fun _ => (), s.2.1), s.1, s.2.2)) ?_ (fun x s => ?_) (fun a s => ?_) A)
  · refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_)
      ((mm ..).trans (mb ..)).symm))
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ ((Common.serve_map ..).trans
      (congrArg _ (serve_widen L' o' no' first move _ (some _) (.inr (only _)) _)))))).trans ?_
    refine ((mm ..).trans ((mm ..).trans (mm ..))).trans (Eq.symm ?_); exact mm ..
  · obtain ⟨b, s, t⟩ := s
    rcases x with x | d
    · by_cases h : b.isNone ∨ o x
      · have only : b.isNone ∨ Only o' (L.host x s) := h.imp_right fun hx =>
          let ⟨f, e, w⟩ := pr x s hx; e ▸ (only_weigh (w 0)).map _
        have e : (relayed (D := D) L o no shown up store).host (.inl x) (b.map fun _ => (), s) = _ := if_pos (by simpa using h)
        refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans ((congrArg _ ((Common.serve_map ..).trans
          (congrArg _ (serve_widen L' o' no' first move _ b only t)))).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
        refine ((mm ..).trans (mm ..)).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
      · have e : (relayed (D := D) L o no shown up store).host (.inl x) (b.map fun _ => (), s) = _ := if_neg (by simpa using h)
        refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans (Eq.symm ?_)
        exact congrArg (_ <$> ·) (if_neg h)
    · cases b
      · rfl
      refine Eq.trans ?_ ((mm ..).trans (mm ..)).symm
      refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans ((congrArg _ (Common.serve_map ..)).trans ((mm ..).trans ?_)))
      refine (congrArg (_ <$> ·) ((congrArg (· >>= _) (right_map ..)).trans (bm ..))).trans ((mb ..).trans ?_)
      exact bind_congr fun u => rfl
  · exact (congrArg (· >>= _) (serve_widen L' o' no' first move _ s.1 (.inr (ends a s.2.1)) _)).trans (bm ..)
/-- A layer that takes the choice, above any layer. -/
theorem run_drawn (first : I' → _) (move : D → τ → L.σ → Prog _ _ (ρ × L.σ)) (A) : L'.run ((drawn L o no first move).run A) =
    (drawn (L.comp L') o no (fun i => right (L'.first i) >>= fun y => (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$>
        (first y.1).serve (L'.inner L.V) y.2)
      fun d t s => (fun r => (r.1.1, r.1.2, r.2)) <$> (move d t s.1).serve (L'.inner L.V) s.2).run A := by
  rw [← composes]
  refine funext fun i => congrArg (aside _) (play_abs (fun s : Option τ × L.σ × L'.σ => ((s.1, s.2.1), s.2.2))
    ?_ (fun x s => ?_) (fun a s => rfl) A)
  · refine Eq.trans (bind_congr fun y => ?_) ((mm ..).trans (mb ..)).symm
    refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_)); exact mm ..
  · obtain ⟨b, s, t⟩ := s
    rcases x with x | d
    · by_cases h : b.isNone ∨ o x
      · refine (congrArg (fun u => _ <$> Prog.serve _ u _) (host_live L o no first move x (b, s) h)).trans
          ((congrArg _ (Common.serve_map ..)).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
        refine (mm ..).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
      · refine (congrArg (fun u => _ <$> Prog.serve _ u _) (host_refused L o no first move x (b, s) h)).trans (Eq.symm ?_)
        exact congrArg (_ <$> ·) (if_neg h)
    · cases b
      · rfl
      refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_))
      exact (mm ..).trans (mm ..)
end

/-! ## The run at a fixed table -/
/-- The program after the first choice: a later choice gets no reply. -/
def erase (p : Prog (Q ⊕ D) (Drawn R D ρ) α) : Prog Q R α := p.via fun | .inl x => call x | .inr _ => pure none
/-- A game at a fixed table that takes a choice. -/
def hostDrawn (M : Fix I R α) (o : Q → Bool) (no : (x : Q) → R x) (mv : D → τ → M.σ → PMF (ρ × M.σ)) :
    (x : Q ⊕ D) → Option τ × M.σ → PMF (Drawn R D ρ x × Option τ × M.σ)
  | .inl x, s => if s.1.isNone ∨ o x then (M.host x s.2).map fun r => (r.1, s.1, r.2) else .pure (no x, s)
  | .inr d, s => s.1.elim (.pure (none, s)) fun t => (mv d t s.2).map fun r => (some r.1, none, r.2)
abbrev fixDrawn (M : Fix I R α) (o : Q → Bool) (no : (x : Q) → R x) (first : PMF (I × τ × M.σ)) (mv : D → τ → M.σ → PMF (ρ × M.σ)) :
    Fix I (Drawn R D ρ) α := ⟨Option τ × M.σ, first.map fun y => (y.1, some y.2.1, y.2.2), hostDrawn M o no mv, fun a s => M.fin a s.2⟩
theorem fix_drawn (Γ : Game I R α) (o no) (first : Unit → _) (move : D → τ → Γ.σ → Prog _ _ (ρ × Γ.σ)) (g) :
    Game.fix (drawn Γ o no first move) g =
      fixDrawn (Γ.fix g) o no (fixed g (raise (first ()))) fun d t s => fixed g (raise (move d t s)) := by
  unfold Game.fix Proof.Up.Fix.on fixDrawn
  congr 1
  · exact (congrArg _ (raise_map ..)).trans (fixed_map ..)
  · funext x s
    rcases x with x | d
    · simp only [drawn, hostDrawn]; split_ifs <;> first | rfl | exact (congrArg _ (raise_map ..)).trans (fixed_map ..)
    · obtain ⟨_ | t, s⟩ := s
      exacts [rfl, (congrArg _ (raise_map ..)).trans (fixed_map ..)]
def partDrawn {Γ : Game I R α} {ν : (z : Z) → PMF (V z)} (P : Part Γ ν) (o no) (first : Unit → _) (move : D → τ → Γ.σ → Prog _ _ (ρ × Γ.σ)) :
    Part (drawn Γ o no first move) ν := ⟨P.e, P.m, P.inj, P.law⟩
section
variable (M : Fix I R α) (o : Q → Bool) (no : (x : Q) → R x) (first : PMF (I × τ × M.σ)) (mv : D → τ → M.σ → PMF (ρ × M.σ))
/-- The value of a program from a state before the choice. -/
def before (p : Prog (Q ⊕ D) (Drawn R D ρ) α) (t : τ) (s : M.σ) : ℝ≥0∞ :=
  val (hostDrawn M o no mv) (fun a s => M.fin a s.2) p (some t, s)
theorem val_live (p) (s : M.σ) : val (hostDrawn M o no mv) (fun a s => M.fin a s.2) p (none, s) = val M.host M.fin (erase p) s := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans (val_ret ..).symm
  | draw q f ih => rw [val_draw, funext fun c => ih c s]; exact (val_draw ..).symm
  | ask y f ih =>
    rw [val_ask]
    rcases y with x | d
    · refine (Hyb.avg_map ..).trans ?_
      rw [funext fun r : R x × M.σ => ih r.1 r.2]
      exact (val_ask M.host M.fin x (fun r => erase (f r)) s).symm
    · exact (avg_pure ..).trans (ih ..)
theorem worth_drawn (A) : (fixDrawn M o no first mv).worth A = avg first fun y => before M o no mv (A y.1) y.2.1 y.2.2 := Hyb.avg_map ..
variable {M mv} {M' : Fix I' R α} {mv' : D → τ' → M'.σ → PMF (ρ × M'.σ)} {s : M.σ} {s' : M'.σ} {t : τ} {t' : τ'}
/-- From two states before the choice, for programs that meet P. -/
theorem before_le {c e : ℝ≥0∞} (P : Prog (Q ⊕ D) (Drawn R D ρ) α → Prop) (draw : ∀ β q f, P (.draw (β := β) q f) → ∀ b ∈ q.support, P (f b))
    (ask : ∀ y f, P (.ask y f) → ∀ r, P (f r)) (fin : ∀ a, M.fin a s = 0)
    (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ c * F' (r, s') + e) → avg (M.host x s) F ≤ c * avg (M'.host x s') F' + e)
    (moved : ∀ d (q : ρ → _), (∀ r, P (q r)) → avg (mv d t s) (fun r => val M.host M.fin (erase (q r.1)) r.2) ≤
      c * avg (mv' d t' s') (fun r => val M'.host M'.fin (erase (q r.1)) r.2) + e) (p) (hp : P p) :
    before M o no mv p t s ≤ c * before M' o no mv' p t' s' + e := by
  unfold before
  induction p with
  | ret b => rw [val_ret]; exact (fin b).trans_le zero_le
  | draw q f ih =>
    rw [val_draw, val_draw]
    refine (avg_le_avg fun b hb => ih b (draw _ _ _ hp b hb)).trans_eq ?_
    rw [Hyb.avg_add, Hyb.avg_const]
    exact congrArg (· + e) ((tsum_congr fun _ => mul_left_comm ..).trans ENNReal.tsum_mul_left)
  | ask y f ih =>
    rw [val_ask, val_ask]
    rcases y with x | d
    · by_cases hx : o x
      · refine (congrArg (avg · _) (if_pos (.inr hx))).trans_le (le_of_le_of_eq ?_ (congrArg (fun u => c * avg u _ + e) (if_pos (.inr hx)).symm))
        rw [Hyb.avg_map, Hyb.avg_map]
        exact ora x _ _ hx fun r => ih r (ask _ _ hp _)
      · refine (congrArg (avg · _) (if_neg (by simpa using hx))).trans_le (le_of_le_of_eq ?_
          (congrArg (fun u => c * avg u _ + e) (if_neg (by simpa using hx)).symm))
        rw [avg_pure, avg_pure]; exact ih _ (ask _ _ hp _)
    · refine (Hyb.avg_map ..).trans_le (le_of_le_of_eq ?_ (congrArg (c * · + e) (Hyb.avg_map ..).symm))
      simp only [val_live]
      exact moved d (fun r => f (some r)) fun r => ask _ _ hp _
theorem before_all (fin : ∀ a, M.fin a s = 0) (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ F' (r, s')) → avg (M.host x s) F ≤ avg (M'.host x s') F')
    (moved : ∀ d (q : ρ → Prog Q R α), avg (mv d t s) (fun r => val M.host M.fin (q r.1) r.2) ≤
      avg (mv' d t' s') fun r => val M'.host M'.fin (q r.1) r.2) (p) : before M o no mv p t s ≤ before M' o no mv' p t' s' := by
  simpa using before_le o no (c := 1) (e := 0) (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) fin
    (fun x F F' h u => by simpa using ora x F F' h fun r => by simpa using u r) (fun d q _ => by simpa using moved d fun r => erase (q r)) p trivial
theorem before_le_one (h : ∀ a s, M.fin a s ≤ 1) (p) : before M o no mv p t s ≤ 1 := Hyb.val_le_one _ _ (fun _ _ => h ..) _ _
end

/-! ## Counts -/
section
variable {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool} {no : (x : Q) → R x} {k : ℕ → ℕ} {n w m : ℕ}
section
variable {first : I₀ → Prog (Q' ⊕ L.Z) (Two R' L.V) (I × τ × L.σ)} {move : D → τ → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (ρ × L.σ)}
  {c : Q' ⊕ L.Z → Bool}
theorem profile_drawn (h : L.Profile o o' k) : (drawn L o no first move).Profile (onBelow o) o' k := by
  rintro (x | d) s hx
  swap; · cases hx
  obtain ⟨f, e, u⟩ := h x s.2 hx
  exact ⟨f, (host_live L o no first move x s (.inr hx)).trans ((congrArg _ e).trans (mm ..)), u⟩
theorem steps_drawn {Inv : L.σ → Prop} (h : L.Steps o c Inv w) (start : ∀ i, Law.Spends c (first i) w fun y _ => Inv y.2.2)
    (moved : ∀ d t s, Inv s → Law.Spends c (move d t s) w fun y _ => Inv y.2) :
    (drawn L o no first move).Steps (onBelow o) c (fun s => Inv s.2) w := by
  refine ⟨fun i => Law.spends_map.2 (start i), fun x s hx i => ?_, fun a s i => h.last a s.2 i⟩
  rcases x with x | d
  · simp only [drawn]; split_ifs; exacts [Law.spends_map.2 (h.host x s.2 hx i), i]
  · obtain ⟨_ | t, s⟩ := s; exacts [i, Law.spends_map.2 (moved d t s i)]
theorem pays_drawn {u : Q → ℕ} {u' : Q' → ℕ} {e a a' b : ℕ} (h : Pays L u' e u a b) (start : ∀ i, Whole.Costs (sided u' e) (first i) a')
    (moved : ∀ d t s, Whole.Costs (sided u' e) (move d t s) m) : Pays (drawn L o no first move) u' e (Sum.elim u fun _ => m) a' b := by
  refine ⟨fun i => Whole.costs_map (start i), fun x s => ?_, fun a s => h.last ..⟩
  rcases x with x | d
  · simp only [drawn]; split_ifs; exacts [Whole.costs_map (h.host ..), trivial]
  · obtain ⟨_ | t, s⟩ := s; exacts [trivial, Whole.costs_map (moved ..)]
end
/-- A layer that draws at the choice with no call, and whose first step is that of L. -/
theorem counts_drawn {f : I × L.σ → I × τ × L.σ} {move : D → τ → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (ρ × L.σ)}
    (h : Up.Counts L o o' k w m) (none : ∀ c d t s, Law.Calls c (move d t s) 0) :
    Up.Counts (drawn L o no (fun i => f <$> L.first i) move) (onBelow o) o' k w m :=
  ⟨h.some.elim fun s => ⟨(Option.none, s)⟩, profile_drawn h.profile,
    steps_drawn h.calls (fun i => Law.spends_map.2 (h.calls.first i)) fun _ _ _ _ => Law.calls_iff.1 (Law.calls_mono (none ..) (Nat.zero_le _)),
    steps_drawn h.sends (fun i => Law.spends_map.2 (h.sends.first i)) fun _ _ _ _ => Law.calls_iff.1 (Law.calls_mono (none ..) (Nat.zero_le _))⟩
section
variable {p : Prog (Q' ⊕ Z) (Two R' V) β}
theorem weigh_widen {j : ℕ} (h : Weigh o' j p n) : Weigh (onBelow o') j (p.via (widen (D := D) (ρ' := ρ))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask y f ih => rcases y with x | z; exacts [⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem spends_widen {c : Q' → Bool} {c' : D → Bool} {e : Z → Bool} {P} (h : Law.Spends (Sum.elim c e) p n P) :
    Law.Spends (Sum.elim (Sum.elim c c') e) (p.via (widen (ρ' := ρ))) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem costs_widen {u : Q' → ℕ} {u' : D → ℕ} {e : ℕ} (h : Whole.Costs (sided u e) p n) :
    Whole.Costs (sided (Sum.elim u u') e) (p.via (widen (ρ' := ρ))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_widen {P : β → Prop} (h : Leaves P p) : Leaves P (p.via (widen (D := D) (ρ' := ρ))) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => rcases y with x | z <;> exact fun r => ih r (h r)
end
variable [Nonempty ρ'] {shown : I → I} {up : ρ' → ρ} {store : ρ' → L.σ → L.σ}
theorem profile_relayed (h : L.Profile o o' k) : (relayed (D := D) L o no shown up store).Profile (onBelow o) (onBelow o') k :=
  profile_drawn fun x s hx => let ⟨f, e, u⟩ := h x s hx
    ⟨f.via widen, (congrArg (Prog.via widen) e).trans (Common.via_map ..), fun j => weigh_widen (u j)⟩
theorem steps_relayed {c : Q' → Bool} {e : L.Z → Bool} {b : Bool} (h : L.Steps o (Sum.elim c e) (fun _ => True) w) (room : b.toNat ≤ w) :
    (relayed (D := D) L o no shown up store).Steps (onBelow o) (Sum.elim (Sum.elim c fun _ => b) e) (fun _ => True) w :=
  steps_drawn (Inv := fun _ => True) ⟨fun i => spends_widen (h.first i), fun x s hx i => spends_widen (h.host x s hx i),
    fun a s i => Law.calls_iff.2 (spends_widen (Law.calls_iff.1 (h.last a s i)))⟩ (fun i => Law.spends_map.2 (spends_widen (h.first i)))
    fun _ _ _ _ => Law.spends_map.2 ⟨room, fun _ => trivial⟩
theorem counts_relayed (h : Up.Counts L o o' k w m) (room : 1 ≤ m) :
    Up.Counts (relayed (D := D) L o no shown up store) (onBelow o) (onBelow o') k w m := by
  refine ⟨h.some.elim fun s => ⟨(none, s)⟩, profile_relayed h.profile, steps_relayed (b := false) h.calls w.zero_le, ?_⟩
  rw [Tamper.not_below]; exact steps_relayed (b := true) h.sends room
theorem tallied_relayed {s : ℕ} (h : Tallied L o o' k w m s) (room : 1 ≤ m) :
    Tallied (relayed (D := D) L o no shown up store) (onBelow o) (onBelow o') k w m s := by
  refine ⟨profile_relayed h.1, steps_relayed (b := false) h.2.1 w.zero_le, ?_, ?_⟩
  · rw [Tamper.not_below]; exact steps_relayed (b := true) h.2.2.1 room
  · have := steps_relayed (D := D) (no := no) (shown := shown) (up := up) (store := store) (b := false) h.2.2.2 s.zero_le
    rwa [show (Sum.elim (fun _ => false) fun _ => false : Q' ⊕ D → Bool) = fun _ => false from funext fun y => by cases y <;> rfl] at this
theorem leaves_relayed {P : α → Prop} {P' : α' → Prop} (h : ∀ a s, P a → Leaves P' (L.last a s)) {A} (v : ∀ i, Leaves P (A i)) (i) :
    Leaves P' ((relayed (D := D) L o no shown up store).run A i) := Key.leaves_run _ v (fun a (s : Option Unit × L.σ) w => leaves_widen (h a s.2 w)) i
end
end Graupel.IdealKeygen
