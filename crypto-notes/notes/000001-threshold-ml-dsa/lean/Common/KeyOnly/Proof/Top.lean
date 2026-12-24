import Common.KeyOnly.Proof.Count
import Common.KeyOnly.Proof.Unguarded
import Common.Hops.Proof.BoxRedraw
import Common.Hops.Proof.BoxEnd
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.PassOwn
import Common.Hops.Proof.LawVal
import Common.Hops.Proof.LawPlay
import Common.Hops.Proof.LawVia
/-! # The steps that read the adversary's gains, and the theorems -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {α β σ S : Type} {F : Signer} (C : Caps) (A : Forger F)

theorem lazy_same {p : P Bool} {p' : P Prop} (h : ∀ g, fixed (V := fun _ => Out) g p true = fixed (V := fun _ => Out) g p' True) :
    (lazy (fun _ => unif Out) p (fun _ => none) true).toReal = Pr p' := by
  let _ : MeasurableSpace Out := ⊤
  have : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have e (q : PMF Bool) : avg q (fun b => if b = true then 1 else 0) = q true := by
    rw [← mean_ind_eq q true]; exact mean_congr _ fun b _ => by cases b <;> simp [ind]
  rw [Pr, Ladder.law_eq_lazy, ← e, ← Whole.avg_true, lazy_eq_integral, lazy_eq_integral]
  simp only [e, Whole.avg_true, h]
theorem fixed_lawWith {Q : Type} {R : Q → Type} (g : Bytes → Out) (h : (x : Q) → σ → P (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed (V := fun _ => Out) g (p.serve h s) = lawWith (fun x s => fixed (V := fun _ => Out) g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => rw [Prog.serve, ← bind_eq, fixed_bind, lawWith]; simp only [ih]
def boxHost (new : Bool) : (x : Redraw.Call Bytes S) → ℕ × Table → P (Redraw.Call.Reply Out x × ℕ × Table)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < C.Q ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal C.ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Out)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem law_aside (g : Bytes → Out) (new : Bool) (ν T) (p : Prog (Below S) (Below.Ans S) α) (s) :
    lawWith (fun x s => fixed (V := fun _ => Out) g (boxHost C new x s)) (Prod.fst <$> p.serve (keeps ν) T) s =
      lawWith (redraw C g new) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | e
    · refine congrArg₂ PMF.bind ?_ (funext fun r => ih r.1 r.2)
      rcases x with x | p
      · exact (fixed_map ..).trans ((congrArg _ (fixed_read g s.2 x)).trans (PMF.pure_map ..))
      · show fixed g (boxHost C new (.set p) s) = _
        rw [boxHost, redraw]; split_ifs <;> rfl
    · exact e.elim
/-- A layer with no private oracle over the game on redrawn points. -/
def bare (first : Prog (Below S) (Below.Ans S) (Unit × σ))
    (host : (x : Bytes ⊕ F.Call) → σ → Prog (Below S) (Below.Ans S) (Two (fun _ => Out) F.Reply x × σ))
    (last : Bytes × Sig → σ → Prog (Below S) (Below.Ans S) Bool) : Layer Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig)
    Unit (Redraw.Call.Reply (X := Bytes) (S := List High × S) Out) Bool := ⟨σ, Empty, Nothing, fun e => e.elim, fun _ => first, host, last⟩
theorem chance_bare (new : Bool) (first : Prog (Below S) (Below.Ans S) (Unit × σ)) (host last) {p : P Prop}
    (h : ∀ g, chanceAt C A g new first host last = fixed (V := fun _ => Out) g p True) :
    (Redraw.game Out new C.Q C.ε).chance ((bare first host last).run fun _ => A) = Pr p := by
  have e : Redraw.game (X := Bytes) (S := List High × S) Out new C.Q C.ε = Game.on (fun _ => unif Out)
      (pure ((), 0, fun _ => none)) (boxHost C new) fun b _ => pure (b && decide True) := by
    unfold Redraw.game Hop.box; congr 1
    · funext x s; cases x <;> rfl
    · funext b s; simp
  rw [e, (Hop.fixes ..).2.1]
  refine lazy_same fun g => Eq.trans ?_ (h g)
  rw [play, pure_bind, fixed_bind, fixed_lawWith, Layer.run, aside]
  refine (congrArg (fun q => PMF.bind q _ true) (law_aside C g new _ _ _ _)).trans ?_
  exact mean_congr _ fun r _ => by rcases r with ⟨_ | _, _⟩ <;> simp [fixed_pure, ind]
theorem near_bare {first : Prog (Below S) (Below.Ans S) (Unit × σ)} {host last} {p : Bool → P Prop} (new : Bool)
    (h : ∀ b g, chanceAt C A g b first host last = fixed (V := fun _ => Out) g (p b) True) (some : Nonempty σ) {w N : ℕ} {v : Gains}
    (profile : (bare first host last).Profile (hashes F) asks fun k => k)
    (steps : (bare first host last).Steps (hashes F) (onBelow asks) (fun _ => True) w) (hε : 0 ≤ C.ε)
    (sends : Sends Sum.isLeft (fun _ : Unit => A) N) (bounds : v.Bounds Sum.isLeft fun _ : Unit => A) :
    Near (Pr (p new)) (Pr (p (!new))) (v.freshX 1 (w * (N + 2)) C.Q C.ε) (v.freshE 1 (w * (N + 2)) C.Q C.ε) := by
  have b := (Hop.Pass.passes _ _ _ _ _ _ _ _ _ _ _ _ profile).1 some _ v _
    ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ N sends).1 _ _ steps) bounds
  have := Hop.Rule.redraws Hop.fixes _ _ Out ((bare first host last).run fun _ => A) (v.under (fun k => k) (w * (N + 2)))
    C.Q C.ε new hε (by convert b using 1; funext x; cases x <;> rfl)
  rw [chance_bare C A _ _ _ _ (h new), chance_bare C A _ _ _ _ (h (!new))] at this
  simpa only [Gains.under, zero_add, one_mul] using this

/-! ## Collisions -/
section Clash
variable (χ : PMF Pair) (s₀ : σ) (h : Public → (x : Bytes ⊕ F.Call) → σ → P (Two (fun _ => Out) F.Reply x × σ))
  (log : σ → List Bytes)
def clashOf : P Prop := do
  let k ← sample (ideal χ); let o ← call k.pub.pk.encode
  let r ← A.serve (h k.pub) s₀
  let l ← seen (points k.pub.pk (take 64 o) (r.1.1 :: log r.2))
  pure (∃ a ∈ l, ∃ b ∈ l, take 64 a.2 = take 64 b.2 ∧ a.1 ≠ b.1)
def carry (x : Bytes ⊕ F.Call) (s : Public × Out × σ) : P (Two (fun _ => Out) F.Reply x × Public × Out × σ) :=
  (fun r => (r.1, s.1, s.2.1, r.2)) <$> h s.1 x s.2.2
def opening : P (Unit × Public × Out × σ) := do
  let k ← sample (ideal χ); let o ← call k.pub.pk.encode; pure ((), k.pub, o, s₀)
def watched : Game Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) :=
  .on (fun _ => unif Out) (opening χ s₀) (carry h) fun _ _ => pure true
theorem fixed_carry (g : Bytes → Out) (p : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) (k o s) :
    fixed (V := fun _ => Out) g (p.serve (carry h) (k, o, s)) =
      (fixed (V := fun _ => Out) g (p.serve (h k) s)).map fun r => (r.1, k, o, r.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × σ => (r.1, k, o, r.2)) (a, s)).symm
  | draw p f ih => simp only [Prog.serve, fixed, PMF.map_bind, ih]
  | ask x f ih =>
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, fixed_bind, fixed_bind, carry, fixed_map, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem fixed_reads (g : Bytes → Out) (l : List Bytes) :
    fixed (V := fun _ => Out) g (reads l) = .pure (l.map fun z => ⟨z, g z⟩) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [reads, fixed, fixed_map, ih, PMF.pure_map]; rfl
theorem calls_reads (l : List Bytes) : (reads (V := fun _ => Out) l).Calls (fun _ => true) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ => ih.map⟩
theorem calls_of_spends {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n P} (h : Law.Spends c p n P) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem clash_le (tab : σ → Table) (left : ∀ k x s, h k (.inl x) s = (·, s) <$> read (tab s) x) {j N : ℕ} (start : log s₀ = [])
    (right : ∀ k x s n, Law.Spends (fun _ => true) (h k (.inr x) s) (j + (log s).length + n) fun r m => (log r.2).length + n ≤ m)
    {v : Gains} (sends : Sends Sum.isLeft (fun _ : Unit => A) N) (bounds : v.Bounds Sum.isLeft fun _ : Unit => A) :
    Pr (clashOf A χ s₀ h log) ≤ v.collide 1 (N * j + 3) (1 / 2 ^ 512) := by
  let pts (a : Bytes × Sig) (s : Public × Out × σ) := points s.1.pk (take 64 s.2.1) (a.1 :: log s.2.2)
  let mark (_ : Bytes) (y : Out) := take 64 y
  let last (a : Bytes × Sig) (s : Public × Out × σ) : P Bool :=
    (fun l => @decide (¬ Apart mark l) (propDecidable _)) <$> reads ((pts a s).filter fun _ => true)
  have el (a s) : ((watched χ s₀ h).ending (fun _ => true) pts fun _ l => ¬ Apart mark l).last a s = lower (last a s) :=
    (Hop.via_map (fun z => call (R := Two Nothing fun _ : Bytes => Out) (Sum.inr z)) (reads _) _).symm
  have e : (watched χ s₀ h).ending (fun _ => true) pts (fun _ l => ¬ Apart mark l) =
      Game.on (fun _ => unif Out) (opening χ s₀) (carry h) last :=
    congrArg (fun l => ({ watched χ s₀ h with last := l } : Game Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig)))
      (funext₂ el)
  have own : ((watched χ s₀ h).ending (fun _ => true) pts fun _ l => ¬ Apart mark l).Own (hashes F) (onSide fun _ => true)
      (fun _ => A) (N * j + 3) := by
    refine (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ N sends).2.1 (fun (s : Public × Out × σ) m => m * j + (log s.2.2).length + 2) _ ⟨fun _ => ?_, ?_, ?_⟩
    · exact spends_lower fun k _ => ⟨by show 1 ≤ _; omega, fun o => by show N * j + (log s₀).length + 2 ≤ _ - 1; rw [start]; simp⟩
    · rintro (x | x) s m hx
      · exact absurd rfl hx
      · exact spends_lower (spends_bind (spends_mono (right s.1 x s.2.2 (m * j + 2)) (le_of_eq (by ring)) fun r a b le y => by
          show m * j + (log r.2).length + 2 ≤ b; omega))
    · intro a s m
      refine el a s ▸ calls_of_spends (spends_lower (spends_true ((calls_reads _).map.mono ((List.length_filter_le ..).trans ?_))))
      simp only [pts, points, List.length_cons, List.length_map]; omega
  have := (((Hop.Rule.collides Hop.plays Hop.fixes Hop.splits _ _ _ _ (watched χ s₀ h) (hashes F) (fun _ => true)
    fun _ => A).2 v 1 (N * j + 3) ?_ bounds).1 _ mark (1 / 2 ^ 512) (by positivity) ?_).2 pts
  · refine le_trans (le_of_eq ?_) (this own).1
    refine Eq.trans ?_ (congrArg (Game.chance · fun _ => A) e).symm
    rw [(Hop.fixes ..).2.1]
    refine (lazy_same fun g => ?_).symm
    simp only [play, opening, clashOf, last, bind_assoc, pure_bind, fixed_bind, fixed_sample, fixed_call, PMF.pure_bind,
      fixed_carry, PMF.bind_map, fixed_map, fixed_reads, fixed_seen, PMF.pure_map, fixed_pure, List.filter_true, comp_def, PMF.bind_bind]
    refine mean_congr (ideal χ) fun k _ => mean_congr (fixed (V := fun _ => Out) g (A.serve (h k.pub) s₀)) fun r _ => ?_
    rw [pure_true, ← mean_ind_eq, mean_pure]
    refine ind_congr ?_
    simp only [decide_eq_true_iff, Apart, List.forall_mem_map, List.mem_map, exists_exists_and_eq_and, pts, mark]
    push Not
    simp only [exists_exists_and_eq_and]
  · rintro (x | x) s hx
    · refine ⟨lower (read (tab s.2.2) x), ?_, fun k => ?_⟩
      · show lower (carry h (.inl x) s) = _
        unfold carry; rw [left]; unfold read; cases tab s.2.2 x <;> rfl
      · unfold read; cases tab s.2.2 x with
        | none => exact ⟨le_rfl, fun _ => trivial⟩
        | some o => trivial
    · cases hx
  · intro z z' y' _ _ _
    refine (mean_ind _ _).ge.trans ((mean_take_set 64 (by norm_num) {take 64 y'} 1 (by simp)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; norm_num
end Clash

theorem near_mono {a b b' x e : ℝ} (h : Near a b x e) (le : b ≤ b') : Near a b' x e :=
  le_trans h (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) x)
theorem some_key : Nonempty Key := ⟨(fun _ => 0, fun _ _ _ => 0), 0, 0⟩
theorem ordinary : Ordinary := by
  intro F C χ good l κ y A v N w ok close hκ ratio hε light sends bounds hy bound
  refine near_mono (near_bare C A (p := fun b => if b then written F C A else game F C A) false (fun b g => ?_)
    (some_key.map (·, F.start, [])) (profile_relaying C (toRedraw F C).last) (steps_relaying C light.step _ fun a s =>
      (Prog.Calls.accepts calls_look ..).map.mono (by omega)) hε sends bounds) (swap A ok close hκ ratio hy ?_)
  · cases b
    · exact played_false ..
    · exact played_true ..
  · have := clash_le A χ (F.simStart, [], fun _ => none) (simHost F) (·.2.1) (·.2.2) (fun _ _ _ => rfl) rfl (spends_simHost light.sim) sends bounds
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right this _) _) hκ) bound
/-- The chance of a win at an unwritten point, beside the simulator on fresh values. -/
theorem net_le {X : Sparing F} {χ : PMF Pair} {fine : Key → Prop} {v : Gains} {N w : ℕ} (hε : 0 ≤ C.ε)
    (step' : ∀ k x s, (X.step k x s).Calls (fun _ => true) w) (fix : ∀ s o, (X.fix s o).Calls (fun _ => true) w)
    (fit : ∀ k x s, fine k → Only C.Fit (X.step k.pub x s)) (sends : Sends Sum.isLeft (fun _ : Unit => A) N)
    (bounds : v.Bounds Sum.isLeft fun _ : Unit => A) : Pr (unarmed X χ A (netHost C X)) ≤
    (√(World.rom.nma true χ 55 (toNmaStrict C X A) + ((ideal χ).toOuterMeasure {k | ¬ fine k}).toReal +
      v.collide 1 (N * (w * (C.m + w + 3)) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 +
      v.freshE 1 (((C.m + w + 2) * w + 7) * (N + 2)) C.Q C.ε) + v.freshX 1 (((C.m + w + 2) * w + 7) * (N + 2)) C.Q C.ε) ^ 2 := by
  have near := near_bare C A (p := fun b => unarmed X χ A (if b then netHost C X else sparseHostG C X)) true
    (fun b g => by cases b; exacts [spare_false .., spare_true ..]) (some_key.map fun k => (k.pub, X.start, [], [], fun _ => none))
    (profile_spare C X χ) (steps_spare C X χ step' fix) hε sends bounds
  have clash := clash_le A χ (X.start, [], [], fun _ => none) (sparseHostG C X) (·.2.1) (·.2.2.2) (fun _ _ _ => rfl) rfl
    (spends_sparseHost C X step' fix) sends bounds
  have := near_mono near ((lean_le C X χ A).trans (add_le_add_left (add_le_add (nma_unguard X χ fit A) clash) _))
  rw [← Real.sq_sqrt (show 0 ≤ Pr (unarmed X χ A (netHost C X)) from ENNReal.toReal_nonneg)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
theorem released : Released := by
  intro F C X excused χ good fine l κ y A v N w ok close hκ ratio hε step step' fix fit sends bounds hy n n' bound
  refine near_mono (near_bare C A (p := fun b => if b then strictWritten C excused A else strict F C excused A) false
    (fun b g => ?_) (some_key.map (·, F.start, [])) (profile_relaying C (lastStrict excused)) (steps_relaying C step _ fun a s =>
      (Prog.Calls.recompute calls_look ..).bind fun _ => (Prog.Calls.accepts calls_look ..).map) hε sends bounds)
    (swapStrict A ok close hκ ratio hy (le_trans (mul_le_mul_of_nonneg_left (net_le C A hε step' fix fit sends bounds) hκ) bound))
  cases b
  · exact strict_false ..
  · exact strict_true ..
end Common.KeyOnly
