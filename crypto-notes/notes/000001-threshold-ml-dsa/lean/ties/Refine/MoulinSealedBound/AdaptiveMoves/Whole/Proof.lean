import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Statement
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Bounds
/-! # The code that forms the state again changes nothing in the game, and its calls are counted -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves.Whole
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes)
open Refine.Moulin (Tables Rest upper Point)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk Spread)
open scoped ENNReal
open MeasureTheory
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {ρ : Rest} {redo : Redo G} {c M : ℕ}

/-! ## Counts -/
/-- The calls that the code may still make. -/
def owed (c : ℕ) (s : (Party G → List (Given G)) × ℕ) : ℕ := c * (∑ i, (s.1 i).length + s.2)
theorem plain_asked {p : Prog Point Point.Ans β} {n} (h : Law.Plain (fun _ => true) p n) (o : Call G → Bool) :
    Law.Calls o (p.via asked) n ∧ ((∀ z, o (.ora z) = false) → (∀ f, o (.fn f) = false) → Law.Calls o (p.via asked) 0) := by
  induction p generalizing n with
  | ret a => exact ⟨trivial, fun _ _ => trivial⟩
  | draw q k ih => exact h.elim
  | ask z k ih =>
    have one (x) : (o x).toNat ≤ 1 := Bool.toNat_le _
    have n₁ : 1 ≤ n := h.2.1
    rcases z with z | z
    · exact ⟨⟨(one _).trans n₁, fun r => Law.calls_mono (ih r (h.2.2 r)).1 (by have := one (.ora z); omega)⟩, fun u v => ⟨by rw [u]; rfl, fun r => by rw [u]; exact (ih r (h.2.2 r)).2 u v⟩⟩
    · exact ⟨⟨(one _).trans n₁, fun r => Law.calls_mono (ih r (h.2.2 r)).1 (by have := one (.fn z); omega)⟩, fun u v => ⟨by rw [v]; rfl, fun r => by rw [v]; exact (ih r (h.2.2 r)).2 u v⟩⟩
theorem sum_update (s : Party G → List (Given G)) (i l) : ∑ j, (update s i l j).length + (s i).length = ∑ j, (s j).length + l.length := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => (s j).length) (mem_univ i), update_self,
    sum_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_erase m)]]
  omega
/-- A call costs its own count and a part of what is owed. -/
theorem host_spends (h : ∀ i s l, Law.Plain (fun _ => true) (redo i s l) (c * l.length)) (x : Call G) (s : (Party G → List (Given G)) × ℕ) (n) {P : Reply x × (Party G → List (Given G)) × ℕ → ℕ → Prop} (u : x.isOra.toNat ≤ n)
    (v : ∀ r m, n - x.isOra.toNat + owed c r.2 ≤ m → P r m) : Law.Spends Call.isOra ((replay redo M α).host x s) (n + owed c s) P := by
  cases x with
  | ora | fn | spare => exact ⟨u.trans (Nat.le_add_right ..), fun r => v _ _ (Nat.sub_add_comm u).ge⟩
  | key => exact ⟨Nat.zero_le _, fun r => v _ _ le_rfl⟩
  | step i run x =>
    refine ⟨Nat.zero_le _, fun r => v _ _ (Nat.add_le_add_left ?_ _)⟩
    show owed c (if r.isSome ∧ s.2 ≠ 0 then (update s.1 i (x :: s.1 i), s.2 - 1) else s) ≤ owed c s
    by_cases e : r.isSome ∧ s.2 ≠ 0
    · have := sum_update s.1 i (x :: s.1 i)
      rw [if_pos e]
      exact Nat.mul_le_mul_left _ (by rw [List.length_cons] at this; have := e.2; dsimp only; omega)
    · rw [if_neg e]
  | fall i =>
    refine ⟨Nat.zero_le _, fun r => ?_⟩
    rcases r with _ | m
    · exact v _ _ le_rfl
    have e : owed c s = owed c (update s.1 i [], s.2) + c * (s.1 i).length := by
      have := sum_update s.1 i []
      unfold owed; rw [← mul_add]; exact congrArg _ (by rw [List.length_nil] at this; dsimp only; omega)
    have b {γ δ : Type} (p : Prog (Call G) Call.Reply γ) (f : γ → δ) (k) (Q : δ → ℕ → Prop) (w : Law.Spends Call.isOra p k fun a m => Q (f a) m) : Law.Spends Call.isOra (f <$> p) k Q := by
      induction p generalizing k with
      | ret a => exact w
      | draw q g ih => exact fun y hy => ih y _ (w y hy)
      | ask z g ih => exact ⟨w.1, fun y => ih y _ (w.2 y)⟩
    exact b _ _ _ _ (Law.spends_of_calls (plain_asked (h ..) _).1 (by show _ ≤ n + owed c s; omega) fun a m l => v _ _ (by
      have l : n + owed c s - c * (s.1 i).length ≤ m := l
      show n + owed c (update s.1 i [], s.2) ≤ m; omega))
theorem serve_calls (h : ∀ i s l, Law.Plain (fun _ => true) (redo i s l) (c * l.length)) (p : Prog (Call G) Reply α) : ∀ n s, Law.Calls Call.isOra p n →
    Law.Calls Call.isOra (p.serve (replay redo M α).host s >>= fun r => (replay redo M α).last r.1 r.2) (n + owed c s) := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n s u b m => ih b n s (u b m)
  | ask x k ih =>
    intro n s u
    show Law.Calls _ ((((replay redo M α).host x s).bind _).bind _) _
    rw [Law.bind_assoc]
    exact Law.calls_bind.2 (host_spends h x s n u.1 fun r m l => Law.calls_mono (ih r.1 _ r.2 (u.2 r.1)) l)
theorem serve_others (h : ∀ i s l, Law.Plain (fun _ => true) (redo i s l) (c * l.length)) (o : Call G → Bool) (h₁ : ∀ z, o (.ora z) = false) (h₂ : ∀ f, o (.fn f) = false)
    (p : Prog (Call G) Reply α) : ∀ n s, Law.Calls o p n → Law.Calls o (p.serve (replay redo M α).host s >>= fun r => (replay redo M α).last r.1 r.2) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n s u b m => ih b n s (u b m)
  | ask x k ih =>
    intro n s u
    show Law.Calls _ ((((replay redo M α).host x s).bind _).bind _) _
    rw [Law.bind_assoc]
    cases x with
    | fall i =>
      refine ⟨u.1, fun r => ?_⟩
      rcases r with _ | m
      · exact ih _ _ _ (u.2 _)
      · exact Law.calls_bind.2 (Law.spends_of_calls (Law.calls_map.2 ((plain_asked (h ..) o).2 h₁ h₂)) (Nat.zero_le _) fun r m l => Law.calls_mono (ih r.1 _ r.2 (u.2 r.1)) l)
    | _ => exact ⟨u.1, fun r => ih _ _ _ (u.2 _)⟩
theorem owed_first : owed c ((fun _ => [], M) : (Party G → List (Given G)) × ℕ) = c * M := by simp [owed]
theorem replayed_paced (h : ∀ i s l, Law.Plain (fun _ => true) (redo i s l) (c * l.length)) {A : Adversary G α} {r} (u : Paced A M r) : AdaptiveMoves.Paced (replayed redo M A) M r :=
  ⟨fun _ => serve_others h _ (fun _ => rfl) (fun _ => rfl) _ _ _ (u.1 ()), fun i => serve_others h _ (fun _ => rfl) (fun _ => rfl) _ _ _ (u.2 i)⟩

/-! ## The two games -/
variable {d : Refine.Moulin.Drawn} {e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x}
theorem memory_first (still : StillPart) (X : Tables) (i) (s : Store G) (l) : ∃ m, fixed e (memory T X i s l) = .pure m ∧ m.1.1 = s.1 ∧ m.1.2.seed = s.2.seed ∧ m.1.2.pk = s.2.pk := by
  induction l with
  | nil => exact ⟨_, rfl, rfl, rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨m, a, b, u, v⟩ := ih
    obtain ⟨-, b', u', v', -⟩ := still G T X.K (spared X e) i (upBidden x) m
    exact ⟨_, memory_cons still a x, b'.trans b, u'.trans u, v'.trans v⟩
theorem serve_asked {p : Prog Point Point.Ans β} {n} (h : Law.Plain (fun _ => true) p n) (w) :
    fixed e ((p.via asked).serve (World.move T (tablesOf K ρ d)) w) = (fixed d p).map (·, w) := by
  induction p generalizing n with
  | ret a => exact (PMF.pure_map (·, w) a).symm
  | draw q k ih => exact h.elim
  | ask z k ih => rcases z with z | z <;> exact ih _ (h.2.2 _)
/-- The world after a call that returns. -/
def stepped (w : World K G) (i : Party G) (run : ℕ) (x : Given G) (y : Said G × Bench G) : World K G :=
  { w with log := w.log.add (.step i run ((upBidden x).map id fun _ => .copy 0 0) y.1 []), bench := update w.bench i y.2, taken := update w.taken i (x :: w.taken i) }
theorem step_cases (T : Site) (X : Tables) (i run x) (w : World X.K G) : ∃ z, World.move T X (.step i run x) w = pure z ∧
    ((∃ b, z = (none, { w with broke := b })) ∨ ∃ y, Short x ∧ coded T X i (w.store i) (w.bench i) x = some y ∧ z = (some y.1, stepped w i run x y)) := by
  refine ⟨_, rfl, ?_⟩
  split_ifs with g
  swap; · exact .inl ⟨_, rfl⟩
  rcases coded T X i (w.store i) (w.bench i) x with _ | y
  exacts [.inl ⟨_, rfl⟩, .inr ⟨y, g.1, rfl, rfl⟩]
/-- The code holds the calls of each machine that stands, and the state of its code is their value. -/
structure Knows (seeds : Party G → Dig) (w : World K G) (s : (Party G → List (Given G)) × ℕ) : Prop where
  (first : ∀ i, ∃ spare hedge, w.store i = ((spare, hedge), { seed := seeds i, pk := publicKeys (gear K G) seeds }))
  (short : ∀ i, ∀ x ∈ w.taken i, Short x) (again : ∀ i, again T (tablesOf K ρ d) i (w.store i) (w.taken i) = some (w.bench i))
  (held : ∀ i, ¬ w.log.Corrupt i → s.1 i = w.taken i)
theorem same_run (still : StillPart) (h : Replays T K ρ redo c) {seeds} (p : Prog (Call G) Reply α) : ∀ (w : World K G) s, Knows (T := T) (ρ := ρ) (d := d) seeds w s → Law.Calls (!Call.isOra ·) p s.2 →
    fixed e (p.serve (move T (tablesOf K ρ d)) w) =
      fixed e ((p.serve (replay redo M α).host s >>= fun r => (replay redo M α).last r.1 r.2).serve (World.move T (tablesOf K ρ d)) w) := by
  induction p with
  | ret a => exact fun _ _ _ _ => rfl
  | draw q k ih =>
    intro w s u v
    show q.bind _ = q.bind _
    exact PMF.ext fun y => tsum_congr fun b => by
      by_cases m : q b = 0
      · rw [m, zero_mul, zero_mul]
      · exact congrArg (fun z : PMF _ => q b * z y) (ih b w s u (v b m))
  | ask x k ih =>
    intro w s u v
    have left : fixed e ((Prog.ask x k).serve (move T (tablesOf K ρ d)) w) = (fixed e (move T (tablesOf K ρ d) x w)).bind fun r => fixed e ((k r.1).serve (move T (tablesOf K ρ d)) r.2) :=
      Hop.fixed_bind ..
    rw [left]
    cases x with
    | ora | fn | spare | key => exact (PMF.pure_bind ..).trans (ih _ w s u (Law.calls_mono (v.2 _) (Nat.sub_le ..)))
    | step i run x =>
      refine Eq.trans ?_ (Hop.fixed_bind e (World.move T (tablesOf K ρ d) (.step i run x) w) _).symm
      have n₁ : s.2 ≠ 0 := Nat.one_le_iff_ne_zero.1 v.1
      obtain ⟨z, ez, hz⟩ := step_cases T (tablesOf K ρ d) i run x w
      show (fixed e (World.move T (tablesOf K ρ d) (.step i run x) w)).bind _ = _
      rw [ez]
      refine (PMF.pure_bind ..).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
      obtain ⟨b, rfl⟩ | ⟨y, g, q, rfl⟩ := hz
      · exact ih none { w with broke := b } s ⟨u.first, u.short, u.again, u.held⟩ (Law.calls_mono (v.2 _) (Nat.sub_le ..))
      refine (ih (some y.1) (stepped w i run x y) (update s.1 i (x :: s.1 i), s.2 - 1) ⟨u.first, fun j => ?_, fun j => ?_, fun j n => ?_⟩ (v.2 _)).trans ?_
      · by_cases a : j = i
        · subst a; simp only [stepped, update_self]; exact List.forall_mem_cons.2 ⟨g, u.short j⟩
        · simp only [stepped, update_of_ne a]; exact u.short j
      · by_cases a : j = i
        · subst a; simp only [stepped, update_self, Whole.again, u.again, Option.bind_some, q, Option.map_some]
        · simp only [stepped, update_of_ne a]; exact u.again j
      · have := u.held j fun m => n (List.mem_cons_of_mem _ m)
        by_cases a : j = i
        · subst a; simp only [stepped, update_self, this]
        · simp only [stepped, update_of_ne a, this]
      · exact congrArg (fun u => fixed e (((k (some y.1)).serve (replay redo M α).host u >>= fun r => (replay redo M α).last r.1 r.2).serve (World.move T (tablesOf K ρ d)) (stepped w i run x y)))
          (if_pos (c := (some y.1).isSome ∧ s.2 ≠ 0) ⟨rfl, n₁⟩).symm
    | fall i =>
      show (fixed e (_ <$> World.move T (tablesOf K ρ d) (.fall i) w)).bind _ = _
      rw [Hop.fixed_map, PMF.bind_map]
      refine Eq.trans ?_ (Hop.fixed_bind e (World.move T (tablesOf K ρ d) (.fall i) w) _).symm
      erw [World.move]
      split_ifs with g
      · refine (PMF.pure_bind ..).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
        exact ih none w s u (Law.calls_mono (v.2 _) (Nat.sub_le ..))
      obtain ⟨m, a, b₁, b₂, b₃⟩ := memory_first (T := T) (e := e) still (tablesOf K ρ d) i (w.store i) (w.taken i)
      obtain ⟨spare, hedge, f⟩ := u.first i
      have st : ((m.1.1, { m.1.2 with made := [] }) : Store G) = w.store i := by dsimp only; rw [b₁, b₂, b₃, f]
      have got : fixed d (redo i (m.1.1, { m.1.2 with made := [] }) (s.1 i)) = .pure (w.bench i) := by
        rw [st, u.held i g, f]; exact h.2 d i spare hedge seeds _ _ (u.short i) (f ▸ u.again i)
      rw [Hop.fixed_map, a, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
      refine (ih (some ((m, kept (w.bench i)), w.bench i)) { w with log := w.log.add (.corrupt i) } (update s.1 i [], s.2) ⟨u.first, u.short, u.again, fun j n => ?_⟩
        (Law.calls_mono (v.2 _) (Nat.sub_le ..))).trans ?_
      · have a : j ≠ i := fun a => n (a ▸ List.mem_cons_self ..)
        simp only [update_of_ne a]; exact u.held j fun m => n (List.mem_cons_of_mem _ m)
      · symm
        show fixed e (Prog.serve _ (Prog.bind (Prog.bind (Prog.bind ((redo i _ _).via asked) _) _) _) _) = _
        rw [Law.bind_assoc]
        erw [Law.bind_assoc, Law.serve_bind]
        refine (Hop.fixed_bind ..).trans ?_
        erw [serve_asked (h.1 ..), got]
        rw [ PMF.pure_map, PMF.pure_bind]; rfl
theorem lazy_congr {p q : Spare G Prop} (h : ∀ e, fixed e p = fixed e q) :
    lazy (laws Spot.law More.law) p (fun _ => none) True = lazy (laws Spot.law More.law) q (fun _ => none) True := by
  have := countable_spare (G := G)
  let _ : ∀ z : Spot G ⊕ More G, MeasurableSpace (Two Spot.Ans More.Ans z) := fun _ => ⊤
  have _ : ∀ z : Spot G ⊕ More G, DiscreteMeasurableSpace (Two Spot.Ans More.Ans z) := fun _ => ⟨fun _ => trivial⟩
  rw [← avg_true, ← avg_true, lazy_eq_integral, lazy_eq_integral]
  exact lintegral_congr fun e => by rw [h]
theorem same_chance (still : StillPart) (h : Replays T K ρ redo c) {A : Adversary G α} (s : Sends Call.isOra A M) (win) :
    chance T K ρ win A = AdaptiveMoves.chance T K ρ win (replayed redo M A) := congrArg upper (funext fun d => lazy_congr fun e => by
  unfold Whole.play AdaptiveMoves.play
  rw [Hop.fixed_bind, Hop.fixed_bind, fixed_reading]
  refine PMF.ext fun z => tsum_congr fun y => ?_
  by_cases m : fixed (spared (tablesOf K ρ d) e) (onBytes T K G).setup y = 0
  · exact (mul_eq_zero_of_left m _).trans (mul_eq_zero_of_left m _).symm
  obtain ⟨seeds, hedge, spare, rfl⟩ := setup_form (X := tablesOf K ρ d) (T := T) (e := e) m
  refine congrArg (fun u : PMF Prop => _ * u z) ?_
  refine (Hop.fixed_bind ..).trans (Eq.trans ?_ (Hop.fixed_bind ..).symm)
  exact congrArg (PMF.bind · _) (same_run still h (seeds := seeds) _ _ (fun _ => [], M) ⟨fun _ => ⟨_, _, rfl⟩, fun _ => nofun, fun _ => rfl, fun _ _ => rfl⟩ (s ())))
theorem passes_of (still : StillPart) : Passes := fun _ _ _ _ _ _ _ _ _ h s =>
  ⟨same_chance still h s, fun n u => owed_first (G := _) ▸ serve_calls h.1 _ n _ u, fun _ => replayed_paced h.1⟩
theorem unforgeable_of (p : Passes) (b : AdaptiveMoves.Unforgeable) : Unforgeable := fun G T K ρ redo c n M r A h u f a m => by
  obtain ⟨e, k, v⟩ := p G _ T K ρ redo c M A h m.1
  simp only [e]; exact b G T K ρ _ M r _ u f (k n a) (v r m)
theorem secret_of (p : Passes) (b : AdaptiveMoves.Secret) : Secret := fun G T K ρ redo c n M r pre A h u f a m => by
  obtain ⟨e, k, v⟩ := p G _ T K ρ redo c M A h m.1
  simp only [e]; exact b G T K ρ _ M r pre _ u f (k n a) (v r m)

/-! ## Calls in superposition -/
section
variable {A : Foe G α} {q l h r : ℕ}
theorem replay_pointwise : Law.Pointwise Call.isOra Call.isOra 1 (replay redo M α).host := fun x s u => by
  cases x with
  | ora z => exact ⟨.ask (.ora z) .ret, And.intro rfl ⟨one_pos, fun _ => trivial⟩, rfl⟩
  | fn f => exact ⟨.ask (.fn f) .ret, And.intro rfl ⟨one_pos, fun _ => trivial⟩, rfl⟩
  | spare x => exact ⟨.ask (.spare x) .ret, And.intro rfl ⟨one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases u
theorem tree_caps (hr : ∀ i s l, Law.Plain (fun _ => true) (redo i s l) (c * l.length)) {S : Quantum.Regs} {t : Quantum.Tree S (Call G) Reply α} {q l n}
    (ht : t.Caps Call.isOra (Law.Plain Call.isOra · 1) q l n) (s) :
    (t.serve (replay redo M α).host (replay redo M α).last s).Caps Call.isOra (Law.Plain Call.isOra · 1) q l (n + owed c s) := by
  induction t generalizing s q l n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih => exact Quantum.caps_after.2 (host_spends hr x s n ht.1 fun r m u => (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl u)
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih => exact ⟨fun x => Quantum.plain_served replay_pointwise (ht.1 x) s, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
theorem inside_caps (hr : ∀ i s l, Law.Plain (fun _ => true) (redo i s l) (c * l.length)) (u : A.Caps Call.isOra 1 q l h) :
    (A.inside (replay redo M α)).Caps Call.isOra 1 q l (h + c * M) := ⟨u.1, fun _ => owed_first (G := G) ▸ tree_caps hr (u.2 _) _⟩
theorem inside_alike (u : A.Caps Call.isOra 1 q l h) (y) : Alike (replayed redo M A.shadow y) ((A.inside (replay redo M α)).shadow y) := by
  exact Quantum.shadow_serve (h := (replay redo M α).host) (replay redo M α).last (u.2 ()) (fun f w => Quantum.stays_plain replay_pointwise w) A.start (fun _ => [], M)
theorem inside_chance (u : A.Caps Call.isOra 1 q l h) (win) :
    AdaptiveMoves.chance T K ρ win (replayed redo M A.shadow) = AdaptiveMoves.chance T K ρ win (A.inside (replay redo M α)).shadow :=
  congrArg upper (funext fun _ => congrArg (fun m : PMF Prop => m True) (Alike.lazy_eq (Alike.bind_right _ fun _ =>
    Alike.bind_left (Alike.serve_left (inside_alike u ()) _ _) _) _ _))
theorem Met.down {w fin a s} (u : Met T K ρ redo c w fin r A a s q l h M) : AdaptiveMoves.Met T K w fin r (A.inside (replay redo M α)) a s q l (h + c * M) M :=
  have p := replayed_paced u.1.1 u.2.2.2.2.1
  ⟨u.2.1, u.2.2.1, inside_caps u.1.1 u.2.2.2.1,
    ⟨fun y => ((inside_alike u.2.2.2.1 y).calls_iff _).1 (p.1 y), fun i => ((inside_alike u.2.2.2.1 ()).calls_iff _).1 (p.2 i)⟩, u.2.2.2.2.2⟩
end
theorem unforgeableQuantum_of (p : Passes) (b : AdaptiveMoves.UnforgeableQuantum) : UnforgeableQuantum := fun G T K ρ redo c r A w a s q d h M u => by
  simp only [(p G _ T K ρ redo c M A.shadow u.1 u.2.2.2.2.1.1).1, inside_chance u.2.2.2.1]
  exact b G T K ρ r _ w a s q d _ M u.down
theorem secretQuantum_of (p : Passes) (b : AdaptiveMoves.SecretQuantum) : SecretQuantum := fun G T K ρ redo c r A w a s q d h M pre u => by
  simp only [(p G _ T K ρ redo c M A.shadow u.1 u.2.2.2.2.1.1).1, inside_chance u.2.2.2.1]
  exact b G T K ρ r _ w a s q d _ M pre u.down
theorem reads_holds : Reads := fun G T X e w i n y m => by
  rw [move, World.move, if_neg n, Hop.fixed_map, Hop.fixed_map] at m
  obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
  rfl
end Refine.MoulinSealedBound.AdaptiveMoves.Whole
