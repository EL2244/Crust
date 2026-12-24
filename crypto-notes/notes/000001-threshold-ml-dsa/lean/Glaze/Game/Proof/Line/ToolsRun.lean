import Glaze.Game.Proof.Line.ToolsDraw
/-! # Products that may fail, supports, and the run of the statement -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Cost.Nilas (lib)
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' c'' : Cost.Code} {a b k m m' m'' n N : ℕ} {r : Rep α}
open Cost.Leak (ex_map)
open scoped ENNReal

/-! ## Products -/
abbrev gatherCode : Cost.Code := let n := Cost.Code.comp .snd .fst
  .ite (upToBy n (.num 1) (.ite .snd (.comp (.ite (ap .get (.comp .snd .fst) .snd) (.num 1) (.num 0)) .fst) (.num 0)))
    (.pair (.num 1) (upToBy n (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp (.comp .snd (ap .get (.comp .snd .fst) .snd)) .fst))))) (.num 0)
theorem ev_gather [Inhabited α] {x : Fin n → Option α} (hn : n ≤ N) (h : table (maybe r) x w) :
    Ev E (.pair (.pair v (num n)) w) (if ∀ i, (x i).isSome then some fun i => (x i).getD default else none) (maybe (table r)) gatherCode (N * (12 * N.size + 100) + 40) := by
  let z := Val.pair (.pair v (num n)) w
  have : Up E z n N (.comp .snd .fst) 3 := ⟨_, _, rfl, ⟨rfl, hn⟩, le_rfl⟩
  have G (i : Cost.Held (sized (wd N) : Cost.Rep (Fin n))) : Ev E (.pair z i.w) (x i.a) (maybe r) (ap .get (.comp .snd .fst) .snd) (3 + 1 + 1 + 2 * wd N + 1) :=
    (Short.ev_sf h).op .get (ev_snd i.ok) fun _ _ g g' => ⟨g'.1 ▸ g i.a, Nat.mul_le_mul_left 2 g'.2⟩
  have T := evAll (E := E) (v := z) (f := fun i => (x i).isSome = true) (b := 2) (h := fun i => (G i).branch (p := (x i.a).isSome = true)
    (fun u t => by cases e : x i.a <;> rw [e] at t; exacts [⟨fun _ => by simp, fun _ => t⟩, ⟨fun g => absurd (g ▸ t.1) (by simp [Val.fst]), by simp⟩]) ev_true ev_false)
  refine (T.branch (m' := N * (6 * N.size + 50) + 20) (m'' := 1) (fun _ => test_zero) (fun g => ?_) fun g => ?_).le ?_
  · rw [if_pos g]
    have S := evTable (E := E) (v := z) (f := fun i => (x i).getD default) (s := fun _ => r) (h := fun i => (G i).comp (c' := .snd) (m' := 1) fun u t => by
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (g i.a); rw [e] at t ⊢; exact ⟨_, _, rfl, t.2, le_rfl⟩)
    refine (inferInstance : Ev E z (some fun i => asIs ((x i).getD default)) (maybe (table r)) _ _).le ?_
    have := Nat.mul_le_mul_left N (show 3 + 1 + 1 + 2 * wd N + 1 + 1 + 1 + 2 * N.size + 11 + 2 * N.size + 17 ≤ 6 * N.size + 50 by rw [wd_eq]; omega); omega
  · rw [if_neg g]; exact ⟨_, _, rfl, rfl, le_rfl⟩
  · have := Nat.mul_le_mul_left N (show 1 + max (1 + (3 + 1 + 1 + 2 * wd N + 1 + max 2 1 + 1) + 1) 1 + 1 + 2 * N.size + 17 ≤ 6 * N.size + 50 by rw [wd_eq]; omega)
    have : N * (12 * N.size + 100) = N * (6 * N.size + 50) + N * (6 * N.size + 50) := by ring
    omega
def allCode (c c' : Cost.Code) : Cost.Code :=
  .comp (.comp gatherCode (.pair .id (Cost.times .snd (.num 0) (eachBody (.comp c (.pair (.comp .fst .fst) .snd)))))) (.pair .id c')
instance [h : Sized c a] [h' : Sized c' b] : Sized (allCode c c') (a + 2 * b + 400) :=
  ⟨by unfold allCode; exact Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega)⟩
theorem ex_all [Inhabited α] {p : Fin n → PMF (Option α)} (hn : Ev lib v n (upto N) c' m')
    (h : ∀ i : Fin n, Ex lib 0 J (.pair v (num i)) (sample (p i)) (maybe r) c m) :
    Ex lib 0 J v (sample (allBy n p)) (maybe (table r)) (allCode c c') (N * (m + 20 * N.size + 300) + 3 * m' + 300) := by
  have all := Ex.each (E := lib) (δ := 0) (J := J) (v := .pair v (num n)) (N := N) (c' := .snd) (f := fun i => sample (p i)) (s := fun _ => maybe r)
    (hk := ⟨_, _, rfl, ⟨rfl, hn.most⟩, le_rfl⟩) (h := fun i => by rw [i.ok.1]; exact (h i.a).after (c' := .pair (.comp .fst .fst) .snd) (k := 5) rfl)
  have K : Ev lib v n (fun n u => u = .pair v (num n)) (.pair .id c') (1 + m' + 1) :=
    ((ev_id (r := fun (_ : Unit) u => u = v) (x := ()) rfl).two hn).as fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g'.1]
  refine (Ex.from K fun u e => (show u = _ from e) ▸ Ex.alike (alike_map _ _) (ex_map (Ex.alike (alike_each _ p) all) fun z => ev_gather hn.most z.ok)).mono (fun _ _ => id) ?_
  have : N * (m + 20 * N.size + 300) = N * (m + 5 + 1 + 4 * N.size + 28) + N * (12 * N.size + 100) + N * (4 * N.size + 166) := by ring
  omega

/-! ## Supports -/
/-- Each path that can occur ends in S. -/
def Lands (S : α → Prop) : Prog Q R α → Prop
  | .ret x => S x | .draw l k => ∀ y ∈ l.support, Lands S (k y) | .ask _ k => ∀ y, Lands S (k y)
theorem lands_alike {S : α → Prop} {p p' : Prog Q R α} (h : Alike p p') : Lands S p ↔ Lands S p' := by
  induction h with
  | ret a => rfl
  | ask x _ ih => exact forall_congr' ih
  | map q f _ ih =>
    refine ⟨fun h y hy => ?_, fun h y hy => (ih y hy).2 (h _ ((PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩))⟩
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact (ih x hx).1 (h x hx)
  | sure b k => exact ⟨fun h => h b (by simp), fun h y hy => (show y = b by simpa using hy) ▸ h⟩
  | split q f k =>
    refine ⟨fun h x hx y hy => h y ((PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, hy⟩), fun h y hy => ?_⟩
    obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact h x hx y hy
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem eq_of_le {p q : PMF α} (h : ∀ x, p x ≤ q x) : p = q := by
  by_contra e
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ q x := by by_contra g; exact e (PMF.ext (by simpa using g))
  have := ENNReal.tsum_lt_tsum (f := p) (g := q) p.tsum_coe_ne_top h (lt_of_le_of_ne (h x) hx)
  simp [PMF.tsum_coe] at this
theorem sim_lands {γ : Type} {T : α → γ → ℕ → Prop} {p : Prog Q R α} {z : Cost.Run γ} (h : Cost.Sim 0 J T p z) {S : α → Prop} :
    Lands S p → Cost.Sim 0 J (fun x y g => T x y g ∧ S x) p z := by
  induction h with
  | ret h => exact fun s => .ret ⟨h, s⟩
  | ask hc _ ih => exact fun s => .ask hc fun x u hx => ih x u hx (s x)
  | @draw _ _ _ l _ _ C j hC _ ih =>
    have e : l = C.map Prod.fst := eq_of_le fun x => by
      have := hC {x}; rwa [zero_mul, add_zero, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at this
    exact fun s => .draw C j hC fun y hy => ih y hy (s _ (e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩))
  | alike h h' _ ih => exact fun s => .alike h h' (ih ((lands_alike h.1).1 s))
/-- The value of a draw lies in the support. -/
theorem ex_support {p : PMF α} (h : Ex E 0 J v (sample p) r c m) : Ex E 0 J v (sample p) (fun x w => r x w ∧ x ∈ p.support) c m :=
  ⟨(sim_lands h.out (S := (· ∈ p.support)) fun _ => id).mono fun _ _ _ g => ⟨⟨g.1.1, g.2⟩, g.1.2⟩⟩
/-- A fact on the support tightens the way in which the value is held. -/
theorem ex_tight {p : PMF α} {r' : Cost.Rep α} (h : Ex E 0 J v (sample p) r c m) (hr : ∀ x ∈ p.support, ∀ w, r x w → r' x w) : Ex E 0 J v (sample p) r' c m :=
  (ex_support h).mono (fun x w g => hr x g.2 w g.1) le_rfl
theorem Plays.tight {p : PMF α} {r' : Cost.Rep α} (h : Plays v p r c m) (hr : ∀ x ∈ p.support, ∀ w, r x w → r' x w) : Plays v p r' c m :=
  fun Q R J => ex_tight (h Q R J) hr

/-! ## The run -/
theorem run_coins (c : Cost.Code) : run coins c = run lib c := by
  induction c with
  | pair f g ih ih' | comp f g ih ih' | serve f g ih ih' => funext v; simp only [run, ih, ih']
  | ite c t e ih ih' ih'' => funext v; simp only [run, ih, ih', ih'']
  | loop c ih => funext v; simp only [run, ih]
  | draw j | keep j | box j => funext v; cases j <;> rfl
  | _ => rfl
theorem fixed_eq (g : (x : Q) → R x) (p : Prog Q R α) : fixed g p = (lawWith (fun x (_ : Unit) => PMF.pure (g x, ())) p ()).map Prod.fst := by
  induction p with
  | ret a => simp [fixed, lawWith, PMF.pure_map]
  | draw l k ih => simp only [fixed, lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [fixed, lawWith, PMF.pure_bind, ih]
/-- The port with no call. -/
def shut : Port Empty fun _ => Empty := ⟨fun _ _ => False, fun _ _ _ => False, fun _ => 0⟩
theorem sim_paths {γ : Type} {T : α → γ → ℕ → Prop} {p} {z : Cost.Run γ} (h : Cost.Sim 0 shut T p z) (g) : ∀ y ∈ (fixed g z).support, ∃ x j, T x y j := by
  induction h with
  | ret h => intro y hy; obtain rfl : y = _ := by simpa [fixed] using hy
             exact ⟨_, _, h⟩
  | ask hc => exact hc.elim
  | draw C j _ _ ih =>
    intro y hy
    obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    obtain ⟨_, _, e⟩ := ih x hx y hy
    exact ⟨_, _, e⟩
  | alike _ h' _ ih => rwa [fixed_eq, h'.lawWith_eq, ← fixed_eq]
/-- From a certificate to the run of the statement. -/
theorem ran_of [Data α] [Nonempty α] [Inj α] {p : PMF α} (h : Plays v p (fun x w => w = code x) c n) :
    (fixed (fun _ => num 0) (run coins c v)).map (fun r => decode r.1) = p ∧
    ∀ r ∈ (fixed (fun _ => num 0) (run coins c v)).support, Codes α r.1 ∧ r.2 ≤ n := by
  have s := (h _ _ shut).out
  rw [run_coins]
  refine ⟨(eq_of_le fun x => ?_).symm, fun y hy => let ⟨x, j, e, l⟩ := sim_paths s _ y hy; ⟨⟨x, e.symm⟩, by omega⟩⟩
  have point {γ : Type} (q : PMF γ) (f : γ → α) : q.map f x = Common.avg q fun y => if f y = x then 1 else 0 := by
    rw [PMF.map_apply, Common.avg]; exact tsum_congr fun y => by by_cases e : x = f y <;> simp [e, @eq_comm _ (f y)]
  have := s.law (g := fun x (_ : Unit) => x.elim) (g' := fun _ (_ : Unit) => PMF.pure (num 0, ())) (Rel := fun _ _ => True) (fun x => x.elim)
    (F := fun y => if y.1 = x then 1 else 0) (G := fun y => if decode y.1.1 = x then 1 else 0) (fun _ => by split_ifs <;> simp) 0 () () trivial
    fun y z j _ _ e _ => by rw [e.1, decode_code]; simp
  rw [fixed_eq, PMF.map_comp, point]
  refine le_trans (le_of_eq ?_) (le_self_add.trans this)
  rw [← point (f := Prod.fst)]
  simp [sample, lawWith, PMF.map_bind, PMF.pure_map]

end Glaze.Game.Line
