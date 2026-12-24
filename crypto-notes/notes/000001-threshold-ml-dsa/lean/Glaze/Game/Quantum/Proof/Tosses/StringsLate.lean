import Glaze.Game.Quantum.Proof.Tosses.StringsEarly
/-! # Totals as seeds: names that are drawn late -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Seeding
open Common hiding box
open Common.Hop Classical Function
open MoulinUnaided.EngineWire.Tosses (Plan Hash Call State)
open Sessions.Desks
open Common.Hop.Moment (rest)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
variable {P : Plan} {n : ℕ}

/-! ## Written matrices as part of the source -/
section
variable {Z : Type} {V : Z → Type} {σ σ' : Source P V} {z : State P} {W : P.M → Option P.U}
/-- The source σ on the state z answers as σ' with W written. -/
structure Alike (σ σ' : Source P V) (z : State P) (W : P.M → Option P.U) : Prop where
  (com : σ.com = σ'.com) (pad : σ.pad = σ'.pad) (toss : σ.toss = σ'.toss) (crs : ∀ m, answer σ z (.crs m) = answer σ' (put z W) (.crs m))
variable (a : Alike σ σ' z W)
include a
theorem Alike.answer (x : Hash P) : answer σ z x = answer σ' (put z W) x := by
  cases x
  exacts [by simp only [Tossing.answer, a.com, put], by simp only [Tossing.answer, a.toss, put], a.crs _]
theorem Alike.total (s k r) : ∀ l m, total σ z s k r l m = total σ' (put z W) s k r l m
  | [], _ => rfl
  | j :: l, m => by simp only [Tossing.total, a.answer (.commit s j (r j)), Alike.total s k r l]
theorem Alike.expand (s m) : expand σ z s m = expand σ' (put z W) s m := by
  simp only [Tossing.expand, a.answer (.toss s m), a.answer (.crs m)]
theorem Alike.pieces (s k) : ∀ l, pieces σ z s k l = pieces σ' (put z W) s k l
  | [] => rfl
  | j :: l => by simp only [Tossing.pieces, piece, a.pad, Alike.pieces s k l, put]
theorem Alike.staged (x : Call P) (no : ¬ Sows x z) :
    (fun y => (y.1, put y.2 W)) <$> staged σ true false x z = staged σ' true true x (put z W) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · simp only [Tossing.staged, host, Functor.map_map, a.answer x]
  · simp only [Tossing.staged, host, show (put z W).vowed = z.vowed from rfl]
    rcases z.vowed (s, j) with _ | c
    swap; · rfl
    dsimp only
    by_cases l : false = true ∨ j ∉ P.late s
    swap; · rw [if_neg l, if_neg l]; rfl
    rw [if_pos l, if_pos l]
    simp only [vow, _root_.map_bind, map_pure, fun r => a.answer (.commit s j r)]; rfl
  · simp only [Tossing.staged, show (put z W).vowed = z.vowed from rfl]
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | r⟩
    · rfl
    swap; · rfl
    have sd : ¬ P.seeded s := fun sd => no ⟨s, j, k, c, rfl, e, sd⟩
    simp only [settling, sd, if_true, if_false, false_and, and_false, _root_.map_bind, a.pieces]
    refine congrArg _ (funext fun r => ?_)
    by_cases l : Settles (shown z s j k c r 0) s k
    · rw [if_pos l, if_pos (show Settles (shown (put z W) s j k c r 0) s k from l)]
      simp only [_root_.map_bind, pure_bind, map_pure]; rfl
    · rw [if_neg l, if_neg (show ¬ Settles (shown (put z W) s j k c r 0) s k from l)]; rfl
  · simp only [Tossing.staged, host, Functor.map_map, a.total, a.expand]; rfl
end
/-- The table in which written matrices come first. -/
def atop (g : (x : Bundle P) → x.Ans) (W : P.M → Option P.U) : (x : Bundle P) → x.Ans
  | .crs m => (W m).getD (g (.crs m)) | x => g x
def first (W : P.M → Option P.U) : (x : Bundle P) → Prog (Bundle P) (Bundle.Ans P) x.Ans
  | .crs m => (W m).elim (call (R := Bundle.Ans P) (.crs m)) pure | x => call x
theorem fixed_over (g : (x : Bundle P) → x.Ans) (W) {β : Type} (p : Prog (Bundle P) (Bundle.Ans P) β) : fixed (atop g W) p = fixed g (p.via (first W)) :=
  (fixed_via (by rintro (_ | _ | m); rfl; rfl; simp only [first, atop]; cases W m <;> rfl) p).symm
theorem alike_first {z : State P} (blank : z.crs = fun _ => none) (W) : Alike ((bundles P).via (first W)) (bundles P) z W :=
  ⟨rfl, rfl, rfl, fun m => by simp only [answer, blank, put, Option.elim_none]; exact via_call ..⟩

/-! ## The late box -/
abbrev Both (P : Plan) (n : ℕ) : Bundle P ⊕ BoxCell P n → Type := Two (Bundle.Ans P) BoxAns
abbrev bothLaw (P : Plan) (n : ℕ) : (z : Bundle P ⊕ BoxCell P n) → PMF (Both P n z) := laws (Bundle.law P) (Keyed.Cell.law fun _ => P.ν)
instance [Countable P.V] [Countable P.U] (z : Bundle P ⊕ BoxCell P n) : Countable (Both P n z) := by rcases z with _ | _ | _ | _ <;> infer_instance
def lately : (c : BoxCall P n) → List (Fin n × P.M) → Prog (BoxCell P n) BoxAns (BoxReply c × List (Fin n × P.M))
  | .ask m x, s => match s.find? fun p => p.2 = m ∧ Any p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base m x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (Common.unif P.M) fun m => .ret (m, s ++ [(h, m)])
theorem late_eq : (Keyed.late (N := P.M) (H := Fin n) Any fun _ => P.ν) = box (Keyed.Cell.law fun _ => P.ν) [] lately fun _ => True := by
  unfold Keyed.late; congr 1; funext c s
  rcases c with ⟨m, x⟩ | _ | h
  rotate_left; · rfl
  all_goals
    simp only [lately]
    generalize e₁ : List.find? _ s = a
    generalize e₂ : List.find? _ s = b
    obtain rfl : a = b := e₁.symm.trans ((congrArg (List.find? · s) (funext fun _ => decide_eq_decide.2 Iff.rfl)).trans e₂)
    cases a <;> rfl
def isOwn : Bundle P ⊕ BoxCell P n → Prop | .inr (.own ..) => True | _ => False
def below (x : Bundle P) : Bundle P ⊕ BoxCell P n := early (.base x)
theorem embeds_below : Embeds (Bundle.law P) (bothLaw P n) below fun x y => early' (.base x) y :=
  ⟨fun _ _ e => Cel.base.inj (embeds_early.inj e), fun x => embeds_early.law (.base x)⟩
abbrev Held (P : Plan) (n : ℕ) := List (Fin n × P.M) × Tab (Both P n)
variable (g : (z : Bundle P ⊕ BoxCell P n) → Both P n z)
/-- The late box on a table, with the cells of handles drawn as they are read. -/
def desk : (z : Cel P n) → Held P n → PMF (z.Ans × Held P n) :=
  Common.under (half isOwn (bothLaw P n) g) fun z l => (toBox z).serve (Hop.under (Bundle.Ans P) lately) l
/-- The matrices of the first handle with the name. -/
def written (t : Held P n) (m : P.M) : Option P.U := (t.1.find? fun p => p.2 = m ∧ Any p.1 ()).bind fun p => t.2 (.inr (.own p.1 ()))
abbrev tableOf : (x : Bundle P) → x.Ans := fun x => early' (.base x) (g (below x))
variable {g} {t : Held P n}
theorem desk_base (full : ∀ p ∈ t.1, t.2 (.inr (.own p.1 ())) ≠ none) (x : Bundle P) : desk g (.base x) t = .pure (atop (tableOf g) (written t) x, t) := by
  obtain ⟨l, T⟩ := t
  rcases x with a | ⟨s, m⟩ | m <;> simp only [desk, Common.under, toBox, serve_call, Hop.under]
  iterate 2
    erw [lawWith, half_off (c := isOwn) id, PMF.pure_bind, lawWith, PMF.pure_map]; rfl
  simp only [lately, atop, written]
  cases e : l.find? fun p => p.2 = m ∧ Any p.1 () with
  | none => erw [lawWith_call_seq, half_off (c := isOwn) id, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl
  | some p =>
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (full p (List.mem_of_find?_eq_some e))
    erw [lawWith_call_seq, half_some (c := isOwn) (z := .inr (.own p.1 ())) trivial hu, PMF.pure_bind, lawWith_pure, PMF.pure_map]
    dsimp only at hu
    simp only [Option.bind_some]; erw [hu]; rfl
theorem desk_name {h : Fin n} (new : ∀ p ∈ t.1, p.1 ≠ h) : desk g (.name h) t = (Common.unif P.M).map fun m => (m, t.1 ++ [(h, m)], t.2) := by
  simp only [desk, Common.under, toBox, serve_call, Hop.under, lately]
  rw [List.find?_eq_none.2 (by simpa using new)]
  exact PMF.map_comp ..
theorem desk_own {h : Fin n} (new : t.2 (.inr (.own h ())) = none) :
    desk g (.own h) t = P.ν.map fun u => (u, t.1, update t.2 (.inr (.own h ())) (some u)) := by
  simp only [desk, Common.under, toBox, serve_call, Hop.under, lately]
  erw [lawWith_call_seq, half_none (c := isOwn) (z := .inr (.own h ())) trivial new, PMF.bind_map]
  refine (PMF.map_comp (fun v => ((v, t.1), @update _ _ (fun a b => propDecidable (a = b)) t.2 (.inr (.own h ())) (some v))) P.ν
    fun r => (r.1.1, r.1.2, r.2)).trans (congrArg (PMF.map · P.ν) (funext fun v => ?_))
  simp only [Function.comp]; congr; exact Subsingleton.elim ..
end Glaze.Game.Quantum.Tossing.Seeding
