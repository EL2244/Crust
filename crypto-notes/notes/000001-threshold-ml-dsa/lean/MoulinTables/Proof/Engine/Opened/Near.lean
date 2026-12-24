import MoulinTables.Proof.Engine.Opened.NearState

/-! # The two hosts are near for each orderly program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Opened.Near
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified
open scoped ENNReal
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}

variable (S P) in
abbrev Cells := (c : Cell S P) → S.short.Ans c.label
/-- A mean over all functions and pages that extend the notes. -/
def left (n : Notes S P) (Ψ : Cells S P → Y.Book → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Cells S P)) fun f => mean (unif Y.Book) fun τ => Ψ (fill n.fn f) (fill n.book τ)
/-- A mean over all tables that extend the shown entries. -/
def right (T : Shown G) (Θ : (G.Dg × G.Sets → G.Stream) → ℝ≥0∞) : ℝ≥0∞ := mean (unif (G.Dg × G.Sets → G.Stream)) fun k => Θ (fill T k)
theorem left_le_one {n : Notes S P} {Ψ : Cells S P → Y.Book → ℝ≥0∞} (h : ∀ f τ, Ψ f τ ≤ 1) : left n Ψ ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => h ..
theorem left_mean {β : Type} (n : Notes S P) (μ : PMF β) (Ψ : β → Cells S P → Y.Book → ℝ≥0∞) :
    left n (fun f τ => mean μ fun b => Ψ b f τ) = mean μ fun b => left n (Ψ b) := by
  simp only [left]
  exact (congrArg _ (funext fun f => mean_comm ..)).trans (mean_comm ..)
theorem right_mean {β : Type} (T : Shown G) (μ : PMF β) (Θ : β → (G.Dg × G.Sets → G.Stream) → ℝ≥0∞) :
    right T (fun k => mean μ fun b => Θ b k) = mean μ fun b => right T (Θ b) := mean_comm ..
/-- A common draw, with a rare bad value. -/
theorem common {β : Type} (μ : PMF β) {g g' : β → ℝ≥0∞} {B : β → Prop} {e ε : ℝ≥0∞} (one : ∀ b, g b ≤ 1)
    (h : ∀ b ∈ μ.support, ¬ B b → g b ≤ g' b + e) (rare : mean μ (fun b => ind (B b)) ≤ ε) : mean μ g ≤ mean μ g' + (e + ε) := by
  rw [← add_assoc, ← mean_add_const]
  exact (mean_le_add_bad μ one h).trans (add_le_add le_rfl rare)

/-- The step at which a stream is laid out. -/
theorem lay_le {X : G.Profile} {δ : ℝ} (near : S.long.Near X δ) {n : Notes S P} {H T m u most t} (g : Good X n H T m u) {c : Cell S P} {p}
    (hp : n.noted c.2.2.1 = some p) (o : n.Open c) (hm : (S.reach (.inl (.seed c.2.2.1 c.2.2.2))).keys ≤ most) (ht : u + most ≤ t)
    {Ψ : Cells S P → Y.Book → ℝ≥0∞} (one : ∀ f τ, Ψ f τ ≤ 1) (Θ : Notes S P → (G.Dg × G.Sets → G.Stream) → ℝ≥0∞) {e : ℝ≥0∞}
    (h : ∀ κ w, Injective κ → (∀ x, n.book (place c κ x) = none) →
      left (laid n c κ w) Ψ ≤ right (update T (c.2.2.1, c.2.2.2) (some (S.read p (.seed c.2.2.1 c.2.2.2) w).1)) (Θ (laid n c κ w)) + e) :
    left n Ψ ≤ right T (fun k => mean (unif _) fun κ => mean (given (unif (S.long.Ans c.label))
      fun w => (S.read p (.seed c.2.2.1 c.2.2.2) w).1 = k (c.2.2.1, c.2.2.2)) fun w => Θ (laid n c κ w) k) +
      (e + .ofReal δ + most * (t / Fintype.card G.Dg)) := by
  obtain ⟨K, hK, inK⟩ := g.keys
  let r := S.reach (.inl (.seed c.2.2.1 c.2.2.2))
  let rd (w : S.long.Ans c.label) : G.Stream := (S.read p (.seed c.2.2.1 c.2.2.2) w).1
  have a : left n Ψ = mean (unif (Fin r.keys → G.Dg)) fun κ => mean (unif (S.Plain (.inl (.seed c.2.2.1 c.2.2.2)))) fun y =>
      left { n with fn := update n.fn c (some (κ, y)) } Ψ :=
    (fill_one o.2.2 fun f => mean (unif Y.Book) fun τ => Ψ f (fill n.book τ)).trans (mean_unif_prod _)
  have b : right T (fun k => mean (unif _) fun κ => mean (given (unif (S.long.Ans c.label)) fun w => rd w = k (c.2.2.1, c.2.2.2))
      fun w => Θ (laid n c κ w) k) = mean (unif (Fin r.keys → G.Dg)) fun κ => mean (unif G.Stream) fun v =>
        mean (given (unif (S.long.Ans c.label)) fun w => rd w = v) fun w => right (update T (c.2.2.1, c.2.2.2) (some v)) (Θ (laid n c κ w)) := by
    rw [right_mean]
    refine congrArg _ (funext fun κ => (fill_one (g.unshown o) fun k => mean (given (unif (S.long.Ans c.label))
      fun w => rd w = k (c.2.2.1, c.2.2.2)) fun w => Θ (laid n c κ w) k).trans (congrArg _ (funext fun v => ?_)))
    simp only [fill_some (update_self (c.2.2.1, c.2.2.2) (some v) T)]
    exact mean_comm ..
  rw [a, b]
  refine common _ (B := Meet K) (fun κ => mean_le_one _ fun _ => left_le_one one) (fun κ _ ok => ?_) ((meet_le K).trans ?_)
  · obtain ⟨out, inj⟩ := not_meet ok
    have new (x) : n.book (place c κ x) = none := by_contra fun z => out x.1 (inK _ z)
    have d : (mean (unif (S.Plain (.inl (.seed c.2.2.1 c.2.2.2)))) fun y => left { n with fn := update n.fn c (some (κ, y)) } Ψ) =
        mean (unif (S.long.Ans c.label)) fun w => left (laid n c κ w) Ψ := by
      refine Eq.trans ?_ (mean_unif_prod (α := r.Pages Y.Page) _).symm
      rw [mean_comm]
      refine congrArg _ (funext fun y => ?_)
      refine Eq.trans ?_ (mean_unif_congr (Equiv.piCurry fun k (_ : Fin (r.count k)) => Y.Page) _)
      simp only [left]
      rw [mean_comm (unif (_ → Y.Page))]
      exact congrArg _ (funext fun f => fill_many (place_inj inj) new _)
    obtain ⟨x, y, hx, rfl⟩ := g.parsed _ _ hp
    have nr : excess ((unif (S.long.Ans c.label)).map rd) (unif G.Stream) ≤ .ofReal δ := by
      have := (excess_map _ _ Prod.fst).trans (excess_le_ofReal (near x y hx (.seed c.2.2.1 c.2.2.2)))
      rw [PMF.map_comp] at this
      refine le_of_eq_of_le (congrArg _ (ext_mean fun φ => ?_)) this
      rw [mean_map, mean_unif_prod]
      simp only [mean_const]
    rw [d, ← add_assoc]
    refine (value_first _ rd nr (fun w => left_le_one one)
      (G' := fun v w => right (update T (c.2.2.1, c.2.2.2) (some v)) (Θ (laid n c κ w)) + e) fun w => h κ w inj new).trans_eq ?_
    simp only [mean_add_const]
  · have : #K + r.keys ≤ t := by have : r.keys ≤ most := hm; omega
    gcongr

theorem mean_lay {Q β σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {n : Notes S P} {c : Cell S P} {p}
    (hp : n.noted c.2.2.1 = some p) (o : n.Open c) (v) (f : Notes S P → Prog Q R β) (s : σ) (φ : β × σ → ℝ≥0∞) :
    mean (lawWith h (n.lay c v >>= f) s) φ = mean (unif _) fun κ => mean (given (unif (S.long.Ans c.label))
      fun w => (S.read p (.seed c.2.2.1 c.2.2.2) w).1 = v) fun w => mean (lawWith h (f (laid n c κ w)) s) φ := by
  rw [lay_open hp o]
  exact (mean_bind ..).trans (congrArg _ (funext fun κ => mean_bind ..))

/-! ## Runs -/
variable (X : G.Profile)
abbrev ν (G : Setting) := ro (Setting.Hash.law G)
theorem ν_none {z} {H : Tab (Hash.Ans G)} (h : H z = none) : ν G z H = (Setting.Hash.law G z).map fun v => (v, update H z (some v)) := ro_none _ h
theorem ν_some {z v} {H : Tab (Hash.Ans G)} (h : H z = some v) : ν G z H = .pure (v, H) := ro_some _ h
def runT (D : Inside S P Prop) (κ : Option (P.Dg × (G.Sets → S.Key))) (H : Tab (Hash.Ans G)) (f : Cells S P) (τ : Y.Book) : ℝ≥0∞ :=
  mean (lawWith (ν G) (D.serve (trueCode f τ) κ) H) fun r => ind r.1.1
def runL (D : Inside S P Prop) (H : Tab (Hash.Ans G)) (n : Notes S P) (k : G.Dg × G.Sets → G.Stream) : ℝ≥0∞ :=
  mean (lawWith (ν G) (D.serve (lateCode X (curry k)) n) H) fun r => ind r.1.1
theorem runT_le (D : Inside S P Prop) (κ H f τ) : runT D κ H f τ ≤ 1 := mean_le_one _ fun _ => ind_le_one _
theorem runT_ask (c : Core S P) (D : c.Ans → Inside S P Prop) (κ H f τ) : runT (.ask c D) κ H f τ =
    mean (lawWith (ν G) (trueCode f τ c κ) H) fun r => runT (D r.1.1) r.1.2 r.2 f τ := mean_lawWith_seq _ _ (trueCode f τ c κ) _ H
theorem runL_ask (c : Core S P) (D : c.Ans → Inside S P Prop) (H n k) : runL X (.ask c D) H n k =
    mean (lawWith (ν G) (lateCode X (curry k) c n) H) fun r => runL X (D r.1.1) r.2 r.1.2 k := mean_lawWith_seq _ _ (lateCode X (curry k) c n) _ H
/-- What the program reads under the name and the sets of a list. -/
def reads (p : G.Program) (rid : G.Dg) (κ : P.Dg × (G.Sets → S.Key)) (f : Cells S P) (τ : Y.Book) : List G.Sets → G.Sets → Seeded G
  | [] => Classical.arbitrary _
  | U :: l => update (reads p rid κ f τ l) U (S.read p (.seed rid U) (S.lengthened τ (.inl (.seed rid U)) (f (κ.1, κ.2 U, rid, U))))
theorem reads_apply (p rid κ) (f : Cells S P) (τ) (l : List G.Sets) (U) : reads p rid κ f τ l U =
    if U ∈ l then S.read p (.seed rid U) (S.lengthened τ (.inl (.seed rid U)) (f (κ.1, κ.2 U, rid, U))) else Classical.arbitrary (G.Sets → Seeded G) U := by
  induction l with
  | nil => rfl
  | cons V l ih =>
    by_cases d : U = V
    · subst d; rw [reads, update_self, if_pos List.mem_cons_self]
    · rw [reads, update_of_ne d, ih]; simp only [List.mem_cons, d, false_or]

variable {X} {δ : ℝ} (near : S.long.Near X δ) {most b t : ℕ} (hm : ∀ l, (S.reach l).keys ≤ most)
include near hm
theorem gather_le {H m p rid κ} (lv : Live X H m rid p) (Ψ : (G.Sets → Seeded G) → Cells S P → Y.Book → ℝ≥0∞) (one : ∀ a f τ, Ψ a f τ ≤ 1)
    (Θ : (G.Sets → Seeded G) → Tab (Hash.Ans G) → Notes S P → (G.Dg × G.Sets → G.Stream) → ℝ≥0∞) {u' : ℕ} (hu : u' ≤ t) {e : ℝ≥0∞}
    (h : ∀ a n T, n.keys = some κ → Good X n H T m u' → left n (Ψ a) ≤ right T (Θ a H n) + e) (l : List G.Sets) (hl : ∀ U ∈ l, U ≠ G.plus)
    (post : (G.Sets → Seeded G) → G.Sets → Seeded G) {n : Notes S P} {T u} (hk : n.keys = some κ) (g : Good X n H T m u) (hb : u + most * l.length ≤ u') :
    left n (fun f τ => Ψ (post (reads p rid κ f τ l)) f τ) ≤
      right T (fun k => mean (lawWith (ν G) (Notes.gather p rid (curry k rid) l n) H) fun r => Θ (post r.1.1) r.2 r.1.2 k) +
        (e + l.length * (.ofReal δ + most * (t / Fintype.card G.Dg))) := by
  induction l generalizing post n T u with
  | nil =>
    simp only [Notes.gather, mean_lawWith_pure, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact le_of_eq_of_le (by rfl) (h _ n T hk (g.mono (by omega)))
  | cons U l ih =>
    let c : Cell S P := (κ.1, κ.2 U, rid, U)
    have hU := hl U List.mem_cons_self
    simp only [List.length_cons, mul_add, mul_one] at hb
    have next {n' : Notes S P} {T' w} (hk' : n'.keys = some κ) (g' : Good X n' H T' m (u + most)) (ho : Holds n' c w)
        (hT : T' (rid, U) = some (S.read p (.seed rid U) w).1) : left n' (fun f τ => Ψ (post (reads p rid κ f τ (U :: l))) f τ) ≤
        right T' (fun k => mean (lawWith (ν G) (Notes.gather p rid (curry k rid) l n') H) fun r =>
          Θ (post (update r.1.1 U (k (rid, U), (S.read p (.seed rid U) w).2))) r.2 r.1.2 k) +
          (e + l.length * (.ofReal δ + most * (t / Fintype.card G.Dg))) := by
      have := ih (fun V hV => hl V (List.mem_cons_of_mem _ hV)) (fun a => post (update a U (S.read p (.seed rid U) w))) hk' g' (by omega)
      refine le_of_eq_of_le ?_ (this.trans_eq ?_)
      · simp only [left, reads]
        exact congrArg _ (funext fun f => congrArg _ (funext fun τ => by rw [← ho.read f τ]))
      · simp only [right, fill_some hT]
    have shape (k : G.Dg × G.Sets → G.Stream) : (Notes.gather p rid (curry k rid) (U :: l) n : Prog G.Hash (Hash.Ans G) _) =
        n.lay c (k (rid, U)) >>= fun n' => n'.stream c >>= fun r =>
          (fun a => (update a.1 U (k (rid, U), (S.read p (.seed rid U) r.1).2), a.2)) <$> Notes.gather p rid (curry k rid) l r.2 := by
      rw [Notes.gather, hk]; rfl
    simp only [shape]
    obtain ⟨x, y, i, hx, hy, hp, hs⟩ := id lv
    rcases g.live rid p lv κ hk U hU with z | ⟨w, ho, hT⟩
    · have o : n.Open c := ⟨⟨κ.2, hk, rfl⟩, hU, z⟩
      have np : n.noted c.2.2.1 = some p := by rw [g.noted x rid hx, hy, ← hp]; rfl
      refine (lay_le near g np o (hm _) (t := t) (e := e + l.length * (.ofReal δ + most * (t / Fintype.card G.Dg))) (by omega) (fun _ _ => one ..) (fun n' k =>
        mean (lawWith (ν G) (n'.stream c >>= fun r => (fun a => (update a.1 U (k (rid, U), (S.read p (.seed rid U) r.1).2), a.2)) <$>
          Notes.gather p rid (curry k rid) l r.2) H) fun r => Θ (post r.1.1) r.2 r.1.2 k) fun κ' w inj new => ?_).trans_eq ?_
      · simp only [(holds_laid n inj w).stream, pure_bind, mean_lawWith_map]
        exact next hk (g.lay np o inj new (hm _) le_rfl (.inl ⟨x, hx⟩) w) (holds_laid n inj w) (update_self ..)
      · simp only [mean_lay _ np o, List.length_cons]
        congr 1
        push_cast
        ring
    · have o : ¬ n.Open c := fun o => by
        obtain ⟨_, a, -⟩ := ho
        exact Option.some_ne_none _ (a.symm.trans o.2.2)
      simp only [lay_shut o, pure_bind, Holds.stream (c := c) ho, mean_lawWith_map]
      refine (next hk (g.mono (by omega)) ho hT).trans ?_
      simp only [List.length_cons]
      gcongr
      exact Nat.le_succ _

theorem run_le (D : Inside S P Prop) {n : Notes S P} {H T m u r l} (g : Good X n H T m u) (o : Orderly X D m)
    (s : D.Spent (Core.weight most b) r) (s' : D.Spent Core.lays l) (ht : u + r ≤ t) :
    left n (runT D n.keys H) ≤ right T (runL X D H n) + (r * (t / Fintype.card G.Dg) + l * .ofReal δ) := by
  induction D generalizing n H T m u r l with
  | ret a =>
    refine le_trans (le_of_eq ?_) le_self_add
    simp only [left, right, runT, runL, Prog.serve, lawWith, mean_pure, mean_const]
  | draw μ D ih =>
    have a : runT (.draw μ D) n.keys H = fun f τ => mean μ fun x => runT (D x) n.keys H f τ := funext₂ fun f τ => mean_bind ..
    have b : runL X (.draw μ D) H n = fun k => mean μ fun x => runL X (D x) H n k := funext fun k => mean_bind ..
    rw [a, b, left_mean, right_mean, ← mean_add_const]
    exact mean_mono _ fun x _ => ih x g (o x) (s x) (s' x) ht
  | ask c D ih =>
    obtain ⟨allows, o⟩ := o
    obtain ⟨w₁, s⟩ := s
    obtain ⟨w₂, s'⟩ := s'
    have step {n' : Notes S P} {H' T' u'} (a : c.Ans) (g' : Good X n' H' T' (m.after c a) u') (hu : u' ≤ u + c.weight most b) :=
      ih a g' (o a) (s a) (s' a) (by omega)
    have pay {i j : ℕ} (hi : i ≤ c.weight most b) (hj : j ≤ c.lays) :
        ((r - c.weight most b : ℕ) * (t / Fintype.card G.Dg) + (l - c.lays : ℕ) * ENNReal.ofReal δ : ℝ≥0∞) +
          (j * .ofReal δ + i * (t / Fintype.card G.Dg)) ≤ r * (t / Fintype.card G.Dg) + l * .ofReal δ := by
      rw [add_comm (j * _ : ℝ≥0∞), add_add_add_comm, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add]
      gcongr <;> omega
    have free := (le_self_add.trans (pay (Nat.zero_le _) (Nat.zero_le _)))
    have unit {k : ℕ} (hk : k ≤ u) (hw : 1 ≤ c.weight most b) : ((r - c.weight most b : ℕ) * (t / Fintype.card G.Dg) +
        (l - c.lays : ℕ) * ENNReal.ofReal δ : ℝ≥0∞) + k / Fintype.card G.Dg ≤ r * (t / Fintype.card G.Dg) + l * .ofReal δ := by
      refine le_trans ?_ (pay hw (Nat.zero_le _))
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
      gcongr
      omega
    rw [show runT (.ask c D) n.keys H = _ from funext₂ (runT_ask c D _ H), show runL X (.ask c D) H n = _ from funext (runL_ask X c D H n)]
    cases c with
    | hash z =>
      by_cases hz : ∃ x, z = .name x
      · obtain ⟨x, rfl⟩ := hz
        simp only [trueCode, lateCode, mean_lawWith_map, lawWith_call, left_mean, right_mean]
        rcases hx : H (.name x) with _ | rid
        · obtain ⟨C, hC, c₁, c₂⟩ := g.used
          rw [ν_none hx, mean_map, mean_map]
          refine (common _ (B := fun rid : G.Dg => rid ∈ (C : Set G.Dg)) (fun _ => left_le_one (runT_le _ _ _))
            (fun rid _ ok => step rid (g.name hx ⟨fun x' e => ok (c₁ x' _ e), fun c e d => ok (d ▸ c₂ c e)⟩) le_rfl)
            (mean_unif_set _ #C (Set.encard_coe_eq_coe_finsetCard C).le)).trans (add_le_add le_rfl (unit hC le_rfl))
        · rw [ν_some hx, mean_pure, mean_pure]
          dsimp only
          rw [(g.again hx).1]
          exact (step rid (g.again hx).2 (Nat.le_add_right ..)).trans (add_le_add le_rfl free)
      · have e (k) : lateCode X k (.hash z) n = (·, n) <$> call z := by
          cases z <;> first | rfl | exact absurd ⟨_, rfl⟩ hz
        have e' (a) : m.after (S := S) (P := P) (.hash z) a = m := by
          cases z <;> first | rfl | exact absurd ⟨_, rfl⟩ hz
        simp only [trueCode, e, mean_lawWith_map, lawWith_call, left_mean, right_mean]
        rw [← mean_add_const]
        refine mean_mono _ fun a ha => (step a.1 ((e' a.1).symm ▸ g.other fun x => ?_) (Nat.le_add_right ..)).trans (add_le_add le_rfl free)
        rcases hH : H z with _ | v
        · rw [ν_none hH] at ha
          obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
          exact update_of_ne (fun d => hz ⟨x, d.symm⟩) _ _
        · rw [ν_some hH] at ha
          cases (PMF.mem_support_pure_iff _ _).1 ha
          rfl
    | salt i =>
      obtain ⟨N, hN, inN⟩ := g.inputs
      simp only [trueCode, lateCode, mean_lawWith_map, mean_lawWith_sample, left_mean, right_mean]
      let B : Finset G.Dg := N.image fun x => ((X.parse x).map (·.salt i)).getD (Classical.arbitrary _)
      exact (common _ (B := fun a : G.Dg => a ∈ (B : Set G.Dg)) (fun _ => left_le_one (runT_le _ _ _))
        (fun a _ ok => step a (g.salt allows fun x y e hy d => ok (mem_image.2 ⟨x, inN x e, by rw [hy, ← d]; rfl⟩)) (Nat.le_add_right ..))
        (mean_unif_set _ #B (Set.encard_coe_eq_coe_finsetCard B).le)).trans (add_le_add le_rfl (unit (card_image_le.trans hN) le_rfl))
    | admit x κ =>
      simp only [trueCode, lateCode, mean_lawWith_pure]
      exact (step () (g.admit allows) (Nat.le_add_right ..)).trans (add_le_add le_rfl free)
    | keys =>
      simp only [trueCode, lateCode, mean_lawWith_pure]
      exact (step _ g (Nat.le_add_right ..)).trans (add_le_add le_rfl free)
    | page y =>
      simp only [trueCode, lateCode, mean_lawWith_pure]
      rcases hy : n.book y with _ | a
      · simp only [leaf_none hy, mean_lawWith_sample_seq, mean_lawWith_pure, right_mean]
        have : left n (fun f τ => runT (D (τ y)) n.keys H f τ) =
            mean (unif Y.Page) fun a => left { n with book := update n.book y (some a) } (runT (D a) n.keys H) := by
          simp only [left]
          rw [mean_comm (unif Y.Page)]
          refine congrArg _ (funext fun f => (fill_one hy fun τ => runT (D (τ y)) n.keys H (fill n.fn f) τ).trans ?_)
          simp only [fill_some (update_self y _ n.book)]
        rw [this, ← mean_add_const]
        exact mean_mono _ fun a _ => (step a (g.page hy) le_rfl).trans (add_le_add le_rfl free)
      · simp only [leaf_some hy, mean_lawWith_pure]
        refine le_of_eq_of_le ?_ ((step a g (Nat.le_add_right ..)).trans (add_le_add le_rfl free))
        simp only [left, fill_some hy]
    | seed c =>
      simp only [trueCode, lateCode, mean_lawWith_pure]
      split
      · rename_i yes
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 yes.2.1
        have hw : 1 + (most + b) ≤ r := w₁
        refine ((lay_le near g hp yes.2.2 (hm _) (t := t) (e := (r - (Core.seed c).weight most b : ℕ) * (t / Fintype.card G.Dg) +
          (l - (Core.seed c).lays : ℕ) * ENNReal.ofReal δ) (by omega) (fun _ _ => runT_le ..) (fun n' k =>
          mean (lawWith (ν G) (n'.cell c) H) fun r => runL X (D r.1.1) r.2 r.1.2 k) fun κ w inj new => ?_).trans_eq ?_).trans
          (add_le_add le_rfl (pay (i := most) (j := 1) (by show _ ≤ 1 + (most + b); omega) le_rfl))
        · have a : (laid n c κ w).fn c = some (κ, w.2) := update_self c _ n.fn
          simp only [cell_some a, mean_lawWith_pure]
          refine le_of_eq_of_le ?_ (step (κ, w.2) (g.lay hp yes.2.2 inj new (hm _) (u' := u + (1 + (most + b))) (by omega) (.inr (by omega)) w) le_rfl)
          simp only [left, fill_some a]
          rfl
        · simp only [mean_lay _ hp yes.2.2, curry, Nat.cast_one, one_mul, add_assoc]
      · rename_i no
        rcases hc : n.fn c with _ | a
        · simp only [cell_none hc, mean_lawWith_sample_seq, mean_lawWith_pure, right_mean]
          have : left n (fun f τ => runT (D (f c)) n.keys H f τ) =
              mean (unif _) fun a => left { n with fn := update n.fn c (some a) } (runT (D a) n.keys H) := by
            refine (fill_one hc fun f => mean (unif Y.Book) fun τ => runT (D (f c)) n.keys H f (fill n.book τ)).trans ?_
            simp only [left, fill_some (update_self c _ n.fn)]
          rw [this, ← mean_add_const]
          exact mean_mono _ fun a _ => (step a (g.seed hc no) (by show _ ≤ u + (1 + (most + b)); omega)).trans (add_le_add le_rfl free)
        · simp only [cell_some hc, mean_lawWith_pure]
          refine le_of_eq_of_le ?_ ((step a g (Nat.le_add_right ..)).trans (add_le_add le_rfl free))
          simp only [left, fill_some hc]
    | values p rid =>
      obtain ⟨x, y, i, hx, hy, hp, hs⟩ := allows
      obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 (g.admitted.1 (g.salted _ hs).1)
      have len : (univ.erase G.plus).toList.length ≤ Fintype.card G.Sets := by
        rw [length_toList]; exact card_erase_le
      have hw : (most + b) * Fintype.card G.Sets ≤ r := w₁
      have big : most * (univ.erase G.plus).toList.length ≤ (most + b) * Fintype.card G.Sets := Nat.mul_le_mul (Nat.le_add_right ..) len
      simp only [trueCode, lateCode, mean_lawWith_pure, if_pos (g.salted _ hs).2, hk]
      have := gather_le near hm (κ := κ) (rid := rid) ⟨x, y, i, g.names _ hx, hy, hp, hs⟩ (fun a => runT (D a) (some κ) H) (fun _ => runT_le _ _ _)
        (fun a H n k => runL X (D a) H n k) (u' := u + (most + b) * Fintype.card G.Sets) (t := t) (by omega)
        (fun a n' T' hk' g' => hk' ▸ step a g' le_rfl) (univ.erase G.plus).toList (fun U hU => ne_of_mem_erase (mem_toList.1 hU)) id hk g (by omega)
      refine le_of_eq_of_le ?_ (this.trans (add_le_add (le_of_eq ?_) (le_trans (le_of_eq ?_) (pay big len))))
      · refine congrArg _ (funext₂ fun f τ => congrArg (fun a => runT (D a) (some κ) H f τ) (funext fun U => ?_))
        rw [id, reads_apply]
        by_cases d : U = G.plus
        · rw [if_pos d, if_neg fun h => ne_of_mem_erase (mem_toList.1 h) d]
        · rw [if_neg d, if_pos (mem_toList.2 (mem_erase.2 ⟨d, mem_univ _⟩)), hk]; rfl
      · rfl
      · push_cast; ring

end MoulinTables.Opened.Near
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified Near
open scoped ENNReal

theorem hostsNear : HostsNear := by
  intro G _ Y S P X δ most b pos near hm _ D t l o s s'
  have g : Good X ({} : Notes S P) (fun _ => none) (fun _ => none) {} 0 :=
    ⟨⟨False.elim, nofun⟩, nofun, nofun, nofun, nofun, fun _ _ h => (h rfl).elim, fun _ _ _ _ => nofun, ⟨∅, le_rfl, fun _ h => (h rfl).elim⟩,
      ⟨∅, le_rfl, nofun, fun _ h => (h rfl).elim⟩, ⟨∅, le_rfl, fun _ h => (h rfl).elim⟩⟩
  have law {σ : Type} (x : Prog G.Hash (Hash.Ans G) (Prop × σ)) :
      G.oracle.law (Prod.fst <$> x) True = mean (lawWith (ν G) x fun _ => none) fun r => ind r.1.1 := by
    rw [Env.law_true]
    exact (mean_pure _ _).trans (mean_lawWith_map ..)
  have a : trueChance D = left {} (runT D none fun _ => none) := by simp only [trueChance, law]; rfl
  have b : lateChance X D = right (fun _ => none) (runL X D (fun _ => none) {}) := by
    simp only [lateChance, law]
    exact (mean_unif_congr (Equiv.curry _ _ _) fun k => mean (lawWith (ν G) (D.serve (lateCode X k) {}) fun _ => none) fun r => ind r.1.1).symm
  have fin : lateChance X D ≠ ⊤ := mean_ne_top _ fun _ => PMF.coe_le_one _ _
  have := run_le near hm D g o s s' (t := t) (by omega)
  rw [← b] at this
  have top : (t * (t / Fintype.card G.Dg) + l * .ofReal δ : ℝ≥0∞) ≠ ⊤ := by
    have : (Fintype.card G.Dg : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    finiteness
  refine (toReal_le_add fin top (a ▸ this)).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 top).1 (ENNReal.add_ne_top.1 top).2]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofReal pos]
  ring

end MoulinTables.Opened
