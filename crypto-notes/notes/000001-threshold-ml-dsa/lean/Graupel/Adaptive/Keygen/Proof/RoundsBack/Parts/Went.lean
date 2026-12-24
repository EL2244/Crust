import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Wary
import Graupel.Adaptive.Keygen.Messages
/-! # Part (b) on real messages: a win needs that the party of the term went on -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Start (merge merge_right merge_none)
open Graupel.Keygen.Whole.Mirror (map_same)
open Graupel.Keygen.Whole.Counting (serve_one)
open Graupel.Keygen.Links.Counts (Weighs)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_ite costs_elim costs_drawn costs_serve costs_of_calls sided)
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Move Calm Tags Pot Table' tracked ground tossed marked)
open scoped ENNReal
set_option exponentiation.threshold 600
namespace Gone

/-! ## The game with one party and no naming -/
section
variable {Λ : Keygen.Links.Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count}
theorem wired_free {B : Wire.Adversary Λ T N F} (u : Law.Calls Sum.isRight (B ()) 0) :
    Law.Calls Sum.isRight (Wire.wired Λ T N h loads F c false B ()) 0 := by
  let w (x : Solo.Call T N F ⊕ Names) : ℕ := x.isRight.toNat
  have one (e x) (k : Wire.Desk Λ) : Weighs (sided w 0) (Wire.serving Λ T N h loads F e false x k) x.isRight.toNat := by
    rcases x with (x | z | x | ⟨i, o⟩ | j | z | _) | σ
    · exact costs_map (costs_ite (fun _ => Wire.weighs_solo _ le_rfl) trivial)
    · exact costs_map (Wire.weighs_solo _ le_rfl)
    · exact costs_map (Wire.weighs_note ..)
    · exact costs_ite (fun _ => trivial) (Wire.weighs_ordered (a := 0) (l := 0) (r := 0) (d := 0) (fun _ => le_rfl) (fun _ => le_rfl)
        (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) ..)
    · exact costs_ite (fun _ => trivial) (costs_le (Wire.weighs_solo _ le_rfl) (m := 0) (fun u => costs_elim trivial fun u =>
        costs_add (m := 0) (Wire.weighs_solo _ le_rfl) fun _ => costs_add (n := 0) (m := 0) (Wire.weighs_shows ..) fun _ => trivial) le_rfl)
    · exact costs_ite (fun _ => costs_map (Wire.weighs_note ..)) trivial
    · trivial
    · exact costs_ite (fun _ => trivial) (costs_ite (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
  have all : Weighs w (Wire.wired Λ T N h loads F c false B ()) 0 := by
    refine costs_drawn fun e => costs_add (n := 0) (m := 0) (costs_serve (w := sided w 0) (fun x t => ?_)
      (costs_serve (one e) (costs_of_calls (d := 1) u fun _ => (one_mul _).ge) _) _) fun _ => trivial
    rcases x with x | x
    · exact ⟨le_rfl, fun _ => trivial⟩
    cases x with
    | read z => exact costs_elim (fun _ _ => trivial) fun _ => trivial
    | _ => trivial
  exact all.calls fun _ => le_rfl
theorem solo_zero {B : (solo T N h F c).Adversary} (u : Law.Calls Sum.isRight (B ()) 0) : (solo T N h F c).chance N (others N h) B = 0 := by
  rw [Keygen.Whole.Host.chance, Env.pr_eq_mean, ENNReal.toReal_eq_zero_iff]
  refine .inl ((mean_pure ..).trans ((Plays.mean_solo ..).trans (le_antisymm (mean_le _ fun b m => ?_) zero_le)))
  have start : b.2.1.round = 21 ∧ b.2.1.changed = false := by
    simp only [Plays.Lone.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨_, -, _, -, _, -, rfl⟩ := m
    exact ⟨rfl, rfl⟩
  refine (mean_lawWith_seq ..).trans_le ((mean_lawWith_serve ..).trans_le (mean_le _ fun r m => ?_))
  suffices step : ∀ x (z : (Bool × Plays.Lone T N F) × Answers) n, (Sum.isRight x).toNat ≤ n → n = 0 ∧ z.1.2.2.1 = b.2.1 →
      ∀ r ∈ (under (ro dist) ((solo T N h F c).ideal N (others N h)) x z).support, n - (Sum.isRight x).toNat = 0 ∧ r.2.1.2.2.1 = b.2.1 by
    obtain ⟨_, -, still⟩ := lawWith_inv_calls (Inv := fun n (z : (Bool × Plays.Lone T N F) × Answers) => n = 0 ∧ z.1.2.2.1 = b.2.1)
      step u ⟨rfl, rfl⟩ r m
    refine mean_le _ fun y q => ?_
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q
    exact (ind_neg fun won => by rw [still, start.2] at won; exact nomatch won.1).le
  clear m
  refine fun x z n l i r m => ⟨by omega, ?_⟩
  obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨⟨named, K, v, g⟩, t⟩ := z
  obtain ⟨rfl, rfl⟩ : n = 0 ∧ v = b.2.1 := i
  rcases x with x | σ
  swap
  · exact absurd l Nat.one_pos.not_ge
  obtain ⟨y₁, q₁, rfl⟩ := mem_lawWith_map.1 q
  obtain ⟨y₂, q₂, rfl⟩ := mem_lawWith_map.1 q₁
  rcases x with x | z | o | i | i | d <;> simp only [Solo.answer] at q₂
  · split_ifs at q₂
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q₂; rfl
    · rw [mem_lawWith_pure.1 q₂]
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q₂; rfl
  · rw [Solo.step, if_neg (by rw [start.1]; decide), show b.2.1.view.take b.2.1.round o = none by rw [start.1]; cases o <;> rfl] at q₂
    rw [mem_lawWith_pure.1 q₂]
  · rw [mem_lawWith_pure.1 q₂]
  · rw [mem_lawWith_pure.1 q₂]
  · rw [if_neg fun e => absurd (start.1.symm.trans e.2.1) (by decide)] at q₂
    rw [mem_lawWith_pure.1 q₂]
end

variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} (s : Crs (Base N))
abbrev Wanted (T : ℕ) {N : ℕ} (J : Rounds.Joint N) (F : Primitives E) := Wire.Call J.late T N F ⊕ Rounds.Below J
abbrev Wanted.Ans : Wanted T J F → Type := Two (Wire.Call.Ans J.late T N F) (Rounds.Below.Ans J)

/-! ## The first field of the stage -/
theorem calm_mono {Q α : Type} {R : Q → Type} {G G' : Q → Prop} {P : α → Prop} (i : ∀ x, G x → G' x) {p : Prog Q R α} (e : Calm G P p) :
    Calm G' P p := by
  induction p with
  | ret a => exact e
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact ⟨i x e.1, fun r => ih r (e.2 r)⟩
theorem calm_mem {Q α σ : Type} {R : Q → Type} {G : Q → Prop} {P : α → Prop} {g : (x : Q) → σ → PMF (R x × σ)} {I : σ → Prop}
    (step : ∀ x t, G x → I t → ∀ r ∈ (g x t).support, I r.2) {p : Prog Q R α} (e : Calm G P p) {t} (i : I t) :
    ∀ r ∈ (lawWith g p t).support, P r.1 ∧ I r.2 := by
  induction p generalizing t with
  | ret a => intro r m; rw [mem_lawWith_pure.1 m]; exact ⟨e, i⟩
  | draw l k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (e b) i r m
  | ask x k ih => intro r m; obtain ⟨y, q, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih y.1 (e.2 _) (step x t e.1 i y q) r m
theorem host_first (x) (v : Wire.Stage J.late T N F) : Leaves (·.2.1 = v.1) ((Rounds.host T J loads F c h).answer x v) := by
  have real (x) : Leaves (·.2.1 = v.1) (Wire.answer J.late T N loads F (.inl x) v) := by
    rw [show v = (v.1, v.2) from rfl, Rounds.answer_named x v.1]; exact Hop.leaves_map _ fun _ => rfl
  cases x with
  | seat => rfl
  | fall i =>
    show Leaves _ (if i = h.party then _ else _)
    by_cases q : i = h.party
    exacts [(if_pos q).symm ▸ Eq.refl v.1, (if_neg q).symm ▸ real (.fall i)]
  | move x => exact real (.move x)
  | stream x => exact real (.stream x)
  | hash x => exact real (.hash x)
  | order i o => exact real (.order i o)
  | look x => exact real (.look x)
variable (h) in
/-- The call does not seat h. -/
def Aside (x : Wanted T J F) : Prop := ∀ y, x ≠ .inl (.seat h.party y)
theorem within_eq {x : Wire.Call J.late T N F} (ne : Aside h (.inl x : Wanted T J F)) (v) :
    Rounds.within T J loads F c h (.inl x) v = Rounds.cells J ((Rounds.host T J loads F c h).answer x v) := by
  cases x <;> first | rfl | exact if_neg fun q => ne _ (congrArg (fun j => Sum.inl (Wire.Call.seat j _)) q)
theorem lower_first (x : Wanted T J F) (u : Rounds.Left T J F h) (ne : Aside h x) :
    ∀ r ∈ (Rounds.lower T J loads F c h x u).support, r.2.1.1 = u.1.1 := fun r m => by
  obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases x with x | z
  · rw [within_eq ne] at q; exact lawWith_leaves (Plays.leaves_via _ (host_first x u.1)) _ y q
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q; rfl
theorem lower_stays (x : Wanted T J F) (u : Rounds.Left T J F h) (e : u.1.1 = true) :
    ∀ r ∈ (Rounds.lower T J loads F c h x u).support, r.2.1.1 = true := fun r m => by
  by_cases ne : Aside h x
  · exact (lower_first x u ne r m).trans e
  obtain ⟨y, rfl⟩ : ∃ y, x = .inl (.seat h.party y) := by simpa [Aside] using ne
  obtain ⟨z, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rw [show Rounds.within T J loads F c h (.inl (.seat h.party y)) u.1 = _ from if_pos rfl] at q
  rw [mem_lawWith_pure.1 q]
/-- The field is true only if h went on. -/
theorem loose_went (x) (u : State T J F h) (i : u.2.1.1 = true → u.1.1.went h.party ≠ none) :
    ∀ r ∈ (loose T J loads F c h s x u).support, r.2.2.1.1 = true → r.2.1.1.went h.party ≠ none := fun r m => by
  obtain ⟨⟨f, C⟩, v⟩ := u
  obtain ⟨y₀, q₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨y, q, rfl⟩ := mem_lawWith_map.1 q₀
  clear q₀ m
  dsimp only at q i
  have calm {α : Type} {P : α → Prop} {p} (e : Calm (Aside h) P p) := calm_mem (g := Rounds.lower T J loads F c h) (I := (·.1.1 = v.1.1))
    (fun x t a b r m => (lower_first x t a r m).trans b) e (t := v) rfl
  have right (x : Wanted T J F) (e : x.isRight) : Aside h x := fun _ q => by rw [q] at e; cases e
  have done (e : Calm (Aside h) (·.2.went = f.went) (Rounds.moves 1 (Rounds.own T J F s) C x f)) : y.2.1.1 = true → y.1.2.went h.party ≠ none :=
    fun z => (calm e y q).1 ▸ i ((calm e y q).2 ▸ z)
  by_cases late : ∃ z, x = .late z
  · obtain ⟨z, rfl⟩ := late
    refine done ?_
    rcases z with z | z | z | ⟨i, _ | _⟩ | z | z | _
    case order.begin => exact .elim rfl fun _ => ⟨nofun, fun _ => rfl⟩
    case seat => rfl
    all_goals exact ⟨nofun, fun _ => rfl⟩
  by_cases pass : ∃ j k t, x = .pass j k t
  swap
  · exact done (calm_mono right (Rounds.calm_moves s C x f (fun z e => late ⟨z, e⟩) fun j k t e => pass ⟨j, k, t, e⟩))
  obtain ⟨j, k, t, rfl⟩ := pass
  by_cases same : j.party = h.party
  swap
  · have e : Calm (Aside h) (·.2.went h.party = f.went h.party) (Rounds.moves 1 (Rounds.own T J F s) C (.pass j k t) f) :=
      .elim rfl fun _ => .ite rfl (.bind (calm_mono right (Rounds.calm_tested ..)) fun _ => .ite rfl
        ⟨fun _ e => same (Wire.Call.seat.inj (Sum.inl.inj e)).1, fun _ => update_of_ne (Ne.symm same) ..⟩)
    exact fun z => (calm e y q).1 ▸ i ((calm e y q).2 ▸ z)
  simp only [Rounds.moves] at q
  generalize ((f.world.runs j)[k]?.bind fun a => a.kept.map (a, ·)) = o at q
  rcases o with _ | ⟨a, b⟩
  · rw [mem_lawWith_pure.1 q]; exact i
  simp only [Option.elim_some] at q
  split_ifs at q
  · rw [mem_lawWith_pure.1 q]; exact i
  obtain ⟨z, q₁, q⟩ := mem_lawWith_seq.1 q
  split_ifs at q
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q
    exact fun _ => by dsimp only; rw [same, update_self]; nofun
  · rw [mem_lawWith_pure.1 q]
    exact fun w => i ((calm (calm_mono right (Rounds.calm_tested ..)) z q₁).2 ▸ w)

/-! ## The adversary of the later rounds -/
variable (h) in
/-- Tags and tosses are private, and h gets no rows. -/
def apart : (x : Wanted T J F) → Tags J × Pot J h →
    Prog (Wire.Call J.late T N F ⊕ Names) (Tamper.Named (Wire.Call.Ans J.late T N F) Names) (x.Ans × Tags J × Pot J h)
  | .inl x, u => (·, u) <$> call (Sum.inl x)
  | .inr (.inl (.inl z)), u => (·, u) <$> sample (Wire.Cell.law J.late z)
  | .inr (.inl (.inr z)), u => (fun r => (r.1, r.2, u.2)) <$> sample (ro (fun _ => unif Key) z u.1)
  | .inr (.inr x), u => (fun r => (r.1, u.1, r.2)) <$> sample (tossed J h false x u.2)
def isCell : Wanted T J F → Bool | .inr (.inl (.inl _)) => true | _ => false
variable (loads c h) in
/-- The host lower, but for calls that no party makes. -/
def muted (x : Wanted T J F) (u : Rounds.Left T J F h) : PMF (x.Ans × Rounds.Left T J F h) := match x with
  | .inr (.inl (.inl z)) => (Wire.Cell.law J.late z).map (·, u)
  | x => Rounds.lower T J loads F c h x u
theorem muted_law {α : Type} {p : Prog (Wanted T J F) Wanted.Ans α} (e : Law.Calls isCell p 0) (u) :
    lawWith (Rounds.lower T J loads F c h) p u = lawWith (muted loads c h) p u := by
  induction p generalizing u with
  | ret a => rfl
  | draw l k ih => exact bind_congr_support _ fun b m => ih b (e b m) u
  | ask x k ih =>
    have same : Rounds.lower T J loads F c h x u = muted loads c h x u := by
      rcases x with x | (z | z) | x <;> first | rfl | exact absurd e.1 (by simp [isCell])
    exact (congrArg (PMF.bind · _) same).trans (congrArg _ (funext fun r => ih r.1 (Law.calls_mono (e.2 _) (Nat.sub_le ..)) r.2))
variable (loads c h) in
def bench : (x : Wire.Call J.late T N F ⊕ Names) → (Bool × Wire.Stage J.late T N F) × Table' J →
    PMF (Tamper.Named (Wire.Call.Ans J.late T N F) Names x × (Bool × Wire.Stage J.late T N F) × Table' J) :=
  under (ro (Wire.Cell.law J.late)) ((Rounds.host T J loads F c h).ideal N (others N h.party))
variable (loads c h) in
abbrev across := under (bench (T := T) (J := J) (F := F) loads c h) (apart h)
def Beside (u : Rounds.Left T J F h) (v : (Tags J × Pot J h) × (Bool × Wire.Stage J.late T N F) × Table' J) : Prop :=
  u = (v.2.1.2, merge v.2.2 v.1.1, v.1.2)
theorem beside_step (x : Wanted T J F) (u v) (e : Beside u v) :
    Coupled (fun r r' => r.2.1.1 = true ∨ r.1 = r'.1 ∧ Beside r.2 r'.2) 1 0 (muted loads c h x u) (across loads c h x v) := by
  obtain ⟨⟨g, z⟩, ⟨b, v⟩, t⟩ := v
  obtain rfl : u = (v, merge t g, z) := e
  rcases x with x | (x | x) | x
  · by_cases ne : Aside h (.inl x : Wanted T J F)
    swap
    · obtain ⟨y, e⟩ : ∃ y, x = .seat h.party y := by simpa [Aside] using ne
      subst e
      refine fun G G' _ le => (mean_le _ fun r m => (mean_const ..).ge.trans (mean_mono _ fun r' _ => le r r' (.inl ?_))).trans_eq
        ((add_zero _).trans (one_mul _)).symm
      obtain ⟨w, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      rw [show Rounds.within T J loads F c h (.inl (.seat h.party y)) v = _ from if_pos rfl] at q
      rw [mem_lawWith_pure.1 q]
    refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ((congrArg (PMF.map _) ((congrArg (lawWith _ · _) (within_eq ne v)).trans
      (Rounds.law_cells ..))).trans (PMF.map_comp ..)) ?_) (map_same (lawWith (ro (Wire.Cell.law J.late))
        ((Rounds.host T J loads F c h).answer x v) t) (f' := fun r => (r.1.1, (g, z), (b, r.1.2), r.2)) fun r _ => .inr ⟨rfl, rfl⟩)
    simp only [across, under, apart, lawWith_map, lawWith_call, PMF.map_comp]
    exact (congrArg (PMF.map _) ((congrArg (PMF.map _) (lawWith_map ..)).trans (PMF.map_comp ..))).trans (PMF.map_comp ..)
  · simp only [muted, across, under, apart, lawWith_map, lawWith_sample, PMF.map_comp]
    exact map_same _ fun _ _ => .inr ⟨rfl, rfl⟩
  · simp only [muted, across, under, apart, Rounds.within, lawWith_map, lawWith_call, lawWith_sample, Keygen.Links.both, PMF.map_comp]
    rcases e : g x with _ | y
    · rw [show ground J (.inr x) (merge t g) = _ from ro_none _ (z := Sum.inr x) (T := merge t g) e, ro_none _ e]
      simp only [PMF.map_comp]
      exact map_same _ fun y _ => .inr ⟨rfl, congrArg (v, ·, z) (merge_right (i := fun _ _ => propDecidable _) t g x (some y)).symm⟩
    · rw [show ground J (.inr x) (merge t g) = _ from ro_some _ (z := Sum.inr x) (T := merge t g) e, ro_some _ e]
      simp only [PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, rfl⟩)
  · simp only [muted, across, under, apart, Rounds.within, lawWith_map, lawWith_call, lawWith_sample, Keygen.Links.both, PMF.map_comp]
    exact map_same _ fun _ _ => .inr ⟨rfl, rfl⟩
variable (X : Caller T J F)
/-- The calls of all parties and of X. -/
def whole := X.serve (tracked 1 (Rounds.own T J F s)) (.start J, ∅)
variable (h) in
def later : Wire.Adversary J.late T N F := fun _ => (·.1.1) <$> (whole s X).serve (apart h) (fun _ => none, .init _)
variable {s X}
theorem whole_calls {o : Wanted T J F → Bool} {b : Bool} {k : ℕ} (tag : ∀ z, o (.inr (.inl (.inr z))) = false) (toss : ∀ z, o (.inr (.inr z)) = false)
    (seat : ∀ j y, o (.inl (.seat j y)) = b) (order : ∀ i x x', o (.inl (.order i x)) = o (.inl (.order i x')))
    (u : Law.Calls (marked (fun x => o (.inl x)) b) X k) : Law.Calls o (whole s X) k :=
  serve_one (h := tracked 1 (Rounds.own T J F s)) (fun x v => Law.calls_map.2 (Rounds.moves_calls (P := Rounds.own T J F s)
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun x => ⟨(congrArg Bool.toNat (toss x)).le, fun _ => trivial⟩)
    (fun z => ⟨(congrArg Bool.toNat (tag z)).le, fun _ => trivial⟩) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ => ⟨(congrArg Bool.toNat (seat ..)).le, fun _ => trivial⟩) order v.2 x v.1)) u _
theorem later_calls {o : Wire.Call J.late T N F ⊕ Names → Bool} {b : Bool} {k : ℕ} (seat : ∀ j y, o (.inl (.seat j y)) = b)
    (order : ∀ i x x', o (.inl (.order i x)) = o (.inl (.order i x'))) (u : Law.Calls (marked (fun x => o (.inl x)) b) X k) :
    Law.Calls o (later h s X ()) k := by
  refine Law.calls_map.2 (serve_one (h := apart h) (o := Sum.elim (fun x => o (.inl x)) fun _ => false) (fun x v => ?_)
    (whole_calls (fun _ => rfl) (fun _ => rfl) seat order u) _)
  rcases x with x | (x | x) | x
  exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial]
theorem calls_none {Q α : Type} {R : Q → Type} {o : Q → Bool} (e : ∀ x, o x = false) (p : Prog Q R α) : Law.Calls o p 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨(congrArg Bool.toNat (e x)).le, fun r => Law.calls_mono (ih r) (Nat.zero_le _)⟩
theorem chance_eq : .ofReal ((Rounds.host T J loads F c h).chance N (others N h.party) (later h s X)) =
    mean (lawWith (across loads c h) (whole s X) ((fun _ => none, .init _), (false, Rounds.first T J F), fun _ => none)) fun r =>
      win (ro (Wire.Cell.law J.late)) ((Rounds.host T J loads F c h).last r.1.1 r.2.2.1.2) r.2.2.2 := by
  refine (Env.ofReal_pr ..).trans ((Env.law_true ..).trans ?_)
  refine (mean_pure ..).trans ((mean_lawWith_seq (p := (later h s X ()).serve ((Rounds.host T J loads F c h).ideal N (others N h.party))
    (false, Rounds.first T J F)) ..).trans ((mean_lawWith_serve ..).trans ?_))
  exact (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
end Gone
open Gone in
attribute [local irreducible] wary Gone.later Wire.wired in
theorem went_le : Went := fun T N J loads E F c h A qH q M m s h1 h2 h3 lt u => by
  have v := wary_counted (h := h) u
  generalize wary T J F h A = X at v ⊢
  have count : Wire.Counted J.late T N F (later h s (X s)) qH q M := by
    refine ⟨later_calls (fun _ _ => rfl) (fun _ _ _ => rfl) ?_, later_calls (fun _ _ => rfl) (fun _ _ _ => rfl) ?_,
      later_calls (fun _ _ => rfl) (fun _ _ _ => rfl) ?_⟩
    · convert v.oracles s using 2 with x; cases x <;> rfl
    · refine Rounds.fewer (fun x => ?_) (v.hashes s)
      rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [Rounds.marked, Wire.isHash]
    · convert v.later s using 2 with x; cases x <;> rfl
  have alone := Messages.one_cell J.late T N loads E F c _ qH q M h1 h2 h3 count h.party ((Net.party_val h3 h).trans_lt lt)
  rw [solo_zero (wired_free (later_calls (b := false) (fun _ _ => rfl) (fun _ _ _ => rfl) (calls_none (fun x => by cases x <;> rfl) _))),
    zero_add] at alone
  refine le_trans ?_ (chance_eq.ge.trans (ENNReal.ofReal_le_ofReal alone))
  refine (mean_mono _ fun r m => mul_le_mul_left (ind_mono fun z => show r.2.2.1.1 ≠ true from fun w => lawWith_inv
    (Inv := fun u : State T J F h => u.2.1.1 = true → u.1.1.went h.party ≠ none) (loose_went s) _ (fun e => Bool.noConfusion e) r m w z) _).trans ?_
  have first := mean_lawWith_serve (Rounds.lower T J loads F c h) (tracked 1 (Rounds.own T J F s)) (X s) (.start J, ∅)
    (Rounds.first T J F, fun _ => none, .init _) fun r => ind (r.2.1.1 ≠ true) * verdict T J loads F c h r.1.1 (r.1.2, r.2)
  refine first.symm.trans_le ?_
  have run := Keygen.Whole.Mirror.run (Lost := fun u : Rounds.Left T J F h => u.1.1 = true) (fun x u lost r m => by
      rcases x with x | (x | x) | x
      on_goal 2 => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact lost
      all_goals exact lower_stays _ u lost r m) (beside_step (loads := loads) (c := c)) (Gone.whole s (X s))
    (s := (Rounds.first T J F, fun _ => none, .init _)) (t := ((fun _ => none, .init _), (false, Rounds.first T J F), fun _ => none))
    (by rw [Beside, merge_none])
  rw [← muted_law (whole_calls (b := false) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (calls_none (fun x => by cases x <;> rfl) _))] at run
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (Channels.win_le_one ..)) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨a, y⟩ ⟨a', y'⟩ (e | ⟨e, e'⟩)
  · exact (mul_eq_zero_of_left (ind_neg (not_not.2 e)) _).le.trans zero_le
  · obtain rfl : a = a' := e
    obtain rfl : y = (y'.2.1.2, merge y'.2.2 y'.1.1, y'.1.2) := e'
    exact mul_le_of_le_one_left' (ind_le_one _)
end Graupel.Adaptive.Keygen.RoundsBack.Part
