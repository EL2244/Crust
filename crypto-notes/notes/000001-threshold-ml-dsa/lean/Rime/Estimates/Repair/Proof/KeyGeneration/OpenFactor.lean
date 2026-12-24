import Rime.Estimates.Repair.Proof.KeyGeneration.NameCount
import Rime.Estimates.Repair.Proof.KeyGeneration.OpenRoute
import Rime.Estimates.Repair.Proof.Via
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Opening
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G}
abbrev Img (G : Setting) := Dig × Party G × Seed
abbrev Pads (p : Dig × Party G) := Fin (dealtBy p.2).length → Wide
abbrev stem (x : Img G) : Dig × Party G := (x.1, x.2.1)
abbrev Both (x : Img G) := Dig × Pads (stem x)
abbrev Low' (T : Signer G) := Ora T ⊕ Cell G
def into : (z : Low' T) → Prog (Img G ⊕ Low' T) (Two Both (Below T)) (Below T z)
  | .inl (.h (.image V j x)) => call (Sum.inl (V, j, x))
  | .inr (.pad ..) => pure 0
  | z => call (Sum.inr z)
def route (lv : ℕ) : Route T
  | .inl (.h (.image V j x)) => readImage lv V j x
  | .inr (.pad ..) => pure 0
  | z => call z
theorem cases_low {P : Low' T → Prop} (a : ∀ V j x, P (.inl (.h (.image V j x)))) (b : ∀ V j d, P (.inr (.pad V j d)))
    (c : ∀ z, Marked z = false → P z) (z : Low' T) : P z := by
  rcases z with (x | _ | _ | _) | x
  · cases x <;> first | exact a .. | exact c _ rfl
  · exact c _ rfl
  · exact c _ rfl
  · exact c _ rfl
  · cases x <;> first | exact b .. | exact c _ rfl
theorem into_plain {z : Low' T} (h : Marked z = false) : into z = call (Sum.inr z) := by
  rcases z with (x | _ | _ | _) | x <;> (try cases x) <;> first | rfl | cases h
theorem keeps (lv : ℕ) : Keeps (route (T := T) lv) lv :=
  ⟨fun z h => by rcases z with (x | _ | _ | _) | x <;> (try cases x) <;> (first | rfl | cases h), fun _ _ _ => rfl⟩
def init (x : Key × Dig × Mat) : Box' T := ⟨x.1, x.2.1, x.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none,
  fun _ _ => none, [], [], [], none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩
def ending (c : Win) (o : Option Dealt.Output) (s : Box' T) : Low T Bool :=
  if s.won then pure true else if s.lost then pure false else
    match o, s.group with
    | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
    | _, _ => pure false
variable (C' : PieceSet G) (ld : Party G) (c : Win)
theorem boxed_eq (lv : ℕ) : boxed C' ld lv T c =
    Game.on (laws Ora.law Cell.law) (V := Below T) (begin (unif _) init) (answer C' ld lv) (ending c) := rfl
theorem ending_via {Z : Type} {V : Z → Type} (o s) : ∃ p : P Bool, ∀ r : (z : Low' T) → Prog Z V (Below T z),
    (ending c o s).via r = p.via fun y => r (.inl (.f y)) := by
  unfold ending; split_ifs
  · exact ⟨pure true, fun _ => rfl⟩
  · exact ⟨pure false, fun _ => rfl⟩
  split
  · exact ⟨_, fun r => by rw [Sess.verdict_via, via_via]; exact congrArg (Prog.via · _) (funext fun y => via_call ..)⟩
  · exact ⟨pure false, fun _ => rfl⟩
theorem ending_route (lv o s) : (ending (T := T) c o s).via (route lv) = ending c o s := by
  obtain ⟨p, h⟩ := ending_via c o s
  refine (h _).trans ((h fun z => call z).symm.trans ?_)
  generalize ending c o s = q
  induction q with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
def toFactor : Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (Both (G := G)) Bool :=
  atop (laws Ora.law Cell.law) (unif _) init (fun x s => (answer C' ld 11 x s).via into) fun o s => (ending c o s).via into
variable (B : Caller T)
def run11 : Low T Bool := play (begin (unif _) init) (answer C' ld 11) (ending c) B
theorem boxed_route {lv : ℕ} (e : lv = 11 ∨ lv = 12) : (boxed C' ld lv T c).chance B =
    (lazy (laws Ora.law Cell.law) ((run11 C' ld c B).via (route lv)) (fun _ => none) true).toReal := by
  rw [boxed_eq, chance_on, run11, via_play]
  simp only [rt_answer (keeps lv) C' ld _ e, ending_route]; rfl
def lift {Z' : Type} {V' : Z' → Type} (e : (x : Img G) → Prog Z' V' (Both x)) :
    (y : Img G ⊕ Low' T) → Prog (Low' T ⊕ Z') (Two (Below T) V') (Two Both (Below T) y)
  | .inl x => second (e x) | .inr z => call (Sum.inl z)
theorem world {Z' : Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) (e : (x : Img G) → Prog Z' V' (Both x)) :
    (Hop.box ν' () (fun x u => (·, u) <$> e x) fun _ => True).chance ((toFactor C' ld c).run B) =
    (lazy (laws (laws Ora.law Cell.law) ν') ((run11 C' ld c B).via fun z => (into z).via (lift e)) (fun _ => none) true).toReal := by
  have s {β : Type} (p : Prog (Img G ⊕ Low' T) (Two Both (Below T)) β) :
      Prod.fst <$> p.serve (Hop.under (Below T) fun x u => (·, u) <$> e x) () = p.via (lift e) :=
    serve_fst (fun | .inl x, _ => by simp [Hop.under, second, lift] | .inr z, _ => rfl) p ()
  rw [toFactor, box_atop (fun _ _ => True) _ _ (fun _ => trivial) (fun x _ _ _ => ⟨s _, leaves_true _⟩)
    (fun _ _ _ _ => ⟨s _, leaves_true _⟩), chance_on, run11, via_play]
  simp only [via_via]; rfl
abbrev Plain' (T : Signer G) := {z : Low' T // Marked z = false}
variable {Y : Type} {U : Y → Type}
def toCore (e : (x : Img G) → Prog Y U (Both x)) (z : Low' T) : Prog (Plain' T ⊕ Y) (Two (fun z => Below T z.1) U) (Below T z) :=
  if h : Marked z = false then call (Sum.inl (⟨z, h⟩ : Plain' T)) else match z with
    | .inl (.h (.image V j x)) => second (e (V, j, x))
    | .inr (.pad ..) => pure 0
    | z => sample (laws Ora.law Cell.law z)
theorem toCore_image (e : (x : Img G) → Prog Y U (Both x)) (V j x) :
    toCore (T := T) e (.inl (.h (.image V j x))) = second (e (V, j, x)) := dif_neg Bool.noConfusion
theorem toCore_pad (e : (x : Img G) → Prog Y U (Both x)) (V j x) : toCore (T := T) e (.inr (.pad V j x)) = pure 0 := dif_neg Bool.noConfusion
def plainLaw (z : Plain' T) : PMF (Below T z.1) := laws Ora.law Cell.law z.1
theorem core_world (tl : Tools) (ν : (y : Y) → PMF (U y)) (e : (x : Img G) → Prog Y U (Both x)) (p : Low T Bool) :
    lazy (laws (laws Ora.law Cell.law) ν) (p.via fun z => (into z).via (lift e)) (fun _ => none) =
    lazy (laws plainLaw ν) (p.via (toCore e)) fun _ => none := by
  rw [← tl.tables.1 _ _ _ _ (Two (Below T) U) (laws plainLaw ν) (laws (laws Ora.law Cell.law) ν) (Sum.map Subtype.val id)
    (fun | .inl _ => id | .inr _ => id) _ (Subtype.val_injective.sumMap injective_id)
    (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _), via_via]
  congr 2; funext z
  induction z using cases_low with
  | a V j x => rw [toCore_image, second, via_via]; exact via_call ..
  | b => rw [toCore_pad]; rfl
  | c z h => rw [into_plain h, toCore, dif_pos h]; rfl
theorem core_low (tl : Tools) (ν : (y : Y) → PMF (U y)) (e : (x : Img G) → Prog Y U (Both x)) (p : Low T Bool) (lv : ℕ)
    (d : Y → Low' T) (m : (y : Y) → Below T (d y) → U y) (inj : Injective d) (mk : ∀ y, Marked (d y))
    (law : ∀ y, (laws Ora.law Cell.law (d y)).map (m y) = ν y)
    (img : ∀ x, (e x).via (fun y => m y <$> call (d y)) = readImage lv x.1 x.2.1 x.2.2) :
    lazy (laws Ora.law Cell.law) (p.via (route lv)) (fun _ => none) = lazy (laws plainLaw ν) (p.via (toCore e)) fun _ => none := by
  rw [← tl.tables.1 _ _ _ _ (Below T) (laws plainLaw ν) (laws Ora.law Cell.law) (Sum.elim Subtype.val d)
    (fun | .inl _ => id | .inr y => m y) _ (Subtype.val_injective.sumElim inj fun a b h => by simpa [h, mk] using a.2)
    (fun | .inl _ => PMF.map_id _ | .inr y => law y), via_via]
  congr 2; funext z
  induction z using cases_low with
  | a V j x => rw [toCore_image, second, via_via]; simp only [via_call]; exact (img (V, j, x)).symm
  | b => rw [toCore_pad]; rfl
  | c z h => rw [(keeps lv).plain z h, toCore, dif_pos h]; rfl
theorem unif_fst (A A' : Type) [Fintype A] [Fintype A'] [Nonempty A] [Nonempty A'] : (unif (A × A')).map Prod.fst = unif A := by
  ext a
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, unif, PMF.uniformOfFintype_apply, Fintype.card_prod]
  simp [Finset.sum_ite_eq, ENNReal.mul_inv, mul_left_comm, ENNReal.mul_inv_cancel]
theorem world_false (tl : Tools) : (factoring Dig Pads stem false).chance ((toFactor C' ld c).run B) = (boxed C' ld 11 T c).chance B := by
  rw [boxed_route C' ld c B (.inl rfl), core_low tl (fun x : Img G => unif (Both x)) call _ 11 (fun x => .inl (.h (.image x.1 x.2.1 x.2.2)))
    (fun _ => id) (fun x y h => by cases x; cases y; simp_all [Prod.ext_iff]) (fun _ => rfl) (fun _ => PMF.map_id _) fun _ => rfl,
    ← core_world tl]
  exact world C' ld c B _ _
abbrev Cells (G : Setting) := Img G ⊕ (Dig × Party G) × Dig
def spot : Cells G → Low' T | .inl x => .inl (.h (.image x.1 x.2.1 x.2.2)) | .inr c => .inr (.pad c.1.1 c.1.2 c.2)
def cut : (y : Cells G) → Below T (spot y) → SmallRange.Cell (Img G) Dig Pads y | .inl _ => Prod.fst | .inr _ => id
theorem spot_inj : Injective (spot (T := T)) := by
  rintro (⟨_, _, _⟩ | ⟨⟨_, _⟩, _⟩) (⟨_, _, _⟩ | ⟨⟨_, _⟩, _⟩) h <;> cases h <;> rfl
theorem world_true (tl : Tools) : (factoring Dig Pads stem true).chance ((toFactor C' ld c).run B) = (boxed C' ld 12 T c).chance B := by
  refine (world C' ld c B _ _).trans ?_
  rw [core_world tl, boxed_route C' ld c B (.inr rfl)]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (core_low tl _ _ _ 12 spot cut spot_inj ?_ ?_ fun _ => rfl).symm
  · rintro (_ | _) <;> rfl
  · rintro (x | _)
    · exact unif_fst Dig (Pads (stem x))
    · exact PMF.map_id _
theorem weigh_via {Z Q' Z' β : Type} {V : Z → Type} {R' : Q' → Type} {V' : Z' → Type} {o : Q' → Bool} {k m n : ℕ} {p : Prog Z V β}
    (h : Law.Plain (fun _ => true) p n) {r : (z : Z) → Prog (Q' ⊕ Z') (Two R' V') (V z)} (hr : ∀ z, Weigh o k (r z) m) :
    Weigh o k (p.via r) (n * m) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask z f ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.2.1.ne'
    exact weigh_mono (weigh_bind (hr z) fun v => ih v (h.2.2 v)) (by simp [Nat.succ_mul, add_comm])
theorem calls_none {Z β : Type} {V : Z → Type} (p : Prog Z V β) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask z f ih => exact ⟨le_rfl, ih⟩
theorem factor_hop (tl : Tools) {w M : ℕ} {v : Gains} (fit : Fit T C' ld w) (hv : v.Bounds Op.isOra B) (hM : Sends Op.isOra B M) :
    (boxed C' ld 11 T c).chance B ≤ (boxed C' ld 12 T c).chance B + v.factor (width G) (calls G w M) (2 ^ 512) := by
  have pro : (toFactor (T := T) C' ld c).Profile Op.isOra (fun _ => true) fun k => width G * max k 1 := by
    rintro x s h; cases x <;> try cases h
    refine ⟨_, Hop.via_map .., fun k => weigh_via (NP.ask_plain₀ ..) fun z => ?_⟩
    induction z using cases_low with
    | a => exact weigh_below rfl (le_max_left ..)
    | b => trivial
    | c z h => rw [into_plain h]; exact weigh_side _ (le_max_right ..)
  have one (z : Low' T) : Law.Calls (onBelow fun _ => true) (into z) (1 * true.toNat) := by
    induction z using cases_low with
    | a => exact calls_one _
    | b => trivial
    | c z h => rw [into_plain h]; exact calls_one _
  have st : (toFactor (T := T) C' ld c).Steps Op.isOra (onBelow fun _ => true) (fun _ => True) (work G w) := by
    refine ⟨fun _ _ _ => trivial, fun x s _ _ => spends_of ?_ (leaves_true _), fun o s _ => ?_⟩
    · exact Law.calls_mono (calls_via (NP.answer_calls₀ fit 11 x s) one) (one_mul _).le
    · obtain ⟨p, h⟩ := ending_via c o s
      show Law.Calls _ ((ending c o s).via into) _
      rw [h]; exact Law.calls_mono (calls_via (k := 0) (calls_none p) fun y => calls_call _ le_rfl) (by simp)
  have own := (tl.owns _ _ _ _ _ _ _ _ _ _ _ B M hM).1 _ _ st
  have := tl.factors _ _ Dig Pads stem _ _ (2 ^ 512) false (by positivity)
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul])
    ((tl.passes _ _ _ _ _ _ _ _ _ _ _ _ pro).1 ⟨init 0⟩ B v _ own hv)
  rw [Bool.not_false, world_false C' ld c B tl, world_true C' ld c B tl] at this
  simpa [Gains.under, calls] using this
end Rime.Estimates.Repair.Still.Keygen.Opening
