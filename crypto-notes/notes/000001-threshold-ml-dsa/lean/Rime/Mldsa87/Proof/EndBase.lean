import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Mldsa87.Proof.IdealSpec
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn Z α β : Type} [Fintype Cn] [Nonempty Cn] {V : Z → Type} {g : (z : Z) → V z} (O : Opener ρ Cn)

theorem digits_inj : ∀ {n a b : ℕ}, a < 256 ^ n → b < 256 ^ n → (∀ j < n, a / 256 ^ j % 256 = b / 256 ^ j % 256) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos _)
    have := digits_inj (n := n) (a := a / 256) (b := b / 256) (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega)
      fun j hj => by simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using h (j + 1) (by omega)
    simp only [pow_zero, Nat.div_one] at h0; omega
theorem named_unique (hT : T ≤ 2 ^ 72) {tk tk' : Fin T} {mu : Dig} {y : B 9} (h : Named tk mu y) (h' : Named tk' mu y) :
    tk = tk' := by
  have e : Box.tag tk = Box.tag tk' := add_right_cancel (h.symm.trans h')
  refine Fin.ext (digits_inj (n := 9) (tk.2.trans_le (hT.trans (by norm_num))) (tk'.2.trans_le (hT.trans (by norm_num)))
    fun j hj => ?_)
  simpa [Box.tag, Fin.ext_iff] using congrFun e ⟨j, hj⟩

theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fixed_call (z : Z) : fixed g (call z : Prog Z V (V z)) = .pure (g z) := rfl
theorem fixed_ite (c : Prop) [Decidable c] (p q : Prog Z V α) :
    fixed g (if c then p else q) = if c then fixed g p else fixed g q := by split_ifs <;> rfl
theorem fixed_each {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, fixed_bind, h, PMF.pure_bind, ih (v := fun i => v i.succ) fun i => h i.succ, fixed_pure]
    exact congrArg _ (Fin.cons_self_tail v)
def pickOf (filt : ℕ) (h : Bytes → Out) (x : Bytes) : Option Pick :=
  (challenge filt (h (take 64 (h x)))).map (⟨x, take 64 (h x), ·⟩)
def acceptedOf (h : Bytes → Out) (k : PK) (mu : Dig) (y : Bytes) : Option Bytes := (Strong.sigDecode y).bind fun s =>
  let x := mu.bytes ++ w1Encode (w1At k s (sampleInBall (h s.ct)))
  if size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (h x) then some x else none
variable {H : Bytes → Prog Z V Out} {h : Bytes → Out}
theorem fixed_pick (e : ∀ y, fixed g (H y) = .pure (h y)) (filt x) : fixed g (pick H filt x) = .pure (pickOf filt h x) := by
  simp only [pick, fixed_bind, fixed_map, e, PMF.pure_map, PMF.pure_bind, fixed_pure, pickOf]
theorem fixed_accepted (e : ∀ y, fixed g (H y) = .pure (h y)) (k mu y) :
    fixed g (accepted H k mu y) = .pure (acceptedOf h k mu y) := by
  unfold accepted acceptedOf
  cases Strong.sigDecode y <;> simp only [Option.elim, fixed_bind, e, PMF.pure_bind, fixed_pure, Option.bind_none, Option.bind_some]

abbrev Coins (ρ : Row) := Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)
abbrev At (ρ : Row) (T : ℕ) (α : Type) := Data ρ → Fin T → Dig → α
structure Tabs (ρ : Row) (T : ℕ) where
  (γ : B 55 → B 9) (base : Bytes → Out) (u : At ρ T (Mixes ρ)) (offs : At ρ T (Fin ρ.K → Offsets)) (coins : At ρ T (Coins ρ))
  (own : At ρ T (Fin ρ.K → Out)) (may : Data ρ → Prop) (plants stops : Prop) (halt : At ρ T (Prop → PMF Bool))
  (sums : At ρ T ((Fin ρ.K → Option Pick) → PMF (Fin ρ.K → Option (Vec 7 Fq))))
def Lone (x : Fin ρ.K → Bytes) (k : Fin ρ.K) : Prop := ∀ j, x j = x k → j = k
def pointsOf (d : Data ρ) (mu : Dig) (y : Fin ρ.K → Offsets) (u : Mixes ρ) (k : Fin ρ.K) : Bytes :=
  pointAt d.A ρ.hidden mu (aim d.A d.a.total k (y k) (u k))
def toDig (y : Bytes) : Dig := fun i => y.getD i 0
def spot (d : Data ρ) (c : Coins ρ) (x : Fin ρ.K → Bytes) (y : Bytes) : Option (Fin ρ.K) :=
  if e : ∃ k, d.All c k ∧ Lone x k ∧ x k = y then some e.choose else none
def named (γ : B 55 → B 9) (s : Slots ρ T) (mu : Dig) : Option (Fin T × Data ρ) :=
  if h : ∃ x : Fin T × Data ρ, Named x.1 mu (γ (head mu)) ∧ s x.1 = some x.2 then some h.choose else none
namespace Tabs
variable (F : Tabs ρ T)
def x : At ρ T (Fin ρ.K → Bytes) := fun d tk mu => pointsOf d mu (F.offs d tk mu) (F.u d tk mu)
def place (s : Slots ρ T) (y : Bytes) : Option Out := if y.length = 1088 then (named F.γ s (toDig y)).bind fun a =>
    if F.may a.2 then (spot a.2 (F.coins a.2 a.1 (toDig y)) (F.x a.2 a.1 (toDig y)) y).map (F.own a.2 a.1 (toDig y)) else none
  else none
def read (s : Slots ρ T) (y : Bytes) : Out := if F.plants then (F.place s y).getD (F.base y) else F.base y
def ora (s : Slots ρ T) : (x : Call ρ T) → x.Reply
  | .f y => F.read s y | .gm h => F.γ h | .digits tk mu k => (s tk).elim 0 (F.u · tk mu k)
  | .offset tk mu k => (s tk).elim (Classical.arbitrary _) (F.offs · tk mu k) | .deal _ => none | .plant .. => false | .peek .. => none
end Tabs
def State.deal (s : State ρ T) (rest : Vec 8 Fq) : Option (Vec 8 Fq) × State ρ T :=
  if s.dealt = none then (some (s.star rest), { s with dealt := some (s.star rest, s.star rest + rest) }) else (none, s)
def State.plant (s : State ρ T) (tk : Fin T) (a : Slot ρ) : Bool × State ρ T := match s.dealt with
  | some t => if s.slots tk = none ∧ (a.fits → a.lead ∈ a.H ∧ #a.H ≤ ρ.t ∧ ∀ k, O.serves (a.d k)) then
      (true, { s with slots := update s.slots tk (some ⟨s.A, t.1, a⟩) }) else (false, s)
  | none => (false, s)
def State.mark (s : State ρ T) (tk : Fin T) (i : Fin ρ.n) (r : Option Dig) : Fin T → Fin ρ.n → Option (Option Dig) :=
  update s.used tk (update (s.used tk) i (some r))
abbrev State.Due (s : State ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (c : Coins ρ) (p : Fin ρ.K → Option Pick)
    (k : Fin ρ.K) : Prop := (p k).isSome ∧ d.All c k ∧ ∀ j ∈ d.a.H, s.mark tk i (some mu) tk j = some (some mu)
def State.said (s : State ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (c : Coins ρ) (x : Fin ρ.K → Bytes)
    (p : Fin ρ.K → Option Pick) (z : Fin ρ.K → Option (Vec 7 Fq)) : (Call.peek tk mu i : Call ρ T).Reply × State ρ T :=
  (some (some fun k => ((p k).isSome && heads ρ (c k i), z k)),
    { s with used := s.mark tk i (some mu), given := ((List.finRange ρ.K).filter (s.Due d tk mu i c p ·)).map x ++ s.given })
def step (F : Tabs ρ T) : (x : Call ρ T) → State ρ T → PMF (x.Reply × State ρ T)
  | .deal rest, s => .pure (s.deal rest)
  | .plant tk a, s => .pure (s.plant O tk a)
  | .peek tk mu i, s => match s.slots tk with
    | some d => if (¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none) ∧ Named tk mu (F.γ (head mu)) then
        (F.halt d tk mu (i = d.a.lead)).bind fun b => if b then .pure (some none, { s with used := s.mark tk i none }) else
          let p (k : Fin ρ.K) := pickOf ρ.filt (F.read s.slots) (F.x d tk mu k); let c := F.coins d tk mu
          if F.stops ∧ ∃ k, s.Due d tk mu i c p k ∧ ¬ Lone (F.x d tk mu) k then .pure (none, { s with lost := true })
          else (F.sums d tk mu fun k => (p k).filter fun _ => s.Due d tk mu i c p k).map (s.said d tk mu i c (F.x d tk mu) p)
      else .pure (none, s)
    | none => .pure (none, s)
  | x, s => .pure (F.ora s.slots x, s)
def verdict (F : Tabs ρ T) (w : Win) (o : Dig × Bytes) (s : State ρ T) : Bool := s.dealt.elim false fun t =>
  (acceptedOf (F.read s.slots) ⟨s.rho, s.A, high t.2⟩ o.1 o.2).elim false fun x => match w with
    | .given => decide (¬ s.lost ∧ x ∉ s.given) | .unset => decide (¬ s.lost ∧ F.place s.slots x = none)

def value (d : Data ρ) (c : Challenge) (Z : Pair) : Vec 7 Fq := modq Z.1 + scale c ((ρ.L : Fq)⁻¹ • modq d.a.e.1)
def chal (d : Data ρ) (base : Bytes → Out) (c : Coins ρ) (o : Fin ρ.K → Out) (k : Fin ρ.K) : Option Challenge :=
  if d.All c k then challenge ρ.filt (base (take 64 (o k))) else none
abbrev Opened (ρ : Row) := Fin ρ.K → Option (Digits ρ × Option Pair)
def haltLaw (r : Opened ρ) (lead : Prop) : PMF Bool :=
  (each ρ.K fun _ => Constants.coin O.φ).map fun fail => decide (lead ∧ ∃ k, (r k).elim (fail k) (·.2.isNone))
def lateSums (d : Data ρ) (u : Mixes ρ) (p : Fin ρ.K → Option Pick) : PMF (Fin ρ.K → Option (Vec 7 Fq)) :=
  each ρ.K fun k => (p k).elim (pure none) fun y => (fun Z => some (value d y.c Z)) <$> d.law O k (u k) y.c
def keptSums (d : Data ρ) (r : Opened ρ) (p : Fin ρ.K → Option Pick) : PMF (Fin ρ.K → Option (Vec 7 Fq)) :=
  each ρ.K fun k => (p k).elim (pure none) fun y => (fun Z => some (value d y.c Z)) <$> pure (((r k).bind (·.2)).getD 0)
variable (m : Mode) (G : (z : Cell ρ T) → z.Ans Cn)
def openedOf : At ρ T (Opened ρ) := fun d tk mu k => if m = .planted then
  (chal d (fun y => G (.f y)) (G (.coins (addr m d tk mu))) (G (.own (addr m d tk mu))) k).map fun c =>
    O.sum d.A #d.a.H c d.a.e (d.offset k c) (d.a.d k) (G (.dice (addr m d tk mu)) k) else none
def digitsOf : At ρ T (Mixes ρ) := fun d tk mu k => (openedOf O m G d tk mu k).elim (G (.seed (addr m d tk mu)) k).1 (·.1)
def tabsOf : Tabs ρ T where
  γ h := G (.gm h)
  base y := G (.f y)
  u := digitsOf O m G
  offs d tk mu k := (G (.seed (addr m d tk mu)) k).2
  coins d tk mu := G (.coins (addr m d tk mu))
  own d tk mu := G (.own (addr m d tk mu))
  may _ := True
  plants := m = .planted
  stops := m ≠ .first
  halt d tk mu := haltLaw O (openedOf O m G d tk mu)
  sums d tk mu := if m = .planted then keptSums d (openedOf O m G d tk mu) else lateSums O d (digitsOf O m G d tk mu)
theorem fixed_ask (z : Cell ρ T) {α : Type} (f : z.Ans Cn → X ρ T Cn α) : fixed G (cell z >>= f) = fixed G (f (G z)) := rfl
theorem fixed_opened (d tk mu) : ∃ h, (∀ {α : Type} (f : Option (Hidden ρ Cn) → X ρ T Cn α), fixed G (hidden m d tk mu >>= f) =
    fixed G (f h)) ∧ ∀ k, fixed G (opened O d h k : X ρ T Cn _) = .pure (openedOf O m G d tk mu k) := by
  by_cases e : m = .planted
  · subst e
    refine ⟨some ⟨G (.coins (addr .planted d tk mu)), G (.own (addr .planted d tk mu)), G (.dice (addr .planted d tk mu))⟩,
      fun f => rfl, fun k => ?_⟩
    unfold opened openedOf chal
    rw [if_pos rfl]
    by_cases a : d.All (G (.coins (addr .planted d tk mu))) k
    · rw [if_pos a, Option.filter_some, if_pos (decide_eq_true a)]; rfl
    · rw [if_neg a, Option.filter_some, if_neg (by simpa using a)]; rfl
  · exact ⟨none, fun f => by unfold hidden; rw [if_neg e]; rfl, fun k => by unfold openedOf; rw [if_neg e]; rfl⟩
theorem fixed_view (d tk mu) : fixed G (view O m d tk mu) =
    .pure ⟨openedOf O m G d tk mu, digitsOf O m G d tk mu, (tabsOf O m G).x d tk mu⟩ := by
  obtain ⟨h, e, e'⟩ := fixed_opened O m G d tk mu
  refine (fixed_ask G _ _).trans ((e _).trans ?_)
  rw [fixed_bind, fixed_each e', PMF.pure_bind]; rfl
theorem fixed_claim (s : Slots ρ T) (y) : fixed G (claim O m s y) = .pure ((tabsOf O m G).place s y) := by
  unfold claim Tabs.place named
  by_cases a : y.length = 1088
  swap; · rw [if_neg a, if_neg a]; rfl
  rw [if_pos a, if_pos a]
  refine (fixed_ask G _ _).trans ?_
  by_cases b : ∃ x : Fin T × Data ρ, Named x.1 (toDig y) (G (.gm (head (toDig y)))) ∧ s x.1 = some x.2
  · erw [dif_pos b, dif_pos b, fixed_bind, fixed_view, PMF.pure_bind, Option.bind_some, if_pos trivial, spot,
      apply_dite (Option.map _)]
    rfl
  · erw [dif_neg b, dif_neg b]; rfl
theorem fixed_read (s : Slots ρ T) (y) : fixed G (read O m s y) = .pure ((tabsOf O m G).read s y) := by
  unfold read Tabs.read
  by_cases e : m = .planted
  · rw [if_pos e, if_pos (show (tabsOf O m G).plants from e), fixed_bind, fixed_claim, PMF.pure_bind]
    cases (tabsOf O m G).place s y <;> rfl
  · rw [if_neg e, if_neg (show ¬ (tabsOf O m G).plants from e)]; rfl
theorem fixed_reading (s : Slots ρ T) (x) : fixed G (reading O m s x) = .pure ((tabsOf O m G).ora s x) := by
  cases x with
  | f y => exact fixed_read ..
  | digits tk mu k =>
    simp only [reading, Tabs.ora]
    cases s tk with
    | none => rfl
    | some d =>
      obtain ⟨h, e, e'⟩ := fixed_opened O m G d tk mu
      refine (fixed_ask G _ _).trans ((e _).trans ?_)
      rw [fixed_bind, e', PMF.pure_bind]; rfl
  | offset tk mu k => simp only [reading, Tabs.ora]; cases s tk <;> rfl
  | _ => rfl
theorem fixed_answer (x : Call ρ T) (s : State ρ T) : fixed G (answer O m x s) = step O (tabsOf O m G) x s := by
  have ora (x : Call ρ T) : fixed G ((·, s) <$> reading O m s.slots x) = .pure ((tabsOf O m G).ora s.slots x, s) := by
    rw [fixed_map, fixed_reading, PMF.pure_map]
  cases x with
  | deal rest => rfl
  | plant tk a => rfl
  | peek tk mu i =>
    simp only [answer, step]
    cases s.slots tk with
    | none => rfl
    | some d =>
      dsimp only
      by_cases a : ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none
      swap; · rw [if_neg a, if_neg fun e => a e.1]; rfl
      rw [if_pos a]
      refine (fixed_ask G _ _).trans ?_
      by_cases b : Named tk mu (G (.gm (head mu)))
      swap; · rw [if_neg b, if_neg fun e => b e.2]; rfl
      rw [if_pos b, if_pos ⟨a, b⟩, fixed_bind, fixed_view, PMF.pure_bind, fixed_bind, fixed_sample]
      refine Eq.trans (congrArg _ (funext fun fail => ?_)) (PMF.bind_map _ _ _).symm
      simp only [comp, decide_eq_true_eq]
      rw [fixed_ite, fixed_bind, fixed_each fun k => fixed_pick (fixed_read O m G s.slots) ρ.filt _, PMF.pure_bind]
      refine if_congr Iff.rfl rfl ((fixed_ask G _ _).trans ?_)
      rw [fixed_ite, fixed_bind, fixed_sample]
      refine if_congr Iff.rfl rfl ?_
      rw [← PMF.bind_pure_comp]
      refine congrArg₂ PMF.bind ?_ (funext fun z => rfl)
      by_cases e : m = .planted
      · subst e
        refine congrArg (each ρ.K) (funext fun k => ?_)
        simp only [eq_self_iff_true, if_true]; rfl
      · simp only [tabsOf, e, if_false]; rfl
  | f y => exact ora _
  | gm h => exact ora _
  | digits tk mu k => exact ora _
  | offset tk mu k => exact ora _
theorem fixed_ending (w o) (s : State ρ T) : fixed G (ending O m w o s) = .pure (verdict (tabsOf O m G) w o s) := by
  unfold ending verdict
  cases s.dealt with
  | none => rfl
  | some t =>
    simp only [Option.elim, fixed_bind, fixed_accepted (fixed_read O m G s.slots), PMF.pure_bind]
    cases acceptedOf ((tabsOf O m G).read s.slots) ⟨s.rho, s.A, high t.2⟩ o.1 o.2 with
    | none => rfl
    | some x => cases w <;> simp only [fixed_map, fixed_claim, PMF.pure_map, fixed_pure]
instance (z : Cell ρ T) : Countable (z.Ans Cn) := by
  cases z with
  | f _ => exact @Finite.to_countable _ (Pi.finite (α := Fin 256) (β := fun _ => Fin 256))
  | gm _ => exact @Finite.to_countable _ (Pi.finite (α := Fin 9) (β := fun _ => Fin 256))
  | seed _ => exact @Finite.to_countable _ (inferInstanceAs (Finite (Fin ρ.K → Digits ρ × Offsets)))
  | coins _ => exact @Finite.to_countable _ (Pi.finite (α := Fin ρ.K) (β := fun _ => Fin ρ.n → Fin (2 ^ 128)))
  | own _ => exact @Finite.to_countable _ (Pi.finite (α := Fin ρ.K) (β := fun _ => Out))
  | dice _ => exact @Finite.to_countable _ (inferInstanceAs (Finite (Fin ρ.K → Cn)))
end Rime.Mldsa87.Ideal
