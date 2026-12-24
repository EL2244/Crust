import Common.Hops.Proof.On
import MoulinMajority.Sessions.Proof.Fill
import MoulinMajority.Sessions.Statement
open Common.Hop
noncomputable section
namespace MoulinMajority.Sessions
open Classical Function MoulinMajority.Linking.Guess Moulin.Proof
open Shared.Gauss hiding Dig Key Ora Ora.Ans Ora.law
open Shared.Games
open Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

abbrev Pair' (G : Setup) := Party G × Party G
inductive Sys (G : Setup)
  | ora (z : Ora) | ask (k : PairKey) (x : Use G) | key (p : Pair' G) | eval (x : Use G)
  | check (x : Link G) (late : Bool) (past : List (Broadcast G)) (e : Vals) (y : Mac)
abbrev Sys.Ans : Sys G → Type | ora z => z.Ans | ask _ x => x.Ans | key _ => PairKey | eval x => x.Ans | check .. => Bool
def Open (p : Pair' G) : Prop := p.1 ∈ G.corrupt ∨ p.2 ∈ G.corrupt
def eager : (x : Sys G) → (Pair' G → PairKey) → Prog (Oracle G) (Oracle.Ans G) (x.Ans × (Pair' G → PairKey))
  | .ora z, K => .ask (.inl z) fun y => .ret (y, K)
  | .ask k x, K => .ask (.inr (k, x)) fun y => .ret (y, K)
  | .key p, K => .ret (if Open p then K p else 0, K)
  | .eval x, K => .ask (.inr (K x.pair, x)) fun y => .ret (y, K)
  | .check x l past e y, K => .ask (.inr (K (pairOf x.a x.b), .tag x l past e)) fun v => .ret (decide (y = v), K)
def may (p : Pair' G) (x : Use G) : Prop := p = x.pair
def toBox (G : Setup) : Layer Unit (Sys.Ans (G := G)) Bool Unit (Keyed.Call.Reply (N := PairKey) Use.Ans (may (G := G))) Bool where
  σ := Unit
  Z := Ora
  V := Ora.Ans
  ν := Ora.law
  first _ := pure ((), ())
  host
    | .ora z, s => .ask (.inr z) fun y => .ret (y, s)
    | .ask k x, s => .ask (.inl (.ask k x)) fun y => .ret (y, s)
    | .key p, s => if Open p then .ask (.inl (.show p)) fun y => .ret (y, s) else .ret (0, s)
    | .eval x, s => .ask (.inl (.eval x.pair x rfl)) fun y => .ret (y, s)
    | .check x l past e y, s => .ask (.inl (.eval _ (.tag x l past e) rfl)) fun v => .ret (decide (y = v), s)
  last b _ := pure b
structure Ideal (G : Setup) where
  (shown : List (Pair' G × PairKey)) (made : List (Use G)) (tabs : List ((ℕ × Task G) × Table G))
abbrev Cells (G : Setup) : Cell G ⊕ Ora → Type := Two (Keyed.Cell.Ans Use.Ans) Ora.Ans
def cellLaw (G : Setup) : (z : Cell G ⊕ Ora) → PMF (Cells G z) := laws (Keyed.Cell.law Use.law) Ora.law
def ideal : (x : Sys G) → Ideal G → Prog (Cell G ⊕ Ora) (Cells G) (x.Ans × Ideal G)
  | .ora z, s => .ask (.inr z) fun y => .ret (y, s)
  | .ask k x, s => match s.shown.find? fun p => p.2 = k ∧ p.1 = x.pair with
    | some p => .ask (.inl (.own p.1 x)) fun y => .ret (y, s)
    | none => .ask (.inl (.base k x)) fun y => .ret (y, s)
  | .key p, s => if Open p then match s.shown.find? (·.1 = p) with
      | some q => .ret (q.2, s)
      | none => .draw (unif PairKey) fun k => .ret (k, { s with shown := s.shown ++ [(p, k)] })
    else .ret (0, s)
  | .eval (.stream x), s => if Open (pairOf x.a x.b) then .ask (.inl (.own (pairOf x.a x.b) (.stream x))) fun y => .ret (y, s) else
      match s.tabs.lookup (x.n, x.t) with
      | some T => .ret (T x.a x.b, s)
      | none => .draw (unif (Table G)) fun T => .ret (T x.a x.b, { s with tabs := ((x.n, x.t), T) :: s.tabs })
  | .eval (.tag x l past e), s => .ask (.inl (.own (pairOf x.a x.b) (.tag x l past e))) fun y =>
      .ret (y, { s with made := .tag x l past e :: s.made })
  | .check x l past e y, s => if Open (pairOf x.a x.b) ∨ .tag x l past e ∈ s.made then
      .ask (.inl (.own (pairOf x.a x.b) (.tag x l past e))) fun v => .ret (decide (y = v), s) else .ret (false, s)
def checks : Sys G → Bool | .check .. => true | _ => false
def asks : Sys G → Bool | .ora _ | .ask .. => true | _ => false
def real' (G : Setup) : Game Unit (Sys.Ans (G := G)) Bool :=
  .on (Oracle.law G) (((), ·) <$> sample (unif (Pair' G → PairKey))) eager fun b _ => pure b
def ideal' (G : Setup) : Game Unit (Sys.Ans (G := G)) Bool := .on (cellLaw G) (pure ((), ⟨[], [], []⟩)) ideal fun b _ => pure b

abbrev Boxed (G : Setup) : Ora ⊕ Cell G → Type := Two Ora.Ans (Keyed.Cell.Ans Use.Ans)
abbrev boxLaw (G : Setup) : (z : Ora ⊕ Cell G) → PMF (Boxed G z) := laws Ora.law (Keyed.Cell.law Use.law)
def named : (x : Sys G) → Unit × Unit → Prog (Ora ⊕ Cell G) (Boxed G) (x.Ans × Unit × Unit)
  | .ora z, s => .ask (.inl z) fun y => .ret (y, s)
  | .ask k x, s => .ask (.inr (.base k x)) fun y => .ret (y, s)
  | .key p, s => if Open p then .ask (.inr (.name p)) fun y => .ret (y, s) else .ret (0, s)
  | .eval x, s => .ask (.inr (.name x.pair)) fun k => .ask (.inr (.base k x)) fun y => .ret (y, s)
  | .check x l past e y, s => .ask (.inr (.name (pairOf x.a x.b))) fun k => .ask (.inr (.base k (.tag x l past e))) fun v =>
      .ret (decide (y = v), s)
theorem box_layer {σ : Type} (s : σ) (h h') (e : Law.nest (toBox G).host (Hop.under Ora.Ans h) = h') (B : Caller (Sys.Ans (G := G))) :
    (Hop.box (V := Keyed.Cell.Ans Use.Ans) (Keyed.Cell.law Use.law) s h fun _ => True).chance ((toBox G).run B) =
      (lazy (boxLaw G) ((B ()).serve h' ((), s) >>= fun r => pure r.1) (fun _ => none) true).toReal := by
  rw [Hop.box, comp_on, chance_on, ← e]; simp only [decide_true, Bool.and_true]; rfl
theorem early_eq (B : Caller (Sys.Ans (G := G))) : (Keyed.early may Use.law).chance ((toBox G).run B) =
    (lazy (boxLaw G) ((B ()).serve named ((), ()) >>= fun r => pure r.1) (fun _ => none) true).toReal := by
  refine box_layer _ _ _ (funext fun x => funext fun s => ?_) B
  cases x with
  | key p => simp only [Law.nest, toBox, named]; split_ifs <;> rfl
  | _ => rfl
def Named (K K' : Pair' G → PairKey) (T : Tab (Oracle.Ans G)) (_ : Unit × Unit) (T' : Tab (Boxed G)) : Prop :=
  K' = K ∧ (∀ z, T (.inl z) = T' (.inl z)) ∧ (∀ k x, T (.inr (k, x)) = T' (.inr (.base k x))) ∧ ∀ p, T' (.inr (.name p)) = some (K p)
theorem eager_le (B : Caller (Sys.Ans (G := G))) : (real' G).chance B ≤ (Keyed.early may Use.law).chance ((toBox G).run B) := by
  rw [real', early_eq, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let e (p : Pair' G) : Ora ⊕ Cell G := .inr (.name p)
  have inj : Injective e := fun _ _ u => by cases u; rfl
  refine (lazy_drawn _ _ _).trans_le (le_of_le_of_eq ?_ (fill_all (ν := boxLaw G) (X := Pair' G → PairKey) (Y := PairKey)
    (e := e) (m := fun p K => K p) (l := Finset.univ.toList) inj (fun p K => K p) (fun p K y => update K p y) (fun _ y => y) (fun _ _ => rfl)
    (fun _ => PMF.map_id _) (fun _ _ _ => update_self ..) (fun _ _ _ => by simp) (fun _ _ _ _ u => update_of_ne u ..) _
    (Finset.nodup_toList _) fun _ _ => rfl))
  refine avg_le_avg fun K _ => le_of_le_of_eq (counted (ν := Oracle.law G) (ν' := boxLaw G) (h := eager) (h' := named) (ε := 0)
    (o := fun _ => false) (l := fun b _ => b) (l' := fun b _ => b) (Rel := Named K) ?_ (fun _ _ _ _ _ _ => rfl)
    (B ()) 0 K (fun _ => none) ((), ()) _ (calls_none _)
    ⟨rfl, fun z => (show puts (V := Boxed G) e (fun p K => K p) (fun _ => none) K _ (.inl z) = none from
        puts_off fun _ _ u => by cases u).symm,
      fun k x => (show puts (V := Boxed G) e (fun p K => K p) (fun _ => none) K _ (.inr (.base k x)) = none from
        puts_off fun _ _ u => by cases u).symm,
      fun p => puts_at inj (Finset.mem_toList.2 (Finset.mem_univ p))⟩) (by rw [mul_zero, add_zero])
  rintro x K' T t T' W W' d ⟨u, r₁, r₂, r₃⟩ h
  obtain rfl : K = K' := u.symm
  rw [mul_zero, add_zero]
  have keyed (k x) {β} (f : Use.Ans x → β) {W : β → Prog _ _ Bool} {W' : β → Prog _ _ Bool}
      (h : ∀ r T T', Named K K T t T' → lazy (Oracle.law G) (W r) T true ≤ lazy (boxLaw G) (W' r) T' true + d) :
      lazy (Oracle.law G) (.ask (.inr (k, x)) fun y => W (f y)) T true ≤
        lazy (boxLaw G) (.ask (.inr (.base k x)) fun y => W' (f y)) T' true + d := by
    refine both_ask (ν := Oracle.law G) (ν' := boxLaw G) (z := .inr (k, x)) (z' := .inr (.base k x)) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (r₂ k x))
      fun v => h _ _ _ ⟨rfl, fun z => ?_, fun k' x' => ?_, fun p => ?_⟩
    · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact r₁ z
    · by_cases c : (k', x') = (k, x)
      · cases c; rw [put_self, put_self]
      · rw [put_ne _ _ fun u => c (Sum.inr.inj u), put_ne _ _ fun u => c (by cases u; rfl)]; exact r₂ k' x'
    · rw [put_ne _ _ (by nofun)]; exact r₃ p
  cases x with
  | ora z =>
    refine both_ask (ν := Oracle.law G) (ν' := boxLaw G) (z := .inl z) (z' := .inl z) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (r₁ z)) fun v => h _ _ _ _ _
      ⟨rfl, fun z' => ?_, fun k x => ?_, fun p => ?_⟩
    · by_cases c : z' = z
      · cases c; rw [put_self, put_self]
      · rw [put_ne _ _ fun u => c (Sum.inl.inj u), put_ne _ _ fun u => c (Sum.inl.inj u)]; exact r₁ z'
    · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact r₂ k x
    · rw [put_ne _ _ (by nofun)]; exact r₃ p
  | ask k x => exact keyed k x (fun y => y) fun r T T' u => h r _ T t T' u
  | key p =>
    simp only [eager, named]
    split_ifs
    · refine le_of_le_of_eq ?_ (congrArg (· true + d) (lazy_ask_some _ (r₃ p)).symm)
      exact h _ _ _ _ _ ⟨rfl, r₁, r₂, r₃⟩
    · exact h _ _ _ _ _ ⟨rfl, r₁, r₂, r₃⟩
  | eval x =>
    refine le_of_le_of_eq ?_ (congrArg (· true + d) (lazy_ask_some _ (r₃ _)).symm)
    exact keyed _ x (fun y => y) fun r T T' u => h r _ T t T' u
  | check x l past e y =>
    refine le_of_le_of_eq ?_ (congrArg (· true + d) (lazy_ask_some _ (r₃ _)).symm)
    exact keyed _ (.tag x l past e) (fun v => decide (y = v)) fun r T T' u => h r _ T t T' u
end MoulinMajority.Sessions
