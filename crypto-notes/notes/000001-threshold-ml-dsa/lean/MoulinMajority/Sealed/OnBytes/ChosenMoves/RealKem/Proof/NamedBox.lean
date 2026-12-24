import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.RingBase
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.NamedBack
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.TablesHalvesNamed
import MoulinMajority.Sealed.OnBytes.Proof.TablesTop
/-! # The secrets of challenges as hidden names -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Secrets
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.ChosenMoves.Halves (ask_same fill_same both_two avg_xor)
variable {G : Setup} {α β : Type} (K : MoulinMajority.Kem)
set_option exponentiation.threshold 600

abbrev Rest (G : Setup) := Party G × Party G × Handle G
/-- The receiver and the ciphertext whose secret a half reads. -/
def owner (x : Rest G) : Party G × Ct := (x.2.1, x.2.2.from x.1 x.2.1)
def may (h : Party G × Ct) (x : Rest G) : Prop := h = owner x
abbrev KeyCell (G : Setup) := Hop.Keyed.Cell Short (Party G × Ct) (Rest G)
abbrev Side (G : Setup) : Oracle G ⊕ Own G → Type := Two (Oracle.Ans G) Own.Ans
abbrev sideLaw (G : Setup) : (z : Oracle G ⊕ Own G) → PMF (Side G z) := laws (Oracle.law G) Own.law
abbrev Asked (G : Setup) := Hop.Keyed.Call.Reply (N := Short) (fun _ => Dig) (may (G := G))
abbrev Boxing (G : Setup) := Prog (Hop.Keyed.Call Short (may (G := G)) ⊕ Oracle G ⊕ Own G) (Two (Asked G) (Side G))
/-- The seeds of all machines with the ciphertexts sent, and the challenges so far. -/
abbrev St (G : Setup) := Held G × List (Party G × Ct)
section
variable {Z : Type} {V : Z → Type} (side : (z : Oracle G ⊕ Own G) → Prog Z V (Side G z)) (base : Short → Rest G → Prog Z V Dig) (hid : Rest G → Prog Z V Dig)
def halfOn (s : St G) (x : Rest G) : Prog Z V Dig := if owner x ∈ s.2 then hid x else base (decaps K (s.1.seed (owner x).1) (owner x).2) x
def St.sent (s : St G) (x : Party G × Source × Deal G × Party G) (c : Ct) : St G :=
  ({ s.1 with sent := (x, c) :: s.1.sent }, if x.2.2.2 ∈ G.corrupt then s.2 else s.2 ++ [(x.2.2.2, c)])
def sendOn (i : Party G) (u : Source) (t : Deal G) (j : Party G) (s : St G) : Prog Z V (Ct × St G) := match s.1.sent.lookup (i, u, t, j) with
  | some c => .ret (c, s)
  | none => .draw (unif Short) fun y => let c := if j ∈ G.corrupt then pad y else (encaps K (K.gen (s.1.seed j)).1 y).1
    .ret (c, s.sent (i, u, t, j) c)
def keyOn (half : Rest G → Prog Z V Dig) (named : Bool) (p : Party G × Party G) : Option (Handle G) → Prog Z V Dig
  | none => side (.inr (.key none p))
  | some h => if named then side (.inr (.key (some h) p)) else do
    let a ← half (p.1, p.2, h); let b ← half (p.2, p.1, h)
    pure fun n => a n ^^^ b n
def plainOn (half : Rest G → Prog Z V Dig) (named : Bool) : (x : Prim G) → Prog Z V x.Ans
  | .ora z | .side z => side (.inl (.inl (.inl z)))
  | .ask x => side (.inl (.inl (.inr x)))
  | .more (.half k a b h) => base k (a, b, h)
  | .more x => side (.inl (.inr x))
  | .nonce i u => side (.inr (.nonce i u))
  | .seeds i u th => side (.inr (.seeds i u th))
  | .send .. | .encaps .. | .reveal .. => pure 0
  | .half a b h => half (a, b, h)
  | .eval h u R => do u.read (fun x => side (.inl (.inl (.inr x)))) (fun x => side (.inl (.inr x))) (← keyOn side half named u.pair h) h R
def hostOn (named : Bool) : (x : Prim G) → St G → Prog Z V (x.Ans × St G)
  | .send i u t j, s => sendOn K i u t j s
  | x, s => (·, s) <$> plainOn side base (halfOn K base hid s) named x
end
def begun (x : Party G → Dig) : St G := ({ spare := 0, seed := x }, [])
def toBox (G : Setup) (named : Bool) : Common.Layer (View G) (Prim.Ans (G := G)) Bool Unit (Asked G) Bool where
  σ := St G
  Z := Oracle G ⊕ Own G
  V := Side G
  ν := sideLaw G
  first _ := .draw (unif (Party G → Dig)) fun x => .ret (view K x, begun x)
  host := hostOn K (fun z => .ask (.inr z) .ret) (fun k x => .ask (.inl (.ask k x)) .ret) (fun x => .ask (.inl (.eval (owner x) x rfl)) .ret) named
  last b _ := pure b

/-! ## The box, opened -/
abbrev Inside (G : Setup) : (Oracle G ⊕ Own G) ⊕ KeyCell G → Type := Two (Side G) (Hop.Keyed.Cell.Ans fun _ => Dig)
abbrev insideLaw (G : Setup) : (z : (Oracle G ⊕ Own G) ⊕ KeyCell G) → PMF (Inside G z) := laws (sideLaw G) (Hop.Keyed.Cell.law fun _ => unif Dig)
abbrev Insides (G : Setup) := Prog _ (Inside G)
def sideIn (z : Oracle G ⊕ Own G) : Insides G (Side G z) := .ask (.inl z) .ret
def baseIn (k : Short) (x : Rest G) : Insides G Dig := .ask (.inr (.base k x)) .ret
def hidIn (late : Bool) (x : Rest G) : Insides G Dig :=
  if late then .ask (.inr (.own (owner x) x)) .ret else .ask (.inr (.name (owner x))) fun n => .ask (.inr (.base n x)) .ret
abbrev flat (late named : Bool) := hostOn (G := G) K sideIn baseIn (hidIn late) named
abbrev L (p : Insides G Bool) (T : Tab (Inside G)) : ℝ≥0∞ := lazy (insideLaw G) p T true
/-- The value of the run from the seeds x. -/
def opened (late named : Bool) (C : View G → Prims G Bool) (x : Party G → Dig) : ℝ≥0∞ :=
  L ((C (view K x)).serve (flat K late named) (begun x) >>= fun r => pure r.1) fun _ => none
section
variable {Z Z' τ : Type} {V : Z → Type} {V' : Z' → Type} {h : (z : Z) → τ → Prog Z' V' (V z × τ)} {t : τ}
  {side : (z : Oracle G ⊕ Own G) → Prog Z V (Side G z)} {base : Short → Rest G → Prog Z V Dig} {hid : Rest G → Prog Z V Dig}
  {side' : (z : Oracle G ⊕ Own G) → Prog Z' V' (Side G z)} {base' : Short → Rest G → Prog Z' V' Dig} {hid' : Rest G → Prog Z' V' Dig}
  (e₁ : ∀ z, (side z).serve h t = (·, t) <$> side' z) (e₂ : ∀ k x, (base k x).serve h t = (·, t) <$> base' k x) (e₃ : ∀ x, (hid x).serve h t = (·, t) <$> hid' x)
theorem serve_then {p : Prog Z V α} {p' : Prog Z' V' α} {f : α → Prog Z V β} {f' : α → Prog Z' V' β} (a : p.serve h t = (·, t) <$> p')
    (b : ∀ y, (f y).serve h t = (·, t) <$> f' y) : (p >>= f).serve h t = (·, t) <$> (p' >>= f') := by
  rw [serve_bind', a, bind_map_left, _root_.map_bind]; exact congrArg _ (funext b)
include e₂ e₃ in
theorem serve_half (s : St G) (x) : (halfOn K base hid s x).serve h t = (·, t) <$> halfOn K base' hid' s x := by
  unfold halfOn; split_ifs; exacts [e₃ _, e₂ _ _]
include e₁ e₂ e₃ in
theorem serve_plainOn (named s x) : (plainOn side base (halfOn K base hid s) named x).serve h t = (·, t) <$> plainOn side' base' (halfOn K base' hid' s) named x := by
  cases x with
  | more x => cases x <;> first | exact e₂ _ _ | exact e₁ _
  | send | encaps | reveal => rfl
  | half => exact serve_half K e₂ e₃ _ _
  | eval k u =>
    refine serve_then ?_ fun _ => by rcases u with (_ | _ | _) | _ <;> exact e₁ _
    cases k with
    | none => exact e₁ _
    | some k =>
      unfold keyOn; split_ifs
      exacts [e₁ _, serve_then (serve_half K e₂ e₃ _ _) fun _ => serve_then (serve_half K e₂ e₃ _ _) fun _ => rfl]
  | _ => exact e₁ _
include e₁ e₂ e₃ in
theorem serve_hostOn (named x s) : (hostOn K side base hid named x s).serve h t = (·, t) <$> hostOn K side' base' hid' named x s := by
  have plain : ((·, s) <$> plainOn side base (halfOn K base hid s) named x).serve h t = (·, t) <$> (·, s) <$> plainOn side' base' (halfOn K base' hid' s) named x := by
    rw [MoulinMajority.Threshold.serve_map', serve_plainOn K e₁ e₂ e₃, Functor.map_map, Functor.map_map]
  cases x with
  | send i u w j =>
    simp only [hostOn, sendOn]
    cases s.1.sent.lookup (i, u, w, j) with
    | some => rfl
    | none => rfl
  | _ => exact plain
end
theorem serve_beside {Q Z σ τ : Type} {R : Q → Type} {W : Z → Type} {H : (x : Q) → σ × τ → Prog Z W (R x × σ × τ)} {h : (x : Q) → σ → Prog Z W (R x × σ)} {t : τ}
    (e : ∀ x s, H x (s, t) = (fun r => (r.1, r.2, t)) <$> h x s) (p : Prog Q R α) (s : σ) : p.serve H (s, t) = (fun r => (r.1, r.2, t)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show H x (s, t) >>= _ = _ <$> (h x s >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem box_run {τ : Type} (t : τ) (h) (late named : Bool) (e₂ : ∀ k x, h (.ask k x) t = .ask (.base k x) fun y => .ret (y, t))
    (e₃ : ∀ x, second (h (.eval (owner x) x rfl) t) = (·, t) <$> hidIn late x) (C : View G → Prims G Bool) :
    (Hop.box (V := Hop.Keyed.Cell.Ans fun _ => Dig) (Hop.Keyed.Cell.law fun _ => unif Dig) t h fun _ => True).chance ((toBox K G named).run C) =
      (avg (unif (Party G → Dig)) (opened K late named C)).toReal := by
  rw [Hop.box, comp_on, chance_on]
  refine congrArg ENNReal.toReal ((lazy_drawn ..).trans (congrArg _ (funext fun x => ?_)))
  refine congrArg (fun p => lazy (insideLaw G) p (fun _ => none) true) ?_
  show Prog.serve _ (C (view K x)) (begun x, t) >>= _ = _
  erw [serve_beside (h := flat K late named) (fun y s => ?_) (C _)]
  · refine (bind_map_left ..).trans (congrArg _ (funext fun b => ?_))
    simp only [decide_true, Bool.and_true]; rfl
  · have u := serve_hostOn K (h := Hop.under (Side G) h) (t := t) (side := fun z => .ask (.inr z) .ret) (base := fun k x => .ask (.inl (.ask k x)) .ret)
      (hid := fun x => .ask (.inl (.eval (owner x) x rfl)) .ret) (side' := sideIn) (base' := baseIn) (hid' := hidIn late) (fun _ => rfl)
      (fun k x => by show second (h (.ask k x) t) >>= _ = _; rw [e₂]; rfl) (fun x => (bind_pure _).trans (e₃ x)) named y s
    refine (congrArg (fun p : Insides G ((y.Ans × St G) × τ) => (fun r => (r.1.1, r.1.2, r.2)) <$> p) u).trans ?_
    simp only [Functor.map_map]
theorem early_run (named) (C : View G → Prims G Bool) : (Hop.Keyed.early may fun _ => unif Dig).chance ((toBox K G named).run C) =
    (avg (unif (Party G → Dig)) (opened K false named C)).toReal :=
  box_run K _ _ false named (fun _ _ => rfl) (fun _ => rfl) C
theorem late_run (named) (C : View G → Prims G Bool) : (Hop.Keyed.late may fun _ => unif Dig).chance ((toBox K G named).run C) =
    (avg (unif (Party G → Dig)) (opened K true named C)).toReal :=
  box_run K _ _ true named (fun _ _ => rfl) (fun _ => rfl) C

/-! ## Gains through the layer -/
def boxAsk : Hop.Keyed.Call Short (may (G := G)) → Bool | .ask .. => true | _ => false
theorem box_profile (named) : (toBox K G named).Profile Prim.marked boxAsk (max · 1) := fun x s u => by
  rcases x with _ | _ | _ | x | _ | _ | _ | _ | _ | _ | _
  case more =>
    cases x with
    | half => exact ⟨_, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
    | _ => exact ⟨_, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
  case ora | ask => exact ⟨_, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
  all_goals cases u
theorem box_own (named) {C : View G → Prims G Bool} {e f : ℕ} (he : ∀ y, Law.Calls Prim.evals (C y) e) (hf : ∀ y, Law.Calls Prim.halves (C y) f) :
    (toBox K G named).Own Prim.marked (onBelow boxAsk) C (3 * e + f) := by
  refine own_of_cost (toBox K G named) Prim.marked _ (fun x => x.halves.toNat + 3 * x.evals.toNat) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩)
    (fun x s o _ => ?_) (fun _ _ => .ret _) C _ (fun y => (weighs_of (w₂ := 3) (c₃ := fun _ => false) (w₃ := 0) (bad := fun _ => false) (fun x _ => by simp) (C y) f e 0 (hf y) (he y)
      (Sessions.calls_none _) (Sessions.calls_none _)).mono (by omega)) fun _ => Sessions.calls_none _
  have half (x) : Upto (onBelow (Z := Oracle G ⊕ Own G) boxAsk) (halfOn (V := Two (Asked G) (Side G)) K (fun k x => .ask (.inl (.ask k x)) .ret)
      (fun x => .ask (.inl (.eval (owner x) x rfl)) .ret) s x) 1 := by
    unfold halfOn; split_ifs
    exacts [.ask _ id (Nat.zero_le _), .ask _ id le_rfl]
  rcases x with _ | _ | _ | _ | _ | _ | ⟨i, u, w, j⟩ | _ | _ | _ | ⟨_ | k, u, _⟩
  any_goals exact absurd rfl o
  case send =>
    simp only [toBox, hostOn, sendOn]
    cases s.1.sent.lookup (i, u, w, j) with
    | some => exact .ret _
    | none => exact ⟨fun _ _ => trivial⟩
  case half => exact .map _ (half _)
  case eval.none => rcases u with (_ | _ | _) | _ <;> exact .map _ ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  case eval.some =>
    refine .map _ ((Upto.bind (n := 2) (m := 0) ?_ fun y => by rcases u with (_ | _ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩).mono (by simp [Prim.evals]))
    unfold keyOn; split_ifs
    exacts [.ask _ id (Nat.zero_le _), (half _).bind fun _ => (half _).bind (m := 0) fun _ => .ret _]
  case encaps | reveal => exact .map _ (.ret _)
  all_goals exact .map _ ⟨le_rfl, fun _ => trivial⟩
theorem card_short : ((Fintype.card Short : ℕ) : ℝ) = 2 ^ 256 := by
  simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
variable {C : View G → Prims G Bool} {v : Gains} {e f : ℕ} (he : ∀ y, Law.Calls Prim.evals (C y) e) (hf : ∀ y, Law.Calls Prim.halves (C y) f)
include he hf
theorem forth (named) (hv : v.Bounds Prim.marked C) : Near ((Hop.Keyed.early may fun _ => unif Dig).chance ((toBox K G named).run C))
    ((Hop.Keyed.late may fun _ => unif Dig).chance ((toBox K G named).run C)) (v.hideX 1 (3 * e + f) (1 / 2 ^ 256)) (v.hideE 1 (3 * e + f) (1 / 2 ^ 256)) := by
  have g := (tools.passes _ _ _ _ _ _ _ _ (toBox K G named) _ boxAsk (max · 1) (box_profile K named)).1 ⟨begun 0⟩ C v _ (box_own K named he hf) hv
  have k := Key.keyedApart Short (Party G × Ct) (Rest G) (fun _ => Dig) may (fun _ => unif Dig) ((toBox K G named).run C) _
    (fun _ _ _ a b => a.trans b.symm) (by convert g using 2; rename_i x; cases x <;> rfl)
  simp only [Gains.under, max_self, one_mul, zero_add, card_short] at k
  exact k
theorem back (named) (hv : v.Back Prim.marked C) : Near ((Hop.Keyed.late may fun _ => unif Dig).chance ((toBox K G named).run C))
    ((Hop.Keyed.early may fun _ => unif Dig).chance ((toBox K G named).run C)) (v.hideX 1 (3 * e + f) (1 / 2 ^ 256)) (v.hideE 1 (3 * e + f) (1 / 2 ^ 256)) := by
  have g := Pass.backPasses _ _ _ _ _ _ _ _ (toBox K G named) _ boxAsk (max · 1) C v _ (box_profile K named) ⟨begun 0⟩ (box_own K named he hf) hv
  have k := keyedApartBack (N := Short) (may := may) (fun _ => unif Dig) ((toBox K G named).run C) _
    (fun _ _ _ a b => a.trans b.symm) (by convert g using 2; rename_i x; cases x <;> rfl)
  simp only [Gains.under, max_self, one_mul, zero_add, card_short] at k
  exact k
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Secrets
