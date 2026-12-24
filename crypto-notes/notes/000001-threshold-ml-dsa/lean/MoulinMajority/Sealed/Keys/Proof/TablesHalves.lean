import MoulinMajority.Sealed.Keys.Proof.TablesHalvesNamed
import MoulinMajority.Sealed.Keys.Proof.TablesHalvesSafe
import MoulinMajority.Sealed.Proof.TablesTop
import Common.Hops.Proof.HiddenApart
/-! # The halves of pair keys are hidden under secrets that were not shown -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Halves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
set_option exponentiation.threshold 600

abbrev Rest (G : Setup) := Party G × Party G × Handle G
/-- The receiver and the ciphertext whose secret a half reads. -/
def owner (x : Rest G) : Party G × Ct := (x.2.1, x.2.2.from x.1 x.2.1)
def may (h : Party G × Ct) (x : Rest G) : Prop := h = owner x
abbrev Boxing (G : Setup) := Prog (Hop.Keyed.Call Short (may (G := G)) ⊕ WideAt G) (Two (Hop.Keyed.Call.Reply (fun _ => Dig) may) (Wide G))
def outer (p : Wides G α) : Boxing G α := p.via fun z => .ask (.inr z) .ret
def halfIn (a b : Party G) (h : Handle G) : Boxing G Dig := .ask (.inl (.eval (owner (a, b, h)) (a, b, h) rfl)) .ret
def keyIn (p : Party G × Party G) : Option (Handle G) → Boxing G Dig
  | none => outer (atName (.key none p))
  | some h => do let u ← halfIn p.1 p.2 h; let v ← halfIn p.2 p.1 h; pure fun n => u n ^^^ v n
def boxing : (x : Prim G) → Boxing G x.Ans
  | .more (.half k a b h) => .ask (.inl (.ask k (a, b, h))) .ret
  | .reveal j c => .ask (.inl (.show (j, c))) .ret
  | .half a b h => halfIn a b h
  | .eval h u => do outer (atCell (.base (.keyed (← keyIn u.pair h) u)))
  | x => outer (direct 4 x)
def toBox (G : Setup) : Common.Layer Unit (Prim.Ans (G := G)) Bool Unit (Hop.Keyed.Call.Reply (N := Short) (fun _ => Dig) (may (G := G))) Bool where
  σ := Unit
  Z := WideAt G
  V := Wide G
  ν := wideLaw G
  first _ := pure ((), ())
  host x s := (·, s) <$> boxing x
  last b _ := pure b
abbrev KeyCell (G : Setup) := Hop.Keyed.Cell Short (Party G × Ct) (Rest G)
abbrev Inside (G : Setup) : WideAt G ⊕ KeyCell G → Type := Two (Wide G) (Hop.Keyed.Cell.Ans fun _ => Dig)
abbrev insideLaw (G : Setup) : (z : WideAt G ⊕ KeyCell G) → PMF (Inside G z) := laws (wideLaw G) (Hop.Keyed.Cell.law fun _ => unif Dig)
abbrev Insides (G : Setup) := Prog _ (Inside G)
def placed : WideAt G → WideAt G ⊕ KeyCell G
  | .inl (.inl (.inr (.base (.half k a b h)))) => .inr (.base k (a, b, h))
  | .inl (.inl (.inr (.secret j c))) => .inr (.name (j, c))
  | .inl (.inl (.inr (.half a b h))) => .inr (.own (owner (a, b, h)) (a, b, h))
  | z => .inl z
def unplaced : WideAt G ⊕ KeyCell G → WideAt G
  | .inr (.base k x) => .inl (.inl (.inr (.base (.half k x.1 x.2.1 x.2.2))))
  | .inr (.name h) => .inl (.inl (.inr (.secret h.1 h.2)))
  | .inr (.own _ x) => .inl (.inl (.inr (.half x.1 x.2.1 x.2.2)))
  | .inl z => z
def placedAs : (z : WideAt G) → Inside G (placed z) → Wide G z
  | .inl (.inl (.inr (.base x))) => match x with | .half .. | .cts _ | .coins .. | .wide _ => fun y => y
  | .inl (.inl (.inr (.echo ..))) | .inl (.inl (.inr (.mark ..))) | .inl (.inl (.inr (.sent ..))) | .inl (.inl (.inr (.made ..)))
  | .inl (.inl (.inr (.secret ..))) | .inl (.inl (.inr (.flow ..))) | .inl (.inl (.inr (.off ..))) | .inl (.inl (.inr (.wide ..)))
  | .inl (.inl (.inr (.run ..))) | .inl (.inl (.inr (.half ..))) | .inl (.inl (.inl _)) | .inl (.inr _) | .inr _ => fun y => y
def inward (p : Wides G α) : Insides G α := p.via fun z => placedAs z <$> call (placed z)
theorem lazy_inward (p : Wides G Bool) : lazy (insideLaw G) (inward p) (fun _ => none) = lazy (wideLaw G) p fun _ => none :=
  tools.tables.1 _ _ _ _ _ (wideLaw G) (insideLaw G) placed placedAs p (LeftInverse.injective (g := unplaced) fun z => by
    rcases z with ((_ | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _) | _ <;> first | rfl | (cases x <;> rfl)) fun z => by
    rcases z with ((_ | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _) | _ <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
theorem serve_along {Q Z σ τ : Type} {R : Q → Type} {W : Z → Type} {H : (x : Q) → σ × τ → Prog Z W (R x × σ × τ)} {h : (x : Q) → τ → Prog Z W (R x × τ)} {s : σ}
    (e : ∀ x t, H x (s, t) = (fun r => (r.1, s, r.2)) <$> h x t) (p : Prog Q R α) (t : τ) : p.serve H (s, t) = (fun r => (r.1, s, r.2)) <$> p.serve h t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t)
  | ask x k ih =>
    show H x (s, t) >>= _ = _ <$> (h x t >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem box_run {σ : Type} (s : σ) (h) (h' : (x : Prim G) → σ → Insides G (x.Ans × σ))
    (e : ∀ x t, Law.nest (toBox G).host (Hop.under (Wide G) h) x ((), t) = (fun r => (r.1, (), r.2)) <$> h' x t) (B : Caller (Prim.Ans (G := G))) :
    (Hop.box (V := Hop.Keyed.Cell.Ans fun _ => Dig) (Hop.Keyed.Cell.law fun _ => unif Dig) s h fun _ => True).chance ((toBox G).run B) =
      (lazy (insideLaw G) ((B ()).serve h' s >>= fun r => pure r.1) (fun _ => none) true).toReal := by
  rw [Hop.box, comp_on, chance_on]
  refine congrArg (fun p => (lazy (insideLaw G) p (fun _ => none) true).toReal) ?_
  show Prog.serve _ (B ()) ((), s) >>= _ = _
  erw [serve_along e (B ()) s]
  refine (bind_map_left ..).trans (congrArg _ (funext fun b => ?_))
  simp only [decide_true, Bool.and_true]; rfl
theorem early_run (B : Caller (Prim.Ans (G := G))) : (Hop.Keyed.early may fun _ => unif Dig).chance ((toBox G).run B) = (primed G 4).chance B := by
  rw [primed_eq, L, ← lazy_inward, Hop.Keyed.early, box_run _ _ (fun x s => (·, s) <$> inward (direct 4 x)) fun x t => by
    rcases x with _ | _ | _ | x | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ <;> first | rfl | (cases x <;> rfl)]
  refine congrArg (fun p => (lazy (insideLaw G) p (fun _ => none) true).toReal) ?_
  rw [serve_plain, bind_map_left, inward, via_twice]; exact bind_pure _

/-! ## The late box against the layer that tells -/
def lateHost : (x : Prim G) → Learnt G → Insides G (x.Ans × Learnt G)
  | .more (.half k a b h), s => match s.find? fun p => p.2 = k ∧ may p.1 (a, b, h) with
    | some p => .ask (.inr (.own p.1 (a, b, h))) fun y => .ret (y, s)
    | none => .ask (.inr (.base k (a, b, h))) fun y => .ret (y, s)
  | .reveal j c, s => match s.find? (·.1 = (j, c)) with
    | some p => .ret (p.2, s)
    | none => .draw (unif Short) fun n => .ret (n, s ++ [((j, c), n)])
  | x, s => (·, s) <$> inward (direct 5 x)
theorem late_run (B : Caller (Prim.Ans (G := G))) : (Hop.Keyed.late may fun _ => unif Dig).chance ((toBox G).run B) =
    (lazy (insideLaw G) ((B ()).serve lateHost [] >>= fun r => pure r.1) (fun _ => none) true).toReal := by
  rw [Hop.Keyed.late]
  refine box_run _ _ _ (fun x t => ?_) B
  rcases x with _ | _ | _ | x | _ | _ | _ | _ | ⟨j, c⟩ | _ | ⟨_ | _, _⟩
  case more =>
    cases x with
    | half k a b h =>
      show _ <$> (second _ >>= _) = _
      rw [lateHost]; dsimp only
      generalize e : List.find? _ t = o
      generalize e' : List.find? _ t = o'
      obtain rfl : o = o' := by rw [← e, ← e']; congr!
      cases o <;> rfl
    | _ => rfl
  case reveal =>
    show _ <$> (second _ >>= _) = _
    rw [lateHost]; dsimp only
    generalize e : List.find? _ t = o
    generalize e' : List.find? _ t = o'
    obtain rfl : o = o' := by rw [← e, ← e']; congr!
    cases o <;> rfl
  all_goals rfl
def toldHost (x : Prim G) (l : Learnt G) : Insides G (x.Ans × Learnt G) := inward ((learning x l).via (direct 5))
def NoName : WideAt G ⊕ KeyCell G → Prop | .inr (.name _) => False | _ => True
/-- The names that were shown are those in the table on the right, which holds no others. -/
structure Shown (s : Learnt G) (T : Tab (Inside G)) (l : Learnt G) (T' : Tab (Inside G)) : Prop where
  same : ∀ z, NoName z → T z = T' z
  mem : ∀ y, y ∈ s ↔ y ∈ l
  name : ∀ h n, T' (.inr (.name h)) = some n ↔ (h, n) ∈ s
theorem Shown.put {s l : Learnt G} (T T' : Tab (Inside G)) (z v) (p : NoName z) (h : Shown s T l T') :
    Shown s (Linking.Guess.put T z v) l (Linking.Guess.put T' z v) := by
  refine ⟨fun y u => ?_, h.mem, fun k n => by rw [put_ne _ _ fun e => by subst e; exact p]; exact h.name k n⟩
  by_cases c : y = z
  · subst c; rw [put_self, put_self]
  · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y u
theorem shown_step : Priced (insideLaw G) (insideLaw G) lateHost toldHost Shown (fun _ => false) 0 := by
  intro x s T l T' W W' d A h
  rw [mul_zero, add_zero]
  have same (p : Insides G x.Ans) (a : Only NoName p) (e : lateHost x s = (·, s) <$> p) (e' : toldHost x l = (·, l) <$> p) :
      lazy (insideLaw G) (lateHost x s >>= W) T true ≤ lazy (insideLaw G) (toldHost x l >>= W') T' true + d := by
    rw [e, e', bind_map_left, bind_map_left]
    exact both_two (I := fun T T' => Shown s T l T') (fun _ _ z p u => u.same z p) Shown.put a (fun r T T' u => h r _ T _ T' u) T T' A
  rcases x with _ | _ | _ | x | _ | _ | _ | _ | ⟨j, c⟩ | _ | ⟨_ | _, _⟩
  case more =>
    cases x with
    | half k a b w =>
      by_cases u : (owner (a, b, w), k) ∈ l
      · refine same (.ask (.inr (.own (owner (a, b, w)) (a, b, w))) .ret) ⟨trivial, fun _ => trivial⟩ ?_ (by rw [toldHost, learning, if_pos (by exact u)]; rfl)
        rw [lateHost]
        generalize e : List.find? _ s = o
        rcases o with _ | p
        · exact (List.find?_eq_none.1 e _ ((A.mem _).2 u) (decide_eq_true ⟨rfl, rfl⟩)).elim
        · have : p.1 = owner (a, b, w) := by have := List.find?_some e; exact (of_decide_eq_true this).2
          obtain ⟨p, n⟩ := p
          subst this; rfl
      · refine same (.ask (.inr (.base k (a, b, w))) .ret) ⟨trivial, fun _ => trivial⟩ ?_ (by rw [toldHost, learning, if_neg (by exact u)]; rfl)
        rw [lateHost, List.find?_eq_none.2 fun p o q => u ((A.mem _).1 (by
          obtain ⟨q₁, q₂⟩ := of_decide_eq_true q
          rw [← q₁, ← show p.1 = _ from q₂]; exact o))]
        rfl
    | _ => exact same (inward (direct 5 _)) ⟨trivial, fun _ => trivial⟩ rfl rfl
  case reveal =>
    show lazy _ (lateHost _ s >>= W) T true ≤ lazy _ (.ask (.inr (.name (j, c))) fun n => W' (n, ((j, c), n) :: l)) T' true + d
    rw [lateHost]
    generalize e : List.find? _ s = o
    rcases o with _ | ⟨p, y₀⟩
    · have n : T' (.inr (.name (j, c))) = none := by
        rcases u : T' (.inr (.name (j, c))) with _ | n
        exacts [rfl, (List.find?_eq_none.1 e _ ((A.name _ _).1 u) (decide_eq_true rfl)).elim]
      rw [lazy_new _ n, ← avg_plus]
      refine le_of_eq_of_le (lazy_drawn (unif Short) (fun v => W (v, s ++ [((j, c), v)])) T) (avg_le_avg fun v _ => h v _ _ _ _ ⟨fun z p => ?_, fun y => ?_, fun k w => ?_⟩)
      rotate_left
      · rw [List.mem_append, List.mem_singleton, List.mem_cons, A.mem, or_comm]
      rotate_left
      · rw [put_ne _ _ fun e => by subst e; exact p]; exact A.same z p
      · by_cases q : k = (j, c)
        · subst q
          rw [put_self, List.mem_append, ← A.name, n, List.mem_singleton]
          exact ⟨fun u => .inr (by cases u; rfl), fun u => u.elim nofun fun u => by cases u; rfl⟩
        · rw [put_ne _ _ fun e => q (by cases e; rfl), List.mem_append, A.name, List.mem_singleton]
          exact ⟨.inl, fun u => u.resolve_right fun u => q (congrArg Prod.fst u)⟩
    · obtain rfl : p = (j, c) := by have := List.find?_some e; exact of_decide_eq_true this
      have o := List.mem_of_find?_eq_some e
      rw [lazy_ask_some _ ((A.name _ _).2 o)]
      exact h y₀ _ _ _ _ ⟨A.same, fun y => by rw [List.mem_cons, A.mem]; exact ⟨.inr, fun u => u.elim (fun u => u ▸ (A.mem _).1 o) id⟩, A.name⟩
  case eval.none => exact same (inward (direct 5 _)) ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩ rfl rfl
  case eval.some => exact same (inward (direct 5 _)) ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩ rfl rfl
  all_goals exact same (inward (direct 5 _)) ⟨trivial, fun _ => trivial⟩ rfl rfl
theorem late_le (B : Caller (Prim.Ans (G := G))) : (Hop.Keyed.late may fun _ => unif Dig).chance ((toBox G).run B) ≤ (primed G 5).chance ((learner G).run B) := by
  rw [late_run, primed_eq, L, ← lazy_inward, tell_run]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((Linking.Guess.counted shown_step (l := fun b _ => b) (l' := fun b _ => b) (fun _ _ _ _ _ _ => rfl) (B ()) 0 [] _ [] _
    (Sessions.calls_none _) ⟨fun _ _ => rfl, fun _ => .rfl, fun _ _ => by simp⟩).trans (le_of_eq ?_))
  rw [mul_zero, add_zero]
  refine congrArg (fun p => lazy (insideLaw G) p (fun _ => none) true) ?_
  rw [inward, Hop.via_bind, Hop.via_bind, Hop.via_serve, Hop.via_serve]; rfl
def boxAsk : Hop.Keyed.Call Short (may (G := G)) → Bool | .ask .. => true | _ => false
theorem box_gains {B : Caller (Prim.Ans (G := G))} {v : Gains} (hv : v.Bounds Prim.marked B) : (v.under (max · 1) 0).Bounds boxAsk ((toBox G).run B) :=
  (tools.passes _ _ _ _ _ _ _ _ (toBox G) _ boxAsk (max · 1) fun x s u => by
    rcases x with _ | _ | _ | x | _ | _ | _ | _ | _ | _ | _
    case more =>
      cases x with
      | half => exact ⟨_, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
      | _ => exact ⟨_, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    case ora | ask => exact ⟨_, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    all_goals cases u).1 ⟨()⟩ B v 0
    (own_of_cost (toBox G) Prim.marked _ (fun _ => 0) (fun _ => false) (fun _ => .ret _) (fun x s o _ => .map _ (by
      rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩
      any_goals exact absurd rfl o
      case eval.none => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      case eval.some => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
      all_goals exact ⟨le_rfl, fun _ => trivial⟩)) (fun _ _ => .ret _) B 0 (fun _ => weighs_zero _) fun _ => Sessions.calls_none _) hv
theorem halvesHidden : HalvesHidden := fun G B v hv => by
  have k := Key.keyedApart Short (Party G × Ct) (Rest G) (fun _ => Dig) may (fun _ => unif Dig) ((toBox G).run B) _
    (fun _ _ _ a b => a.trans b.symm) (by convert box_gains hv using 2; rename_i x; cases x <;> rfl)
  simp only [Gains.under, max_self, mul_zero, add_zero, Fintype.card_fun, Fintype.card_fin] at k
  rw [show ((256 ^ 32 : ℕ) : ℝ) = 2 ^ 256 by norm_num] at k
  exact near_widen k (early_run B).ge (add_le_add (late_le B) le_rfl) le_rfl
end MoulinMajority.Sealed.Keys.Halves
