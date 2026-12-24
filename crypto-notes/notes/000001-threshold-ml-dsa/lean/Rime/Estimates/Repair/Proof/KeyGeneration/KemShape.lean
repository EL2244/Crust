import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTop
import Rime.Estimates.Repair.Proof.KeyGeneration.KemCap
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shape
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {α Q : Type} {R : Q → Type}
theorem cost_side {p : Low T α} {n : ℕ} (h : Cost p n) : Cost (kemSide (R := R) p) n :=
  (cost_via (k := 1) (r := fun z => (call (Sum.inr z) : Prog (Q ⊕ _) (Two R (Below T)) _)) h fun _ => cost_call _).le (by omega)
theorem leaves_route {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p)
    (r : (z : Z) → Prog Z' V' (V z)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (p := r z) (leaves_true _) fun v _ => ih v (h v)
theorem last_cost (c : Win) (o) (s : Box' T) : Cost (boxLast c o s) (work G w) := by
  refine Cost.le (cost_ite (cost_pure _) (cost_ite (m := 14) (cost_pure _) ?_)) (le_work (by simp; nlinarith [Nat.zero_le G.width]))
  split
  · exact cost_verdict (fun _ => cost_call _) ..
  · exact (cost_pure _).le (Nat.zero_le _)
theorem ask_three (s : Box' T) (z : Ora T) : ask ld 3 s z = base z := by
  cases z
  case h x =>
    cases x <;> simp only [ask, read, readImage, readHid, Stem.plain]
    all_goals repeat' split
    all_goals first | rfl | omega
  case a => simp [ask]
  all_goals rfl
theorem ask_ten (s : Box' T) (z : Ora T) : Law.Plain (fun _ => true) (ask ld 10 s z) 1 := by
  have b (z : Ora T) : Law.Plain (fun _ => true) (base z) 1 := plain_call _ le_rfl
  have c (z : Cell G) : Law.Plain (fun _ => true) (cell (T := T) z) 1 := plain_call _ le_rfl
  cases z
  case h x =>
    cases x <;> simp only [ask, read, readImage, readHid, Stem.plain]
    all_goals repeat' split
    all_goals first | exact b _ | exact c _ | trivial | omega
  case a => simp only [ask]; split; exacts [trivial, b _]
  all_goals exact b _
theorem route_ten (s : Box' T) (z : Ora T) : (ask ld 10 s z).via toRandom = kemSide (ask ld 10 (s.data.box T) z) := by
  change _ = kemSide (ask ld 10 s z)
  cases z
  case h x =>
    cases x <;> simp only [ask, read, readImage, readHid, Stem.plain]
    all_goals repeat' split
    all_goals first | rfl | omega
  case a => simp only [ask]; split <;> rfl
  all_goals rfl
theorem kem_cost (fit : Fit T C' ld w) (x : Op T) (s : Box' T) : Cost (kemAnswer C' ld x s) (work G w) := by
  have l : 3 * G.width + 8 ≤ work G w := le_work (by nlinarith [Nat.zero_le G.width])
  have r {x : Op T} (h : CostO (kemAct C' ld s x) (3 * G.width + 8)) : Cost (kemRefuse C' ld s x) (work G w) :=
    (cost_ite (cost_pure _) (cost_map _ h)).le (by omega)
  have f {β : Type} : CostO (failure : OptionT (KemLow T) β) (3 * G.width + 8) := trivial
  cases x
  case ek => refine r ?_; simp only [kemAct]; split; exacts [(costO_map _ (costO_mk (cost_call _))).le (by omega), f]
  case dec => refine r ?_; simp only [kemAct]; split; exacts [(costO_map _ (costO_mk (cost_call _))).le (by omega), f]
  case send =>
    refine r ?_; simp only [kemAct]
    split
    · split
      · refine (costO_bind (m := 3 * G.width + 4) (costO_mk (cost_call _)) fun _ => costO_mk (cost_side ?_)).le (by omega)
        exact (costO_bind (cost_pairOf ..) fun _ => costO_bind (cost_seedsOf (k := G.width) C' 3 _ _ _ _ (len_sent ..)) fun _ =>
          costO_bind (cost_up (cost_base _)) fun _ => costO_bind (cost_up (cost_base _)) fun _ => costO_pure _).le (by omega)
      · exact f
    · exact f
  case take =>
    refine r ?_; simp only [kemAct]
    split
    · split
      · refine costO_map _ ?_
        split
        · exact (costO_mk (cost_side (cost_pairOf ..))).le (by omega)
        · exact CostO.le (n := 1 + 1) (costO_bind (costO_mk (cost_call _)) fun _ => costO_lift (cost_side (cost_base _))) (by omega)
      · exact f
    · exact f
  all_goals exact cost_side (answer_calls fit ..)
theorem pairing_cost (y) : Cost (toPairing (T := T) y) 1 := by
  rcases y with (_ | _ | _) | _ <;> simp only [toPairing]
  · split; exacts [cost_map _ (cost_call _), cost_map _ (cost_side (cost_cell _))]
  · split; exacts [cost_call _, cost_map _ (cost_side (cost_cell _))]
  · split; exacts [cost_call _, trivial]
  · exact cost_call _
theorem random_cost (y) : Cost (toRandom (T := T) y) 1 := by
  unfold toRandom; split
  · split <;> exact cost_call _
  · split <;> exact cost_call _
  · exact cost_call _
theorem triesBy_cost {Z : Type} {V : Z → Type} {lab : Fin 64 → Prog Z V Dig} {str : Dig → Prog Z V Strings} (h : ∀ r, Cost (lab r) 1)
    (h' : ∀ x, Cost (str x) 1) (l u) : CostO (triesBy (G := G) lab str l u) (2 * l.length) := by
  induction l generalizing u with
  | nil => trivial
  | cons r l ih =>
    refine (costO_bind (m := 1 + 2 * l.length) (costO_lift (h r)) fun x => ?_).le (by simp; omega)
    split
    · trivial
    refine costO_bind (costO_lift (h' x)) fun y => ?_
    split
    · trivial
    · split; exacts [trivial, ih _]
theorem prf_cost (fit : Fit T C' ld w) (x : Op T) (s : Box' T) : Cost (prfAnswer C' ld x s) (work G w) := by
  cases x
  case tries =>
    simp only [prfAnswer, triesWith]
    split
    · trivial
    split
    · exact (cost_map _ (triesBy_cost (fun _ => cost_side (cost_base _)) (fun _ => cost_call _) ..)).le
        (le_work (by simp; nlinarith [Nat.zero_le G.width]))
    · trivial
  all_goals exact Cost.le (n := 1 * work G w) (cost_via (k := 1) (answer_calls fit 10 _ s) random_cost) (by omega)
theorem with_capped {Z : Type} {V : Z → Type} {s : Box' T} (h : Capped ld s) (f : ℕ → Dig → OptionT (Prog Z V) (Option (Fin 64 × Pair))) :
    Leaves (fun r => Capped ld r.2) (triesWith ld f s) := by
  unfold triesWith
  split
  · exact h
  split
  · exact leaves_map _ fun | none => ⟨h.1, h.2, h.3, h.4⟩ | some _ => ⟨h.1, h.2, h.3, h.4⟩
  · exact ⟨h.1, h.2, h.3, h.4⟩
theorem prf_capped {s : Box' T} (h : Capped ld s) (x : Op T) : Leaves (fun r => Capped ld r.2) (prfAnswer C' ld x s) := by
  cases x
  case tries => simp only [prfAnswer]; exact with_capped h _
  all_goals (simp only [prfAnswer]; exact leaves_route (P := fun r : _ × Box' T => Capped ld r.2) (Ten.answer_capped h _) _)
theorem shape_of (tl : Tools) (fit : Fit T C' ld w) (r : ℕ) (o' : Q → Bool) {D : Type} (host : (x : Op T) → Box' T →
    Prog (Q ⊕ Ora T ⊕ Cell G) (Two R (Below T)) (x.Reply × Box' T)) (c : Win) (data : Box' T → D) (f : D → (z : Ora T) → Low T z.Ans)
    (Inv : Box' T → Prop) (pub : ∀ z s, host (.pub z) s = (·, s) <$> kemSide (f (data s) z)) (one : ∀ d z, Law.Plain (fun _ => true) (f d z) 1)
    (cost : ∀ x s, Cost (host x s) (work G w)) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (host x s))
    (start : Leaves (fun r => Inv r.2) (boxFirst T)) :
    let L := (upper C' ld T r).comp (⟨Box' T, _, Below T, laws Ora.law Cell.law, fun _ : Unit => kemSide (boxFirst T), host,
      fun o s => kemSide (boxLast c o s)⟩ : Layer Unit _ _ Unit R Bool)
    L.Reads Call.isOra o' (fun s => data s.2) (fun d => callsBy (f d)) (fun _ => 1) ∧
      L.Steps Call.isOra (Sum.elim o' fun _ => true) (fun s => True ∧ Inv s.2) (work G w * (work G w + 2)) := by
  refine ⟨⟨fun s x h => ?_, fun t x k h => ?_⟩, ?_⟩
  · cases x
    case ora z =>
      show _ <$> (right (host (.pub z) s.2) >>= fun x => pure ((x.1, s.1), x.2)) = _
      rw [pub, Shape.right_map]; simp only [bind_map_left]; exact _root_.map_bind ..
    all_goals cases h
  · cases x
    case ora z => exact weigh_right (weigh_plain (one t z))
    all_goals cases h
  · have u := (counts G T C' ld w r fit).2
    have := tl.steps _ _ _ _ _ _ _ _ _ _ _ _ (upper C' ld T r) (⟨Box' T, _, Below T, laws Ora.law Cell.law, fun _ : Unit => kemSide (boxFirst T), host,
      fun o s => kemSide (boxLast c o s)⟩ : Layer Unit _ _ Unit R Bool) _ Op.isOra o' (fun _ => 1) _ Inv _ _ (work G w)
      (fun x s h => by
        cases x
        case pub z => exact ⟨_, pub z s, fun _ => weigh_plain (one _ z)⟩
        all_goals cases h) (steps_less u _) (steps_less u _)
      ⟨fun _ => spends_of (P := fun y : Unit × Box' T => Inv y.2) (fun _ _ => trivial) (leaves_route start _),
        fun x s _ i => spends_of (P := fun y : _ × Box' T => Inv y.2) ((cost x s).any _) (keep x s i),
        fun o s _ => (cost_side (last_cost c o s)).any _⟩
    convert this using 1
    simp; ring
end Rime.Estimates.Repair.Still.Keygen.Kem
namespace Rime.Estimates.Repair.Still.Keygen
open Rime.Estimates.Repair.Still.Keygen.Kem Rime.Estimates.Repair.Still.Keygen.Shape Shared.Games Shared.GamesRime
theorem kemShape (tl : Tools) : KemShape := fun G T c C' ld w r o' fit => by
  have := shape_of tl fit r o' (fun x s => (kemAnswer C' ld x s).via toPairing) c (fun _ => ()) (fun _ => base) (fun _ => True)
    (fun z s => by simp only [kemAnswer, answer, ask_three]; rfl) (fun _ _ => plain_call _ le_rfl)
    (fun x s => (cost_via (k := 1) (kem_cost fit x s) pairing_cost).le (by omega)) (fun _ _ _ => leaves_true _) (leaves_true _)
  simp only [and_self] at this; exact this
theorem prfShape (tl : Tools) : PrfShape := fun G T c C' ld w r o' fit => by
  have := shape_of tl fit r o' (prfAnswer C' ld) c (·.data) (fun d => ask ld 10 (d.box T)) (Capped ld)
    (fun z s => by simp only [prfAnswer, answer, via_map, route_ten]) (fun _ => ask_ten _) (prf_cost fit) (fun x _ h => prf_capped h x)
    fun _ => ⟨List.nodup_nil, fun _ h => (nomatch h), fun _ h => absurd rfl h, fun _ h => nomatch h⟩
  exact ⟨this.1, _, fun s h => h.2.fits, this.2⟩
end Rime.Estimates.Repair.Still.Keygen
