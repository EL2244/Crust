import Glaze.Game.Quantum.Proof.Tosses.Plan
/-! # Totals as seeds: the host with a handle for each seeded opening -/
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

/-- The private oracles, and for each handle a total and its matrices. -/
inductive Cel (P : Plan) (n : ℕ) | base (x : Bundle P) | name (h : Fin n) | own (h : Fin n)
abbrev Cel.Ans : Cel P n → Type | .base x => x.Ans | .name _ => P.M | .own _ => P.U
def Cel.law : (z : Cel P n) → PMF z.Ans | .base x => Bundle.law P x | .name _ => Common.unif _ | .own _ => P.ν
instance [Countable P.V] [Countable P.U] (z : Cel P n) : Countable z.Ans := by cases z <;> infer_instance
def ask (z : Cel P n) : Prog (Cel P n) Cel.Ans z.Ans := call z
def up (x : Bundle P) : Prog (Cel P n) Cel.Ans x.Ans := ask (.base x)
/-- The state after the last opening at a seeded step. -/
def sown (z : State P) (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (r : P.Rnd) (o m : P.M) (v : P.V) (u : P.U) : State P :=
  let z := shown z s j k c r (named c o m)
  { z with toss := update z.toss (s, m) (some v), done := update z.done s (some (k, v, u)) }
def others (s : P.S) (j : P.Id) : List P.Id := ((P.who s).erase j).sort (· ≤ ·)
/-- A late opening at a seeded step, with total and matrices from the handle. -/
def seeding (h : Fin n) (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (z : State P) : Prog (Cel P n) Cel.Ans (P.Rnd × State P) :=
  sample (Common.unif P.Rnd) >>= fun r => if Settles (shown z s j k c r 0) s k then
    (pieces (bundles P) z s k (others s j)).via up >>= fun o => ask (.name h) >>= fun m => sample P.μ >>= fun v =>
      ask (.own h) >>= fun u => pure (r, sown z s j k c r o m v u)
  else (fun pad => (r, shown z s j k c r pad)) <$> sample (Common.unif P.W)
def plainly (x : Call P) (z : State P × ℕ) : Prog (Cel P n) Cel.Ans (x.Ans × State P × ℕ) :=
  (fun y => (y.1, y.2, z.2)) <$> (staged (bundles P) true false x z.1).via up
def counted : (x : Call P) → State P × ℕ → Prog (Cel P n) Cel.Ans (x.Ans × State P × ℕ)
  | .reveal s j k, z => match z.1.vowed (s, j) with
    | some (c, none) => if h : P.seeded s ∧ z.2 < n then (fun y => (y.1, y.2, z.2 + 1)) <$> seeding ⟨z.2, h.2⟩ s j k c z.1 else plainly (.reveal s j k) z
    | _ => plainly (.reveal s j k) z
  | x, z => plainly x z
/-- The call opens a late commitment at a seeded step. -/
def Sows (x : Call P) (z : State P) : Prop := ∃ s j k c, x = .reveal s j k ∧ z.vowed (s, j) = some (c, none) ∧ P.seeded s
theorem counted_cases (x : Call P) (z : State P × ℕ) : (counted (n := n) x z = plainly x z ∧ (z.2 < n ∨ isG x → ¬ Sows x z.1)) ∨
    ∃ s j k c, ∃ h : z.2 < n, x = .reveal s j k ∧ z.1.vowed (s, j) = some (c, none) ∧ P.seeded s ∧
      counted (.reveal s j k) z = (fun y => (y.1, y.2, z.2 + 1)) <$> seeding ⟨z.2, h⟩ s j k c z.1 := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact .inl ⟨rfl, by rintro _ ⟨_, _, _, _, ⟨⟩, -⟩⟩
  · exact .inl ⟨rfl, by rintro _ ⟨_, _, _, _, ⟨⟩, -⟩⟩
  swap; · exact .inl ⟨rfl, by rintro _ ⟨_, _, _, _, ⟨⟩, -⟩⟩
  rcases e : z.1.vowed (s, j) with _ | ⟨c, _ | r⟩
  · exact .inl ⟨by simp only [counted, e], by rintro _ ⟨_, _, _, _, ⟨⟩, e', -⟩; simp [e] at e'⟩
  swap; · exact .inl ⟨by simp only [counted, e], by rintro _ ⟨_, _, _, _, ⟨⟩, e', -⟩; simp [e] at e'⟩
  by_cases h : P.seeded s ∧ z.2 < n
  · exact .inr ⟨s, j, k, c, h.2, rfl, e, h.1, by simp only [counted, e, dif_pos h]⟩
  · refine .inl ⟨by simp only [counted, e, dif_neg h], ?_⟩
    rintro (l | l) ⟨_, _, _, _, ⟨⟩, -, sd⟩
    exacts [h ⟨sd, l⟩, nomatch l]

/-! ## The calls for matrices -/
def isSeed : Bundle P → Bool := (· matches .crs _)
theorem calls_answer (z : State P) (x : Hash P) : Law.Calls isSeed (answer (bundles P) z x) (x matches .crs _).toNat := by
  cases x <;> simp only [answer]
  · cases z.com _; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · cases z.toss _; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · cases z.crs _; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_total (z : State P) (s k r) : ∀ l m, Law.Calls isSeed (total (bundles P) z s k r l m) 0
  | [], _ => trivial
  | j :: l, _ => calls_le (m := 0) (calls_answer z (.commit s j (r j))) (fun _ => calls_ite (calls_total z s k r l _) trivial) le_rfl
theorem calls_expand (z : State P) (s m) : Law.Calls isSeed (expand (bundles P) z s m) 1 :=
  calls_le (m := 1) (calls_answer z (.toss s m)) (fun _ => calls_ite (Law.calls_map.2 (calls_answer z (.crs m))) trivial) le_rfl
theorem calls_pieces (z : State P) (s k) : ∀ l, Law.Calls isSeed (pieces (bundles P) z s k l) 0
  | [] => trivial
  | j :: l => by
    refine calls_le (n := 0) (m := 0) (Law.calls_map.2 ?_) (fun _ => Law.calls_map.2 (calls_pieces z s k l)) le_rfl
    cases ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r)
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_draw {Z β γ : Type} {V : Z → Type} {c : Z → Bool} {p : PMF β} {f : β → Prog Z V γ} {m} (h : ∀ b, Law.Calls c (f b) m) :
    Law.Calls c (sample p >>= f) m := fun b _ => h b
theorem calls_staged (x : Call P) (z : State P) : Law.Calls isSeed (staged (bundles P) true false x z) 1 := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact Law.calls_map.2 (Law.calls_mono (calls_answer z x) (Bool.toNat_le _))
  · simp only [staged, host]
    rcases z.vowed (s, j) with _ | c
    · exact calls_ite (calls_draw fun _ => calls_draw fun r => calls_le (m := 0) (calls_answer z (.commit s j r)) (fun _ => trivial) zero_le_one) fun _ _ => trivial
    · trivial
  · simp only [staged]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [trivial, fun r _ => calls_ite (calls_le (m := 1) (calls_pieces z s k _) (fun o m _ v _ => calls_ite
      (calls_le (m := 0) (calls_answer _ (.crs m)) (fun _ => trivial) le_rfl) trivial) le_rfl) fun _ _ => trivial, trivial]
  · refine Law.calls_map.2 (calls_le (m := 1) (calls_total z s k r _ _) (fun y => ?_) le_rfl)
    rcases y with _ | m
    · trivial
    rcases z.done s with _ | ⟨k', v⟩
    exacts [Law.calls_map.2 (calls_expand z s m), calls_ite trivial (Law.calls_map.2 (calls_expand z s m))]
def isAsk : Cel P n → Bool | .base x => isSeed x | _ => false
theorem calls_up {β : Type} {p : Prog (Bundle P) (Bundle.Ans P) β} {m} (h : Law.Calls isSeed p m) : Law.Calls (isAsk (n := n)) (p.via up) m := by
  have := calls_via (k := 1) h (r := up (n := n)) (c' := isAsk) fun x => ⟨by simp [isAsk], fun _ => trivial⟩
  rwa [one_mul] at this
theorem calls_counted (x : Call P) (z : State P × ℕ) : Law.Calls (isAsk (n := n)) (counted x z) 1 := by
  rcases counted_cases (n := n) x z with ⟨e, -⟩ | ⟨s, j, k, c, h, rfl, -, -, e⟩ <;> rw [e]
  · exact Law.calls_map.2 (calls_up (calls_staged x z.1))
  · exact Law.calls_map.2 fun r _ => calls_ite (calls_le (m := 0) (calls_up (calls_pieces z.1 s k _))
      (fun o => ⟨le_rfl, fun m v _ => ⟨le_rfl, fun _ => trivial⟩⟩) zero_le_one) fun _ _ => trivial
theorem forwards_counted : Forwards isG (· matches .base _) (counted (P := P) (n := n)) := by
  rintro (x | _ | _ | _) z hx <;> try cases hx
  show (∃ r, plainly (.G x) z = _) ∨ ∃ y m, _ ∧ plainly (.G x) z = _
  rcases x with ⟨s, j, r⟩ | ⟨s, m⟩ | m <;> simp only [plainly, staged, host, answer]
  · cases z.1.com (s, j, r)
    exacts [.inr ⟨.base (.site (s, j)), fun y => (y.1 r, y.2 (y.1 r)), rfl, rfl⟩, .inl ⟨_, rfl⟩]
  · cases z.1.toss (s, m)
    exacts [.inr ⟨.base (.toss s m), id, rfl, rfl⟩, .inl ⟨_, rfl⟩]
  · cases z.1.crs m
    exacts [.inr ⟨.base (.crs m), id, rfl, rfl⟩, .inl ⟨_, rfl⟩]

/-! ## The route to the box -/
abbrev Any (_ : Fin n) (_ : Unit) : Prop := True
abbrev BoxCall (P : Plan) (n : ℕ) := Keyed.Call (H := Fin n) (X := Unit) P.M Any
abbrev BoxReply : BoxCall P n → Type := Keyed.Call.Reply (fun _ => P.U) _
abbrev BoxCell (P : Plan) (n : ℕ) := Keyed.Cell P.M (Fin n) Unit
abbrev BoxAns : BoxCell P n → Type := Keyed.Cell.Ans fun _ => P.U
def toBox : (z : Cel P n) → Prog (BoxCall P n ⊕ Bundle P) (Two BoxReply (Bundle.Ans P)) z.Ans
  | .base (.crs m) => call (R := Two BoxReply (Bundle.Ans P)) (.inl (.ask m ()))
  | .base (.site a) => call (R := Two BoxReply (Bundle.Ans P)) (.inr (.site a))
  | .base (.toss s m) => call (R := Two BoxReply (Bundle.Ans P)) (.inr (.toss s m))
  | .name h => call (R := Two BoxReply (Bundle.Ans P)) (.inl (.show h))
  | .own h => call (R := Two BoxReply (Bundle.Ans P)) (.inl (.eval h () trivial))
def routed (P : Plan) (n : ℕ) := layer (Bundle.law P) (State.init P, 0) (counted (n := n)) (fun _ => True) toBox
theorem bounds_routed {B : Caller (Call.Ans P)} {v : Gains} {t : ℕ} (b : v.Bounds isG B) (c : Sends isG B n) (le : n ≤ t) :
    (v.under (max · 1) t).Bounds (· matches .ask ..) ((routed P n).run B) := by
  refine bounds_layer (cost := fun x => (!isG x).toNat) (k := isAsk) forwards_counted ?_ (fun x s hx => ?_) ?_ ?_ b
  · rintro ((a | ⟨s, m⟩ | m) | _ | _) hz <;> try cases hz
    exacts [⟨.inr (.site a), id, by simp, rfl⟩, ⟨.inr (.toss s m), id, by simp, rfl⟩, ⟨.inl (.ask m ()), id, by simp, rfl⟩]
  · simpa [hx] using calls_counted (n := n) x s
  · rintro ((_ | _ | _) | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · have all (p : Prog (Call P) (Call.Ans P) Bool) : ∀ m, Law.Calls (!isG ·) p m → Sess.Costs (fun x => (!isG x).toNat) p m := by
      induction p with
      | ret => exact fun _ _ => trivial
      | draw q f ih => exact fun m h b hb => ih b m (h b hb)
      | ask x f ih => exact fun m h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
    exact all _ _ (Law.calls_mono (c ()) le)
end Glaze.Game.Quantum.Tossing.Seeding
