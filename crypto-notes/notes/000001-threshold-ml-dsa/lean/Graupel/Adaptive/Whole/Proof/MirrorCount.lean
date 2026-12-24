import Graupel.Adaptive.Whole.Proof.Plan
import Graupel.Proof.Top.KeyChain
import Graupel.Proof.Top.NumCostsPrf
import Graupel.Proof.Top.OutMu
/-! # Graupel under adaptive corruption: the calls below the layer front -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Whole (sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each costs_via
  costs_drawn)
variable {E : Evaluator} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Tools -/
theorem costs_forM {w : Q → ℕ} {n : ℕ} {f : β → Prog Q R Unit} (h : ∀ b, Whole.Costs w (f b) n) : ∀ l : List β, Whole.Costs w (l.forM f) (l.length * n)
  | [] => trivial
  | b :: l => costs_le (p := f b) (h b) (fun _ => costs_forM h l) (by simp only [List.length_cons, Nat.succ_mul]; omega)
theorem calls_aside (ν : (e : Empty) → PMF (Nothing e)) {c : Q → Bool} {p : Prog (Q ⊕ Empty) (Two R Nothing) α} {n : ℕ}
    (h : Law.Calls (onBelow c) p n) : Law.Calls c (aside ν p) n := by
  suffices k : ∀ T, Law.Calls c (p.serve (keeps ν) T) n from Law.calls_map.2 (k _)
  induction p generalizing n with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun T b hb => ih b (h b hb) T
  | ask y k ih =>
    intro T
    rcases y with x | e
    exacts [⟨h.1, fun r => ih r (h.2 r) T⟩, e.elim]
/-- A host that forwards oracle calls at the price k, and pays for the other calls from a potential. -/
theorem calls_paid {o : Q → Bool} {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (Inv : σ → Prop) (Φ : σ → ℕ → ℕ) (k : ℕ)
    (ora : ∀ x s, o x → Law.Calls c (h x s) k ∧ Leaves (·.2 = s) (h x s))
    (msg : ∀ x s m, ¬ o x → Inv s → ∃ n ≤ Φ s (m + 1), Law.Calls c (h x s) n ∧
      Leaves (fun y => Inv y.2 ∧ n + Φ y.2 m ≤ Φ s (m + 1)) (h x s))
    {p : Prog Q R α} {q m : ℕ} (hq : Law.Calls o p q) (hm : Law.Calls (!o ·) p m) (s : σ) (hs : Inv s) :
    Law.Calls c (p.serve h s) (k * q + Φ s m) := by
  have more {γ : Type} {u : Prog Q' R' γ} {P : γ → Prop} {P' : γ → ℕ → Prop} {a b : ℕ} (h : Law.Calls c u a) (l : Leaves P u)
      (le : ∀ y, P y → a ≤ b ∧ ∀ j, b - a ≤ j → P' y j) (any : a ≤ b) : Law.Spends c u b P' := by
    have := (spends_of h l).add (b - a)
    rw [Nat.add_sub_cancel' any] at this
    exact this.imp fun y j ⟨i, u, e⟩ => (le y u).2 j (by omega)
  induction p generalizing q m s with
  | ret a => trivial
  | draw d f ih => exact fun b hb => ih b (hq b hb) (hm b hb) s hs
  | ask x f ih =>
    refine Law.calls_bind.2 ?_
    obtain ⟨q1, q2⟩ := hq; obtain ⟨m1, m2⟩ := hm
    by_cases hx : o x
    · simp only [hx, Bool.toNat_true, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at q1 q2 m2
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' q1
      have l : k ≤ k * (q + 1) + Φ s m := by rw [Nat.mul_succ]; omega
      exact more (ora x s hx).1 (ora x s hx).2 (fun y e => ⟨l, fun j u => Law.calls_mono (ih y.1 (q2 _) (m2 _) y.2 (e ▸ hs)) (by
        rw [Nat.mul_succ] at u; rw [e, Nat.add_sub_cancel]; omega)⟩) l
    · simp only [hx, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.sub_zero] at q2 m1 m2
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m1
      obtain ⟨n, any, a, b⟩ := msg x s m hx hs
      exact more a b (fun y e => ⟨by omega, fun j u => Law.calls_mono (ih y.1 (q2 _) (m2 _) y.2 e.1) (by
        rw [Nat.add_sub_cancel]; omega)⟩) (by omega)
theorem costs_next {w : Q → ℕ} {n k : ℕ} {p : Prog Q R α} {f : α → Prog Q R β} (h : Whole.Costs w p n) (l : n ≤ k)
    (h' : ∀ a, Whole.Costs w (f a) (k - n)) : Whole.Costs w (p >>= f) k := (costs_add h h').mono (by omega)

/-! ## The steps of the layer -/
/-- An oracle call below weighs d, and another request weighs g. -/
def wideRate (d g : ℕ) : Wide.Call E ⊕ Empty → ℕ := sided (fun x => if x.isOra then d else g) 0
abbrev Priced (d g : ℕ) (p : Lower E α) (n : ℕ) : Prop := Whole.Costs (wideRate d g) p n
variable {d g : ℕ}
theorem priced_wide (x : Wide.Call E) (h : x.isOra = false := by rfl) : Priced d g (wide x) g :=
  costs_call _ (by simp only [wideRate, sided, Sum.elim_inl, h]; rfl)
theorem priced_along {γ : Type} {L : ByAttempt β} {f : Attempt → β → Lower E (Option γ)} (h : ∀ a v, Priced d g (f a v) g) :
    Priced d g (along L f) (56 * g) := costs_each fun _ => costs_elim trivial (h _)
theorem priced_tidy (W : Wide.Content E) : Priced d g (tidy W) (7224 * g) := by
  have a : W.I.sort.length ≤ 56 := by simpa using card_le_univ W.I
  have b : W.t.signers.sort.length ≤ 128 := by simpa using card_le_univ W.t.signers
  refine costs_le (costs_forM (fun _ => priced_wide _) _) (fun _ => costs_forM (n := 128 * g) (fun _ =>
    (costs_forM (fun _ => priced_wide _) _).mono (Nat.mul_le_mul_right _ b)) _) ?_
  have := Nat.mul_le_mul_right g a; have := Nat.mul_le_mul_right (128 * g) a
  omega
theorem priced_thin (P : Wide.Setting E) (s : State E) (u : Notes E) (r x string) : Priced d g (thin P s u r x string) (7226 * g) := by
  unfold thin; dsimp only
  repeat' first
    | exact trivial
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | with_reducible refine costs_elim ?_ fun _ => ?_
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact priced_wide _ | exact costs_map (priced_wide _) | exact priced_tidy _
         | exact priced_along fun _ _ => priced_wide _
       · omega
       try intro _)
    | split
/-- A step keeps the inputs, and adds at most 56 attempts and one view. -/
def Grows (u u' : Notes E) : Prop := u'.past = u.past ∧ u'.tries.length ≤ u.tries.length + 56 ∧ u'.views.length ≤ u.views.length + 1
theorem grows_thin (P : Wide.Setting E) (s : State E) (u : Notes E) (r x string) :
    Leaves (fun y => y.2.1.secrets = s.secrets ∧ Grows u y.2.2) (thin P s u r x string) := by
  have same : s.secrets = s.secrets ∧ Grows u u := ⟨rfl, rfl, Nat.le_add_right .., Nat.le_add_right ..⟩
  have ite {b : Prop} [Decidable b] {p p' : Lower E (Output × State E × Notes E)} {P} (h : Leaves P p) (h' : Leaves P p') :
      Leaves P (if b then p else p') := by split_ifs <;> assumption
  have elim {b : Option (Wide.Fixed E)} {p : Lower E (Output × State E × Notes E)} {f P} (h : Leaves P p) (h' : ∀ B, Leaves P (f B)) :
      Leaves P (b.elim p f) := by cases b; exacts [h, h' _]
  unfold thin; dsimp only
  repeat' first
    | exact same
    | exact ⟨rfl, rfl, by simp [Nat.add_comm], by simp⟩
    | with_reducible refine ite ?_ ?_
    | with_reducible refine elim ?_ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | exact leaves_map _ fun _ => same
    | exact leaves_map _ fun y => by cases y <;> exact same
    | split
theorem rated_step' (s : State E) (r x) : Rated d d (step s r x) (16384 * d) := by
  unfold step; dsimp only
  repeat' first
    | exact trivial
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible apply costs_drawn; intro _)
    | (with_reducible first | apply rated_next | apply costs_then
       · first
         | exact rated_oracle _ | exact rated_hash _ | exact rated_digest .. | exact rated_coins ..
         | exact rated_openAll _ (fun _ _ => rated_oracle _) _ _
         | exact costs_mapM fun _ => rated_hash _
         | exact rated_forEach fun _ _ => rated_commitW ..
         | exact rated_gated ..
         | exact rated_forEach fun _ _ => rated_shareValue ..
         | exact rated_forEach fun _ _ => rated_shareResponse ..
         | exact rated_streams ..
         | exact rated_forEach fun _ _ => costs_add (rated_openAll _ (fun _ _ => rated_oracle _) ..) fun y =>
             Option.rec trivial (fun _ => costs_map (rated_pick ..)) y
       · omega
       try intro _)
    | split
theorem rated_redo (s : State E) (r x string) : Rated d d (redo s r x string) (16384 * d) := by
  unfold redo; dsimp only; split
  · exact costs_ite (fun _ => rated_next (rated_hash _) (by omega) fun _ => rated_next (rated_coins ..) (by omega) fun _ =>
      rated_next (rated_oracle _) (by omega) fun _ => trivial) trivial
  · exact costs_map (rated_step' ..)
theorem rated_history (p : Secrets) : ∀ l, Rated (E := E) d d (history p l) (16384 * l.length * d)
  | [] => trivial
  | _ :: l => costs_le (rated_history p l) (fun _ => costs_map (rated_redo ..)) (by simp only [List.length_cons]; ring_nf; omega)
variable (F : Primitives E) (T N : ℕ)
theorem priced_falling (u : Notes E) (p : Secrets) : Priced d g (falling F u p)
    ((2 + (u.past p.id).length + 5 * u.tries.length + 7224 * u.views.length) * g + 16384 * (u.past p.id).length * d) := by
  refine costs_le (costs_map (priced_wide _)) (fun _ => costs_add (costs_forM (fun _ => priced_wide _) _) fun _ =>
    costs_add (costs_forM (fun _ => priced_wide _) _) fun _ => costs_add (costs_forM priced_tidy _) fun _ =>
    costs_add (costs_forM (fun _ => costs_forM (fun _ => priced_wide _) _) _) fun _ => costs_add (costs_map (priced_wide _)) fun _ =>
    costs_via (w := callRate d d) (fun x => ?_) (rated_history _ _)) (le_of_eq (by simp only [List.length_cons, List.length_nil]; ring))
  rcases x with z | x | ⟨j, x⟩
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]

/-! ## The potentials -/
/-- The inputs that are still to be run again, and the weight of one corruption. -/
def Notes.due (u : Notes E) (bad : Party → Prop) : ℕ := ∑ i, if bad i then 0 else (u.past i).length
def Notes.load (u : Notes E) : ℕ := ∑ i, (u.past i).length + 5 * u.tries.length + 7224 * u.views.length
def spare (bad : Party → Prop) : ℕ := #{j | ¬ bad j}
def potential (d g : ℕ) (bad : Party → Prop) (u : Notes E) (m : ℕ) : ℕ :=
  16384 * (m + u.due bad) * d + (7226 * m + spare bad * (u.load + 7505 * m)) * g
theorem potential_step {bad : Party → Prop} {u u' : Notes E} {m : ℕ} (a : u'.due bad ≤ u.due bad + 1) (c : u'.load ≤ u.load + 7505) :
    7226 * g + potential d g bad u' m ≤ potential d g bad u (m + 1) := by
  have x : 16384 * (m + u'.due bad) * d ≤ 16384 * (m + 1 + u.due bad) * d := Nat.mul_le_mul_right _ (by omega)
  have y : spare bad * (u'.load + 7505 * m) ≤ spare bad * (u.load + 7505 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
  have z := Nat.mul_le_mul_right g (show 7226 + (7226 * m + spare bad * (u'.load + 7505 * m)) ≤
    7226 * (m + 1) + spare bad * (u.load + 7505 * (m + 1)) by omega)
  unfold potential; rw [Nat.add_mul 7226] at z; omega
theorem potential_fall {bad : Party → Prop} {u : Notes E} {m : ℕ} {i : Party} (h : ¬ bad i) :
    (2 + (u.past i).length + 5 * u.tries.length + 7224 * u.views.length) * g + 16384 * (u.past i).length * d +
      potential d g (fun j => j = i ∨ bad j) u m ≤ potential d g bad u (m + 1) := by
  have a : (u.past i).length + u.due (fun j => j = i ∨ bad j) ≤ u.due bad := by
    unfold Notes.due
    rw [show (u.past i).length = ∑ j : Party, if j = i then (u.past j).length else 0 by simp, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases e : j = i
    · subst e; simp [h]
    · simp [e]
  have b : spare (fun j => j = i ∨ bad j) + 1 ≤ spare bad :=
    card_lt_card ⟨fun j => by simp only [mem_filter, mem_univ, true_and, not_or]; exact And.right, fun s => by simpa using s (show i ∈ _ by simpa using h)⟩
  have c : (u.past i).length ≤ ∑ j, (u.past j).length := single_le_sum (f := fun j => (u.past j).length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have x := Nat.mul_le_mul_right d (show 16384 * (u.past i).length + 16384 * (m + u.due fun j => j = i ∨ bad j) ≤
    16384 * (m + 1 + u.due bad) by omega)
  have y := Nat.mul_le_mul b (show u.load + 7505 * m ≤ u.load + 7505 * (m + 1) by omega)
  have z := Nat.mul_le_mul_right g (show 2 + (u.past i).length + 5 * u.tries.length + 7224 * u.views.length +
      (7226 * m + spare (fun j => j = i ∨ bad j) * (u.load + 7505 * m)) ≤ 7226 * (m + 1) + spare bad * (u.load + 7505 * (m + 1)) by
    rw [Nat.add_mul, one_mul] at y; unfold Notes.load at y ⊢; omega)
  unfold potential
  rw [Nat.add_mul _ (7226 * m + _)] at z; rw [Nat.add_mul (16384 * _)] at x
  omega
theorem sum_past (f : Party → List α) (i : Party) (y : α) (c : Party → Prop) :
    (∑ j, if c j then 0 else (update f i (y :: f i) j).length) ≤ (∑ j, if c j then 0 else (f j).length) + 1 := by
  rw [show 1 = ∑ j : Party, if j = i then 1 else 0 by simp, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = i
  · subst e; split_ifs <;> simp_all
  · simp [e]
theorem potential_grows {bad : Party → Prop} {u u' : Notes E} {m : ℕ} {i y}
    (h : Grows { u with past := update u.past i (y :: u.past i) } u') : 7226 * g + potential d g bad u' m ≤ potential d g bad u (m + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have p := sum_past u.past i y fun _ => False
  simp only [if_false] at p
  refine potential_step ?_ ?_
  · unfold Notes.due; rw [h1]; exact sum_past ..
  · unfold Notes.load; rw [h1]; dsimp only at h2 h3 ⊢; omega
variable {F T N}
/-- Each state names its own party. -/
def Holding.Named (s : Holding F T N) : Prop := ∀ i, (s.state i).secrets.id = i
theorem priced_fronting (x : Move (Adaptive.scheme F T N)) (s : Holding F T N) (m : ℕ) (hx : ¬ x.isOracle) (hs : s.Named) :
    ∃ n ≤ potential d g s.log.Corrupt s.notes (m + 1), Priced d g (fronting F T N x s) n ∧ Leaves (fun y => y.2.Named ∧
      n + potential d g y.2.log.Corrupt y.2.notes m ≤ potential d g s.log.Corrupt s.notes (m + 1)) (fronting F T N x s) := by
  have stay : 7226 * g + potential d g s.log.Corrupt s.notes m ≤ potential d g s.log.Corrupt s.notes (m + 1) :=
    potential_step (by omega) (by omega)
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact (hx rfl).elim
  · refine ⟨7226 * g, by omega, costs_ite (fun _ => costs_map (costs_elim trivial fun _ => costs_drawn fun _ => priced_thin ..)) trivial, ?_⟩
    have c (o n) : (s.log.add (.step i run x o n)).Corrupt = s.log.Corrupt := funext fun j => by simp [Log.Corrupt, Log.add]
    have named (t : State E) (e : t.secrets = (s.state i).secrets) (j) : (update s.state i t j).secrets.id = j := by
      by_cases q : j = i
      · subst q; rw [update_self, e, hs]
      · rw [update_of_ne q, hs]
    unfold fronting; dsimp only; split_ifs
    · cases input (s.state i).secrets x with
      | none => exact ⟨named _ rfl, (congrArg (7226 * g + potential d g · s.notes m) (c ..)).trans_le stay⟩
      | some y => exact fun string => leaves_bind (grows_thin ..) fun r h =>
          ⟨named _ h.1, (congrArg (7226 * g + potential d g · r.2.2 m) (c ..)).trans_le (potential_grows h.2)⟩
    · exact ⟨hs, stay⟩
  · by_cases h : (Adaptive.model F T N).corruptible s.log i ∧ ¬ s.log.Corrupt i
    · have c : (s.log.add (.corrupt i)).Corrupt = fun j => j = i ∨ s.log.Corrupt j := funext fun j => by simp [Log.Corrupt, Log.add]
      have f := potential_fall (d := d) (g := g) (u := s.notes) (m := m) h.2
      have p := priced_falling (d := d) (g := g) F s.notes (s.state i).secrets
      rw [hs] at p
      refine ⟨_, Nat.le_of_add_right_le f, ?_, ?_⟩ <;> simp only [fronting, if_pos h]
      exacts [costs_map p, leaves_map _ fun _ => ⟨hs, (congrArg (_ + potential d g · s.notes m) c).trans_le f⟩]
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩ <;> simp only [fronting, if_neg h]
      exacts [trivial, ⟨hs, (Nat.add_le_add_right (Nat.zero_le _) _).trans stay⟩]
  · exact x.elim
theorem calls_front {A : Adaptive.Adversary F T N} {q M : ℕ} (b : Adaptive.Bounded F T N A q M) (c : Wide.Call E → Bool) (d g : ℕ)
    (mark : ∀ x, (c x).toNat = if x.isOra then d else g) (i) :
    Law.Calls c ((front F T N).run A i) (3 * d + (d * q + (16384 * M * d + (7226 * M + 128 * (7505 * M)) * g))) := by
  have le (y : Wide.Call E ⊕ Empty) : (onBelow c y).toNat ≤ wideRate d g y := by
    rcases y with x | e
    exacts [(mark x).le, e.elim]
  have one (z : Query) : Law.Calls (onBelow c) (wide (E := E) (.ora z)) d := calls_call _ (mark _).le
  refine calls_aside _ (Law.calls_bind.2 (Out.Mu.spends_more (k := 3 * d) (P := fun y : Given E × Holding F T N =>
    y.2.Named ∧ y.2.log.events = [] ∧ y.2.notes = ⟨fun _ _ => none, fun _ => [], [], []⟩)
    (calls_le (one _) (fun _ => calls_add (one _) fun _ => calls_add (m := 0) (one _) fun _ => trivial) (by omega))
    (fun _ _ _ => ⟨fun _ => rfl, rfl, rfl⟩) (Nat.le_add_right ..) fun y j h u => ?_))
  refine calls_le (m := 0) (calls_paid (h := fronting F T N) Holding.Named (fun s => potential d g s.log.Corrupt s.notes) d
    (fun x s hx => ?_) (fun x s m hx hs => (priced_fronting x s m hx hs).imp fun n e => ⟨e.1, e.2.1.calls le, e.2.2⟩)
    (b y.1).1 (b y.1).2 y.2 h.1) (fun _ => trivial) ?_
  · rcases x with z | _ | _ | _ <;> try cases hx
    exact ⟨Law.calls_map.2 (one z), leaves_map _ fun _ => rfl⟩
  · have w : spare y.2.log.Corrupt ≤ 128 := (card_le_univ _).trans (by simp)
    have := Nat.mul_le_mul_right g (Nat.add_le_add_left (Nat.mul_le_mul_right (7505 * M) w) (7226 * M))
    simp only [potential, h.2.2, Notes.due, Notes.load, List.length_nil, ite_self, sum_const_zero, add_zero, mul_zero, zero_add]
    omega
theorem fronted : Fronted := fun _ _ _ _ _ q M _ _ _ b =>
  ⟨fun i => Law.calls_mono (calls_front b _ 1 0 (fun x => by cases x.isOra <;> rfl) i) (by omega),
    fun i => Law.calls_mono (calls_front b _ 0 1 (fun x => by cases x.isOra <;> rfl) i) (by omega)⟩
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted : Hinted := fun E F T N A i => by
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((front F T N).run A i) := by
    refine Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) (fun f _ _ => ?_) i; exact few f
  have b (i) : Leaves Key.Hinted ((Wide.imitate F T N).run ((front F T N).run A) i) := by
    refine Key.leaves_run _ a (fun _ _ h => ?_) i; exact h
  refine Key.leaves_run (Sums.toSign E T) b (fun _ _ h => ?_) i; exact h
end Graupel.Falls
