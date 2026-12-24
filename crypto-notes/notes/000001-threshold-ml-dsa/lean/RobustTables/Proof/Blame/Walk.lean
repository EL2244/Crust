import RobustTables.Proof.Blame.Rules

/-! # Blame with accounts as messages: all steps of the coordinator run alike -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Walking
set_option maxRecDepth 8000
attribute [local irreducible] Twin Twins
variable {σ τ α : Type} (H : Pair' (Two (fun _ : Bytes => Out) (Order.Reply (X := X))) σ τ) (T : Option (Listing p) → ℕ → σ → τ → Prop)
/-- What the walk takes from the claims on orders. -/
structure Known : Prop where
  weaken : ∀ {l l' k k' s t}, T l k s t → k' ≤ k → (∀ x ∈ l', x ∈ l) → T l' k' s t
  plain : ∀ x l k, Easy x → Twin H (T l k) (call x) fun _ => T l k
  list : ∀ k (l : Listing p), #l.signers = p.T → Twin H (T none k) (order (.round l.signers (.list l))) fun a s t =>
    T none k s t ∧ ((∀ j ∈ l.signers, a j ≠ none) → T (some l) (k + 1) s t)
  step : ∀ k l S n toss D more, #S = p.T → Twin H (T l k) (order (.round S (.step n toss D more))) fun _ => T l (k + 1)
  account : ∀ S c l k, (∀ j, Placed l (c j)) → Twin H (T l k) (order (.account S c)) fun _ => T l k
  apart : ∀ d ψ i j l k, i ≠ j → ψ i j ≠ ψ j i → Twin H (T l (k + (trail d.view).length)) (apart d ψ i j).run fun _ => T l k
variable {H T} (h : Known H T) {l : Option (Listing p)} {k : ℕ}
/-- The code keeps the relation. -/
abbrev Same (H : Pair' (Two (fun _ : Bytes => Out) (Order.Reply (X := X))) σ τ) (T : Option (Listing p) → ℕ → σ → τ → Prop) (l : Option (Listing p)) (k : ℕ)
    (c : X.Office α) : Prop := Twin H (T l k) c fun _ => T l k
/-- The same for code that may end with an event. -/
abbrev Works (H : Pair' (Two (fun _ : Bytes => Out) (Order.Reply (X := X))) σ τ) (T : Option (Listing p) → ℕ → σ → τ → Prop) (l : Option (Listing p)) (k : ℕ)
    (c : X.Work α) : Prop := Twins H (T l k) c (fun _ => T l k) (T none 0)
theorem done' {a : α} : Same H T l k (pure a) := .pure fun _ _ => id
theorem fine {a : α} : Works H T l k (pure a) := .pure fun _ _ => id
theorem first {β : Type} {c : X.Office α} {f : α → X.Work β} {K E} (a : Same H T l k c) (b : ∀ x, Twins H (T l k) (f x) K E) :
    Twins H (T l k) (Firm.does c >>= f) K E := (twins_does a).bind b
include h
theorem base {s t} (i : T l k s t) : T none 0 s t := h.weaken i (Nat.zero_le _) nofun
theorem ord {x : X.Order} (e : Easy (.inr x) := by trivial) : Same H T l k (order x) := h.plain _ l k e
theorem hashes (z : Bytes) : Same H T l k (hashed z) := h.plain (.inl z) l k trivial
theorem ords {x : X.Order} (e : Easy (.inr x) := by trivial) : Works H T l k (orders x) := twins_orders (ord h e)
theorem raises (e : Event p) : Works H T l k (raise e) := twins_raise' e fun _ _ => base h
theorem rounded {S} {r : X.Round} (e : Easy (.inr (.round S r)) := by trivial) : Works H T l k (round S r) := twins_round' (ord h e) fun _ _ => base h
theorem accounted {S c} (e : ∀ j, Placed l (c j)) : Works H T l k (accounts S c) := twins_accounts (h.account S c l k e) fun _ _ => base h

/-! ## A batch -/
theorem examines (S K s a slot c y) : Works H T l k (examine S K s a slot c y) := by
  have acc (c : p.Party → X.Fore) : Works H T l k (accounts S fun j => .inl (c j)) := accounted h fun _ => trivial
  unfold examine
  refine (ords h).bind fun w => ?_
  dsimp only
  split
  all_goals
    first | refine (acc _).bind fun _ => ?_ | skip
    refine (raises h _).bind fun _ => .ite (fun _ => ?_) fun _ => fine
    refine (rounded h).bind fun _ => ?_
    exact .ite (fun _ => (acc _).bind fun _ => raises h _) fun _ => raises h _
theorem settles (b K) : Works H T l k (settle b K) := (ords h).bind fun r => by
  cases r; exacts [fine, .throw fun _ _ => base h]
theorem roots (A b K j o) : Same H T l k (rootOf A b K j o) := by
  unfold rootOf
  refine Twin.bind (.mapM fun a _ => .ite (fun _ => Twin.bind ?_ fun _ => ord h) fun _ => ord h) fun _ => ord h
  unfold remake
  exact (ord h).bind fun _ => Twin.bind (.each fun _ => .ite (fun _ => ord h) fun _ => done') fun _ => done'
theorem prepares (A b size) : Works H T l k (prepare A b size) := by
  unfold prepare
  exact (ords h).bind fun _ => (settles h _ _).bind fun _ => (rounded h).bind fun _ => (ords h).bind fun _ => (twins_does (.sample _)).bind fun K =>
    (settles h _ _).bind fun _ => (rounded h).bind fun o => (twins_does (.sample _)).bind fun _ => (rounded h).bind fun _ =>
    (Twins.forM fun _ _ => examines h ..).bind fun _ => (twins_does (.each fun _ => roots h ..)).bind fun _ => (raises h _).bind fun _ =>
    .mapM fun _ _ => (ords h).bind fun _ => fine

/-! ## Disputes and (Z1) -/
theorem disputes {W : X.Walk} (w : Firm.Within W.view) (r : Regular W.view) :
    Twins H (T (some W.view.list) (W.view.steps.length + 1)) (dispute W) (fun _ => T none 0) (T none 0) := by
  have acc (k S) (dl : p.Party → X.Opens) (ψ : p.Party → p.Party → X.Both) (d : X.Dispute) (e : d.view = W.view) :
      Twins H (T (some W.view.list) k) (accounts S fun j => .inr (.row d (dl j) (ψ j))) (fun _ => T none 0) (T none 0) :=
    (accounted h (c := fun j => .inr (.row d (dl j) (ψ j))) (l := some W.view.list) fun _ => ⟨by rw [e], e ▸ w, e ▸ r⟩).mono (fun _ _ => id) (fun _ _ _ => base h) fun _ _ => id
  unfold dispute
  refine (rounded h).bind fun ψ => ?_
  dsimp only
  split
  next c =>
    obtain ⟨m, ne⟩ := c.choose_spec
    let d : X.Dispute := ⟨W.view, W.chals, W.height, fun j => below W.height (W.opens j)⟩
    have a : Twins H (T (some W.view.list) (W.view.steps.length + 1)) (Blame.apart d ψ c.choose.1 c.choose.2) (fun _ => T (some W.view.list) 0) (T none 0) :=
      (Twins.of_run (h.apart d ψ _ _ _ 0 (mem_offDiag.1 m).2.2 ne)).mono (fun _ _ i => h.weaken i (by simp [trail, d]) fun _ => id) (fun _ _ _ => id) fun _ _ => base h
    have := a.bind (K := fun _ => T none 0) (f := fun y => do
      let t := sketch d (← orders (.late (.weights d))) y.2 (y.1.getD 0)
      raise { named := (if ψ c.choose.1 c.choose.2 = t then ∅ else {c.choose.1}) ∪ if ψ c.choose.2 c.choose.1 = t then ∅ else {c.choose.2} }
      accounts W.view.list.signers fun j => .inr (.row d (d.dl j) (ψ j))) fun _ => (ords h).bind fun _ => (raises h _).bind fun _ => acc _ _ _ _ d rfl
    simp only [Blame.apart, LawfulMonad.bind_assoc, LawfulMonad.pure_bind] at this
    exact this
  next => exact acc _ _ _ _ _ rfl
/-- A dispute, and then code that ends the list. -/
theorem disputed {v : View p} (w : Firm.Within v) (r : Regular v) {W : X.Walk} (q : W.view = v) {f : Unit → X.Work α} {K}
    (a : ∀ x, Twins H (T none 0) (f x) K (T none 0)) : Twins H (T (some v.list) (v.steps.length + 1)) (dispute W >>= f) K (T none 0) := by
  subst q; exact (disputes h w r).bind a
theorem lanes {v : View p} {i : Fin 16} (hi : i.val < v.list.positions.length) (c key S t) : Same H T (some v.list) k (laneTest v i c key S t) := by
  unfold laneTest
  refine Twin.bind (.sample _) fun _ => (ord h).bind fun _ => (ord h).bind fun _ => ?_
  dsimp only
  split
  · exact Twin.bind done' fun _ => done'
  · refine Twin.bind (twin_verdicts (h.account _ _ _ _ fun _ => ?_)) fun _ => done'
    exact ⟨rfl, hi⟩
theorem rescues {v : View p} {i : Fin 16} (hi : i.val < v.list.positions.length) (c key Z) : Same H T (some v.list) k (rescue v i c key Z) := by
  unfold rescue
  refine (lanes h hi _ _ _ _).bind fun e => .ite (fun _ => done') fun _ => (ord h).bind fun _ => ?_
  refine .ite (fun _ => ?_) fun _ => ?_
  · refine Twin.bind done' fun _ => ?_
    exact done'
  · refine (lanes h hi _ _ _ _).bind fun _ => ?_
    exact done'

/-! ## A list -/
theorem digests (pk : PK) (m : Bytes) : Same H T l k (digest hashed pk m) := by
  unfold digest; exact (hashes h _).bind fun _ => (hashes h _).bind fun _ => done'
theorem accepted (pk : PK) (m : Bytes) (s : Sig) : Same H T l k (accepts hashed 55 pk m s) := by
  unfold accepts verify recompute
  exact Twin.bind (Twin.bind (Twin.bind (digests h ..) fun _ => (hashes h _).bind fun _ => done') fun _ => (hashes h _).bind fun _ => done') fun _ => done'
variable (pk : Public) (e : Name → Vec 5 Fq)
theorem candidate (x toss i) : Same H T l k (candidates pk x toss i) :=
  (ord h).bind fun _ => (digests h ..).bind fun _ => Twin.bind (.each fun _ => by
    unfold challengeOf; exact (hashes h _).bind fun _ => (hashes h _).bind fun _ => done') fun _ => done'
theorem assembles (v i z) : Same H T l k (assembled pk e v i z) := (candidate h ..).bind fun _ => done'
theorem meets (v i key t) : Same H T l k (met v i key t) := Twin.bind (.each fun _ => ord h) fun _ => done'
/-- After the bodies of a request the view is the same. -/
def Left (T : Option (Listing p) → ℕ → σ → τ → Prop) (v : View p) : X.Walk ⊕ Ending p → σ → τ → Prop
  | .inl W, s, t => W.view = v ∧ T (some v.list) (v.steps.length + 1) s t
  | .inr _, s, t => T none 0 s t
theorem releases (m) (ns : List ℕ) {v : View p} (w : Firm.Within v) (r : Regular v) (hn : ∀ n ∈ ns, n < v.list.positions.length) (W : X.Walk) (q : W.view = v) :
    Twins H (T (some v.list) (v.steps.length + 1)) (release pk e m ns W) (Left T v) (T none 0) := by
  induction ns generalizing W with
  | nil => exact .pure fun _ _ i => ⟨q, i⟩
  | cons n rest ih =>
    subst q
    have hi : (Fin.ofNat 16 n).val < W.view.list.positions.length := (Nat.mod_le n 16).trans_lt (hn n (by simp))
    unfold release
    refine first (.each fun _ => ?_) fun _ => first (meets h ..) fun _ => first (meets h ..) fun _ => ?_
    · exact ord h
    refine .ite (fun _ => ih (fun n hn' => hn n (by simp [hn'])) _ rfl) fun _ => .ite (fun _ => ?_) fun _ => ?_
    · refine first (.each fun _ => ?_) fun _ => first (assembles h ..) fun _ => first (accepted h ..) fun _ =>
        .ite (fun _ => first ?_ fun _ => .pure fun _ _ => base h) fun _ => first (rescues h hi ..) fun y => ?_
      · exact ord h
      · exact ord h
      rcases y with _ | ⟨_, _⟩
      · exact .pure fun _ _ => base h
      · exact (twins_does (assembles h ..)).bind fun _ => .pure fun _ _ => base h
    · refine disputed h w r ?_ fun _ => Twins.bind (raises h _) fun _ => ?_
      exacts [rfl, .pure fun _ _ => id]
omit h in
theorem regular_more {v : View p} (r : Regular v) {D : List Fp} (d : D.length + done v = (v.steps.map (·.2)).sum) (toss) {n : ℕ}
    (s : (v.steps.map (·.2)).sum + n ≤ 16) : Regular ⟨v.list, toss, v.steps ++ [(D, n)]⟩ := by
  refine ⟨fun a => ?_, by simpa using s⟩
  by_cases c : a ≤ v.steps.length
  · have := r.1 a
    simp only [upTo, done, List.take_append_of_le_length c] at this ⊢
    exact this
  · have := r.1 v.steps.length
    simp only [upTo, done, List.take_length] at this d ⊢
    rw [List.take_of_length_le (by simp; omega), List.dropLast_concat, List.flatMap_append, List.length_append, this, ← d]
    simp [add_comm]
theorem requests (toss) (plan : List ℕ) (D : List Fp) (W : X.Walk) (card : #W.view.list.signers = p.T) (short : W.view.list.positions.length ≤ 16) (r : Regular W.view)
    (d : D.length + done W.view = (W.view.steps.map (·.2)).sum) (room : (W.view.steps.map (·.2)).sum + plan.sum ≤ W.view.list.positions.length) :
    Twins H (T (some W.view.list) (W.view.steps.length + 1)) (Firm.rounds pk e toss plan D W) (fun _ => T none 0) (T none 0) := by
  induction plan generalizing D W with
  | nil => exact .pure fun _ _ => base h
  | cons more plan ih =>
    rw [List.sum_cons] at room
    unfold Firm.rounds
    refine (twins_does (.mapM fun _ _ => .map (candidate h ..))).bind fun picks => ?_
    dsimp only
    split
    · exact (disputes h ⟨by omega, short⟩ r).bind fun _ => .pure fun _ _ => id
    · let v : View p := ⟨W.view.list, toss, W.view.steps ++ [(D, more)]⟩
      have sum : (v.steps.map (·.2)).sum = (W.view.steps.map (·.2)).sum + more := by simp [v]
      have dv : done v = (W.view.steps.map (·.2)).sum := by simp only [done, v, List.dropLast_concat]
      have rv : Regular v := regular_more r d toss (by omega)
      have wv : Firm.Within v := ⟨by rw [sum]; show _ ≤ W.view.list.positions.length; omega, short⟩
      have len : W.view.steps.length + 1 + 1 = v.steps.length + 1 := by simp [v]
      refine (twins_round' (h.step _ _ _ _ _ _ _ card) fun _ _ => base h).bind fun m => ?_
      rw [len]
      split
      all_goals
        refine Twins.bind (by first | exact twins_does (meets h ..) | exact fine) fun fit => .ite (fun _ => ?_) fun _ => ?_
        · refine Twins.bind (releases h pk e m _ wv rv (fun n hn => ?_) _ rfl) fun y => ?_
          · have := (List.mem_range'_1.1 hn).2
            have s : sent v ≤ done v := by
              simp only [sent, done]
              exact ((List.dropLast_prefix _).map _).sublist.sum_le_sum fun _ _ => Nat.zero_le _
            show n < W.view.list.positions.length
            change n < sent v + (done v - sent v) at this
            omega
          · cases y with
            | inl W' =>
              refine .given fun (q : W'.view = v) => ?_
              have := ih ((List.range' W.chals.length more).map fun i => (∑ j ∈ W.view.list.signers, (Label.step v).gather j fun _ => (m j).1.1 : Terms X.R).2.1 (.ofNat 16 i))
                W' (q ▸ card) (q ▸ short) (q ▸ rv) (by rw [q, sum, dv]; simp [add_comm]) (by rw [q, sum]; show _ ≤ W.view.list.positions.length; omega)
              rw [q] at this
              exact this
            | inr _ => exact .pure fun _ _ => id
        · refine disputed h wv rv ?_ fun _ => Twins.bind (raises h _) fun _ => ?_
          exacts [rfl, .pure fun _ _ => id]
theorem serves (x : Listing p) (plan : List ℕ) (card : #x.signers = p.T) (short : x.positions.length ≤ 16) (sum : plan.sum = x.positions.length) :
    Same H T none 0 (serve pk e x plan) := by
  have r : Regular ({ list := x } : View p) := ⟨fun n => by simp [upTo, done], by simp⟩
  unfold serve
  refine Twin.bind (Twins.run ?_) fun _ => (ord h).bind fun _ => done'
  refine (twins_round (K := T (some x) 1) (h.list 0 x card) (fun _ _ _ i => i.1) fun _ _ _ a i => i.2 a).bind fun m => ?_
  refine .ite (fun _ => ?_) fun _ => ?_
  · exact requests h pk e _ _ _ { view := { list := x }, opens := fun j => (m j, 0) } card short r (by simp [done]) (by simp [sum])
  · exact (disputes h (W := { view := { list := x }, opens := fun j => (m j, 0) }) ⟨by simp, short⟩ r).bind fun _ => .pure fun _ _ => id
theorem sessions (Q : ℕ) (next : Books p → Turn p) (n : ℕ) (B : Books p) : Same H T none 0 (session pk Q next n B) := by
  induction n generalizing B with
  | zero => exact done'
  | succ n ih =>
    unfold session
    dsimp only
    split
    next a =>
      revert a
      cases next B with
      | batch b size => exact fun _ => Twin.bind (.map (prepares h ..).run) fun _ => ih _
      | list x plan => exact fun a => Twin.bind (.map (serves h pk _ x plan a.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.1)) fun _ => ih _
      | rest => exact fun a => a.elim
    next => exact Twin.bind done' fun _ => ih _
end Walking

theorem walk_of (plain : Plain) (requests : Requests) (account : Account) (apart : Apart) (recorded : Recorded) : Walk := by
  intro p X Y C C' Q ε key g fine ok Z b k next n B
  have stays (x) (u : Sim Y C) (r u') (s : Step C' Q key g x u r u') : u.Bad → u'.Bad := (recorded p X Y C C' Q ε key g fine ok x u r u' s).2.1
  have req := requests p X Y C C' Q ε key g fine ok Z b
  exact Walking.sessions (H := orderPair b stays) (T := Tied C' key g Z b) ⟨Tied.weaken, plain p X Y C C' Q ε key g fine ok Z b, fun k => (req k).1, fun k => (req k).2,
    account p X Y C C' Q ε key g fine ok Z b, apart p X Y C C' Q ε key g fine ok Z b⟩ k Q next n B

end RobustTables.Blame
