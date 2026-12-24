import MoulinTables.Proof.Engine.Layer.Three.Book

/-! # The calls of the program, and those of the translator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame Layers
open MoulinCores.Run.Swap (lift)
open Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite leaves_via)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
variable {α β : Type} (N : ℕ) (W : Env V.Call (Outer.Ans V.O.Ans))

/-! ## Weights -/
section Weights
variable (ω : Cells L ⊕ (scheme L ν).Want → ℕ)
/-- The weight of a call above the world. -/
def back : Low L ⊕ (scheme L ν).Want → ℕ
  | .inl (.inl (.inl (.inl _))) => 0 | .inl (.inl (.inl (.inr z))) => ω (.inl (.inl (.inl z)))
  | .inl (.inl (.inr z)) => ω (.inl (.inl (.inr z))) | .inl (.inr z) => ω (.inl (.inr z)) | .inr z => ω (.inr z)
theorem lift_weight {Q Q' Z σ : Type} {A : Q → Type} {A' : Q' → Type} {Y : Z → Type} {b : (c : Q) → σ → Prog Q' A' (A c × σ)} {v : Q → ℕ} {w : Q' ⊕ Z → ℕ}
    (h : ∀ c s, (b c s).Spent (fun z => w (.inl z)) (v c)) (c s) : (lift (V := Y) b c s).Spent w (Sum.elim v (fun z => w (.inr z)) c) := by
  cases c
  exacts [Spend.via (fun _ => Spend.call le_rfl) (h ..), Spend.map (Spend.call le_rfl)]
theorem base_spent (w : L.Ask → ℕ) (κ c u) : (base L W κ c u).Spent w (Sum.elim (fun _ => 0) w c) := by
  refine Spend.map (Spend.serve (w := Sum.elim (fun _ => 0) w) ?_ (lift_weight (v := fun _ => 0) (fun _ _ => Spend.none _ (fun _ => rfl) 0) c _) _)
  rintro (x | z) s
  exacts [Spend.sample _ _, Spend.map (Spend.call le_rfl)]
theorem low_spent (κ) (c) (u) : (lift (low L W κ) c u : (scheme L ν).Code _).Spent ω (back L ν ω c) := by
  refine Spend.mono (lift_weight (w := ω) (lift_weight (w := fun z => ω (.inl z)) (lift_weight (w := fun z => ω (.inl (.inl z))) (base_spent L W _ κ))) c u) ?_
  rcases c with (((v | z) | z) | z) | z <;> exact le_rfl
/-- The hash, `Hash` and cells with a corrupt end weigh nothing, a wanted pad at most `a` and a draw at most `b`. -/
structure Light (a b : ℕ) : Prop where
  h : ∀ z, ω (.inl (.inl (.inr z))) = 0
  hash : ∀ z, ω (.inl (.inr (.hash z))) = 0
  cell : ∀ κ l j i, ¬ Hid C j i → ω (.inl (.inl (.inl (.pad κ l s(j, i))))) = 0
  own : ∀ l, ω (.inr (.inl l)) ≤ a
  draw : ∀ d, ω (.inr (.inr d)) ≤ b
def rest (j : p.Party) (a : ℕ) : ℕ := ∑ i : p.Party, if i = j then 0 else a
theorem rest_add (j : p.Party) (a : ℕ) : rest j a + a = p.N * a := by
  have : ∑ i : p.Party, (if i = j then a else 0) = a := by simp
  rw [rest, ← congrArg (_ + ·) this, ← sum_add_distrib, sum_congr rfl (g := fun _ => a) fun i _ => by split_ifs <;> simp]
  simp
variable {L ν ω} {a b : ℕ} (h : Light L ν ω a b)
theorem up_spent {v : Low L ⊕ (scheme L ν).Want → ℕ} {x : Frame.Code F L.Call L.Ans α} {m} (e : x.Spent (fun c => v (.inl c)) m) : (up L ν x).Spent v m :=
  Spend.via (fun _ => Spend.call le_rfl) e
theorem lift_spent {v : L.Call → ℕ} {x : V.Game α} {m} (e : x.Spent (fun c => v (.inl c)) m) : (L.lift x).Spent v m :=
  Spend.via (fun _ => Spend.call le_rfl) e
include h
theorem pads_spent (k j l) : (padsD L ν k j l).Spent (back L ν ω) (rest j a) := by
  refine spent_each fun i => ?_
  by_cases e : Hid C j i ∧ k.isSome
  · rw [dif_pos e, if_neg e.1.2.2]; exact Spend.call (h.own _)
  · rw [dif_neg e]
    refine Spend.mono (up_spent ?_) (Nat.zero_le _)
    cases k with
    | none => trivial
    | some r =>
      cases hr : (some r).getD (fun _ => none) i with
      | none => trivial
      | some κ => exact Spend.map (port_spent (Spend.call (h.cell κ l j i fun x => e ⟨x, rfl⟩).le))
theorem send_spent (m k j chals A y l) : (sendD L ν m k j chals A y l).Spent (back L ν ω) (rest j a) :=
  Spend.last (pads_spent h k j l) fun _ => Spend.zero (up_spent (covers_spent h.hash ..)) fun _ => trivial
theorem plain_spent (key) (x : F.Turn C C' L.Post) (hx : Plain x) (s) {m} (e : ∀ z, x = .engine (.inr z) → ω (.inl (.inl (.inl z))) ≤ m) :
    (up L ν (Frame.turn N L.ports key 0 x s)).Spent (back L ν ω) m := by
  have n {γ : Type} (y : V.Game γ) (m) : (L.lift y).Spent (fun q => back L ν ω (.inl (.inl (.inl q)))) m := lift_spent (Spend.none _ (fun _ => rfl) m)
  refine up_spent (turn_spent _ _ _ h.hash x hx s (fun _ _ _ => n ..) (fun _ _ => n ..) (fun _ _ => n ..) (fun _ _ _ => n ..) ?_)
  rintro (z | z) d
  exacts [n .., Spend.call (e z d)]
theorem host_spent {c : Move L → ℕ} (commit : ∀ j n e, b + rest j a ≤ c (.inr ⟨.commit j n, e⟩)) (late : ∀ x e (j : p.Party), rest j a ≤ c (.inr ⟨.late x, e⟩))
    (own : ∀ z e, ω (.inl (.inl (.inl z))) ≤ c (.inr ⟨.engine (.inr z), e⟩)) (key x s) : (hostD L ν N key x s).Spent (back L ν ω) (c x) := by
  obtain ⟨s, k⟩ := s
  rcases x with z | ⟨x, hx⟩
  · exact Spend.map (up_spent (Spend.call ((h.h z).trans_le (Nat.zero_le _))))
  cases x with
  | fix | read => exact hx.elim
  | draw j =>
    refine Spend.mono (Spend.zero (plain_spent N h key _ (by trivial) s fun _ d => by cases d) fun r => Spend.ite (Spend.map (up_spent ?_)) trivial) (Nat.zero_le _)
    exact Spend.each (a := 0) fun _ => port_spent (lift_spent (Spend.none _ (fun _ => rfl) 0))
  | commit j n => exact Spend.ite (Spend.bind (Spend.call (h.draw _)) (fun _ => Spend.map (send_spent h ..)) (commit j n hx)) trivial
  | late x =>
    refine Spend.ite (Spend.zero (up_spent (booking_spent _ h.h ..)) fun r => ?_) trivial
    dsimp only
    split
    exacts [Spend.mono (Spend.map (send_spent h ..)) (late x hx _), trivial]
  | engine z => exact Spend.map (plain_spent N h key _ (by trivial) s fun z d => by cases d; exact own z hx)
  | _ => exact Spend.map (plain_spent N h key _ (by trivial) s fun _ d => by cases d)
theorem whole_spent {c : Move L → ℕ} (commit : ∀ j n e, b + rest j a ≤ c (.inr ⟨.commit j n, e⟩)) (late : ∀ x e (j : p.Party), rest j a ≤ c (.inr ⟨.late x, e⟩))
    (own : ∀ z e, ω (.inl (.inl (.inl z))) ≤ c (.inr ⟨.engine (.inr z), e⟩)) {P : KeyShown → L.Player (Bytes × Sig)} {n} (hP : ∀ w, (P w).Spent c n) :
    (whole L ν N W P).Spent ω n := by
  refine Spend.zero (Spend.sample _ _) fun _ => Spend.zero (Spend.sample _ _) fun key => Spend.zero (Spend.sample _ _) fun w =>
    Spend.last (Spend.serve (fun x _ => ?_) (hP w) _) fun _ => ?_
  · exact Spend.map (Spend.serve (low_spent L ν W ω _) (host_spent N h commit late own key x _) _)
  · refine Spend.via (w := fun z => ω (.inl z)) (fun _ => Spend.call le_rfl) ?_
    exact last_spent (w := fun z => ω (.inl z)) key h.h ..
end Weights

theorem light_draws : Light L ν (fun c => ((scheme L ν).draws c).toNat) 0 1 := ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩
theorem rest_zero (j : p.Party) : rest j 0 = 0 := by simp [rest]
variable {L} {P : KeyShown → L.Player (Bytes × Sig)} {c : Tally} {q : ℕ}
theorem whole_table : (whole L ν N W P).Calls (scheme L ν).onTable 0 := by
  have n (z : L.Ask ⊕ Bytes) : ((scheme L ν).onTable (.inl (.inl z))).toNat = 0 := by simp [Scheme.onTable]
  exact Spend.calls (whole_spent N W (a := 0) (b := 0) (c := fun _ => 0) ⟨fun _ => n _, fun _ => by simp [Scheme.onTable], fun _ _ _ _ _ => n _,
    fun _ => le_rfl, fun _ => le_rfl⟩ (fun _ _ _ => by simp [rest_zero]) (fun _ _ _ => (rest_zero _).le) (fun _ _ => (n _).le)
    fun _ => Spend.none _ (fun _ => rfl) 0)
variable (hP : ∀ w, L.Calls (P w) c q)
include hP
theorem whole_cell : (whole L ν N W P).Calls (scheme L ν).onCell q := by
  have n {z : Cells L} (a : ∀ k l, (scheme L ν).cell k l ≠ z) (b : ∀ y, z ≠ .inl (.inl y) ∨ ∃ k l a, y = .pad k l a) :
      ((scheme L ν).onCell (.inl z)).toNat = 0 := by
    rw [Bool.toNat_eq_zero, Scheme.onCell, decide_eq_false_iff_not]
    rintro (⟨⟨k, l⟩, e⟩ | ⟨⟨x, (l | l | l), j⟩, e⟩ | ⟨s, e⟩)
    · exact a k l e
    · rcases b _ with d | ⟨_, _, _, d⟩; exacts [d e.symm, by cases d]
    · exact j.elim
    · exact j.elim
    · rcases b _ with d | ⟨_, _, _, d⟩; exacts [d e.symm, by cases d]
  refine Spend.calls (whole_spent N W (a := 0) (b := 0) ⟨fun _ => n (fun _ _ e => by cases e) fun _ => .inl (fun e => by cases e),
    fun _ => n (fun _ _ e => by cases e) fun _ => .inl (fun e => by cases e), fun κ l j i d => n (fun k l' e => d ?_) fun y => ?_,
    fun _ => le_rfl, fun _ => le_rfl⟩ (fun _ _ _ => by simp [rest_zero]) (fun _ _ _ => by simp [rest_zero]) (fun _ _ => Bool.toNat_le _)
    fun w => .of_calls (hP w).own)
  · have e' : l'.2.1 = s(j, i) := by injection e with e; injection e with e; injection e
    have := l'.2.2
    rw [e'] at this
    exact ⟨this.2 j (Sym2.mem_mk_left ..), this.2 i (Sym2.mem_mk_right ..), fun x => this.1 (Sym2.mk_isDiag_iff.2 x.symm)⟩
  · by_cases e : y = .pad κ l s(j, i)
    · exact .inr ⟨_, _, _, e⟩
    · exact .inl fun x => e (by injection x with x; injection x with x; exact x.symm)
theorem whole_draws : (whole L ν N W P).Calls (scheme L ν).draws c.moves :=
  Spend.calls (whole_spent N W (light_draws L ν) (fun _ _ _ => by simp [rest_zero]) (fun _ _ _ => by simp [rest_zero]) (fun _ _ => Nat.zero_le _)
    fun w => .of_calls (hP w).moves)
theorem whole_price : (whole L ν N W P).Spent (scheme L ν).price ((p.N + 1) * c.moves) :=
  whole_spent N W (a := 1) (b := 2) ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩
    (fun j _ _ => by have := rest_add j 1; simp only [Bool.toNat_true]; omega) (fun _ _ j => by have := rest_add j 1; simp only [Bool.toNat_true]; omega)
    (fun _ _ => Nat.zero_le _) fun w => Spend.times (p.N + 1) (hP w).moves
omit hP

/-! ## One draw for each Commit -/
/-- The indices that were drawn are Commits that were sent. -/
def Drawn (s : F.Home) (U : Set (Σ l : Label p, Senders l)) : Prop := ∀ a (j : p.Party), ⟨.commit a, j⟩ ∈ U → (j, a) ∈ s.desk.committed
theorem once_serve {Q σ : Type} {R : Q → Type} {B : Scheme} {h : (x : Q) → σ → B.Code (R x × σ)} (hh : ∀ x s, (h x s).Calls B.draws 0)
    {x : Prog Q R α} {J : α → Prop} (l : Leaves J x) (s : σ) (U) : Scheme.OnceTo (x.serve h s) U fun r U' => J r.1 ∧ U' = U :=
  .quiet (by simpa using Calls.serve (o := fun _ => false) (k := 0) (fun x s => by simpa using hh x s) (Calls.none x 0) s)
    (leaves_mono (leaves_first l h s) fun _ e => ⟨e, rfl⟩)
theorem quiet_once {x : Mid L ν α} (h : x.Spent (back L ν fun c => ((scheme L ν).draws c).toNat) 0) {J : α → Prop} (l : Leaves J x) (κ u U) :
    Scheme.OnceTo (B := scheme L ν) (x.serve (lift (low L W κ)) u) U fun r U' => J r.1 ∧ U' = U :=
  .quiet (Spend.calls (Spend.serve (low_spent L ν W _ κ) h u)) (leaves_mono (leaves_first l _ u) fun _ e => ⟨e, rfl⟩)
theorem once_map {B : Scheme} {x : B.Code α} {f : α → β} {U P P'} (h : Scheme.OnceTo x U P) (e : ∀ a U, P a U → P' (f a) U) : Scheme.OnceTo (f <$> x) U P' := by
  rw [map_eq_pure_bind]; exact h.bind e
theorem step_once (key x u U) (J : Drawn u.1.1 U) : Scheme.OnceTo (stepD L ν N key W x u) U fun r U => Drawn r.2.1.1 U := by
  obtain ⟨⟨s, k⟩, u⟩ := u
  have quiet (x : Move L) (e : ∀ j n e, x ≠ .inr ⟨.commit j n, e⟩) (l : Leaves (fun r => r.2.1.desk.committed = s.desk.committed) (hostD L ν N key x (s, k))) :
      Scheme.OnceTo (stepD L ν N key W x ((s, k), u)) U fun r U => Drawn r.2.1.1 U := by
    refine once_map (quiet_once ν W (Spend.mono (host_spent N (light_draws L ν) (c := fun | .inr ⟨.commit .., _⟩ => 1 | _ => 0)
      (fun _ _ _ => by simp [rest_zero]) (fun _ _ _ => by simp [rest_zero]) (fun _ _ => le_rfl) key x _) ?_) l ..) fun r U' d a j m => d.1 ▸ J a j (d.2 ▸ m)
    split
    exacts [(e _ _ _ rfl).elim, le_rfl]
  have plain (x : F.Turn C C' L.Post) (hx : Plain x) : Leaves (fun r => r.2.desk.committed = s.desk.committed) (up L ν (Frame.turn N L.ports key 0 x s)) :=
    leaves_via (leaves_mono (turn_desk _ _ _ x hx s) fun _ e => e.1) _
  rcases x with z | ⟨x, hx⟩
  · exact quiet _ (fun _ _ _ e => by cases e) (leaves_map _ fun _ => rfl)
  cases x with
  | fix | read => exact hx.elim
  | commit j a =>
    simp only [stepD, hostD, turnD]
    split_ifs with g
    · rw [serve_seq, want, serve_call]
      refine once_map (P := fun r U' => Drawn r.1.2.1 U') (Scheme.OnceTo.bind (once_map (P' := fun _ U' => U' = insert ⟨.commit a, j⟩ U)
        (Scheme.OnceTo.draw fun m => g.1.2 (J a j m)) fun _ _ e => e) fun y U' e => ?_) fun _ _ e => e
      rw [serve_map]
      refine once_map (quiet_once ν W (Spend.mono (send_spent (light_draws L ν) ..) (rest_zero j).le) (leaves_true _) ..) fun r U'' d b i m => ?_
      rw [d.2, e] at m
      rcases m with m | m
      · cases m; exact Set.mem_insert ..
      · exact Set.mem_insert_of_mem _ (J b i m)
    · exact J
  | draw j => exact quiet _ (fun _ _ _ e => by cases e) (leaves_bind (plain _ (by trivial)) fun r e => leaves_ite (leaves_map _ fun _ => e) e)
  | late x =>
    refine quiet _ (fun _ _ _ e => by cases e) (leaves_ite (leaves_seq _ fun r => ?_) rfl)
    dsimp only
    split
    exacts [leaves_map _ fun _ => (note_committed ..).1, (note_committed ..).1]
  | _ => exact quiet _ (fun _ _ _ e => by cases e) (leaves_map' (plain _ (by trivial)) fun _ e => e)
theorem whole_once : Scheme.Once (whole L ν N W P) ∅ := by
  intro s key w
  refine Scheme.OnceTo.once (P := fun _ _ => True) ((Scheme.OnceTo.serve (J := fun u U => Drawn u.1.1 U) (step_once ν N W key) (P w) fun _ _ m => m.elim).bind
    fun r U _ => .quiet (Spend.calls ?_) (leaves_true _))
  exact Spend.via (w := fun _ => 0) (w' := fun c => ((scheme L ν).draws c).toNat) (fun _ => Spend.call le_rfl) (Spend.none _ (fun _ => rfl) 0)

/-! ## The translator -/
/-- The parties that have read no keys. -/
def unread (k : L.Rings) : ℕ := #{j | k j = none}
theorem unread_le (k : L.Rings) : unread k ≤ p.N := (card_le_univ _).trans (by simp)
theorem unread_update {k : L.Rings} {j} (h : k j = none) (r) : unread (update k j (some r)) + 1 = unread k := by
  have : ({l | update k j (some r) l = none} : Finset p.Party) = ({l | k l = none} : Finset p.Party).erase j := by
    ext l; by_cases d : l = j <;> simp [d]
  rw [unread, this, unread, card_erase_add_one (by simpa using h)]
theorem stays {Q δ σ γ : Type} {R : Q → Type} {w : Q → ℕ} (Φ : σ → ℕ) {x : Prog Q R (δ × σ)} {s : σ} {c m : ℕ} {f : δ × σ → Prog Q R γ}
    (hf : ∀ r, (f r).Spent w (m + Φ r.2)) (hx : x.Spent w c) (l : Leaves (fun r => Φ r.2 ≤ Φ s) x) : (x >>= f).Spent w (c + m + Φ s) :=
  stock_stays (Φ := fun r => Φ r.2) hx l hf
/-- The same move among the moves of the game on keys. -/
def inward : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → Move L
  | .inl z => .inl z | .inr ⟨.hash z, _⟩ => .inr ⟨.hash z, trivial⟩ | .inr ⟨.key a b, _⟩ => .inr ⟨.key a b, trivial⟩
  | .inr ⟨.draw j, _⟩ => .inr ⟨.draw j, trivial⟩ | .inr ⟨.start j x, _⟩ => .inr ⟨.start j x, trivial⟩ | .inr ⟨.collect j n, _⟩ => .inr ⟨.collect j n, trivial⟩
  | .inr ⟨.commit j a, _⟩ => .inr ⟨.commit j a, trivial⟩ | .inr ⟨.show j n i y, _⟩ => .inr ⟨.show j n i y, trivial⟩
  | .inr ⟨.late x, _⟩ => .inr ⟨.late x, trivial⟩ | .inr ⟨.engine _, _⟩ => .inl []
def Home' : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → Prop | .inr ⟨.engine _, _⟩ => False | _ => True
theorem unpadded_spent {P : L.Player α} {o : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → Bool} {o' : Move L → Bool} {n : ℕ} (t : ℕ) (h : P.Calls o' n)
    (same : ∀ x, Home' x → o x → o' (inward x)) (pass : ∀ z e, o (.inr ⟨.engine z, trivial⟩) → o' (.inr ⟨.engine (.inl z), e⟩))
    (reads : ∀ j a x, (o (.inr ⟨.engine (.stream j a x), trivial⟩)).toNat ≤ t) : (L.unpadded P).Calls o (n + t * p.N ^ 2) := by
  refine Spend.calls (Spend.aside _ (Spend.map (Spend.mono (spent_stock (fun k : L.Rings => t * p.N * unread k) ?_ (.of_calls h) _) ?_)))
  rotate_left
  · rw [pow_two, ← mul_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (unread_le _)) _
  have one (x) (e : Home' x) : (o x).toNat ≤ (o' (inward x)).toNat := Bool.toNat_le_toNat (same x e)
  have pads (k j l) : (L.pads (fun z => call (R := Two (Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' V.Post // x.Stays} =>
      x.1.Reply (p.Party → F.Mac) Build.Post.Ans) (Layers.Ask.Ans (L := L))) (.inr z)) k j l).Spent (Sum.elim (fun x => (o x).toNat) fun _ => 0) 0 :=
    Spend.each (a := 0) fun i => by cases k i; exacts [trivial, Spend.map (Spend.call le_rfl)]
  rintro (z | ⟨x, hx⟩) k m γ f hf
  · refine stays (fun k => t * p.N * unread k) hf ?_ ?_
    exacts [Spend.map (Spend.call (one (.inl z) trivial)), leaves_map _ fun _ => le_rfl]
  cases x with
  | fix | read => exact hx.elim
  | engine z =>
    cases z <;> refine stays (fun k => t * p.N * unread k) hf ?_ (leaves_map _ fun _ => le_rfl) <;> refine Spend.map (Spend.call ?_)
    exacts [Bool.toNat_le_toNat (pass _ hx), Nat.zero_le _]
  | draw j =>
    dsimp only
    rw [LawfulMonad.bind_assoc, add_assoc]
    refine Spend.bind (Spend.call ?_) (fun g => ?_) le_rfl
    · exact one _ (by trivial)
    split_ifs with d
    · rw [LawfulMonad.bind_assoc]
      refine Spend.bind (a := p.N * t) (b := m + t * p.N * (unread k - 1)) (Spend.each fun _ => Spend.call ?_) (fun r => ?_) ?_
      · exact reads ..
      · have := hf (g, update k j (some fun l => if l ∈ C then r l else none))
        rwa [Nat.eq_sub_of_add_eq (unread_update d.2 _)] at this
      · obtain ⟨u, e⟩ : ∃ u, unread k = u + 1 := ⟨_, (unread_update d.2 fun _ => none).symm⟩
        rw [e, Nat.add_sub_cancel]; ring_nf; rfl
    · exact hf _
  | commit j a =>
    refine stays (fun k => t * p.N * unread k) hf ?_ ?_
    · refine Spend.last (Spend.call (one (.inr ⟨.commit j a, trivial⟩) trivial)) fun y => Spend.zero ?_ fun _ => Spend.pure _ _
      rcases y with _ | ⟨l, u⟩
      exacts [trivial, Spend.map (pads ..)]
    · exact leaves_seq _ fun _ => leaves_seq _ fun _ => le_rfl
  | late x =>
    refine stays (fun k => t * p.N * unread k) hf ?_ ?_
    · refine Spend.last (Spend.call (one (.inr ⟨.late x, trivial⟩) trivial)) fun y => ?_
      cases sender x
      · trivial
      · refine Spend.map ?_
        rcases y with ⟨_, _ | ⟨l, u⟩⟩
        exacts [trivial, Spend.map (pads ..)]
    · refine leaves_seq _ fun _ => ?_
      cases sender x
      exacts [le_rfl, leaves_map _ fun _ => le_rfl]
  | _ =>
    refine stays (fun k => t * p.N * unread k) hf ?_ (leaves_map _ fun _ => le_rfl)
    refine Spend.map (Spend.call ?_)
    exact one _ (by trivial)
theorem unpadded_calls {P : L.Player α} (h : L.Calls P c q) : KeyedCalls (L.unpadded P) { c with steps := c.steps + p.N ^ 2 } := by
  have z (n : ℕ) : n + 0 * p.N ^ 2 ≤ n := by simp
  refine ⟨(unpadded_spent 0 h.h ?_ ?_ ?_).mono (z _), (unpadded_spent 0 h.h' ?_ ?_ ?_).mono (z _), (unpadded_spent 0 h.raw ?_ ?_ ?_).mono (z _),
    (unpadded_spent 0 h.fn ?_ ?_ ?_).mono (z _), (unpadded_spent 1 h.steps ?_ ?_ ?_).mono (by simp), (unpadded_spent 0 h.moves ?_ ?_ ?_).mono (z _),
    (unpadded_spent 0 h.items ?_ ?_ ?_).mono (z _), fun o => (unpadded_spent 0 (h.setup o) ?_ ?_ ?_).mono (z _)⟩
  all_goals first
    | exact fun _ _ _ => le_rfl
    | (rintro (_ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hx⟩) d e <;> first | exact hx.elim | exact d.elim | exact e)
    | (rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _) _ e <;> exact e)

end MoulinTables.Run.Keyed
