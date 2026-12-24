import Ogive.Proof.Pairs.MatchListStep
/-! # The live places of a list that opens -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type} (A : Mat) (s : Pair) (c : Cells slots Γ) (rest : Pair) (pid : Hash) (S : Seats slots Γ) (d₁ : Hash) (κA : Key)
  (mu : Bytes) (G : Table slots Γ)

theorem hush_place (tv l n) : Hush (place A tv rest pid S d₁ mu κA l n) := by
  induction l generalizing n with
  | nil => exact .pure _
  | cons x l ih =>
    exact Hush.get.bind fun _ => (Hush.check _).bind fun _ => (Hush.mark _).bind fun _ => (Hush.op _).bind fun _ => (Hush.op _).bind fun _ =>
      .bind (.elim (.pure _) fun _ => .run (noDraw_steer noDraw_fips _ _ _ _ _ _ _)) fun _ => .bind (.elim (.pure _) fun _ => .op _) fun _ => (Hush.mark _).bind fun _ =>
      .bind (.elim (.pure _) fun _ => .map _ (.run (noDraw_tested _ _ _ _ _ _))) fun _ => .ite (.pure _) (.map _ (ih _))
/-- The test of A at a live place, in the front. -/
def also (x : Attempt) (p : Pick) : Named.Code slots Γ Bool := (·.1) <$> Named.run (tested S A (fun _ => rest) (hidden Γ + 1) x p.c)
theorem firm_place (coin l n) : Firm (Named.place pid S d₁ mu coin (also A rest S) l n).run := by
  induction l generalizing n with
  | nil => exact .pure _
  | cons x l ih =>
    refine .optionBind (.lift .get) fun _ => .optionBind (.test _) fun _ => .optionBind (.need _) fun _ => .optionBind (.low _) fun ⟨_, _, _⟩ =>
      .optionBind (.lift (.write _ _)) fun _ => .optionBind (.lift (.elim (.pure _) fun _ => .map _ (.run (noDraw_tested _ _ _ _ _ _)))) fun _ => ?_
    split_ifs
    exacts [.pure _, .optionBind (ih _) fun _ => .pure _]
/-- The shift, the pick, the flag of B and the flag of A at a place. -/
def shiftOf (n : ℕ) : Option (Vec 5 ℤ) := c (.own (.shf pid S d₁ κA n))
def steered (x : Attempt) (y : Vec 5 ℤ) : Pairs.Code slots Γ (Option Pick) := Γ.ρ.steer (.pairs slots) fips A (image A s + image A rest) mu x.w y
def pickOf (x : Attempt) (u : Option (Vec 5 ℤ)) : Option Pick := u.bind fun y => eval G (steered A s rest mu x y)
def flagOf (x : Attempt) (p : Option Pick) : Bool := p.elim false fun p => eval c (viewOf A s (.flag x.pid S x.j p.c))
def otherOf (x : Attempt) (p : Option Pick) : Bool := p.elim false fun p => (eval G (tested S A (fun _ => rest) (hidden Γ + 1) x p.c)).1
def firstOf (x : Attempt) (u : Option (Vec 5 ℤ)) : List (Ora slots Γ) := u.elim [] fun y => asked G (steered A s rest mu x y)
def lookOf (x : Attempt) (p : Option Pick) : Trace slots Γ := p.elim [] fun p => [.look (.flag x.pid S x.j p.c)]
def lastOf (x : Attempt) (p : Option Pick) : List (Ora slots Γ) := p.elim [] fun p => asked G (tested S A (fun _ => rest) (hidden Γ + 1) x p.c)
theorem firstOf_noCommit (x u) : ∀ z ∈ firstOf A s rest mu G x u, NoCommit z := by
  cases u with
  | none => nofun
  | some y => simp only [firstOf, Option.elim_some, steered]; exact (wide_noCommit.steer A _ mu x.w y).asked G
theorem lastOf_noCommit (x p) : ∀ z ∈ lastOf A rest S G x p, NoCommit z := by
  cases p with
  | none => nofun
  | some p =>
    simp only [lastOf, Option.elim_some]
    exact (wide_noCommit.tested (S := S) (c := hidden Γ + 1) (x := x) trivial A (fun _ => rest) p.c).asked G
theorem lookOf_idle (x p) : ∀ y ∈ lookOf S x p, Idle y := by
  cases p; exacts [nofun, fun y m => List.mem_singleton.1 m ▸ trivial]
theorem idle_pubs (l : List (Ora slots Γ)) : ∀ y ∈ l.map Op.pub, Idle y := fun y m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; trivial
section
variable (T : Written slots Γ) (x : Attempt) (t : Shade slots Γ)
theorem said_pub : ∀ z, said A s c T (.pub z) = shown c T z := fun _ => rfl
theorem part_one (u : Option (Vec 5 ℤ)) : let q := (Option.elim u (pure none) fun y => run (steered A s rest mu x y) : Code slots Γ _) t
    eval (said A s c T) q = (pickOf A s rest mu (shown c T) x u, grown (shown c T) t (firstOf A s rest mu (shown c T) x u)) ∧
      asked (said A s c T) q = (firstOf A s rest mu (shown c T) x u).map .pub := by
  cases u
  · exact ⟨Prod.ext rfl (grown_nil t).symm, rfl⟩
  · simp only [Option.elim_some, eval_run t (said_pub A s c T), asked_run t (said_pub A s c T), pickOf, firstOf, Option.bind_some, and_self]
theorem part_two (p : Option Pick) : let q := (p.elim (pure false) fun p => op (.look (.flag x.pid S x.j p.c)) : Code slots Γ Bool) t
    eval (said A s c T) q = (flagOf A s c S x p, t) ∧ asked (said A s c T) q = lookOf S x p := by cases p <;> exact ⟨rfl, rfl⟩
theorem part_three (p : Option Pick) :
    let q := (p.elim (pure false) fun p => (·.1) <$> run (tested S A (fun _ => rest) (hidden Γ + 1) x p.c) : Code slots Γ Bool) t
    eval (said A s c T) q = (otherOf A rest S (shown c T) x p, grown (shown c T) t (lastOf A rest S (shown c T) x p)) ∧
      asked (said A s c T) q = (lastOf A rest S (shown c T) x p).map .pub := by
  cases p
  · exact ⟨Prod.ext rfl (grown_nil t).symm, rfl⟩
  · simp only [Option.elim_some, eval_codeMap, asked_codeMap, eval_run t (said_pub A s c T), asked_run t (said_pub A s c T)]; exact ⟨rfl, rfl⟩
/-- One place of the left run. -/
theorem left_place (l n) : let u := shiftOf c pid S d₁ κA n
    let p := pickOf A s rest mu (shown c T) x u; let b := flagOf A s c S x p; let o := otherOf A rest S (shown c T) x p
    let t₁ := grown (shown c T) (grown (shown c T) t (firstOf A s rest mu (shown c T) x u)) (lastOf A rest S (shown c T) x p)
    let next := place A (image A s + image A rest) rest pid S d₁ mu κA l (n + 1) t₁
    eval (said A s c T) (place A (image A s + image A rest) rest pid S d₁ mu κA (x :: l) n t) =
      (if b ∧ o then ([b], t₁) else (b :: (eval (said A s c T) next).1, (eval (said A s c T) next).2)) ∧
    asked (said A s c T) (place A (image A s + image A rest) rest pid S d₁ mu κA (x :: l) n t) =
      (if b ∧ o then [] else asked (said A s c T) next) ++ ((lastOf A rest S (shown c T) x p).map .pub ++ .mark (.placed x.pid x.j x.w mu (p.map (·.c)) b) ::
        (lookOf S x p ++ ((firstOf A s rest mu (shown c T) x u).map .pub ++ .get (.shf pid S d₁ κA n) ::
        [.make (.shf pid S d₁ κA n), .mark (.seat x.pid S), .check ((x.pid, x.j) ∈ t.ready)]))) := by
  have u : said A s c T (.get (.shf pid S d₁ κA n)) = shiftOf c pid S d₁ κA n := held_shf ..
  have a (t) := part_one A s c rest mu T x t (shiftOf c pid S d₁ κA n)
  have b (t p) := part_two A s c S T x t p
  have d (t p) := part_three A s c rest S T x t p
  simp only [steered] at a
  simp only [place, eval_codeBind, asked_codeBind, eval_get, asked_get, eval_check, asked_check, eval_mark, asked_mark, eval_op, asked_op, u, (a _).1, (a _).2,
    (b _ _).1, (b _ _).2, (d _ _).1, (d _ _).2, eval_codeIte, asked_codeIte, eval_codePure, asked_codePure, eval_codeMap, asked_codeMap]
  simp
end
/-- The core at a place. -/
theorem host_place {T : Written slots Γ} {t₀} {κ : Named.Deep slots Γ} (h₀ : Tabs c T t₀) (key : κ.1.key = some rest)
    (len : mu.length = 64) {x : Attempt} {n m : ℕ} (ok : c (.fail x.pid S x.j) = false)
    (st : κ.1.attempts[m]? = some ((), (), .complete (update 0 0 (c (.nonce x.pid S x.j))) x.w)) :
    let p := pickOf A s rest mu (shown c T) x (shiftOf c pid S d₁ κA n); let b := flagOf A s c S x p
    ∃ next : Core.Stage, (∀ y, p = some y → b = true → next = .passed ((c (.nonce x.pid S x.j)).1 + scale y.c s.1)) ∧
    eval c (Named.host A s (.place x.pid S x.j pid d₁ κA n m mu) κ) = (some (shiftOf c pid S d₁ κA n, p, b),
      { κ.1 with attempts := κ.1.attempts.set m ((), (), next), placed := mu :: κ.1.placed },
      .own (.str x.pid S (.accept x.j)) :: .own (.shf pid S d₁ κA n) :: κ.2) := by
  rcases κ with ⟨σ, u⟩
  have e (y) : shown c T (.inl y) = c (.base (.inl y)) := h₀.shown_eq c (z := .inl y) id
  have f (p : Pick) : eval c (viewOf A s (.flag x.pid S x.j p.c)) = Γ.ρ.accept s p.c (c (.nonce x.pid S x.j)) (c (.own (.str x.pid S (.accept x.j)))) := by
    simp only [viewOf, nonceOf, cell, eval_bind, eval_call, ok, eval_pure, Bool.false_eq_true, if_false, eval_map, Option.getD_some]
  have a (v : Option (Vec 5 ℤ)) : eval c (Option.elim v (pure none) (Γ.ρ.steer (.pairs slots) (fun y => cell (.base (.inl y))) A (image A s + image A rest) mu x.w)) =
      pickOf A s rest mu (shown c T) x v := by
    cases v
    · rfl
    · simp only [Option.elim_some, pickOf, Option.bind_some, steered]; exact eval_steer A c e _ _ _ _
  have b (p : Option Pick) : eval c (p.elim (pure false) fun p => Γ.ρ.accept s p.c ((update 0 0 (c (.nonce x.pid S x.j)) : Fin 3 → Pair) 0) <$>
      cell (.own (.str x.pid S (.accept x.j)))) = flagOf A s c S x p := by
    cases p; exacts [rfl, (eval_map c _ _).trans (f _).symm]
  have k : eval (α := Option (Vec 5 ℤ)) c (cell (.own (.shf pid S d₁ κA n))) = shiftOf c pid S d₁ κA n := rfl
  dsimp only at key st
  simp only [Named.host, key, st, if_pos len, eval_bind, eval_pure]
  rw [k, a, b]
  refine ⟨_, ?_, rfl⟩
  intro y e e'; rw [e'] ; rw [e]; rfl
theorem right_other {T T' : Written slots Γ} {t t' t₀ ℓ} {κ : Named.Deep slots Γ} (h : Low s c t ℓ T' t' κ) (h₀ : Tabs c T t₀) (x : Attempt) (p : Option Pick) :
    ∃ t₃ u, evR A s c ((p.elim (pure false) (also A rest S x) : Named.Code slots Γ Bool) t') κ = ((otherOf A rest S (shown c T) x p, t₃), κ.1, u) ∧
      Low s c t ℓ T' t₃ (κ.1, u) := by
  cases p with
  | none => exact ⟨_, _, rfl, h⟩
  | some p =>
    obtain ⟨t₃, u, e, h₃⟩ := h.right A (wide_noCommit.tested (S := S) (c := hidden Γ + 1) (x := x) trivial A (fun _ => rest) p.c)
    refine ⟨t₃, u, ?_, h₃⟩
    simp only [Option.elim_some, also, evR_map, e, otherOf,
      (h.tabs.congr c h₀ (wide_unwritten.tested (S := S) (c := hidden Γ + 1) (x := x) trivial A (fun _ => rest) p.c)).1]
/-- The loop over the places. The left run reads T, and the front has written the shifts before n. -/
theorem loop {T : Written slots Γ} {t₀} (h₀ : Tabs c T t₀) (len : mu.length = 64) (l : List Attempt) : ∀ (n : ℕ) (t t' : Shade slots Γ) (ℓ : Trace slots Γ)
    (κ : Named.Deep slots Γ), Low s c t ℓ (upto A s c pid S d₁ κA T n) t' κ → κ.1.key = some rest →
    let q := place A (image A s + image A rest) rest pid S d₁ mu κA l n t
    Sound (asked (said A s c T) q ++ ℓ) → ∃ t₂ κ₂,
      evR A s c ((Named.place pid S d₁ mu (coinAt A s c pid S d₁ κA) (also A rest S) l n).run t') κ = ((some (eval (said A s c T) q).1, t₂), κ₂) ∧ κ₂.1.key = κ.1.key ∧
      Low s c (eval (said A s c T) q).2 (asked (said A s c T) q ++ ℓ) (upto A s c pid S d₁ κA T (n + (eval (said A s c T) q).1.length)) t₂ κ₂ := by
  induction l with
  | nil => exact fun n t t' ℓ κ h _ _ => ⟨t', κ, rfl, rfl, h⟩
  | cons x l ih =>
    intro n t t' ℓ κ h key q sound
    obtain ⟨e₁, e₂⟩ := left_place A s c rest pid S d₁ κA mu T x t l n
    simp only [q, e₁, e₂, List.append_assoc, List.cons_append, List.nil_append] at sound ⊢
    clear e₁ e₂ q
    have s₁ := (sound.suffix (List.suffix_append _ _)).suffix (List.suffix_append _ _)
    have s₂ := ((s₁.2.suffix (List.suffix_append _ _)).suffix (List.suffix_append _ _)).2
    have ready : (x.pid, x.j) ∈ t'.ready := h.ready ▸ s₂.2.2.1
    have new : .own (.shf pid S d₁ κA n) ∉ κ.2 := fun m => s₂.1 trivial (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h.spent _ m)))
    have h₁ := ((((((h.aside (shown c T) (firstOf_noCommit A s rest mu (shown c T) x (shiftOf c pid S d₁ κA n))).cons
      (x := .check ((x.pid, x.j) ∈ t.ready))).cons (x := .mark (.seat x.pid S))).cons (x := .make (.shf pid S d₁ κA n))).cons
      (x := .get (.shf pid S d₁ κA n))).trace (idle_pubs (firstOf A s rest mu (shown c T) x (shiftOf c pid S d₁ κA n)))).trace
      (lookOf_idle S x (pickOf A s rest mu (shown c T) x (shiftOf c pid S d₁ κA n)))
    obtain ⟨S', m, a₁, ok, num, st, -⟩ := h₁.staged _ _ _ s₁.1.1
    have seat : Op.mark (.seat x.pid S) ∈ lookOf S x (pickOf A s rest mu (shown c T) x (shiftOf c pid S d₁ κA n)) ++
        ((firstOf A s rest mu (shown c T) x (shiftOf c pid S d₁ κA n)).map .pub ++ .get (.shf pid S d₁ κA n) :: .make (.shf pid S d₁ κA n) ::
          .mark (.seat x.pid S) :: .check ((x.pid, x.j) ∈ t.ready) :: ℓ) := by simp
    cases s₁.2.seat_unique a₁ seat
    obtain ⟨next, pass, core⟩ := host_place A s c rest pid S d₁ κA mu (n := n) h₀ key len ok (st s₁.1.2)
    have h₂ := h₁.place (coin := coinAt A s c pid S d₁ κA) s₁ seat (by simp) new num pass
    rw [← upto_succ] at h₂
    have num' : t'.number (x.pid, x.j) = some m := h.number ▸ num
    generalize pickOf A s rest mu (shown c T) x (shiftOf c pid S d₁ κA n) = p at *
    obtain ⟨t₃, u, other, h₃⟩ := right_other A s c rest S h₂ h₀ x p
    have h₄ := (h₃.aside (shown c T) (lastOf_noCommit A rest S (shown c T) x p)).trace (idle_pubs (lastOf A rest S (shown c T) x p))
    have k {κ' : Key} (e : κ' = κA) : eval c (Named.host A s (.place x.pid S x.j pid d₁ κ' n m mu) κ) =
        eval c (Named.host A s (.place x.pid S x.j pid d₁ κA n m mu) κ) := by rw [e]
    replace core := (k (κ' := coinAt A s c pid S d₁ κA (hidden Γ + 1)) (coinWith_other _ _)).trans core
    simp only [Named.place, evR_stepBind, evR_stepLift, evR_get, Option.elim_some, evR_stepTest, if_pos ready, evR_stepNeed, num', evR_stepMk, evR_low, evR_write]
    rw [core]
    simp only [Option.elim_some]
    erw [other]
    split_ifs with y
    · exact ⟨_, _, rfl, rfl, h₄⟩
    · simp only [if_neg y] at sound
      obtain ⟨t₅, κ₅, e, k₅, h₅⟩ := ih (n + 1) _ _ _ _ h₄ key sound
      refine ⟨t₅, κ₅, ?_, k₅, by rwa [Nat.add_right_comm, Nat.add_assoc] at h₅⟩
      rw [map_eq_pure_bind, evR_stepBind, e]; rfl
end Ogive.Pairs.Sym.Fit
