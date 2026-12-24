import OneRound.HashCommit
import OneRound.Hashed

/-! Hiding and binding of the hash commitment, and the numbers of queries of the adversaries against the primitives. -/

open scoped BigOperators Classical
open Finset

attribute [-instance] instDecidableEqSum instDecidableEqProd

namespace OneRound

variable {X X' : Type} {Y : X → Type} {α : Type}

theorem card_le_length {S : Finset α} {l : List α} (h : ∀ a ∈ S, a ∈ l) : #S ≤ l.length :=
  (card_le_card fun a ha => List.mem_toFinset.2 (h a ha)).trans (List.toFinset_card_le _)

/-- The first point queried at the second oracle. -/
def Alg.firstRight {Γ : Type} (O : Oracle Y) : Alg (Both Y fun _ : X' => Γ) α → Option X'
  | .ret _ => none
  | .ask (.inl x) next => (next (O x)).firstRight O
  | .ask (.inr x) _ => some x

theorem Alg.run_once_const {Γ : Type} (O : Oracle Y) (g : X' → Γ) (γ : Γ) (A : Alg (Both Y fun _ : X' => Γ) α) :
    A.once.run (O.both g) = A.run (O.both fun _ => (A.firstRight O).elim γ g) := by
  induction A with
  | ret a => rfl
  | ask x next ih =>
    rcases x with x | x
    · exact ih _
    · simp only [once, run, firstRight, run_sub, Option.elim]
      congr 1
      funext y
      rcases y with y | y <;> rfl

theorem Alg.firstRight_congr {Γ : Type} {O O' : Oracle Y} {g : X' → Γ} (A : Alg (Both Y fun _ : X' => Γ) α)
    (h : ∀ x, .inl x ∈ A.queried (O.both g) → O' x = O x) : A.firstRight O' = A.firstRight O := by
  induction A with
  | ret a => rfl
  | ask x next ih =>
    rcases x with x | x
    · simp only [firstRight, h x (mem_insert_self ..)]
      exact ih _ fun y hy => h y (mem_insert_of_mem hy)
    · rfl

variable [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {R : Type} [Fintype R]

/-- The new point `x` repeats the value of a point in `s`. -/
def Repeats {X P Γ : Type} {Y : X → Type} (O : Oracle (Both Y fun _ : P => Γ)) (s : List (X ⊕ P)) (x : X ⊕ P) : Prop :=
  ∃ p p', x = .inr p ∧ x ∉ s ∧ .inr p' ∈ s ∧ O (.inr p) = O (.inr p')

omit [∀ x, Nonempty (Y x)] in
/-- Among `n` queries, two values on a domain with values in `Γ` are rarely equal. -/
theorem Pr_birthday {P Γ : Type} [Fintype P] [Fintype Γ] [Nonempty Γ] (A : Alg (Both Y fun _ : P => Γ) Bool) {n : ℕ}
    (h : A.Queries n) : Pr (fun O : Oracle (Both Y fun _ : P => Γ) => ∃ p p', p ≠ p' ∧ .inr p ∈ A.queried O ∧
      .inr p' ∈ A.queried O ∧ O (.inr p) = O (.inr p')) ≤ n.choose 2 / Fintype.card Γ := by
  have ever (O) (A : Alg (Both Y fun _ : P => Γ) Bool) (m s) (h : A.Queries m) (room : s.length + m ≤ n)
      (never : ¬ A.Ever (fun s x => (O x, x :: s)) (·.length ≤ n) (Repeats O) s)
      (apart : ∀ p p', .inr p ∈ s → .inr p' ∈ s → O (.inr p) = O (.inr p') → p = p') :
      ∀ p p', .inr p ∈ s ∨ .inr p ∈ A.queried O → .inr p' ∈ s ∨ .inr p' ∈ A.queried O → O (.inr p) = O (.inr p') → p = p' := by
    induction A generalizing m s with
    | ret a => simpa [Alg.queried] using apart
    | ask x next ih =>
      match m, h with
      | m + 1, h =>
        simp only [Alg.Ever, not_and, not_or] at never
        obtain ⟨fine, never⟩ := never (by simp; omega)
        have := ih (O x) m (x :: s) (h _) (by simp; omega) never fun p p' hp hp' e => by
          by_cases old : x ∈ s
          · exact apart p p' (by rcases List.mem_cons.1 hp with rfl | h <;> assumption)
              (by rcases List.mem_cons.1 hp' with rfl | h <;> assumption) e
          · rcases List.mem_cons.1 hp with a | a <;> rcases List.mem_cons.1 hp' with b | b
            · exact Sum.inr.inj (a.trans b.symm)
            · exact (fine ⟨p, p', a.symm, old, b, e⟩).elim
            · exact (fine ⟨p', p, b.symm, old, a, e.symm⟩).elim
            · exact apart p p' a b e
        intro p p' hp hp'
        refine this p p' ?_ ?_ <;> simp only [Alg.queried, mem_insert, List.mem_cons] at * <;> tauto
  refine le_trans (Pr_mono fun O ⟨p, p', ne, hp, hp', e⟩ => by_contra fun never =>
    ne (ever O A n [] h (by simp) never (by simp) p p' (.inr hp) (.inr hp') e)) ?_
  refine (Pr_ever (fun _ => A) (fun O s x => (O x, x :: s)) (·.length ≤ n) Repeats (fun _ _ => True)
    (fun s O O' => ∀ x ∈ s, O' x = O x) (fun s _ => s.length / Fintype.card Γ)
    (fun s => s.length.choose 2 / Fintype.card Γ) (n.choose 2 / Fintype.card Γ) [] (fun _ => trivial) (fun _ _ _ => rfl)
    (by simp; positivity) (fun _ _ _ _ _ => trivial)
    (fun O O' s x _ _ h => ⟨fun y hy => h y (List.mem_cons_of_mem _ hy), by rw [h x List.mem_cons_self]⟩)
    (fun s x U _ closed => ?_) (fun _ s _ _ _ => ?_) fun _ s _ ok => ?_).trans (by simp)
  · by_cases fresh : ∃ p, x = .inr p ∧ x ∉ s
    · obtain ⟨p, rfl, new⟩ := fresh
      refine card_bad_le (V := Γ) (fun O => O (.inr p)) (fun O v => Function.update O (.inr p) v) U (Repeats · s (.inr p)) s.length
        (fun O hO v => closed O hO _ fun y hy => Function.update_of_ne (ne_of_mem_of_not_mem hy new) ..)
        (fun _ _ _ => Function.update_self ..) (fun _ _ _ => by simp) fun O _ => ?_
      let val : X ⊕ P → Γ := Sum.elim (fun _ => Classical.arbitrary _) fun p => O (.inr p)
      refine (card_le_length (l := s.map val) fun v hv => ?_).trans (List.length_map _).le
      obtain ⟨q, p', e, -, hp', e'⟩ := (mem_filter.1 hv).2
      obtain rfl := Sum.inr.inj e
      rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hp' new)] at e'
      exact List.mem_map.2 ⟨.inr p', hp', e'.symm⟩
    · rw [filter_false_of_mem fun O _ ⟨p, _, e, new, _⟩ => fresh ⟨p, e, new⟩]
      simp only [card_empty, Nat.cast_zero]
      positivity
  · simp only [List.length_cons, Nat.choose_succ_succ' s.length 1, Nat.choose_one_right, ← add_div]
    push_cast
    rw [add_comm]
  · have := Nat.choose_le_choose 2 ok
    gcongr

variable {Ctx F Rand Γ : Type} [Fintype Ctx] [Fintype F] [Fintype Rand] [Inhabited Rand] [Fintype Γ] [Nonempty Γ]

omit [∀ x, Nonempty (Y x)] in
theorem bindAdv_hashCom (B : R → Alg (Both Y fun _ : Ctx × F × Rand => Γ) (Option (Γ × (Ctx × F × Rand) × Ctx × F × Rand)))
    {Q : ℕ} (h : ∀ r, (B r).Queries Q) : bindAdv (hashCom Y Ctx F Rand Γ) B ≤ (Q + 2).choose 2 / Fintype.card Γ := by
  let test (r : R) : Alg (Both Y fun _ : Ctx × F × Rand => Γ) Bool := (B r).bind fun
    | none => .ret false
    | some (_, p, p') => .ask (.inr p) fun _ => .ask (.inr p') fun _ => .ret false
  rw [bindAdv, ← Pr_equiv (Equiv.prodComm ..), Pr_prod]
  refine expect_le_of_nonneg (by positivity) fun r _ => le_trans (Pr_mono fun O => ?_)
    (Pr_birthday (test r) ((h r).bind (n := 2) fun o => ?_))
  · rintro ⟨γ, c, x, ω, c', x', ω', e, ne, o, o'⟩
    refine ⟨(c, x, ω), (c', x', ω'), fun e => ne (congrArg (·.2.1) e), ?_, ?_,
      (of_decide_eq_true o).trans (of_decide_eq_true o').symm⟩ <;> simp [test, Alg.queried_bind, e, Alg.queried]
  · rcases o with _ | ⟨_, _, _⟩
    exacts [trivial, fun _ _ => trivial]

theorem hideAdv_hashCom [Zero F] (B : R → Alg (Both (Both Y fun _ : Ctx × F × Rand => Γ) fun _ : Ctx × F => Γ) Bool)
    {Q : ℕ} (h : ∀ r, (B r).Queries Q) : hideAdv (hashCom Y Ctx F Rand Γ) B ≤ Q / Fintype.card Rand := by
  rcases isEmpty_or_nonempty R with _ | _
  · simp only [hideAdv, Pr, univ_eq_empty, expect_empty, sub_self, abs_zero]
    positivity
  let 𝒪 := Oracle (Both Y fun _ : Ctx × F × Rand => Γ)
  let used (ω : 𝒪 × R × Γ) : Finset Rand := ((B ω.2.1).queried (ω.1.both fun _ => ω.2.2)).biUnion fun
    | .inl (.inr p) => {p.2.2}
    | _ => ∅
  let real (v : F → F) (ω : Rand × 𝒪 × R × Γ) : Bool × Option (Ctx × F) :=
    ((B ω.2.2.1).once.run (ω.2.1.both fun p : Ctx × F => ω.2.1 (.inr (p.1, v p.2, ω.1))), (B ω.2.2.1).firstRight ω.2.1)
  let e (v : F → F) (t : Bool × Option (Ctx × F)) (ω : Rand × 𝒪 × R × Γ) : Rand × 𝒪 × R × Γ :=
    match t.2 with
    | none => ω
    | some p => (ω.1, Function.update ω.2.1 (.inr (p.1, v p.2, ω.1)) ω.2.2.2, ω.2.2.1, ω.2.1 (.inr (p.1, v p.2, ω.1)))
  have inj (v t) : Function.Injective (e v t) := Function.Involutive.injective fun ω => by
    obtain ⟨_, _ | p⟩ := t <;> simp [e]
  have agree (v) (ω : Rand × 𝒪 × R × Γ) (good : ω.1 ∉ used ω.2) :
      let t := ((B ω.2.2.1).run (ω.2.1.both fun _ => ω.2.2.2), (B ω.2.2.1).firstRight ω.2.1)
      real v (e v t ω) = t := by
    obtain ⟨ρ, O, r, γ⟩ := ω
    simp only [real, e]
    cases hp : (B r).firstRight O with
    | none => simp only [Alg.run_once_const _ _ γ, hp, Option.elim]
    | some p =>
      have same (x) (hx : .inl x ∈ (B r).queried (O.both fun _ => γ)) :
          Function.update O (.inr (p.1, v p.2, ρ)) γ x = O x :=
        Function.update_of_ne (by rintro rfl; exact good (mem_biUnion.2 ⟨_, hx, by simp⟩)) ..
      simp only [Alg.run_once_const _ _ γ, (B r).firstRight_congr same, hp, Option.elim, Function.update_self]
      refine Prod.ext (Alg.run_congr _ fun x hx => ?_) rfl
      rcases x with x | x
      exacts [same x hx, rfl]
  have := abs_Pr_sub_le_of_program _ (real id) (real fun _ => 0) (e id) (e fun _ => 0) (inj id) (inj fun _ => 0)
    (fun ω => ω.1 ∉ used ω.2) (agree id) (agree fun _ => 0) (·.1 = true)
  simp only [not_not] at this
  refine le_trans (le_of_eq ?_) (this.trans (Pr_mem_set_le used fun ω => ?_))
  · unfold hideAdv
    congr 2 <;> exact (Pr_inst ..).trans (Pr_marginal (B := 𝒪 × Rand × R) (C := Γ) (A := Rand × 𝒪 × R × Γ)
      ⟨fun (ρ, O, r, γ) => ((O, ρ, r), γ), fun ((O, ρ, r), γ) => (ρ, O, r, γ), fun _ => rfl, fun _ => rfl⟩ _).symm
  · refine (card_biUnion_le_card_mul _ _ 1 fun x _ => ?_).trans ((mul_one _).le.trans ((h _).card_queried _))
    rcases x with (x | x) | x <;> simp

/-- A further domain of the oracle does not help against `hashPRF`. -/
theorem prfAdv_hashPRF_left {Z : X' → Type} [Fintype X'] [∀ x, Fintype (Z x)] {Key In V : Type} [Fintype Key]
    [Nonempty Key] [Fintype In] [Fintype V] [Nonempty V]
    (B : R → Alg (Both (Both (Both Y fun _ : Key × In => V) Z) fun _ : In => V) Bool) {Q : ℕ} (h : ∀ r, (B r).Queries Q) :
    prfAdv (fun key x => (hashPRF key x).left) B ≤ Q / Fintype.card Key := by
  let B' (r : Oracle Z × R) : Alg (Both (Both Y fun _ : Key × In => V) fun _ : In => V) Bool := (B r.2).sub fun
    | .inl (.inl x) => .inl x
    | .inl (.inr x) => .ret (r.1 x)
    | .inr x => .inr x
  let split : Oracle (Both (Both Y fun _ : Key × In => V) Z) ≃ Oracle (Both Y fun _ : Key × In => V) × Oracle Z :=
    ⟨fun O => (fun x => O (.inl x), fun x => O (.inr x)), fun O => O.1.both O.2,
      fun O => funext fun x => by cases x <;> rfl, fun _ => rfl⟩
  have run (O g r) : (B' ((split O).2, r)).run ((split O).1.both g) = (B r).run (O.both g) := by
    simp only [B', Alg.run_sub]
    congr 1
    funext x
    rcases x with (x | x) | x <;> rfl
  have move {T : Type} [Fintype T] (p : Oracle (Both Y fun _ : Key × In => V) × T × Oracle Z × R → Prop) :
      Pr p = Pr fun ω : Oracle (Both (Both Y fun _ : Key × In => V) Z) × T × R =>
        p ((split ω.1).1, ω.2.1, (split ω.1).2, ω.2.2) :=
    (Pr_equiv ⟨fun ω => ((split ω.1).1, ω.2.1, (split ω.1).2, ω.2.2), fun ω => (split.symm (ω.1, ω.2.2.1), ω.2.1, ω.2.2.2),
      fun ω => by simp, fun ω => by simp⟩ p).symm
  refine le_trans (le_of_eq ?_) (prfAdv_hashPRF B' fun r => ((h r.2).sub (c := 1) fun x => ?_).mono (mul_one Q).le)
  · unfold prfAdv
    rw [move, move]
    simp only [run]
    rfl
  · rcases x with (x | x) | x
    exacts [.query _, trivial, .query _]

namespace Sharing

variable {Server V Key : Type} [Fintype Server] [Field F] {π : Params Y Server F} [Fintype V] [Fintype Key]
  [Nonempty Key] {PRF : Key → Label π → Alg Y F} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ F}
  {typed : I → D → F}

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype F] [Fintype V] [Fintype Key] [Nonempty Key] in
theorem queries_value (k : Server) (s p : F) (C : V) (key : Name π → Key) {ℓ : Label π} (hk : k ∈ ℓ.1.1) (x : F) :
    (value π k ⟨s, p, C, fun n => if Holds π k n then some (key n) else none⟩ ℓ x).Queries
      ((Fintype.card Server - 1).choose π.f₀ + (π.T - 1)) := by
  have one (st : Stored π V Key) (n) : (eval π st ℓ n).Queries 1 := by
    unfold eval
    split
    exacts [.query _, trivial]
  refine Alg.Queries.mono (.bind' (.each _ (n := fun A => if k ∉ A.1 then 1 else 0) fun A => ?_) fun _ =>
    .map (.each _ (n := fun i => if i ∈ ℓ.1.1.erase k then 1 else 0) fun i => ?_) _) (add_le_add ?_ ?_)
  · split_ifs with h
    · simp only [eval, Holds, h, not_true, ite_false]
      trivial
    · exact one ..
  · split_ifs
    exacts [one .., trivial]
  · rw [← card_univ, ← card_erase_of_mem (mem_univ k), ← card_powersetCard, ← card_filter]
    exact card_le_card_of_injOn Subtype.val (fun A hA => mem_powersetCard.2
      ⟨fun i hi => mem_erase.2 ⟨fun e => (mem_filter.1 hA).2 (e ▸ hi), mem_univ _⟩, A.2⟩) Subtype.val_injective.injOn
  · simp only [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hk, ℓ.1.2, le_refl]

theorem _root_.OneRound.Alg.Queries.bind_map {X α β γ : Type} {Y : X → Type} {A : Alg Y α} {g : α → β} {f : β → Alg Y γ}
    {m n : ℕ} (h : A.Queries m) (hf : ∀ a, (f (g a)).Queries n) : ((A.bind fun a => .ret (g a)).bind f).Queries (m + n) := by
  induction A generalizing m with
  | ret a => exact (hf a).mono (Nat.le_add_left n m)
  | ask x next ih =>
    match m, h with
    | m + 1, h => rw [Nat.add_right_comm]; exact fun y => ih y (h y)

omit [∀ x, Nonempty (Y x)] in
/-- A move of the game `blind` takes at most `T (C(N - 1, f₀) + T)` queries. -/
theorem queries_blind (low : 1 ≤ π.T) (com : ∀ c x ρ, (π.Com.commit c x ρ).Queries 1)
    (test : ∀ c γ x ω, (π.Com.opens c γ x ω).Queries 1) (A : (game π V PRF M C word typed).Adversary) {n : ℕ}
    (hA : ∀ key st, (A key st).Queries n) (qS qH qU) {Y' : X' → Type} {call : ∀ x, Alg Y' (Value π V Key x)}
    (hcall : ∀ x, (call x).Queries 1) {commit : C → ∀ S : Sets Server π.T, S.1 → F → Alg Y' π.Com.Γ}
    (hcommit : ∀ c S k x, (commit c S k x).Queries 1) (draw) : (blind A qS qH qU call commit draw).Queries
      (1 + n * (π.T * ((Fintype.card Server - 1).choose π.f₀ + π.T))) := by
  generalize hN : (Fintype.card Server - 1).choose π.f₀ = N
  have sub {α} {B : Alg (Value π V Key) α} {m} (h : B.Queries m) : (B.sub call).Queries m :=
    (h.sub hcall).mono (mul_one m).le
  have pub {α} {B : Alg Y α} {m} (h : B.Queries m) : (pub π (V := V) (Key := Key) B).Queries m :=
    (h.sub (c := 1) (f := fun x => Alg.query (Y := Value π V Key) (.pub x)) fun _ => .query _).mono (mul_one m).le
  have big : N + π.T ≤ π.T * (N + π.T) := Nat.le_mul_of_pos_left _ low
  obtain ⟨pw, random, ⟨s, cs, cp, key⟩, coins⟩ := draw
  refine .bind_map (hcall (.h₂ (s, word pw))) fun y => .fmap (.play (hA ..) (Scheme.Game.Parties.queries_step _
    (fun x => (hcall x).mono (by omega)) (fun k i a b req => ?_) fun c m now r => ?_) _ _) _
  · cases i with
    | inr => simp only [parties]; split_ifs <;> trivial
    | inl =>
      refine sub ?_
      unfold serve
      split
      · trivial
      · split_ifs with h
        · refine Alg.Queries.mono (.bind' (pub (test ..)) (n := N + (π.T - 1)) fun o => ?_) (by omega)
          split_ifs
          · exact .map (hN ▸ queries_value k _ _ _ key ((h.2.1 k).1 (by simp [*])) _) _
          · trivial
        · trivial
  · cases now with
    | fresh S =>
      refine Alg.Queries.mono (.map (.each _ (n := fun k => if k ∈ S.1 then 1 else 0) fun k => ?_) _) ?_
      · split_ifs
        exacts [.fmap (sub (pub (com ..))) _, .fmap (hcommit ..) _, trivial]
      · simp only [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one, S.2]
        omega
    | asked ℓ y =>
      refine Alg.Queries.mono (.map (.each _ (n := fun k => if k ∈ ℓ.1.1 ∩ M then N + (π.T - 1) else 0) fun k => ?_) _) ?_
      · split_ifs with h
        exacts [sub (hN ▸ queries_value k _ _ _ key (mem_inter.1 h).1 _), trivial]
      · simp only [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
        exact Nat.mul_le_mul ((card_le_card inter_subset_left).trans ℓ.1.2.le) (by omega)
    | done => trivial

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype Server] [Fintype F] [Fintype V] [Fintype Key]
  [Nonempty Key] [Field F] in
theorem queries_ideal (hF : ∀ k ℓ, (PRF k ℓ).Queries 1) (star H₂ f x) :
    (ideal (V := V) PRF M star H₂ f x).Queries 1 := by
  cases x <;> simp only [ideal]
  · exact .query _
  · trivial
  · split_ifs
    exacts [trivial, hF ..]

variable (low : 1 ≤ π.T) (hF : ∀ k ℓ, (PRF k ℓ).Queries 1) (com : ∀ c x ρ, (π.Com.commit c x ρ).Queries 1)
  (test : ∀ c γ x ω, (π.Com.opens c γ x ω).Queries 1) (A : (game π V PRF M C word typed).Adversary) {n : ℕ}
  (hA : ∀ key st, (A key st).Queries n) (qS qH qU : ℕ) (star : Sets Server π.f₀)

include low hF com test hA

omit [∀ x, Nonempty (Y x)] in
theorem queries_keys (r) :
    (keys A qS qH qU star r).Queries (1 + n * (π.T * ((Fintype.card Server - 1).choose π.f₀ + π.T))) := by
  refine .fmap (queries_blind low com test A hA _ _ _ (fun x => ?_) (fun _ _ _ _ => .fmap (com ..).left _) _) _
  cases x <;> dsimp only
  · exact .query _
  · trivial
  · split_ifs
    exacts [.query _, (hF ..).left]

omit [∀ x, Nonempty (Y x)] in
theorem queries_hider (J i r) :
    (hider A qS qH qU star J i r).Queries (1 + n * (π.T * ((Fintype.card Server - 1).choose π.f₀ + π.T))) := by
  refine .fmap (queries_blind low com test A hA _ _ _ (fun x => (queries_ideal hF ..).left) (fun _ _ _ _ => ?_) _) _
  dsimp only
  split
  exacts [.query _, .fmap (com ..).left _]

omit [∀ x, Nonempty (Y x)] in
theorem queries_binder (r) :
    (binder A qS qH qU star r).Queries (1 + n * (π.T * ((Fintype.card Server - 1).choose π.f₀ + π.T))) :=
  .map (queries_blind low com test A hA _ _ _ (queries_ideal hF _ _ _) (fun _ _ _ _ => .fmap (com ..) _) _) _

end Sharing

end OneRound
