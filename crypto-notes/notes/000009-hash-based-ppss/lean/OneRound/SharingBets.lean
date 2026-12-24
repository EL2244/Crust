import OneRound.SharingTest

/-! Step 6 of the proof of Theorem 5(c): the simulation does not read the password or the secret. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

open Scheme.Game

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] [Fintype F] {π : Params Y Server F}
  [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key]
  {PRF : Key → Label π → Alg Y F} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ F}
  {typed : I → D → F} {star : Sets Server π.f₀}

local notation "𝔾" => game π V PRF M C word typed
local notation "𝕎" => World V Key M C D star
local notation "Σ₅" => State (V := V) (M := M) (C := C) PRF word typed

variable (O : Oracle Y) {qS qH qU : ℕ}

def Begun (s : Σ₅) (c : C) : Prop := ∃ now, s.1.client c = some now ∧ ∀ S, now ≠ .fresh S

/-- Two outcomes that the simulation cannot tell apart up to the state `s`. -/
structure Same (s : Σ₅) (ω ω' : 𝕎) : Prop where
  H : ω'.H = ω.H
  f : ω'.f = ω.f
  random : ω'.random = ω.random
  key : ω'.key = ω.key
  CK : ω'.CK = ω.CK
  a : ω'.a = ω.a
  rand : ∀ c, (ω'.coins c).2 = (ω.coins c).2
  secret : ∀ k ∈ M, share π ω'.cs ω'.s k = share π ω.cs ω.s k
  password : ∀ k ∈ M, share π ω'.cp (word ω'.pw) k = share π ω.cp (word ω.pw) k
  typed : ∀ c, Begun s c → ∀ k ∈ M, share π (ω'.coins c).1 (s.2 c ω'.pw) k = share π (ω.coins c).1 (s.2 c ω.pw) k

theorem Begun.step (ω : 𝕎) {s : Σ₅} {c} (h : Begun s c) (x : (𝔾).Move) :
    Begun (ω.step O s x).2 c ∧ (ω.step O s x).2.2 c = s.2 c := by
  obtain ⟨now, h, old⟩ := h
  cases x with
  | advance c' m =>
    simp only [World.step, note, Begun]
    by_cases e : c' = c
    · subst e
      refine ⟨?_, by rw [ite_eq_right]; simpa [h] using old⟩
      by_cases w : s.1.Waits c'
      · rw [Plain.advance_skip _ (.inr w)]; exact ⟨now, h, old⟩
      · rw [Plain.advance_go _ h w]
        cases now <;> simp [Run.moved, World.sim, World.plain]
    · refine ⟨⟨now, ?_, old⟩, by split_ifs <;> simp [Ne.symm e]⟩
      rcases Plain.advance_cases s.1 c' with h' | ⟨_, h', w⟩
      · rwa [Plain.advance_skip _ h']
      · rw [Plain.advance_go _ h' w]; simpa [Run.moved, Ne.symm e] using h
  | start c' S =>
    refine ⟨⟨now, ?_, old⟩, rfl⟩
    simp only [World.step, Plain.step]
    split_ifs with e
    · exact (Function.update_of_ne (by rintro rfl; simp [h] at e) ..).trans h
    · exact h
  | deliver c' k =>
    refine ⟨⟨now, ?_, old⟩, rfl⟩
    simp only [World.step]
    rcases Plain.deliver_cases s.1 c' k with h' | ⟨_, h', w⟩
    · rwa [Plain.deliver_skip _ h']
    · rwa [Plain.deliver_go _ h' w]
  | request | reply => exact ⟨⟨now, by simp only [World.step, Plain.step]; split_ifs <;> exact h, old⟩, rfl⟩
  | _ => exact ⟨⟨now, h, old⟩, rfl⟩

theorem Same.read {ω ω' : 𝕎} {s : Σ₅} {x : (𝔾).Move} (h : Same (ω.step O s x).2 ω ω') :
    Same s ω ω' ∧ ω'.step O s x = ω.step O s x := by
  have before : Same s ω ω' := { h with typed c b := by simpa only [(b.step O ω x).2] using h.typed c (b.step O ω x).1 }
  refine ⟨before, ?_⟩
  simp only [World.step]
  rw [Plain.step_congr (ω.sim PRF word typed O s.2) (ω'.sim PRF word typed O s.2) s.1 x
    (fun y _ _ => by simp only [World.sim, World.plain, h.H, h.f]) (by simp only [World.sim, World.plain, h.CK, h.a])
    fun c m now e hc w => ?_]
  suffices (ω'.sim PRF word typed O s.2).next c m now (s.1.replies c) =
      (ω.sim PRF word typed O s.2).next c m now (s.1.replies c) by
    rw [this]
    simp only [World.sim, World.plain, h.CK, h.random, and_self]
  subst e
  cases now with
  | fresh S =>
    have shares := h.typed c (by simp [World.step, Begun, Plain.advance_go _ hc w, Run.moved, World.sim, World.plain])
    simp only [World.step, note, hc, Option.some.injEq, Client.fresh.injEq, exists_eq', ite_true, Function.update_self] at shares
    have : ω'.requests O c S (typed m ω'.pw) = ω.requests O c S (typed m ω.pw) := by
      simp only [World.requests, h.rand]
      congr! 3 <;> simp +contextual [shares]
    simp only [World.sim, World.plain, this]
  | asked ℓ y =>
    have shares := before.typed c ⟨_, hc, by simp⟩
    have : ω'.Accepts PRF word O ω.CK.1 c ℓ (s.2 c ω'.pw) (s.1.replies c) =
        ω.Accepts PRF word O ω.CK.1 c ℓ (s.2 c ω.pw) (s.1.replies c) := by
      unfold World.Accepts World.base
      rw [h.key, sum_congr rfl (f := fun k => val π ℓ.1.1 _ k _ _ _) fun k hk => by
        rw [h.secret k (mem_inter.1 hk).2, h.password k (mem_inter.1 hk).2, shares k (mem_inter.1 hk).2]]
    simp only [World.sim, World.plain, h.CK]
    congr!
  | done => rfl

omit [Fintype X] [∀ x, Fintype (Y x)] [Fintype Server] [Fintype F] in
theorem share_shift {d : ℕ} (c ψ : Poly F d) (one : ψ.1.eval 0 = 1) {k} (zero : ψ.1.eval (π.point k) = 0) (x y : F) :
    share π (c + (y - x) • ψ) y k = share π c x k := by
  simp [share, one, zero]
  ring

/-- A move completes a label. -/
def Completes (s : (𝔾).Run) (x : (𝔾).Move) (ℓ : Label π) : Prop := ¬ Complete M s.requests ℓ ∧ Complete M (logged O s x) ℓ

theorem Completes.unique {s : (𝔾).Run} {x : (𝔾).Move} {ℓ ℓ'} (h : Completes O s x ℓ) (h' : Completes O s x ℓ') : ℓ = ℓ' := by
  cases x with
  | request k n req =>
    simp only [Completes, logged] at h h'
    split_ifs at h h'
    · exact (h.1 h.2).elim
    · exact (h.2.of_cons h.1).2.symm.trans (h'.2.of_cons h'.1).2
  | _ => exact (h.1 h.2).elim

/-- The weight of a move. -/
noncomputable def weight (s : Σ₅) (x : (𝔾).Move) : ℝ :=
  (if ∃ ℓ, Completes O s.1 x ℓ then (1 : ℝ) / Fintype.card D else 0) +
    if ∃ p h, x = .query (.h₂ p) h then (1 : ℝ) / Fintype.card F else 0

noncomputable def spent (s : Σ₅) : ℝ :=
  #{ℓ : Label π | Complete M s.1.requests ℓ} / Fintype.card D + s.1.hashes / Fintype.card F

theorem card_Bad_le (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (hM : M ⊆ star.1) (s : Σ₅) (x : (𝔾).Move)
    (U : Finset 𝕎) (closed : ∀ ω ∈ U, ∀ ω', Same s ω ω' → ω' ∈ U) : (#{ω ∈ U | ω.Bad O s x} : ℝ) ≤ weight O s x * #U := by
  have few : #M ≤ π.f₀ := (card_le_card hM).trans star.2.le
  obtain ⟨φ₀, one, zero⟩ := exists_vanishing π.f₀ π.point nonzero few
  obtain ⟨ψ, one', zero'⟩ := exists_vanishing (π.T - 1) π.point nonzero (M := M) (by omega)
  obtain ⟨Tests, hT⟩ : ∃ p : 𝕎 → Prop, p = fun ω =>
    ∃ ℓ, Completes O s.1 x ℓ ∧ tested M star (logged O s.1 x) ℓ = word ω.pw := ⟨_, rfl⟩
  obtain ⟨Hits, hH⟩ : ∃ p : 𝕎 → Prop, p = fun ω => ∃ h, x = .query (.h₂ (ω.s, word ω.pw)) h := ⟨_, rfl⟩
  have split : #{ω ∈ U | ω.Bad O s x} ≤ #{ω ∈ U | Tests ω} + #{ω ∈ U | Hits ω} := by
    refine le_trans (card_le_card fun ω => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union]
    simp only [World.Bad, Completes, and_assoc, hT, hH]
    exact fun h => h.2.symm.imp (And.intro h.1) (And.intro h.1)
  rw [weight, add_mul]
  refine (Nat.cast_le.2 split).trans (Nat.cast_add (R := ℝ) _ _ ▸ add_le_add ?_ ?_)
  · split_ifs with h
    · have := card_bad_le (·.pw) (fun (ω : 𝕎) d => { ω with
          pw := d, cp := ω.cp + (word d - word ω.pw) • φ₀
          coins c := ((ω.coins c).1 + (s.2 c d - s.2 c ω.pw) • φ₀, (ω.coins c).2) }) U Tests 1
        (fun ω hω d => closed ω hω _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl,
          fun k hk => share_shift _ _ one (zero k hk) .., fun c _ k hk => share_shift _ _ one (zero k hk) ..⟩)
        (fun _ _ _ => rfl) (fun ω _ d => by ext1 <;> simp [add_assoc, ← add_smul])
        fun ω _ => card_le_one.2 fun d hd d' hd' => by
          obtain ⟨ℓ, h₁, h₂⟩ := hT ▸ (mem_filter.1 hd).2
          obtain ⟨ℓ', h₁', h₂'⟩ := hT ▸ (mem_filter.1 hd').2
          exact word.injective (h₂.symm.trans (h₁.unique O h₁' ▸ h₂'))
      simpa using this
    · rw [filter_false_of_mem fun ω _ h' => h ((hT ▸ h').imp fun _ => And.left)]
      simp
  · split_ifs with h
    · have := card_bad_le (·.s) (fun (ω : 𝕎) v => { ω with s := v, cs := ω.cs + (v - ω.s) • ψ }) U Hits 1
        (fun ω hω d => closed ω hω _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
          fun k hk => share_shift _ _ one' (zero' k hk) .., fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
        (fun _ _ _ => rfl) (fun ω _ d => by ext1 <;> simp [add_assoc, ← add_smul])
        fun ω _ => card_le_one.2 fun v hv v' hv' => by
          obtain ⟨_, h₁⟩ := hH ▸ (mem_filter.1 hv).2
          obtain ⟨_, h₂⟩ := hH ▸ (mem_filter.1 hv').2
          simpa using h₁.symm.trans h₂
      simpa using this
    · rw [filter_false_of_mem fun ω _ h' => h ⟨_, hH ▸ h'⟩]
      simp

theorem spent_step (ω : 𝕎) (s : Σ₅) (x : (𝔾).Move) : spent s + weight O s x ≤ spent (ω.step O s x).2 := by
  have labels : (#{ℓ : Label π | Complete M s.1.requests ℓ} : ℝ) + (if ∃ ℓ, Completes O s.1 x ℓ then 1 else 0) ≤
      #{ℓ : Label π | Complete M (logged O s.1 x) ℓ} := by
    have sub : ({ℓ : Label π | Complete M s.1.requests ℓ} : Finset _) ⊆
        ({ℓ : Label π | Complete M (logged O s.1 x) ℓ} : Finset _) :=
      fun ℓ h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.mono (subset_logged ..)⟩
    split_ifs with h
    · obtain ⟨ℓ, h⟩ := h
      exact_mod_cast card_lt_card ((ssubset_iff_of_subset sub).2 ⟨ℓ, by simpa using h.2, by simpa using h.1⟩)
    · simpa using card_le_card sub
  have hashes : (s.1.hashes : ℝ) + (if ∃ p h, x = .query (.h₂ p) h then 1 else 0) ≤ (ω.step O s x).2.1.hashes := by
    split_ifs with h
    · obtain ⟨p, h, rfl⟩ := h
      simp [World.step, Plain.step, Run.hashes]
    · simpa [World.step] using (Plain.le_step _ s.1 x).2.1
  simp only [spent, weight, step_requests]
  calc _ = (#{ℓ : Label π | Complete M s.1.requests ℓ} + if ∃ ℓ, Completes O s.1 x ℓ then 1 else 0) / (Fintype.card D : ℝ) +
        (s.1.hashes + if ∃ p h, x = .query (.h₂ p) h then 1 else 0) / (Fintype.card F : ℝ) := by split_ifs <;> ring
    _ ≤ _ := by gcongr

theorem spent_le (low : #M < π.T) (s : Σ₅) (h : s.1.Within qS qH qU) :
    spent s ≤ (qS / (π.T - #M) : ℕ) / Fintype.card D + qH / Fintype.card F := by
  have := (card_complete (M := M) s.1.requests).trans (le_trans (le_of_eq (by simp [Run.answers])) h.1)
  have := (Nat.le_div_iff_mul_le (by omega)).2 this
  have := h.2.1
  unfold spent
  gcongr

theorem Pr_bad (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (hM : M ⊆ star.1)
    (A : (game π V PRF M C word typed).Adversary) :
    Pr (fun ω : 𝕎 => (ω.view A ω.CK.1).Ever (ω.step O) (Ok qS qH qU ·.1) (ω.Bad O) (first PRF typed)) ≤
      (qS / (π.T - #M) : ℕ) / Fintype.card D + qH / Fintype.card F := by
  have low : #M < π.T := by have := (card_le_card hM).trans star.2.le; omega
  refine (Pr_ever (fun ω : 𝕎 => ω.view A ω.CK.1) (fun ω => ω.step O) (Ok qS qH qU ·.1) (fun ω => ω.Bad O) (fun _ _ => True)
    Same (weight O) spent _ (first PRF typed) (fun _ => trivial) (fun ω ω' h => ?_)
    (spent_le (qU := qU) low _ (by simp [first, Run.init, Run.Within, Run.answers, Run.hashes])) (fun _ _ _ _ _ => trivial)
    (fun ω ω' s x _ _ h => h.read O) (fun s x U _ => card_Bad_le O high nonzero hM s x U)
    (fun ω s x _ _ => spent_step O ω s x) fun _ s _ ok => spent_le low s ok.1).trans
    (sub_le_self _ (by unfold spent; positivity))
  simp only [World.view, World.stored, h.random, h.CK, h.key]
  congr 1
  funext k
  rw [h.secret k k.2, h.password k k.2]

variable (A : (game π V PRF M C word typed).Adversary)

/-- The last state of the game with uniform functions, stopped at `ok`. -/
noncomputable def World.last (ω : 𝕎) (ok : (𝔾).Run → Prop) : (𝔾).Run :=
  ((ω.view A (ω.H (ω.s, word ω.pw)).1).drive (ω.real PRF word typed O).step ok (.init _)).2

theorem Pr_hit_ok [Nonempty D] [Nonempty V] (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (hM : M ⊆ star.1)
    (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) :
    Pr (fun ω : 𝕎 => Call.h₂ (ω.s, word ω.pw) ∈ (ω.last O A (Ok qS qH qU)).asked) ≤
      (qS / (π.T - #M) : ℕ) / Fintype.card D + qH / Fintype.card F := by
  have : Nonempty 𝕎 := World.equiv.nonempty
  have := Pr_le_of_program
    (fun ω : 𝕎 => (((ω.view A ω.CK.1).drive (ω.step O) (Ok qS qH qU ·.1) (first PRF typed)).2.1.requests, True))
    (fun ω => ((ω.last O A (Ok qS qH qU)).requests, Call.h₂ (ω.s, word ω.pw) ∉ (ω.last O A (Ok qS qH qU)).asked))
    (fun t ω => ω.program PRF word O t.1) (fun t => program_injective O t.1)
    (fun ω => ¬ (ω.view A ω.CK.1).Ever (ω.step O) (Ok qS qH qU ·.1) (ω.Bad O) (first PRF typed))
    (fun ω never => by
      obtain ⟨good, eq⟩ := couple O ω A high nonzero hM typo never
      have last (l) : (ω.program PRF word O l).last O A (Ok qS qH qU) = ((ω.view A ω.CK.1).drive
          ((ω.program PRF word O l).real PRF word typed O).step (Ok qS qH qU) (.init _)).2 := by
        simp only [World.last, World.program, Function.update_self]
        rfl
      simp only [last, eq]
      exact Prod.ext rfl (eq_true good.miss)) Prod.snd
  simp only [and_true] at this
  rw [Pr_not, Pr_not] at this
  linarith [Pr_bad (qS := qS) (qH := qH) (qU := qU) O high nonzero hM A]

theorem last_bound (ω : 𝕎) (h : Bound (ω.last O A (·.Within qS qH qU)).requests) :
    ω.last O A (Ok qS qH qU) = ω.last O A (·.Within qS qH qU) := by
  unfold World.last at h ⊢
  generalize ω.view A _ = B at h ⊢
  generalize Run.init _ = s at h ⊢
  have back (B : Alg _ Bool) (s) :
      s.requests ⊆ (B.drive (ω.real PRF word typed O).step (·.Within qS qH qU) s).2.requests :=
    Alg.drive_inv (bad := fun _ _ => False) (Good := fun t => s.requests ⊆ t.requests)
      (fun t x h _ _ => List.Subset.trans h (by rw [World.real, plain_requests]; exact subset_logged ..)) B s (List.Subset.refl _)
      (Alg.not_ever B s)
  induction B generalizing s with
  | ret a => rfl
  | ask x next ih =>
    simp only [Alg.drive] at h ⊢
    by_cases w : ((ω.real PRF word typed O).step s x).2.Within qS qH qU
    · rw [ite_eq_left w] at h ⊢
      rw [ite_eq_left ⟨w, h.mono (back _ _)⟩, ih _ _ h]
    · rw [ite_eq_right w, ite_eq_right fun h => w h.1]

theorem last_opens (ω : 𝕎) (ok) {k req} (h : (k, req, true) ∈ (ω.last O A ok).requests) :
    ∃ γ, req.ℓ.2 k = some γ ∧ (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω).run O = true :=
  Alg.drive_inv (bad := fun _ _ => False) (Good := fun t : (𝔾).Run => (k, req, true) ∈ t.requests → _)
    (fun t x old _ _ h => by
      rw [World.real, plain_requests] at h
      rcases mem_logged O h with h | ⟨_, -, -, γ, e, -, o⟩
      exacts [old h, ⟨γ, e, o⟩]) _ _ (fun h => by simp [Run.init] at h) (Alg.not_ever _ _) h

/-- Steps 5 and 6. -/
theorem Pr_hit_zero [∀ x, Nonempty (Y x)] [Nonempty D] [Nonempty V] (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0)
    (star : Sets Server π.f₀) (hM : M ⊆ star.1) (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw)
    (A : (game π V PRF M C word typed).Adversary) :
    Pr (fun ((O, r) : Oracle Y × Coins star (game π V PRF M C word typed)) =>
        hit r.2.2 ((zero A qS qH qU star r).run O) = true) ≤
      (qS / (π.T - #M) : ℕ) / Fintype.card D + qH / Fintype.card F + bindAdv π.Com (binder A qS qH qU star) := by
  have run (O) (r : Coins star 𝔾) (CK a) : (zero A qS qH qU star r).run O =
      (World.equiv.symm (r, CK, a)).last O A (·.Within qS qH qU) := run_zero O (World.equiv.symm (r, CK, a)) A qS qH qU hM
  refine le_trans (Pr_mono (p' := fun x : Oracle Y × Coins star 𝔾 => (hit x.2.2.2 ((zero A qS qH qU star x.2).run x.1) = true ∧
    Bound ((zero A qS qH qU star x.2).run x.1).requests) ∨ ¬ Bound ((zero A qS qH qU star x.2).run x.1).requests)
    fun x h => by tauto) ((Pr_or _ _).trans (add_le_add ?_ (Pr_mono fun ⟨O, r⟩ h => ?_)))
  · rw [Pr_prod]
    refine expect_le univ_nonempty fun O _ => le_trans ?_ (Pr_hit_ok (qU := qU) O A high nonzero hM typo)
    rw [← Pr_marginal World.equiv]
    refine Pr_mono fun ω h => ?_
    rw [run O _ ω.CK ω.a] at h
    rw [last_bound O A ω h.2]
    exact of_decide_eq_true h.1
  · have ex : ∃ t : Server × Req π × Req π, (t.1, t.2.1, true) ∈ ((zero A qS qH qU star r).run O).requests ∧
        (t.1, t.2.2, true) ∈ ((zero A qS qH qU star r).run O).requests ∧ t.2.1.ℓ = t.2.2.ℓ ∧ t.2.1.x ≠ t.2.2.x := by
      by_contra no
      exact h fun k a b ha hb e => by_contra fun ne => no ⟨(k, a, b), ha, hb, e, ne⟩
    obtain ⟨h₁, h₂, e, ne⟩ := ex.choose_spec
    have opens {k req} (h : (k, req, true) ∈ ((zero A qS qH qU star r).run O).requests) :=
      last_opens O A _ _ (run O r (Classical.arbitrary _) 0 ▸ h)
    obtain ⟨γ, g, o⟩ := opens h₁
    obtain ⟨γ', g', o'⟩ := opens h₂
    obtain rfl : γ = γ' := Option.some.inj (g.symm.trans (e ▸ g'))
    refine ⟨γ, _, _, _, _, _, _, ?_, ne, o, o'⟩
    simp only [binder, Alg.run_bind', Alg.run_pure, dite_eq_left ex]
    exact congrArg (Option.map _) g

end OneRound.Sharing
