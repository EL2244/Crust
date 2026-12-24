import OneRound.SharingShift
import OneRound.Plain

/-! Step 5 of the proof of Theorem 5(c): the game with uniform functions, and its simulation with uniform answers. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

open Scheme.Game

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] [Fintype F] {π : Params Y Server F}

section Log
variable (M : Finset Server) (star : Sets Server π.f₀) (l l' : List (Server × Req π × Bool)) (ℓ : Label π)

/-- No server was opened two shares on one label. -/
def Bound : Prop := ∀ k a b, (k, a, true) ∈ l → (k, b, true) ∈ l → a.ℓ = b.ℓ → a.x = b.x

/-- The servers that answered on a label. -/
noncomputable def answered : Finset Server := {k | ∃ req, (k, req, true) ∈ l ∧ req.ℓ = ℓ}

noncomputable def opened (k : Server) : F := if h : ∃ req, (k, req, true) ∈ l ∧ req.ℓ = ℓ then h.choose.x else 0

def Complete : Prop := ℓ.1.1 \ M ⊆ answered l ℓ

/-- The password that a complete label tests. -/
noncomputable def tested : F := ∑ k ∈ ℓ.1.1 \ M, β π ℓ.1.1 k * φ π star.1 k * opened l ℓ k

variable {M star l l' ℓ}

omit [Fintype Server] [Fintype F] in
theorem Bound.opened (h : Bound l) {k req} (hk : (k, req, true) ∈ l) : opened l req.ℓ k = req.x := by
  have ex : ∃ r, (k, r, true) ∈ l ∧ r.ℓ = req.ℓ := ⟨req, hk, rfl⟩
  rw [Sharing.opened, dite_eq_left ex]
  exact h k _ _ ex.choose_spec.1 hk ex.choose_spec.2

omit [Fintype Server] [Field F] [Fintype F] in
theorem Bound.mono (h : Bound l') (sub : l ⊆ l') : Bound l := fun k a b ha hb => h k a b (sub ha) (sub hb)

omit [Field F] [Fintype F] in
theorem Complete.mono (h : Complete M l ℓ) (sub : l ⊆ l') : Complete M l' ℓ := fun k hk => by
  obtain ⟨req, h1, h2⟩ := (mem_filter.1 (h hk)).2
  exact mem_filter.2 ⟨mem_univ _, req, sub h1, h2⟩

omit [Fintype F] in
theorem Complete.tested (h : Complete M l ℓ) (sub : l ⊆ l') (b : Bound l') : tested M star l' ℓ = tested M star l ℓ :=
  sum_congr rfl fun k hk => by
    obtain ⟨req, h1, rfl⟩ := (mem_filter.1 (h hk)).2
    rw [b.opened (sub h1), (b.mono sub).opened h1]

omit [Field F] [Fintype F] in
theorem Complete.of_cons {k req b} (h : Complete M ((k, req, b) :: l) ℓ) (new : ¬ Complete M l ℓ) : b = true ∧ req.ℓ = ℓ := by
  by_contra ne
  refine new fun i hi => ?_
  obtain ⟨r, h1, h2⟩ := (mem_filter.1 (h hi)).2
  rcases List.mem_cons.1 h1 with e | h1
  · obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj e |>.imp id Prod.mk.inj
    exact (ne ⟨rfl, h2⟩).elim
  · exact mem_filter.2 ⟨mem_univ _, r, h1, h2⟩

omit [Field F] [Fintype F] in
/-- Each complete label takes `T - f` answers. -/
theorem card_complete (l : List (Server × Req π × Bool)) :
    #{ℓ : Label π | Complete M l ℓ} * (π.T - #M) ≤ l.countP fun r => r.2.2 := by
  calc _ ≤ ∑ ℓ with Complete M l ℓ, #(answered l ℓ) := by
        refine card_nsmul_le_sum _ _ _ fun ℓ h => le_trans ?_ (card_le_card (mem_filter.1 h).2)
        have := le_card_sdiff M ℓ.1.1
        rwa [ℓ.1.2] at this
    _ ≤ ∑ ℓ, #(answered l ℓ) := sum_le_sum_of_subset (filter_subset _ _)
    _ = #(univ.sigma (answered l)) := (card_sigma _ _).symm
    _ ≤ #(((l.filter fun r => r.2.2).toFinset).image fun r => (⟨r.2.1.ℓ, r.1⟩ : Σ _ : Label π, Server)) := by
        refine card_le_card fun ⟨ℓ, k⟩ h => ?_
        obtain ⟨req, h1, rfl⟩ := (mem_filter.1 (mem_sigma.1 h).2).2
        exact mem_image.2 ⟨(k, req, true), by simpa using h1, rfl⟩
    _ ≤ _ := card_image_le.trans ((List.toFinset_card_le _).trans List.countP_eq_length_filter.ge)

end Log

/-- The tests of line 2. -/
def Passes (O : Oracle Y) (k : Server) (count : ℕ) (replied : Bool) (req : Req π) : Prop :=
  ∃ γ, req.ℓ.2 k = some γ ∧ (replied = false ∧ (∀ i, req.ℓ.2 i ≠ none ↔ i ∈ req.ℓ.1.1) ∧ count < π.B) ∧
    (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω).run O = true

omit [Fintype F] in
theorem run_serve (O : Oracle (Value π V Key)) (k : Server) (st : Stored π V Key) (count replied) (req : Req π) :
    (serve π k st count replied req).run O = if Passes (fun x => O (.pub x)) k count replied req then
      (some (st.C, (value π k st req.ℓ req.x).run O), count + 1, true) else (none, count, true) := by
  unfold serve Passes
  cases req.ℓ.2 k with
  | none => simp
  | some γ =>
    dsimp only
    split_ifs with h h' h'
    · obtain ⟨_, e, -, h'⟩ := h'
      obtain rfl := Option.some.inj e
      simp [pub, h']
    · have : (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω).run (fun x => O (.pub x)) = false := by simpa [h] using h'
      simp [pub, this]
    · exact (h h'.choose_spec.2.1).elim
    · rfl

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key]
  {PRF : Key → Label π → Alg Y F} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ F}
  {typed : I → D → F} {star : Sets Server π.f₀}

variable (V Key M C D star) in
/-- The coins of the game, a value of `H₂` and a table of answers. -/
@[ext (iff := false)] structure World where
  H : F × F → V × V
  f : Subtype (Hidden M star) → Label π → F
  pw : D
  random : V
  s : F
  cs : Poly F (π.T - 1)
  cp : Poly F π.f₀
  key : Name π → Key
  coins : C → Poly F π.f₀ × (Server → π.Com.Rand)
  CK : V × V
  a : Label π → Server → F

local notation "𝔾" => game π V PRF M C word typed
local notation "𝕎" => World V Key M C D star

def World.equiv : 𝕎 ≃ ((F × F → V × V) × (Subtype (Hidden M star) → Label π → F) × D × V ×
    (F × Poly F (π.T - 1) × Poly F π.f₀ × (Name π → Key)) × (C → Poly F π.f₀ × (Server → π.Com.Rand))) ×
    (V × V) × (Label π → Server → F) where
  toFun ω := ((ω.H, ω.f, ω.pw, ω.random, (ω.s, ω.cs, ω.cp, ω.key), ω.coins), ω.CK, ω.a)
  invFun | ((H, f, pw, random, (s, cs, cp, key), coins), CK, a) => ⟨H, f, pw, random, s, cs, cp, key, coins, CK, a⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype 𝕎 := .ofEquiv _ World.equiv.symm

variable (O : Oracle Y) (ω : World V Key M C D star)

variable (word) in
noncomputable def World.stored (C₀ : V) (k : Server) : Stored π V Key :=
  ⟨share π ω.cs ω.s k, share π ω.cp (word ω.pw) k, C₀, fun n => if Holds π k n then some (ω.key n) else none⟩

variable (PRF) in
def World.base (ℓ : Label π) (n : Name π) : F := (PRF (ω.key n) ℓ).run O

variable (PRF word) in
/-- The prescribed value of `k` under the functions `g`. -/
noncomputable def World.value (ℓ : Label π) (g : Subtype (Hidden M star) → F) (k : Server) (x : F) : F :=
  val π ℓ.1.1 (table M star (ω.base PRF O ℓ) g) k (share π ω.cs ω.s k) (share π ω.cp (word ω.pw) k) x

/-- The requests of an honest client. -/
noncomputable def World.requests (c : C) (S : Sets Server π.T) (pw' : F) : Label π × (Server → Option (Req π)) :=
  let x := share π (ω.coins c).1 pw'
  let made (k : Server) : Option (π.Com.Γ × π.Com.Opening) :=
    if k ∈ S.1 then
      if k ∈ M then some ((π.Com.commit (π.ctx S k) (x k) ((ω.coins c).2 k)).run O)
      else some (((π.Com.commit (π.ctx S k) 0 ((ω.coins c).2 k)).run O).1, default)
    else none
  let ℓ : Label π := (S, fun k => (made k).map Prod.fst)
  (ℓ, fun k => (made k).map fun m => ⟨ℓ, if k ∈ M then x k else 0, m.2⟩)

variable (PRF word) in
/-- The test of an honest client, apart from the password. -/
def World.Accepts (C₀ : V) (c : C) (ℓ : Label π) (pw' : F) (replies : Server → Option (V × F)) : Prop :=
  (∀ k ∈ ℓ.1.1, (replies k).map Prod.fst = some C₀) ∧ ∑ k ∈ ℓ.1.1 ∩ M, ((replies k).map Prod.snd).getD 0 =
    ∑ k ∈ ℓ.1.1 ∩ M, val π ℓ.1.1 (ω.base PRF O ℓ) k (share π ω.cs ω.s k) (share π ω.cp (word ω.pw) k)
      (share π (ω.coins c).1 pw' k)

variable (PRF word typed) in
/-- The parties of both games. A client keeps `keep pw'` of its password, and `back` gives it the password and whether it is right. -/
noncomputable def World.plain (CK : V × V) (answer : Server → Req π → F) (keep : F → F) (back : C → F → F × Prop) :
    (𝔾).Plain where
  ask x := (ideal PRF M star ω.H ω.f x).run O
  key := CK.2
  hide _ := ω.random
  serve k n count replied req := match n with
    | .inl _ => if Passes O k count replied req then (some (CK.1, answer k req), count + 1, true) else (none, count, true)
    | .inr _ => if replied = false ∧ count < π.B then (some (CK.1, 0), count + 1, true) else (none, count, true)
  next c m now replies := match now with
    | .fresh S => (.asked (ω.requests O c S (typed m ω.pw)).1 (keep (typed m ω.pw)), (ω.requests O c S (typed m ω.pw)).2, none)
    | .asked ℓ y => (.done, fun _ => none,
        some (if (back c y).2 ∧ ω.Accepts PRF word O CK.1 c ℓ (back c y).1 replies then some CK.2 else none))
    | .done => (.done, fun _ => none, none)

variable (PRF word typed) in
noncomputable def World.real : (𝔾).Plain :=
  ω.plain PRF word typed O (ω.H (ω.s, word ω.pw)) (fun k req => ω.value PRF word O req.ℓ (ω.f · req.ℓ) k req.x) id
    fun _ y => (y, y = word ω.pw)

variable (A : (game π V PRF M C word typed).Adversary) (qS qH qU : ℕ)

theorem run_zero (hM : M ⊆ star.1) : (zero A qS qH qU star (World.equiv ω).1).run O =
    ((A ω.random fun k => ω.stored word (ω.H (ω.s, word ω.pw)).1 k).drive (ω.real PRF word typed O).step
      (·.Within qS qH qU) (.init _)).2 := by
  have value (k C₀ ℓ x) : (value π k (ω.stored word C₀ k) ℓ x).run (fun x => (ideal PRF M star ω.H ω.f x).run O) =
      ω.value PRF word O ℓ (ω.f · ℓ) k x := by
    rw [World.stored, run_value, World.value]
    congr 1
    funext n
    simp only [ideal, table]
    split_ifs <;> rfl
  simp only [zero, blind, World.equiv, Equiv.coe_fn_mk, Alg.run_bind', Alg.run_map, Parties.run_play, Alg.run_sub, setup,
    Alg.run_pure, h₂, Alg.run_query]
  congr 3
  refine Plain.ext rfl ?_ ?_ rfl rfl
  · funext k n count replied req
    cases n with
    | inl n =>
      simp only [Parties.plain, parties, Alg.run_sub, run_serve, World.real, World.plain]
      rw [← value]
      rfl
    | inr n => simp only [Parties.plain, parties, World.real, World.plain]; split_ifs <;> rfl
  · funext c m now replies
    cases now with
    | fresh S =>
      simp only [Parties.plain, parties, World.real, World.plain, World.requests, Alg.run_bind', Alg.run_each, Alg.run_pure]
      have (k : Server) : (if h : k ∈ S.1 then if k ∈ M then some <$> (pub π (V := V) (Key := Key) (π.Com.commit (π.ctx S k)
          (share π (ω.coins c).1 (typed m ω.pw) k) ((ω.coins c).2 k))).sub (ideal PRF M star ω.H ω.f)
          else (fun γ => some (γ, default)) <$> Prod.fst <$> π.Com.commit (π.ctx S k) 0 ((ω.coins c).2 k) else pure none).run O =
          if k ∈ S.1 then if k ∈ M then some ((π.Com.commit (π.ctx S k) (share π (ω.coins c).1 (typed m ω.pw) k)
            ((ω.coins c).2 k)).run O) else some (((π.Com.commit (π.ctx S k) 0 ((ω.coins c).2 k)).run O).1, default)
          else none := by
        split_ifs <;> simp [pub, ideal]
      simp only [this, id]
    | asked ℓ y =>
      simp only [Parties.plain, parties, World.real, World.plain, World.Accepts, Alg.run_bind', Alg.run_each, Alg.run_pure,
        Alg.run_ite, Alg.run_sub, sum_ite_mem, univ_inter]
      rw [sum_congr rfl (s₂ := ℓ.1.1 ∩ M) (f := fun k => val π ℓ.1.1 (ω.base PRF O ℓ) k _ _ _) fun k hk =>
        ((value k (ω.H (ω.s, word ω.pw)).1 ℓ _).trans (val_table_corrupt hM (mem_inter.1 hk).2 ..)).symm]
      congr!
    | done => rfl

end OneRound.Sharing
