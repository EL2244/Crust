import OneRound.HashCommit
import OneRound.Play

/-! Cases that pin down the one-round protocol of Sharing.lean, line by line of Figure 2, and the primitives of
HashCommit.lean. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Pins.Sharing

open OneRound.Sharing

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] (π : Params Y Server F)
  (O : Oracle (Value π V Key))

/-! ### Algebra -/

omit [Fintype Server] in
/-- A share is the value at the server's point of the polynomial `c - c(0) + x`. -/
theorem share_eval {d} (c : Poly F d) (x k) :
    share π c x k = (c.1 - .C (c.1.eval 0) + .C x).eval (π.point k) := by simp [share]

omit [Fintype Server] in
/-- The Lagrange weight at 0 among three servers, and the polynomial that is 1 at 0 and vanishes on two servers. -/
theorem weights {i j k : Server} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    β π {k, i, j} k = π.point i / (π.point i - π.point k) * (π.point j / (π.point j - π.point k)) ∧
      φ π {i, j} k = (1 - π.point k / π.point i) * (1 - π.point k / π.point j) := by
  rw [β, erase_insert (by simp [ik.symm, jk.symm]), φ, prod_pair ij, prod_pair ij]
  exact ⟨rfl, rfl⟩

omit [Fintype Server] [Field F] in
/-- A server holds `κ_A` if it is outside `A`, and `μ_ij` if it is one of the two different servers `i` and `j`. -/
theorem holds (k i j : Server) (A) :
    (Holds π k (.inl A) ↔ k ∉ A.1) ∧ (Holds π k (.inr s(i, j)) ↔ (k = i ∨ k = j) ∧ i ≠ j) := by simp [Holds]

/-! ### Set-up and servers -/

omit [Fintype Server] in
/-- The key and the check value are the two halves of `H₂(s, pw)`. A server keeps its shares of `s` and of the password
and the keys that it holds. -/
theorem setup_values (pw s cs cp key k n) : let r := (setup π pw (s, cs, cp, key)).run O
    r.1 = (O (.h₂ (s, pw))).2 ∧ (r.2 k).C = (O (.h₂ (s, pw))).1 ∧ (r.2 k).s = share π cs s k ∧ (r.2 k).p = share π cp pw k ∧
      (r.2 k).key n = if Holds π k n then some (key n) else none := by
  simp [setup, h₂]

omit [Fintype Server] in
theorem eval_cases (st : Stored π V Key) (ℓ n) :
    (st.key n = none → (eval π st ℓ n).run O = 0) ∧ ∀ key, st.key n = some key → (eval π st ℓ n).run O = O (.prf n key ℓ) :=
  ⟨fun h => by simp [eval, h], fun _ h => by simp [eval, h, prf]⟩

/-- Line 3: `r_k = β_k (s_k + a_k (p_k - x_k)) + ζ_k`, where `ζ_k` adds the pair values with later members of the set and
subtracts those with earlier ones. -/
theorem value_eq (k) (st : Stored π V Key) (ℓ x) : let f n := (eval π st ℓ n).run O
    (value π k st ℓ x).run O =
      β π ℓ.1.1 k * (st.s + (∑ A : Sets Server π.f₀, if k ∈ A.1 then 0 else φ π A.1 k * f (.inl A)) * (st.p - x)) +
        ∑ i ∈ ℓ.1.1, if π.index k < π.index i then f (.inr s(i, k)) else if i = k then 0 else - f (.inr s(i, k)) := by
  simp only [value, Alg.run_bind', Alg.run_each, Alg.run_pure, Alg.run_ite, sum_filter, ← sum_sub_distrib, ite_not]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  by_cases e : i = k
  · simp [e]
  · have : π.index i ≠ π.index k := π.index.injective.ne e
    simp only [mem_erase, ne_eq, e, not_false_eq_true, hi, and_self, ite_true, ite_false]
    split_ifs <;> first | omega | simp

/-- Lines 2 and 3: the server answers once in a session, on a label with strings for exactly the members of its set, below
the cap and if its commitment opens under its context. Only an answer is counted, and any request ends the session. -/
theorem serve_cases (k) (st : Stored π V Key) (count replied) (req : Req π) :
    (serve π k st count replied req).run O =
      if replied = false ∧ (∀ i, i ∈ req.ℓ.1.1 ↔ (req.ℓ.2 i).isSome) ∧ count < π.B ∧ ∃ γ, req.ℓ.2 k = some γ ∧
          (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω).run (fun x => O (.pub x)) = true
      then (some (st.C, (value π k st req.ℓ req.x).run O), count + 1, true) else (none, count, true) := by
  have form : (∀ i, req.ℓ.2 i ≠ none ↔ i ∈ req.ℓ.1.1) ↔ ∀ i, i ∈ req.ℓ.1.1 ↔ (req.ℓ.2 i).isSome := by
    simp only [Option.isSome_iff_ne_none, iff_comm]
  unfold serve
  cases req.ℓ.2 k with
  | none => simp
  | some γ =>
    simp only [form, Option.some.injEq, exists_eq_left', ← and_assoc]
    by_cases h : (replied = false ∧ ∀ i, i ∈ req.ℓ.1.1 ↔ (req.ℓ.2 i).isSome) ∧ count < π.B
    · cases e : (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω).run fun x => O (.pub x) <;> simp [h, pub, e]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]; rfl

/-! ### Clients -/

variable (S : Sets Server π.T) (pw : F) (coins) (replies : Server → Option (V × F))

/-- Line 1: each member gets the label, its share of the typed password and the opening of its commitment. -/
theorem next_fresh : let made k := (π.Com.commit (π.ctx S k) (share π coins.1 pw k) (coins.2 k)).run fun x => O (.pub x)
    let ℓ : Label π := (S, fun k => if k ∈ S.1 then some (made k).1 else none)
    (next π (.fresh S) pw coins replies).run O =
      (.asked ℓ pw, fun k => if k ∈ S.1 then some ⟨ℓ, share π coins.1 pw k, (made k).2⟩ else none, none) := by
  simp [next, Alg.run_ite, pub, apply_ite (Option.map _)]

/-- Line 4: if all members send the same `C`, the client hashes the sum of their values with the password of line 1 and
compares the check values. -/
theorem next_equal (hT : 1 ≤ π.T) (γ typed C) (r : Server → F) (h : ∀ k ∈ S.1, replies k = some (C, r k)) :
    let y := O (.h₂ (∑ k ∈ S.1, r k, typed))
    (next π (.asked (S, γ) typed) pw coins replies).run O =
      (.done, fun _ => none, some (if y.1 = C then some y.2 else none)) := by
  have ex : ∃ C, ∀ k ∈ S.1, (replies k).map Prod.fst = some C := ⟨C, fun k hk => by simp [h k hk]⟩
  obtain ⟨k, hk⟩ := card_pos.1 (hT.trans_eq S.2.symm)
  have same : ex.choose = C := by simpa [h k hk, eq_comm] using ex.choose_spec k hk
  have sum : ∑ k ∈ S.1, ((replies k).map Prod.snd).getD 0 = ∑ k ∈ S.1, r k := sum_congr rfl fun k hk => by simp [h k hk]
  simp only [next, ex, ↓reduceDIte, same, sum]
  by_cases e : (O (.h₂ (∑ k ∈ S.1, r k, typed))).1 = C <;> simp [h₂, e]

/-- Line 4: a refusal or two different check values give `⊥`. A finished client does nothing. -/
theorem next_unequal (γ typed) {k k'} (hk : k ∈ S.1) (hk' : k' ∈ S.1)
    (h : replies k = none ∨ (replies k).map Prod.fst ≠ (replies k').map Prod.fst) :
    (next π (.asked (S, γ) typed) pw coins replies).run O = (.done, fun _ => none, some none) ∧
      (next π .done pw coins replies).run O = (.done, fun _ => none, none) := by
  refine ⟨?_, rfl⟩
  simp only [next]
  rw [dite_eq_right]
  · rfl
  · rintro ⟨C, all⟩
    rcases h with h | h
    · simpa [h] using all k hk
    · exact h ((all k hk).trans (all k' hk').symm)

/-! ### The scheme and its oracle -/

/-- The adversary may query all but the PRF under a named key, queries to `H₂` count, every request is of the last round,
servers start without answers, and the channels show the label. -/
theorem scheme_fields [Fintype F] [Fintype Key] [Nonempty Key] (x q n key ℓ req) : let P := scheme π V Key
    (P.Public (.pub x) ∧ P.Public (.h₂ q) ∧ ¬ P.Public (.prf n key ℓ)) ∧
    (¬ P.Counted (.pub x) ∧ P.Counted (.h₂ q) ∧ ¬ P.Counted (.prf n key ℓ)) ∧
    P.Last req ∧ P.state = 0 ∧ P.session = false ∧ P.start S = .fresh S ∧ P.shown req = req.ℓ := by
  simp

/-- The scheme runs these parties. The polynomials have degrees at most `T - 1` for `s` and `f₀` for passwords. -/
theorem scheme_parties [Fintype F] [Fintype Key] [Nonempty Key] : let P := scheme π V Key
    P.setup = setup π ∧ P.serve = serve π ∧ P.next = next π ∧
      P.Coins₀ = (F × Poly F (π.T - 1) × Poly F π.f₀ × (Name π → Key)) ∧ P.Coins = (Poly F π.f₀ × (Server → π.Com.Rand)) ∧
      ∀ d p, p ∈ Poly F d ↔ p.natDegree ≤ d :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun d p => ⟨fun h => Poly.natDegree_le d ⟨p, h⟩, fun h => Polynomial.mem_degreeLT.2 <|
    Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)⟩⟩

theorem game_fields [Fintype F] [Fintype Key] [Nonempty Key] [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] {C D I : Type}
    [Fintype C] [Fintype D] (PRF : Key → Label π → Alg Y F) (M) (word : D ↪ F) (typed : I → D → F) :
    let G := game π V PRF M C word typed
    G.M = M ∧ G.word = word ∧ G.typed = typed ∧ G.oracle = oracle π PRF := ⟨rfl, rfl, rfl, rfl⟩

omit [Fintype Server] [Field F] in
theorem oracle_values (PRF : Key → Label π → Alg Y F) (R : Oracle Y) (H₂ : F × F → V × V) (x q n key ℓ) :
    oracle π PRF (R, H₂) (.pub x) = R x ∧ oracle π PRF (R, H₂) (.h₂ q) = H₂ q ∧
      oracle π PRF (R, H₂) (.prf n key ℓ) = (PRF key ℓ).run R := ⟨rfl, rfl, rfl⟩

/-! ### Primitives from the random oracle -/

section
variable {Ctx F Rand Γ : Type} [Fintype Rand] [Inhabited Rand] [Fintype Γ]

/-- The commitment is the hash of context, value and coins, and an opening is tested by the same hash. -/
theorem hashCom_values (R : Oracle Y) (H : Ctx × F × Rand → Γ) (c x ω γ) :
    ((hashCom Y Ctx F Rand Γ).commit c x ω).run (R.both H) = (H (c, x, ω), ω) ∧
      (((hashCom Y Ctx F Rand Γ).opens c γ x ω).run (R.both H) = true ↔ H (c, x, ω) = γ) :=
  ⟨rfl, decide_eq_true_iff⟩

omit [Fintype Server] in
theorem hashed_fields {T} (f₀ B index point) (ctx : Sets Server T → Server → Ctx) :
    let π := hashed (F := F) Y Rand Γ Key f₀ B index point ctx
    π.T = T ∧ π.f₀ = f₀ ∧ π.B = B ∧ π.index = index ∧ π.point = point ∧ π.ctx = ctx ∧ π.Com = hashCom _ Ctx F Rand Γ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [Fintype Server] [Fintype Rand] [Inhabited Rand] [Fintype Γ] in
theorem domainPRF_value {T} (R : Oracle Y) (H : Key × Sets Server T × (Server → Option Γ) → F) (H' : Ctx × F × Rand → Γ)
    (key ℓ) : (domainPRF key ℓ).run (Oracle.both (R.both H) H') = H (key, ℓ) := rfl

end

end OneRound.Pins.Sharing
