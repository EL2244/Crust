import SeedEngine.Specified.Statement.Dealer
import SeedEngine.Setup.Proof.Hybrid
import SeedEngine.Setup.Proof.Calls
/-! The game with a dealer as a program that asks for the name and the keys of each deal. The deals carry rising numbers. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Deals
open Finset Classical Common
open Function hiding eval
open GyreHelped.Links (eachOf)
open SeedEngine.Keyed (fetch)
open Setup Setup.Setting Setup.Proof Dealing
open Common.Prog (Calls)
open scoped ENNReal

section Numbers
variable {T M Z α β σ τ : Type} {V : Z → Type}

/-- Programs that ask for deals by number, and call an oracle. -/
abbrev Asker (T M : Type) {Z : Type} (V : Z → Type) := Prog ((ℕ × T) ⊕ Z) (Two (fun _ => M) V)

/-- The deals are numbered in turn from `n` on, and each number meets `B`. -/
def Numbered (B : ℕ → Prop) : Asker T M V α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Numbered B (k b) n
  | .ask (.inl y) k, n => y.1 = n ∧ B n ∧ ∀ r, Numbered B (k r) (n + 1)
  | .ask (.inr _) k, n => ∀ r, Numbered B (k r) n

theorem Numbered.below {B : ℕ → Prop} {p : Asker T M V α} {n m d : ℕ} (h : Numbered B p n) (c : p.Calls Sum.isLeft m) (l : n + m ≤ d) :
    Numbered (· < d) p n := by
  induction p generalizing n m with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h b) (c b) l
  | ask x k ih =>
    rcases x with y | z
    · have a : 1 ≤ m := c.1
      exact ⟨h.1, by omega, fun r => ih r (h.2.2 r) (c.2 r) (by show n + 1 + (m - 1) ≤ d; omega)⟩
    · exact fun r => ih r (h r) (c.2 r) l

/-- Two hosts agree along numbered deals until a bad event of the second. -/
theorem numbered_until {h : (x : (ℕ × T) ⊕ Z) → σ → PMF (Two (fun _ => M) V x × σ)}
    {h' : (x : (ℕ × T) ⊕ Z) → τ → PMF (Two (fun _ => M) V x × τ)} {B : ℕ → Prop} {Inv : ℕ → σ → τ → Prop} {Bad : τ → Prop}
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (deal : ∀ n y s t, B n → Inv n s t →
      Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv (n + 1) r.2 r'.2) 1 0 (h (.inl (n, y)) s) (h' (.inl (n, y)) t))
    (hash : ∀ n z s t, Inv n s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv n r.2 r'.2) 1 0 (h (.inr z) s) (h' (.inr z) t))
    {p : Asker T M V Prop} {n s t} (hp : Numbered B p n) (hs : Inv n s t) :
    mean (lawWith h p s) (fun r => ind r.1) ≤ mean (lawWith h' p t) fun r => ind (r.1 ∨ Bad r.2) := by
  induction p generalizing n s t with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono .inl
  | draw μ k ih => simp only [lawWith, mean_bind]; exact mean_mono μ fun b _ => ih b (hp b) hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have bad (r' : Two (fun _ => M) V x × τ) (b : Bad r'.2) : 1 ≤ mean (lawWith h' (k r'.1) r'.2) fun r => ind (r.1 ∨ Bad r.2) :=
      le_mean _ fun u hu => (ind_pos (.inr (lawWith_inv stays _ b u hu))).ge
    rcases x with ⟨_, y⟩ | z
    · obtain ⟨rfl, b, c⟩ := hp
      refine (deal _ y s t b hs _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
      rintro r r' (b | ⟨e, i⟩)
      · exact (mean_ind_le_one _ _).trans (bad r' b)
      · rw [← e]; exact ih r.1 (c _) i
    · refine (hash n z s t hs _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
      rintro r r' (b | ⟨e, i⟩)
      · exact (mean_ind_le_one _ _).trans (bad r' b)
      · rw [← e]; exact ih r.1 (hp _) i

theorem numbered_run {h : (x : (ℕ × T) ⊕ Z) → σ → PMF (Two (fun _ => M) V x × σ)}
    {h' : (x : (ℕ × T) ⊕ Z) → τ → PMF (Two (fun _ => M) V x × τ)} {B : ℕ → Prop} {Inv : ℕ → σ → τ → Prop}
    (deal : ∀ n y s t, B n → Inv n s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Inv (n + 1) r.2 r'.2) 1 0 (h (.inl (n, y)) s) (h' (.inl (n, y)) t))
    (hash : ∀ n z s t, Inv n s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv n r.2 r'.2) 1 0 (h (.inr z) s) (h' (.inr z) t))
    {p : Asker T M V Prop} {n s t} (hp : Numbered B p n) (hs : Inv n s t) :
    mean (lawWith h p s) (fun r => ind r.1) ≤ mean (lawWith h' p t) fun r => ind r.1 := by
  simpa using numbered_until (Bad := fun _ => False) (fun _ _ => False.elim)
    (fun n y s t b i => (deal n y s t b i).mono (fun _ _ => .inr) le_rfl le_rfl)
    (fun n z s t i => (hash n z s t i).mono (fun _ _ => .inr) le_rfl le_rfl) hp hs

variable {Q : Type} {R : Q → Type}
/-- Answers both kinds of calls. -/
def both (make : ℕ → T → Prog Q R M) (hash : (z : Z) → Prog Q R (V z)) : (c : (ℕ × T) ⊕ Z) → Prog Q R (Two (fun _ => M) V c)
  | .inl y => make y.1 y.2
  | .inr z => hash z

/-- Deals are drawn from `μ`, beside a random oracle. -/
def drawn (μ : PMF M) (ν : (z : Z) → PMF (V z)) : (c : (ℕ × T) ⊕ Z) → Tab V → PMF (Two (fun _ => M) V c × Tab V)
  | .inl _, t => μ.map (·, t)
  | .inr z, t => ro ν z t
end Numbers

variable {P : Setup.Setting} (D : Dealing P) {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}

/-- The name and the keys of a deal. -/
abbrev Lot (P : Setup.Setting) := P.Dg × (Dealt P → P.K)
/-- The state of dealer and holders. -/
abbrev St (P : Setup.Setting) := ℕ × (P.Id → Taker P)

/-- The answers of dealer and holders. -/
def desk (make : ℕ → P.Terms → Prog Q R (Lot P)) (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z)) :
    (c : D.Post ⊕ P.Look) → St P → Prog Q R (Two Post.Ans Look.Ans c × St P)
  | .inl c, s => posts D make hash c s
  | .inr c, s => pure (shows D s.2 c, s)

theorem dealing_eq (make : ℕ → P.Terms → Prog Q R (Lot P)) (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z)) (A : D.Network α) :
    Specified.dealing D make hash A = Prod.fst <$> A.serve (desk D make hash) (0, fun _ => .unused) := by
  unfold Specified.dealing
  congr 2

theorem desk_via (make : ℕ → P.Terms → Prog Q R (Lot P)) (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z))
    (g : (x : Q) → Prog Q' R' (R x)) (c s) :
    (desk D make hash c s).via g = desk D (fun n τ => (make n τ).via g) (fun z => (hash z).via g) c s := by
  rcases c with (_ | _ | _ | _) | c
  · rfl
  · simp only [desk, posts, via_ite, via_map, via_pure]
  · rfl
  · simp only [desk, posts, via_map]
  · rfl

/-- Deals and hashes as calls. -/
abbrev asking := desk D (Q := (ℕ × P.Terms) ⊕ D.Hash) (R := Two (fun _ => Lot P) (Hash.Ans D))
  (fun n τ => .ask (.inl (n, τ)) .ret) fun z => .ask (.inr z) .ret
/-- The game with these calls open. -/
def opened (A : D.Network α) : Asker P.Terms (Lot P) (Hash.Ans D) α := Prod.fst <$> A.serve (asking D) (0, fun _ => .unused)

theorem dealing_via (make : ℕ → P.Terms → Prog Q R (Lot P)) (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z)) (A : D.Network α) :
    Specified.dealing D make hash A = (opened D A).via (both make hash) := by
  rw [dealing_eq, opened, via_map, via_serve]
  congr 2
  funext c s
  rw [desk_via]
  congr 1 <;> funext <;> exact (via_call ..).symm

theorem numbered_from (A : D.Network α) (s : St P) : Numbered (fun _ => True) (Prod.fst <$> A.serve (asking D) s) s.1 := by
  induction A generalizing s with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b s
  | ask c k ih =>
    rcases c with (⟨m, i, τ⟩ | ⟨τ, runs⟩ | m | z) | c
    · simp only [Prog.serve, desk, posts]
      split_ifs
      · exact ih _ (s.1, _)
      · exact ih _ s
    · simp only [Prog.serve, desk, posts]
      split_ifs
      · exact ⟨rfl, trivial, fun r => ih _ (s.1 + 1, _)⟩
      · exact ih _ s
    · simp only [Prog.serve, desk, posts]
      split
      · split_ifs
        · exact ih _ s
        · exact ih _ (s.1, _)
      · exact ih _ s
    · exact fun r => ih _ s
    · exact ih _ s
theorem numbered (A : D.Network α) : Numbered (fun _ => True) (opened D A) 0 := numbered_from D A _

theorem opened_deals {A : D.Network α} {d : ℕ} (h : A.Calls (Sum.elim Post.deals fun _ => false) d) : (opened D A).Calls Sum.isLeft d := by
  refine (Nat.one_mul d ▸ Calls.serve (k := 1) (fun c s => ?_) h _).map
  rcases c with (_ | _ | _ | _) | c
  · trivial
  · exact .ite ⟨le_rfl, fun _ => trivial⟩ trivial
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem opened_hashes {A : D.Network α} {q : ℕ} (h : A.Calls (Sum.elim Post.hashes fun _ => false) q) :
    (opened D A).Calls Sum.isRight q := by
  refine (Nat.one_mul q ▸ Calls.serve (k := 1) (fun c s => ?_) h _).map
  rcases c with (_ | _ | _ | _) | c
  · trivial
  · exact .ite ⟨le_rfl, fun _ => trivial⟩ trivial
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial

end SeedEngine.Specified.Proof.Deals
