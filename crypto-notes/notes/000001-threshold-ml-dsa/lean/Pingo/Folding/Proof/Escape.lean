import Pingo.Folding.Proof.Logs

/-! # A false proof with `Δ = 0` has a call that turns a false claim into a true one

With no clash, each digest in a log ends at most one chain, so it stands for one first call and, given the system of this
call, for one claim. A new call *escapes* if its coins turn the false claim of its digest into a true one. This has chance at
most `2ε`, and a false proof with `Δ = 0` needs it. -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal
variable {S : Shape} {F : Type} [Field F]

/-- The masks as a sequence. -/
def spread {n : ℕ} (μ : Fin n → F × F) (l : ℕ) : F × F := if h : l < n then μ ⟨l, h⟩ else 0

/-- The entry of a level. -/
def lev (l : ℕ) (h : S.Digest) (v : F × F) (h' : S.Digest) (s : F) : Entry S F := ⟨.level l h v, (h', s)⟩

/-- A chain of new calls in the log ends at the digest. The state holds the level, the count of levels left, the first input
with the log before its call, and the claim for each system. -/
inductive Reach (L : Log S F) : S.Digest → ℕ × ℕ × (Log S F × S.In) × (System F S.m S.n → Triple F) → Prop
  | first {B y h w} : Enters L B ⟨.first y, (h, w)⟩ → Reach L h (0, S.n, (B, y), fun E => E.claim w)
  | level {A l r h o c v h' s} : Reach L h (l, r + 1, o, c) → Enters L A ⟨.level l h v, (h', s)⟩ →
      Reach L h' (l + 1, r, o, fun E => step (2 ^ r) s v (spread E.mask l) (c E))

theorem Reach.mono {L L' : Log S F} {h st} (x : Reach L h st) (l : L <:+ L') : Reach L' h st := by
  induction x with
  | first e => exact .first (e.mono l)
  | level _ e ih => exact .level ih (e.mono l)

theorem Reach.unique {L : Log S F} (hC : ¬ Clash L) {h st} (x : Reach L h st) : ∀ {st'}, Reach L h st' → st = st' := by
  induction x with
  | first e =>
    intro st' y
    cases y with
    | first e' => obtain ⟨a, rfl⟩ := enters_unique hC e e' rfl rfl; cases a; rfl
    | level _ e' => cases (enters_unique hC e e' rfl rfl).1
  | level _ e ih =>
    intro st' y
    cases y with
    | first e' => cases (enters_unique hC e e' rfl rfl).1
    | level y e' => obtain ⟨a, rfl⟩ := enters_unique hC e e' rfl rfl; cases a; cases ih y; rfl

/-- The first input of a chain that ends at the digest, with the log before its call. -/
def root (A : Log S F) (h : S.Digest) : Option (Log S F × S.In) :=
  if x : ∃ st, Reach A h st then some x.choose.2.2.1 else none

theorem Reach.root {A : Log S F} (hC : ¬ Clash A) {h st} (x : Reach A h st) : root A h = some st.2.2.1 := by
  have e : ∃ st, Reach A h st := ⟨st, x⟩
  rw [Folding.root, dif_pos e, e.choose_spec.unique hC x]

/-- The first input behind a call under fold, after the log `A`. -/
def origin (A : Log S F) : Call S F → Option (Log S F × S.In)
  | .first y => some (A, y)
  | .level _ h _ => root A h
  | .last h _ => root A h
  | _ => none

/-- For the system `E`, the call after the log `A` turns a false claim into a true one. -/
def escapes (E : System F S.m S.n) (A : Log S F) : Entry S F → Prop
  | ⟨.first _, a⟩ => ¬ E.Holds ∧ (E.claim (Prod.snd a)).Holds (2 ^ S.n)
  | ⟨.level l h v, a⟩ => ∃ r o c, Reach A h (l, r + 1, o, c) ∧ ¬ (c E).Holds (2 ^ (r + 1)) ∧
      (step (2 ^ r) (Prod.snd a) v (spread E.mask l) (c E)).Holds (2 ^ r)
  | ⟨.last h x, γ⟩ => ∃ l o c, Reach A h (l, 0, o, c) ∧ ¬ (c E).Holds 1 ∧ close x γ (c E) = 0
  | _ => False

theorem mean_escapes (two : (2 : F) ≠ 0) {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {ε : ℝ≥0∞}
    (hν : ∀ a, ν a ≤ ε) (E : System F S.m S.n) {A : Log S F} (hC : ¬ Clash A) (c : Call S F) :
    mean (answers D ν O c) (fun a => ind (escapes E A ⟨c, a⟩)) ≤ c.counts.toNat * (2 * ε) := by
  have dbl : ε ≤ 2 * ε := by rw [two_mul]; exact le_self_add
  rcases c with y | ⟨l, h, v⟩ | ⟨h, x⟩ | u | z
  · refine (mean_first D ν O y _).le.trans (mean_le _ fun d _ => ?_)
    simp only [escapes, Call.counts, Bool.toNat_true, Nat.cast_one, one_mul]
    by_cases e : E.Holds
    · simp [e]
    · simpa [e] using ((weights E).2.2 e ν ε hν).trans dbl
  · refine (mean_level D ν O l h v _).le.trans (mean_le _ fun d _ => ?_)
    simp only [escapes, Call.counts, Bool.toNat_true, Nat.cast_one, one_mul]
    by_cases e : ∃ r o c, Reach A h (l, r + 1, o, c) ∧ ¬ (c E).Holds (2 ^ (r + 1))
    · obtain ⟨r, o, c, x, n⟩ := e
      refine le_trans (mean_ind_mono _ fun s _ ⟨r', o', c', x', _, y⟩ => ?_)
        ((level two (2 ^ r) (c E) (by rwa [← pow_succ']) v (spread E.mask l)).2 ν ε hν)
      cases x.unique hC x'
      exact y
    · exact mean_le _ fun s _ => (ind_neg fun ⟨r, o, c, x, n, _⟩ => e ⟨r, o, c, x, n⟩).le.trans zero_le
  · simp only [escapes, Call.counts, Bool.toNat_true, Nat.cast_one, one_mul]
    by_cases e : ∃ l o c, Reach A h (l, 0, o, c) ∧ ¬ (c E).Holds 1
    · obtain ⟨l, o, c, y, n⟩ := e
      refine le_trans (mean_ind_mono _ fun γ _ ⟨l', o', c', y', _, z⟩ => ?_) (((last (c E) n x).2 ν ε hν).trans dbl)
      cases y.unique hC y'
      exact z
    · exact mean_le _ fun s _ => (ind_neg fun ⟨l, o, c, y, n, _⟩ => e ⟨l, o, c, y, n⟩).le.trans zero_le
  all_goals simp [escapes]

/-- Some new call of the log has the origin `o` and escapes for the system `E`. -/
def Esc (E : System F S.m S.n) (o : Log S F × S.In) (L : Log S F) : Prop :=
  ∃ A e, Enters L A e ∧ origin A e.1 = some o ∧ escapes E A e

theorem Enters.clean {L A : Log S F} {e : Entry S F} (h : Enters L A e) (hC : ¬ Clash L) : ¬ Clash A :=
  fun x => hC (x.mono ((List.suffix_cons _ _).trans h.1))

theorem esc_levels {L : Log S F} (hC : ¬ Clash L) (hS : Single L) (x γ : F) (E : System F S.m S.n) (o : Log S F × S.In) :
    ∀ (r l : ℕ) (h : Fin (r + 1) → S.Digest) (v : Fin r → F × F) (s : Fin r → F) (c : System F S.m S.n → Triple F)
      (A : Log S F) (e : Entry S F),
      Enters L A e → gives e = some (h 0) → (∀ h' v', e.1 ≠ .level l h' v') → Reach (e :: A) (h 0) (l, r, o, c) →
      (∀ i : Fin r, lev (l + i) (h i.castSucc) (v i) (h i.succ) (s i) ∈ L) → ⟨.last (h (Fin.last r)) x, γ⟩ ∈ L →
      ¬ (c E).Holds (2 ^ r) → point r v s x γ (fun i => spread E.mask (l + i)) (c E) = 0 → Esc E o L
  | 0, l, h, v, s, c, A, e, he, g, _, re, _, la, n, z => by
    obtain ⟨A', he'⟩ := exists_enters hS la
    have re' := re.mono (enters_after hC he he' g rfl (by obtain ⟨_ | _ | _ | _ | _, a⟩ := e <;> simp_all [gives]))
    exact ⟨A', _, he', re'.root (he'.clean hC), l, o, c, re', n, z⟩
  | r + 1, l, h, v, s, c, A, e, he, g, ne, re, lv, la, n, z => by
    obtain ⟨A', he'⟩ := exists_enters hS (show lev l (h 0) (v 0) (h 1) (s 0) ∈ L from lv 0)
    have re' := re.mono (enters_after hC he he' g rfl (ne _ _))
    by_cases t : (step (2 ^ r) (s 0) (v 0) (spread E.mask l) (c E)).Holds (2 ^ r)
    · exact ⟨A', _, he', re'.root (he'.clean hC), r, o, c, re', n, t⟩
    · refine esc_levels hC hS x γ E o r (l + 1) (Fin.tail h) (Fin.tail v) (Fin.tail s) _ A' _ he' rfl
        (fun h' v' e => by simp [lev] at e) (.level (re'.mono (List.suffix_cons _ _)) he'.self) (fun i => ?_) la t ?_
      · have := lv i.succ
        rwa [Fin.val_succ, ← add_assoc, add_right_comm] at this
      · have e : (fun i : Fin r => spread E.mask (l + 1 + i)) = Fin.tail fun i : Fin (r + 1) => spread E.mask (l + i) :=
          funext fun i => by simp only [Fin.tail, Fin.val_succ]; congr 1; omega
        rw [e]
        exact z

/-- With no clash, a false proof with `Δ = 0` has a call that escapes. -/
theorem esc_of_chain {L B : Log S F} (hC : ¬ Clash L) (hS : Single L) {π : Proof S F} {c : Coins S F} (ch : Chain L π c)
    (he : Enters L B ⟨.first π.y, (c.h 0, c.w)⟩) {E : System F S.m S.n} (n : ¬ E.Holds) (z : delta E π c = 0) :
    Esc E (B, π.y) L := by
  by_cases t : (E.claim c.w).Holds (2 ^ S.n)
  · exact ⟨B, _, he, rfl, n, t⟩
  · refine esc_levels hC hS π.x c.γ E _ S.n 0 c.h π.v c.s _ B _ he rfl (fun _ _ e => by cases e)
      (.first he.self) (fun i => by rw [zero_add]; exact ch.2.1 i) ch.2.2 t ?_
    have e : (fun i : Fin S.n => spread E.mask (0 + i)) = E.mask := funext fun i => by simp [spread]
    rw [e]
    exact z

end Pingo.Folding
