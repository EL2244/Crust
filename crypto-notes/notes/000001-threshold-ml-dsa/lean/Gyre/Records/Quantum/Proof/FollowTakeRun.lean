import Gyre.Records.Quantum.Proof.FollowPass
import Gyre.Records.Quantum.Proof.FollowGiftTools
/-! # The move take on fixed tables, in game 3, on the shadow and in the late game -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {bk : Book p.N π}

/-- The statement on a vector of shares. -/
def shareNode (T : Table p π) (x : Proc p π) (b : Batch p π) (V : Seen p) (v : List Fq) : Node p π :=
  .statement (if (place Γ H E x).2 then 3 + opens (x.plan Γ H E b V) V.rest else 2) b.sid V.V (T.hash (.body v))
def shareD (T : Table p π) (x : Proc p π) (b : Batch p π) (V : Seen p) (P : List (Poly p)) (i : Party p) : Digest :=
  T.hash (shareNode Γ H E T x b V (P.map (x.duty.who.com.at · i)))
/-- A process after an event. -/
def went (T : Table p π) (x : Proc p π) (V : Seen p) (e : Event p) : Proc p π :=
  { x with seen := some ⟨V.D, V.rest ++ [e], T.hash (.next V.V e)⟩ }
def lwent (T : Table p π) (y : Late.Proc (kinds p π)) (V : Late.Seen (kinds p π)) (e : Event p) : Late.Proc (kinds p π) :=
  { y with seen := some { V with rest := V.rest ++ [e], V := T.hash (.next V.V e) } }
/-- The key that an opening stores. -/
def storeOf (c : Plan Fq) (o : List Fq) : Option (Rho × Vec 6 Fq × Vec 5 Fq) := match c with
  | .show _ _ k => match k o with | .store rho t s1 => some (rho, t, s1) | _ => none
  | _ => none
def nameOf (T : Table p π) (sid V : Digest) (o : List Fq) (k : Rho × Vec 6 Fq × Vec 5 Fq) : Node p π :=
  .name sid (T.hash (.next V (.shown o))) (T.hash (.key k.1 k.2.1))
def TakeOk (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π) (bk : Book p.N π) (x : Proc p π) (b : Batch p π)
    (V : Seen p) (P : List (Poly p)) (τ : Proofs p π) : Prop :=
  (∃ v note k, (place Γ H E x).1 = .show v note k ∧ P.length = v.length) ∧ (∀ c ∈ P, x.duty.who.com.cut c = c) ∧
    shareD Γ H E T x b V P x.party ∈ x.said ∧ 2 * x.duty.who.com.f + 1 ≤ #(insert x.party (validV T z ν inlaid enc m bk x b (shareD Γ H E T x b V P) τ))
/-- What is public of the share that a key generation stores. -/
def born (T : Table p π) (x : Proc p π) (b : Batch p π) (V : Seen p) (o : List Fq) (k : Rho × Vec 6 Fq × Vec 5 Fq) : Held p π :=
  ⟨x.party, T.hash (nameOf T b.sid V.V o k), k.1, k.2.1, x.duty.who, x.duty.purpose, x.duty.committee, T.hash (nameOf T b.sid V.V o k),
    x.duty.who.com.Fit⟩
def took (T : Table p π) (s : State p π) (n : ℕ) (x : Proc p π) (b : Batch p π) (V : Seen p) (o : List Fq) : State p π :=
  { s with
    procs := s.procs.set n (went T x V (.shown o))
    disk := s.disk ++ (storeOf (place Γ H E x).1 o).toList.map fun k => (born T x b V o k, k.2.2) }
def takeNodes (T : Table p π) (x : Proc p π) (b : Batch p π) (V : Seen p) (P : List (Poly p)) (ok : Prop) : Set (Node p π) :=
  {y | (∃ i, y = .body (P.map (x.duty.who.com.at · i)) ∨ y = shareNode Γ H E T x b V (P.map (x.duty.who.com.at · i))) ∨
    ok ∧ ∃ k ∈ storeOf (place Γ H E x).1 (P.map (· 0)), y = .key k.1 k.2.1 ∨ y = nameOf T b.sid V.V (P.map (· 0)) k}
theorem drive_take [Inhabited π.kem.EK] (keys : Public p.N π) (n P τ) (s : State p π) : drive enc mat Γ H E keys (.take n P τ) s =
    match s.procs[n]? with
    | some x => x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E n x b (.take n P τ) s
    | none => pure ({}, s) := by
  cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hp] <;> rfl
theorem gives_shares (x : Proc p π) (b V) (P : List (Poly p)) : Gives T z ν inlaid m bk
    (each p.N fun i => sharing (place Γ H E x).2 (opens (x.plan Γ H E b V) V.rest) b.sid V.V (P.map (x.duty.who.com.at · i))) (shareD Γ H E T x b V P)
    {y | ∃ i, y = .body (P.map (x.duty.who.com.at · i)) ∨ y = shareNode Γ H E T x b V (P.map (x.duty.who.com.at · i))} :=
  (Gives.each fun i => gives_sharing _ _ _ _ _).mono rfl fun _ ⟨i, h⟩ => Set.mem_iUnion.2 ⟨i, h⟩
theorem gives_step_take (n : ℕ) (x : Proc p π) (b : Batch p π) (V : Seen p) (hh : x.halted = false) (hs : x.seen = some V)
    (P τ) (s : State p π) : Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.take n P τ) s)
      (if TakeOk enc Γ H E T z ν inlaid m bk x b V P τ then (({} : Sent p π), took Γ H E T s n x b V (P.map (· 0))) else ({}, s))
      (takeNodes Γ H E T x b V P (TakeOk enc Γ H E T z ν inlaid m bk x b V P τ)) := by
  simp only [step, hh, hs]
  refine .next (gives_shares Γ H E x b V P) ?_
  split
  · rename_i v note k hk
    refine .next (gives_valid enc x b _ τ) ?_
    by_cases ok : TakeOk enc Γ H E T z ν inlaid m bk x b V P τ
    · have ok' : P.length = v.length ∧ (∀ c ∈ P, x.duty.who.com.cut c = c) ∧ shareD Γ H E T x b V P x.party ∈ x.said ∧
          2 * x.duty.who.com.f + 1 ≤ #(insert x.party (validV T z ν inlaid enc m bk x b (shareD Γ H E T x b V P) τ)) := by
        obtain ⟨⟨v', _, _, e, l⟩, r⟩ := ok
        rw [hk] at e; cases e; exact ⟨l, r⟩
      rw [if_neg (not_not.2 ok'), if_pos ok]
      refine .next ((Gives.hash _).map _) ?_
      split
      · rename_i rho t s1 hst
        have e : storeOf (place Γ H E x).1 (P.map (· 0)) = some (rho, t, s1) := by simp only [storeOf, hk, hst]
        refine .next (.hash _) (.next (.hash _) (.done ?_ ?_))
        · obtain ⟨⟩ := x; simp only at hh; subst hh; simp only [took, e]; rfl
        · rintro y ⟨⟨⟨⟨⟨h | ⟨-, k', hk', h⟩, h₁⟩, -⟩, -⟩, h₂⟩, h₃⟩
          · exact h₁ h
          · cases e.symm.trans hk'; exact h.elim h₂ h₃
      · rename_i hst
        have e : storeOf (place Γ H E x).1 (P.map (· 0)) = none := by
          simp only [storeOf, hk]
        refine .done ?_ ?_
        · obtain ⟨⟩ := x; simp only at hh; subst hh; simp only [took, e, Option.toList_none, List.map_nil, List.append_nil]; rfl
        · rintro y ⟨⟨⟨h | ⟨-, k', hk', h⟩, h₁⟩, -⟩, -⟩
          · exact h₁ h
          · cases e.symm.trans hk'
    · rw [if_pos fun a => ok ⟨⟨v, note, k, hk, a.1⟩, a.2⟩, if_neg ok]
      exact .done rfl fun y ⟨⟨h, h₁⟩, _⟩ => h.elim h₁ fun a => ok a.1
  · rename_i hk
    have ok : ¬ TakeOk enc Γ H E T z ν inlaid m bk x b V P τ := fun ⟨⟨v, a, k, e, _⟩, _⟩ => hk v a k e
    rw [if_neg ok]
    exact .done rfl fun y ⟨h, h₁⟩ => h.elim h₁ fun a => ok a.1
/-- The proofs after the sieve. -/
def sievedT (T : Table p π) (m : Mem p π) (n : ℕ) (P : List (Poly p)) (τ : Proofs p π) : Proofs p π := match m.state.procs[n]? with
  | some x => match x.batch, live x with
    | some b, some V => if (b.sid, x.num x.party) ∈ m.opened then τ else valid' m.state x b (shareD Γ H E T x b V P) τ
    | _, _ => τ
  | none => τ
theorem gives_sieve_take (n P τ) : Gives T z ν inlaid m bk (sieve Γ H E m (.take n P τ)) (.take n P (sievedT Γ H E T m n P τ)) ∅ := by
  cases hp : m.state.procs[n]? with
  | none => simp only [sieve, Move.proc, hp, sievedT]; exact .pure _
  | some x =>
    cases hb : x.batch with
    | none => simp only [sieve, Move.proc, hp, hb, sievedT]; exact .pure _
    | some b =>
      by_cases ho : (b.sid, x.num x.party) ∈ m.opened
      · cases hs : live x <;> simp only [sieve, Move.proc, hp, hb, hs, ho, if_true, sievedT] <;> exact .pure _
      · cases hs : live x with
        | none => simp only [sieve, Move.proc, hp, hb, hs, ho, if_false, sievedT]; exact .pure _
        | some V =>
          simp only [sieve, Move.proc, hp, hb, hs, ho, if_false, sievedT]
          exact ((gives_shares Γ H E x b V P).map _).mono rfl (by simp)
variable [Inhabited π.kem.EK]
theorem gives_take_idle (keys : Public p.N π) {n} (P τ) (h : ∀ x b V, m.state.procs[n]? = some x → x.batch = some b →
    x.halted = false → x.seen = some V → False) :
    Gives T z ν inlaid m m.book (do drive enc mat Γ H E keys (← sieve Γ H E m (.take n P τ)) m.state) ({}, m.state) ∅ := by
  refine .next (gives_sieve_take Γ H E n P τ) ?_
  rw [drive_take]
  split
  · rename_i x hp
    cases hb : x.batch with
    | none => exact .done rfl (by simp)
    | some b =>
      dsimp only [Option.elim]
      cases hh : x.halted with
      | true => simp only [step, hh]; exact .done rfl (by simp)
      | false =>
        cases hs : x.seen with
        | none => simp only [step, hh, hs]; exact .done rfl (by simp)
        | some V => exact (h x b V hp hb hh hs).elim
  · exact .done rfl (by simp)
theorem gives_take (keys : Public p.N π) {n x b V} (P τ) (hp : m.state.procs[n]? = some x) (hb : x.batch = some b)
    (hh : x.halted = false) (hs : x.seen = some V) :
    Gives T z ν inlaid m m.book (do drive enc mat Γ H E keys (← sieve Γ H E m (.take n P τ)) m.state)
      (if TakeOk enc Γ H E T z ν inlaid m m.book x b V P (sievedT Γ H E T m n P τ) then
        (({} : Sent p π), took Γ H E T m.state n x b V (P.map (· 0))) else ({}, m.state))
      (takeNodes Γ H E T x b V P (TakeOk enc Γ H E T z ν inlaid m m.book x b V P (sievedT Γ H E T m n P τ))) := by
  refine .next (gives_sieve_take Γ H E n P τ) ?_
  rw [drive_take]; simp only [hp, hb, Option.elim]
  exact (gives_step_take enc mat Γ H E n x b V hh hs P _ _).mono rfl fun _ h => h.1
variable {ω : Late.Draws (kinds p π)}
theorem moveAt_take (n P τ) (m l) :
    onT T (moveAt 3 z ω enc mat Γ H E (.take n P τ) m l) = (fun y => (y.1.1, { m with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
      walk T z (nth ω.2) True m (do drive enc mat Γ H E z.public (← sieve Γ H E m (.take n P τ)) m.state) m.book l := by
  have e := onT_inside T z (nth ω.2) True m (do drive enc mat Γ H E z.public (← sieve Γ H E m (.take n P τ)) m.state) l
  unfold onT at e ⊢
  simp only [moveAt, noted, eq_self, Bool.false_eq_true, false_and, if_false]
  rw [if_neg (show ¬ ((3 : Stage).val < 2) by decide), via_map, e, Functor.map_map]
variable (z) in
theorem mimic_take (n P τ) (m : Mem p π) : mimic z enc mat Γ H E (.take n P τ) m = (do
    let ((o, s), book) ← run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m (.take n P τ)) m.state) 0
    let y : Sent p π × Mem p π := (o, { m with state := s, book })
    if y.2.state.procs ≠ m.state.procs then (fun _ => y) <$> ideal (.take n P) else pure y) := by
  cases hp : m.state.procs[n]? <;> simp only [mimic, Move.proc, hp, LawfulMonad.bind_assoc, pure_bind]
/-- The move take of the late game, where it goes through. -/
def ltook (T : Table p π) (s : Late.State (kinds p π)) (n : ℕ) (y : Late.Proc (kinds p π)) (c : (kinds p π).Context) (sid : Digest)
    (V : Late.Seen (kinds p π)) (o : List Fq) : Late.State (kinds p π) :=
  { s with
    procs := s.procs.set n (lwent T y V (.shown o))
    disk := s.disk ++ (storeOf (Late.place Γ H E s y).1 o).toList.map fun k =>
      ⟨y.party, .born (T.hash (nameOf T sid V.V o k)) c sid (T.hash (.next V.V (.shown o))) k.1 k.2.1, k.2.2⟩ }
theorem lq_take (ω : Late.Draws (kinds p π)) {s : Late.State (kinds p π)} {n y sid M V} (P : List (Poly p)) (hy : s.procs[n]? = some y)
    (hb : y.batch = some (sid, M)) (hh : y.halted = false) (hs : y.seen = some V) {v note k} (hk : (Late.place Γ H E s y).1 = .show v note k)
    {c} (hj : ∀ rho t s1, k (P.map (· 0)) = .store rho t s1 → y.job = .keygen c)
    (ok : P.length = v.length ∧ (∀ c ∈ P, y.job.com.cut c = c) ∧
      s.valid sid M (.shares V.V (T.hash (.body (P.map (y.job.com.at · y.party))))) y.party ∧
      2 * y.job.com.f + 1 ≤ #{i | s.valid sid M (.shares V.V (T.hash (.body (P.map (y.job.com.at · i))))) i}) :
    LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (.take n P) s ())
      ([], ltook Γ H E T s n y c sid V (P.map (· 0)), ()) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hh, hs, hk]
  refine .bind (.each fun i => .hash _) ?_
  erw [if_neg (not_not.2 ok)]
  refine .bind ((LQuiet.hash _).map _) ?_
  by_cases st : ∃ rho t s1, k (P.map (· 0)) = .store rho t s1
  · obtain ⟨rho, t, s1, hst⟩ := st
    have e : storeOf (Late.place Γ H E s y).1 (P.map (· 0)) = some (rho, t, s1) := by simp only [storeOf, hk, hst]
    replace hj := hj _ _ _ hst
    simp only [ltook, e]
    obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh hj; subst hh hj
    simp only [hst]
    exact .bind (.hash _) ((LQuiet.pure _).congr rfl)
  · have e : storeOf (Late.place Γ H E s y).1 (P.map (· 0)) = none := by
      simp only [storeOf, hk]
      split
      · exact (st ⟨_, _, _, ‹_›⟩).elim
      · rfl
    split
    · rename_i hst; exact (st ⟨_, _, _, (Prod.mk.inj hst).1⟩).elim
    refine (LQuiet.pure _).congr ?_
    obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh; subst hh; simp only [ltook, e, Option.toList_none, List.map_nil, List.append_nil]; rfl
end Gyre.Records.Typed.Lifted
