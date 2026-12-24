import Proof.Dsa.Finals
import Proof.Math.DsaShown
import Proof.Top.Marks
/-! # What two executions of an ML-DSA function with the same leakage have in common -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

/-- The strings that a function works on; ws are the atoms of context and message, if μ is not given. -/
structure Ctx where
  (gen opens signs checks all expands : Bool)
  (seed sk rnd mu pk σ key : Str)
  ws : List Nat

variable (T : Target) (P : Params) (cm : List Nat → Common) (C : Ctx)

def Ctx.muOf (tr : Bytes) (τ : List Bytes) : Bytes :=
  match C.ws with
  | [x, t] => Dsa.mu tr (τ.getD x []) (τ.getD t [])
  | _ => C.mu.bytes τ

def Ctx.muOk (s : S) (trOk : Str → Bool) : Str → Bool :=
  match C.ws with
  | [x, t] => isMu s trOk x t
  | _ => (· == C.mu)

def Ctx.Short (τ : List Bytes) : Prop := ∀ x t, C.ws = [x, t] → (τ.getD x []).length < 256

def Ctx.short (s : S) : Bool :=
  match C.ws with
  | [x, _] => isLength s (atom (x + 1) 8) x && isByte s (atom (x + 1) 8) == some true
  | _ => true

def hashed (s : S) (pk x : Str) : Bool := x.len == 64 && streams s 136 pk x 0

def patterns (ρ : Bytes) : List Bytes := (List.range (P.l + P.k)).map fun n => verdicts P.η (take (shake256 (ρ ++ integerToBytes n 2)) 544)

noncomputable def Ctx.attempts (τ : List Bytes) : List Bytes :=
  Dsa.attempts P (C.sk.bytes τ) (C.muOf (part (C.sk.bytes τ) 64 64) τ) (C.rnd.bytes τ)

def Ctx.under (k : Nat) : Bool := [C.seed, C.sk, C.rnd, C.mu, C.pk, C.σ, C.key].all (·.below k) && C.ws.all (Nat.blt · k)

structure Alike (π π' : Perm) (τ υ : List Bytes) : Prop where
  one : C.under τ.length = true
  two : C.under υ.length = true
  gen : C.gen = true → @patterns π P (C.seed.bytes τ) = @patterns π' P (C.seed.bytes υ)
  opens : C.opens = true → ∀ n < P.l + P.k, (Below (P.η + 1) (shortOf P (C.sk.bytes τ) n) ↔ Below (P.η + 1) (shortOf P (C.sk.bytes υ) n))
  signs : C.signs = true → C.Short τ → C.Short υ → @Ctx.attempts π P C τ = @Ctx.attempts π' P C υ ∧
    ∀ a ∈ @Ctx.attempts π P C τ, @shake256 π (a.take (P.lam / 4)) = @shake256 π' (a.take (P.lam / 4))
  checks : C.checks = true → C.pk.bytes τ = C.pk.bytes υ ∧ C.σ.bytes τ = C.σ.bytes υ ∧
    @Ctx.muOf π C (@H π (C.pk.bytes τ) 64) τ = @Ctx.muOf π C (@H π (C.pk.bytes υ) 64) υ
  all : C.all = true → π = π'
  expands : C.expands = true → ∀ r < P.k, ∀ c < P.l, @shake128 π (part (C.key.bytes τ) 0 32 ++ integerToBytes c 1 ++ integerToBytes r 1) =
    @shake128 π' (part (C.key.bytes υ) 0 32 ++ integerToBytes c 1 ++ integerToBytes r 1)

/-! ## A fact recorded for each attempt -/

def inTime (s : S) (c : Nat) (κ : Str) : Bool :=
  (κ == const 0 8 && Nat.blt c (1024 * P.l)) || (Nat.blt c 1000 && s.known.any fun
    | (.lt y d, true) => let r := lin s 80 y
      d == cLimit && y.len == 8 && r.2 * P.l == c && knows s .link [r.1, κ]
    | _ => false)

def mark (s : S) : Option S :=
  (current s).bind fun (c, xs) =>
    let ys := head4 xs ++ [strAt xs 4, C.rnd]
    if C.signs && ys.all (good s) && C.ws.all (Nat.blt · s.n) && context s C.sk C.rnd (C.muOk s (· == sub C.sk 64 64)) xs &&
      earlier s c xs && inTime P s c (strAt xs 3) && C.short s then
      some { s with known := (.sat (.inr (.fact (.turn c) ys C.ws)), true) :: s.known } else none

def marking : Rules N Head :=
  { rules T P cm with
    call tag a s := (callRule T P cm tag a s).map fun x => if tag = [102, 136] then ((mark P C x.1).getD x.1, x.2) else x }

def inside (d g : Seg) : Bool := Nat.beq d.a g.a && Nat.ble d.lo g.lo && Nat.ble (g.lo + g.n) (d.lo + d.n)
def listed (D : List Seg) (g : Seg) : Bool := D.any fun d => inside d g || (Nat.beq d.n 0 && Nat.beq d.a g.a)

def turnOf (s : S) (D : List Seg) : Option (Nat × List Str) :=
  (s.known.findSome? fun
    | (.sat (.inr (.fact (.turn c) ys ws)), true) => some (c, ys, ws)
    | _ => none).bind fun (c, ys, ws) =>
    if C.signs && ws == C.ws && strAt ys 0 == C.sk && strAt ys 5 == C.rnd && (ws.length == 2 || strAt ys 1 == C.mu) &&
      (match strAt ys 3 with | [.seg g] => listed D g | κ => κ == const 0 8) then some (c, ys) else none

def etaSeed (msg : Str) (n : Nat) : Bool := C.gen && Nat.ble n 544 && (List.range (P.l + P.k)).any fun j => msg == shortSeed C.seed j

/-- The contract lists the hash of msg. -/
def hashOpen (s : S) (D : List Seg) (rate : Nat) (msg : Str) : Bool :=
  if rate = 168 then C.expands && match sub msg 32 2 with
    | [.const v 2] => Nat.blt (v / 256) P.k && Nat.blt (v % 256) P.l && msg == entrySeed C.key (v / 256) (v % 256)
    | _ => false
  else rate == 136 && (turnOf C s D).any (strAt ·.2 4 == msg)

/-- The bytes g of the state after n further permutations are output of a listed hash. -/
def streamOpen (s : S) (D : List Seg) (g : Seg) (n : Nat) : Bool :=
  [(168, 34), (136, P.lam / 4)].any fun x => let msg := sub (base s [.seg g]) 0 x.2
    hashOpen P C s D x.1 msg && streams s x.1 msg [.seg g] (x.1 * n + g.lo)

/-- The string is the same in both executions; d bounds the depth of the search. -/
def shared (s : S) (D : List Seg) : Nat → Str → Bool
  | 0, _ => false
  | d + 1, x => x.all fun
    | .const .. => true
    | .seg g => listed D g || match s.tab.get g.a with
      | some ⟨.bin _ _ a b, _⟩ => shared s D d a && shared s D d b
      | some ⟨.cast _ _ a, _⟩ => shared s D d a
      | some ⟨.ext (.inl k), _⟩ => (turnOf C s D).any (fun r => match strAt r.2 4 with | [.seg e] => inside e g | _ => false) ||
        match k with
        | .perm a b => if C.all then shared s D d a && shared s D d b else streamOpen P C s D g 0
        | .after k ⟨none, n⟩ => if C.all then
            match s.ext k with
            | some (.inl (.perm a b)) => shared s D d a && shared s D d b
            | _ => false
          else streamOpen P C s D g n
        | _ => false
      | some ⟨.ext (.inr (.fact (.cnt kind n) [msg] [])), _⟩ =>
        (if C.all then shared s D d msg else hashOpen P C s D (rate kind) msg) || (kind == P.η && etaSeed P C msg n)
      | some ⟨.ext (.inr (.fact (.offs n) [c] [])), _⟩ => Nat.ble (g.lo + g.n) (2 * P.τ) && knows s (.chal n) [c] &&
        if C.all then shared s D d c else hashOpen P C s D 136 c
      | _ => false
    | _ => false

/-- The current attempt. -/
def underway (s : S) (D : List Seg) : Option (Nat × List Str × Nat) :=
  (turnOf C s D).bind fun (c, ys) => (current s).bind fun (c', xs) => (offsAtom s xs).bind fun o =>
    if c == c' && head4 ys == head4 xs && xs.all Str.solid then some (c, xs, o) else none

/-- x is the result of check number t. -/
def isCheck (s : S) (xs : List Str) (o t : Nat) (x : Str) : Bool :=
  if t < P.l then x == outAt [zBytes P.γ1, 8] (atomOf x) 1 && zOk T P cm s xs o t (atomOf x)
  else x == outAt [1024, 8] (atomOf x) 1 && lowOk T P cm s xs o (t - P.l) (atomOf x)

/-- The checks before number t have passed. -/
def passedBefore (s : S) (xs : List Str) (o t : Nat) : Bool :=
  let l := s.known.filterMap fun
    | (.zero x, true) => if (callAny s (atomOf x)).1.length = 2 then some x else none
    | _ => none
  (List.range t).all fun u => let x := strAt l (t - 1 - u); isCheck T P cm s xs o u x && isZero s x

/-- The window of a short polynomial that was just sampled is in range. -/
def ownWindow (s : S) (ρ : Str) : Cond N → Bool → Bool
  | .zero x, true =>
    let y := partAt (callAny s (atomOf x)).2 0
    let f := partAt (callAny s (atomOf y)).2 0
    made1 T P cm s [106] 1 x [y] && made1 T P cm s [103] 0 y [f] && (List.range (P.l + P.k)).any fun n => entryOk s P.η f (shortSeed ρ n)
  | _, _ => false

def statusOpen (s : S) (D : List Seg) (x : Str) : Bool :=
  let c := callAny s (atomOf x)
  match c.1 with
  | [106] => (C.opens && (List.range (P.l + P.k)).any fun n => made1 T P cm s [106] 1 x [shortAt P C.sk n]) ||
    ownWindow T P cm s C.seed (.zero x) true
  | [113] => made1 T P cm s [113] 1 x [partAt c.2 0] && shared P C s D 9 (partAt c.2 0)
  | [119] => made1 T P cm s [119] 1 x [partAt c.2 0] && shared P C s D 9 (partAt c.2 0)
  | [_, f] => (underway C s D).any fun r => isCheck T P cm s r.2.1 r.2.2 (f / 832) x && passedBefore T P cm s r.2.1 r.2.2 (f / 832)
  | _ => false

def strOpen (s : S) (D : List Seg) (x : Str) : Bool :=
  shared P C s D 80 x ||
    ((commit T P cm s (sub (base s x) 0 (P.lam / 4))).bind (mark P C)).any (shared P C · D 9 x) ||
    ((underway C s D).isSome && (acceptance T P cm s x).isSome) ||
    (C.all && C.checks && checking T P cm s C.pk C.σ (C.muOk s (hashed s C.pk)) x)

def condOpen (s : S) (D : List Seg) : Cond N → Bool
  | .tt => true
  | .not c => condOpen s D c
  | .and c d => condOpen s D c && condOpen s D d
  | .zero x => shared P C s D 80 x || statusOpen T P cm C s D x
  | .same x y => strOpen T P cm C s D x && strOpen T P cm C s D y
  | .eq x y => shared P C s D 80 x && shared P C s D 80 y
  | .lt x y => (shared P C s D 80 x && shared P C s D 80 y) || (underway C s D).any fun r =>
    (counted T P cm s r.2.1 r.2.2 x y).isSome && passedBefore T P cm s r.2.1 r.2.2 (P.l + P.k)
  | .sat (.inr (.fact (.chal _) [c] [])) => if C.all then shared P C s D 9 c else hashOpen P C s D 136 c
  | _ => false

def showsOpen (tag : List Nat) (a : List Arg) (s : S) (D : List Seg) : Bool :=
  match tag, a with
  | [100, _], [_, .part z, _, _] => z.solid && shared P C s D 9 z
  | [100, _], _ => false
  | [101], [.part x, .part z, _, .part c] => (before s P.η x z c).any fun r => streams s 136 r.1 z r.2 && etaSeed P C r.1 (r.2 + z.len)
  | [101], _ => false
  | _, _ => true

def opened : Open N where
  sig tag := (@table Spec.Keccak.onLanes T P cm tag).sig
  str := strOpen T P cm C
  cond := condOpen T P cm C
  shows := showsOpen P C
  enter s D _ := ⟨s.n, 0, 8⟩ :: ⟨s.n + 1, 0, 8⟩ :: D

variable {T P cm C} {s : S} {τ υ ρ ξ : List Bytes} {D : List Seg}

variable {π}

theorem Ctx.muOk_ok (h : Fine T P cm τ s) {trOk tr} (ht : ∀ x, trOk x = true → x.bytes τ = tr) (x) (e : C.muOk s trOk x = true) :
    x.bytes τ = C.muOf tr τ := by
  unfold Ctx.muOk at e; unfold Ctx.muOf
  generalize C.ws = l at e ⊢
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  case cons.cons.nil => exact isMu_ok h ht e
  all_goals rw [eq_of_beq e]

theorem Ctx.same (h : C.under τ.length = true) (ρ) : C.under (τ ++ ρ).length = true ∧ (∀ x ∈ [C.seed, C.sk, C.rnd, C.mu, C.pk, C.σ, C.key],
    x.bytes (τ ++ ρ) = x.bytes τ) ∧ ∀ tr, C.muOf tr (τ ++ ρ) = C.muOf tr τ := by
  simp only [Ctx.under, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h ⊢
  have b := fun x hx => Str.bytes_mono (ρ := ρ) (h.1 x hx)
  refine ⟨⟨fun x hx => Str.below_le (by simp) (h.1 x hx), fun x hx => by have := h.2 x hx; simp; omega⟩, b, fun tr => ?_⟩
  unfold Ctx.muOf
  split
  · rename_i x t e; rw [getD_old (h.2 x (by simp [e])), getD_old (h.2 t (by simp [e]))]
  · exact b _ (by simp)

theorem Ctx.Short.old (k : C.Short (τ ++ ρ)) (h : C.under τ.length = true) : C.Short τ := fun x t e => by
  simp only [Ctx.under, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  rw [← getD_old (h.2 x (by simp [e])) ρ]; exact k x t e

theorem Ctx.short_ok (h : Fine T P cm τ s) (e : C.short s = true) : C.Short τ := fun x t q => by
  simp only [Ctx.short, q, Bool.and_eq_true, beq_iff_eq] at e
  rw [← isLength_ok h e.1]; exact (isByte_ok h e.2).2 rfl

theorem Alike.grows {π'} (h : Alike P C π π' τ υ) : Alike P C π π' (τ ++ ρ) (υ ++ ξ) := by
  obtain ⟨a1, a2, a3⟩ := Ctx.same (π := π) h.one ρ
  obtain ⟨b1, b2, b3⟩ := Ctx.same (π := π') h.two ξ
  have b4 := (Ctx.same (π := π) h.two ξ).2.2
  simp only [List.forall_mem_cons] at a2 b2
  exact ⟨a1, b1, by rw [a2.1, b2.1]; exact h.gen, by rw [a2.2.1, b2.2.1]; exact h.opens,
    by simp only [Ctx.attempts, a2.2.1, b2.2.1, a2.2.2.1, b2.2.2.1, a3, b3]; exact fun g x y => h.signs g (x.old h.one) (y.old h.two),
    by rw [a2.2.2.2.2.1, b2.2.2.2.2.1, a2.2.2.2.2.2.1, b2.2.2.2.2.2.1, a3, b4]; exact h.checks, h.all,
    by rw [a2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1]; exact h.expands⟩

theorem inTime_ok (v : Valid P) (h : Fine T P cm τ s) {c κ} (e : inTime P s c κ = true) : κ.nat τ + c < 1024 * P.l := by
  have l : 0 < P.l ∧ P.l ≤ 7 := by rcases v with rfl | rfl | rfl <;> decide
  simp only [inTime, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, List.any_eq_true] at e
  rcases e with ⟨rfl, e⟩ | ⟨c1, y, hy, e⟩
  · rwa [const, nat_c8, Nat.zero_mod, Nat.zero_add]
  · split at e
    · rename_i y d
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      have lk : κ.nat τ = (lin s 80 y).1.nat τ * P.l ∧ (lin s 80 y).1.nat τ ≤ 1024 ∧ _ := knows_ok h e.2
      have lt := (h.known _ hy).2.2 rfl
      have le := Nat.le_mul_of_pos_right (lin s 80 y).2 l.1
      rw [Cond.Holds, e.1.1.1, cLimit, const, nat_c8, lin_word h e.1.1.2 (Prod.eta _).symm rfl (by omega)] at lt
      rw [lk.1, ← e.1.2, ← Nat.add_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) l.1
    · cases e

theorem mark_ok (v : Valid P) (h : Fine T P cm τ s) {s'} (e : mark P C s = some s') : Fine T P cm τ s' := by
  obtain ⟨⟨c, xs⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨-, g⟩, w⟩, cx⟩, er⟩, it⟩, sh⟩, rfl⟩ := e
  have sh := Ctx.short_ok h sh
  obtain ⟨c0, c1, c2, A, ea⟩ := context_ok h (Ctx.muOk_ok (tr := part (C.sk.bytes τ) 64 64) h fun x q => by rw [eq_of_beq q, bytes_sub]) cx
  have k := earlier_ok v h er
  obtain ⟨op, ys, e1, m, -⟩ := recall_ok h e1
  split at e1 <;> cases e1
  obtain ⟨m, ct, -⟩ := m
  have eA : A = matrixOf P m.a := Option.some.inj (ea.symm.trans (by rw [← c0, ← vals_at]; exact expandA_eq m.entry))
  have hc : commitHash P A (vals τ xs)[1]! (vals τ xs)[2]! (little (vals τ xs)[3]! + c) = (strAt xs 4).bytes τ := by
    rw [commitHash, eA, m.product, each_range, ← m.commitment, ← ct, vals_at]
  have ir : InRange P (vals τ xs)[0]! ∧ FullA P (part (vals τ xs)[0]! 0 32) := ⟨m.inRange, fun r hr c hc => (m.entry r hr c hc).2.2⟩
  simp only [vals_at] at k hc ir
  refine ⟨h.n, h.tab, fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · refine ⟨by rw [h.n] at w; simp only [Cond.under, Sem.sponge, sem, X.below, goods h g, w]; rfl, fun _ => rfl, fun _ => ?_⟩
    refine ⟨by rw [← c1, ← c0] at c2; exact c2, fun x t q => ?_, ir, k, inTime_ok v h it, A, by rw [← c0] at ea; exact ea, hc⟩
    change (strAt xs 1).bytes τ = mu (part ((strAt xs 0).bytes τ) 64 64) x t ∧ _
    rw [c1, c0, Ctx.muOf]
    rcases hw : C.ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp only [hw, List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false, and_true] at q ⊢
    exact ⟨by rw [q.1, q.2], q.1 ▸ sh _ _ hw⟩
  · exact h.known y hy

theorem marking_ok (v : Valid P) : (marking T P cm C).Ok (sem T P (table T P cm)).sponge (table T P cm) :=
  { rules_ok v with
    call := fun e h k => by
      obtain ⟨x, e1, e⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨p, q⟩ := call_ok v _ (S' := x.1) (outs := x.2) e1 h k
      refine ⟨p, fun o a b => ?_⟩
      obtain ⟨ρ, h1, m⟩ := q o a b
      split at e <;> cases e
      · refine ⟨ρ, ?_, m⟩
        cases z : mark P C x.1 with
        | none => exact h1
        | some => exact mark_ok v h1 z
      · exact ⟨ρ, h1, m⟩ }

abbrev Two (π π' : Perm) (T P cm C) (s : S) (D : List Seg) (τ υ : List Bytes) :=
  Both (@Sem.sponge π _ (@sem π T P (@table π T P cm))) (@Sem.sponge π' _ (@sem π' T P (@table π' T P cm))) (Alike P C π π') s D τ υ

variable {π' : Perm}

theorem seg_atom {a lo n : Nat} (e : τ.getD a [] = υ.getD a []) : Str.bytes τ [.seg ⟨a, lo, n⟩] = Str.bytes υ [.seg ⟨a, lo, n⟩] :=
  List.map_congr_left fun i _ => by simp only [Str.byte, Piece.byte, Piece.len, e]; rfl

theorem inside_ok {d g : Seg} (e : inside d g = true) (q : Str.bytes τ [.seg d] = Str.bytes υ [.seg d]) : Str.bytes τ [.seg g] = Str.bytes υ [.seg g] := by
  simp only [inside, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at e
  refine List.map_congr_left fun i hi => ?_
  have hi : i < g.n := by simpa [Str.len, Piece.len] using hi
  have := congrArg (·[g.lo + i - d.lo]?) q
  have lt : g.lo + i - d.lo < d.n := by omega
  simp only [Str.bytes, Str.len, Piece.len, Nat.add_zero, List.getElem?_map, List.getElem?_range lt, Option.map_some, Str.byte, lt,
    ite_true, Piece.byte, Option.getD_some, Option.some.injEq, show d.lo + (g.lo + i - d.lo) = g.lo + i by omega, e.1.1] at this
  simp only [Str.byte, Piece.len, hi, ite_true, Piece.byte, this]

theorem listed_ok (h : Two π π' T P cm C s D τ υ) {g} (e : listed D g = true) : Str.bytes τ [.seg g] = Str.bytes υ [.seg g] := by
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 e
  rcases Bool.or_eq_true_iff.1 e with e | e
  · exact inside_ok e (h.same d hd).2.1
  · simp only [Bool.and_eq_true, Nat.beq_eq] at e
    exact seg_atom (e.2 ▸ (h.same d hd).2.2 e.1)

variable [π]

/-- The leakage of the attempt with these values. -/
def Record [Perm] (P : Params) (v : List Bytes) (c : Nat) (ct : Bytes) (t : Nat) (r : Bytes) : Prop :=
  ∃ A, expandA P (part v[0]! 0 32) = some A ∧ ct = v[4]! ∧ (FullC P (commitHash P A v[1]! v[2]! (little v[3]! + c)) →
    integerToBytes ((firstRefused P (skDecode P v[0]!) A v[1]! v[2]! (little v[3]! + c)).getD 0) 1 = integerToBytes t 1 ∧
    (attempt P (skDecode P v[0]!) A v[1]! v[2]! (little v[3]! + c)).join.getD [] = r)

variable {π}

open Classical in
theorem turnOf_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) {c ys} (e : turnOf C s D = some (c, ys)) :
    ∃ ct t r, @Record π P (vals τ ys) c ct t r ∧ @Record π' P (vals υ ys) c ct t r ∧ @shake256 π ct = @shake256 π' ct := by
  obtain ⟨⟨c', ys', ws⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Prod.mk.injEq, Bool.or_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨sg, rfl⟩, y0⟩, y5⟩, y1⟩, κ⟩, rfl, rfl⟩ := e
  obtain ⟨x, hx, e1⟩ := List.exists_of_findSome?_eq_some e1
  split at e1 <;> cases e1
  have l : 0 < P.l := by rcases v with rfl | rfl | rfl <;> decide
  have eκ : (strAt ys' 3).bytes τ = (strAt ys' 3).bytes υ := by
    split at κ
    · rename_i g q; rw [q]; exact listed_ok h κ
    · rw [eq_of_beq κ, bytes_const, bytes_const]
  have one : ∀ {π : Perm} {σ}, Fine T P cm σ s → ∃ n A, little (vals σ ys')[3]! + c' = n * P.l ∧ expandA P (part (vals σ ys')[0]! 0 32) = some A ∧
      (vals σ ys')[4]!.length = P.lam / 4 ∧ C.Short σ ∧
      commitHash P A (vals σ ys')[1]! (vals σ ys')[2]! (little (vals σ ys')[3]! + c') = (vals σ ys')[4]! ∧
      (C.attempts P σ)[n]? = some ((vals σ ys')[4]! ++ if FullC P (vals σ ys')[4]! then
        integerToBytes ((firstRefused P (skDecode P (vals σ ys')[0]!) A (vals σ ys')[1]! (vals σ ys')[2]! (little (vals σ ys')[3]! + c')).getD 0) 1 ++
        (attempt P (skDecode P (vals σ ys')[0]!) A (vals σ ys')[1]! (vals σ ys')[2]! (little (vals σ ys')[3]! + c')).join.getD [] else []) := fun {π σ} f => by
    obtain ⟨k1, k2, ir, ⟨⟨n, d⟩, k3⟩, k4, A, k5, k6⟩ : (Op.turn c').Mean T P (vals σ ys') (C.ws.map (σ.getD · [])) [] := (f.known _ hx).2.2 rfl
    have m : (vals σ ys')[1]! = C.muOf (part (C.sk.bytes σ) 64 64) σ := by
      unfold Ctx.muOf
      split
      · rename_i q; rw [(k2 _ _ (by rw [q]; rfl)).1, vals_at, y0]
      · rename_i q
        rcases y1 with y1 | y1
        · match hw : C.ws, y1 with | [a, b], _ => exact (q _ _ hw).elim
        · rw [vals_at, y1]
    rw [Nat.mul_comm] at d
    refine ⟨n, A, d, k5, by rw [← k6, commitHash, length_H], fun x t q => (k2 _ _ (by rw [q]; rfl)).2, k6, ?_⟩
    rw [Ctx.attempts, ← m, ← y0, ← y5, ← vals_at, ← vals_at, ← k6, d, k1]
    rw [d, k1] at k3
    exact attempts_at (Nat.lt_of_mul_lt_mul_right (d ▸ k4)) k5 ir fun j hj => k3 A k5 j (Nat.mul_lt_mul_of_pos_right hj l)
  obtain ⟨n, A, d, a, l1, s1, -, r⟩ := one h.one
  obtain ⟨n', B, d', b, l2, s2, c2, r'⟩ := one h.two
  obtain rfl : n = n' := Nat.eq_of_mul_eq_mul_right l (by rw [← d, ← d', vals_at, vals_at, eκ])
  have hs := (h.look.signs sg s1 s2).2 _ (List.mem_of_getElem? r)
  rw [List.take_left' l1] at hs
  rw [(h.look.signs sg s1 s2).1, r', Option.some.injEq] at r
  obtain ⟨r1, r2⟩ := List.append_inj r (l2.trans l1.symm)
  refine ⟨_, _, _, ⟨A, a, rfl, fun _ => ⟨rfl, rfl⟩⟩, ⟨B, b, r1.symm, fun f => ?_⟩, hs⟩
  rw [c2] at f
  rw [ite_eq_left f, ite_eq_left (by unfold FullC; rw [hs, ← r1]; exact f)] at r2
  exact List.append_inj r2 (by simp)

theorem etaSeed_ok (h : Two π π' T P cm C s D τ υ) {msg lo k} (e : etaSeed P C msg (lo + k) = true) :
    verdicts P.η (bytesAt (@shake256 π (msg.bytes τ)) lo k) = verdicts P.η (bytesAt (@shake256 π' (msg.bytes υ)) lo k) := by
  simp only [etaSeed, Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, beq_iff_eq] at e
  obtain ⟨⟨g, le⟩, j, hj, rfl⟩ := e
  rw [short_bytes, short_bytes]
  exact verdicts_part (List.map_inj_left.1 (h.look.gen g) j hj) le

theorem hashOpen_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) {rate msg} (e : hashOpen P C s D rate msg = true) :
    @Keccak.sponge π rate 0x1f (msg.bytes τ) = @Keccak.sponge π' rate 0x1f (msg.bytes υ) := by
  unfold hashOpen at e
  split at e
  · subst rate
    rw [Bool.and_eq_true] at e
    obtain ⟨x, e⟩ := e
    split at e
    · simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at e
      rw [e.2, seed_bytes, seed_bytes]; exact h.look.expands x _ e.1.1 _ e.1.2
    · cases e
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at e
    obtain ⟨rfl, r, e1, rfl⟩ := e
    obtain ⟨ct, _, _, ⟨_, -, a, -⟩, ⟨_, -, b, -⟩, k⟩ := turnOf_ok v h (c := r.1) (ys := r.2) e1
    rw [← vals_at, ← vals_at, ← a, ← b]; exact k

theorem streamOpen_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) {g n} (e : streamOpen P C s D g n = true) :
    Str.bytes τ [.seg g] = Str.bytes υ [.seg g] := by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 e
  rw [Bool.and_eq_true] at e
  have r : 0 < x.1 ∧ x.1 ≤ 200 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp
  rw [(streams_ok h.one r.1 r.2 e.2).1, (streams_ok h.two r.1 r.2 e.2).1, hashOpen_ok v h e.1]

theorem shared_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) : ∀ {d x}, shared P C s D d x = true → x.bytes τ = x.bytes υ
  | d + 1, x, e => by
    rw [shared, List.all_eq_true] at e
    induction x with
    | nil => rfl
    | cons p x ih =>
      rw [← List.singleton_append, bytes_append, bytes_append, ih fun q hq => e q (List.mem_cons_of_mem _ hq)]
      congr 1
      have e := e p (List.mem_cons_self ..)
      split at e
      · rfl
      · rename_i gg _
        rcases Bool.or_eq_true_iff.1 e with e | e
        · exact listed_ok h e
        have perm : ∀ {k a b}, s.ext k = some (.inl (.perm a b)) → C.all = true → (shared P C s D d a && shared P C s D d b) = true →
            τ.getD k [] = υ.getD k [] := fun q al e => by
          rw [Bool.and_eq_true] at e
          rw [show _ = _ from (h.one.ext q).2.2, show υ.getD _ [] = _ from (h.two.ext q).2.2]
          simp only [KN.val]
          rw [shared_ok v h e.1, shared_ok v h e.2, h.look.all al]
        have hash : ∀ {rate msg}, (if C.all then shared P C s D d msg else hashOpen P C s D rate msg) = true →
            @Keccak.sponge π rate 0x1f (msg.bytes τ) = @Keccak.sponge π' rate 0x1f (msg.bytes υ) := fun e => by
          split at e
          · rw [shared_ok v h e, h.look.all ‹_›]
          · exact hashOpen_ok v h e
        split at e <;> rename_i q
        · rw [Bool.and_eq_true] at e
          obtain ⟨r1, e1, s1⟩ := (h.one.tab _ _ q).2.sat
          obtain ⟨r2, e2, s2⟩ := (h.two.tab _ _ q).2.sat
          rw [Str.nat, Str.nat, shared_ok v h e.1, shared_ok v h e.2] at e1
          cases e1.symm.trans e2
          exact seg_atom (s1.trans s2.symm)
        · exact seg_atom ((h.one.tab _ _ q).2.sat.trans (by rw [Str.nat, shared_ok v h e]; exact (h.two.tab _ _ q).2.sat.symm))
        · rcases Bool.or_eq_true_iff.1 e with e | e
          · obtain ⟨r, e1, e⟩ := (Option.any_eq_true ..).1 e
            obtain ⟨ct, _, _, ⟨_, -, a, -⟩, ⟨_, -, b, -⟩, -⟩ := turnOf_ok v h (c := r.1) (ys := r.2) e1
            split at e
            · rename_i z; rw [vals_at, z] at a b; exact inside_ok e (a.symm.trans b)
            · cases e
          · split at e
            · split at e
              · exact seg_atom (perm (by simp [St.ext, q]) ‹_› e)
              · exact streamOpen_ok v h e
            · split at e
              · split at e
                · refine seg_atom ?_
                  rw [show _ = _ from (h.one.tab _ _ q).2.sat, show υ.getD _ [] = _ from (h.two.tab _ _ q).2.sat]
                  simp only [KN.val]
                  rw [perm ‹_› ‹_› e, h.look.all ‹_›]; rfl
                · cases e
              · exact streamOpen_ok v h e
            · cases e
        · refine seg_atom ?_
          rw [show _ = word _ from (h.one.tab _ _ q).2.sat, show υ.getD _ [] = word _ from (h.two.tab _ _ q).2.sat]
          rcases Bool.or_eq_true_iff.1 e with e | e
          · simp only [firsts, stream_eq]; exact congrArg (fun z => word (fill [] (found _ (take z _))).length) (hash e)
          · simp only [Bool.and_eq_true, beq_iff_eq] at e
            have z : P.η ≠ 0 := by rcases v with rfl | rfl | rfl <;> decide
            have := etaSeed_ok (lo := 0) h (by rw [Nat.zero_add]; exact e.2)
            simp only [e.1, firsts, length_fill, found, stream, z, ite_false, count_verdicts, ← bytesAt_zero]
            exact congrArg (fun l : Bytes => word (min 256 (0 + l.count 1))) this
        · rename_i n c _
          simp only [Bool.and_eq_true, Nat.ble_eq] at e
          have a : @Op.Mean π T P (vals τ [c]) [] _ (.offs n) := (h.one.tab _ _ q).2.sat
          have b : (Op.offs n).Mean T P (vals υ [c]) [] _ := (h.two.tab _ _ q).2.sat
          obtain ⟨os, k⟩ := Option.isSome_iff_exists.1 (knows_ok h.one e.1.2)
          have k' : Math.Dsa.challenge P.τ (take (shake256 (c.bytes υ)) n) = some os := by unfold shake256; rw [← hash e.2]; exact k
          have t := tau_le v
          have := offsets_inj (by rw [a.1]; omega) (by rw [b.1]; omega) ((a.2 os k).trans (b.2 os k').symm)
          refine inside_ok (d := ⟨gg.a, 0, 2 * P.τ⟩) (by simp [inside, e.1.1]) ?_
          rw [bytes_seg (by rw [a.1]; omega), bytes_seg (by rw [b.1]; omega)]; exact this
        · cases e
      · cases e

end PQ.Dsa
