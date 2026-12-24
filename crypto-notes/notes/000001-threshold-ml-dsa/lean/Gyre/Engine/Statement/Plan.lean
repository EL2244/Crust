import Gyre.Circuit.Statement
/-! # The program of a batch

A batch of Gyre's engine follows one program, a tree of type `Plan`. The tree is generic in a commutative algebra `S`. With
`S = Fq` it is what one party computes on its shares, and with polynomials it is the sharing itself. Before the *lock* the
program opens products through the coordinator with no test, and then checks all of them at once. After the lock it only
opens sharings of degree `f`, and only then does it touch a key or a message. -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {S α : Type} [CommRing S] [Algebra Fq S]

/-! ## The field of challenges -/
/-- Sixteen coefficients modulo `X^16 - 10`. With `S = Fq` this is the field with `q^16` elements. -/
abbrev Ext (S : Type) := Fin 16 → S
def Ext.mul (a b : Ext S) : Ext S := fun k => ∑ i, (if i ≤ k then 1 else 10) * (a i * b (k - i))
def Ext.of (x : S) : Ext S := fun k => if k = 0 then x else 0
def Ext.pow (a : Ext S) : ℕ → Ext S | 0 => .of 1 | n + 1 => (a.pow n).mul a
/-- A public value times a shared one. -/
def Ext.act (r : Ext Fq) (x : Ext S) : Ext S := Ext.mul (fun k => algebraMap Fq S (r k)) x
/-- The value with the sixteen coefficients from place `i` on. -/
def Ext.read (v : ℕ → S) (i : ℕ) : Ext S := fun k => v (i + k)
/-- The Lagrange weight of node `j` among the nodes `0, …, n - 1`, at the point `r`. -/
def lagrange (n j : ℕ) (r : Ext Fq) : Ext Fq :=
  ((List.range n).filter (· ≠ j)).foldl (fun w i => ((j : Fq) - i)⁻¹ • w.mul (r - .of i)) (.of 1)
/-- The value at `r` of the polynomial that takes `v j` at node `j < n`. -/
def interpolate (n : ℕ) (v : ℕ → Ext S) (r : Ext Fq) : Ext S := ∑ j ∈ range n, (lagrange n j r).act (v j)

/-! ## Programs -/
/-- The attempts whose first opening this is, each with its public part and its message. A member's replies use only whether a note is empty, to count the openings of a use. -/
abbrev Note := List (List Fq × Bytes)
inductive Plan (S : Type)
  /-- Open values that lie on polynomials of degree `2f`, as padded sums over groups. Nothing is tested. -/
  | sum (v : List S) (k : List Fq → Plan S)
  /-- Read a challenge from the transcript. -/
  | coin (k : Ext Fq → Plan S)
  /-- Wait until `T` members vouch for this transcript. -/
  | echo (k : Plan S)
  /-- Open sharings of degree `f`, from `2f + 1` authentic shares that fit. -/
  | show (v : List S) (note : Note) (k : List Fq → Plan S)
  /-- Send shares to the coordinator alone, and go on. -/
  | tell (v : List S) (k : Plan S)
  /-- From here on the party never discloses the batch. -/
  | lock (k : Plan S)
  /-- Take a message that the caller approves. -/
  | ask (k : Bytes → Plan S)
  /-- Store a share of `s₁` under the key `(ρ, t)`. -/
  | store (rho : Rho) (t : Vec 6 Fq) (s1 : Vec 5 S)
  | stop

/-- A claim `(x, y, z)` says `x y = z`. -/
abbrev Claim (S : Type) := S × S × S
/-- A plain value `v` is the gate `0 · 0 - (-v)`. -/
def gatesOf (r : Round S) : List (S × S × S) := r.gates ++ r.plain.map fun v => (0, 0, -v)
/-- Runs a circuit by sums to its end, and collects one claim for each opened value. -/
def bySums (k : α → List (Claim S) → Plan S) : Circ S α → List (Claim S) → Plan S
  | .ret a, cs => k a cs
  | .ask r c, cs => .sum ((gatesOf r).map fun g => g.1 * g.2.1 - g.2.2) fun o =>
      bySums k (c o) (cs ++ (gatesOf r).mapIdx fun i g => (g.1, g.2.1, held (o.getD i 0) g.2.2))
/-- Runs a circuit with plain openings alone. -/
def byShows (k : α → Plan S) : Circ S α → (note : Note := []) → Plan S
  | .ret a, _ => k a
  | .ask r c, note => .show r.plain note fun o => byShows k (c o)
/-- Circuits side by side for `n` rounds. A round joins the rounds of those that still run, each in one piece. The result
is what is left of each circuit. -/
def together (gates : Bool) : ℕ → List (Circ S α) → Circ S (List (Circ S α))
  | 0, cs => .ret cs
  | n + 1, cs =>
    let part : Circ S α → List (S × S × S) | .ret _ => [] | .ask r _ => gatesOf r
    if ∀ c ∈ cs, c matches .ret _ then .ret cs else
    .ask (if gates then ⟨cs.flatMap part, []⟩ else ⟨[], (cs.flatMap part).map fun g => -g.2.2⟩) fun o =>
      together gates n (cs.mapIdx fun i c => match c with
        | .ret a => .ret a
        | .ask r k => k ((o.drop ((cs.take i).flatMap part).length).take (gatesOf r).length))

/-! ## The check -/
/-- One fold of arity `n`. The claim is `∑_j w_j h(j) = Z` with `w_0 = 1`, for `h(U) = ∑_s X_s(U) Y_s(U)`, where `X_s` takes
`X (j + n s)` at node `j`. The values `h(1), …, h(2n - 2)` open under the masks `l`, the claim gives `h(0)`, and a challenge
`r` leaves the claim `∑_s X_s(r) Y_s(r) = h(r)` of `m` terms. -/
def fold (n m : ℕ) (w : ℕ → Ext Fq) (l X Y : ℕ → Ext S) (Z : Ext S)
    (k : Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan S) : Plan S :=
  let at' (W : ℕ → Ext S) (r : Ext Fq) (s : ℕ) := interpolate n (fun j => W (j + n * s)) r
  let h (u : ℕ) : Ext S := ∑ s ∈ range m, (at' X (.of u) s).mul (at' Y (.of u) s)
  .sum ((List.range (2 * n - 2)).flatMap fun u => List.ofFn (h (u + 1) - l u)) fun o => .coin fun r =>
    let g (u : ℕ) : Ext S := fun c => held (o.getD (16 * u + c) 0) (l u c)
    let h' (u : ℕ) : Ext S := if u = 0 then Z - ∑ j ∈ range (n - 1), (w (j + 1)).act (g j) else g (u - 1)
    k r (at' X r) (at' Y r) (interpolate (2 * n - 1) h' r)
/-- Folds by 16 while more than one term is left, then once with a fresh pair `(α, β)`, which hides the last term. The three
ends open after an echo, and the party locks if they meet. `τ` holds the masks in its first 2,944 places. -/
def folds (τ : ℕ → S) (k : Plan S) : ℕ → ℕ → (ℕ → Ext Fq) → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan S
  | i + 1, m + 2, w, X, Y, Z => fold 16 ((m + 17) / 16) w (fun u => .read τ (16 * (30 * (5 - i) + u))) X Y Z
      fun _ => folds τ k i ((m + 17) / 16) fun _ => .of 1
  | _, _, _, X, Y, Z => fold 2 1 0 (fun u => .read τ (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z fun r F G E =>
      if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] fun o =>
        if Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock k else .stop
/-- All claims, joined with the weights `γ^s`. At most `16^6` claims are taken. -/
def check (τ : ℕ → S) (cs : List (Claim S)) (k : Plan S) : Plan S :=
  if 16 ^ 6 < cs.length then .stop else .coin fun γ =>
    folds τ k 6 cs.length γ.pow (fun s => (γ.pow (16 * (s / 16))).act (.of (cs.getD s 0).1)) (fun s => .of (cs.getD s 0).2.1)
      (∑ s ∈ range cs.length, (γ.pow s).act (.of (cs.getD s 0).2.2))

/-! ## The tasks -/
/-- The signing circuit: the length of an attempt's tape, its preparation in `rounds` rounds, and its completion, whose first
`joint` openings run for all attempts of a set. -/
structure Suite where
  (len rounds joint : ℕ) (Ready : Type → Type) (pub : {S : Type} → Ready S → List Fq)
  prepare : {S : Type} → [AddCommGroup S] → [Module Fq S] → [One S] → Mat → (Fin len → S) → Circ S (Option (Ready S))
  finish : {S : Type} → [AddCommGroup S] → [Module Fq S] → [One S] →
    (Bytes → Out) → Mat → Vec 6 Fq → Vec 5 S → Ready S → Bytes → Circ S (Option Sig)
/-- The Gyre circuit. -/
def gyre : Suite := ⟨137077, 10, 2, Ready, fun r => List.ofFn r.d, prepare, finish⟩
/-- Key generation: two rounds, the check, and after the lock `ρ` and `t`. -/
def keygen (E : Rho → Mat) (τ : ℕ → S) : Plan S :=
  bySums (fun k cs => check τ cs <| k.elim .stop fun k => .echo <|
    byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) (keyPrepare fun i => τ (2944 + i)) []
/-- Sets of `w + 1` prepared attempts in order. A new message comes first if there is none. The first attempt of a set that
is still running after the joint openings is accepted. Its last vector goes to the coordinator, and the next set takes a new message. -/
def spend (Γ : Suite) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 S) (w : ℕ) :
    ℕ → Option Bytes → List (Γ.Ready S) → Plan S
  | n + 1, none, r :: rs => .ask fun m => .echo <| spend Γ H pk t s1 w n (some m) (r :: rs)
  | n + 1, some m, r :: rs =>
    let set := (r :: rs).take (w + 1); let mu := take 64 (H (take 64 (H pk.encode) ++ m))
    byShows (fun left => match left.find? (· matches .ask ..) with
        | some (.ask last _) => .tell last.plain (spend Γ H pk t s1 w n none ((r :: rs).drop (w + 1)))
        | _ => spend Γ H pk t s1 w n (some m) ((r :: rs).drop (w + 1)))
      (together false Γ.joint (set.map (Γ.finish H pk.A t s1 · mu))) (set.map fun r => (Γ.pub r, m))
  | _, _, _ => .stop
/-- Signing: `B` attempts are prepared together and checked, and those that are not void are spent. -/
def sign (Γ : Suite) (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (w B : ℕ) (τ : ℕ → S) : Plan S :=
  bySums (fun left cs => check τ cs <| spend Γ H (.of a t) t s1 w (2 * B) none
      (left.filterMap fun | .ret r => r | _ => none))
    (together true Γ.rounds ((List.range B).map fun b => Γ.prepare a.2 fun i => τ (2944 + Γ.len * b + i))) []
end Gyre.Engine
