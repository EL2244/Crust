import Gyre.Engine.Statement.Strong
/-! # Progress under an honest coordinator

The coordinator is written out as a program of moves over a set `J` of honest parties that answer. It makes a key, prepares a batch
and signs one message. The claims on false members hold against every adversary: after the lock each opening closes, and before
it a batch can be disclosed. Timeouts, reruns under other groups and the naming of cheaters are not modelled, and no claim bounds
the chance that all attempts of a batch are rejected. -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Strong
variable {p : Setup} {α : Type} (H : Bytes → Out) (E : Rho → Mat)

abbrev Lead (p : Setup) := Prog (Move p) fun _ => List Fq
/-- The same move at the process of each member of `J`, in order, with the replies. -/
def every (J : Finset (Party p)) (M : Members p) (mv : ℕ → Move p) : Lead p (Party p → List Fq) :=
  each p.N fun j => if j ∈ J then call (mv ((M j).getD 0)) else pure []
/-- The program with no values, which anyone can follow along the events `U` after the dealings. -/
def outline (sid : Sid p) (D : Finset (Party p)) (U : View p) : Plan Fq := ((program gyre H E (size sid D) 0 0 sid.1).run U).1
/-- For each of `n` places, the low coefficients of the Lagrange polynomial through the shares of `J`. -/
def decode (J : Finset (Party p)) (v : Party p → List Fq) (n : ℕ) : List (Poly p) := (List.range n).map fun i k =>
  (∑ j ∈ J, .C ((v j).getD i 0) * ∏ a ∈ J.erase j, .C (point j - point a)⁻¹ * (.X - .C (point a)) : Polynomial Fq).coeff k
/-- The first `2f + 1` members. -/
def group (D : Finset (Party p)) : Finset (Party p) := ((D.sort (· ≤ ·)).take (2 * p.f + 1)).toFinset
/-- Leads the members `D` for at most `n` steps, up to the end of the program or the first vector that is sent to the coordinator. -/
def lead (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (m : Bytes) : ℕ → View p → Lead p (View p × List Fq)
  | 0, U => pure (U, [])
  | n + 1, U => match outline H E sid D U with
    | .sum v _ => do
      let G := group D
      let x ← every G sid.2 (.parts · fun _ => some G)
      let o := (List.range v.length).map fun i => ∑ j ∈ G, (x j).getD i 0
      let _ ← every D sid.2 (.sums · o); lead sid D h m n (U ++ [.sums o])
    | .coin _ => do
      let r ← call (.hash (sid, .inr (.dealt D h :: U)))
      let _ ← every D sid.2 .coin; lead sid D h m n (U ++ [.coin (.read (r.getD · 0) 0)])
    | .echo _ => do let _ ← every D sid.2 .vouch; let _ ← every D sid.2 .pass; lead sid D h m n (U ++ [.echoed])
    | .show v .. => do
      let P := decode D (← every D sid.2 .release) v.length
      let _ ← every D sid.2 (.take · P); lead sid D h m n (U ++ [.shown (P.map (· 0))])
    | .ask _ => do let _ ← every D sid.2 (.message · m); lead sid D h m n (U ++ [.message m])
    | .tell v _ => do pure (U, (decode D (← every D sid.2 .release) v.length).map (· 0))
    | _ => pure (U, [])
/-- New processes from number `base` on, one for each member of `J`. -/
def listing (J : Finset (Party p)) (base : ℕ) : Members p := fun j => if j ∈ J then some (base + #{i ∈ J | i < j}) else none
/-- One batch: processes, dealings, tests and the program. It gives the headers, the later events and the last vector. -/
def batchOf (J : Finset (Party p)) (base : ℕ) (task : Task p) (m : Bytes) (n : ℕ) :
    Lead p ((Party p → Option (Header p)) × View p × List Fq) := do
  let M := listing J base
  let _ ← each p.N fun j => if j ∈ J then call (.start j task) else pure []
  let r ← every J M (.deal · M)
  let γ ← each p.N fun j => call (R := fun _ => List Fq) (.hash ((task, M), .inl (j, none)))
  let h (j : Party p) : Option (Header p) := if j ∈ J then some ⟨none,
    fun k => .read ((r j).getD · 0) (#p.C * (p.rows + 16) + 16 * k), .read ((γ j).getD · 0) 0, rowsOf (task, M)⟩ else none
  let _ ← every J M (.test · J h)
  (h, ·) <$> lead H E (task, M) J h m n []
/-- The number of attempts that the sums of `U` leave prepared, if they complete the preparation. -/
def prepared (name : Name p) (B : ℕ) (U : View p) : Option ℕ :=
  match fed (together true 10 (List.replicate B (prepare (E name.rho) 0))) (U.filterMap fun | .sums o => some o | _ => none) with
  | .ret left => some (left.filterMap fun | .ret r => r | _ => none).length
  | _ => none
/-- The signature that the last two openings of `U` and the vector `o` give. -/
def signature (name : Name p) (sid : Sid p) (D : Finset (Party p)) (U : View p) (o : List Fq) : Option Sig :=
  match outline H E sid D U.dropLast.dropLast, U.drop (U.length - 2) with
  | .show _ note _, [.shown o₁, .shown o₂] => (accepted H E name note o₁ o₂).bind fun i =>
    match fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i ++ [o]) with | .ret σ => σ | _ => none
  | _, _ => none
/-- Key generation, then one batch of `B` attempts in sets of `w + 1`. It gives the name, the signature if an attempt was accepted, and
the number of prepared attempts if the preparation ends. -/
def honest (J : Finset (Party p)) (w B : ℕ) (m : Bytes) : Lead p (Option (Name p × Option Sig × Option ℕ)) := do
  let (h, U, _) ← batchOf H E J 0 .keygen m (40 + 4 * B)
  let .store rho t _ := outline H E (.keygen, listing J 0) J U | pure none
  let name : Name p := ⟨listing J 0, .dealt J h :: U, rho, t⟩
  let (_, U', o) ← batchOf H E J #J (.sign name w B) m (40 + 4 * B)
  pure (some (name, signature H E name (.sign name w B, listing J #J) J U' o, prepared E name B U'))
/-- The answers of the real game on the coins `ω`. -/
def host (ω : Coins p) := answer (Q := Empty) (R := fun _ => Unit) (σ := Unit) gyre H E (fun _ _ _ _ _ v z => pure (v, z)) ω
/-- A program of moves in the real game, with the coins and the last state. -/
def outcome (c : Lead p α) : (World.plain H E).Prog (Coins p × α × State p) := do
  let ω ← sample (unif (Coins p))
  (fun y => (ω, y.1, y.2.1)) <$> aside Ask.law (c.serve (host H E ω) (⟨[], [], [], [], []⟩, ()))

/-! ## The claims -/
/-- Whatever the pads are, the parts of a group add up to the value at 0 of the polynomial on which its local values lie. -/
def Adds : Prop := ∀ (p : Setup) (sid : Sid p) V (G : Finset (Party p)) v (P : Polynomial Fq) g, p.Ok → P.natDegree < #G →
  ∀ y ∈ (fixed g (each p.N fun j => (part sid V G j v (P.eval (point j)) : Act p Empty (fun _ => Unit) Fq))).support,
    ∑ j ∈ G, y j = P.eval 0
/-- `J` is an honest quorum that one batch may list, and dealings are long enough for a key and for `B` attempts. -/
structure Enough (J : Finset (Party p)) (B : ℕ) : Prop where
  ok : p.Ok
  honest : Disjoint J p.C
  count : p.T ≤ #J ∧ #J ≤ p.T + p.f ∧ 2 * #J ≤ p.procs
  key : 2944 + 11544 ≤ min p.rows (p.used none #J) * (#J - p.f)
  attempts : 2944 + 137077 * B ≤ min p.rows (p.used (some B) #J) * (#J - p.f) ∧ B ≤ 121
/-- All members store the key, the preparation completes with a count of attempts that meets `P`, all members lock, and the
coordinator ends with a valid signature or with every prepared attempt opened. -/
def endsWell (J : Finset (Party p)) (w B : ℕ) (m : Bytes) (P : ℕ → Prop) : (World.plain H E).Prog Prop := do
  let (ω, some (name, σ, some n), s) ← outcome H E (honest H E J w B m) | pure False
  let ok ← σ.elim (pure ((s.first.map (·.2.2)).sum = n)) (accepts (World.plain H E).hash 55 (.of (name.rho, E name.rho) name.t) m)
  pure (ok ∧ P n ∧ ∀ j ∈ J, (s.stored j name).isSome ∧ ∃ k ∈ listing J #J j, ∃ x ∈ s.procs[k]?,
    (node gyre H E ω s (.sign name w B, listing J #J) j x.view).2)
/-- The run ends so unless the key's tape is void or a challenge is zero, and all `B` attempts are prepared unless one of their
tapes is void. `Circuit.Seldom` bounds the void tapes. -/
def Finishes : Prop := ∀ (p : Setup) H E (J : Finset (Party p)) w B m, Enough J B →
  let e : ℝ := 1 / 2 ^ 113 + (248 + 24 * B) * p.N ^ 2 / (q : ℝ) ^ 16
  1 - e ≤ (World.plain H E).Pr (endsWell H E J w B m fun _ => True) ∧
  1 - (e + B / 2 ^ 18) ≤ (World.plain H E).Pr (endsWell H E J w B m (· = B))
/-- But for luck, once `2f + 1` honest members have released at an opening, one list of polynomials moves each of them on. -/
def Closes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), p.Ok → Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let (ω, _, s) ← outcome H E 𝒜
    pure (∃ sid V, 2 * p.f + 1 ≤ #{j | ∃ v, (j, sid, .shares V v) ∈ s.said} ∧ ¬ ∃ P, ∀ n, ∀ x ∈ s.procs[n]?, x.task = sid.1 →
      x.members = some sid.2 → x.view = V → ¬ x.halted → (∃ v, (x.party, sid, .shares V v) ∈ s.said) →
      (node gyre H E ω s sid x.party V).1 matches .show .. →
      Leaves (fun y => (y.2.1.procs[n]?).map (·.view) = some (V ++ [.shown (P.map (· 0))])) (host H E ω (.take n P) (s, ()))))
    ≤ (qG + p.N * a) * luck p
/-- In any state, `T` listed members of a batch that have dealt and not locked can vote, and then each discloses. In the specification only the dealers that the
test names vote, after their test. -/
def Opens : Prop := ∀ (p : Setup) H E (ω : Coins p) (s : State p) (sid : Sid p) (J : Finset (Party p)), p.T ≤ #J →
  (∀ j ∈ J, ∃ n ∈ sid.2 j, ∃ x ∈ s.procs[n]?, x.party = j ∧ x.task = sid.1 ∧ x.members = some sid.2 ∧
    (node gyre H E ω s sid j x.view).2 = false) →
  Leaves (fun y => ∀ j ∈ J, (j, sid) ∈ y.2.1.disclosed)
    ((every J sid.2 .vote >>= fun _ => every J sid.2 .disclose).serve (host H E ω) (s, ()))
end Gyre.Engine.Progress
