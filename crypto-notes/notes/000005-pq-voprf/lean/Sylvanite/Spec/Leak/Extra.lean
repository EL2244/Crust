import Sylvanite.Spec.Final.Claims
/-!
Leakage that depends on public arguments. `S.addLeak E` completes the leakage of each call by a
program on the call's public view. An adversary can run these programs itself: `told`.
-/
namespace Sylvanite.Final
open Model Scheme
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type}

/-- The tag length and input lengths of a session, and whether Finalize was called. -/
abbrev Mark := ℕ × List ℕ × Bool

/-- The public arguments on which the trace of a call may depend. -/
inductive View
  | keyGen
  | upkeep (pk ref : Bytes)
  | request (pk tag req : Bytes)
  | value (tagLen len : ℕ)
  | check (tagLen len outLen : ℕ)
  | load (l : Load)
  | blind (tagLen : ℕ) (lens : List ℕ)
  | finalize (m : Mark) (resp : Bytes)

/-- How much the completing program may hash on a view: checking a key costs eight times a request. -/
def View.weight : View → ℕ | .request .. => 1 | .upkeep .. | .load _ => 8 | _ => 0

variable (E : View → Comp Q R (Leak → Leak'))

/-- The call `c` with its leakage completed. -/
def completed {α} (v : View) (c : Comp Q R (Leak × α)) : Comp Q R (Leak' × α) := do
  let r ← c
  (fun f => (f r.1, r.2)) <$> E v

/-- Keys carry their public key and sessions their mark. -/
@[reducible] def Scheme.addLeak (S : Scheme Q R Leak) : Scheme Q R Leak' :=
  { S with
    SK := S.SK × Bytes
    St := S.St × Mark
    secret := fun k => S.secret k.1
    ref := fun k => S.ref k.1
    keyGen := fun s => Prod.map id (Option.map fun k => (k, k.2)) <$> completed E .keyGen (S.keyGen s)
    upkeep := fun k => completed E (.upkeep k.2 (S.ref k.1)) (S.upkeep k.1)
    blindEval := fun k t r => completed E (.request k.2 t r) (S.blindEval k.1 t r)
    evaluate := fun k t x => completed E (.value t.length x.length) (S.evaluate k.1 t x)
    verify := fun k t x y => completed E (.check t.length x.length y.length) (S.verify k.1 t x y)
    validate := fun pk r => completed E (.load (.full pk r)) (S.validate pk r)
    stored := fun sh r => completed E (.load (.short sh r)) (S.stored sh r)
    blind := fun k t xs =>
      Prod.map id (Option.map (Prod.map id (·, t.length, xs.map List.length, false))) <$>
        completed E (.blind t.length (xs.map List.length)) (S.blind k t xs)
    finalize := fun st r => (fun o => ((o.1, o.2.1), o.2.2, st.2.1, st.2.2.1, true)) <$>
      completed E (.finalize st.2 r) ((fun o => (o.1.1, o.1.2, o.2)) <$> S.finalize st.1 r) }

/-- How an adversary finds the views of the calls behind each of its queries. -/
structure Teller (G : Type) (Ans : Type → G → Type) where
  τ : Type
  init : τ
  views : ∀ {L} q, Ans L q → τ → List View
  next : ∀ {L} q, Ans L q → τ → τ
  attach : ∀ {L L'} q, List (L → L') → Ans L q → Ans L' q

/-- The adversary `A`, which expects completed leakage, completing it by itself. -/
def Teller.told {G Ans α} (T : Teller G Ans) {M : Model Q R} (A : M.Adv G (Ans Leak') α) :
    M.Adv G (Ans Leak) α :=
  Prod.fst <$> wrap (fun q s => do
    let r ← call (RG := Ans Leak) q
    let fs ← alone (hon ((T.views q r s).mapM E))
    pure (T.attach q fs r, T.next q r s)) A T.init

namespace Tell
variable {L L' : Type}

def fill (fs : List (L → L')) (ls : List L) : List L' := List.zipWith (· ·) fs ls
abbrev Marks := List (Option Mark)
def started (t : Bytes) (lens : List ℕ) (req : Option Bytes) (s : Marks) : Marks :=
  s ++ [req.map fun _ => (t.length, lens, false)]
def closing (j : ℕ) (resp : Bytes) (s : Marks) : List View :=
  [.finalize ((s.getD j none).getD default) resp]
/-- Finalize ran if it leaked. -/
def closed (j : ℕ) (l : List L) (s : Marks) : Marks :=
  if l.isEmpty then s else s.set j ((s.getD j none).map fun m => (m.1, m.2.1, true))

/-! ### Servers -/

/-- The public keys with their references, and the sessions. -/
abbrev Srvs := List (Option (Bytes × Bytes)) × Marks
def Srvs.key (s : Srvs) (i : ℕ) : Bytes × Bytes := (s.1.getD i none).getD default

def opening (s : Srvs) (i : ℕ) (t : Bytes) (lens : List ℕ) : List View :=
  [.load (.full (s.key i).1 (some (s.key i).2)), .blind t.length lens]
def session (s : Srvs) (i : ℕ) (t : Bytes) (lens : List ℕ) (req resp : Option Bytes) : List View :=
  opening s i t lens ++
    [.request (s.key i).1 t (req.getD []), .finalize (t.length, lens, false) (resp.getD [])]

def srv : Teller Srv Srv.Ans where
  τ := Srvs
  init := ([], [])
  views
    | .key _, _, _ => [.keyGen]
    | .corrupt _, _, _ => []
    | .upkeep i, _, s => [.upkeep (s.key i).1 (s.key i).2]
    | .eval i t req, _, s => [.request (s.key i).1 t req]
    | .value _ t x, _, _ => [.value t.length x.length]
    | .check _ t x y, _, _ => [.check t.length x.length y.length]
    | .session i t xs _, r, s => session s i t (xs.map List.length) r.2.1 r.2.2.1
    | .start i t xs, _, s => opening s i t (xs.map List.length)
    | .finish j resp, _, s => closing j resp s.2
  next
    | .key _, r, s => (s.1 ++ [r.2], s.2)
    | .start _ t xs, r, s => (s.1, started t (xs.map List.length) r.2 s.2)
    | .finish j _, r, s => (s.1, closed j r.1 s.2)
    | _, _, s => s
  attach
    | .corrupt _, _, r => r
    | .upkeep _, fs, r => (fill fs r.1, r.2)
    | .key _, fs, r | .eval .., fs, r | .value .., fs, r | .check .., fs, r | .session .., fs, r
    | .start .., fs, r | .finish .., fs, r => (fill fs r.1, r.2)

def pop1 : Teller Pop1 Pop1.Ans where
  τ := Srvs
  init := ([], [])
  views
    | .srv q, r, s => srv.views q r s
    | .trans i t x _, r, s => r.elim [] fun r => session s i t (x.map List.length) r.1.2.1 r.1.2.2 ++
        session s i t (x.map List.length) r.2.1.2.1 r.2.1.2.2
  next
    | .srv q, r, s => srv.next q r s
    | _, _, s => s
  attach
    | .srv q, fs, r => srv.attach q fs r
    | .trans .., fs, r => r.map fun r =>
        ((fill fs r.1.1, r.1.2), (fill (fs.drop 4) r.2.1.1, r.2.1.2), r.2.2)

/-! ### Clients -/

/-- For sessions whose input lengths are `lens` of what they start on. -/
def cli {I : Type} (lens : I → List ℕ) : Teller (Cli I) fun L => Cli.Ans L where
  τ := Marks
  init := []
  views
    | .load l, _, _ => [.load l]
    | .start _ t x, _, _ => [.blind t.length (lens x)]
    | .finish j resp, _, s => closing j resp s
  next
    | .load _, _, s => s
    | .start _ t x, r, s => started t (lens x) r.2 s
    | .finish j _, r, s => closed j r.1 s
  attach
    | .load _, fs, r | .start .., fs, r | .finish .., fs, r => (fill fs r.1, r.2)

abbrev env := cli (List.map (List.length (α := Byte)))

def sides : Teller (Cli Sides) fun L => Cli.Ans L where
  τ := Refs × Marks
  init := ([], [])
  views q r s := (cli (·.1.map List.length)).views q r s.2
  next
    | .load _, r, s => (s.1 ++ [r.2], s.2)
    | .start k t x, r, s =>
      if Fair s.1 k x.2.1 x.1 x.2.2 then (s.1, started t (x.1.map List.length) r.2 s.2) else s
    | .finish j _, r, s => (s.1, closed j r.1 s.2)
  attach := (cli fun x : Sides => x.1.map List.length).attach

def pop2 : Teller Pop2 Pop2.Ans where
  τ := Refs × Marks
  init := ([], [])
  views
    | .load l, _, _ => [.load l]
    | .req _ _ t x _, _, _ => [.blind t.length (x.map List.length)]
    | .fin j b resp, _, s => closing (2 * j + b.toNat) resp s.2
  next
    | .load _, r, s => (s.1 ++ [r.2], s.2)
    | .req k k' t x x', r, s => if Fair s.1 k k' x x' then
        (s.1, started t (x.map List.length) r.2.2 (started t (x.map List.length) r.1.2 s.2)) else s
    | .fin j b _, r, s => (s.1, closed (2 * j + b.toNat) r.1 s.2)
  attach
    | .load _, fs, r | .fin .., fs, r => (fill fs r.1, r.2)
    | .req .., fs, r => ((fill fs r.1.1, r.1.2), (fill fs r.2.1, r.2.2))

def batch (m : ℕ) : Teller Batch Batch.Ans where
  τ := Refs × Marks
  init := ([], [])
  views
    | .load l, _, _ => [.load l]
    | .start _ t a, _, _ => [.blind t.length ((a 0).2.map List.length)]
    | .finish j resp, _, s => closing j resp s.2
    | .reveal _, _, _ => []
  next
    | .load _, r, s => (s.1 ++ [r.2], s.2)
    | .start ref t a, r, s =>
      if FairStart m s.1 ref a then (s.1, started t ((a 0).2.map List.length) r.2 s.2) else s
    | .finish j _, r, s => (s.1, closed j r.1 s.2)
    | .reveal _, _, s => s
  attach
    | .load _, fs, r | .start .., fs, r | .finish .., fs, r => (fill fs r.1, r.2)
    | .reveal _, _, r => r

/-- For `n` inputs per session, of length `len` of the head. -/
def unlink (n : ℕ) (len : Head → ℕ) : Teller Unlink Unlink.Ans where
  τ := Refs × Marks
  init := ([], [])
  views
    | .load l, _, _ => [.load l]
    | .start k t c, _, s => [.blind t.length (List.replicate n (len (s.1.getD k none, t, c)))]
    | .finish j resp, _, s => closing j resp s.2
    | _, _, _ => []
  next
    | .load _, r, s => (s.1 ++ [r.2], s.2)
    | .start k t c, r, s => (s.1, started t (List.replicate n (len (s.1.getD k none, t, c))) r.2 s.2)
    | .finish j _, r, s => (s.1, closed j r.1 s.2)
    | _, _, s => s
  attach
    | .load _, fs, r | .start .., fs, r | .finish .., fs, r => (fill fs r.1, r.2)
    | .show _, _, r | .challenge .., _, r => r

/-! ### Passwords -/

/-- The length of the passwords, if they have one. -/
noncomputable def lengthOf (D : PMF Bytes) : ℕ := Classical.epsilon fun n => ∀ x ∈ D.support, x.length = n

/-- For `n` inputs per session. The state also holds the password length. -/
noncomputable def pw (n : ℕ) : Teller Pw Pw.Ans where
  τ := Option ℕ × Srvs × Marks
  init := (none, ([], []), [])
  views
    | .srv q, r, s => srv.views q r s.2.1
    | .enrol _, _, _ => []
    | .steal _ t, _, s => [.value t.length (s.1.getD 0)]
    | .watch i t, r, s => session s.2.1 i t (List.replicate n (s.1.getD 0)) r.2.1 r.2.2.1
    | .start i t, _, s => opening s.2.1 i t (List.replicate n (s.1.getD 0))
    | .cli q, r, s => (cli fun _ => List.replicate n (s.1.getD 0)).views q r s.2.2
  next
    | .srv q, r, s => (s.1, srv.next q r s.2.1, s.2.2)
    | .enrol D, _, s => (some (s.1.getD (lengthOf D)), s.2)
    | .start _ t, r, s => s.1.elim s fun len =>
        (s.1, (s.2.1.1, started t (List.replicate n len) r.2 s.2.1.2), s.2.2)
    | .cli q, r, s => (s.1, s.2.1, (cli fun _ => List.replicate n (s.1.getD 0)).next q r s.2.2)
    | _, _, s => s
  attach
    | .srv q, fs, r => srv.attach q fs r
    | .enrol _, _, r => r
    | .steal .., fs, r | .watch .., fs, r | .start .., fs, r => (fill fs r.1, r.2)
    | .cli q, fs, r => (cli fun _ : Unit => []).attach q fs r

end Tell

/-- Each game on the parties `Γ'` (challengers `S'`), which leak more, is at most the game of the
told adversary on the parties `Γ`. This holds if `E` computes a function of the hash function. -/
structure Told {M : Model Q R} (Γ' : Play M Leak') (S' : Scheme Q R Leak') (Γ : Play M Leak)
    (S : Scheme Q R Leak) : Prop where
  servers : ∀ A, Γ'.servers A = Γ.servers (Tell.srv.told E A)
  omu : ∀ A, Γ'.servers (S'.omu A) = Γ.servers (S.omu (Tell.srv.told E A))
  popriv1 : ∀ b A, Γ'.servers (Prod.fst <$> wrap (trans b) A ()) =
    Γ.servers (Prod.fst <$> wrap (trans b) (Tell.pop1.told E A) ())
  pw : ∀ g p A, Γ'.pw g p A ≤ Γ.pw g p ((Tell.pw S.nOut).told E A)
  clients : ∀ lim A, Γ'.clients lim A = Γ.clients lim (Tell.env.told E A)
  verif : ∀ lim A, Γ'.verif lim A = Γ.verif lim (Tell.env.told E A)
  uniq : ∀ lim A, Γ'.uniq lim A = Γ.uniq lim (Tell.env.told E A)
  key : ∀ A, Γ'.key A = Γ.key (Tell.env.told E A)
  priv : ∀ lim b A, Γ'.clients lim (Prod.fst <$> wrap (leftRight b) A []) =
    Γ.clients lim (Prod.fst <$> wrap (leftRight b) (Tell.sides.told E A) [])
  popriv2 : ∀ lim b A, Γ'.clients lim (Prod.fst <$> wrap (pairs b) A ([], fun _ => none)) =
    Γ.clients lim (Prod.fst <$> wrap (pairs b) (Tell.pop2.told E A) ([], fun _ => none))
  batch : ∀ lim m b A, b < m → Γ'.clients lim (Prod.fst <$> wrap (batch m b) A {}) =
    Γ.clients lim (Prod.fst <$> wrap (batch m b) ((Tell.batch m).told E A) {})
  unlink : ∀ lim m D len A, (∀ h, ∀ x ∈ (D h).support, x.length = len h) →
    Γ'.clients lim ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) =
    Γ.clients lim ((fun o => decide (o.2.hidden = some o.1)) <$>
      wrap (unlink D S.nOut m) ((Tell.unlink S.nOut len).told E A) {})

/-- The counts of a told adversary, when a view costs `c` hash calls times its weight. `n.session` counts the calls
`session` and `start` of `Srv`: both have a load (weight 8), and `session` also a request (weight 1). A start at a client
has weight zero. -/
def Count.told (n : Count) (c : ℕ) : Count :=
  { n with hash := n.hash + c * (8 * n.upkeep + n.eval + 9 * n.session + 8 * n.load) }

end Sylvanite.Final
