import Ogive.Proof.Plan.ThreeSteps
/-! # Three signers: what the books meet while no check has failed -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
variable {Γ : Setting} (v : Way) (β : Books Γ) (e : Extra Γ)

/-- The party took the block of the attempt, and the attempt holds the sum of its complete content. -/
def Held (i : Γ.Party) (x : Attempt) : Prop := ∃ a o w P, ∃ t : Fin 64, (i, x.pid, a) ∈ e.taken ∧ β.opens (i, x.pid, a) = some o ∧
  e.plan (x.pid, a) = some (o.K, w) ∧ β.pools x.pid = some P ∧ t.val < o.K ∧ x = ⟨x.pid, a + t, P.toss, w t, o.ct⟩
/-- The places that the stages before number t covered. -/
def startOf (i : Γ.Party) (d₁ : Hash) : ℕ → ℕ | 0 => 0 | t + 1 => (β.stages (i, d₁))[t]?.elim 0 (·.done)
/-- Pools and blocks. -/
structure TidyBlocks : Prop where
  cap : β.tosses ≤ Γ.Qa
  pools : ∀ pid P, β.pools pid = some P → Seated .three P.S ∧ β.key.isSome ∧ β.base pid + P.J ≤ β.tosses
  bases : ∀ pid pid' P P', β.pools pid = some P → β.pools pid' = some P' → pid ≠ pid' → β.base pid + P.J ≤ β.base pid' ∨ β.base pid' + P'.J ≤ β.base pid
  sent : ∀ i pid a K x, β.sent (i, pid, a) = some (K, x) →
    ∃ P ∈ β.pools pid, Sits i P ∧ 1 ≤ K ∧ K ≤ 64 ∧ a + K ≤ P.J ∧ a + K ≤ e.next (i, pid) ∧ (padsOf K x.2).isSome
  ranges : ∀ i pid a a' K x, β.sent (i, pid, a) = some (K, x) → (β.sent (i, pid, a')).isSome → a < a' → a + K ≤ a'
  opens : ∀ i pid a o, β.opens (i, pid, a) = some o → ∃ x P, β.sent (i, pid, a) = some (o.K, x) ∧ β.seat i pid = some P ∧ o.cm P.p = x.1 ∧ o.sum = below o.K o.sum
  contents : ∀ y y' o o', β.opens y = some o → β.opens y' = some o' → o.ct = o'.ct → y.2 = y'.2 ∧ o = o'
  plan : ∀ pid a K w, e.plan (pid, a) = some (K, w) → w = below K w ∧ ∃ P ∈ β.pools pid, ∃ cm sum, β.Complete P.S pid a K cm sum
  planned : ∀ pid a P K cm sum, β.pools pid = some P → β.Complete P.S pid a K cm sum → (e.plan (pid, a)).isSome
  taken : ∀ y ∈ e.taken, (β.opens y).isSome ∧ (e.plan y.2).isSome
  mark : ∀ i y x, e.mark i y = some x → y = (x.pid, x.j) ∧ Held β e i x
/-- Lists and their stages. -/
structure TidyLists : Prop where
  lists : ∀ i d l, β.lists (i, d) = some l → ∃ P ∈ β.pools l.pid, Sits i P ∧ l.more.pid = l.pid ∧ l.more.S = P.S ∧ l.mu.length = 64 ∧ 1 ≤ l.places.length ∧
    l.places.length ≤ 64 ∧ l.places.map (fun x => (x.pid, x.j)) = l.more.places ∧ l.more.places.Nodup ∧ ∀ x ∈ l.places, Held β e i x ∧ ∃ P' ∈ β.pools x.pid, P'.S = P.S
  same : ∀ i i' d l l', β.lists (i, d) = some l → β.lists (i', d) = some l' → l = l'
  live : ∀ d, (β.live d).isSome ↔ ∃ i l, β.lists (i, d) = some l ∧ β.Opens l.more.S d
  verdicts : v.direct → ∀ i d l y, β.lists (i, d) = some l → β.live d = some y → y.length = l.places.length
  empty : ∀ y, β.lists y = none → β.stages y = [] ∧ β.gave y = none ∧ β.sealed y = none ∧ e.coined y = none ∧ e.digs y = [] ∧ e.lbs y = none ∧ y ∉ e.shown
  coined : ∀ i d, (e.coined (i, d)).isSome → (β.live d).isSome
  stage : ∀ i d l t y, β.lists (i, d) = some l → (β.stages (i, d))[t]? = some y → y.st.kit = y.rq.sizes.2 ∧ 1 ≤ y.rq.sizes.1 ∧ y.done ≤ l.places.length ∧
    y.done = startOf β i d t + y.rq.sizes.1 ∧ e.coined (i, d) = some y.coin ∧ (y.st.places.map (·.1)).Pairwise (· < ·) ∧
    (∀ z ∈ y.st.places, startOf β i d t ≤ z.1 ∧ z.1 < y.done ∧ l.places[z.1]? = some z.2.1) ∧ y.st.kit + y.st.places.length ≤ e.kits (i, l.pid) ∧
    ∀ g, y.st.o g = below y.st.places.length (y.st.o g)
  first : ∀ x y, (β.stages x)[0]? = some y → y.rq = .first y.rq.sizes.1 y.rq.sizes.2 y.coin
  later : ∀ x t y y', (β.stages x)[t]? = some y → (β.stages x)[t + 1]? = some y' →
    y'.d₂ = y.d₂ ∧ ∃ told, y'.rq = .later y'.rq.sizes.1 y'.rq.sizes.2 told ∧ told = below y.st.places.length told
  kits : ∀ i d d' l l' (t t' : ℕ) y y', β.lists (i, d) = some l → β.lists (i, d') = some l' → l.pid = l'.pid → (β.stages (i, d))[t]? = some y →
    (β.stages (i, d'))[t']? = some y' → (d, t) ≠ (d', t') → y.st.kit + y.st.places.length ≤ y'.st.kit ∨ y'.st.kit + y'.st.places.length ≤ y.st.kit
  gave : ∀ x y, β.gave x = some y → ∃ z ∈ (β.stages x).getLast?, 1 ≤ y.n ∧ y.n ≤ z.st.places.length ∧ y.told = below z.st.places.length y.told
  sealed : ∀ i d l, β.lists (i, d) = some l → (β.sealed (i, d)).isSome → ∀ q, l.more.S q ≠ Γ.u → (β.gave (l.more.S q, d)).isSome ∧ (β.sealed (l.more.S q, d)).isSome
  shown : ∀ x ∈ e.shown, (β.gave x).isSome
/-- Digests, in the games that read them. -/
structure TidyDigests : Prop where
  length : ∀ x, (e.digs x).length = (β.stages x).length
  dig : ∀ x (t : ℕ) y z, (β.stages x)[t]? = some y → (e.digs x)[t]? = some z → z.coin = y.coin ∧ (z.n, z.kit) = y.rq.sizes ∧ z.places = y.st.places ∧ (z.told = none ↔ t = 0) ∧
    ∀ l P c n kit told, β.at x.1 x.2 = some (l, P) → z.told = some c → y.rq = .later n kit told → c.1 (P.p + 1) = told
  stages : ∀ x x' (t t' : ℕ) z z', (e.digs x)[t]? = some z → (e.digs x')[t']? = some z' → z.d = z'.d →
    x.2 = x'.2 ∧ t = t' ∧ (e.digs x).take (t + 1) = (e.digs x').take (t + 1)
  label : ∀ x, (e.lbs x).isSome ↔ (β.gave x).isSome
  call : ∀ x y c l P, β.gave x = some y → e.lbs x = some c → β.at x.1 x.2 = some (l, P) → c.2.1 = y.n ∧ c.1.1 (P.p + 1) = y.told
  labels : ∀ x x' c c', e.lbs x = some c → e.lbs x' = some c' → c.2.2 = c'.2.2 → x.2 = x'.2 ∧ e.digs x = e.digs x' ∧ c = c'
  pbs : ∀ i d d' y y', β.gave (i, d) = some y → β.gave (i, d') = some y' → y.pb = y'.pb → d = d'
  sealed : ∀ i d l, β.lists (i, d) = some l → ((β.sealed (i, d)).isSome ↔ ∃ c, ∀ q, l.more.S q ≠ Γ.u → e.lbs (l.more.S q, d) = some c)
/-- Closed stages, in the games that read requests. -/
structure TidyClosed : Prop where
  listed : ∀ d, β.closed d ≠ [] → (β.live d).isSome
  before : ∀ d (t : ℕ) c, (β.closed d)[t]? = some c → t + 1 < (β.closed d).length → c.first = none
  closed : ∀ i d l (t : ℕ) c, β.lists (i, d) = some l → (β.closed d)[t]? = some c → ∀ q, l.more.S q ≠ Γ.u → ∃ y ∈ (β.stages (l.more.S q, d))[t]?,
    y.st.places = c.st.places ∧ y.st.kit = c.st.kit ∧ (Hidden l.more.S q → c.st.o q = y.st.o q) ∧
    ∃ y₀ ∈ (β.stages (i, d))[t]?, y.rq = expected ((β.closed d).take t).getLast? q y₀.rq
  first : v.direct → ∀ d, ∀ c ∈ β.closed d, c.first = firstOf ((β.live d).getD []) c.st.places
  sealed : ∀ i d l, β.lists (i, d) = some l → ((β.sealed (i, d)).isSome ↔ ∃ n c, β.Releases l.more.S d n c ∧ (c.st.places[n - 1]?).isSome)
structure Tidy : Prop where
  (blocks : TidyBlocks β e) (lists : TidyLists v β e) (digests : ¬ v.named → TidyDigests β e) (closed : v.named → TidyClosed v β)
/-- No check has failed. -/
def Extra.Fine (e : Extra Γ) : Prop := ¬ e.odd ∧ ¬ e.lost
/-- **The books stay tidy,** on any answers, and a failed check stays. -/
def Tidies : Prop := ∀ (Γ : Setting) (v : Way), Tidy v (.start : Books Γ) .start ∧ ∀ a x₀ (x : Op Γ) β e,
  (¬ e.Fine → answer v a x₀ x β e = pure (junk x, β, e)) ∧ (1 ≤ v.level → Tidy v β e → Leaves (fun y => y.2.2.Fine → Tidy v y.2.1 y.2.2) (answer v a x₀ x β e))

/-! ## Values on fixed tables -/
abbrev Table (Γ : Setting) := (z : Cell Γ) → z.Ans
/-- What honest code and public calls read on the table g, where w is written. -/
def seen (m : Mode) (A : Mat) (g : Table Γ) (w : Written Γ) (z : Ora .three Γ) : z.Ans := Hop.eval g (look m A w z)
def seenPub (g : Table Γ) (w : Written Γ) (z : Ora .three Γ) : z.Ans := Hop.eval g (pub w z)
/-- No later step writes at the point. -/
def Settled : Ora .three Γ → Prop
  | .inr (.inl (.commit ..)) | .inr (.inl (.mask ..)) => False
  | .inr (.inl (.shift _ d₁ _)) => (β.live d₁).isSome
  | .inr (.inl (.stream _ pid _ (.nonce ..))) | .inr (.inl (.stream _ pid _ (.noise ..))) => (β.pools pid).isSome
  | _ => True
/-- **Settled points keep their values,** on any answers of the cells. -/
def Settles : Prop := ∀ (Γ : Setting) (v : Way) (x : Op Γ) (s : All Γ), 1 ≤ v.level → Tidy v s.2.2.1 s.2.2.2.1 →
  Leaves (fun y => y.2.1 = s.1 ∧ y.2.2.1 = s.2.1 ∧ ∀ z, Settled s.2.2.1 (.inr (.inl z)) → y.2.2.2.2.2 z = s.2.2.2.2 z ∧ Settled y.2.2.2.1 (.inr (.inl z))) (host v x s)
/-- Cells outside a special family read the table g. -/
def fixOff {Z : Type} {V : Z → Type} (sp : Z → Prop) (g : (z : Z) → V z) (z : Z) : Prog Z V (V z) := if sp z then call z else pure (g z)
/-- **Mixed tables.** A bound on lazy special cells at each table for the other cells is a bound. -/
def Mixes : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (sp : Z → Prop) (p p' : Prog Z V Bool),
  (∀ g, lazy ν (p.via (fixOff sp g)) (fun _ => none) true ≤ lazy ν (p'.via (fixOff sp g)) (fun _ => none) true) →
  lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true
end Ogive.Three.Proof
