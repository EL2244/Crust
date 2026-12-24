import RobustTables.Proof.Sound.Defs

/-! # Progress: the steps of a run that meets no luck

The claims on values, on one batch, on the parts of one list and on one list. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)
namespace Firm
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : X.Fixed) (Z : X.Cheats)

/-- The facts that hold from the key on. -/
structure Set (u : Both' Z) : Prop where
  sane : Sane C key u.2
  net : Netted g Z u
  key : u.2.2.1.desk.book.key = some key.pub
  named : u.2.1.names none ≠ none
/-- The event holds cheaters among `S`, and at least one. -/
def Event.On (e : Event p) (S : Finset p.Party) : Prop := e.all.Nonempty ∧ e.all ⊆ S ∩ C

/-! ## A batch -/
/-- Nobody has touched the batch. -/
structure Fresh (b : Name) (s : X.State) : Prop where
  stage : ∀ j, s.1.stage j b = .fresh
  spoiled : b ∉ s.1.spoiled
  chosen : s.1.chosen b = none
  made : ∀ y ∈ X.items b, y ∉ s.2.1.desk.book.made
  summed : ∀ a ∈ X.attempts b, ∀ j, (j, a) ∉ s.1.summed
  committed : ∀ a ∈ X.attempts b, ∀ j, (j, a) ∉ s.2.1.desk.committed
/-- What the batch `b` leaves alone. -/
structure Apart (b : Name) (u u' : Both' Z) : Prop where
  fresh : ∀ b' ≠ b, Fresh b' u.2 → Fresh b' u'.2
  mark : ∀ j y, X.batch y ≠ b → u'.2.2.1.desk.book.mark j y = u.2.2.1.desk.book.mark j y
  took : ∀ j a, X.batch (.attempt a) ≠ b → u'.2.2.1.desk.book.took j a = u.2.2.1.desk.book.took j a
  answered : u'.2.2.1.answered = u.2.2.1.answered
  roots : ∀ b' ≠ b, u'.1.roots b' = u.1.roots b'
/-- What a batch that ends with no event gives. -/
structure Given (b : Name) (size : ℕ) (x : List Stock) (u : Both' Z) : Prop where
  audited : ∃ K : Finset Name, #K = size ∧ x.map (·.attempt) = (X.attempts b).filter (· ∉ K)
  attempts : ∀ y ∈ x, ∀ j ∈ X.crew b \ C, u.2.2.1.desk.book.mark j (.attempt y.attempt) = some .free ∧ u.2.2.1.desk.book.took j y.attempt = y.w
  others : ∀ y ∈ X.items b, (∀ a, y ≠ .attempt a) → ∀ j ∈ X.crew b \ C, u.2.2.1.desk.book.mark j y = some .free
  clean : ∀ y ∈ x, let m := g.honest C' key u.2.1 u.2.2.2 y.attempt; Clean C u.1 y.attempt m → y = X.stocked key.1.2 y.attempt m
/-- The state in which the tests of (A2) run: all honest preparers have passed with the set `K`. -/
def Passed (b : Name) (K : Finset Name) (F : X.Front) : Prop := F.chosen b = some K ∧ ∀ j ∈ X.crew b \ C, F.stage j b = .passed
/-- The states differ in what the cheaters change and in the statements that parties have sent ahead of the message, which stay. -/
def Told (u u' : Both' Z) : Prop := ∃ t, (∀ j, u.2.1.told j ⊆ t j) ∧ Quiet g Z (u.1, { u.2.1 with told := t }, u.2.2) u'

/-! ## A list -/
/-- What the list `l` leaves alone. -/
structure Beside (l : Listing p) (u u' : Both' Z) : Prop where
  front : u'.2.1 = u.2.1
  vault : ∃ T, u'.2.2.2 = { u.2.2.2 with shifts := T } ∧ ∀ x y, u.2.2.2.shifts x = some y → T x = some y
  fixed : u'.1.fixed = u.1.fixed
  roots : u'.1.roots = u.1.roots
  named : u'.2.2.1.desk.named = u.2.2.1.desk.named
  key : u'.2.2.1.desk.book.key = u.2.2.1.desk.book.key
  made : u'.2.2.1.desk.book.made = u.2.2.1.desk.book.made
  committed : u'.2.2.1.desk.committed = u.2.2.1.desk.committed
  tries : u'.2.2.1.desk.book.tries = u.2.2.1.desk.book.tries
  took : u'.2.2.1.desk.book.took = u.2.2.1.desk.book.took
  free : ∀ j y, j ∉ l.signers ∨ y ∉ .coin l.coin :: l.items → u.2.2.1.desk.book.mark j y = some .free → u'.2.2.1.desk.book.mark j y = some .free
  answered : ∀ j n, n ≠ l.coin → u'.2.2.1.answered j n = u.2.2.1.answered j n
/-- The form of a list that the books admit. -/
structure Formed (X : Firm p) (l : Listing p) : Prop where
  card : #l.signers = p.T
  makers : ∀ y ∈ .coin l.coin :: l.items, l.signers ⊆ X.makers y
  nodup : l.items.Nodup
  some : l.positions ≠ []
  short : l.positions.length ≤ 16
/-- All honest signers hold the list at the view `v`, and have answered no dispute. -/
def Holding (v : View p) (chals : List Chal) (W : X.Held) : Prop := ∀ j ∈ v.list.signers \ C,
  W.seen j v.list.coin = some ⟨v, chals, done v⟩ ∧ (j, v.list.coin) ∈ W.holds ∧ W.answered j v.list.coin = none
/-- The list is open at all honest signers, with its attempts and the kits that were not masked. -/
def Opened (v : View p) (chals : List Chal) (W : X.Held) : Prop := ∀ j ∈ v.list.signers \ C, W.desk.book.lists j v.list.coin = some ⟨v, chals, done v⟩ ∧
  (∀ x ∈ v.list.positions, W.desk.book.mark j (.attempt x.attempt) = some (.listed v.list.coin)) ∧
  ∀ x ∈ v.list.positions.drop chals.length, W.desk.book.mark j (.kit x.kit) = some (.listed v.list.coin)
/-- The attempts after position `i` and the kits from position `n` on are free at all honest signers. -/
def Freed (l : Listing p) (i n : ℕ) (W : X.Held) : Prop := ∀ j ∈ l.signers \ C,
  (∀ x ∈ l.positions.drop (i + 1), W.desk.book.mark j (.attempt x.attempt) = some .free) ∧ ∀ x ∈ l.positions.drop n, W.desk.book.mark j (.kit x.kit) = some .free
/-- The terms of `j` with its pads, at all places up to a view. -/
def padded (W : Desk X.R) (V : Vault p) (v : View p) (chals : List Chal) (j : p.Party) : X.Opens :=
  terms C' W (values key V) (g.secrets v.list) v chals j + ∑ l ∈ v.list.signers.erase j, signed j l (g.pairPads C j v l)
/-- The terms of `j` with its pads, under one label. -/
def paddedAt (W : Desk X.R) (V : Vault p) (s : Secrets X.R) (chals : List Chal) (j : p.Party) (l : Label p) : l.Msg X.R :=
  l.gather j fun O => term C' (W.setting chals) (values key V) 0 s j l O + ∑ i ∈ O.erase j, signed j i (g.pads C l s(j, i))
/-- The reject seed (`false`) or the accept seed of `j` at a position. -/
def seedOf (W : Desk X.R) (v : View p) (i : Fin 16) (j : p.Party) (b : Bool) : X.R.K := let n := (W.setting []).kit v i; let s := (g.secrets v.list).2 i
  if b then n.accept C' s j else (n.seeds C' s j).1
/-- The message of an honest signer under the view `v`. -/
structure Stepped (W : Desk X.R) (V : Vault p) (v : View p) (chals : List Chal) (j : p.Party) (m : (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags) : Prop where
  terms : let t : Terms X.R := paddedAt C C' key g W V (g.secrets v.list) chals j (.step v)
    m.1.1.1 = t.1 ∧ m.1.1.2.1 = t.2.1 ∧ m.1.1.2.2.1 = t.2.2.1
  body : ∀ i : Fin 16, Released v i → let t : Terms X.R := paddedAt C C' key g W V (g.secrets v.list) chals j (.step v)
    let b : (p.Party → X.R.K) × Vec 5 Fq := g.stream (.body v i j ((W.setting []).chain C' v (g.secrets v.list) i j))
    (∀ l ∈ v.list.signers, m.1.1.2.2.2 i l = t.2.2.2 i l + b.1 l) ∧
    m.1.2 i = (W.setting chals).response C' v (values key V) i j + (g.stream (.lock v i j (seedOf C' g W v i j true)) : Vec 5 Fq) + b.2 ∧
    ∀ c, m.2.2 i c = g.tag v i j (.seed c (seedOf C' g W v i j c))
  chain : sent v < done v → let i : Fin 16 := .ofNat 16 (sent v); m.2.1 = g.tag v i j (.chain ((W.setting []).chain C' v (g.secrets v.list) i j))
/-- The chain of `j` after `h` refusals. -/
def chainAt (W : Desk X.R) (v : View p) (h : ℕ) (j : p.Party) : Chain X.R := let c := (W.setting []).chain C' v (g.secrets v.list) 0 j
  (c.1, c.2.1, (List.range h).map fun n => seedOf C' g W v (.ofNat 16 n) j false)
/-- Under the coin `toss` position `k` has a pick with the challenge `c`. -/
def PickAt (V : Vault p) (l : Listing p) (toss : Toss) (k : ℕ) (c : Chal) : Prop := ∃ x y r, l.positions[k]? = some x ∧ V.shifts (toss, l, k) = some y ∧
  firstRank (chalAt g.hash key l x y) = some r ∧ c = chalAt g.hash key l x y r
/-- What a dispute needs: the honest signers hold the list, and their open elements and showings are true. -/
structure Ready (w : X.Walk) (s : X.State) : Prop where
  form : Formed X w.view.list
  laid : Laid s.2.1.desk w.view.list
  within : Within w.view
  holding : Holding C w.view w.chals s.2.1
  height : w.height ≤ done w.view
  opens : ∀ j ∈ w.view.list.signers \ C, w.opens j = below w.height (padded C C' key g s.2.1.desk s.2.2 w.view w.chals j)
  last : w.height = 0 ∨ ∀ j ∈ w.view.list.signers \ C, w.last j =
    (s.2.1.desk.setting []).chain C' (bodyView w.view (w.height - 1)) (g.secrets w.view.list) (.ofNat 16 (w.height - 1)) j
/-- The record of the coordinator in a list, where `D` is the reply of the next request. -/
structure Walking (toss : Toss) (D : List Fp) (w : X.Walk) (u : Both' Z) : Prop extends Ready C C' key g w u.2 where
  fixed : ∀ y ∈ .coin w.view.list.coin :: w.view.list.items, y ∈ u.1.fixed
  opened : Opened C w.view w.chals u.2.2.1
  toss_eq : w.view.steps ≠ [] → w.view.toss = toss
  length : w.chals.length = (w.view.steps.map (·.2)).sum
  picks : ∀ k < w.chals.length, PickAt key g u.2.2.2 w.view.list toss k (w.chals.getD k 0)
  low : sent w.view ≤ w.height
  refused : ∀ k < w.height, Refused g.hash key u.2.2.2 w.view.list k
  shut : ∀ j, below w.height (w.opens j) = w.opens j
  coin : ∑ j ∈ w.view.list.signers, (w.opens j).1 = X.R.enc toss
  numbers : (w.view.steps.flatMap (·.1)).length = done w.view ∧ D.length + done w.view = w.chals.length ∧ ∀ i : Fin 16,
    ∑ j ∈ w.view.list.signers, (w.opens j).2.2.1 i = (w.view.steps.flatMap (·.1) ++ D).getD i 0
  gates : done w.view = 0 → ∀ j, (w.opens j).2.1 = 0
  guards : ∀ i : Fin 16, done w.view ≤ i → ∀ j, (w.opens j).2.2.2.1 i = 0
/-- The chains of the honest signers are true up to the height. -/
def Chained (w : X.Walk) (W : Desk X.R) : Prop := ∀ j ∈ w.view.list.signers \ C,
  if done w.view = 0 then (w.chain j).2 = ([], []) else w.chain j = chainAt C' g W w.view w.height j
/-- How a list has ended: the ending is sound, and after a pass with no event the later items are free once the list is closed. -/
def Ended (l : Listing p) (e : Name → Vec 5 Fq) (r : Ending p) (s : X.State) : Prop := r.Sound C g.hash key s.2.2 l e ∧
  match r with | .signed i n _ | .missed i n => Freed C l i n s.2.1 | _ => True
/-- The same for code that may end with an event. -/
def EndedOr (l : Listing p) (e : Name → Vec 5 Fq) (r : Except (Event p) (Ending p)) (s : X.State) : Prop :=
  match r with | .ok r => Ended C key g l e r s | .error x => x.On C l.signers
end Firm
open Firm
namespace Sound

/-! ## Facts on values -/
/-- **Agreeing sketches and zero rows make the weighted sum of the errors zero,** and an honest row is zero. -/
def RowsZero : Prop := ∀ (p : Profile) (X : Firm p) (d : X.Dispute) (ω : X.Weights) (r : Sym2 p.Party → X.Both), let S := d.view.list.signers
  (∀ (t dl : p.Party → X.Opens) (ψ : p.Party → p.Party → X.Both), (∀ j ∈ S, ∀ l ∈ S, j ≠ l → ψ j l = ψ l j) →
    (∀ j ∈ S, rowSum d ω j (t j) (dl j) (ψ j) r = 0) → dot ω (below d.height (∑ j ∈ S, (t j - dl j))) = 0) ∧
  ∀ j (t : X.Opens) (π : p.Party → X.Opens), rowSum d ω j t (below d.height (t + ∑ l ∈ S.erase j, signed j l (π l)))
    (fun l => if l ∈ S.erase j then sketch d ω (π l) (r s(j, l)) else 0) r = 0
/-- **Points that fit among `f + 1` honest ones are true,** and `f + 1` true points give the value. -/
def FitsTrue : Prop := ∀ (p : Profile) (R : Type) [Field R] (π : Points p.Party R) (S H : Finset p.Party) (y y' : p.Party → R), H ⊆ S → p.f < #H →
  (Fits π univ y' → Fits π S y → (∀ j ∈ H, y j = y' j) → ∀ j ∈ S, y j = y' j) ∧
  ∀ a v, π.Shares a Set.univ p.f y' v → (∀ j ∈ S, y j = y' j) → valueAt π a S y = v
/-- **True points of the response decode to the response,** in bundles and place by place, and the sums of (Z1) fit and meet them. -/
def Decodes : Prop := ∀ (p : Profile) (X : Firm p) (ε : ℝ) (C' : Finset p.Party) (k m : Named X.R) (s₁ μ : Vec 5 Fq) (c : Chal), X.Ok ε → #C' = p.f →
  (∀ S : Finset p.Party, #S = p.T → Clerk.decode (R := X.R) ∅ S (response C' k m s₁ μ c) = μ + scale c s₁) ∧
  (∀ t, Fits X.R.ptsQ univ (places C' k m s₁ μ c · t)) ∧
  (∀ S : Finset p.Party, p.f < #S → (fun t => ∑ s with s.val = t.val % (p.T - p.f), valueAt X.R.ptsQ (X.R.lanes.x s) S (places C' k m s₁ μ c · t)) = μ + scale c s₁) ∧
  ∀ χ : Vec 5 X.F, (∀ s, Fits X.ptsF univ fun j => laneSums χ (places C' k m s₁ μ c j) s) ∧ ∀ j,
    ∑ s, X.emb (X.R.lanes.weight (X.R.ptsQ.x j) univ s) * laneSums χ (places C' k m s₁ μ c j) s = ∑ t, χ t * X.emb (response C' k m s₁ μ c j t)
/-- The true terms of all signers sum to the true values, place by place. -/
def TermSums : Prop := ∀ (p : Profile) (X : Firm p) (ε : ℝ) (C' : Finset p.Party) (key : Key) (W : Desk X.R) (V : Vault p) (g : X.Fixed) (v : View p) (chals : List Chal),
  X.Ok ε → #C' = p.f → #v.list.signers = p.T → Within v → let S := v.list.signers; let s := g.secrets v.list
  let t := ∑ j ∈ S, terms C' W (values key V) s v chals j
  t.1 = X.R.enc (V.coins v.list.coin) ∧
  (∀ i : Fin 16, i.val < (v.steps.map (·.2)).sum → t.2.2.1 i =
    statistic key.2 (V.nonces (position v i).attempt) (chals.getD i 0) + (V.kits (position v i).kit).mask) ∧
  (sent v = 0 → 0 < done v → v.toss = V.coins v.list.coin → ∀ l ∈ S, t.2.1 l = ((W.setting []).coin v).gateKey C' s.1 l) ∧
  (sent v < done v → (∀ k < done v, TrueAt key V v chals k) → ∀ l ∈ keepers S, let i : Fin 16 := .ofNat 16 (sent v)
    t.2.2.2.1 i l = ((W.setting []).kit v (sent v)).guardKey C' (s.2 i) l) ∧
  ∀ i : Fin 16, Released v i → ∀ l ∈ S, t.2.2.2.2 i l = seedOf C' g W v i l (decide (PassesAt V v i))
/-- A further request adds its padded terms at their places. -/
def PaddedStep : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (key : Key) (W : Desk X.R) (V : Vault p) (g : X.Fixed) (j : p.Party),
  (∀ l : Listing p, padded C C' key g W V { list := l } [] j = (paddedAt C C' key g W V 0 [] j (.list l), 0)) ∧
  ∀ (v : View p) (toss : Toss) (x : List Fp × ℕ) (chals more : List Chal), (v.steps ≠ [] → v.toss = toss) → chals.length = (v.steps.map (·.2)).sum →
    let v' : View p := ⟨v.list, toss, v.steps ++ [x]⟩
    padded C C' key g W V v' (chals ++ more) j =
      padded C C' key g W V v chals j + spread (.step v') (paddedAt C C' key g W V (g.secrets v.list) (chals ++ more) j (.step v')) ∧
    (∀ i : Fin 16, done v ≤ i → (padded C C' key g W V v chals j).2.2.2.2 i = 0) ∧ (∀ i, Released v' i → bodyView v' i = v') ∧
    ∀ i < done v, bodyView v' i = bodyView v i

/-! ## The steps -/
/-- A claim for all settings in bounds. -/
def Each (P : (p : Profile) → (X : Firm p) → (C C' : Finset p.Party) → ℕ → Key → X.Fixed → X.Cheats → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (g : X.Fixed) (Z : X.Cheats), X.Fine C C' ε → P p X C C' Q key g Z
/-- The tests of (A2) on one attempt name cheaters alone. -/
def Examines : Prop := Each fun p X C C' Q key g Z => ∀ (b : Name) (K : Finset Name) (s : Salt) (a : Name) (c : p.Party → X.Claimed) (y : p.Party → X.Sums) u r u',
  a ∈ K → a ∈ X.attempts b → Passed C b K u.2.1 → (∀ j ∈ members a \ C, c j = g.truth C' u.2.1 u.2.2.2 a j) →
  (∀ j ∈ X.crew b \ C, .sums a K s (y j) ∈ u.2.1.told j ∧ y j = sums C' (u.2.1.at' (some (.attempt a))) (u.2.1.points a) a (u.2.2.2.nonces a).x
    (u.2.2.2.nonces a).mask (g.keys a) (g.early (.blend a K s)) j) →
  Runs C C' Q key g Z (examine (X.crew b) K s a (u.2.1.at' (some (.attempt a))).slot c y).run u r u' →
  Told g Z u u' ∧ ∀ e, r = .error e → e.On C (X.crew b)
/-- One batch. -/
def Prepares : Prop := Each fun _ X C C' Q key g Z => ∀ (b : Name) (size : ℕ) u r u', Firm.Set C key g Z u → Fresh b u.2 → size ≤ (X.attempts b).length →
  u.2.2.1.desk.book.tries + (X.attempts b).length ≤ Q → Runs C C' Q key g Z (prepare key.1.2 b size).run u r u' →
  Apart Z b u u' ∧ u'.2.2.1.desk.book.tries ≤ u.2.2.1.desk.book.tries + (X.attempts b).length ∧ (∀ y ∈ X.items b, y ∈ u'.1.fixed) ∧
    match r with | .error e => e.On C (X.crew b) | .ok x => Given C C' key g Z b size x u'
/-- List: all honest signers answer, and open the list. -/
def Lists : Prop := Each fun _ X C C' Q key g Z => ∀ (l : Listing _) u a u', Firm.Set C key g Z u → Formed X l →
  (∀ j ∈ l.signers \ C, (∀ y ∈ .coin l.coin :: l.items, u.2.2.1.desk.book.mark j y = some .free) ∧
    (∀ x ∈ l.positions, u.2.2.1.desk.book.took j x.attempt = x.commit) ∧ u.2.2.1.answered j l.coin = none) →
  Runs C C' Q key g Z (order (.round l.signers (.list l))) u a u' →
  Beside Z l u u' ∧ Holding C { list := l } [] u'.2.2.1 ∧ Opened C { list := l } [] u'.2.2.1 ∧
    ∀ j ∈ l.signers \ C, a j = some (paddedAt C C' key g u'.2.2.1.desk u'.2.2.2 0 [] j (.list l))
/-- A later request: all honest signers answer under the new view. -/
def Steps : Prop := Each fun p X C C' Q key g Z => ∀ (v : View p) (chals more : List Chal) (toss : Toss) (D : List Fp) u a u', Firm.Set C key g Z u → Formed X v.list →
  Holding C v chals u.2.2.1 → Opened C v chals u.2.2.1 → (v.steps ≠ [] → v.toss = toss) → D.length + done v = chals.length →
  chals.length + more.length ≤ v.list.positions.length → 0 < D.length + more.length →
  (∀ k < more.length, PickAt key g u.2.2.2 v.list toss (chals.length + k) (more.getD k 0)) →
  Runs C C' Q key g Z (order (.round v.list.signers (.step v.list.coin toss D more.length))) u a u' →
  let v' : View p := ⟨v.list, toss, v.steps ++ [(D, more.length)]⟩
  Beside Z v.list u u' ∧ Holding C v' (chals ++ more) u'.2.2.1 ∧ Opened C v' (chals ++ more) u'.2.2.1 ∧
    ∀ j ∈ v.list.signers \ C, ∃ m, a j = some m ∧ Stepped C C' key g u'.2.2.1.desk u'.2.2.2 v' (chals ++ more) j m
/-- A true showing frees the later items, and closing keeps what is free. -/
def Closes : Prop := Each fun p X C C' Q key g Z =>
  (∀ (v : View p) (chals : List Chal) (i : Fin 16) (k : p.Party → X.R.K) u u', Firm.Set C key g Z u → Formed X v.list → Opened C v chals u.2.2.1 → i.val < done v →
    done v ≤ chals.length → (∀ j ∈ v.list.signers \ C, k j = seedOf C' g u.2.2.1.desk v i j true) →
    Runs C C' Q key g Z (order (.notice v.list.signers (.show v.list.coin i k))) u () u' → Beside Z v.list u u' ∧ Freed C v.list i chals.length u'.2.2.1) ∧
  ∀ (l : Listing p) u u', Runs C C' Q key g Z (order (.notice l.signers (.close l.coin))) u () u' →
    Beside Z l u u' ∧ ∀ j y, u.2.2.1.desk.book.mark j y = some .free → u'.2.2.1.desk.book.mark j y = some .free
/-- A dispute names cheaters alone, or all open elements sum to the true terms. -/
def Disputes : Prop := Each fun _ X C C' Q key g Z => ∀ (w : X.Walk) u r u', Firm.Set C key g Z u → Ready C C' key g w u.2 →
  Runs C C' Q key g Z (dispute w).run u r u' → Beside Z w.view.list u u' ∧ match r with
    | .error e => e.On C w.view.list.signers
    | .ok _ => below w.height (∑ j ∈ w.view.list.signers,
        (terms C' u.2.2.1.desk (values key u.2.2.2) (g.secrets w.view.list) w.view w.chals j - below w.height (w.opens j))) = 0
/-- (Z1) and (Z2): all points of the response are true, or cheaters are named and the response is formed. -/
def Rescues : Prop := Each fun p X C C' Q key g Z => ∀ (v : View p) (chals : List Chal) (i : Fin 16) (k : p.Party → X.R.K) (y : p.Party → Vec 5 Fq) u r u',
  Firm.Set C key g Z u → Formed X v.list → Laid u.2.2.1.desk v.list → Within v → (∀ x ∈ .coin v.list.coin :: v.list.items, x ∈ u.1.fixed) →
  Holding C v chals u.2.2.1 → Opened C v chals u.2.2.1 → Released v i → bodyView v i = v → done v ≤ chals.length →
  (∀ j ∈ v.list.signers \ C, k j = seedOf C' g u.2.2.1.desk v i j true ∧ y j = (u.2.2.1.desk.setting chals).response C' v (values key u.2.2.2) i j) →
  Runs' C C' Q key g Z (rescue' v i (chals.getD i 0) k y) u r u' → Beside Z v.list u u' ∧ match r with
    | none => Freed C v.list i chals.length u'.2.2.1 ∧ ∀ j ∈ v.list.signers, y j = (u.2.2.1.desk.setting chals).response C' v (values key u.2.2.2) i j
    | some (e, z) => e.On C v.list.signers ∧ z = (u.2.2.2.nonces (position v i).attempt).mask + modq (scale (chals.getD i 0) key.2.1)
/-- The bodies of one request open in order, up to the end of the list. -/
def Releases : Prop := Each fun p X C C' Q key g Z => ∀ (e : Name → Vec 5 Fq) (toss : Toss) (D : List Fp) (m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags)
  (n : ℕ) (w : X.Walk) u r u', Firm.Set C key g Z u → Walking C C' key g Z toss D w u → Chained C C' g w u.2.2.1.desk → w.height + n = done w.view →
  (∀ j ∈ w.view.list.signers \ C, Stepped C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j (m j)) → (∀ i, Released w.view i → bodyView w.view i = w.view) →
  Runs' C C' Q key g Z (release' key.pub e m (List.range' w.height n) w).run u r u' → Beside Z w.view.list u u' ∧ match r with
    | .ok (.inl w') => w'.view = w.view ∧ w'.chals = w.chals ∧ w'.height = done w.view ∧ Walking C C' key g Z toss D w' u' ∧ Chained C C' g w' u'.2.2.1.desk
    | .ok (.inr x) => Ended C key g w.view.list e x u'.2
    | .error x => x.On C w.view.list.signers
/-- The requests after List. -/
def Rounds : Prop := Each fun _ X C C' Q key g Z => ∀ (e : Name → Vec 5 Fq) (toss : Toss) (plan : List ℕ) (D : List Fp) (w : X.Walk) u r u',
  Firm.Set C key g Z u → Walking C C' key g Z toss D w u → Chained C C' g w u.2.2.1.desk → w.height = done w.view →
  w.chals.length + plan.sum = w.view.list.positions.length → (D.length :: plan).IsChain (fun a b => 0 < a + b) → (D.length :: plan).getLast? = some 0 →
  Runs' C C' Q key g Z (rounds' key.pub e toss plan D w).run u r u' → Beside Z w.view.list u u' ∧ EndedOr C key g w.view.list e r u'.2
/-- One list. -/
def Serves : Prop := Each fun _ X C C' Q key g Z => ∀ (e : Name → Vec 5 Fq) (l : Listing _) (plan : List ℕ) u r u', Firm.Set C key g Z u → Formed X l →
  (∀ j ∈ l.signers \ C, (∀ y ∈ .coin l.coin :: l.items, u.2.2.1.desk.book.mark j y = some .free) ∧
    (∀ x ∈ l.positions, u.2.2.1.desk.book.took j x.attempt = x.commit) ∧ u.2.2.1.answered j l.coin = none) →
  (∀ y ∈ .coin l.coin :: l.items, y ∈ u.1.fixed) → plan.sum = l.positions.length → (0 :: plan ++ [0]).IsChain (fun a b => 0 < a + b) →
  Runs' C C' Q key g Z (serve' key.pub e l plan) u r u' → Beside Z l u u' ∧ Ended C key g l e r u'.2

end Sound
end RobustTables
