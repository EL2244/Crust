import Ogive.Proof.Plan.ThreeTidy
/-! # Three signers: the results of a call of the vault, on any answers -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
variable {Γ : Setting}

section
variable (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (d₁ : Hash)
def noteOpen (pid : Hash) (a : ℕ) (o : Opened Γ) : Books Γ := { β with opens := update β.opens (i, pid, a) (some o) }
def noteList (l : Listed (Ask .three Γ)) : Books Γ := { β with lists := update β.lists (i, d₁) (some l) }
def noteStage (y : Scored Γ) : Books Γ := { β with stages := update β.stages (i, d₁) (β.stages (i, d₁) ++ [y]) }
def noteGave (y : Gave Γ) : Books Γ := { β with gave := update β.gave (i, d₁) (some y) }
/-- The marks of the listed attempts are taken off. -/
def Extra.unmark (l : List (Hash × ℕ)) : Extra Γ := { e with mark := update e.mark i fun x => if x ∈ l then none else e.mark i x }
/-- The attempts of a block. -/
def blockAt (P : Pool Γ) (pid : Hash) (a K : ℕ) (w : Fin 64 → Vec 6 Fq) (ct : Hash) : List Attempt :=
  ((List.finRange 64).filter (·.val < K)).map fun t : Fin 64 => ⟨pid, a + t, P.toss, w t, ct⟩
/-- The coin, d₂ and the places covered at the start of a Score. -/
def Begun (coin : Fin 3 → Key) (d₂ : Hash) (done : ℕ) : Request Γ → Prop
  | .first _ _ c => coin = c ∧ done = 0
  | _ => ∀ y ∈ (β.stages (i, d₁)).getLast?, coin = y.coin ∧ d₂ = y.d₂ ∧ done = y.done
/-- Places of the list l in order, among the n places from start on. -/
def Picked (l : List Attempt) (start n : ℕ) (places : List (ℕ × Attempt × Pick)) : Prop :=
  (places.map (·.1)).Pairwise (· < ·) ∧ ∀ z ∈ places, start ≤ z.1 ∧ z.1 < start + n ∧ l[z.1]? = some z.2.1
/-- What the Claim of a Score holds. -/
def ToldBy (p : Fin 3) (told : Option (Told Γ)) : Request Γ → Prop
  | .later _ _ x => ∀ y ∈ (β.stages (i, d₁)).getLast?, e.digs (i, d₁) ≠ [] → ∃ c, told = some c ∧ c.1 = update y.st.o (p + 1) x
  | _ => told = none
/-- All other honest parties have sent Release on lb. -/
def LastOn (P : Pool Γ) (lb : Hash) : Prop := ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (e.lbs (P.S q, d₁)).map (·.2.2) = some lb
end
/-- The flags of an opening: a place is live until a live place has passed. -/
def Chain : Bool → List (Bool × Bool) → Prop
  | _, [] => True
  | live, y :: l => y.1 = live ∧ (y.2 → live) ∧ Chain (live && !y.2) l
/-- The call changes nothing. -/
def Idle (β : Books Γ) : (x : Op Γ) → x.Reply → Prop
  | .name .., _ => True
  | .commit i pid _ _, r => β.seat i pid = none ∧ r = none
  | .open .., r | .take .., r => r = none
  | .list i r _, _ => β.key = none ∨ β.seat i r.pid = none
  | .coin .., r => r = false
  | .score i d₁ _, _ | .release i d₁ _ _, _ => β.key = none ∨ β.at i d₁ = none
  | .shows i d₁ _, r => β.at i d₁ = none ∧ r = false
  | _, _ => False
/-- The record of a Score. -/
structure Scores (β : Books Γ) (i : Γ.Party) (d₁ : Hash) (l : Listed (Ask .three Γ)) (rq : Request Γ) (done : ℕ) (y : Scored Γ) : Prop where
  same : y.rq = rq
  begun : Begun β i d₁ y.coin y.d₂ done rq
  ends : y.done = done + rq.sizes.1
  kit : y.st.kit = rq.sizes.2
  picked : Picked l.places done rq.sizes.1 y.st.places
  cut : ∀ g, y.st.o g = below y.st.places.length (y.st.o g)
/-- **The results of step.** -/
inductive Next (v : Way) (a : Rho × Mat) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ) : (x : Op Γ) → x.Reply → Books Γ → Extra Γ → Prop
  | dead {x r β' e'} : ¬ e'.Fine → Next v a x₀ β e x r β' e'
  | idle {x r} : Idle β x r → Next v a x₀ β e x r β e
  | ora z y : Next v a x₀ β e (.ora z) y { β with asked := reads z y ++ β.asked } e
  | deal rest : Next v a x₀ β e (.deal rest) (x₀.map (Common.image a.2))
      { β with key := x₀.map fun x => (rest, Common.image a.2 x + Common.image a.2 ((model Γ).rest rest)) } e
  | toss pid S J named (toss : Hash) : Next v a x₀ β e (.toss pid S J named) toss
      { β with pools := update β.pools pid (some ⟨S, 0, toss, J, 0, 0, 0, named⟩), base := update β.base pid β.tosses, tosses := β.tosses + J } e
  | commitNo {i pid b K P r} : β.seat i pid = some P → r = none ∨ r = some none →
      Next v a x₀ β e (.commit i pid b K) r β { e with next := update e.next (i, pid) (b + K) }
  | commit {i pid b K P} (x : Hash × Pads Γ) (strings) : β.seat i pid = some P → (padsOf K x.2).isSome →
      Next v a x₀ β e (.commit i pid b K) (some (some (x.1, strings))) { β with sent := update β.sent (i, pid, b) (some (K, x)) }
        { e with next := update e.next (i, pid) (b + K) }
  | «open» {i pid b K cm sum P} (ct y) : β.seat i pid = some P → (β.sent (i, pid, b)).map (·.2.1) = some (cm P.p) →
      (∀ y o, β.opens y = some o → o.ct = ct → y.2 = (pid, b) ∧ o = ⟨K, cm, sum, ct⟩) →
      ¬ (noteOpen β i pid b ⟨K, cm, sum, ct⟩).Complete P.S pid b K cm sum →
      Next v a x₀ β e (.open i pid b K cm sum) (some (ct, y)) (noteOpen β i pid b ⟨K, cm, sum, ct⟩) e
  | complete {i pid b K cm sum P} (ct y w) : β.seat i pid = some P → (β.sent (i, pid, b)).map (·.2.1) = some (cm P.p) →
      (∀ y o, β.opens y = some o → o.ct = ct → y.2 = (pid, b) ∧ o = ⟨K, cm, sum, ct⟩) →
      (noteOpen β i pid b ⟨K, cm, sum, ct⟩).Complete P.S pid b K cm sum → w = below K w →
      Next v a x₀ β e (.open i pid b K cm sum) (some (ct, y)) (noteOpen β i pid b ⟨K, cm, sum, ct⟩) { e with plan := update e.plan (pid, b) (some (K, w)) }
  | takeNo {i pid b K sd} (l) : Next v a x₀ β e (.take i pid b K sd) none { β with asked := l ++ β.asked } e
  | take {i pid b K sd P o} (l w) : β.seat i pid = some P → β.opens (i, pid, b) = some o → e.plan (pid, b) = some (K, below K w) →
      Next v a x₀ β e (.take i pid b K sd) (some w) { β with asked := l ++ β.asked }
        (Extra.free { e with taken := (i, pid, b) :: e.taken } i (blockAt P pid b K w o.ct))
  | list {i r places P} (mu d₁ mine) : β.key.isSome → β.seat i r.pid = some P → mu.length = 64 → SameList β i d₁ ⟨r.pid, mu, places, r⟩ →
      ¬ (noteList β i d₁ ⟨r.pid, mu, places, r⟩).Opens P.S d₁ →
      Next v a x₀ β e (.list i r places) mine (noteList β i d₁ ⟨r.pid, mu, places, r⟩) (e.unmark i r.places)
  | opening {i r places P} (mu d₁ mine) (y : List (Bool × Bool)) : β.key.isSome → β.seat i r.pid = some P → mu.length = 64 →
      SameList β i d₁ ⟨r.pid, mu, places, r⟩ → (noteList β i d₁ ⟨r.pid, mu, places, r⟩).Opens P.S d₁ →
      (if v.direct then y.length = places.length ∧ Chain true y else y = []) →
      Next v a x₀ β e (.list i r places) mine { noteList β i d₁ ⟨r.pid, mu, places, r⟩ with live := update β.live d₁ (some (y.map (·.2))) }
        { e.unmark i r.places with placed := ((places.zip y).filter (·.2.1)).map (fun x => (x.1.pid, x.1.j)) ++ e.placed }
  | coin {i d₁ c l P} : β.at i d₁ = some (l, P) → (β.live d₁).isSome →
      Next v a x₀ β e (.coin i d₁ c) true β { e with coined := update e.coined (i, d₁) (some c) }
  | scoreDigest {i d₁ rq l P} (done y told d o o') : ¬ v.named → β.at i d₁ = some (l, P) → Scores β i d₁ l rq done y → ToldBy β e i d₁ P.p told rq →
      SameStage e i d₁ ⟨y.coin, told, rq.sizes.1, rq.sizes.2, y.st.places, d⟩ →
      Next v a x₀ β e (.score i d₁ rq) (y.st.places.map (·.1), o, o', y.T) (noteStage β i d₁ y)
        { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [⟨y.coin, told, rq.sizes.1, rq.sizes.2, y.st.places, d⟩])
                 kits := update e.kits (i, l.pid) (rq.sizes.2 + y.st.places.length) }
  | scoreName {i d₁ rq l P} (done y o o') : v.named → β.at i d₁ = some (l, P) → Scores β i d₁ l rq done y →
      ¬ (noteStage β i d₁ y).Closes P.S d₁ (β.stages (i, d₁)).length rq →
      Next v a x₀ β e (.score i d₁ rq) (y.st.places.map (·.1), o, o', y.T) (noteStage β i d₁ y)
        { e with kits := update e.kits (i, l.pid) (rq.sizes.2 + y.st.places.length) }
  | close {i d₁ rq l P} (done y o o' d first) : v.named → β.at i d₁ = some (l, P) → Scores β i d₁ l rq done y →
      (noteStage β i d₁ y).Closes P.S d₁ (β.stages (i, d₁)).length rq →
      (∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d₁))[(β.stages (i, d₁)).length]?.map (·.st.places) = some y.st.places) →
      (v.direct → first = firstOf ((β.live d₁).getD []) y.st.places) →
      Next v a x₀ β e (.score i d₁ rq) (y.st.places.map (·.1), o, o', y.T)
        { noteStage β i d₁ y with closed := update β.closed d₁ (β.closed d₁ ++
          [⟨d, ⟨y.st.places, rq.sizes.2, (noteStage β i d₁ y).shown P.S d₁ (β.stages (i, d₁)).length y.st.o⟩, first⟩]) }
        { e with kits := update e.kits (i, l.pid) (rq.sizes.2 + y.st.places.length) }
  | releaseDigest {i d₁ n told l P} (pb z keys c lb y) : ¬ v.named → β.at i d₁ = some (l, P) → (β.stages (i, d₁)).getLast? = some y →
      c.1 = update y.st.o (P.p + 1) told → SameCall β e i d₁ pb (c, n, lb) → ¬ LastOn e d₁ P lb →
      Next v a x₀ β e (.release i d₁ n told) (z, keys) (noteGave β i d₁ ⟨n, told, pb, z, keys⟩)
        { e with gives := e.gives + 1, lbs := update e.lbs (i, d₁) (some (c, n, lb)) }
  | releaseLast {i d₁ n told l P} (pb z keys c lb y sealed) : ¬ v.named → β.at i d₁ = some (l, P) → (β.stages (i, d₁)).getLast? = some y →
      c.1 = update y.st.o (P.p + 1) told → SameCall β e i d₁ pb (c, n, lb) → LastOn e d₁ P lb →
      Next v a x₀ β e (.release i d₁ n told) (z, keys) (unsealed (noteGave β i d₁ ⟨n, told, pb, z, keys⟩) P d₁ sealed)
        { e with gives := e.gives + 1, lbs := update e.lbs (i, d₁) (some (c, n, lb)) }
  | releaseName {i d₁ n told l P} (pb z keys) : v.named → β.at i d₁ = some (l, P) →
      (∀ c, (noteGave β i d₁ ⟨n, told, pb, z, keys⟩).Releases P.S d₁ n c → c.st.places[n - 1]? = none) →
      Next v a x₀ β e (.release i d₁ n told) (z, keys) (noteGave β i d₁ ⟨n, told, pb, z, keys⟩) { e with gives := e.gives + 1 }
  | releaseEvent {i d₁ n told l P} (pb z keys c sealed) : v.named → β.at i d₁ = some (l, P) →
      (noteGave β i d₁ ⟨n, told, pb, z, keys⟩).Releases P.S d₁ n c → (c.st.places[n - 1]?).isSome →
      Next v a x₀ β e (.release i d₁ n told) (z, keys) (unsealed (noteGave β i d₁ ⟨n, told, pb, z, keys⟩) P d₁ sealed) { e with gives := e.gives + 1 }
  | showsNo {i d₁ value l P} : β.at i d₁ = some (l, P) → β.sealed (i, d₁) ≠ some value →
      Next v a x₀ β e (.shows i d₁ value) false β { e with shown := (i, d₁) :: e.shown }
  | shows {i d₁ value l P} : β.at i d₁ = some (l, P) → β.sealed (i, d₁) = some value →
      Next v a x₀ β e (.shows i d₁ value) true β (Extra.free { e with shown := (i, d₁) :: e.shown } i (l.places.drop (called β i d₁ + 1)))
end Ogive.Three.Proof
