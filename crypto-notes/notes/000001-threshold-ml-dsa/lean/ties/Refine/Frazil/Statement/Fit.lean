import Refine.Frazil.Statement.Coordinator
import Refine.Frazil.Statement.Party
/-! # A holder reads what the coordinator writes

Sections 5, 6, 8, 11 and 12 of specs/frazil.md, on the specification alone. -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Holder Desk
open frazil.profile (Profile)
open Common (Bytes)

/-- A name with a whole digest and an index of two bytes, and its short form. -/
def Whole (x : Ident) : Prop := x.1.length = 64 ∧ x.2 < 2 ^ 16
def brief (x : Ident) : Ident := (x.1.take 8, x.2)
/-- The first eight bytes of the name find its batch. -/
def Finds (m : Store) (x : Ident) : Prop := Whole x ∧ ∃ h ∈ m.held (x.1.take 8), bytes h.digest.val = x.1

/-- The group as holders store it, if the coordinator's names signers. -/
def unnamed (g : key.Group) : key.Group := if Naming g.profile then { g with profile := { g.profile with guards := .Signers 0#u32 } } else g
/-- **Requests.** The request is that of the engine with its name, and a holder whose salt stands at its place admits it, if its caller has
admitted the signers that it names. -/
def Requests : Prop := ∀ g o (r : seed_engine.name.Request), r.kid = g.kid → r.setup = g.setup → r.preparers.val = everyone g.profile →
  r.outsiders.val = 0 → bodyOf g.profile (orderBytes o) = .ok (bytes r.body.val) →
  let b := requestOn g (bytes r.body.val) (r.salts.val.map (bytes ·.val))
  b = requestBytes r ∧ batchName b = rid r [] ∧ ∀ (P : party.Party) s, FitParty P → Tabled g.profile → P.signer.share.group = unnamed g →
    (namedSet g.profile = 0 ∨ namedSet g.profile ∈ nats P.admitted.val) → P.salt = some s → P.work = none →
    P.stock.val.length < 64 → s.kid = g.kid → s.setup = g.setup → Admits g.profile o → r.salts.val.length = g.profile.n.val →
    r.salts.val[P.signer.share.me.val]? = some s.bytes → admitted P b = .ok (s, r, o, namedSet g.profile)

/-- **Commitments.** The message names the batch and has the length that take asks for. Each attempt that waits gets the w* and d_a that the
coordinator keeps. -/
def Commitments : Prop := ∀ g (b : Board) γ o parts out b', b.add g γ o parts = .ok (out, b') → γ.length = 64 → (∀ s ∈ b.batches, s.digest ≠ γ) →
  out.take 8 = γ.take 8 ∧ out.length = 8 + 2688 * o.attempts.val ∧ ∀ h h', bytes h.digest.val = γ → Took h (out.drop 8) h' →
    ∀ a < o.attempts.val, ∀ x, h.attempts.val[a]? = some (some x) → x.mark = .Sent →
      ∃ y, h'.attempts.val[a]? = some (some y) ∧ y.mark = .Free ∧ ∃ k ∈ b'.kept (γ, a), IsDigits y.w.val k.w ∧ bytes y.d.val = k.d

/-- **List.** A signer reads the coin and the positions. If its tests pass, it opens the list on the coordinator's formula for d₁, at the μ of the approval and
the d_a that the signer holds, with a wait
or without, and in the form that the entry names. -/
def Lists : Prop := ∀ aes (s : list.Signer) (m : Memory) S coin (l : List (Ident × Ident)), let g := s.share.group; let p := g.profile
  S < 2 ^ 32 → 1 ≤ l.length → l.length ≤ 16 → Finds m.store coin → (∀ x ∈ l, Finds m.store x.1 ∧ if Three p then Finds m.store x.2 else x.2 = x.1) →
  (∃ items, m.names p ((listEntry p S coin l).drop 5) = .ok items ∧ items[0]! = coin ∧ Memory.pairs p items = l) ∧
  ∀ (A : party.Approval) digests, Signs p s.share.me.val S → A.key = (g.kid, g.tr) → A.signers.val = S → m.lists.length < 64 →
    m.store.FreeCoin coin → m.Offers p l → m.store.Serve (coin :: l.flatMap fun x => [x.1, x.2]) S → List.Forall₂ (fun x y => y.2 = x.2 ∧ ∃ a ∈ m.store.attempt x.1, bytes a.1.d.val = y.1) l digests →
    ∃ h ∈ m.store.held coin.1, ∀ w (index : Bool), (index → Pulls p 4) →
      let x := starts aes s S (bytes A.mu.val) coin (bytes h.rid.val) l digests w index
      ∃ m', m.sign aes s (some A) (formEntry index (listEntry p S coin l)) w = some (.ok x.2, m') ∧ m'.lists = m.lists ++ [x.1] ∧
        x.1.d = withForm p (listDigest g S (bytes A.mu.val) coin digests) index ∧ x.2.length = 64

/-- **Spend, Close, Show, Respond and Step.** A holder reads each of the first three whole, whatever follows it, answers Respond, and runs a
Step that no wait holds back. -/
def Entries : Prop := ∀ p (m : Memory) x more, Whole x →
  (∀ kind ≤ 3, let e := entry 4 x (le 1 kind); m.entry p (e ++ more) = (.ok e.length, m.spend p (brief x) kind)) ∧
  (let e := entry 3 x []; m.entry p (e ++ more) = (.ok e.length, (m.find (brief x)).elim m (m.close p · 16))) ∧
  ∀ i ∈ m.find (brief x), ∀ o ∈ m.lists[i]?, ∀ n < 256,
    (∀ key, key.length = keyBytes p → let e := entry 2 x (le 1 n ++ key)
      m.entry p (e ++ more) = if Accepts o n key then (.ok e.length, m.close p i (n + 1)) else (.error .Test, m.close p i 16)) ∧
    (∀ aes (s : list.Signer) A w key, s.share.group.profile = p → Pulls p 4 → o.index → key.length = keyBytes p →
      m.sign aes s A (entry 6 x (le 1 n ++ key)) w = some (if Accepts o n key then (.ok (o.rests[n]?.getD []), m.close p i (n + 1))
        else (.error .Test, m.close p i 16))) ∧
    ∀ aes s A w, ¬ o.HoldsBack s.share.group.profile n → m.sign aes s A (entry 1 x (le 1 n ++ more)) w = (o.step aes s m.store n more).run.map fun
      | .ok y => (.ok y.1, ⟨y.2.2, m.lists.set i y.2.1⟩)
      | .error e => (.error e, m.close s.share.group.profile i 16)

/-- The signer has picked for the named positions, and has sent the bodies that have opened. -/
def Level (f : Live) (o : Opened) : Prop := o.positions = f.positions ∧ o.picks.length = f.named ∧ o.accept.length = f.opened
/-- **Answers** to a Step have the length that the coordinator asks for, and leave both sides level if all bodies open. -/
def Answers : Prop := ∀ aes (s : list.Signer) m (o : Opened) (f : Live) reply y, let p := s.share.group.profile
  Served p → FitList p s.share.me.val o → FitStock p m → Level f o → f.shown ≠ [] → f.index = o.index → f.due = [] →
  o.step aes s m f.asked reply = some (.ok y) → y.1.length = (if f.index then f.cutBytes p else f.answerBytes p) ∧ Level { f with named := f.named + f.asked, opened := f.opened + f.bodies p } y.2.1

/-- Each attempt and kit of the list is free at both sides, or spent at both. -/
def Agree (p : Profile) (f : Live) (b : Board) (m : Memory) : Prop := ∀ x ∈ f.positions,
  (if x.1 ∈ b.attempts then m.store.attemptMark x.1 = some .Free else m.store.attempt x.1 = none ∧ b.kept x.1 = none) ∧
  (Three p → m.store.kitMark x.2 = if x.2 ∈ b.kits then some .Free else none)
/-- **The end of a list.** Signer j is owed a Close, or a Show with its key, and then frees and spends the same attempts and kits as the coordinator, if digests
are distinct at both sides, the listed items have left the free ones, and the signer still holds the list open. The same holds for the end after a Respond
that the signer accepts. -/
def Ends : Prop := ∀ g (b : Board) (f : Live) S μ (keys : List Bytes) (r j : ℕ) (m : Memory) (i : ℕ), ∀ o ∈ m.lists[i]?, let p := g.profile
  b.task = some (S, μ) → (rising S)[r]? = some j → j < b.owed.length → FitMemory p j m → (m.store.map (·.digest)).Nodup →
  (b.batches.map (·.digest)).Nodup → Whole f.coin → m.find (brief f.coin) = some i → o.positions = f.positions →
  (∀ x ∈ f.positions, x.1 ∉ b.attempts ∧ x.2 ∉ b.kits) →
  (f.due = [] → let e := entry 3 f.coin []; b.owed[j]! ++ e <+: (b.close g f).owed[j]! ∧ Agree p f (b.close g f) (m.entry p e).2) ∧
  (o.picks.length = f.named + f.asked → 0 < f.opened → keys[r]!.length = keyBytes p → Accepts o (f.opened - 1) keys[r]! → let e := entry 2 f.coin (le 1 (f.opened - 1) ++ keys[r]!)
    b.owed[j]! ++ e <+: (b.show g f keys).owed[j]! ∧ Agree p f (b.show g f keys) (m.entry p e).2 ∧
      Agree p f (b.ends g f f.opened) (m.close p i f.opened))

end Refine.Frazil.Fit
