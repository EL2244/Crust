import MoulinMajority.Proof.LinkFindEmptyOpen
import MoulinMajority.Proof.LinkFindEmptyWp
import MoulinMajority.Proof.LinkFindErase
import MoulinMajority.WithoutKeyFile.Model.Bytes.Combined
import MoulinMajority.WithoutKeyFile.Proof.Approvals.Plan
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding
variable {G : Setup} {α β : Type} (k : Kit G) (g : Linking.Keep.Fix') (N : ℕ)

def Skips : (x : ByteMove G) → x.Reply → Prop
  | .start .., y | .reply .., y | .abort _, y | .sign .., y => y = none
  | _, _ => False
def muted (w : Wires G) : ByteMove G → Finset (Party G)
  | .reply c .. | .abort c => univ.filter fun j => ∃ l ∈ w.links[c]?, l.party = j ∧ (l.task matches .batch ..)
  | _ => ∅
def Wq : Prog (Finding.Asked G) (Two ByteMove.Reply (Asks G)) α → Road.St G → Finset (Party G) → (α → Road.St G → Finset (Party G) → Prop) → Prop
  | .ret a, z, X, Q => Q a z X
  | .draw p f, z, X, Q => ∀ b ∈ p.support, Wq (f b) z X Q
  | .ask (.inl x) f, z, X, Q => (∀ y z', Road.Makes k g x z y z' → Wq (f y) z' X Q) ∧ ∀ y, Skips x y → Wq (f y) z (X ∪ muted z.1 x) Q
  | .ask (.inr none) f, z, X, Q => Wq (f z.1.links.length) z X Q
  | .ask (.inr (some x)) f, z, X, Q => ∀ a z', X ⊆ a.mute → Road.Free k g x.1.1 z z' → Wq (f a) z' ∅ Q
def Wp (p : Prog (Finding.Asked G) (Two ByteMove.Reply (Asks G)) α) (z : Road.St G) (Q : α → Road.St G → Prop) : Prop := Wq k g p z ∅ fun a z' _ => Q a z'
def Gives (p : ByteBlame.Coordinator G α) (m : ByteBlame.CoordRuns G) (z : Road.St G) (Q : α → ByteBlame.CoordRuns G → Road.St G → Prop) : Prop := Wp k g (p m) z fun r => Q r.1 r.2
abbrev HubbedM (G : Setup) := Prog (Finding.Asked G ⊕ Mark G) (Two (Two ByteMove.Reply (Asks G)) Mark.Reply)
namespace Empty
open MoulinMajority.ByteBlame.Road.Empty (noted)
def WqM : HubbedM G α → Road.St G → Ledger G → Finset (Party G) → (α → Road.St G → Ledger G → Prop) → Prop
  | .ret a, z, ω, _, Q => Q a z ω
  | .draw p f, z, ω, X, Q => ∀ b ∈ p.support, WqM (f b) z ω X Q
  | .ask (.inl (.inl x)) f, z, ω, X, Q =>
      (∀ y z', Road.Makes k g x z y z' → WqM (f y) z' ω X Q) ∧ ∀ y, Skips x y → WqM (f y) z ω (X ∪ muted z.1 x) Q
  | .ask (.inl (.inr none)) f, z, ω, X, Q => WqM (f z.1.links.length) z ω X Q
  | .ask (.inl (.inr (some x))) f, z, ω, X, Q => ∀ a z', X ⊆ a.mute → Road.Free k g x.1.1 z z' → WqM (f a) z' ω ∅ Q
  | .ask (.inr x) f, z, ω, X, Q => ∀ y ∈ x.law.support, WqM (f y) z (noted g N z ω x y) X Q
def WpM (p : HubbedM G α) (z : Road.St G) (ω : Ledger G) (Q : α → Road.St G → Ledger G → Prop) : Prop := WqM k g N p z ω ∅ Q
def GivesM (p : HubM G α) (m : ByteBlame.CoordRuns G) (z : Road.St G) (ω : Ledger G) (Q : α → ByteBlame.CoordRuns G → Road.St G → Ledger G → Prop) : Prop :=
  WpM k g N (p m) z ω fun r => Q r.1 r.2
end Empty
def Paths : Prop := Road.Each fun _ k g => ∀ n pk x, Gives k g (top n) ([], ∅) (begun pk x) fun y m z =>
  Road.Bad g (y.1, y.2.2.2) z ∨ Fair (y.1, y.2.1, y.2.2.1, m.2)
def EmptyM : Prop := Road.Each fun _ k g => ∀ N n pk x, Empty.GivesM k g N (topM n) ([], ∅) (begun pk x) {} fun y _ z ω =>
  (Road.Bad g (y.1, y.2.2.2) z ∨ Road.Empty.Out g N z ω) ∨ ∀ x ∈ y.2.2.1, x.2.Nonempty

def tags (w : Wires G) : List (Party G × Bool) := w.links.map fun l => (l.party, l.task matches .batch ..)
def Tagging (w w' : Wires G) : (x : ByteMove G) → x.Reply → Prop
  | .start j data, y => y = none ∧ tags w' = tags w ∨
      y.isSome ∧ ∃ b : Bool, tags w' = tags w ++ [(j, b)] ∧ (b → ∃ v c r, (c = 2 ∨ c = 4) ∧ decodeParts data = some (v :: [c] :: r))
  | .sign c _, y => y = none ∧ tags w' = tags w ∨ y.isSome ∧ ∃ e ∈ (tags w)[c]?, tags w' = tags w ++ [e]
  | _, _ => tags w' = tags w
def Tags : Prop := ∀ (G : Setup) (k : Kit G) g x z y z', Road.Makes k g x z y z' → Tagging z.1 z'.1 x y
structure Joint (d : Hosts G) (s : Log G) (w : Wires G) : Prop where
  seats : s.parties = (tags w).map (·.1)
  count : d.traces.length = (tags w).length
  traces : ∀ (c : ℕ) τ e, d.traces[c]? = some τ → (tags w)[c]? = some e → τ.party = e.1 ∧ (e.2 → τ.joins = false ∧ (τ.live = false → c ∈ s.dead))
def ended (s : Log G) (x : ByteMove G) : Finset (Party G) := univ.filter fun j => ∃ c ∈ s.dead, Holds [c] x ∧ s.parties[c]? = some j
def Gated (s : Log G) (z z' : Road.St G) : (x : Call G) → Reply x → Prop
  | .inl _, _ => z' = z
  | .inr x, y => Road.Makes k g x z y z' ∨ z' = z ∧ Skips x y ∧ muted z.1 x ⊆ ended s x
def Passes : Prop := Road.Each fun _ k g => ∀ z, Good k g z →
  (∀ x d s y d' z', Joint d s z.1 → Approvals.Path (Road.Makes k g) (Approvals.answer k x d) z (y, d') z' →
    Joint d' (s.after k x y) z'.1 ∧ Gated k g s z z' x y) ∧
  ∀ a d r z', Approvals.Path (Road.Makes k g) (OnBytes.tested a d) z r z' → z' = z

abbrev MetM (G : Setup) := Prog (Call G ⊕ Mark G) (Two Reply Mark.Reply)
def upToM (f : HubbedM G β → Log G → MetM G α) : HubbedM G β → Log G → MetM G α
  | .draw p g, s => .draw p fun b => upToM f (g b) s
  | .ask (.inl (.inl x)) g, s => .ask (.inl (.inr x)) fun y => upToM f (g y)
      { s.after k (.inr x) y with cut := s.cut ∪ ended s x, odd := s.odd || decide (OnBytes.Rare x y) }
  | .ask (.inl (.inr none)) g, s => upToM f (g s.parties.length) s
  | .ask (.inr x) g, s => .ask (.inr x) fun y => upToM f (g y) s
  | p, s => f p s
def meetM : Prog (Play G) Play.Reply α → HubbedM G (β × List ℕ) → Log G → MetM G (α × Option β × Bool)
  | .ret a, h, s => .ret (a, (match h with | .ret y => some y.1 | _ => none), s.odd)
  | .draw p g, h, s => .draw p fun b => meetM (g b) h s
  | .ask (.inr a) g, .ask (.inl (.inr (some _))) f, s =>
      upToM k (fun h s => meetM (g (asked (h.via unmark))) h s) (f { a with mute := a.mute ∪ s.cut }) { s with cut := ∅ }
  | .ask (.inr _) g, h, s => meetM (g none) h s
  | .ask (.inl x) g, h, s =>
    let go : MetM G _ := .ask (.inl x) fun y => meetM (g y) h (s.after k x y)
    match x, g, go with
    | .inr z@(.reply ..), g, go | .inr z@(.abort _), g, go | .inr z@(.sign ..), g, go =>
      if Holds (links (h.via unmark)) z then meetM (g none) h s else go
    | _, _, go => go
def marking {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    (x : Q ⊕ Mark G) → σ → Prog (Q' ⊕ Mark G) (Two R' Mark.Reply) (Two R Mark.Reply x × σ)
  | .inl x, s => (h x s).via fun z => .ask (.inl z) .ret
  | .inr x, s => .ask (.inr x) fun y => .ret (y, s)
def hubM (n : ℕ) : HubbedM G (Account G × List ℕ) :=
  (fun y => (((y.1.1, y.1.2.1, y.1.2.2.1, y.2.2), y.1.2.2.2), y.2.1)) <$> topM n ([], ∅)
def account (o : Option (Account G)) : Account G := o.getD ((⟨0, 0, 0, 0, 0⟩, {}, [], ∅), [])
def fronted (n : ℕ) (A : CombinedAdversary G) : ByteAdversary G (Account G) := fun pk => (fun o => account o.1.2.1) <$> front k n A pk
def caller (n : ℕ) (A : CombinedAdversary G) (pk : Party G → Bytes) : Marked G (Account G) :=
  let p : Prog (ByteMove G ⊕ Mark G) (Two ByteMove.Reply Mark.Reply) (Account G) :=
    (meetM k (A pk) (hubM n) {}).serve (marking (Approvals.answer k)) { pk := pk } >>= fun r =>
      (fun _ => account r.1.2.1) <$> (OnBytes.tested r.1.1 r.2).via fun z => .ask (.inl z) .ret
  (·.1) <$> p.serve (marking (Wires.answer k)) { pk := pk }
def Erased : Prop := Finding.Each fun G k => ∀ g N n (A : CombinedAdversary G) (P : Account G → Flagged G → Prop),
  oddsM k g N (caller k n A) (fun a τ => P a τ.1) = oddsW k g ((wire k _).run (fronted k n A)) P
def Counted : Prop := Finding.Each fun G k => ∀ n (A : CombinedAdversary G) pk, Law.Calls isBegin (caller k n A pk) n ∧ Law.Calls isNu (caller k n A pk) n
def SoundM : Prop := Road.Each fun G k g => ∀ N n (A : CombinedAdversary G) (Q : Account G → Road.St G → Ledger G → Prop),
  (∀ pk x, Empty.GivesM k g N (topM n) ([], ∅) (begun pk x) {} fun y m z ω => Q ((y.1, y.2.1, y.2.2.1, m.2), y.2.2.2) z ω) →
  (∀ y ω x z r z', Good k g z → Road.Makes k g x z r z' → Q y z ω → Q y z' ω) → (∀ z ω, Q (account none) z ω) →
  oddsM k g N (caller k n A) (fun y τ => ¬ Lost τ.1 ∧ ∀ s, ¬ Q y (s, τ.1.1) τ.2) = 0
end MoulinMajority.WithoutKeyFile.Gate
