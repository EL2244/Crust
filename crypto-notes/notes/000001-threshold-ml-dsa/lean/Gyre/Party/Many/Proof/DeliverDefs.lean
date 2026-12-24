import Gyre.Party.Many.Proof.DeliverValues
import Gyre.Party.Many.Proof.Seats
import Gyre.Party.Many.Proof.Relay
import Gyre.Records.Proof.Seats
import Gyre.Party.Bridge.Proof.DeliverMember
/-! # A member on bytes and its typed process -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Node Code Record Duty numbers everyone)
open Gyre.Party.Bridge (Width wd su Seed32 bitsOf bytesOf digestOf digestBytes kept)
open Gyre.Party.Drawn (Wallet)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table)
abbrev TProc (p : Setup) (κ : Fixed) (K : ℕ) := Records.Typed.Proc p (primitives p κ K)
abbrev TBatch (p : Setup) (κ : Fixed) (K : ℕ) := Records.Typed.Batch p (primitives p κ K)
/-- The committee of a typed process. -/
abbrev _root_.Gyre.Records.Typed.Proc.com {π : Records.Primitives} (t : Records.Typed.Proc p π) : Reshare.Committee p := t.duty.who.com
/-- The secrets that the game with drawn secrets draws at its start. -/
structure Locks (p : Setup) (K : ℕ) extends Vault K where (ids : Fin p.N → Seed)
variable (κ) in
/-- The oracles of the holder of slot `a` in the record `c`. -/
abbrev ora (v : Locks p K) (c : Committee) (a : ℕ) (wl : Wallet p) (sign : Seed → Seed32) : Oracles :=
  Drawn.oracles κ K v.ids (glued κ wd gt gp) v.toVault c a wl sign

/-- The keys and coins of the service come from these secrets, and honest identity keys differ. -/
structure Rooted (v : Locks p K) (z : Ring p (primitives p κ K)) : Prop where
  id : ∀ j, z.id j = κ.keygen ((List.ofFn (v.ids j)).take 32)
  kem : ∀ a, z.kem a = (κ.kemKey (List.ofFn (v.kem a)), List.ofFn (v.kem a))
  coins : ∀ a ek, z.coins a ek = bitsOf (v.coins a fun k => ((seen κ gt gp).digest 9 ek).getD k.val 0)
  apart : Apart z.public
/-- Link keys are drawn by honest parties, slot by slot, and once for a purpose. -/
structure Slots (z : Seeds p.N (primitives p κ K)) (σ : Records.Typed.Drawn p (primitives p κ K)) : Prop where
  room : σ.length ≤ K
  keys : ∀ a : Fin K, ∀ e ∈ σ[a.val]?, e.1 ∉ p.C ∧ e.2.2.2 = (z.kem a).1
  once : ∀ a b : ℕ, ∀ e ∈ σ[a]?, ∀ e' ∈ σ[b]?, e.1 = e'.1 → e.2.1 = e'.2.1 → a = b
/-- The service of one move, which reads the link keys `σ`. -/
structure Ground (z : Ring p (primitives p κ K)) (v : Locks p K) (σ : Records.Typed.Drawn p (primitives p κ K)) : Prop where
  root : Rooted gt gp v z
  drawn : z.drawn = σ
  slots : Slots z.toSeeds σ
/-- The process runs on slot `a`, which its party drew for the purpose of its record. -/
def Slotted (σ : Records.Typed.Drawn p (primitives p κ K)) (a : ℕ) (t : TProc p κ K) : Prop :=
  ∃ e ∈ σ[a]?, e.1 = t.party ∧ e.2.1 = t.duty.purpose
/-- The service reads the seats for the purpose of the process from its committee. -/
def Placing (z : Ring p (primitives p κ K)) (t : TProc p κ K) : Prop := z.seat t.duty.purpose = Records.seatOf _ t.com
/-- The process runs on slot `a`, and the service knows its seats. -/
def Sits (z : Ring p (primitives p κ K)) (σ : Records.Typed.Drawn p (primitives p κ K)) (a : ℕ) (t : TProc p κ K) : Prop := Slotted σ a t ∧ Placing z t
variable (pub : Public p.N (primitives p κ K))
/-- The record `c` on bytes is valid, and `r` is its form among the parties. -/
structure Seated (c : Committee) (r : Record p (primitives p κ K)) : Prop where
  eq : r = (sheet κ K c).seated pub
  valid : c.Valid (seen κ gt gp)
  formed : Formed p c
  room : p.T ≤ #p.C
/-- What holds of a member in each phase. -/
structure Base (c : Committee) (a : ℕ) (x : Member) (t : TProc p κ K) : Prop where
  me : x.me = num t.com t.party ∧ t.party ∉ p.C ∧ t.party ∈ t.com.members ∧ t.slot.val = a
  who : Seated gt gp pub c t.duty.who
  next : ∀ c' ∈ x.task.target, Seated gt gp pub c' t.duty.next
  task : x.task.who = c ∧ x.task.wide = wd ∧ t.duty.job = typedJob x.task ∧ x.task.Valid (seen κ gt gp)
  name : x.task.name (seen κ gt gp) = digestBytes t.duty.task ∧ c.purpose (seen κ gt gp) = digestBytes t.duty.purpose ∧
    c.name (seen κ gt gp) = digestBytes t.duty.committee
  key : ∀ s ∈ x.task.sharing, s.rho = t.duty.key.1 ∧ s.t = t.duty.key.2.1 ∧
    keyName (seen κ gt gp) s.rho s.t = digestBytes t.duty.key.2.2 ∧ s.name.length = 64
  share : x.s1 = t.s1
  hello : x.hello.take helloHead = digestBytes t.nonce ++ (show Bytes from t.spare.1) ∧ x.spareSeed = t.spare.2 ∧
    (show Bytes from t.spare.1).length = kemBytes ∧ x.spareSeed.length = 64
  approved : ∀ d ∈ x.approved, ∃ e ∈ t.approved, d = digestBytes e
def members (B : TBatch p κ K) : Finset (Party p) := {i | (B.M i).isSome}
/-- A member that has dealt in the batch `B`. -/
structure Dealt (x : Member) (w : Wallet p) (t : TProc p κ K) (B : TBatch p κ K) : Prop where
  batch : t.batch = some B
  sid : x.batch.sid = digestBytes B.sid
  listed : x.batch.listed = numbers t.com (members B) ∧ members B ⊆ t.com.members ∧ t.party ∈ members B ∧ t.com.T ≤ #(members B) ∧
    #(members B) ≤ t.com.T + t.com.f
  spare : ∀ l, ∀ m ∈ B.M l, x.batch.spare.getD (x.batch.listed.idxOf (num t.com l)) [] = m.2 ∧ κ.validKey m.2 ∧ (show Bytes from m.2).length = kemBytes
  objections : ∀ l i, (num t.com l, num t.com i) ∈ x.batch.objections ↔ (l, i) ∈ B.objections
  size : x.batch.f = t.com.f ∧ x.batch.len = t.duty.rows B.M + 16 ∧ x.task.rows #(members B) = t.duty.rows B.M ∧ t.duty.rows B.M ≤ p.rows
  keys : x.seed = zeros 32 ∧ (t.out = fun l => bitsOf (w.keys l)) ∧ t.coins = fun l => bitsOf (w.coins l)
  own : ∃ h u, t.own = some (h, u) ∧ ∀ l, ((u l).isSome ↔ l ∈ members B ∧ l ≠ t.party) ∧
    ∀ a ∈ u l, a.kappa = gt (.kappa (t.out l) B.sid (num t.com t.party) (num t.com l))
variable (H : Bytes → Out) (E : Rho → Mat)
/-- The typed process stands at the view of the member, after the events `rest`, at the node `c` before the lock is read. -/
structure At (r : Run) (t : TProc p κ K) (B : TBatch p κ K) (D : Finset (Party p)) (rest : View p) (V : Digest) : Prop where
  live : t.halted = false
  seen : t.seen = some ⟨D, rest, V⟩
  view : r.view = digestBytes V
  tame : Tame (code su H E t B ⟨D, rest, V⟩)
/-- The dealers and the keys that the member holds from them. -/
structure Holds (r : Run) (t : TProc p κ K) (B : TBatch p κ K) (D : Finset (Party p)) : Prop where
  members : r.members = numbers t.com D ∧ D ⊆ members B ∧ t.party ∈ D ∧ t.com.T ≤ #D
  got : r.got.length = #D ∧ (∀ l ∈ D, l ≠ t.party → r.got.getD (r.members.idxOf (num t.com l)) [] = (t.keys l).elim (zeros 32) bytesOf) ∧
    ∀ l, l ∉ D ∨ l = t.party → t.keys l = none
/-- A member that runs. It follows its typed process, or both have left the program. After its gifts a giver keeps its view. -/
structure Live (x : Member) (r : Run) (t : TProc p κ K) (B : TBatch p κ K) (D : Finset (Party p)) : Prop extends Holds r t B D where
  said : ∀ y, y ∈ x.stated ∨ y ∈ x.earlier → ∃ e ∈ t.said, y = digestBytes e
  voted : r.vote ≠ .none → r.locked = false ∧ t.halted = true ∧ gt (.hash (.statement 7 B.sid 0 0)) ∈ t.said
  view : r.view.length = 64
  place : (t.halted = true ∧ r.locked = false ∧ (r.plan = .stop ∨ r.vote ≠ .none) ∧ (Records.Typed.place su H E t).2 = false) ∨
    (∃ rest V, At H E r t B D rest V ∧ r.vote = .none ∧ (∀ l ∈ D, l ≠ t.party → (t.keys l).isSome) ∧
      let y := marks (code su H E t B ⟨D, rest, V⟩) rest
      r.plan = kept y.1 ∧ r.locked = y.2.1 ∧ r.shown = y.2.2 ∧
      (r.plan.front.1 = 2 → gt (.hash (.statement (Member.echoKind r) B.sid V 0)) ∈ t.said) ∧
      ∀ v note k, r.plan = .show v note k → gt (.hash (.statement (Member.showKind r) B.sid V (gt (.hash (.body v))))) ∈ t.said) ∨
    (t.halted = false ∧ (∃ rest V, t.seen = some ⟨D, rest, V⟩) ∧ r.vote = .none ∧ r.plan = .stop ∧ r.locked = true ∧
      Records.Typed.place su H E t = (.stop, true))
/-- The keys that a test opens. -/
def keysAt (O : Oracles) (x : Member) (D : List ℕ) (b : Bytes) : List (Option Bytes) := D.mapIdx fun k i => if i = x.me then some (zeros 32) else
  x.batch.unseal O ((x.me, i) ∈ x.batch.objections) i x.me (if (x.me, i) ∈ x.batch.objections then x.spareSeed else O.linkKemSeed x.link)
    ((x.parcel D b k).take sealBytes) (cut (x.parcel D b k) sealBytes 64)
/-- The phases before the program. -/
def Waits (x : Member) (t : TProc p κ K) (B : TBatch p κ K) (header : Bytes) (own : List Fq) : Prop :=
  (∃ h u, t.own = some (h, u) ∧ header = h.lines t.com ∧ h.digests.length = #(members B) ∧ (∀ e, t.com.f < e.val → h.sums e = 0) ∧
    ∑ e, t.com.point t.party ^ e.val • Records.Typed.coefficients t.com (Records.Typed.listed B.M) t.party h.sums e =
      Engine.total (gt (.coin (gt (.hash (.gamma B.sid (num t.com t.party) h.digests))))) t.mine) ∧
    own.length = x.batch.len ∧ Keyed.Typed.embed (t.duty.rows B.M) own = t.mine ∧
    t.seen = none ∧ t.halted = false ∧ x.stated = none ∧ x.earlier = none ∧ ∀ l, t.keys l = none
def Phased (O : Oracles) (x : Member) (w : Wallet p) (t : TProc p κ K) : Prop := match x.phase with
  | .hello _ => t.batch = none ∧ t.seen = none ∧ t.halted = false ∧ t.objected = ∅ ∧ x.stated = none ∧ x.earlier = none ∧ ∀ l, t.keys l = none
  | .dealt header own got => ∃ B, Dealt gt x w t B ∧ Waits gt x t B header own ∧ got = [] ∧ t.objected = ∅
  | .objected own got missing failed test => ∃ B header, Dealt gt x w t B ∧ Waits gt x t B header own ∧ t.objected = setOf t.com missing ∧
      test.length < 2 ^ 62 ∧ ∃ D req, x.wellFormed O header test = some (D, req) ∧ got = (keysAt O x D test).map (·.getD (zeros 32)) ∧
        missing = ((D.zip (keysAt O x D test)).filter fun a => a.2 = none ∧ (x.me, a.1) ∉ x.batch.objections).map (·.1) ∧
        (failed ↔ ∃ a ∈ D.zip (keysAt O x D test), a.2 = none ∧ (x.me, a.1) ∈ x.batch.objections)
  | .running r => ∃ B D, Dealt gt x w t B ∧ Live gt H E x r t B D
export Gyre.Party.Bridge (Stopped)

/-! ## What a seated record gives -/
variable {gt gp pub}
namespace Seated
variable {c : Committee} {r : Record p (primitives p κ K)} (S : Seated gt gp pub c r) {j : Party p} {i : ℕ}
include S
theorem seatable : Seatable p c.keys := Many.seatable S.valid S.formed S.room
theorem ok : r.com.Ok := S.eq ▸ rec_ok S.valid S.formed S.room
theorem T : r.com.T = c.T := S.eq ▸ rfl
theorem f : r.com.f = c.f := S.eq ▸ rfl
theorem mem : j ∈ r.com.members ↔ num r.com j ∈ c.all := S.eq ▸ rec_mem S.seatable
theorem onto (hi : i ∈ c.all) : ∃ j ∈ r.com.members, num r.com j = i := S.eq ▸ rec_onto S.seatable hi
theorem all : (everyone r.com).map (num r.com) = c.all := by have := S.ok; rw [S.eq] at this ⊢; exact rec_everyone S.seatable this
theorem card : #r.com.members = c.keys.length := S.eq ▸ rec_card S.seatable
theorem member (i : ℕ) : Records.Typed.member r.com i = party κ pub c i := S.eq ▸ rec_member S.seatable i
theorem keys (hj : j ∈ r.com.members) : r.keys j = c.linkKey (num r.com j) := by rw [S.eq] at hj ⊢; exact rec_keys S.seatable hj
theorem vk (hj : j ∈ r.com.members) : r.vk j = some (c.keys.getD (num r.com j - 1) []) := by rw [S.eq] at hj ⊢; exact rec_vk S.seatable hj
theorem honest (hj : j ∈ r.com.members) (hC : j ∉ p.C) : c.keys.getD (num r.com j - 1) [] = pub j := by
  rw [S.eq] at hj ⊢; exact rec_honest S.seatable hj hC
theorem small (j : Party p) : num r.com j ≤ 128 := by
  by_cases hj : j ∈ r.com.members
  · exact (mem_all.1 (S.mem.1 hj)).2.trans S.seatable.short
  · rw [S.eq] at hj ⊢; exact (num_outside (π := primitives p κ K) hj).trans_le (Nat.zero_le _)
/-- The sizes of the keys of a member, and its link key is valid. -/
theorem sizes (hi : i ∈ c.all) : (c.keys.getD (i - 1) []).length = 2592 ∧ (c.linkKey i).length = kemBytes ∧ κ.validKey (c.linkKey i) :=
  ⟨(S.valid.2.2.2.2.2.2.2 i hi).1, link_length S.valid hi, (S.valid.2.2.2.2.2.2.2 i hi).2.2.1⟩
omit S in
theorem fit {v : Locks p K} {z : Ring p (primitives p κ K)} (S : Seated gt gp z.public c r) (R : Rooted gt gp v z) : r.com.Fit ↔ Fit κ v.ids c :=
  S.eq ▸ rec_fit S.seatable fun j _ => congrArg Prod.fst (R.id j)
end Seated
theorem Rooted.publics {v : Locks p K} {z : Ring p (primitives p κ K)} (R : Rooted gt gp v z) : publics κ v.ids = z.public :=
  funext fun j => (congrArg Prod.fst (R.id j)).symm
omit [Width] in
theorem slot_some {π : Records.Primitives} {σ : Records.Typed.Drawn p π} {P b} (h : σ.slot P = some b) : ∃ e ∈ σ[b.val]?, P e := by
  simpa using List.find?_some h
omit [Width] in
theorem sender_own {π : Records.Primitives} {σ : Records.Typed.Drawn p π} {a b : Records.Slot π} {i u seat c j}
    (hc : seat u = Records.seatOf π c) (hj : Records.seatOf π c i = some j) (once : ∀ a b : ℕ, ∀ e ∈ σ[a]?, ∀ e' ∈ σ[b]?, e.1 = e'.1 → e.2.1 = e'.2.1 → a = b) (s : ∃ e ∈ σ[a.val]?, e.1 = i ∧ e.2.1 = u) {e'}
    (he' : σ[b.val]? = some e') (g : Bool) (k : if g then e'.2.2.1 = some u else e'.2.1 = u) :
    sender σ seat (Records.tag j g) b = some a := by
  obtain ⟨e, he, e₁, e₂⟩ := s
  have own : σ.slot (fun y => seat y.2.1 y.1 = some j ∧ y.2.1 = u) = some a := by
    rcases q : σ.slot (fun y => seat y.2.1 y.1 = some j ∧ y.2.1 = u) with _ | a'
    · exact absurd (@decide_eq_true _ (_) ⟨e, he, by rw [e₁, e₂, hc, hj], e₂⟩) (List.find?_eq_none.1 q a (List.mem_finRange _))
    · obtain ⟨e', he', k, k'⟩ := slot_some q
      rw [k', hc] at k
      exact congrArg some (Fin.ext (once _ _ e' he' e he ((Records.seatOf_inj k hj).trans e₁.symm) (k'.trans e₂.symm)))
  have div : (Records.tag j g).divNat = j := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
  rw [sender, he', Option.bind_some, div, ← own]
  cases g
  · simp only [if_true, show e'.2.1 = u from k]
  · have ne : Records.tag j true ≠ Records.tag j false := fun k => by simpa using finProdFinEquiv.injective k
    simp only [ne, if_false, show e'.2.2.1 = some u from k, Option.some.injEq, eq_comm (a := u)]
/-- Each encapsulation of a process takes its coins from the table, at its slot and the digest of the key. -/
theorem Ground.link {z : Ring p (primitives p κ K)} {v σ c a x t} (g : Ground gt gp z v σ) (B : Base gt gp pub c a x t) (s : Sits z σ a t)
    (ek : (primitives p κ K).kem.EK) (b) : evC gt z b (Records.Typed.linkTo σ t.slot t.party t.duty.purpose t.com ek) =
      some ((primitives p κ K).wrap ek (bitsOf (nth v.coins a fun k => ((seen κ gt gp).digest 9 ek).getD k.val 0))) := by
  obtain rfl := B.me.2.2.2
  have val : z.coins t.slot ek = bitsOf (nth v.coins t.slot.val fun k => ((seen κ gt gp).digest 9 ek).getD k.val 0) := by
    rw [g.root.coins, nth, dif_pos (show t.slot.val < K from t.slot.isLt)]; rfl
  have link (u : Bool) {a' e'} (he' : σ[a'.val]? = some e') (k₁ : e'.2.2.2 = ek) (k₂ : if u then e'.2.2.1 = some t.duty.purpose else e'.2.1 = t.duty.purpose) :
      evC gt z b (Records.Typed.linkAt t.com t.party u a') = some ((primitives p κ K).wrap ek (z.coins t.slot ek)) := by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (Records.seatOf_isSome (π := primitives p κ K) B.me.2.2.1 B.who.ok.1)
    rw [Records.Typed.linkAt, hj, Option.elim_some]
    show look z b (.link (Records.tag j u) a') = _
    rw [look, g.drawn, sender_own s.2 hj g.slots.once s.1 he' u k₂, ← (g.slots.keys a' e' he').2, k₁]; rfl
  rw [← val]
  unfold Records.Typed.linkTo
  split
  · next a' q => obtain ⟨e', he', k⟩ := slot_some q; exact link false he' k.1 k.2
  · next a' _ q => obtain ⟨e', he', k⟩ := slot_some q; exact link true he' k.1 k.2
  · rfl
namespace Base
variable {c : Committee} {a : ℕ} {x : Member} {t : TProc p κ K} (b : Base gt gp pub c a x t)
include b
theorem ok : t.com.Ok := b.who.ok
theorem sign (k : x.task.kind = .sign) : 1 ≤ x.task.attempts ∧ x.task.attempts ≤ 64 ∧ 1 ≤ x.task.atOnce ∧ x.task.atOnce ≤ 8 :=
  b.task.2.2.2.2.2.2.2.2.2 k
theorem sharing : x.task.sharing.isSome ↔ x.task.kind ≠ .keygen := b.task.2.2.2.2.2.2.1
theorem target : x.task.target.isSome ↔ x.task.kind = .reshare := b.task.2.2.2.2.1
/-- The job of the typed process has the kind of the task. -/
theorem job : (x.task.kind = .keygen ∧ t.duty.job = .keygen (byte x.task.attempts, byte x.task.atOnce)) ∨
    (x.task.kind = .sign ∧ ∃ s ∈ x.task.sharing, t.duty.job = .sign (digestOf s.name) (x.task.atOnce - 1) x.task.attempts) ∨
    (x.task.kind = .reshare ∧ ∃ s ∈ x.task.sharing, t.duty.job = .reshare (digestOf s.name) (byte x.task.attempts, byte x.task.atOnce)) := by
  have := b.sharing
  rw [b.task.2.2.1, typedJob]
  rcases k : x.task.kind <;> rcases s : x.task.sharing <;> simp_all
end Base
end Gyre.Party.Many
