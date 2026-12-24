import Refine.Gyre.Statement.Member
/-! # The game on bytes, played with the code

The members are the translated calls. Beside each Rust member the game keeps the member of the specification on the same
inputs, and reads from it only the log by which openings are counted. A call that fails, a record that is not `Small`, or an input that no Rust value
holds, gives an abort, and in an approval or a take leaves the member as it was. The game makes identities, link records and endorsements by the functions of `Gyre.Party`, which
`Records` ties to the code, and it draws link seeds. A caller approves under the record of the member's task, and its store is never damaged. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Classical Common gyre Rust
open _root_.Gyre

/-- The value that a call returns, if it returns. -/
def got {α : Type} (r : Result α) : Option α := if h : ∃ x, r = .ok x then some h.choose else none
/-- A value with the property, if there is one. -/
def pick {α : Type} (P : α → Prop) : Option α := if h : ∃ x, P x then some h.choose else none
def sharing (s : task.Sharing) : Party.Sharing :=
  ⟨fixed 32 s.key.rho.val, fun i => ((s.key.t.val.getD i 0#u32).val : Fq), bytes s.name.val⟩
def share (s : task.Share) : Party.Share :=
  ⟨sharing s.sharing, bytes s.committee.val, s.party.val, s.form matches .Wide, fun i => ((s.s1.val.getD i 0#u32).val : Fq), bytes s.link.val.val⟩
/-- The member that stands beside a Rust member where the specification refuses to join. It has opened nothing. -/
def unjoined (m : Party.Task) : Party.Member := Party.replayed m 0 ⟨[], [], [], [], 0, 0⟩ [] ⟨[], [], []⟩ []
/-- A task to sign holds the key of the stored share. -/
def keyFor : Party.Job → Option task.Share → Option task.Sharing
  | .keygen, _ => none
  | .sign .., held => held.map (·.sharing)
/-- The code as a machine. -/
def code [Ext] (O : Party.Oracles) (wide : Bool) : Party.Machine where
  σ := member.Member × Party.Member
  Held := task.Share
  sharing h := sharing h.sharing
  log x := x.2.log.map (x.2.batch.sid, ·)
  join me c job i link held fresh := do
    let m := job.task c wide (held.map (sharing ·.sharing))
    let a ← pick fun a : task.Identity × task.Task × U32 × Array U8 64#usize × Array U8 64#usize =>
      identity a.1 [] = me ∧ TaskIs a.2.1 m ∧ a.2.2.1.val = i ∧ bytes a.2.2.2.1.val = link ∧ bytes a.2.2.2.2.val = fresh ∧
        a.2.1.sharing = keyFor job held
    let (x, hello) ← (got (member.Member.join a.1 a.2.1 a.2.2.1 a.2.2.2.1 (heldAs held) a.2.2.2.2)).join
    pure ((x, (Party.join O me m i link (held.map share) fresh).elim (unjoined m) (·.1)), bytes hello.val)
  step x me b := (do
    let a ← pick fun a : task.Identity × Slice U8 => identity a.1 [] = me ∧ bytes a.2.val = b
    let r ← got (member.Member.step x.1 (some a.1) a.2)
    pure (outcome (fun v : alloc.vec.Vec U8 => bytes v.val) r.1, r.2, (x.2.step O H E Ends (some me) b).2)).getD (.error .malformed, x)
  approve x ctx m := (do
    let a ← pick fun a : Slice U8 × Slice U8 => bytes a.1.val = ctx ∧ bytes a.2.val = m
    let r ← got (approveOwn x.1 a.1 a.2)
    pure (r.2, x.2.approve O ctx m)).getD x
  take x held := (got (online.Member.take_share x.1 (heldAs held))).elim (none, x) fun r =>
    (r.1.map fun a => (a.1, bytes a.2.val), r.2, (x.2.takeShare (held.map share)).2)
/-- Keys and ciphertexts of the KEM have 1,568 bytes and its secrets 32. The identity keys and signatures are those of ML-DSA-87,
with zeros where a bound on a loop is passed. -/
structure Stock (κ : Party.Fixed) : Prop where
  key : ∀ s, (κ.kemKey s).length = 1568
  wraps : ∀ k c, ∀ a ∈ κ.encapsulate k c, a.1.length = 1568 ∧ a.2.length = 32
  opens : ∀ s c, ∀ a ∈ κ.decapsulate s c, a.length = 32
  keygen : ∀ s, κ.keygen s = (Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used s).getD (Party.zeros 2592, Party.zeros 4896)
  sign : ∀ sk m rnd, κ.sign sk m rnd = if sk.length = Fips204.ml87.skLen then
    (Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used sk m rnd).getD (Party.zeros 4627) else Party.zeros 4627
  verify : ∀ vk m σ, κ.verify vk m σ ↔ Fips204.verifyInternal Fips204.ml87 Fips204.real Mldsa.used vk m σ = some true
/-- **The game on the code is the game on the specification**, for each family of calls that answers by the random tables. -/
def Played : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) (X : Party.Table → Ext) wide NG N 𝒜, p.N ≤ 128 →
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) →
  Party.game p κ (fun g => @code (X g) (Party.oracles κ g) wide) H E NG N 𝒜 =
    Party.game p κ (fun g => Party.machine (Party.oracles κ g) H E Ends wide) H E NG N 𝒜
end Refine.Gyre
