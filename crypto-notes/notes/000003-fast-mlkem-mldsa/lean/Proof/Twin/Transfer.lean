import Proof.Top.SoundEnds
import Proof.Top.SoundCall
import TCB.Portable
import TCB.Joined
import TCB.Left
/-! # Claims pass between contracts that agree on strings of the sizes in their signatures -/
namespace PQ
open NistP.Edge

structure Meaning.Equiv (μ ν : Meaning) : Prop where
  sig : ν.sig = μ.sig
  hashes : ν.hashes = μ.hashes
  on : ∀ g, Like μ.sig g → ∀ ins : List Bytes, ins.map (·.length) = g.inSizes → (μ.pre ins ↔ ν.pre ins) ∧
    (ν.pre ins → μ.shows ins = ν.shows ins ∧ (μ.fails ins ↔ ν.fails ins) ∧
      ∀ outs : List Bytes, outs.map (·.length) = g.outSizes → (μ.post ins outs ↔ ν.post ins outs))

theorem Meaning.Equiv.symm {μ ν : Meaning} (h : μ.Equiv ν) : ν.Equiv μ :=
  ⟨h.sig.symm, h.hashes.symm, fun g l i s => let ⟨a, b⟩ := h.on g (h.sig ▸ l) i s
    ⟨a.symm, fun p => let ⟨c, d, e⟩ := b (a.1 p); ⟨c.symm, d.symm, fun o t => (e o t).symm⟩⟩⟩

/-- What meets `μ` meets `ν`. -/
structure Meaning.Covers (μ ν : Meaning) : Prop where
  sig : ν.sig = μ.sig
  hashes : ν.hashes = μ.hashes
  on : ∀ g, Like μ.sig g → ∀ ins : List Bytes, ins.map (·.length) = g.inSizes → ν.pre ins →
    μ.pre ins ∧ μ.shows ins = ν.shows ins ∧ (μ.fails ins → ν.fails ins) ∧
      ∀ outs : List Bytes, outs.map (·.length) = g.outSizes → μ.post ins outs → ν.post ins outs

theorem Meaning.Equiv.covers {μ ν : Meaning} (h : μ.Equiv ν) : μ.Covers ν :=
  ⟨h.sig, h.hashes, fun g l i s p => let ⟨a, b⟩ := h.on g l i s; let ⟨c, d, e⟩ := b p; ⟨a.2 p, c, d.1, fun o t => (e o t).1⟩⟩

theorem Meaning.Covers.serves {μ ν : Meaning} (h : μ.Covers ν) {P X Λ f g T} (l : Like μ.sig g) (s : ServesWith P X Λ f { μ with sig := g } T) :
    ServesWith P X Λ f { ν with sig := g } T := fun m args ins ld fits plain cs pre => by
  obtain ⟨a, c, d, e⟩ := h.on g l ins (Top.sizes_of fits cs) pre
  obtain ⟨v, m', t, ev, seen, res, rest⟩ := s m args ins ld fits plain cs a
  refine ⟨v, m', t, ev, by simpa only [Meaning.seen, c] using seen, res.imp (fun ⟨o, po, oc, st⟩ => ⟨o, e o ?_ po, oc, st⟩)
    fun ⟨z, fl, sp⟩ => ⟨z, d fl, sp⟩, rest⟩
  exact Top.out_sizes fits oc st

/-- Every contract of `api'` follows from one of `api`. -/
def Matches (api api' : Perm → String → Meaning → Prop) : Prop := ∀ π f ν, api' π f ν → ∃ μ, api π f μ ∧ μ.Covers ν

variable {api api' : Perm → String → Meaning → Prop} (h : Matches api api')
include h

theorem Blind.matches {P R} (b : Blind P R api) : Blind P R api' :=
  b.imp fun _ b π X Λ k f ν a g l => by
    obtain ⟨μ, a, e⟩ := h π f ν a
    simpa only [Meaning.view, e.hashes] using e.serves (e.sig ▸ l) (b π X Λ k f μ a g (e.sig ▸ l))

theorem Build.Proved.matches {B : Build} (b : B.Proved api) : B.Proved api' :=
  let ⟨P, C, R, x, y, z, w⟩ := b; ⟨P, C, R, x, y, z, w.matches h⟩

theorem Build.Holds.matches {B : Build} (b : B.Holds api) : B.Holds api' :=
  ⟨b.1.matches h, b.2.1, let ⟨E, κ, r, c, d, s, k⟩ := b.2.2; ⟨E, κ, r, c, d, s, fun X x f ν a g l =>
    let ⟨μ, a, e⟩ := h _ f ν a; (k X x f μ a g (e.sig ▸ l)).imp fun _ => e.serves (e.sig ▸ l)⟩⟩

theorem Port.Proved.matches {P} (b : Port.Proved P api) : Port.Proved P api' :=
  ⟨fun X Λ k f ν a g l => let ⟨μ, a, e⟩ := h _ f ν a; (b.1 X Λ k f μ a g (e.sig ▸ l)).imp fun _ => e.serves (e.sig ▸ l),
    b.2.imp fun _ ⟨x, y, z, w⟩ => ⟨x, y, z, w.matches h⟩⟩

theorem Clears.matches {P R o} (b : Clears P R api o) : Clears P R api' o := fun π =>
  ⟨(b π).1, fun X Λ ok f ν a g l args m i e n t r m' i' e' n' t' r' x y => by
    obtain ⟨μ, a, c⟩ := h π f ν a
    obtain ⟨p, s, -⟩ := c.on g (c.sig ▸ l) i (Top.sizes_of x.2.1 x.2.2.2.1) x.2.2.2.2
    obtain ⟨p', s', -⟩ := c.on g (c.sig ▸ l) i' (Top.sizes_of y.2.1 y.2.2.2.1) y.2.2.2.2
    exact fun first size seen => (b π).2 X Λ ok f μ a g (c.sig ▸ l) args m i e n t r m' i' e' n' t' r' ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, p⟩
      ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, p'⟩ first size (by simpa only [Meaning.seen, s, s'] using seen)⟩

theorem Build.Cleared.matches {B : Build} {o} (b : B.Cleared api o) : B.Cleared api' o :=
  let ⟨P, C, R, x, y, z, w, v⟩ := b; ⟨P, C, R, x, y, z, w.matches h, v.matches h⟩

end PQ
