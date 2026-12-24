import Refine.MoulinMajorityFull.Proof.LandedIs
import Refine.MoulinMajorityFull.Proof.LinkIs
import Refine.MoulinMajorityFull.Proof.LocalRulesEnds
open Common _root_.Rust MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority_full
variable {G : Setup}

def Yields (X : Tables) {α : Type} (p : Prg α) (y : α) : Prop := ∀ l, EndsP X p l (.ok y) l

def tagCount (t : MoulinMajority.Task G) (j : Party G) (f : MoulinMajority.Field G) : ℕ :=
  match f with | .echo .. | .batched .. => (f.targets t j).length | _ => 0
def entrySize (l : Link G) (j : Party G) (f : MoulinMajority.Field G) : ℕ :=
  match f with
  | .ciphertexts .. => 1568 * (f.targets l.task j).length
  | _ => sizeOf' (ByteBlame.sentForm l j f) - 32 * tagCount l.task j f
def placeOfParty (t : MoulinMajority.Task G) (j : Party G) : ℕ := (allParties t).idxOf j
def SpreadRows (c : wire.Field) (cr : quorum.Quorum) (entry : alloc.vec.Vec U8) (t : MoulinMajority.Task G) (y : Party G → Bytes) : Prop :=
  ∃ v e rows, c.symbols cr = .ok v ∧ wire.Vector.len v = .ok e ∧ c.spread cr (alloc.vec.Vec.deref entry) = .ok rows ∧
    (bytes rows.val).length = (e : Usize).val * t.partyList.length ∧
    ∀ j ∈ t.partyList, blockAt (e : Usize).val (placeOfParty t j) (bytes rows.val) = y j

structure Round (X : Tables) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) (H : Here G)
    (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop where
  (fields : ∃ kept, List.Forall₂ (FieldIs H.l.task H.l.n kept) fs.val (H.staged step).l.fields)
  (length : dt.val.length = fs.val.length)
  (sent : ∀ i (hi : i < fs.val.length) f, (H.staged step).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
    Yields X ((H.staged step).entry b f) (bytes (dt.val[i]'(length ▸ hi)).val))
  (sizes : ∀ i (hi : i < fs.val.length) f, (H.staged step).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
    (dt.val[i]'(length ▸ hi)).val.length = entrySize (H.staged step).l H.l.party f)
  (tags : ∀ (i : ℕ) f, (H.staged step).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task → 0 < tagCount H.l.task H.l.party f →
    H.bare = false → H.l.n ≠ 0 ∧ ∀ j ∈ f.targets H.l.task H.l.party, (H.keys j).length = 64)
  (rows : ∀ (cr : quorum.Quorum) i (hi : i < fs.val.length) w xf, (H.staged step).l.fields[i]? = some (.batched w xf) →
    H.l.party ∈ (Field.batched w xf : MoulinMajority.Field G).senders H.l.task → H.bare = false → QuorumIs cr H.l.task →
    SpreadRows (fs.val[i]) cr (dt.val[i]'(length ▸ hi)) H.l.task fun j => MoulinMajority.pack ((Field.batched w xf : MoulinMajority.Field G).piece H.l.task).1 (b.entry j))
  (named : ∀ i (hi : i < fs.val.length) f, (H.staged step).l.fields[i]? = some f → (f matches .echo .. | .batched ..) →
    bytes (fs.val[i]).named.val = (H.staged step).l.picks)

theorem named_plain {t : MoulinMajority.Task G} {n kept} {fs : alloc.vec.Vec wire.Field} {gs : List (MoulinMajority.Field G)} {p : Bytes}
    (h : List.Forall₂ (FieldIs t n kept) fs.val gs) (hp : p = []) (gv : ∀ A B x y, Field.echo "gv" A B x y ∉ gs) :
    ∀ i (hi : i < fs.val.length) f, gs[i]? = some f → (f matches .echo .. | .batched ..) → bytes (fs.val[i]).named.val = p := by
  intro i hi f e m
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 e
  have a := (List.forall₂_iff_get.1 h).2 i hi hi'
  have mem := List.getElem_mem hi'
  simp only [List.get_eq_getElem] at a
  generalize gs[i] = f at a m mem
  cases f <;> try cases m
  · rw [hp, a.2.2.2.2.2.2.2 fun e => gv _ _ _ _ (e ▸ mem)]; rfl
  · rw [hp, a.2.2.2.2.2.2.2.1]; rfl

def SendOut (fs : alloc.vec.Vec wire.Field) (ld : link.received.Received) (H' : Here G) (y : Landing G) : Prop :=
  ∃ kept common private', LandedIs ld H'.l.task y.n kept { H'.l with n := y.n }.fields common private' ∧
    ld.fields = fs ∧ partyOfPlace H'.l.task ld.place.val = some H'.l.party ∧
    cutAt H'.bare { H'.l with n := y.n } common private' = some y.x
end Refine.MoulinMajorityFull
