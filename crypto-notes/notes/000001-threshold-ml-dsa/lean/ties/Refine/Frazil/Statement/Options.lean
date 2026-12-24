import Refine.Frazil.Statement.Fit
import Refine.Frazil.Statement.Honest
import Refine.Frazil.Statement.Keygen
import Refine.Frazil.Statement.Layout
/-! # Honest holders under the sealed form and the levers

Sections 11 and 12 of specs/frazil.md, on the specification alone: single steps. No claim runs a sealed or levered list to its end. -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical Desk Holder Batch
open frazil.profile (Profile)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open Common (Bytes Vec)
open _root_.MoulinCores.Circuits (Bit bitAt)

/-- The term of a signer for the key of signer number i, without its tag. -/
def plainTerm (s : list.Signer) (o : Opened) (i : ℕ) : K :=
  let x n := o.points.getD n 0
  let gap b := x b + kOf ((o.shown.drop (32 * b)).take 32)
  (x (2 + 3 * i) + (x (3 + 3 * i) * gap 0 + x (4 + 3 * i) * gap 1)) * o.weightK s 0
/-- **Tags match.** Two holders with one pair key and one mark have one layer key. The group of for_named starts the chains of the holders' group. If the
signers have one view and their plain terms add up to the own key of signer l, then the coordinator starts the chain of l as l does. No claim shows
this premise on a sealed row. Coins shows its like on bare rows, which have no tags. -/
def Tags : Prop := (∀ (k k' : Keys) kid, k.«name» = k'.«name» → k.terms = k'.terms → k.me.val < k.terms.n.val → k'.me.val < k.terms.n.val →
    (keyList k.pairs)[k'.me.val]! = (keyList k'.pairs)[k.me.val]! → markOf k k'.me.val = markOf k' k.me.val →
    (layerKeys k kid)[k'.me.val]! = (layerKeys k' kid)[k.me.val]!) ∧
  (∀ (g : key.Group) named S f a, Naming g.profile →
    Board.started { g with profile := { g.profile with guards := .Signers named } } S f a = Board.started g S f a) ∧
  ∀ (g : key.Group) S (s : ℕ → list.Signer) (o : ℕ → Opened) (f : Live), let layer j := layerKeys (s j).keys (bytes g.kid.val)
    Guarded g.profile → (rising S).length = g.profile.t.val → f.chains = [] → f.keys g.profile = g.profile.t.val →
    (∀ j ∈ members S, (s j).share.group = g ∧ (s j).share.me.val = j ∧ (o j).signers = S ∧ (o j).d = f.d ∧
      ∀ l ∈ members S, (layer j)[l]! = (layer l)[j]!) →
    (∀ i, ∀ l ∈ (rising S)[i]?, ∑ j ∈ members S, plainTerm (s j) (o j) i = (o l).own) →
    Board.started g S f ((rising S).map fun j => (o j).coinKeys (s j)) = (rising S).map fun l => ((o l).tagged (s l)).chain

/-- **First parts and rests open.** Under the chain the first part gives the terms, and under the lock eight zero bytes. The rest gives the
points of the response, as the coordinator reads it. -/
def Opens : Prop := ∀ (s : list.Signer) (o : Opened) (f : Live) a terms reject accept, let p := s.share.group.profile; let j := s.share.me.val
  let y := o.sealed s a terms reject accept; let i := o.accept.length; let head := wrapped o.d i o.chain y.2
  o.index → terms.length = termsBytes p → f.d = o.d → f.positions = o.positions → i < o.positions.length →
  head.take (termsBytes p) = terms ∧ f.unlocked p i j accept (head.drop (termsBytes p)) = List.replicate 8 0 ∧ ∃ rest, y.1.rests = o.rests ++ [rest] ∧
    (f.unlocked p i j accept ((wrapped o.d i o.chain (List.replicate (headBytes p) 0 ++ rest)).drop (termsBytes p))).drop 8 =
      pack 23 ((List.range (bundles p)).map fun t =>
        (respond (lanes p) (laneWeight p · j) (lanePoints (working s)) ((nats a.packed.val)[·]!) (o.challenge i) t).val)

/-- **Cut terms add up near their sum.** If holder j sends the top eight digits of its terms d j, then e is the sum of the terms with an error of
at most T₁ q / 2^9 + 1/2. -/
def Cuts : Prop := ∀ (g : key.Group) a (d v : ℕ → List ℕ) parts e w, let p := g.profile
  Loose p → Pulls p 3 → (∀ j < p.n.val, (∀ x ∈ d j, x < q) ∧ readParts p a j parts[j]! = some ((d j).map (2 ^ 8 * · / q), v j)) →
  addParts g a parts = .ok (e, w) → ∀ i : Fin (5 * 256), ∃ ε : ℤ, 2 ^ 9 * |ε| ≤ panelSize p 0 * q + 2 ^ 8 ∧
    e i = (∑ j ∈ Finset.range p.n.val, sentAt p 0 a j (d j) i.val : ℕ) + (ε : Common.Fq)

/-- **The values of levered nonces.** With (D) place 64 g + i of a deep batch comes from lane γ i + g. On squares, let the lifts share the bits
of a magnitude m, each plus the sign s, and then s, as far as their weights read them. Then the points share ±m, or ±(2m + 1) under (H). On
adders, let each holder know the bits β of all pieces but its own, let the bits e have opened, and let the lifts share the sum t and the carries
of the top step. Then the points share the opened number with the top step, less all pieces and 2^w, which Tables.LeverValues and Tables.Signs
turn into the same values. No claim joins these points modulo 2^n to those that a holder gives, or forms modulo 2^64 and keeps for Commit, as OneNonce does on bare rows. -/
def Levered : Prop := ∀ p (o : items.Order) n (x : batch.Nonces × ℕ) a, let m := deg p; let h := half p; let w := 4 + a
  let count := places a * tries p o x.2
  (Pulls p 0 → ¬ o.short → ∀ g, ∀ i < 64, laneOf p o count (64 * g + i) = count / 64 * i + g) ∧ ∀ i,
  (∀ (r : ℕ → Run) π z d U (bits : List batch.Lift) sign (y : ℕ) (s : Bit), shownOf x.1 a = [] → ofNonces x.1 a = bits ++ [sign] → bits.length = w →
    y < 2 ^ w → (∀ c, ∀ l ∈ bits[c]?,
      Shares π z d U (fun j => 2 ^ (h + c) * lifted (r j) m n count l i) (2 ^ (h + c) * ((bitAt y c + s).val : ℕ))) →
    Shares π z d U (fun j => 2 ^ (h * (w + 1)) * lifted (r j) m n count sign i) (2 ^ (h * (w + 1)) * (s.val : ℕ)) →
    Shares π z d U (fun j => levered p o (r j) n x a i) (((1 - 2 * s.val) * (2 ^ h * y + h) : ℤ) : GR m n)) ∧
  ∀ (r : ℕ → Run) (e β t : List Bit), let π := pointG m n; let z := inG m n (slotAt p x.2); let U := everyone p
    Tabled p → x.2 < p.slots.val → shownOf x.1 a ≠ [] → (piecesOf x.1 a).length = β.length →
    (∀ j < p.n.val, (r j).me.val = j ∧ List.Forall₂ (fun u (b : Bit) => bitIn m n (r j).store.publics u i = (b.val : ℕ)) (shownOf x.1 a) e ∧
      ∀ c, ∀ u ∈ (piecesOf x.1 a)[c]?, c % p.n.val ≠ j → bitIn m n (r j).store.values u i = (β[c]!.val : ℕ)) →
    List.Forall₂ (fun (l : batch.Lift × ℕ) (b : Bit) => let k : GR m n := 2 ^ (h + e.length + min l.2 1)
      Shares π z p.f.val U (fun j => k * lifted (r j) m n count l.1 i) (k * (b.val : ℕ))) (ofNonces x.1 a).zipIdx t →
    Shares π z p.f.val U (fun j => levered p o (r j) n x a i) (((2 ^ h * (Tables.number e + 2 ^ e.length * (t.headD 0).val +
      2 ^ (e.length + 1) * Tables.ones t.tail - ((β.mapIdx fun c b => 2 ^ (c / p.n.val) * b.val).sum : ℕ) - 2 ^ w) + h : ℤ)) : GR m n)

/-- **The premises can be met under the options.** There are rows under all guards on one slot, under named signers with late approval, with all five
levers, and robust among 16. On each of the first two a party with sealed keys fits and gives a salt, and a sealed key generation starts. On the
third a memory fits on which Respond gives a rest, a board fits that waits for rests, and a layout, a plan and a run with adders have the shapes that a step asks for, with nonces due. Drawn, Formed and Passed are not shown there. -/
def OptionsMet : Prop := Words64 → ∀ aes, ∃ X : Ext, Real X aes ∧ ∃ p₁ p₂ p₃ p₄ : Profile,
  (Loose p₁ ∧ p₁.guards = .All ∧ p₁.slots.val = 1) ∧ (Loose p₂ ∧ Naming p₂ ∧ p₂.late) ∧ (Loose p₃ ∧ ∀ i < 5, Pulls p₃ i) ∧ (Loose p₄ ∧ p₄.firm ∧ p₄.n.val = 16) ∧
  (∀ p ∈ [p₁, p₂], (∃ sh k P fresh, ∃ b : Slice U8, sh.group.profile = p ∧ Seal.Sealed k ∧ party.Party.new sh k = .ok (.Ok P) ∧ FitParty P ∧
      party.Party.impl.salt P fresh b ⦃ r _ => ∃ v, r = .Ok v ⦄) ∧
    ∃ k kems fresh, Seal.Sealed k ∧ Serves k.terms p ∧ ∃ K out k', keygen.Keygen.sealed p k kems fresh = .ok (.Ok (K, out), k')) ∧
  (∃ (s : list.Signer) (m : Memory) (b y : Bytes), ServedSigner s ∧ s.share.group.profile = p₃ ∧ FitMemory p₃ s.share.me.val m ∧
    (m.rest s b).1 = .ok y ∧ y.length = restBytes p₃) ∧
  (∃ c b, At c b ∧ c.group.profile = p₃ ∧ Books c.group b ∧ ∃ f ∈ b.run, f.due ≠ []) ∧
  ∃ (B : batch.Batch) (r : Run), ¬ B.order.short ∧ Admits p₃ B.order ∧ Laid p₃ B.order B.layout r.plan ∧ Batch.Took p₃ B.order B.layout r ∧
    dueNonces B.layout r ≠ []
/-- **The premises of the single steps can be met,** on rows with the options: those of Tags among two or more signers with sealed keys, of
Opens on a list that fits, of Cuts, and of Levered on squares and on adders, where all cut terms and bits are 0. The signers need
not fit, the own key is set to the sum, the lifts have no square, and the case of squares stands on a row and order whose layout has adders. At a sealed signer with late
approval a memory fits with an open list that waits. -/
def StepsMet : Prop := Words64 → ∀ aes, ∃ X : Ext, Real X aes ∧
  (∃ (g : key.Group) (S : ℕ) (s : ℕ → list.Signer) (o : ℕ → Opened) (f : Live), let layer j := layerKeys (s j).keys (bytes g.kid.val)
    Loose g.profile ∧ 2 ≤ g.profile.t.val ∧ Guarded g.profile ∧ (rising S).length = g.profile.t.val ∧ f.chains = [] ∧ f.keys g.profile = g.profile.t.val ∧
    (∀ j ∈ members S, Seal.Sealed (s j).keys ∧ (s j).keys.me.val = j ∧ (s j).share.group = g ∧ (s j).share.me.val = j ∧ (o j).signers = S ∧
      (o j).d = f.d ∧ j < (s j).keys.terms.n.val ∧ ∀ l ∈ members S, (s j).keys.«name» = (s l).keys.«name» ∧ (s j).keys.terms = (s l).keys.terms ∧
        (keyList (s j).keys.pairs)[l]! = (keyList (s l).keys.pairs)[j]! ∧ markOf (s j).keys l = markOf (s l).keys j ∧ (layer j)[l]! = (layer l)[j]!) ∧
    ∀ i, ∀ l ∈ (rising S)[i]?, ∑ j ∈ members S, plainTerm (s j) (o j) i = (o l).own) ∧
  (∃ (s : list.Signer) (o : Opened) (f : Live) (terms : Bytes), let p := s.share.group.profile
    ServedSigner s ∧ FitList p s.share.me.val o ∧ o.index ∧ terms.length = termsBytes p ∧ f.d = o.d ∧ f.positions = o.positions ∧
      o.accept.length < o.positions.length) ∧
  (∃ (g : key.Group) (a : ℕ) (d v : ℕ → List ℕ) (parts : List Bytes), ∃ e w, let p := g.profile
    Loose p ∧ Pulls p 3 ∧ (∀ j < p.n.val, (∀ x ∈ d j, x < q) ∧ readParts p a j parts[j]! = some ((d j).map (2 ^ 8 * · / q), v j)) ∧
      addParts g a parts = .ok (e, w)) ∧
  (∃ (p : Profile) (o : items.Order) (a i : ℕ) (r : ℕ → Run), let m := deg p; let n := ringBits p a; let h := half p; let w := 4 + a
    let count := places a * tries p o 0; let Shared := Shares (pointG m n) (inG m n (slotAt p 0)) p.f.val (everyone p)
    Loose p ∧ (∀ l < 5, Pulls p l) ∧ ¬ o.short ∧ i < count ∧
    (∃ (x : batch.Nonces) (bits : List batch.Lift) (sign : batch.Lift) (y : ℕ) (s : Bit), shownOf x a = [] ∧ ofNonces x a = bits ++ [sign] ∧
      bits.length = w ∧ y < 2 ^ w ∧ (∀ c, ∀ l ∈ bits[c]?,
        Shared (fun j => 2 ^ (h + c) * lifted (r j) m n count l i) (2 ^ (h + c) * ((bitAt y c + s).val : ℕ))) ∧
      Shared (fun j => 2 ^ (h * (w + 1)) * lifted (r j) m n count sign i) (2 ^ (h * (w + 1)) * (s.val : ℕ))) ∧
    ∃ (x : batch.Nonces) (e β t : List Bit), shownOf x a ≠ [] ∧ (piecesOf x a).length = β.length ∧ β ≠ [] ∧ t ≠ [] ∧
      (∀ j < p.n.val, (r j).me.val = j ∧ List.Forall₂ (fun u (b : Bit) => bitIn m n (r j).store.publics u i = (b.val : ℕ)) (shownOf x a) e ∧
        ∀ c, ∀ u ∈ (piecesOf x a)[c]?, c % p.n.val ≠ j → bitIn m n (r j).store.values u i = (β[c]!.val : ℕ)) ∧
      List.Forall₂ (fun (l : batch.Lift × ℕ) (b : Bit) => let k : GR m n := 2 ^ (h + e.length + min l.2 1)
        Shared (fun j => k * lifted (r j) m n count l.1 i) (k * (b.val : ℕ))) (ofNonces x a).zipIdx t) ∧
  ∃ (s : list.Signer) (m : Memory), let p := s.share.group.profile
    ServedSigner s ∧ Guarded p ∧ p.late ∧ FitMemory p s.share.me.val m ∧ ∃ o ∈ m.lists, o.waits ∧ o.positions ≠ []

end Refine.Frazil.Honest
