import Refine.Ogive.Witness.Keys
import Refine.Ogive.Statement.Making
import Refine.Nunatak.Proof.Check.Parts
/-! # Pools under the toy functions -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust
open Common hiding fixed
open Fips204 (part)
open Refine.Nunatak (GF fieldAt fieldBytes)
set_option maxRecDepth 100000

/-- A length that fits each machine. -/
def Brief (b : Bytes) : Prop := b.length ≤ 2 ^ 30
/-- The steps of a party on a list of requests, and of the relay on lists of replies. -/
def Walks (s : Signer) : Making → List Bytes → Pool → Prop
  | _, [], _ => False
  | m, [b], a => m.step toy s b = .ok (.kept a)
  | m, b :: rest, a => ∃ m' x, m.step toy s b = .ok (.round m' x) ∧ m'.τ = m.τ ∧ m'.order = m.order ∧ Walks s m' rest a
def Passes : PoolRelay → List (List Bytes) → Seen → Prop
  | y, [], z => y.seen = .ok z
  | y, v :: rest, z => ∃ y' q, y.step toy v = .ok (y', q) ∧ y'.τ = y.τ ∧ Passes y' rest z
theorem Walks.cons {s m m' x b rest a} (e : m.step toy s b = .ok (.round m' x)) (t : m'.τ = m.τ) (o : m'.order = m.order)
    (h : Walks s m' rest a) : Walks s m (b :: rest) a := by
  cases rest with
  | nil => exact h.elim
  | cons c rest => exact ⟨m', x, e, t, o, h⟩
theorem coins_end : CoinsEnd toy := fun parts => ⟨0, by rw [flow_toy _ _ _ (by decide), read_flat]; decide⟩

/-! ## Sizes at the first row -/
theorem program_small : row₁.program.gates.length ≤ 2048 ∧ row₁.program.slots ≤ 2 ^ 14 := by decide +kernel
theorem levels_small {n : ℕ} (h : n ≤ 2 ^ 24) : levelsTo n 5 ≤ 2 ^ 24 := by
  have f := Nunatak.Check.fits h
  have a := f 1 (by decide); have b := f 2 (by decide); have c := f 3 (by decide); have d := f 4 (by decide)
  simp [levelsTo, levelLen, List.range_succ, Nunatak.Engine.Check.count]; omega
theorem width_le (c : Program) (n : ℕ) : c.width n ≤ c.gates.length := (List.length_filter_le ..).trans (by simp)
theorem xor_xor {n : ℕ} {x : Bytes} (h : x.length = n) : xor (ones n) (xor (ones n) x) = x := by
  subst h
  have k : ∀ b : Fin 256, Fin.ofNat 256 (255 ^^^ (255 ^^^ b.val) % 256) = b := by decide +kernel
  refine List.ext_getElem (by simp [xor]) fun i _ _ => ?_
  simpa [xor, ones] using k _

attribute [local irreducible] Row.program levelsTo

/-! ## Three signers -/
def order (τ : Terms) (S : ℕ) : Order := ⟨τ.form, ones 64, S, 16, if τ.form = .three then 16 else 0⟩
/-- What the later steps read of a pool. -/
structure Fresh (τ : Terms) (S p : ℕ) (a : Pool) : Prop where
  (gid : a.gid = ones 64) (i : a.i = p + 1) (pid : a.pid = ones 64) (set : a.set = S) (places : a.places = List.range' 1 τ.width)
  (p : a.p = p) (J : a.J = 16) (next : a.next = 0) (counter : a.counter = 0) (link : a.link = none)
  (links : a.links.length = if τ.form = .three then 2 else 1) (kits : τ.form = .three → a.kits.length = 16)
section
variable {s : Signer} {p : ℕ} {m : Making} {r : Run}
/-- A run of place p after Derive. -/
structure Running (p : ℕ) (m : Making) (r : Run) : Prop where
  (order : m.order = order three 7) (i : m.i = p + 1) (places : m.places = [1, 2, 3]) (p : m.p = p) (digests : m.digests = ones 384)
  (run : m.run = some r) (pid : r.pid = ones 64) (links : r.links.length = 2) (program : r.wires.program = row₁.program)
  (J : r.wires.J = 16)
theorem opens_toy (h : m.digests = ones 384) {toss : ℕ} (ht : toss < 2) (x) : m.opens toy toss x = .ok () := by
  refine need_pos fun a ha => ?_
  simp only [Order.digest, H_toy _ "toss", h]; exact (part_ones (by omega)).symm
theorem mac_toy (side round sender x more) : r.mac toy side round sender x more = ones 32 := link_H _ "pool/mac" _ _
theorem holds_toy (side round sender more) {x : Bytes} : r.Holds toy side round sender (x ++ ones 32) more := by
  simp [Run.Holds, mac_toy]
theorem enters (hs : s.g.gid = ones 64 ∧ s.i = p + 1) (h : Running p m r) (b : Bytes) : m.step toy s b =
    if m.round ≤ row₁.program.layers + 2 then m.layer toy r b else if m.round = row₁.program.layers + 3 then m.swap toy r b
    else if m.round = row₁.program.layers + 4 then m.show toy r b else m.keep toy s r b := by
  unfold Making.step
  rw [need_pos ⟨by rw [h.order, hs.1]; rfl, by rw [h.i, hs.2]⟩, ok_bind, if_neg (by rw [h.order]; decide), h.run]
  simp only [h.program]
theorem keeps (hs : s.g.gid = ones 64 ∧ s.i = p + 1) (h : Running p m r) (hr : m.round = row₁.program.layers + 5) :
    ∃ bs a, Walks s m bs a ∧ (∀ b ∈ bs, Brief b) ∧ Fresh three 7 p a := by
  have e : ∃ a, m.step toy s (ones 208) = .ok (.kept a) ∧ Fresh three 7 p a := by
    rw [enters hs h, if_neg (by omega), if_neg (by omega), if_neg (by omega), Making.keep, need_pos (by simp), ok_bind,
      need_pos fun side hd => by rw [mac_toy, part_ones (by omega)], ok_bind, opens_toy h.digests (by decide), ok_bind, pure_ok]
    exact ⟨_, rfl, by simp [Making.pool, h.order, order], h.i, h.pid, by simp [Making.pool, h.order, order], h.places, h.p,
      by simp [Making.pool, h.order, order], rfl, rfl, rfl, h.links, fun _ => by simp [Making.pool, Wires.kits, upTo, h.J]⟩
  obtain ⟨a, e, f⟩ := e
  exact ⟨[ones 208], a, e, by simp [Brief], f⟩
theorem accepts (x : Bytes) : Accepts (zeros 32 ++ x.drop 32) x ∧ Accepts x (zeros 32 ++ x.drop 32) := by
  have a : fieldAt (zeros 32 ++ x.drop 32) 0 = 0 := by
    rw [fieldAt, List.drop_zero, List.take_left' (by simp), show number (zeros 32) = 0 by decide]; simp [Nunatak.gfOf]
  have b : fieldAt (zeros 32 ++ x.drop 32) 32 = fieldAt x 32 := by rw [fieldAt, List.drop_left' (by simp)]; rfl
  have c : (zeros 32 ++ x.drop 32).drop 64 = x.drop 64 := by
    rw [show 64 = (zeros 32).length + 32 by simp, List.drop_append]; simp
  exact ⟨⟨c, by simp [Nunatak.Engine.Check.test, a, b, CharTwo.add_self_eq_zero]⟩,
    c.symm, by simp [Nunatak.Engine.Check.test, a, b, CharTwo.add_self_eq_zero]⟩
theorem shows (hs : s.g.gid = ones 64 ∧ s.i = p + 1) (h : Running p m r) (hr : m.round = row₁.program.layers + 4)
    (hp : (r.pairs[0]!).length = 96 ∧ (r.pairs[1]!).length = 96) :
    ∃ bs a, Walks s m bs a ∧ (∀ b ∈ bs, Brief b) ∧ Fresh three 7 p a := by
  have back (x : Bytes) (hx : x.length = 96) : ∃ u : Bytes, u.length = 96 ∧ ∀ side round sender,
      r.hide toy side round sender u = zeros 32 ++ x.drop 32 := by
    have l : (xor (ones 96) (zeros 32 ++ x.drop 32)).length = 96 := by simp [xor_length, hx]
    exact ⟨_, l, fun _ _ _ => by rw [Run.hide, link_H _ "pool/pad", l, xor_xor (by simp [hx])]⟩
  obtain ⟨u, lu, hu⟩ := back _ hp.1
  obtain ⟨v, lv, hv⟩ := back _ hp.2
  have e : ∃ m' x r', m.step toy s ((v ++ ones 32) ++ (u ++ ones 32)) = .ok (.round m' x) ∧
      m'.τ = m.τ ∧ m'.order = m.order ∧ m'.round = m.round + 1 ∧ Running p m' r' := by
    rw [enters hs h, if_neg (by omega), if_neg (by omega), if_pos hr, Making.show]
    simp only [List.take_left' (show (v ++ ones 32).length = 128 by simp [lv]),
      List.drop_left' (show (v ++ ones 32).length = 128 by simp [lv]), List.take_left' lu, List.take_left' lv, hu, hv]
    rw [need_pos (by simp [lu, lv]), ok_bind, need_pos ⟨holds_toy .., holds_toy ..⟩, ok_bind,
      need_pos ⟨(accepts _).1, (accepts _).2⟩, ok_bind, pure_ok]
    exact ⟨_, _, _, rfl, rfl, rfl, rfl, h.order, h.i, h.places, h.p, h.digests, rfl, h.pid, h.links, h.program, h.J⟩
  obtain ⟨m', x, r', e, t, o, n, h'⟩ := e
  obtain ⟨bs, a, w, l, f⟩ := keeps hs h' (by omega)
  exact ⟨_ :: bs, a, .cons e t o w, List.forall_mem_cons.2 ⟨by simp [Brief, lu, lv], l⟩, f⟩
theorem swaps (hs : s.g.gid = ones 64 ∧ s.i = p + 1) (h : Running p m r) (hr : m.round = row₁.program.layers + 3) :
    ∃ bs a, Walks s m bs a ∧ (∀ b ∈ bs, Brief b) ∧ Fresh three 7 p a := by
  generalize hl : levelsTo r.wires.shape.sum 5 = len
  have small : len ≤ 2 ^ 24 := hl ▸ levels_small (by
    have := program_small.2
    rw [Wires.shape, h.J, h.program]; simp only [Program.slots] at this; simp; omega)
  have e : ∃ m' x r', m.step toy s ((ones len ++ ones 32) ++ (ones 384 ++ ones 32)) = .ok (.round m' x) ∧ m'.τ = m.τ ∧
      m'.order = m.order ∧ m'.round = m.round + 1 ∧ Running p m' r' ∧ (r'.pairs[0]!).length = 96 ∧ (r'.pairs[1]!).length = 96 := by
    rw [enters hs h, if_neg (by omega), if_pos hr, Making.swap]
    simp only [hl, List.take_left' (show (ones len ++ ones 32).length = len + 32 by simp),
      List.drop_left' (show (ones len ++ ones 32).length = len + 32 by simp)]
    rw [need_pos (by simp), ok_bind, need_pos ⟨holds_toy .., holds_toy ..⟩, ok_bind, pure_ok]
    exact ⟨_, _, _, rfl, rfl, rfl, rfl, ⟨h.order, h.i, h.places, h.p, h.digests, rfl, h.pid, h.links, h.program, h.J⟩,
      by simp [Making.fold, secondPair, pairBytes, fieldBytes], by simp [Making.fold, firstPair, pairBytes, fieldBytes]⟩
  obtain ⟨m', x, r', e, t, o, n, h', hp⟩ := e
  obtain ⟨bs, a, w, l, f⟩ := shows hs h' (by omega) hp
  exact ⟨_ :: bs, a, .cons e t o w, List.forall_mem_cons.2 ⟨by simp [Brief]; omega, l⟩, f⟩
theorem layers (hs : s.g.gid = ones 64 ∧ s.i = p + 1) (k : ℕ) : ∀ {m r}, Running p m r → m.round + k = row₁.program.layers + 3 → 2 ≤ m.round →
    ∃ bs a, Walks s m bs a ∧ (∀ b ∈ bs, Brief b) ∧ Fresh three 7 p a := by
  induction k with
  | zero => exact fun h hr _ => swaps hs h hr
  | succ k ih =>
    intro m r h hr h2
    have small : Brief (zeros (r.wires.len (m.round - 2))) := by
      have := width_le row₁.program (m.round - 2); have := program_small.1
      rw [Brief, zeros_length, Wires.len, h.J, h.program]; omega
    have e : ∃ m' x r', m.step toy s (zeros (r.wires.len (m.round - 2))) = .ok (.round m' x) ∧ m'.τ = m.τ ∧ m'.order = m.order ∧
        m'.round = m.round + 1 ∧ Running p m' r' := by
      rw [enters hs h, if_pos (by omega), Making.layer, need_pos (zeros_length _), ok_bind, pure_ok]
      split
      · exact ⟨_, _, _, rfl, rfl, rfl, rfl, h.order, h.i, h.places, h.p, h.digests, rfl, h.pid, h.links, h.program, h.J⟩
      · exact ⟨_, _, _, rfl, rfl, rfl, rfl, h.order, h.i, h.places, h.p, h.digests, rfl, h.pid, h.links, h.program, h.J⟩
    obtain ⟨m', x, r', e, t, o, n, h'⟩ := e
    obtain ⟨bs, a, w, l, f⟩ := ih h' (by omega) (by omega)
    exact ⟨_ :: bs, a, .cons e t o w, List.forall_mem_cons.2 ⟨small, l⟩, f⟩
end
end Refine.Ogive.Witness
