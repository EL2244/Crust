import Refine.Ogive.Witness.Release.Keys
import Refine.Ogive.Witness.Toss
/-! # One of three signers makes a pool -/
noncomputable section
namespace Refine.Ogive.Witness.Release
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000
open Refine.Nunatak (GF fieldAt fieldBytes)

/-- The steps of a party on a list of requests. -/
def Walks (s : Signer) : Making → List Bytes → Pool → Prop
  | _, [], _ => False
  | m, [b], a => m.step toy s b = .ok (.kept a)
  | m, b :: rest, a => ∃ m' x, m.step toy s b = .ok (.round m' x) ∧ m'.τ = m.τ ∧ m'.order = m.order ∧ Walks s m' rest a
theorem Walks.cons {s m m' x b rest a} (e : m.step toy s b = .ok (.round m' x)) (t : m'.τ = m.τ) (o : m'.order = m.order)
    (h : Walks s m' rest a) : Walks s m (b :: rest) a := by
  cases rest with
  | nil => exact h.elim
  | cons c rest => exact ⟨m', x, e, t, o, h⟩
theorem coins_end : CoinsEnd toy := fun parts => ⟨0, by rw [flow_toy _ _ _ (by decide), read_flat]; decide⟩

attribute [local irreducible] Row.program levelsTo
section
variable {s : Signer} {p : ℕ} {m : Making} {r : Run}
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
theorem pool_toy {s : Signer} {p : ℕ} (h : Whole three 7) (hp : p < 3) (hs : s.g.τ = three ∧ s.i = p + 1) (g : s.g.gid = ones 64) : ∃ m rest a,
    s.toss toy (order three 7).bytes fresh = .ok (m, ones 128) ∧ m.τ = three ∧ Walks s m rest a ∧ (∀ b ∈ rest, Brief b) ∧ Fresh three 7 p a := by
  obtain ⟨a1, a2, -⟩ := h.place hp
  have e : s.toss toy (order three 7).bytes fresh = .ok (⟨three, order three 7, p + 1, three.places 7, p, 1, fresh, [], none⟩, ones 128) := by
    unfold Signer.toss
    simp only [hs.1, hs.2, g, h.asks, ok_bind]
    rw [need_pos ⟨rfl, h.fits, a1⟩, ok_bind, need_pos ⟨by decide, fun _ => by decide⟩, ok_bind, pure_ok]
    simp only [Order.digest, H_toy _ "toss", show (order three 7).set = 7 from rfl, a2]
    rfl
  have e₁ : Making.step toy ⟨three, order three 7, p + 1, three.places 7, p, 1, fresh, [], none⟩ s (joined three) = .ok (.round
      ⟨three, order three 7, p + 1, three.places 7, p, 2, fresh, ones 384, none⟩ (fresh.take 48)) := by
    unfold Making.step
    rw [need_pos ⟨g, hs.2⟩, ok_bind, if_neg fun e => e rfl]
    simp only [if_true, Making.open, Order.digest, H_toy _ "toss", show joined three = ones 384 from rfl]
    rw [need_pos (by simp), ok_bind, need_pos (by rw [part_ones (by omega)]; rfl), ok_bind, pure_ok, Making.next]
  have e₂ : ∃ m' x r', Making.step toy ⟨three, order three 7, p + 1, three.places 7, p, 2, fresh, ones 384, none⟩ s (ones 144) =
      .ok (.round m' x) ∧ m'.τ = three ∧ m'.order = order three 7 ∧ m'.round = 3 ∧ Running p m' r' := by
    unfold Making.step
    rw [need_pos ⟨g, hs.2⟩, ok_bind, if_neg fun e => e rfl]
    simp only [Making.derive]
    rw [if_neg (by decide), need_pos (by simp), ok_bind, opens_toy rfl (by decide), ok_bind, pure_ok]
    exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h.places, rfl, rfl, rfl, H_toy _ "pool" _ _, rfl, by rw [hs.1]; rfl, rfl⟩
  obtain ⟨m', x, r', e₂, t, o, n, h'⟩ := e₂
  obtain ⟨bs, a, w, l, k⟩ := layers ⟨g, hs.2⟩ row₁.program.layers h' (by omega) (by omega)
  exact ⟨_, joined three :: ones 144 :: bs, a, e, rfl, .cons e₁ rfl rfl (.cons e₂ t o w),
    List.forall_mem_cons.2 ⟨by simp [Brief, joined]; split <;> simp, List.forall_mem_cons.2 ⟨by simp [Brief], l⟩⟩, k⟩
end Refine.Ogive.Witness.Release
