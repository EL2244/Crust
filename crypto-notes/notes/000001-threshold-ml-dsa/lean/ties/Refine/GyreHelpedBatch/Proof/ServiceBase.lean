import Refine.GyreHelpedBatch.Statement.Service
/-! # Keys as bits, runs on fixed answers, and the numbers of parties -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Rust Classical Finset Common Common.Channels Refine.GyreHelped _root_.GyreHelped.Links
open gyre_helped.wire (Abort)
open List (ofFn)
namespace Service

theorem byte_bits : ∀ x : Fin 256, Fin.ofNat 256 (∑ j : Fin 8, (if x.val.testBit j then 1 else 0 : ZMod 2).val * 2 ^ j.val) = x := by
  decide +kernel
theorem bits_byte : ∀ (f : Fin 8 → ZMod 2) (j : Fin 8),
    (if (Fin.ofNat 256 (∑ i : Fin 8, (f i).val * 2 ^ i.val)).val.testBit j then 1 else 0 : ZMod 2) = f j := by
  decide +kernel
theorem keyBytes_length (k : Key) : (keyBytes k).length = 32 := List.length_ofFn
theorem keyBytes_keyOf {b : Bytes} (h : b.length = 32) : keyBytes (keyOf b) = b := by
  refine List.ext_getElem (by rw [keyBytes_length, h]) fun i h1 h2 => ?_
  simp only [keyBytes, List.getElem_ofFn]
  rw [← byte_bits b[i]]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have e1 : (8 * i + j.val) / 8 = i := by omega
  have e2 : (8 * i + j.val) % 8 = j.val := by omega
  simp only [keyOf, e1, e2, List.getD_eq_getElem _ _ h2]
theorem keyOf_keyBytes (k : Key) : keyOf (keyBytes k) = k := by
  funext i
  have h : i.val / 8 < (keyBytes k).length := by rw [keyBytes_length]; omega
  have := bits_byte (fun j => k ⟨8 * (i.val / 8) + j, by omega⟩) ⟨i.val % 8, by omega⟩
  simp only [keyOf, List.getD_eq_getElem _ _ h]
  simp only [keyBytes, List.getElem_ofFn]
  rw [this]
  congr 1
  exact Fin.ext (by simp only; omega)

section On
variable {Q α β : Type} {R : Q → Type} (ans : (q : Q) → R q)
/-- Some draws lead the program to `x`, on the answers `ans`. -/
def On (x : α) : Prog Q R α → Prop
  | .ret a => a = x
  | .draw p k => ∃ b ∈ p.support, On x (k b)
  | .ask q k => On x (k (ans q))
theorem can_via {h : (q : Q) → Prog Empty Nil (R q)} (e : ∀ q, h q = .ret (ans q)) (x : α) (p : Prog Q R α) :
    Can x (p.via h) ↔ On ans x p := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.via, Can, On, ih]
  | ask q k ih => rw [Prog.via, e, Prog.bind, ih, On]
variable {ans}
theorem on_bind {x : β} {p : Prog Q R α} {f : α → Prog Q R β} : On ans x (p >>= f) ↔ ∃ a, On ans a p ∧ On ans x (f a) := by
  show On ans x (p.bind f) ↔ _
  induction p with
  | ret a => simp [Prog.bind, On]
  | draw p k ih =>
    simp only [Prog.bind, On, ih]
    exact ⟨fun ⟨b, h, a, h1, h2⟩ => ⟨a, ⟨b, h, h1⟩, h2⟩, fun ⟨a, ⟨b, h, h1⟩, h2⟩ => ⟨b, h, a, h1, h2⟩⟩
  | ask q k ih => simp only [Prog.bind, On, ih]
theorem on_pure {x a : α} : On ans x (pure a : Prog Q R α) ↔ a = x := Iff.rfl
theorem on_map {x : β} {p : Prog Q R α} {f : α → β} : On ans x (f <$> p) ↔ ∃ a, On ans a p ∧ f a = x := on_bind
theorem on_call {q : Q} {x : R q} : On ans x (call q) ↔ ans q = x := Iff.rfl
theorem on_sample {p : PMF α} {x : α} : On ans x (sample p : Prog Q R α) ↔ x ∈ p.support :=
  ⟨fun ⟨_, h, e⟩ => (show _ = x from e) ▸ h, fun h => ⟨x, h, rfl⟩⟩
theorem on_each {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} : On ans v (each n f) ↔ ∀ i, On ans (v i) (f i) := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    simp only [each, on_bind, on_pure, ih, Fin.forall_fin_succ]
    exact ⟨fun ⟨a, h, u, h', e⟩ => e ▸ ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨_, h, _, h', Fin.cons_self_tail v⟩⟩
theorem on_eachOf {ι : Type} [Fintype ι] {f : ι → Prog Q R α} {v : ι → α} : On ans v (eachOf f) ↔ ∀ i, On ans (v i) (f i) := by
  simp only [eachOf, on_map, on_each]
  refine ⟨fun ⟨u, h, e⟩ i => ?_, fun h => ⟨fun k => v ((Fintype.equivFin ι).symm k), fun k => h _, by simp⟩⟩
  simpa [← e] using h (Fintype.equivFin ι i)
theorem on_peers {N : Net} {a : N.P} {f : N.P → Prog Q R α} {v : N.P → Option α} : On ans v (Net.peers a f) ↔
    ∀ p, if p ∈ N.members.erase a then ∃ x, On ans x (f p) ∧ some x = v p else none = v p := by
  simp only [Net.peers, on_eachOf]
  refine forall_congr' fun p => ?_
  split_ifs
  · exact on_map
  · exact on_pure
end On

variable {O : Oracles} {K : Kem} {N : Net} {S : ℕ} {w : Scene K.capsule N S} {r : N.R} {σ : Fin S} {a : N.P} {y : Linking}
/-- The answers of the KEM service and of the oracle. -/
def answer (w : Scene K.capsule N S) : (q : _root_.GyreHelped.Links.Kem.Ask K.capsule (N.Pair S) (N.Link S) ⊕ Net.Raw N K.capsule) →
    Two _root_.GyreHelped.Links.Kem.Ask.Reply Net.Raw.Out q
  | .inl (.link x) => w.z.links x
  | .inl (.open k c) => K.capsule.decaps (w.z.keys k).2 c
  | .inr q => w.ora q
theorem answers_iff (x u res) : w.Answers x u res ↔ On (answer w) res (Net.real w.pub w.own x u) :=
  can_via _ (fun | .inl (.link _) => rfl | .inl (.open ..) => rfl | .inr _ => rfl) _ _

theorem mem_peers {i : ℕ} : i ∈ y.peers ↔ i < y.n ∧ i ≠ y.me := by simp [Linking.peers]
theorem peer_num (h : w.Is O r σ a y) {p : N.P} (hp : p ∈ N.members.erase a) : w.num p ∈ y.peers := by
  obtain ⟨ne, m⟩ := mem_erase.1 hp
  refine mem_peers.2 ⟨mem_range.1 (h.order.2 ▸ mem_image_of_mem _ m), fun e => ne ?_⟩
  exact h.order.1.injOn m h.me.1 (e.trans h.me.2.1.symm)
theorem peer_of (h : w.Is O r σ a y) {i : ℕ} (hi : i ∈ y.peers) : ∃ p ∈ N.members.erase a, w.num p = i := by
  obtain ⟨lt, ne⟩ := mem_peers.1 hi
  obtain ⟨p, m, e⟩ := mem_image.1 (h.order.2 ▸ mem_range.2 lt : i ∈ N.members.image w.num)
  exact ⟨p, mem_erase.2 ⟨fun e' => ne (by rw [← e, e', h.me.2.1]), m⟩, e⟩
theorem not_peer : y.me ∉ y.peers := fun h => (mem_peers.1 h).2 rfl
/-- The key of the pair from two secrets. -/
theorem ordered_bytes (hr : w.Reads O) (h : w.Is O r σ a y) (fresh : Bool) {p : N.P} (hp : p ∈ N.members) (s t : Key) :
    keyBytes (w.ora (Net.ordered fresh r a p s t)) = y.ordered O (if fresh then "run" else "pair") (w.num p) (keyBytes s) (keyBytes t) := by
  have lt : a < p ↔ y.me < w.num p := by rw [← h.me.2.1, h.order.1.lt_iff_lt h.me.1 hp]
  have mono := h.order.1.monotoneOn
  rw [hr.pair, Linking.ordered, h.me.2.2, mono.map_min h.me.1 hp, mono.map_max h.me.1 hp, h.me.2.1]
  simp only [apply_ite keyBytes, lt]
/-- An encapsulation of the party, as the capsule gives it. -/
def closed (O : Oracles) (K : Kem) (y : Linking) (pass : Fin 256) (e : Bytes) (p : ℕ) : Bytes × Key :=
  (((y.enclose O K pass e p).getD ([], [])).1, keyOf ((y.enclose O K pass e p).getD ([], [])).2)
theorem closed_drawn (pass e p) : closed O K y pass e p ∈ (K.capsule.encaps e).support :=
  (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem closed_bytes {pass e p} (h : (y.enclose O K pass e p).isSome) :
    keyBytes (closed O K y pass e p).2 = ((y.enclose O K pass e p).getD ([], [])).2 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  refine keyBytes_keyOf ?_
  rw [hx]
  exact K.enc_secret _ _ x hx
theorem opened_bytes {d c} (h : (K.dec d c).isSome) : keyBytes (K.capsule.decaps d c) = (K.dec d c).getD [] := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  refine keyBytes_keyOf ?_
  rw [hx]
  exact K.dec_secret _ _ x hx
/-- The scene in which the links of `a` in one pass, to the parties that `G` marks, are `c`. -/
def redraw (w : Scene K.capsule N S) (σ : Fin S) (fresh : Bool) (a : N.P) (G : N.P → Prop) (c : N.P → Bytes × Key) : Scene K.capsule N S :=
  { w with z := { w.z with links := fun x =>
    if x.1.1 = σ ∧ x.1.2.1 = fresh ∧ x.1.2.2.1 = a ∧ G x.1.2.2.2 then c x.1.2.2.2 else w.z.links x } }
theorem redraws {fresh G c} (h : ∀ p ∈ N.honest, G p → c p ∈ (K.capsule.encaps (w.pub (N.pair σ fresh p))).support) :
    w.Redraws (redraw w σ fresh a G c) σ fresh a := by
  refine ⟨_, rfl, fun x => ?_⟩
  split_ifs with e
  · refine .inr ⟨e.1, e.2.1, e.2.2.1, ?_⟩
    rw [Net.host, e.1, e.2.1]
    exact h _ x.2.2.1 e.2.2.2
  · exact .inl rfl
theorem on_link {fresh G c p} (g : G p) {e} (h : c p ∈ (K.capsule.encaps e).support) :
    On (answer (redraw w σ fresh a G c)) (c p) (Net.encapsulate (N.link σ fresh a p) e) := by
  unfold Net.link Net.encapsulate
  split_ifs
  · exact on_call.2 (if_pos ⟨rfl, rfl, rfl, g⟩)
  · exact on_sample.2 h
end Service
end Refine.GyreHelpedBatch
