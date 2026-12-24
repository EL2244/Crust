import LedgerRules.WitnessedChains
import LedgerRules.LiveNode
import DevicePrivacy.LedgerRules.TxidOrderDevice
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Nodes of the game tree as chains: an ancestor's chain and path are suffixes, its transactions and archive prefixes. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules
open List
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {G : Ghost c}
/-- a block on the path: its chain is a suffix, its transactions a prefix -/
theorem Inv.up (i : Inv E w G) {t u : Nat} {n a} (hn : w.nodes[t]? = some n) (hu : u ∈ n.path) (ha : w.nodes[u]? = some a) :
    a.chain <:+ n.chain ∧ n.exec = a.exec ++ after n u ∧ a.path <:+ n.path ∧ u ≤ t := by
  obtain ⟨ls, h⟩ := i.node t n hn
  obtain ⟨ls', n', s, h', e, _, p⟩ := h.anc hu
  cases h'.node.symm.trans ha
  exact ⟨by rw [h.chain_eq, h'.chain_eq]; exact s.map _, e, p, h.le.2 u hu⟩
theorem Inv.self (i : Inv E w G) {t : Nat} {n} (hn : w.nodes[t]? = some n) : t ∈ n.path :=
  let ⟨_, h⟩ := i.node t n hn; mem_of_mem_head? h.head
theorem Inv.has (i : Inv E w G) {t u : Nat} {n} (hn : w.nodes[t]? = some n) (hu : u ∈ n.path) : ∃ a, w.nodes[u]? = some a :=
  let ⟨_, h⟩ := i.node t n hn; let ⟨_, a, _, h', _⟩ := h.anc hu; ⟨a, h'.node⟩
/-- of two blocks on one path the smaller number is on the path of the larger -/
theorem Inv.below (i : Inv E w G) {t u v : Nat} {n a} (hn : w.nodes[t]? = some n) (hu : u ∈ n.path) (hv : v ∈ n.path)
    (ha : w.nodes[v]? = some a) (l : u ≤ v) : u ∈ a.path := by
  obtain ⟨b, hb⟩ := i.has hn hu
  rcases suffix_or_suffix_of_suffix (i.up hn hu hb).2.2.1 (i.up hn hv ha).2.2.1 with s | s
  · exact s.subset (i.self hb)
  · have := (i.up hb (s.subset (i.self ha)) ha).2.2.2
    exact (Nat.le_antisymm l this) ▸ i.self ha
end
namespace ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {ch ch' : List (Blk W)} {s : St W (Hs.S W)}
theorem Chain.len (c : Chain o P Hs ch s) : (ChainCircuits.arch o P Hs ch).views.length = ch.length := by rw [c.arch.2.1, views_length]
/-- the archive of an ancestor is a prefix -/
theorem Chain.pre (hP : P.Ok) (law : Sound o P Hs) (c : Chain o P Hs ch s) (h : ch' <:+ ch) :
    (∀ n, ch'.length ≤ n → (ChainCircuits.arch o P Hs ch').leaves ⊆ (ChainCircuits.arch o P Hs ch).leaves.take n) ∧
    ∀ n ≤ ch'.length, (ChainCircuits.arch o P Hs ch).ancs[n]? = (ChainCircuits.arch o P Hs ch').ancs[n]? := by
  obtain ⟨l, rfl⟩ := h
  obtain ⟨s0, c0, r, e⟩ := c.suffix
  refine ⟨fun n k => ?_, fun n k => ?_⟩
  · rw [c.arch.2.2, c0.arch.2.2]
    simp only [leaves, reverse_append, map_append]
    rw [take_append, take_of_length_le (by simpa using k)]; exact subset_append_left _ _
  · have := (c0.spec hP law).anc.len
    rw [← e, getElem?_append_left (by simp at this; omega)]
end ChainCircuits
end DevicePrivacy.LedgerRules
