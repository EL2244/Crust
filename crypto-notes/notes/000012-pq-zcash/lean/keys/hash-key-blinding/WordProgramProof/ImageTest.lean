import WordProgramProof.ImageChain
import WordProgramProof.ProfileTest
/-! The test of the row profile's image, and the three steps as the join reads them. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.SlotPrograms (file wpW shOf prOf cidR rxOf okE OkS Lk label)
section
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (d : AdE) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (GC : List ℕ × List ℕ) (k : Lk) (kv : List TowerProofs.KeccakPrograms.HI) (pin : TowerProofs.Rows.D)
/-- THE TEST; c and the pin are its parameters, all else is advice -/
def imageE : Bool := let b := file m "row"; (d.o = (wpW b).getD 7 0 && c.coreE m d (prOf b)) && okE (opn m) a f aL row GC k kv c.r c.nt c.chid pin
end
variable {σ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)}
variable (i : (fam1 adv).ι)
def stG : StpGeneric (TowerProofs.Rows.In × TowerProofs.Rows.Out) (Ob × TLanes.Lv × Bs) := ⟨_, fun D => TowerProofs.GSeal.prim (· ∈ D), OneAttackerJoin.DownG adv, fun D x => OneAttackerJoin.Got i D x.1 x.2.1 x.2.2, fun _ => []⟩
/-- the batch's levels are good: its tree and decoder are Rf.plain -/
abbrev Gd : Prop := let t := tH i; let v := t.vk 0; v.GoodU (q0 v.f) v.f.lv.tail (t.lv 0).1 (t.lv 0).2
variable {i} (r : Rf ((tH i).vk 0))
noncomputable def stH : StpGeneric (TowerProofs.Rows.In × TowerProofs.Rows.Out) (Bs × TLanes.Lv) := let t := (fam1 adv).t i; ⟨_, fun D => TowerProofs.BlakeCipher.prim (tH i).π (· ∈ D), OneAttackerJoin.DownH r, fun D x => x.2.length ≤ x.1.length * (opn i.1).nb ∧
  ∀ y ∈ x.2, ∃ v ∈ x.1, ∃ f j, r.Dec D f ∧ y = ((j % 2, Bt.item (wds v.1) j), t.lz (t.vk 0) (t.la 0) (t.em 0) f j), fun _ => []⟩
variable {c : Cfg} {k : Lk} (b : ByteArray) (s : OkS (lV i) (((fam1 adv).t i).lf 1) k (rxOf (shOf b) (prOf b) (cidR b)).toRw c.r (label c.nt c.chid))
/-- the logs of V, of L and of the row, which have one type -/
abbrev LgE := Finset (TowerProofs.FamilyFormats.St × (Fin 64 → TowerProofs.FamilyFormats.St) × (Fin 64 → TowerProofs.FamilyFormats.St))
def stE := c.stK i.1 (prOf b) (fun D : (lV i).Lg => TowerProofs.FamilyFormats.prim _ (· ∈ D)) (TowerProofs.SlotPrograms.DownE s) (Lf.Dec i.2.2.lf) (fun D : LgE => Lf.Dec s.L D) fun D : LgE => (rxOf (shOf b) (prOf b) (cidR b)).DecW D
attribute [local irreducible] opn Im.gs Im.tLanes t1 pinF Cel cidR prOf shOf chkAt Im.claim OneAttackerJoin.Got in
theorem lawE : LawGeneric i.1 ((fam1 adv).t i) (stG i) (stH r) (stE b s) := ⟨i.2.1, nl2 _, fun _ l => (kp_eq _ _ l).2, fun _ d => d i, fun _ d V => (d V).imp fun _ x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ d => fun
  | 0, _, y, l, _, u => (d.1 y l u).elim fun w x => ⟨.inl w, ⟨rfl, x⟩, nofun⟩
  | 1, _, _, _, u, v => have ⟨e, ⟨j, n, p, q⟩, z⟩ := d.2 _ _ v
    ⟨.inr e, ⟨rfl, by rw [TowerProofs.SlotPrograms.sha_eq_fast, TowerProofs.SlotPrograms.Fast.sha, ← p, ← show _ = _ from u.2 j n]; exact q, z⟩, forall_mem_singleton.2 ⟨j, n, p.symm⟩⟩⟩
variable (d : AdE) (n : c.ts = 1) (h : c.ok = true) (Dc : Lg → Prop) (Gc : Lg → Asg → (ℕ → ℕ → UInt64) → Prop)
/-- bytes that the node accepts > four good logs > EndN -/
def ChainR : Prop := ∀ Ln, ChainGeneric (IE n) c.P c.Hs Ln (sE n) i.1 ((fam1 adv).t i) (stG i) (stH r) (stE b s) fun ch W => LastGeneric i.1 Dc Gc W fun tb => EndN ch d.L' d.o n h (c.rdV d tb) W
end CompiledCircuits.Cfg
