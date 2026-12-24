import Sylvanite.Spec.Lemmas.Math.Nizk.Key
/-! The key proof in the random-oracle model: side conditions, costs, completeness and the zero-knowledge simulator. -/
open ENNReal Matrix
namespace Sylvanite.Nizk.KeyCfg
open Math.PkCert Sylvanite.Neg KeyLayout
variable {P : Params} (c : KeyCfg P)

/-- The numeric side conditions, for round errors `2^-lam` and threshold `a`. -/
structure Ok (lam a : ℕ) : Prop where
  fits : c.C.Fits P
  dvd : c.k ∣ P.N / 2
  num : NumB P.q c.bits c.logD c.ψD.val c.k c.nr c.l c.η c.g a lam c.logk c.ψk.val c.ρ c.nb c.dq
  guard : Math.Projection.Sound c.J lam P.q c.C.B2.toNat c.T2
  rows : 4 ∣ c.J
  cols : 8 ∣ P.N
  l_le : c.l ≤ 2 ^ c.logD
  blocks : 256 * (c.η * (c.nr + c.ρ * c.nb + c.ρ) + c.ρ * (c.J + c.nc) + c.l) + 1 ≤ 17 * c.B
  blocksR : c.J / 4 * (ne P * P.N / 8) ≤ 17 * c.B

variable {c} {lam a : ℕ} (ok : c.Ok lam a) (H : Hashes P)
include ok

theorem Ok.layout : c.toKeyLayout.Ok := by
  obtain ⟨_, -, -, -, -, h⟩ := ok.fits
  simp only [KeyCert.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact ⟨h.1, h.2.1, ok.dvd⟩

theorem Ok.wf : (c.tail H).Wf c.g := by
  have := ok.num.wf (Front.ofProj (B := c.B) c.guard c.noProj) (c.quad (key H)) ok.blocks
  simp only [ZMod.natCast_zmod_val] at this
  exact this

theorem Ok.hon (pk A w y) (h : c.Hon H pk A w) : (c.tail H).quad.Holds (pk, A) (c.table w y) :=
  holds_table w y ok.layout ok.fits h.1 h.2

theorem sys_costs : (c.sys H).Costs (2 * 2 ^ c.logD + 6 + 2 ^ 32 + 1)
    (6 + c.l * (c.logD + 1) + 3) := Iop.toSys_costs (ok.wf H).pos

theorem sys_complete : (c.sys H).Complete (c.Hon H) :=
  Iop.toSys_complete (ok.wf H).pos ok.num.l_pos (TailB.complete (ok.wf H)) (ok.hon H)

instance {F : Type} {d η nz ρ dq : ℕ} [Zero F] : Inhabited (TailB.Msg F d η nz ρ dq) := ⟨.z 0⟩

/-- The simulator. -/
noncomputable def sim : (c.sys H).Sim := (TailB.hvzk (ok.wf H)).sysSim Digest _

end Sylvanite.Nizk.KeyCfg

namespace Sylvanite.Nizk
variable {P : Params}

namespace KeyLayout
variable (L : KeyLayout P) (logD logk l η ρ nb dq g bits : ℕ) (ψD ψk : ZMod P.q)

/-- Parameters that keep enough blocks of each stream for every sampler. -/
noncomputable def cfg : KeyCfg P :=
  { L with
    logD, logk, l, η, ρ, nb, dq, g, bits, ψD, ψk
    B := 256 * (η * (L.nr + ρ * nb + ρ) + ρ * (L.J + L.nc) + l) + 1 + L.J / 4 * (ne P * P.N / 8) }

variable {logD logk l η ρ nb dq g bits} in
theorem cfg_ok {lam a ψD ψk nr : ℕ} (fits : L.C.Fits P) (dvd : L.k ∣ P.N / 2) (hnr : L.nr = nr)
    (hD : ψD < P.q) (hk : ψk < P.q)
    (num : NumB P.q bits logD ψD L.k nr l η g a lam logk ψk ρ nb dq)
    (guard : Math.Projection.Sound L.J lam P.q L.C.B2.toNat L.T2) (rows : 4 ∣ L.J)
    (cols : 8 ∣ P.N) (l_le : l ≤ 2 ^ logD) :
    (L.cfg logD logk l η ρ nb dq g bits ψD ψk).Ok lam a :=
  ⟨fits, dvd, by simpa only [cfg, ZMod.val_cast_of_lt hD, ZMod.val_cast_of_lt hk, hnr] using num,
    guard, rows, cols, l_le, by simp only [cfg]; omega, by simp only [cfg]; omega⟩

end KeyLayout
end Sylvanite.Nizk
