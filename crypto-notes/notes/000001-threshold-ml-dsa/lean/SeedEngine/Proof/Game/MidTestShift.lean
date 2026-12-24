import SeedEngine.Proof.Game.MidTestValue
/-! Moves of blinds and of pads of Verdict. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track} {u : G.Table}

theorem at_add_pieces {R : Type} [CommRing R] (π : Points G.H R) (a : R) (o : Option G.H) (p p' : G.Sets → R) :
    π.at a o (p + p') = π.at a o p + π.at a o p' := by
  cases o <;> simp only [Points.at, Points.point, Pi.add_apply, add_mul, sum_add_distrib]

/-- The term of Verdict is additive in the pieces of the blinds. -/
def blindedHom (P : G.Program) (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) :
    (G.Sets → G.Tested → (G.ring c).Λ) →+ (G.ring c).Λ := AddMonoidHom.mk' (P.blinded c o W v) fun b b' => by
  unfold Program.blinded
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [← add_mul, ← at_add_pieces]
  rfl

/-- A table whose only links are these blinds and pads of Verdict. -/
def blindMove (b : G.Dg → G.Sets → G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ) (p : G.Dg → G.H → Sym2 G.H → G.Ver) : G.Table :=
  { (Classical.arbitrary _ : G.Table) with blind := b, join := 0, pad := 0, verdict := p }

/-- What a move adds to a value of Verdict. -/
def verdictGain (X : G.Profile) (L : G.Live) (t d : G.Table) (w j : G.H) (c : G.Rg) : (G.ring c).Λ :=
  if c ∈ X.rings L.req.prog then
    (if j ∈ L.req.prog.preparers then blindedHom L.req.prog c (some j) (L.world t) L.view.seen
      (fun U => if U = G.plus then d.blind L.view.rid G.plus w c else 0) else 0) +
      ∑ l ∈ L.req.prog.ends w j, signed j l (if Quiet (G := G) s(j, l) then d.verdict L.view.now w s(j, l) c else 0)
  else 0

theorem change_back (L : G.Live) (t d : G.Table) (w j : G.H) (c : G.Rg) :
    verdictGain X L t (back d) w j c = -verdictGain X L t d w j c := by
  unfold verdictGain
  split_ifs with h1 h2
  · rw [neg_add, ← map_neg, ← sum_neg_distrib]
    congr 1
    · congr 1; funext U; simp only [back, Pi.neg_apply]; split_ifs <;> simp
    · refine sum_congr rfl fun l _ => ?_
      simp only [back, Pi.neg_apply, signed]; split_ifs <;> simp
  · rw [neg_add, neg_zero, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    simp only [back, Pi.neg_apply, signed]; split_ifs <;> simp
  · simp

theorem padded_same {L : G.Live} {t t' : G.Table} (hw : L.world t = L.world t') (hp : t.pad = t'.pad) (hc : t.cover = t'.cover)
    (j : G.H) (e : G.Entry) : L.padded t j e = L.padded t' j e := by
  have : covering L.req.prog t L.view j = covering L.req.prog t' L.view j := by unfold covering; rw [hc]
  unfold Live.padded padding
  simp only [this]
  rw [hw, hp]

variable {kn : G.Program → G.Table} (hk : m.1.known = some kn)
include hk

theorem shift_blind (d : G.Table) (rid : G.Dg) (U : G.Sets) {P : G.Program} :
    (tbl m (shifted u d) P).blind rid U = (tbl m u P).blind rid U + if U = G.plus then d.blind rid G.plus else 0 := by
  rw [(tbl_known hk _).1, (tbl_known hk u).1]
  simp only [Table.mix, glue, shifted, pick, Pi.add_apply]
  split_ifs <;> simp

theorem shift_world (d : G.Table) (L : G.Live) : L.world (tbl m (shifted u d) L.req.prog) = L.world (tbl m u L.req.prog) := by
  rw [(tbl_known hk _).1, (tbl_known hk u).1]; rfl

theorem shift_toward (d : G.Table) (L : G.Live) (w j : G.H) (c : G.Rg) :
    L.toward X (tbl m (shifted u d) L.req.prog) w j c =
      L.toward X (tbl m u L.req.prog) w j c + verdictGain X L (tbl m u L.req.prog) d w j c := by
  unfold Live.toward verdictGain
  simp only []
  split_ifs with h1 h2
  · have e1 : (fun U => (tbl m (shifted u d) L.req.prog).blind L.view.rid U w c) =
        (fun U => (tbl m u L.req.prog).blind L.view.rid U w c) + fun U => if U = G.plus then d.blind L.view.rid G.plus w c else 0 := by
      funext U; rw [shift_blind hk]; simp only [Pi.add_apply]; split_ifs <;> rfl
    rw [shift_world hk, e1, add_add_add_comm, ← sum_add_distrib]
    congr 1
    · exact (blindedHom _ _ _ _ _).map_add _ _
    · refine sum_congr rfl fun l _ => ?_
      rw [← Pad.signed_add, (tbl_known hk _).1, (tbl_known hk u).1]
      simp only [Table.mix, glue, shifted, Pi.add_apply]
      split_ifs <;> simp
  · rw [add_add_add_comm, ← sum_add_distrib, add_zero]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [← Pad.signed_add, (tbl_known hk _).1, (tbl_known hk u).1]
    simp only [Table.mix, glue, shifted, Pi.add_apply]
    split_ifs <;> simp
  · simp

theorem matches_shift {d : G.Table} (hj : d.join = 0) (hp : d.pad = 0) (hm : Matches X m Γ u)
    (hd : ∀ j n h, Γ.hist j n = some h → j ∈ h.P.preparers → h.sent = h.P.last + 1 → ∀ w ∈ h.P.targets, w ≠ j →
      ∀ c, verdictGain X h.L (tbl m u h.P) d w j c = 0) : Matches X m Γ (shifted u d) := by
  intro j n h hh
  obtain ⟨a, b, c⟩ := hm j n h hh
  have e1 : (tbl m (shifted u d) h.P).join = (tbl m u h.P).join := by
    rw [(tbl_known hk _).1, (tbl_known hk u).1]; simp only [Table.mix, glue, shifted, hj, add_zero]
  have e2 : (tbl m (shifted u d) h.P).pad = (tbl m u h.P).pad := by
    rw [(tbl_known hk _).1, (tbl_known hk u).1]; simp only [Table.mix, glue, shifted, hp, add_zero]
  have e3 : (tbl m (shifted u d) h.P).cover = (tbl m u h.P).cover := by rw [(tbl_known hk _).1, (tbl_known hk u).1]; rfl
  refine ⟨fun T x hT hx => by rw [e1]; exact a T x hT hx, fun p B hB y e h1 h2 h3 h4 => ?_, fun p s => ?_⟩
  · exact (b p B hB y e h1 h2 h3 h4).trans
      (congrFun (padded_same (shift_world (u := u) hk d (h.on (h.P.when y))) e2 e3 j e).symm y)
  · refine (c p s).trans (congrArg some (funext fun w => ?_))
    split_ifs with q
    · funext c; rw [shift_toward hk, hd j n h hh p s w q.1 q.2 c, add_zero]
    · rfl

/-- A move of blinds and pads that changes no logged message keeps the logs, and so does the opposite move. -/
theorem matches_moves {b p} (hm : Matches X m Γ u)
    (hd : ∀ j n h, Γ.hist j n = some h → j ∈ h.P.preparers → h.sent = h.P.last + 1 → ∀ w ∈ h.P.targets, w ≠ j →
      ∀ c, verdictGain X h.L (tbl m u h.P) (blindMove b p) w j c = 0) :
    Matches X m Γ (shifted u (blindMove b p)) ∧ Matches X m Γ (shifted u (back (blindMove b p))) :=
  ⟨matches_shift hk rfl rfl hm hd, matches_shift hk neg_zero neg_zero hm fun j n h a1 a2 a3 w a4 a5 c => by
    rw [change_back, hd j n h a1 a2 a3 w a4 a5 c, neg_zero]⟩

end SeedEngine.Proof.Game
