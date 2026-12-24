import SeedEngine.Proof.Game.MidCloseShape
import SeedEngine.Proof.Game.MidLink
import SeedEngine.Proof.Pads
/-! Moves of blinds and of the pads of Verdict. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Close

variable (G) in
abbrev Blinds := G.Dg → G.Sets → G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ
variable (G) in
abbrev Masks := G.Dg → G.H → Sym2 G.H → G.Ver

/-- The table with moved blinds and pads of Verdict. -/
def moved (b : Blinds G) (q : Masks G) (u : G.Table) : G.Table := { u with blind := u.blind + b, verdict := u.verdict + q }

def moveBy (b : Blinds G) (q : Masks G) : G.Table ≃ G.Table :=
  ⟨moved b q, moved (-b) (-q), fun u => by simp [moved], fun u => by simp [moved]⟩

variable {k : G.Program → G.Table} {u : G.Table} {b : Blinds G} {q : Masks G}

theorem tbl_blind (hk : m.1.known = some k) (u : G.Table) (rid : G.Dg) (U : G.Sets) {P : G.Program} :
    (tbl m u P).blind rid U = if U = G.plus then u.blind rid G.plus else (k P).blind rid U := by
  rw [(tbl_known hk u).1]; rfl

theorem tbl_verdict (hk : m.1.known = some k) (u : G.Table) (g : G.Dg) (w : G.H) (a : Sym2 G.H) {P : G.Program} :
    (tbl m u P).verdict g w a = if Quiet a then u.verdict g w a else (k P).verdict g w a := by
  rw [(tbl_known hk u).1]; rfl

theorem world_same (hs : Base X m Γ) (hk : m.1.known.isSome) (L : G.Live) (u u' : G.Table) :
    L.world (tbl m u L.req.prog) = L.world (tbl m u' L.req.prog) := by
  simp only [Live.world, (tbl_streams hs hk _).1, (tbl_streams hs hk _).2]

theorem at_add {R : Type} [CommRing R] (π : Points G.H R) (a : R) (o : Option G.H) (p p' : G.Sets → R) :
    π.at a o (fun U => p U + p' U) = π.at a o p + π.at a o p' := by
  cases o <;> simp only [Points.at, Points.point, add_mul, sum_add_distrib]

theorem blinded_add (P : G.Program) (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen)
    (x y : G.Sets → G.Tested → (G.ring c).Λ) :
    P.blinded c o W v (fun U => x U + y U) = P.blinded c o W v x + P.blinded c o W v y := by
  simp only [Program.blinded, Pi.add_apply, at_add, add_mul, mul_add, sum_add_distrib]

theorem blinded_zero (P : G.Program) (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) :
    P.blinded c o W v (fun _ => 0) = 0 := by
  have := blinded_add P c o W v (fun _ => 0) fun _ => 0
  simp only [add_zero] at this
  exact left_eq_add.1 this

/-- The blind with one piece, at `C⁺`. -/
def atPlus {A : Type} [Zero A] (x : A) : G.Sets → A := fun U => if U = G.plus then x else 0

/-- How a move changes the value from `j` toward `w`. -/
def change (m : Mid G) (b : Blinds G) (q : Masks G) (L : G.Live) (w j : G.H) (c : G.Rg) : (G.ring c).Λ :=
  L.req.prog.blinded c (some j) (L.world (tbl m (m.1.table L.req.prog) L.req.prog)) L.view.seen (atPlus (b L.view.rid G.plus w c)) +
    ∑ l ∈ L.req.prog.ends w j, signed j l (if Quiet s(j, l) then q L.view.now w s(j, l) c else 0)

theorem toward_moved (hs : Base X m Γ) (hk : m.1.known.isSome) (L : G.Live) {w : G.H} (hj : j ∈ L.req.prog.preparers) (c : G.Rg) :
    L.toward X (tbl m (moved b q u) L.req.prog) w j c =
      L.toward X (tbl m u L.req.prog) w j c + if c ∈ X.rings L.req.prog then change m b q L w j c else 0 := by
  have hw := world_same hs hk L
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  simp only [Live.toward, if_pos hj]
  split_ifs with hc
  · have e1 : (fun U => (tbl m (moved b q u) L.req.prog).blind L.view.rid U w c) =
        fun U => (tbl m u L.req.prog).blind L.view.rid U w c + atPlus (b L.view.rid G.plus w c) U := by
      funext U
      simp only [tbl_blind hk, atPlus]
      split_ifs <;> simp [moved]
    have e2 (l : G.H) : (tbl m (moved b q u) L.req.prog).verdict L.view.now w s(j, l) c =
        (tbl m u L.req.prog).verdict L.view.now w s(j, l) c + if Quiet s(j, l) then q L.view.now w s(j, l) c else 0 := by
      simp only [tbl_verdict hk]
      split_ifs <;> simp [moved]
    simp only [e1, e2, blinded_add, Pad.signed_add, sum_add_distrib, change, hw (moved b q u) u, hw (m.1.table L.req.prog) u]
    abel
  · simp

theorem matches_moved (hs : Inv X M m Γ pend)
    (still : ∀ j n h, Γ.hist j n = some h → j ∈ h.P.preparers → h.sent = h.P.last + 1 → ∀ w ∈ h.P.targets, w ≠ j →
      ∀ c ∈ X.rings h.P, change m b q h.L w j c = 0) (u : G.Table) : Matches X m Γ (moved b q u) ↔ Matches X m Γ u := by
  refine forall_congr' fun j => forall_congr' fun n => forall_congr' fun h => forall_congr' fun hh => ?_
  obtain ⟨B, T, -, -, hr⟩ := hs.run j n h hh
  have hk := hr.honest.2.1
  obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.1 hk
  have e1 (P) : (tbl m (moved b q u) P).join = (tbl m u P).join := by rw [(tbl_known hk' _).1, (tbl_known hk' _).1]; rfl
  have e2 (P) : (tbl m (moved b q u) P).pad = (tbl m u P).pad := by rw [(tbl_known hk' _).1, (tbl_known hk' _).1]; rfl
  have e3 (r : ℕ) (e : G.Entry) : (h.on r).padded (tbl m (moved b q u) h.P) j e = (h.on r).padded (tbl m u h.P) j e := by
    generalize hL : h.on r = L
    rw [show h.P = L.req.prog from hL ▸ rfl]
    have e4 : covering L.req.prog (tbl m (moved b q u) L.req.prog) L.view j =
        covering L.req.prog (tbl m u L.req.prog) L.view j := by
      rw [(tbl_known hk' _).1, (tbl_known hk' _).1]; rfl
    unfold Live.padded padding
    simp only [e4]
    rw [e2, world_same hs.base hk L (moved b q u) u]
  refine and_congr (by rw [e1]) (and_congr (by simp only [e3]) (forall_congr' fun hp => forall_congr' fun sl => ?_))
  have : (fun w => if w ∈ h.P.targets ∧ w ≠ j then h.L.toward X (tbl m (moved b q u) h.P) w j else 0) =
      fun w => if w ∈ h.P.targets ∧ w ≠ j then h.L.toward X (tbl m u h.P) w j else 0 := by
    funext w
    split_ifs with hw
    · funext c
      rw [toward_moved hs.base hk h.L hp]
      split_ifs with hc
      · rw [still j n h hh hp sl w hw.1 hw.2 c hc, add_zero]
      · rw [add_zero]
    · rfl
  rw [this]

/-- A run that has sent Verdict under the digest of the view of another run holds this view. -/
theorem same_view (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hh' : Γ.hist j n' = some h')
    (e : h'.v.now = h.v.now) : h'.v = h.v ∧ h'.L.req = h.L.req := by
  obtain ⟨-, a, -, b⟩ := hs.same_label hX hh' hh le_rfl le_rfl (by rw [upto_full, upto_full, e])
  rw [upto_full, upto_full] at b
  exact ⟨b, a⟩

theorem peer (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (ht : (m.1.told h.v.now j).isSome) :
    ∃ n' h', Γ.hist j n' = some h' ∧ h'.v = h.v ∧ h'.L.req = h.L.req ∧ h'.sent = h'.P.last + 1 ∧ j ∈ h'.P.preparers := by
  obtain ⟨n', h', a, b, c, d⟩ := (hs.told _ _).1 ht
  obtain ⟨e, f⟩ := same_view hX hs hh a d.symm
  exact ⟨n', h', a, e, f, c, b⟩

/-- The pending run has not sent Verdict. -/
theorem not_self (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) (hh' : Γ.hist j n' = some h')
    (e : h'.rid = h.rid) (sl : h'.sent = h'.P.last + 1) : j ≠ i := by
  rintro rfl
  obtain ⟨-, rfl⟩ := hs.same_run hX hh' hh e
  obtain ⟨_, _, -, -, hr, c1, -⟩ := pending_of hs hh
  have := hr.leads.len_le
  omega

/-- The run of `j` under the name of `h`, if it has one. -/
def mate (Γ : Ghost G) (h : Past G) (j : G.H) : G.Live :=
  if e : ∃ n', ∃ h' : Past G, Γ.hist j n' = some h' ∧ h'.rid = h.rid then e.choose_spec.choose.L else h.L

theorem mate_eq (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh' : Γ.hist j n' = some h') (e : h'.rid = h.rid) : mate Γ h j = h'.L := by
  have a : ∃ n', ∃ h' : Past G, Γ.hist j n' = some h' ∧ h'.rid = h.rid := ⟨n', h', hh', e⟩
  rw [mate, dif_pos a, (hs.same_run hX a.choose_spec.choose_spec.1 hh' (a.choose_spec.choose_spec.2.trans e.symm)).2]

end Close
end SeedEngine.Proof.Game
