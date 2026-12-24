import SeedEngine.Setup.Proof.Through
import SeedEngine.Setup.Proof.Asked
/-! Labels give way to plain inputs, but for a collision of one of the three hashes. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting Function
open scoped ENNReal
variable {G : Setting} {L O α : Type}

/-- The call that a plain input makes under labels. -/
def toKeyed (z : O × G.Plain) : G.Keyed O := ((z.1, z.2.2.1), z.2.label)

theorem hashed_eq (y : G.Link O × G.Plain) :
    hashed y = (plain y).via (R' := Keyed.Ans) fun z => call (R := Keyed.Ans) (toKeyed z) := by
  unfold hashed plain reach
  split_ifs <;> rfl

theorem mean_mid (A : Player G O α) (φ : (α × G.State (G.Link O)) × Plains G O → ℝ≥0∞) :
    mean (lawWith (ro fun y : O × G.Plain => unif y.2.Ans) ((play A).via plain) fun _ => none) φ =
      mean (lawWith mid A (blank G _, fun _ => none)) fun r => φ ((r.1, r.2.1), r.2.2) := by
  rw [play, via_serve, mean_lawWith_serve]; rfl
theorem mean_top (A : Player G O α) (φ : (α × G.State (G.Link O)) × Tab (Keyed.Ans (G := G) (O := O)) → ℝ≥0∞) :
    mean (lawWith (ro fun y : G.Keyed O => unif y.Ans) ((play A).via hashed) fun _ => none) φ =
      mean (lawWith top A (blank G _, fun _ => none)) fun r => φ ((r.1, r.2.1), r.2.2) := by
  rw [play, via_serve, mean_lawWith_serve]; rfl

/-- What an echo of a run holds. -/
theorem echo_facts {s : G.State L} {m r l a b c} (h : Fit (s m) r l (.inl (.echo a b c))) (hl : l ∈ r.peers) :
    (s m).sent = some r ∧ a ≠ b ∧ r.party ∈ s(a, b) ∧
      ∀ U, c U = if U ∈ common r.named.1 a b then r.keys U else 0 := by
  obtain ⟨rfl, h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩⟩ := h
  · exact ⟨h1, (mem_peers.1 hl).1.symm, by simp, fun _ => rfl⟩
  · exact ⟨h1, (mem_peers.1 hl).1, by simp, fun _ => by rw [common_comm]; rfl⟩

theorem coll_of_clash {s : G.State (G.Link O)} {T : Plains G O} (h : Asked (s, T))
    (c : Clash (V := Keyed.Ans) toKeyed T) : Coll s := by
  obtain ⟨z, z', hz, hz', ne, e⟩ := c
  obtain ⟨_, ⟨m, r, l, w, h1, h2, rfl, h3⟩, -, rfl⟩ := h.2 z hz
  obtain ⟨_, ⟨m', r', l', w', h1', h2', rfl, h3'⟩, -, rfl⟩ := h.2 z' hz'
  simp only [toKeyed, Live.input, Plain.label, Prod.mk.injEq] at e ne
  obtain ⟨⟨e1, e2⟩, e3, -, e4⟩ := e
  by_cases n : r.named = r'.named
  swap
  · exact .inl (named2_of (input_of_live h1) (input_of_live h1') n e3)
  have nw : w ≠ w' := fun k => ne (by rw [e1, n, e2, k])
  rw [← n] at e4
  rcases w with (U | ⟨U, a, b⟩ | ⟨a, b, c⟩) | y <;> rcases w' with (U' | ⟨U', a', b'⟩ | ⟨a', b', c'⟩) | y' <;>
    simp only [Sum.map_inl, Sum.map_inr, Own.hashed, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id, Own.key.injEq,
      Own.send.injEq, Own.echo.injEq] at e4
  · exact absurd (e4 ▸ rfl) nw
  · obtain ⟨rfl, rfl, rfl⟩ := e4; exact absurd rfl nw
  · obtain ⟨rfl, rfl, e4⟩ := e4
    obtain ⟨k1, ab, k2, k3⟩ := echo_facts h3 h2
    obtain ⟨k1', -, k2', k3'⟩ := echo_facts h3' h2'
    rw [← n] at k3'
    have mates : s.Mates r r' := ⟨⟨m, k1⟩, ⟨m', k1'⟩, n⟩
    have mem {j U} (hj : j ∈ s(a, b)) (i : U ∈ common r.named.1 a b) : j ∈ G.members r.named.1 U := by
      rcases Sym2.mem_iff.1 hj with rfl | rfl
      exacts [(mem_filter.1 i).2.1, (mem_filter.1 i).2.2]
    have dg {c : G.S → G.K} {u : G.Live (G.Link O)} (k : ∀ U, c U = if U ∈ common r.named.1 a b then u.keys U else 0) :
        digests r.named a b c = digests r.named a b u.keys :=
      List.map_congr_left fun U hU => by rw [k, if_pos ((mem_sort _).1 hU)]
    rw [dg k3, dg k3'] at e4
    by_cases d : digests r.named a b r.keys = digests r.named a b r'.keys
    · obtain ⟨U, hU⟩ := Function.ne_iff.1 (show c ≠ c' from fun k => nw (k ▸ rfl))
      have i : U ∈ common r.named.1 a b := by_contra fun k => hU (by rw [k3, k3', if_neg k, if_neg k])
      rw [k3, k3', if_pos i, if_pos i] at hU
      exact .inr (.inl ⟨_, ⟨r, r', U, mates, mem k2 i, mem k2' i, rfl⟩, fun k => hU (congrArg Prod.fst k),
        List.map_inj_left.1 d U ((mem_sort _).2 i)⟩)
    · exact .inr (.inr ⟨_, ⟨r, r', a, b, mates, ab, k2, k2', rfl⟩, d, e4⟩)
  · exact absurd (e4 ▸ rfl) nw

theorem unhash (ok : G.Ok) : Unhash G O := fun α A E => by
  have a := through_le (V := Keyed.Ans) toKeyed (fun y => unif y.Ans) ((play A).via plain) (fun r => E r.1 r.2)
    (image_none _)
  have e : (play A).via hashed = ((play A).via plain).via (R' := Keyed.Ans) fun z => call (R := Keyed.Ans) (toKeyed z) :=
    (congrArg (fun k => (play A).via k) (funext hashed_eq)).trans (via_via _ _ _).symm
  refine (mean_top A fun r => ind (E r.1.1 r.1.2)).symm.trans_le ?_
  rw [e]
  refine a.trans ((mean_mid A _).trans_le (mean_ind_mono _ fun r hr k => k.imp id (coll_of_clash (asked_run ok A r hr))))

end SeedEngine.Setup.Proof
