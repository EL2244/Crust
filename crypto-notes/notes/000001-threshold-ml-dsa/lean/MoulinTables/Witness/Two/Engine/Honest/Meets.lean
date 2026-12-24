import MoulinTables.Witness.Two.Engine.Honest.Serve

/-! # Some end meets all tests, and some end shows a refusal -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Common.KeyOnly Finset Function Classical
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Honest (Guide host picked_iff commit_quiet Chosen PassAt plusAt pickAt firstAdmitted_eq)
open MoulinTables.Honest (still quiet quiet_rank quiet_chal quiet_formed)
open MoulinTables.Wire.Witness (joint_left)
open MoulinCores (Valid commitment)

theorem meets : Meets := by
  intro p R C' S Q r ε H g key msg n V terms pass h len' rk hr h₂ h2 hc wide zero ps
  have ⟨hp, hR, hf, _, hS, hQ, h1, _, none'⟩ := h
  let sp := Named.split (R := R) C' {} n
  obtain ⟨law, post⟩ := opening_run (w := Two.Honest.beside H key) (D := ∅) (r := r) (terms := terms) hQ (split_sums hp hR (empty_subset _) hf {} n) _ V
    level_filled
  obtain ⟨s, ms, qs⟩ := commit_quiet hp (C := ∅) (by simp) key n sp V 0
  replace qs : s = quiet key.1.2 (V.attempts n).mask := by
    rw [← qs, show (modq (0 : Pair).1, modq (0 : Pair).2) = (0 : Sums) from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), add_zero]
  have one : ((s, commitOf terms r key.pub s), V) ∈ ((lawWith (idealHost H key ∅ Q) (starting terms n sp r key.pub) (filled n p key.pub, V)).map
      fun r => (r.1, r.2.2)).support := by
    rw [idealHost, law]
    exact mem_lawWith_seq.2 ⟨(some s, V), mem_lawWith_map.2 ⟨(s, V), by rw [lawWith_call]; exact ms, rfl⟩, mem_lawWith_pure.2 rfl⟩
  obtain ⟨⟨o, B, V'⟩, hx, ex⟩ := (PMF.mem_support_map_iff ..).1 one
  obtain ⟨rfl, rfl⟩ : o = (s, commitOf terms r key.pub s) ∧ V' = V := Prod.mk.inj ex
  obtain ⟨⟨o', t⟩, ht, eo, st⟩ := joint_left (both_opening (H := H) (g := g) (r := r) h) hx
  dsimp only at eo
  subst eo
  have tame : size (centred (s.1 + (V'.attempts n).mask)) < 2 ^ 20 - 196 := by
    have := Rate.size_offset 0
    rw [qs, zero, show (quiet key.1.2 0).1 + 0 = -offset 0 by simp [quiet], size_neg]
    omega
  let G : Guide p := fun _ => still
  let x₀ : Position := ⟨n, commitOf terms r key.pub s, n⟩
  let l := listAt n S msg (commitOf terms r key.pub s)
  obtain ⟨y, hy⟩ := (lawWith (host H key ∅ ∅ Q G (Vault.answer key)) (serveList ∅ key.pub (List.replicate (n + 1) s) l [1]) (B, V')).support_nonempty
  obtain ⟨e, tidy, sg, tl⟩ := told (ready hp hS (post _ hx)) rfl none' hy
  obtain ⟨z, hz, end'⟩ := joint_left (joint_list (g := g) h tame (st.1.tied st.2.1)) (steered_ideal (fun _ _ e => by simp [none'] at e) hy)
  obtain ⟨ez, tz⟩ := end'.resolve_right fun x => x.1 (wide _)
  refine ⟨(((s, commitOf terms r key.pub s), z.1), z.2.2), mem_lawWith_seq.2 ⟨((_, t.1), t.2), by rw [served]; exact (PMF.mem_support_map_iff ..).2 ⟨_, ht, rfl⟩,
    mem_lawWith_map.2 ⟨((z.1, z.2.1), z.2.2), by rw [served]; exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩, rfl⟩⟩, tame, ?_⟩
  dsimp only
  rw [← ez, tz.vault, ← tz.secrets, tz.twin.signed]
  have nn : y.2.2.attempts = V'.attempts := by rw [tz.secrets]
  obtain ⟨d, len, sum, w⟩ := form (n := n) (S := S) (msg := msg) (r := r) (key := key) len' s x₀ (by simp [listAt, x₀])
  have get : (List.replicate (n + 1) s).getD x₀.attempt 0 = quiet key.1.2 (y.2.2.masks.nonces x₀.attempt).mask := by
    rw [show (y.2.2.masks.nonces x₀.attempt).mask = (V'.attempts n).mask from congrArg (fun f => (f n).mask) nn, ← qs]; simp [List.getD, x₀]
  rw [get] at sum w
  have rank : firstRank (chalAt H key l x₀ still) = some 0 := quiet_rank rk hr (len ▸ h₂) sum w hc
  have ch : Chosen H key G y.2.2 l 0 x₀ 0 := ⟨rfl, rank⟩
  have at' : PassAt H key G y.2.2 l 0 ↔ pass := by
    rw [ch.pass, show plusAt G y.2.2 l 0 = still from rfl, quiet_chal rk hr (len ▸ h₂) sum w, ← ps (commitOf terms r key.pub s)]
    unfold Vault.Passes
    rw [nn]; rfl
  have all : AllPicked H key y.2.2.masks l := fun i u hu => by
    have d : Two.Honest.Drawn y.2.2 l y.2.2 i := fun x => by rw [show y.2.2.masks.shift l i = none from x] at hu; cases hu
    obtain rfl : i = 0 := by simpa [l, listAt] using tidy _ _ _ d
    exact ⟨_, 0, (picked_iff e).2 ⟨d, (e _ u hu).symm, ch⟩⟩
  rcases tl with ⟨i, hi, -, b⟩ | ⟨-, t⟩ | ⟨i, x, j, a, b, -, dr, eq⟩
  · obtain rfl : i = 0 := by simpa [l, listAt] using hi
    change pickAt H key G y.2.2 l 0 = none at b
    simp [pickAt, ch.1, firstAdmitted_eq, ch.2] at b
  · obtain ⟨no, dr, -⟩ := t 0 (by simp [listAt])
    rw [if_neg fun c => no (at'.2 c)]
    refine ⟨all, ⟨_, _, _, (picked_iff e).2 ⟨dr, rfl, ch⟩⟩, fun x u j pk pa => ?_⟩
    obtain ⟨-, rfl, c⟩ := (picked_iff e).1 pk
    exact no (c.pass.2 pa)
  · obtain rfl : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 a.1).1
      simpa [l, listAt] using this
    obtain rfl : x₀ = x := Option.some.inj a.1
    obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans rank)
    have fm := quiet_formed (H := H) (l := l) rk hr (len ▸ h₂) sum w h1 h2
    have val := completes p.toProfile H key y.2.2.masks l x₀ still 0 _ _ d sum w fm
    rw [← get, len] at fm
    rw [← get] at val
    rw [if_pos (at'.1 b)]
    exact ⟨⟨_, eq, all, fun i hi => absurd hi (Nat.not_lt_zero _), x₀, _, 0, (picked_iff e).2 ⟨(dr 0 le_rfl).1, rfl, a⟩, a.pass.1 b, fm, if_pos val, val⟩, sg⟩

end MoulinTables.Two.Run.Honest
