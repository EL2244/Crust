import Refine.MoulinMajorityFull.Proof.PackedProgLandLater
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandHelp
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandLaterPre
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandOnce
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms ms0 : Prog}

theorem laterOk_all (hw : System.Platform.numBits = 64) {c c0 : packed.program.Packed}
    (hI0 : Is c0 t seat keeps V vq cov γ n mw ms0) (hn : n ≤ 11)
    (hcs : c = { c0 with next := c.next, zeros := c.zeros, in_transit := c.in_transit, summed := c.summed })
    (hflat : flat (c.in_transit.val.map (·.2.1)) = opensIn t (γ 3) n) (hpos : ∀ x ∈ c.in_transit.val, 0 < x.2.1.covers.val.length)
    (hE : ∀ x ∈ c.in_transit.val, EndsOk x.2.1.kind x.2.2)
    (hcons : (c0.named.val.take c.next.val).drop c0.next.val =
        c.in_transit.val.filter fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie])
    (to_s to_w clear : Slice field.Fp) (reads : Slice (alloc.vec.Vec field.Fp))
    (hs : to_s.val.map fpOf = if seat then (List.range (gives t false n)).map (fun g => V' false (place t false n + g)) else [])
    (hk : to_w.val.map fpOf = if keeps then (List.range (gives t true n)).map (fun g => V' true (place t true n + g)) else [])
    (hc : clear.val.map fpOf = if n = 11 then (List.range (t.slots * openedIn t 11)).map (fun x => ((γ 11).word x).1) else [])
    (vals : List field.Fp) (p : program.Program) (hp : Prog.Is p (mw.land (vals.map fpOf))) (hext : Ext c.wide p)
    (later : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize))
    (hlat : later.val.map (fun e => (e.1, e.2.1.val, e.2.2.1.val, e.2.2.2.val)) =
      (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).2.2.2.2.2.2.2)
    (cc : packed.program.Packed) (hccw : cc.wide = p) (hcco : cc.outs = c.outs)
    (hccp : cc.outputs.val = c.outputs.val ++ List.replicate c.in_transit.val.length (alloc.vec.Vec.new field.Fp))
    (hfw : mw.Fits (roots t)) (hfs : ms.Fits (2 * t.slots * openedIn t n))
    (hkk : ms.kept.length + 2 * t.slots * openedIn t n < 2 ^ 31) (hmsf : ms.follows = !keeps) :
    LaterOk t seat to_s.val to_w.val clear.val c.in_transit (laterOf later) c.outputs.val.length cc (mw.land (vals.map fpOf)) ms := by
  have hL0 : c.layout = c0.layout := by rw [hcs]
  have hkk0 : c.layout.k.val = t.slots := by rw [hL0]; exact hI0.layout.k
  have h3 := hI0.round.1
  have ht := hI0.okT
  obtain ⟨hlen, hent⟩ := later_len_ent hkk0 hlat
  have hstep := landFold_step (to_s := to_s) (clear := clear) (reads := reads) ht h3 hn hkk0 hflat hE
  set F := c.in_transit.val with hFd
  have hsides := sides_round ht (γ 3) h3 hn
  have hends : ∀ j (hj : j < F.length), ((laterOf later).getD j (.Receives, 0, 0, 0)).1 = (F[j]).2.2 ∧
      ((laterOf later).getD j (.Receives, 0, 0, 0)).2.2.2 = j := by
    intro j hj
    rw [hent j hj]
    unfold latEntry
    dsimp only
    split <;> (rename_i heq; exact ⟨heq.symm, rfl⟩)
  obtain ⟨s0, s1, s2⟩ := sides_three ht (γ 3) h3 hn
  obtain ⟨hsL, hkL, hcL⟩ := land_lens hs hk hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hlen] at hj
    obtain ⟨e1, e2⟩ := hends j hj
    rw [e2, e1]
    refine ⟨hj, ?_⟩
    show ((F.getD j _)).2.2 = _
    rw [List.getD_eq_getElem _ _ hj]
  · have : (laterOf later).map (·.2.2.2) = List.range F.length := by
      apply List.ext_getElem (by simp [hlen])
      intro j h1 h2
      simp only [List.length_map] at h1
      have := (hends j (by omega)).2
      rw [List.getD_eq_getElem _ _ h1] at this
      simp [this]
    rw [this]; exact List.nodup_range
  · rw [hccp, List.length_append, List.length_replicate]
  · intro j hj hR hseat
    rw [hlen] at hj
    obtain ⟨e1, e2⟩ := hends j hj
    rw [e1] at hR
    have hEj := hE _ (List.getElem_mem hj)
    rw [hR] at hEj
    have hk : (F[j]).2.1.kind = .Square := (ends_kind hEj).1 rfl
    have hst := (hstep j hj).1
    rw [hk] at hst
    simp [sideOf, replyOf] at hst
    rw [hent j hj]
    simp only [latEntry, hR]
    rw [hsL hseat, ← s0]
    constructor <;> omega
  · intro j hj j' hj' hR hR'
    rw [hlen] at hj hj'
    rw [(hends j hj).1] at hR
    rw [(hends j' hj').1] at hR'
    have sq : ∀ i (hi : i < F.length), (F[i]).2.2 = .Roots → (F[i]).2.1.kind = .Square := fun i hi hR =>
      (ends_kind (hE _ (List.getElem_mem hi))).1 hR
    exact square_once hcons hI0.squares.2 hj hj' (sq j hj hR) (sq j' hj' hR')
  · intro j hj
    rw [hlen] at hj
    obtain ⟨e1, e2⟩ := hends j hj
    have hEj := hE _ (List.getElem_mem hj)
    refine ⟨fun hR hseat => ?_, fun hR hseat => ?_⟩
    · rw [e1] at hR; rw [hR] at hEj
      have hk : (F[j]).2.1.kind = .Masked := (ends_kind hEj).2.1 rfl
      have hst := (hstep j hj).1
      rw [hk] at hst
      simp [sideOf, replyOf] at hst
      rw [hent j hj]; simp only [latEntry, hR]
      rw [hsL hseat, ← s0]; omega
    · rw [e1] at hR; rw [hR] at hEj
      have hk : (F[j]).2.1.kind = .Good := (ends_kind hEj).2.2.1 rfl
      have hst := (hstep j hj).2.2
      rw [hk] at hst
      simp [sideOf, replyOf] at hst
      rw [hent j hj]; simp only [latEntry, hR]
      rw [hcL, ← s2]; simpa using hst
  · intro j hj m hm
    rw [hlen] at hj
    obtain ⟨e1, e2⟩ := hends j hj
    rw [e1] at hm
    have hEj := hE _ (List.getElem_mem hj)
    rw [hm] at hEj
    have hk : (F[j]).2.1.kind = .Mixed := (ends_kind hEj).2.2.2.1 m rfl
    have hmemF : F[j] ∈ (c0.named.val.take c.next.val).drop c0.next.val := by
      rw [hcons, List.mem_filter]; exact ⟨List.getElem_mem hj, by simp [hk]⟩
    have hmem : F[j] ∈ c0.named.val := List.mem_of_mem_take (List.mem_of_mem_drop hmemF)
    obtain ⟨hisw, hhas, -⟩ := hI0.masks _ hmem m hm
    have hcw : c.wide = c0.wide := by rw [hcs]
    refine ⟨by rw [hccw]; exact hisw.ext (hcw ▸ hext), hhas.made, fun hseat => ?_⟩
    have hst := (hstep j hj).1
    rw [hk] at hst
    simp [sideOf, replyOf] at hst
    rw [hent j hj]; simp only [latEntry, hm]
    rw [hhas.len, hsL hseat, ← s0]; omega
  · intro j hj q hq
    rw [hlen] at hj
    obtain ⟨e1, e2⟩ := hends j hj
    rw [e1] at hq
    have hEj := hE _ (List.getElem_mem hj)
    have hkind : ((F[j]).2.1.kind = .Nx ∧ ∃ q', (F[j]).2.2 = .Kept q' ∧ q'.val = q) ∨
        ((F[j]).2.1.kind = .Tie ∧ ∃ q', (F[j]).2.2 = .Clear q' ∧ q'.val = q) := by
      revert hq hEj
      rcases (F[j]).2.2 with _ | _ | _ | _ | q' | q' <;> intro hq hEj <;> simp [qOf] at hq
      · rcases hEj with hf | ⟨_, hh⟩ | ⟨_, hh⟩
        · left; refine ⟨?_, q', rfl, hq⟩; revert hf; cases (F[j]).2.1.kind <;> simp [EndsFit]
        · cases hh
        · cases hh
      · rcases hEj with hf | ⟨_, hh⟩ | ⟨_, hh⟩
        · right; refine ⟨?_, q', rfl, hq⟩; revert hf; cases (F[j]).2.1.kind <;> simp [EndsFit]
        · cases hh
        · cases hh
    have hmemF : F[j] ∈ (c0.named.val.take c.next.val).drop c0.next.val := by
      rw [hcons, List.mem_filter]
      refine ⟨List.getElem_mem hj, ?_⟩
      rcases hkind with ⟨hk, -⟩ | ⟨hk, -⟩ <;> simp [hk]
    have hmem : F[j] ∈ c0.named.val := List.mem_of_mem_take (List.mem_of_mem_drop hmemF)
    have hout : outNumber (F[j]).2.2 = some q := by
      rcases hkind with ⟨-, q', hq', e⟩ | ⟨-, q', hq', e⟩ <;> simp [hq', outNumber, e]
    have ho := (hI0.outs _ hmem q hout).1
    have hcov : covOf c.in_transit j = (F[j]).2.1.covers.val.map (·.val) := by
      simp [covOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, F]
    rw [e2, hent j hj]
    have hlenF : j < (F.map (·.2.1)).length := by simpa using hj
    refine ⟨by rw [hcco, hcs]; exact ho, ?_, ?_, ?_, ?_⟩
    · rw [hcov, List.length_map]
      rcases hkind with ⟨-, q', hq', -⟩ | ⟨-, q', hq', -⟩ <;> simp [latEntry, hq']
    · rw [hcov]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_map] at hy
      simp only [List.getElem_map]
      have hcy := cover_of_show (l := F.map (·.2.1)) hflat hlenF (y := y) (by simpa using hy)
      have hky := kind_of_show (l := F.map (·.2.1)) hflat hlenF (y := y) (by simpa using hy)
      simp only [List.getElem_map] at hcy hky
      rw [hcy]
      have hPL : (flat ((F.map (·.2.1)).take j)).length + y < openedIn t n := by
        have := flat_take_le (F.map (·.2.1)) (j + 1)
        rw [flat_take_succ _ hlenF, hflat, (sides_round ht (γ 3) h3 hn).2] at this
        simp at this; omega
      apply cover_tied ht (γ 3) ⟨h3, hn⟩ hPL
      rw [← kindAt_eq ht (γ 3) h3 hn hPL, hky]
      rcases hkind with ⟨hk, -⟩ | ⟨hk, -⟩ <;> simp [hk]
    · intro m hm hne
      rcases hkind with ⟨hk, q', hq', -⟩ | ⟨hk, q', hq', -⟩
      · have hst := (hstep j hj).2.1
        rw [hk] at hst
        simp [sideOf, replyOf] at hst
        simp only [latEntry, hq']
        rw [hkL hne, ← s1]; omega
      · rw [hq'] at hm; cases hm
    · intro m hm
      rcases hkind with ⟨hk, q', hq', -⟩ | ⟨hk, q', hq', -⟩
      · rw [hq'] at hm; cases hm
      · have hst := (hstep j hj).2.2
        rw [hk] at hst
        simp [sideOf, replyOf] at hst
        simp only [latEntry, hq']
        rw [hcL, ← s2]; omega
  · intro j hj j' hj' q hq hq'
    rw [hlen] at hj hj'
    rw [(hends j hj).1] at hq
    rw [(hends j' hj').1] at hq'
    have nk : ∀ i (hi : i < F.length), qOf (F[i]).2.2 = some q →
        (F[i]).2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie] ∧ outNumber (F[i]).2.2 = some q := fun i hi hq => by
      have hEj := hE _ (List.getElem_mem hi)
      revert hq hEj
      rcases (F[i]).2.2 with _ | _ | _ | _ | q' | q' <;> intro hq hEj <;> simp [qOf] at hq
      all_goals refine ⟨?_, by simp [outNumber, hq]⟩
      all_goals rcases hEj with hf | ⟨_, hh⟩ | ⟨_, hh⟩
      all_goals first | cases hh | (revert hf; cases (F[i]).2.1.kind <;> simp [EndsFit])
    obtain ⟨p1, o1⟩ := nk j hj hq
    obtain ⟨p2, o2⟩ := nk j' hj' hq'
    have hnd : (c0.named.val.filterMap fun e => outNumber e.2.2).Nodup := by
      rw [hI0.named.2.2.2.2.2]; exact List.nodup_range
    exact q_once hcons hnd hj hj' p1 p2 o1 o2
  ·
    have hLr : laterOf later = (List.range F.length).map fun j => (laterOf later).getD j (.Receives, 0, 0, 0) := by
      apply List.ext_getElem (by simp [hlen])
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simpa [hlen] using h2)]
    have hsl := sum_lens (l := F.map (·.2.1)) ht h3 hn hflat
    simp only [List.map_map, Function.comp_def] at hsl
    have hFr : F.map (fun x => x.2.1.covers.val.length) = (List.range F.length).map fun j => (F.getD j (0#usize, ⟨.Good, alloc.vec.Vec.new U32⟩, .Receives)).2.1.covers.val.length := by
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simpa using h1)]
      rfl
    have hkc : keptCount (laterOf later) ≤ t.slots * openedIn t n := by
      unfold keptCount
      rw [hLr, List.map_map, ← hsl, hFr, ← List.sum_map_mul_left]
      apply List.sum_le_sum
      intro j hj
      have hj' := List.mem_range.1 hj
      simp only [Function.comp_apply]
      rw [hent j hj', List.getD_eq_getElem _ _ hj']
      unfold latEntry
      generalize (F[j]).2.2 = e
      cases e <;> simp
    have hrc : rootsCount (laterOf later) ≤ roots t := by
      unfold rootsCount
      by_cases h3' : n = 3
      · subst h3'
        have hs3 : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]
        rw [← hs3, hLr, List.map_map, ← hsl, hFr]
        apply List.sum_le_sum
        intro j hj
        have hj' := List.mem_range.1 hj
        simp only [Function.comp_apply]
        rw [hent j hj', List.getD_eq_getElem _ _ hj']
        unfold latEntry
        generalize (F[j]).2.2 = e
        cases e <;> simp
      · refine (le_of_eq ?_).trans (Nat.zero_le _)
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, h1, rfl⟩ := List.getElem_of_mem he
        have hj : j < F.length := by rw [← hlen]; exact h1
        have e1 := (hends j hj).1
        rw [List.getD_eq_getElem _ _ h1] at e1
        rw [e1]
        split
        · rename_i hR
          exfalso
          have hEj := hE _ (List.getElem_mem hj)
          rw [hR] at hEj
          have hk : (F[j]).2.1.kind = .Square := by
            rcases hEj with hf | ⟨_, hh⟩ | ⟨_, hh⟩
            · revert hf; cases (F[j]).2.1.kind <;> simp [EndsFit]
            · cases hh
            · cases hh
          have hpos' := hpos _ (List.getElem_mem hj)
          have hky := kind_of_show (l := F.map (·.2.1)) hflat (by simpa using hj) (y := 0) (by simpa using hpos')
          simp only [List.getElem_map, hk] at hky
          have hPL : (flat ((F.map (·.2.1)).take j)).length + 0 < openedIn t n := by
            have := flat_take_le (F.map (·.2.1)) (j + 1)
            rw [flat_take_succ _ (by simpa using hj), hflat, (sides_round ht (γ 3) h3 hn).2] at this
            simp at this; omega
          rw [kindAt_eq ht (γ 3) h3 hn hPL] at hky
          exact h3' (kindOf_square hky)
        · rfl
    have h2k : 2 * t.slots * openedIn t n = 2 * (t.slots * openedIn t n) := by ring
    refine ⟨hfs.mono (by omega), by omega, ?_⟩
    exact Prog.Fits.mono (m := mw.land (vals.map fpOf)) hfw hrc
  · intro j hj m hm hf
    rw [hlen] at hj
    rw [(hends j hj).1] at hm
    have hEj := hE _ (List.getElem_mem hj)
    rw [hm] at hEj
    have hk' : (F[j]).2.1.kind = .Nx := (ends_kind hEj).2.2.2.2.1 m rfl
    have hst := (hstep j hj).2.1
    rw [hk'] at hst; simp [sideOf, replyOf] at hst
    have hkp : keeps = true := by rw [hmsf] at hf; cases keeps <;> simp at hf ⊢
    have := hpos _ (List.getElem_mem hj); have := (room_of_ok ht).2.2.1
    intro e; rw [e] at hk; rw [if_pos hkp] at hk
    have hl := congrArg List.length hk; simp at hl
    have : 0 < t.slots * (F[j]).2.1.covers.val.length := Nat.mul_pos (by omega) (by omega)
    omega
  · intro j hj q hq
    rw [hlen] at hj
    rw [(hends j hj).1] at hq
    have := hpos _ (List.getElem_mem hj); have := (room_of_ok ht).2.2.1
    rw [hent j hj]; unfold latEntry; revert hq
    rcases (F[j]).2.2 with _ | _ | _ | _ | q' | q' <;> intro hq <;> simp [qOf] at hq <;> exact Nat.mul_pos (by omega) (by omega)
end Refine.MoulinMajorityFull.Packed
