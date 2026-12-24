import Refine.MoulinMajorityFull.Proof.PackedProgLandOutClear
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutRounds
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFields
open Common MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem mem_take_drop {α : Type} {l : List α} {a b : ℕ} {y : α} (h : y ∈ (l.take a).drop b) :
    ∃ m, b ≤ m ∧ m < a ∧ l[m]? = some y := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_drop, List.length_take] at hk
  refine ⟨b + k, by omega, by omega, ?_⟩
  rw [List.getElem_drop, List.getElem_take, List.getElem?_eq_getElem (by omega)]

theorem LandCtx.aloftNamed
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) {q : ℕ} (hq : outNumber (c.in_transit.val[j]).2.2 = some q) :
    c.in_transit.val[j] ∈ c0.named.val ∧ placesTo t n ≤ (c.in_transit.val[j]).1.val ∧
      (c.in_transit.val[j]).1.val < placesTo t n + openedIn t n := by
  have I := ctx.hI0
  have hk : (c.in_transit.val[j]).2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie] := by
    have hK := ends_kind (ctx.hE _ (List.getElem_mem hj))
    revert hq
    rcases he : (c.in_transit.val[j]).2.2 with _ | _ | m | _ | q2 | q2 <;> simp [outNumber]
    · rw [hK.2.2.2.2.1 q2 he]; simp
    · rw [hK.2.2.2.2.2 q2 he]; simp
  have hm : c.in_transit.val[j] ∈ (c0.named.val.take c.next.val).drop c0.next.val := by
    rw [ctx.hcons]; exact List.mem_filter.2 ⟨List.getElem_mem hj, by simpa using hk⟩
  obtain ⟨m, hm1, hm2, hm3⟩ := mem_take_drop hm
  have hml : m < c0.named.val.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hm3; cases hm3
  have hmem : c.in_transit.val[j] ∈ c0.named.val := by
    rw [List.getElem?_eq_getElem hml] at hm3; rw [← Option.some.inj hm3]; exact List.getElem_mem hml
  have hdrop : c.in_transit.val[j] ∈ c0.named.val.drop c0.next.val := by
    rw [List.getElem?_eq_getElem hml] at hm3
    rw [← Option.some.inj hm3]
    exact List.mem_iff_getElem.2 ⟨m - c0.next.val, by simp; omega, by simp; congr 1; omega⟩
  have hge := I.named.2.2.2.2.1 _ hdrop
  rw [I.places.1] at hge
  exact ⟨hmem, hge, ctx.hbef m hm1 hm2 _ hm3⟩
theorem LandCtx.entryQ
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {e : Usize × Reveal × packed.program.Ends} (he : e ∈ c0.named.val) {q : ℕ}
    (hq : outNumber e.2.2 = some q)
    (hout : e.1.val < placesTo t n ∨ placesTo t n + openedIn t n ≤ e.1.val) :
    ∀ j < (laterOf latV).length, qOf ((laterOf latV).getD j (.Receives, 0, 0, 0)).1 ≠ some q := by
  obtain ⟨hlen, hent⟩ := later_len_ent ctx.kk0 ctx.lat
  intro j hj hqj
  have hjF : j < c.in_transit.val.length := by omega
  rw [hent j hjF] at hqj
  have hq' : outNumber (c.in_transit.val[j]).2.2 = some q := by
    unfold latEntry at hqj; revert hqj
    cases (c.in_transit.val[j]).2.2 <;> simp [qOf, outNumber]
  obtain ⟨hmem, hlo, hhi⟩ := ctx.aloftNamed hjF hq'
  exact outNumber_inj ctx.hI0.named.2.2.2.2.2 he hmem hq hq' (fun h => by rw [h] at hout; omega)

theorem LandCtx.outsPost
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∀ e ∈ c'.named.val, ∀ q, outNumber e.2.2 = some q → q < c'.outs.val.length ∧
      if e.1.val < c'.places.val then
        (∃ f, (msAfter t seat to_s to_w clear c latV mw ms vals).Has (wv (outW c' q)) (t.slots * e.2.1.covers.val.length) f) ∧
        ((keeps = true ∨ e.2.1.kind ≠ .Tie) → (msAfter t seat to_s to_w clear c latV mw ms vals).Has (wv (outW c' q))
          (t.slots * e.2.1.covers.val.length) fun _ y => (outsOf t V' γ e.2.1.kind (roundAt t e.1.val).1 (roundAt t e.1.val).2
            e.2.1.covers.val.length).getD y 0)
      else (outW c' q).len.val = 0 := by
  have I := ctx.hI0
  have ht := I.okT
  obtain ⟨-, -, -, -, -, -, -, hnm, -, -, hpl, -, -, -, -, -, -, hou, -, -, -, hpc, -, -, -, -, -, houc, -⟩ := ctx.fields
  have hcc : (laterOf latV) = laterOf latV := rfl
  have hoW : ∀ q, outW c' q = outW r q := fun q => by simp [outW, hou]
  have hlenO : c'.outs.val.length = c0.outs.val.length := by
    rw [hou, ctx.later.outs.1]; simp [houc]
  have hplc : c'.places.val = placesTo t n + openedIn t n := by
    rw [hpl, ctx.i2_eq, hpc, I.places.1]
  have hdl : ms.dealt = ms0.dealt := ctx.hKp.2.1
  have hF' : ms.Fine (ptsS t V') := fineS_agree ctx.hsF ctx.hV I.round.1 (by rw [hdl]; exact I.dealt.2.2.2)
    (by simp only [count, if_true]; omega)
  obtain ⟨-, gL, -⟩ := laterModels_summed (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
    (mw.land (vals.map fpOf)) ms hF' ctx.hcnt (laterOf latV).length le_rfl
  have hsame : ∀ q, (∀ j < (laterOf latV).length, qOf ((laterOf latV).getD j (.Receives, 0, 0, 0)).1 ≠ some q) →
      outW c' q = outW c0 q := fun q h => by
    rw [hoW, ctx.later.outs.2.1 q h]; simp [outW, houc]
  intro e he q hq
  rw [hnm] at he
  obtain ⟨hq0, hI0⟩ := I.outs e he q hq
  refine ⟨by rw [hlenO]; exact hq0, ?_⟩
  obtain ⟨m, hm, hme⟩ := List.getElem_of_mem he
  have hpos := (I.inWide e he).1
  rcases Nat.lt_or_ge m c0.next.val with hm1 | hm1
  ·
    have htk : e ∈ c0.named.val.take c0.next.val := by
      rw [← hme]; exact List.mem_iff_getElem.2 ⟨m, by simp; omega, by simp⟩
    have hlt := I.named.2.2.2.1 e htk
    rw [I.places.1] at hlt
    rw [if_pos (by rw [hplc]; omega)]
    rw [if_pos (by rw [I.places.1]; exact hlt)] at hI0
    rw [hsame q (ctx.entryQ he hq (.inl hlt))]
    obtain ⟨⟨f, hf⟩, hh⟩ := hI0
    refine ⟨⟨f, (hf.stays ctx.hKp).grows gL⟩, fun hc => ?_⟩
    obtain ⟨h3, hfn, hw, hk⟩ := I.landedShow htk hpos
    have ha := outsOf_agree ht ctx.hV γ h3 hfn ctx.hn hk hw hpos
    rw [ha]
    exact ((hh hc).stays ctx.hKp).grows gL
  · rcases Nat.lt_or_ge m c.next.val with hm2 | hm2
    ·
      have hmd : e ∈ (c0.named.val.take c.next.val).drop c0.next.val := by
        rw [← hme]
        exact List.mem_iff_getElem.2 ⟨m - c0.next.val, by simp; omega, by simp; congr 1; omega⟩
      rw [ctx.hcons] at hmd
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem (List.mem_filter.1 hmd).1
      have hlt := ctx.hbef m hm1 hm2 e (by rw [← hme]; exact List.getElem?_eq_getElem hm)
      rw [if_pos (by rw [hplc]; exact hlt)]
      have hil : i < (c.in_transit.val.map (·.2.1)).length := by simpa using hi
      have hplace : e.1.val = placesTo t n + (flat ((c.in_transit.val.map (·.2.1)).take i)).length := by
        have h1 := List.getElem_of_eq ctx.hplc (i := i) (by simpa using hi)
        simp only [List.getElem_map] at h1
        rw [placed_at (placesTo t n) _ hil] at h1
        rw [← hie]
        exact h1
      obtain ⟨-, hwithin⟩ : True ∧ (flat ((c.in_transit.val.map (·.2.1)).take i)).length + (c.in_transit.val[i]).2.1.covers.val.length ≤
          openedIn t n := by
        refine ⟨trivial, ?_⟩
        have := flat_take_le (c.in_transit.val.map (·.2.1)) (i + 1)
        rw [flat_take_succ _ hil, ctx.hflat, (sides_round ht (γ 3) I.round.1 ctx.hn).2] at this
        simpa using this
      have hpos' : 0 < (c.in_transit.val[i]).2.1.covers.val.length := ctx.hpos _ (List.getElem_mem hi)
      have hfa : roundAt t e.1.val = (n, (flat ((c.in_transit.val.map (·.2.1)).take i)).length) := by
        rw [hplace]; exact roundAt_eq I.round.1 ctx.hn (by omega)
      rw [hfa]
      subst hie
      rcases hE : (c.in_transit.val[i]).2.2 with _ | _ | mm | _ | q2 | q2 <;> rw [hE] at hq <;> simp [outNumber] at hq
      · subst hq
        have hK := ctx.keptOut hi hE
        have hkind : (c.in_transit.val[i]).2.1.kind = .Nx := (ends_kind (ctx.hE _ (List.getElem_mem hi))).2.2.2.2.1 q2 hE
        rw [hoW]
        simp only [hkind]
        exact ⟨⟨_, hK⟩, fun _ => hK⟩
      · subst hq
        have hC := ctx.clearOut hi hE
        have hkind : (c.in_transit.val[i]).2.1.kind = .Tie := (ends_kind (ctx.hE _ (List.getElem_mem hi))).2.2.2.2.2 q2 hE
        rw [hoW]
        simp only [hkind]
        refine ⟨hC.1, fun hc => hC.2 ?_⟩
        rcases hc with hc | hc
        · exact hc
        · exact absurd rfl hc
    ·
      have hge := ctx.haft m hm2 e (by rw [← hme]; exact List.getElem?_eq_getElem hm)
      rw [if_neg (by rw [hplc]; omega)]
      have hnot : ¬ e.1.val < c0.places.val := by rw [I.places.1]; omega
      rw [if_neg hnot] at hI0
      rw [hsame q (ctx.entryQ he hq (.inr hge))]
      exact hI0
end Refine.MoulinMajorityFull.Packed
