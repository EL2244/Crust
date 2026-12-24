-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.ReplySane`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.ReplyLemmas
import MoulinMajority.Adaptive.Static.Proof.Invariants.ReplyTakes
import MoulinMajority.Adaptive.Static.Proof.Invariants.Set
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w y2 : World G} {c : ℕ} {a b'' : PrepRun G} {r : Broadcast G} {p : Private G}
  {q : PreCommit G (PrepResult G)} {j : Party G}

theorem apart_keep (hw : w.Tidy ρ) (hS : Swap w y2 c a b'') (hN' : y2.Named)
    (hnamed : a.transcript.past ≠ [] → b''.own.1.named = a.own.1.named) {x x' : PrepRun G} (hxs : x'.party = x.party) (hxr : x'.transcript.sid = x.transcript.sid)
    (hxn : x'.own.1.named = x.own.1.named) (hm : (w.peerRun x.transcript j).isSome) : y2.KeysDiffer x' j ↔ w.KeysDiffer x j := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨hmr, hms, hmi, hme⟩ := (mate_iff hw.named).1 hm
  obtain ⟨cm, hcm⟩ := List.mem_iff_getElem?.1 hmr
  obtain ⟨m', hm', hn'⟩ : ∃ m', y2.peerRun x'.transcript j = some m' ∧ m'.own.1.named = m.own.1.named := by
    by_cases e : cm = c
    · subst e; rw [hS.get] at hcm; cases hcm
      have hp : a.transcript.past ≠ [] := Transcript.rid_isSome.1 hmi
      refine ⟨b'', (mate_iff hN').2 ⟨List.mem_of_getElem? hS.get_self, hS.seat.trans hms, ?_, ?_⟩, hnamed hp⟩
      · rw [hS.rid hp]; exact hmi
      · rw [hS.rid hp, hme, hxr]
    · exact ⟨m, (mate_iff hN').2 ⟨List.mem_of_getElem? (by rw [hS.get_ne e]; exact hcm), hms, hmi, by rw [hme, hxr]⟩, rfl⟩
  simp only [World.KeysDiffer, hm, hm', Option.mem_def, Option.some.injEq, exists_eq_left', hxs, hxn, hn']

theorem named_next (hw : w.Tidy ρ) (T : Takes ρ w c a r p q) (hS : Swap w y2 c a b'')
    (hd : b''.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) : y2.Named := by
  refine hS.named hw.named fun r' hr' => ?_
  rw [hd] at hr'
  rw [hS.seat]
  rcases e : a.transcript.past with _ | ⟨r0, l⟩
  · rw [e] at hr'; simp at hr'; subst hr'; exact (T.nonce (by simp [e])).1
  · rw [e, List.getLast?_cons_cons] at hr'
    exact (hw.named c a T.get).2 r' (by rw [e]; exact hr')
theorem fine_other (hw : w.Tidy ρ) (hS : Swap w y2 c a b'') (hN' : y2.Named)
    (hnamed : a.transcript.past ≠ [] → b''.own.1.named = a.own.1.named) (htags : w.tags <:+ y2.tags)
    {c' : ℕ} (hc : c' ≠ c) {x : PrepRun G} (hx : w.runs[c']? = some x) : y2.Fine ρ c' x := by
  have f := hw.runs c' x hx
  have hx' : y2.runs[c']? = some x := by rw [hS.get_ne hc]; exact hx
  refine ⟨f.task, fun r' hr' => ⟨(f.nonce r' hr').1, fun j i h' => by rw [hS.length]; exact (f.nonce r' hr').2 j i h'⟩,
    fun hp => ⟨(mate_iff hN').2 ⟨List.mem_of_getElem? hx', rfl, Transcript.rid_isSome.2 hp, rfl⟩, hS.tables.index (f.mate hp).2⟩,
    f.sent, f.wait, f.kept, f.length, fun n r' y hr hy => ?_, f.early⟩
  obtain ⟨t1, t2⟩ := f.tested n r' y hr hy
  refine ⟨t1, fun j hj => ?_⟩
  obtain ⟨h2, τ, hτ, e1, e2, e3⟩ := t2 j hj
  refine ⟨fun hn q => h2 hn ?_, τ, htags.subset hτ, e1, e2, e3⟩
  have hlt : n < x.transcript.past.length := by simpa using (List.getElem?_eq_some_iff.1 hr).1
  have hm := tag_mate hw hτ e1 e2 (by omega) hlt.le
  exact (apart_keep hw hS hN' hnamed rfl rfl rfl hm).1 q
end MoulinMajority.Adaptive
