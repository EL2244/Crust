import Moulin.Proof.Majority.Link.FirmScribeDefs
import MoulinUnaided.Proof.Box.EndPaysAll
noncomputable section
namespace Moulin.Proof.Real.Firm.Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (X)
variable {G : Setup} {s s' : State G}

def Fine (s : State G) (a : Request G) : Prop := ∃ u ∈ s.runs[a.run]?, (a.out2 = none → s.Tagged u.parties a.run a.start) ∧
  match a.attempts with
  | .three _ => Waits s u a.run a.out3 a.seen
  | .four _ => Waits s u a.run a.out3 a.seen.tail ∧ Waits s u a.run a.out4 a.seen
  | _ => True
theorem Fine.grow (hr : ∀ (r : ℕ) u, s.runs[r]? = some u → s'.runs[r]? = some u) (ht : s.tags ⊆ s'.tags) {a : Request G}
    (h : Fine s a) : Fine s' a := by
  obtain ⟨u, hu, h2, h3⟩ := h
  have t {L} (e : s.Tagged u.parties a.run L) : s'.Tagged u.parties a.run L := fun i m => ht (e i m)
  have w {o L} (e : Waits s u a.run o L) : Waits s' u a.run o L := ⟨fun z => t (e.1 z), e.2⟩
  refine ⟨u, hr _ _ hu, fun z => t (h2 z), ?_⟩
  revert h3
  cases a.attempts <;> intro h3
  exacts [trivial, w h3, ⟨w h3.1, w h3.2⟩, trivial]
theorem Shown.next (h : Shown s) (hr : ∀ (r : ℕ) u, s.runs[r]? = some u → s'.runs[r]? = some u) (ht : s.tags ⊆ s'.tags)
    (hw : ∀ b ∈ s'.requests, b ∈ s.requests ∨ Fine s b) : Shown s' :=
  fun b m => Fine.grow hr ht ((hw b m).elim (h b) id)
theorem Shown.same (h : Shown s) (hr : s'.runs = s.runs) (hw : s'.requests = s.requests) (ht : s.tags ⊆ s'.tags) : Shown s' :=
  h.next (fun _ _ e => hr ▸ e) ht fun _ m => .inl (hw ▸ m)
theorem Shown.start (h : Shown s) {u} (hr : s'.runs = s.runs ++ [u]) (hw : s'.requests = s.requests) (ht : s'.tags = s.tags) :
    Shown s' :=
  h.next (fun r u' e => by rw [hr]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e)
    (ht ▸ List.Subset.refl _) fun _ m => .inl (hw ▸ m)
theorem Shown.set (h : Shown s) {c b} (hr : s'.runs = s.runs) (hw : s'.requests = s.requests.set c b) (ht : s.tags ⊆ s'.tags)
    (hb : Fine s b) : Shown s' :=
  h.next (fun _ _ e => hr ▸ e) ht fun _ m => (List.mem_or_eq_of_mem_set (hw ▸ m)).imp id fun e => by rw [e]; exact hb
theorem tags_same {α : Type} {l : List α} : l ⊆ l := List.Subset.refl _
theorem tags_cons {α : Type} {l : List α} {a} : l ⊆ a :: l := List.subset_cons_self ..
theorem shown_ite {e : Prop} [Decidable e] {v : Msg × State G} (h : e → Shown v.2) :
    ∀ z ∈ (if e then some v else none), Shown z.2 := by
  split_ifs with t; exacts [on_some (h t), nofun]
theorem shown_after (h : Shown s) (r j u L y yq k) : Yields (fun o => ∀ z ∈ o, Shown z.2) (s.after r j u L y yq k) := by
  cases k with
  | rho => exact fun _ _ => on_some (h.same rfl rfl tags_same)
  | weights => exact fun _ => on_some (h.same rfl rfl tags_cons)
  | serve => exact on_some (h.same rfl rfl tags_same)
  | _ => exact shown_ite fun _ => h.same rfl rfl tags_cons
theorem shown_init : Shown (State.init : State G) := nofun
theorem shown_step (x : Call G) (s : State G) (h : Shown s) : Yields (fun r => Shown r.2) (answer x s) := by
  have tried (o : Option (Msg × State G)) (y : ∀ z ∈ o, Shown z.2) : Shown (o.elim s (·.2)) := by
    cases o; exacts [h, y _ rfl]
  cases x with
  | ora z => exact .map (.all fun _ => h)
  | look => exact .pure h
  | toss ρ v => simp only [answer, State.toss]; split_ifs; exacts [.map (.all fun _ => h.same rfl rfl tags_same), .pure h]
  | keygen N =>
    simp only [answer]; split
    · exact .any fun _ => .any fun _ => .pure (h.start (u := .keygen _ _ _) rfl rfl rfl)
    · exact .pure h
  | batch P key nb x =>
    simp only [answer]; split
    · exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure (h.start (u := .batch _ _) rfl rfl rfl)
    · exact .pure h
  | reshare P key N =>
    simp only [answer]; split
    · exact .any fun _ => .any fun _ => .any fun _ => .pure (h.start (u := .reshare _ _ _ _) rfl rfl rfl)
    · exact .pure h
  | net r j x =>
    refine .inRun (P := Shown) (fun _ => h) fun u hu => Yields.mono ?_ tried
    unfold State.step
    dsimp only
    split <;> first
      | exact .pure (on_some (h.same rfl rfl tags_same)) | exact .pure (on_some (h.same rfl rfl tags_cons))
      | exact .pure (shown_ite fun _ => h.same rfl rfl tags_same) | exact .pure (shown_ite fun _ => h.same rfl rfl tags_cons)
      | exact .pure nofun | skip
    · split_ifs; exacts [shown_after h .., .pure nofun]
    · unfold State.begin; dsimp only
      split_ifs <;> first
        | exact .pure nofun
        | exact .any fun _ => .pure (on_some (h.next (fun _ _ e => e) tags_cons fun b m =>
            (List.mem_append.1 m).imp id fun e => by rw [List.mem_singleton.1 e]; exact ⟨_, hu, nofun, trivial⟩))
  | relay r j L =>
    refine .inRun (P := Shown) (fun _ => h) fun u _ => Yields.mono ?_ tried
    unfold State.follow
    split
    · split_ifs
      · exact .any fun _ => .pure (on_some (h.same rfl rfl tags_same))
      · exact .pure nofun
    · split_ifs; exacts [.pure (on_some (h.same rfl rfl tags_cons)), .pure nofun]
    · exact .pure nofun
  | turn c x =>
    refine .inWave (P := Shown) h fun u a e _ => Yields.mono ?_ tried
    obtain ⟨v, hv, h2, h3⟩ := h a (List.mem_of_getElem? e)
    unfold State.turn
    dsimp only
    split
    · refine .any fun picks => .pure ?_
      split_ifs
      · exact on_some (h.set rfl rfl tags_same ⟨v, hv, h2, trivial⟩)
      · exact on_some (h.set rfl rfl tags_cons ⟨v, hv, h2, nofun, on_some rfl⟩)
    · next _ _ y ts ht =>
      rw [ht] at h3
      exact .pure (on_some (h.set rfl rfl tags_cons ⟨v, hv, h2, h3, nofun, on_some rfl⟩))
    · exact .pure (on_some (h.set rfl rfl tags_same ⟨v, hv, h2, trivial⟩))
    · exact .pure nofun
  | unpad c =>
    refine .inWave (P := Shown) h fun u a e hu => Yields.mono (.pure ?_) tried
    obtain ⟨v, hv, h2, h3⟩ := h a (List.mem_of_getElem? e)
    obtain rfl : u = v := Option.some.inj (hu.symm.trans hv)
    unfold State.unpad
    split
    · exact shown_ite fun t => h.set rfl rfl tags_same ⟨u, hv, fun _ => t, h3⟩
    · next L w _ o =>
      refine shown_ite fun t => h.set rfl rfl tags_same ⟨u, hv, h2, ?_⟩
      revert h3
      dsimp only
      cases a.attempts <;> intro h3
      exacts [trivial, ⟨fun _ => h3.2 _ o ▸ t, nofun⟩, ⟨⟨fun _ => h3.1.2 _ o ▸ t, nofun⟩, h3.2⟩, trivial]
    · next L w _ _ o =>
      refine shown_ite fun t => h.set rfl rfl tags_same ⟨u, hv, h2, ?_⟩
      revert h3
      dsimp only
      cases a.attempts <;> intro h3
      exacts [trivial, h3, ⟨h3.1, fun _ => h3.2.2 _ o ▸ t, nofun⟩, trivial]
    · nofun
end Moulin.Proof.Real.Firm.Scribe
