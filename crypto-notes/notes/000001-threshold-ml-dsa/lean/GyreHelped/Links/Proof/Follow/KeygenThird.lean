import GyreHelped.Links.Proof.Follow.KeygenBase
/-! # The last step of the links -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t : State p L}

theorem extends_refl (I : Engine.State p L) : Extends I I :=
  ⟨fun _ x h => ⟨x, h, .refl _⟩, fun _ x h => ⟨x, h, .refl _⟩, List.suffix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
    ⟨le_rfl, fun _ _ h => h⟩, List.prefix_rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem mem_keys (h : Rel X w s t) {x} (hx : x ∈ s.keys) : x.face.core ∈ w.I.keys := by
  rw [h.keys]; exact List.mem_map_of_mem hx
/-- Calls that leave the ideal state and the made MACs alone, and keep linked ends. -/
theorem rel_same (F : Facts X) (h : Rel X w s t) (wire : Wire X w') (hc : w'.c = w.c) (hm : w'.b.made = w.b.made) (hI : w'.I = w.I)
    (up : ∀ r a, w.b.ends r a matches .linked .. → w'.b.ends r a matches .linked ..) : Rel X w' s t := by
  have le : w.c.Le w'.c := hc ▸ .refl _
  have := rel_keys (ks := s.keys) (born := s.born) (said := w.I.said) F h wire le (by rw [hc]) (by rw [hc])
    (by rw [hI, ← h.keys, ← h.born]) (hI ▸ h.reached) (hI ▸ extends_refl _) (hI ▸ h.coins) h.caps.2.1
    (fun x hx => keyTie_mono F h.reached (hI ▸ h.reached) le (hI ▸ extends_refl _) up (hI ▸ mem_keys h hx) (h.key x hx))
    (fun r k e => .inl (hc ▸ e)) (fun r a b z e => .inl (hm ▸ e)) fun i r x a b => ⟨x, a, b⟩
  rwa [← h.shadow.keys, show ({ t with keys := t.keys, born := s.born } : State p L) = t by rw [← h.shadow.born]] at this
theorem keyProc_face (h : Rel X w s t) (a : Role p) (r : Run p) : w.I.keyProc a r = (s.keyProc a r).map (·.face.core) := by
  simp only [Engine.State.keyProc, State.keyProc, h.keys, List.find?_map]; rfl
theorem firstPass_nil {x : Engine.Proc p 1} : firstPass (x.keyAt X.E X.sl X.ω) [] = none := by
  simp only [firstPass, List.inits, List.findSome?, Engine.Proc.keyAt, Engine.Proc.keyPlan, Plan.run]
  cases x.party <;> rfl

theorem third (O : Ops X) (F : Facts X) (x r cts tags) : Moves X (.third x r cts tags) := fun w s t h => by
  have len : t.keys.length = s.keys.length := by rw [h.shadow.keys, List.length_map]
  simp only [answerWith]
  refine .ite (by rw [len]) (fun hc => ?_) fun _ => .pure fun _ => ⟨rfl, h⟩
  refine (O.third w r (party x) cts tags h.wire).bind fun u v w₁ ⟨e, k1, c1, m1, i1, up, hu⟩ => ?_
  subst e
  have h₁ := rel_same F h k1 c1 m1 i1 up
  refine .ite Iff.rfl (fun e => ?_) fun _ => .pure fun _ => ⟨rfl, h₁⟩
  obtain ⟨hon, was, now⟩ := hu e
  refine (O.hash w₁ (.name r) k1).bind fun a b w₂ ⟨ea, eb, mem, k2, calm⟩ => ?_
  subst ea eb
  have h₂ := F.calm w₁ w₂ s t ∅ h₁ k2 calm fun _ _ _ _ e => e.elim
  refine (O.told w₂ (.keygen x r) (.keygen x r) k2 trivial trivial).bind fun _ _ w₃ ⟨_, _, e3, k3⟩ => .pure fun _ => ⟨by rw [len], ?_⟩
  have none : w₂.I.keyProc x r = none := by
    rw [keyProc_face h₂]
    cases e : s.keyProc x r with
    | none => rfl
    | some y =>
      have hy := List.find?_some e
      simp only [decide_eq_true_eq] at hy
      have := (h.key y (List.mem_of_find?_eq_some e)).linked
      rw [hy.1, hy.2] at this
      exact (was this).elim
  have hI : w₃.I = (X.ideal (.keygen x r) w₂.I).2 := by rw [e3]; exact congrArg Prod.snd (heard_done w₂.c _ _)
  have hI' : w₃.I = { w₂.I with keys := w₂.I.keys ++ [.start x r 0 (fun _ => 0, 0)] } := by
    rw [hI]
    simp only [Ctx.ideal, answerD, answer, Engine.answerWith, via_pure, eval_pure]
    rw [if_pos ⟨(F.honest x).1 hon, hc.1, by rw [none]; rfl, by
      have := X.cap.room; have := hc.2; rw [h₂.keys, List.length_map]; omega⟩]
  have st := F.step w₂.I (.keygen x r) h₂.reached
  rw [← hI] at st
  have c3 : w₃.c = w₂.c := by rw [e3]; rfl
  have b3 : w₃.b = w₂.b := by rw [e3]; rfl
  have le : w₂.c.Le w₃.c := c3 ▸ .refl _
  have := rel_keys (ks := s.keys ++ [⟨.start x r 0 (fun _ => 0, 0), 0, 0, 0, .none, .none, X.h (.name r), []⟩]) (born := s.born)
    (said := w₂.I.said) F h₂ k3 le (by rw [c3]) (by rw [c3]) (by rw [hI', h₂.keys, ← h₂.born, List.map_append]; rfl) st.1 st.2
    (hI ▸ F.coins _ _ h₂.reached h₂.coins) (by have := hc.2; simp; omega) (fun y hy => ?_) (fun r k e => .inl (c3 ▸ e))
    (fun r a b z e => .inl (b3 ▸ e)) fun i r y a b => ⟨y, by simp only [State.keyProc] at a ⊢; rw [Option.mem_def, List.find?_append, a]; rfl, b⟩
  · rw [List.map_append, ← h.shadow.keys] at this
    convert this using 2 <;> first | rfl | exact h.shadow.born
  rcases List.mem_append.1 hy with hy | hy
  · exact keyTie_mono F h₂.reached st.1 le st.2 (fun _ _ e => b3 ▸ e) (by rw [hI']; exact List.mem_append_left _ (mem_keys h₂ hy))
      (h₂.key y hy)
  · rw [List.mem_singleton.1 hy]
    refine ⟨rfl, by rw [b3, calm.ends]; exact now, by rw [c3, k2.current _ mem]; rfl, ⟨fun i hi => by simp [Engine.Proc.start] at hi,
      fun i hi => by simp [Engine.Proc.start] at hi⟩, fun e => (e rfl).elim, fun n hn => by simp at hn, fun e => by simp at e,
      fun k e => by simp at e, fun e => ?_⟩
    exact absurd e (by rw [show (Proc.core _).view = [] from rfl, firstPass_nil]; simp)
end GyreHelped.Links.Keygen
