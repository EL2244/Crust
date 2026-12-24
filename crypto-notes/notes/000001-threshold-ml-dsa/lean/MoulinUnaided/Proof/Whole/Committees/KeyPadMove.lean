import MoulinUnaided.Proof.Whole.Committees.KeyPadStep
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pads
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight}
variable {H : Bytes → Out} {K : Kem} {nb : ℕ} {f : Prf G T} {sk pk : Host N → Bytes} {tab : Slot N → Bytes}

theorem apart {u} {z : B.sight.St} {v F} (h : Inv (N := N) g true u z v F) {t : Moulin.Engine.Task G} {r : T.Sid}
    (hc : ∀ a ∈ crew t, ∃ c, g.Is z c a t r) : Apart t u v r := by
  have old {a} (ha : a ∈ t.old \ G.C) : a ∈ crew t := mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 ha).1, (mem_sdiff.1 ha).2⟩
  have key (a b) : ∃ k, Both t.old a b → v.key (u.key (.inl r) a b) = .inr k ∧ whose k = (a, b) := by
    by_cases hab : Both t.old a b
    · obtain ⟨c, hc⟩ := hc a (old hab.2.1)
      obtain ⟨k, h₁, h₂⟩ := h.named c a t r hc b (mem_erase.2 ⟨hab.1.ne', old hab.2.2⟩)
      exact ⟨k, fun _ => ⟨h₁, by rw [h₂, min_eq_right hab.1.le, max_eq_left hab.1.le]⟩⟩
    · exact ⟨.made a b (Classical.arbitrary _) ([], []), fun h => (hab h).elim⟩
  choose κ hκ using key
  exact ⟨κ, fun a b hab => (hκ a b hab).1, fun a b a' b' h₁ h₂ e => by rw [← (hκ a b h₁).2, e, (hκ a' b' h₂).2]⟩
theorem facts {u} {z z' : B.sight.St} {v F} (h : Inv (N := N) g true u z v F) (hs : g.Still z z') {x : B.Q} {a : Aim G T}
    (h₁ : g.Aims z' x (some a)) (h₂ : g.Aimed z' a) : Facts g x a u (z', v, F) := by
  have own (hne : a.step ≠ .start) {r} (hr : u.rid a.run = some r) : g.Is z a.run a.seat a.task r :=
    ⟨hs.born ▸ h₂.born hne, h.rid ▸ hr⟩
  refine ⟨hs.good, h₁, by rw [h.rid, hs.rid], fun d y hy r hr => ?_, fun hne r hr hp => ?_, fun k r hp => ?_,
    fun k n d hn => ?_, fun n d π hπ => ?_⟩
  · have hI := own (by simp [hy]) hr
    have hm : g.met z a.run := hs.met ▸ (h₂.test _ d y hy r (hs.rid ▸ hI.2)).2 (by simp)
    refine apart h fun b hb => ?_
    by_cases e : b = a.seat
    · exact ⟨_, e ▸ hI⟩
    · exact (h.met _ _ _ _ hI hm b (mem_erase.2 ⟨e, hb⟩)).1
  · obtain ⟨t, ⟨b, hb⟩, ht⟩ := h.passed r (hs.passed ▸ hp)
    obtain ⟨c, hc⟩ := ht b hb
    obtain rfl := (h.once _ _ _ _ _ _ _ hc (own hne hr)).1
    exact apart h ht
  · rw [hs.passed] at hp
    exact ⟨Option.not_isSome_iff_eq_none.1 fun e => hp (h.pads k r (.inl e)),
      Option.not_isSome_iff_eq_none.1 fun e => hp (h.pads k r (.inr e))⟩
  · rw [hs.stored] at hn
    exact Option.not_isSome_iff_eq_none.1 fun e => by simpa [hn] using h.waves k n d e
  · obtain ⟨t, r, h₃, -, h₄⟩ := h.stored rfl n d π (hs.stored ▸ hπ)
    exact ⟨t, r, hs.root _ _ h₃, fun a b hab => h₄ a b hab.1 hab.2.1 hab.2.2⟩
theorem moves_meet (hL : Lawful' H g) {x : B.Q} {a : Aim G T} (e : Given G) {u : Notes N T} {w w' : Ground B N}
    (h : Facts g x a u w) (hw : Near w w') :
    Meets g H K f sk tab (moves K true pk tab x a e u) (moves K false pk tab x a e u) w w' := by
  obtain ⟨c, j, t, step⟩ := a
  cases step with
  | start =>
    simp only [moves]
    split_ifs
    · exact go_adds hL e 0 h hw (by simp)
    · exact .sim (q := False) (.pure rfl) hw
  | other => exact go_adds hL e 0 h hw (by simp)
  | first rid label =>
    simp only [moves]
    refine .sim (q := False) (Sim.ite (.pure rfl) (Sim.same (Sim.call trivial False.elim) fun r => ?_)) hw
    obtain ⟨r, done⟩ := r
    cases done with
    | echo n d y =>
      refine Sim.ite (.pure rfl) (Sim.same (Sim.plain ?_) fun _ => adds_sim _ _ _ _ _ (by simp) (by simp))
      repeat' first
        | with_reducible refine Makes.family fun _ => ?_ | with_reducible refine Makes.pairs _ _ fun _ _ => ?_
        | with_reducible refine Makes.map _ ?_ | with_reducible refine Makes.bind ?_ fun _ => ?_
        | with_reducible refine Makes.ite ?_ ?_ | exact True.intro | exact id | refine Makes.call ?_ | split
    | _ => exact .pure rfl
  | test n d y =>
    cases hr : u.rid c with
    | none => simp only [moves, hr]; exact .sim (q := False) (.pure rfl) hw
    | some rid =>
      simp only [moves, hr, if_true, Bool.false_eq_true, if_false]
      refine Meets.bind (Sim.makes ?_) hw fun ok v v' hv hv' => ?_
      · exact Makes.allM (fun _ => Makes.call ⟨trivial, id⟩) _
      by_cases hok : ¬ ok = true
      · rw [if_pos hok, if_pos hok]; exact .sim (q := False) (.pure rfl) hv
      rw [if_neg hok, if_neg hok]
      refine Meets.mute ?_ hv fun _ v v' hv h₁ => ?_
      · repeat' first
          | with_reducible refine Makes.family fun _ => ?_ | with_reducible refine Makes.pairs _ _ fun _ _ => ?_
          | with_reducible refine Makes.map _ ?_ | with_reducible refine Makes.bind ?_ fun _ => ?_
          | with_reducible refine Makes.ite ?_ ?_ | exact True.intro | exact id | refine Makes.call ?_
      by_cases hn : n = .inl .final
      · rw [if_pos hn]
        refine Meets.mute (Makes.pairs _ _ fun _ _ => Makes.call trivial) hv fun _ v v' hv h₂ => ?_
        exact Meets.bind (Sim.family fun _ => Sim.ite (Sim.same (Sim.makes (Makes.call ⟨id, fun _ => id⟩)) fun _ =>
          Sim.same (Sim.sealed _ _ _) fun _ => Sim.pure rfl) (Sim.pure rfl)) hv fun _ v v' hv h₃ =>
            go_adds hL e _ (h.hold (hv'.trans ((h₁.trans h₂).trans h₃))) hv (by simp [hr])
      · rw [if_neg hn]
        exact Meets.bind (Sim.family fun _ => Sim.ite (Sim.same (Sim.makes (Makes.call ⟨id, fun _ => id⟩)) fun _ =>
          Sim.same (Sim.sealed _ _ _) fun _ => Sim.pure rfl) (Sim.pure rfl)) hv fun _ v v' hv h₃ =>
            go_adds hL e _ (h.hold (hv'.trans (h₁.trans h₃))) hv (by simp [hr])
theorem layer_meet (hL : Lawful' H g) (x : Up B N) {u} {w w' : Ground B N} (h : Inv g true u w.1 w.2.1 w.2.2) (hw : Near w w') :
    Meets g H K f sk tab (layer K nb true pk tab x u) (layer K nb false pk tab x u) w w' := by
  cases x with
  | go x e =>
    obtain ⟨z, v, F⟩ := w
    obtain ⟨_, v', F'⟩ := w'
    obtain rfl : z = _ := hw.st
    simp only [layer, Meets, Shared.Circuit.call_bind, ground_ask, server, lawM_map, PMF.bind_map]
    refine (couples_same _).bind ?_
    rintro ⟨a, s⟩ _ ⟨rfl, ha⟩
    have near : Near (B := B) ((z.1, s), v, F) ((z.1, s), v', F') := ⟨rfl, hw.keys, hw.sent, hw.host, hw.off⟩
    obtain hl | ⟨hs, h₁, h₂⟩ := hL.aim x z h.good _ ha
    · exact Meets.lost hL hl
    cases a with
    | none =>
      refine Meets.sim (Sim.plain ⟨trivial, fun _ => ?_⟩) near
      dsimp only
      repeat' first
        | with_reducible refine Makes.family fun _ => ?_ | with_reducible refine Makes.pairs _ _ fun _ _ => ?_
        | with_reducible refine Makes.map _ ?_ | with_reducible refine Makes.bind ?_ fun _ => ?_
        | with_reducible refine Makes.ite ?_ ?_ | exact True.intro | exact id | refine Makes.call ?_ | split
    | some a =>
      dsimp only [comp]
      split_ifs
      · exact Meets.sim (q := False) (.pure rfl) near
      · exact moves_meet hL e (facts h hs h₁ (h₂ a rfl)) near
  | _ =>
    refine Meets.sim (Sim.plain ?_) hw
    simp only [layer]
    repeat' first
      | with_reducible refine Makes.family fun _ => ?_ | with_reducible refine Makes.pairs _ _ fun _ _ => ?_
      | with_reducible refine Makes.map _ ?_ | with_reducible refine Makes.bind ?_ fun _ => ?_
      | with_reducible refine Makes.ite ?_ ?_ | exact True.intro | exact id | refine Makes.call ?_ | split
end MoulinUnaided.Whole.Pairwise.OnHosts.Pads
