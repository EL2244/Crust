import MoulinHelped.Adaptive.Proof.LinkOldSettle
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open Moulin.Proof.Box
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w w' : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l' : List KeyState} {C : Crowd G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {v v' : Party G → OutputShares} {tk : Task G → Party G → Bool}
theorem Hides.parted {γ : Party G → OutputShares} {x} (h : Hides g w s C γ x l) (b : ∀ d i j, w.Parted d i j → w'.Parted d i j) :
    Hides g w' s C γ x l := by
  unfold Hides at h ⊢
  rcases ht : C.t with _ | _ | _ <;> rw [ht] at h
  exacts [h, h, ⟨fun j hj => (h.olds j hj).imp_left (barred_mono b), fun j hj => (h.news j hj).imp_left (barred_mono b),
    h.test.imp fun _ x => ⟨x.1, x.2.1, x.2.2.imp_left fun ⟨j, hj, y⟩ => ⟨j, hj, barred_mono b y⟩⟩⟩]
theorem Joined.goes (J : Joined g w s ds p γ l) (h : w.Goes tk w') : Joined g w' s ds p γ l where
  rids := h.passed ▸ J.rids
  due := crowds_congr h.passed ▸ J.due
  hides C hC := (J.hides C (crowds_congr h.passed ▸ hC)).parted h.parted
  keys := by rw [World.of, h.passed]; exact J.keys
  counted of k hk := let ⟨h1, h2, h3⟩ := J.counted of k hk; ⟨h.passed ▸ h1, h2, crowds_congr h.passed ▸ h3⟩
theorem Hides.grown {γ : Party G → OutputShares} {x} (h : Hides g w s C γ x l) (m : Grown l l')
    (has : ∀ S key, (∃ K, C.t = .batch S key K) ∨ (∃ ρ, C.t = .reshare S key ρ) → key.keyNo < l.length) : Hides g w s C γ x l' := by
  unfold Hides at h ⊢
  rcases ht : C.t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [ht] at h
  · obtain ⟨k', e, -⟩ := m _ _ (List.getElem?_eq_getElem h.lt)
    exact h.congr (m.boxKey h.lt) (List.getElem?_eq_some_iff.1 e).1 fun _ x => x.grown m
  · obtain ⟨σ, π, e, H⟩ := h
    refine ⟨σ, π, e, H.load, m.boxKey (has S key (.inl ⟨K, ht⟩)) ▸ H.whole, fun τ hτ => ?_, H.bare, H.terms, H.calm⟩
    obtain ⟨k, hk, T, hT, H⟩ := H.tries τ hτ
    obtain ⟨k', e, -, e2, -, e4⟩ := m _ k hk
    exact ⟨k', e, T, e4 _ _ _ hT, e2 ▸ H⟩
  · exact h.congr (m.boxKey (has S key (.inr ⟨ρ, ht⟩)))
theorem task_boxKey (m : Grown l l') {t : Task G}
    (has : ∀ S key, (∃ K, t = .batch S key K) ∨ (∃ ρ, t = .reshare S key ρ) → key.keyNo < l.length) : t.fullKey l' = t.fullKey l := by
  rcases t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  exacts [rfl, fullKey_congr (m.boxKey (has S key (.inl ⟨K, rfl⟩))), fullKey_congr (m.boxKey (has S key (.inr ⟨ρ, rfl⟩)))]
omit [Side] in
theorem Sided.first {cs : List (Crowd G)} (Y : Sided g s cs γ l) (m : Grown l l') (hG : G.Ok) (ok : C.t.Ok)
    (far : ∀ C' ∈ cs, ∀ d, C'.Under d → ¬ C.Under d) (n : ℕ) (γ₀) : Sided g s (cs ++ [C]) (γ.set n γ₀) l' := by
  refine ⟨⟨Y.extra.1, fun no h => Y.extra.2 no (by simp at h; omega)⟩, fun C' hC S key K ht d u => ?_,
    fun d hd => (Y.known d hd).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩⟩
  · rcases List.mem_append.1 hC with hC | hC
    · have N := Y.noted C' hC S key K ht d u
      refine ⟨N.same, N.true, fun dn => ?_⟩
      obtain ⟨h0, h1, h2, h3⟩ := N.done dn
      exact ⟨h0, fun a τ b => m.atLevel (h1 a τ b), fun a τ b => m.atLevel (h2 a τ b), fun a τ b c => m.atLevel (h3 a τ b c)⟩
    · obtain rfl := List.mem_singleton.1 hC
      have no (x : List (Transcript G × MoulinMajority.Vals)) (h : x ⊆ s.fast.notes ++ γ.notes) : x.lookup d = none := by
        rcases e : x.lookup d with _ | v
        · rfl
        · obtain ⟨C', h1, h2⟩ := Y.known d (List.mem_append_left _ (List.mem_map.2 ⟨(d, v), h (pair_of_lookup e), rfl⟩))
          exact (far C' h1 d h2 u).elim
      have n1 := no _ (List.subset_append_left ..)
      refine ⟨fun _ => (no _ (List.subset_append_right ..)).trans n1.symm, by rw [n1]; nofun, fun dn => ?_⟩
      obtain ⟨j, hj⟩ := (keepers_card hG ok (by rw [ht])).2.2.2
      obtain ⟨y, hy, e⟩ := List.mem_map.1 (dn j (u.t ▸ hj))
      obtain ⟨C', h1, h2⟩ := Y.known d (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, congrArg Prod.snd e⟩))
      exact (far C' h1 d h2 u).elim
end MoulinHelped.Adaptive.Link
