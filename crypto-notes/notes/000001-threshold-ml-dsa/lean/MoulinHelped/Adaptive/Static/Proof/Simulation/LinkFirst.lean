-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkFirst`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkBase
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w w' : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l' : List KeyState} {C : Crowd G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {v v' : Party G → OutputShares} {tk : Task G → Party G → Bool}

theorem crowds_congr (h : w'.committed = w.committed) : w'.crowds ds = w.crowds ds := by unfold World.crowds World.of; rw [h]
theorem Hides.parted {γ : Party G → OutputShares} {x} (h : Hides g w s C γ x l) (b : ∀ d i j, w.Parted d i j → w'.Parted d i j) :
    Hides g w' s C γ x l := by
  unfold Hides at h ⊢
  rcases ht : C.t with _ | _ | _ <;> rw [ht] at h
  exacts [h, h, ⟨h.test, fun j hj => (h.pads j hj).imp_left fun ⟨i, hi, ne, hb⟩ => ⟨i, hi, ne, b _ _ _ hb⟩,
    h.rest.imp_left fun ⟨i, hi, i', hi', hb, H⟩ => ⟨i, hi, i', hi', b _ _ _ hb, H⟩⟩]
theorem Joined.goes (J : Joined g w s ds p γ l) (h : w.Goes tk w') : Joined g w' s ds p γ l where
  rids := h.passed ▸ J.rids
  due := crowds_congr h.passed ▸ J.due
  hides C hC := (J.hides C (crowds_congr h.passed ▸ hC)).parted h.parted
  keys := by rw [World.of, h.passed]; exact J.keys
  counted of k hk := let ⟨h1, h2, h3⟩ := J.counted of k hk; ⟨h.passed ▸ h1, h2, crowds_congr h.passed ▸ h3⟩

def Grown (l l' : List KeyState) : Prop := ∀ (of : ℕ) (k : KeyState), l[of]? = some k → ∃ k', l'[of]? = some k' ∧ k'.cls = k.cls ∧
  k'.s = k.s ∧ k'.live = k.live ∧ ∀ b i T, k.tries.get b i = some T → k'.tries.get b i = some T
theorem Grown.boxKey (h : Grown l l') {of : ℕ} (hl : of < l.length) : MoulinHelped.Adaptive.boxKey l' of = MoulinHelped.Adaptive.boxKey l of := by
  obtain ⟨k', e, h1, h2, -⟩ := h of _ (List.getElem?_eq_getElem hl)
  simp only [MoulinHelped.Adaptive.boxKey, e, List.getElem?_eq_getElem hl, Option.elim, h1, h2]
theorem Has.lt {key : KeyInfo} (h : Has (G := G) g l key) : key.keyNo < l.length :=
  let ⟨_, hk, _⟩ := h; (List.getElem?_eq_some_iff.1 hk).1
theorem Has.grown {key : KeyInfo} (h : Has (G := G) g l key) (m : Grown l l') : Has (G := G) g l' key := by
  obtain ⟨k, hk, h1, h2, h3⟩ := h
  obtain ⟨k', e, e1, e2, e3, -⟩ := m _ k hk
  exact ⟨k', e, e1 ▸ h1, e3 ▸ h2, e2 ▸ h3⟩
theorem get_append (k : KeyState) (bl : List (ℕ × (Fin 4 → Attempt))) {b i T} (h : k.tries.get b i = some T) :
    Attempts.get { k.tries with blocks := k.tries.blocks ++ bl } b i = some T := by
  unfold Attempts.get at h ⊢
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [List.lookup_append, hx, Option.some_or, Option.map_some]
theorem Widens.grown {t : Task G} {no : ℕ} (h : Widens t no l l') : Grown l l' := fun of k hk => by
  have hl := (List.getElem?_eq_some_iff.1 hk).1
  cases t with
  | keygen => obtain ⟨k', -, rfl⟩ := h; exact ⟨k, (List.getElem?_append_left hl).trans hk, rfl, rfl, rfl, fun _ _ _ => id⟩
  | reshare => exact ⟨k, h ▸ hk, rfl, rfl, rfl, fun _ _ _ => id⟩
  | batch S key K =>
    obtain ⟨k₀, h₀, bl, -, -, rfl⟩ := h
    by_cases e : key.keyNo = of
    · subst e; obtain rfl := Option.some.inj (h₀.symm.trans hk)
      exact ⟨_, List.getElem?_set_self hl, rfl, rfl, rfl, fun _ _ _ => get_append _ bl⟩
    · exact ⟨k, (List.getElem?_set_ne e).trans hk, rfl, rfl, rfl, fun _ _ _ => id⟩
theorem Hides.grown {γ : Party G → OutputShares} {x} (h : Hides g w s C γ x l) (m : Grown l l')
    (has : ∀ S key, (∃ K, C.t = .batch S key K) ∨ (∃ ρ, C.t = .reshare S key ρ) → key.keyNo < l.length) : Hides g w s C γ x l' := by
  unfold Hides at h ⊢
  rcases ht : C.t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [ht] at h
  · obtain ⟨k', e, -⟩ := m _ _ (List.getElem?_eq_getElem h.lt)
    exact ⟨h.sums, h.om, h.tz, h.more, m.boxKey h.lt ▸ h.store, (List.getElem?_eq_some_iff.1 e).1, m.boxKey h.lt ▸ h.tot,
      fun key x => (h.has key x).grown m, h.guard, m.boxKey h.lt ▸ h.test⟩
  · obtain ⟨σ, π, e, H⟩ := h
    refine ⟨σ, π, e, H.load, m.boxKey (has S key (.inl ⟨K, ht⟩)) ▸ H.whole, fun τ hτ => ?_, H.bare, H.terms, H.calm⟩
    obtain ⟨k, hk, T, hT, H⟩ := H.tries τ hτ
    obtain ⟨k', e, -, e2, -, e4⟩ := m _ k hk
    exact ⟨k', e, T, e4 _ _ _ hT, e2 ▸ H⟩
  · exact ⟨m.boxKey (has S key (.inr ⟨ρ, ht⟩)) ▸ h.test, h.pads, m.boxKey (has S key (.inr ⟨ρ, ht⟩)) ▸ h.rest⟩
theorem task_boxKey (m : Grown l l') {t : Task G}
    (has : ∀ S key, (∃ K, t = .batch S key K) ∨ (∃ ρ, t = .reshare S key ρ) → key.keyNo < l.length) : t.boxKey l' = t.boxKey l := by
  rcases t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  exacts [rfl, m.boxKey (has S key (.inl ⟨K, rfl⟩)), m.boxKey (has S key (.inr ⟨ρ, rfl⟩))]

theorem of_with {n : ℕ} (h : n ≤ w.committed.length) : (w.with I v).of n = w.of n := by
  unfold World.of World.with; rw [List.take_append_of_le_length h]
theorem crowds_with {D : Due G} (h : ds.length = w.committed.length) : (w.with I v).crowds (ds ++ [D]) =
    w.crowds ds ++ [D.crowd w.committed.length (w.of w.committed.length) v] := by
  refine List.ext_getElem? fun n => ?_
  rw [crowds_get]
  rcases lt_trichotomy n ds.length with hn | rfl | hn
  · rw [List.getElem?_append_left hn, List.getElem?_append_left (crowds_length ▸ hn), crowds_get, of_with (h ▸ hn.le), World.with,
      List.getElem?_append_left (h ▸ hn)]
  · rw [List.getElem?_concat_length, ← crowds_length (w := w), List.getElem?_concat_length, crowds_length, h, of_with le_rfl,
      World.with, List.getElem?_concat_length]; rfl
  · rw [List.getElem?_eq_none (l := ds ++ [D]) (by simp; omega),
      List.getElem?_eq_none (l := w.crowds ds ++ _) (by simp [crowds_length]; omega)]; rfl
theorem joined_first {w₀ : World G} (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (go : w₀.Goes tk w)
    (hI : a.transcript.sid = some I) (h : Drew g w s a κ l l' v v') (x0 : γ.extra w.committed.length = 0) : ∃ γ₀,
    Joined g (w.with I v) s (ds ++ [w.due a κ s]) (p ++ [(I, v')]) (γ.set w.committed.length γ₀) l' ∧
      s.less (γ.set w.committed.length γ₀) l' = s.less γ l := by
  obtain ⟨-, wd, γ₀, hid, due⟩ := h
  have m := wd.grown
  have len : ds.length = w.committed.length := go.passed ▸ W.owes.length
  have plen : p.length = w.committed.length := by simpa [go.passed] using congrArg List.length J.rids
  have has (C) (hC : C ∈ w.crowds ds) (S key) (ht : (∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) : key.keyNo < l.length :=
    (J.has_key hG W (crowd_at (crowds_congr go.passed ▸ hC)) ht).lt
  have lt (C) (hC : C ∈ w.crowds ds) : C.no ≠ w.committed.length := by
    have := (List.getElem?_eq_some_iff.1 (crowd_at hC)).1
    rw [crowds_length] at this; omega
  have recs (x) (hx : x ∈ s.stored) := (J.has hG W hx).lt
  replace J := J.goes go
  have tI : I.1 = a.transcript.task := rid_task hI
  refine ⟨γ₀, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [World.with, List.map_append, J.rids, List.map_cons, List.map_nil]
  · intro no D C y hD hC hy j hj hb
    rw [crowds_with len] at hC
    rcases lt_trichotomy no ds.length with hn | rfl | hn
    · rw [List.getElem?_append_left hn] at hD
      rw [List.getElem?_append_left (crowds_length ▸ hn)] at hC
      rw [List.getElem?_append_left (by omega)] at hy
      obtain ⟨D', hD', e, -⟩ := due_of_crowd hC
      obtain rfl := Option.some.inj (hD.symm.trans hD')
      rw [set_ne (by omega), task_boxKey m fun S key ht => has C (List.mem_of_getElem? hC) S key ht]
      exact J.due no D C y hD hC hy j hj hb
    · rw [List.getElem?_concat_length] at hD
      rw [← crowds_length (w := w), List.getElem?_concat_length] at hC
      rw [len, ← plen, List.getElem?_concat_length] at hy
      obtain rfl := Option.some.inj hD; obtain rfl := Option.some.inj hC; obtain rfl := Option.some.inj hy
      rw [len, set_self]; exact due j hj
    · rw [List.getElem?_eq_none (by simp; omega)] at hD; cases hD
  · intro C hC
    rw [crowds_with len] at hC
    rcases List.mem_append.1 hC with hC | hC
    · rw [set_ne (lt C hC)]; exact ((J.hides C hC).grown m (has C hC)).parted fun _ _ _ => id
    · obtain rfl := List.mem_singleton.1 hC
      show Hides _ _ _ _ ((γ.set w.committed.length γ₀) w.committed.length) (γ.extra w.committed.length) _
      rw [set_self, x0]; exact hid.parted fun _ _ _ => id
  · have := J.keys
    rw [World.of, List.take_length] at this ⊢
    rw [World.with, List.countP_append, List.countP_singleton, ← this, tI]
    unfold Widens at wd
    rcases ht : a.transcript.task with _ | _ | _ <;> rw [ht] at wd
    · obtain ⟨k, -, rfl⟩ := wd; simp
    · obtain ⟨k, -, bl, -, -, rfl⟩ := wd; simp
    · simp [wd]
  · intro of k' hk'
    have old (k : KeyState) (hk : l[of]? = some k) (bl) (e : k'.tries = { k.tries with blocks := k.tries.blocks ++ bl })
        (h1 : ∀ b ∈ bl, b.1 < 8 * (w.committed.length + 1)) (h2 : bl.length ≤ if a.transcript.task.cap.1 = 1 then 8 else 0) :
        Counted (w.with I v) s ((w.with I v).crowds (ds ++ [w.due a κ s])) of k' := by
      obtain ⟨⟨b1, b2⟩, sg, O, o1, o2⟩ := J.counted of k hk
      refine ⟨⟨fun b hb => ?_, ?_⟩, by rw [e]; exact sg, O, by rw [e]; exact o1, fun x hx => ?_⟩
      · rw [e] at hb
        rw [World.with, List.length_append, List.length_singleton]
        exact (List.mem_append.1 hb).elim (fun h => by have := b1 b h; omega) (h1 b)
      · rw [e, World.with, List.countP_append, List.countP_singleton, List.length_append, tI]
        by_cases c : a.transcript.task.cap.1 = 1
        · rw [if_pos c] at h2; rw [if_pos (decide_eq_true c)]; omega
        · rw [if_neg c] at h2; omega
      · obtain ⟨⟨T, hT, h1⟩, C, hC, h2⟩ := o2 x hx
        refine ⟨⟨T, e ▸ get_append k bl hT, h1⟩, C, ?_, h2⟩
        rw [crowds_with len]
        exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1).trans hC
    have same (hk : l[of]? = some k') := old k' hk [] (by rw [List.append_nil]) nofun (Nat.zero_le _)
    unfold Widens at wd
    rcases ht : a.transcript.task with _ | ⟨S, key, K⟩ | _ <;> rw [ht] at wd
    · obtain ⟨k, e, rfl⟩ := wd
      by_cases c : of < l.length
      · exact same ((List.getElem?_append_left c).symm.trans hk')
      · have : k' = k := List.mem_singleton.1 (List.mem_of_getElem? ((List.getElem?_append_right (not_lt.1 c)).symm.trans hk'))
        subst this
        exact ⟨⟨by rw [e]; nofun, by rw [e]; exact Nat.zero_le _⟩, by rw [e]; nofun, ∅, by rw [e]; exact le_rfl, nofun⟩
    · obtain ⟨k, hk, bl, b1, b2, rfl⟩ := wd
      by_cases c : key.keyNo = of
      · subst c
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1] at hk'
        exact old k hk bl (Option.some.inj hk' ▸ rfl) (fun b hb => (b2 b hb).2) (by rw [ht]; exact b1)
      · exact same ((List.getElem?_set_ne c).symm.trans hk')
    · exact same (wd ▸ hk')
  · unfold State.less
    congr 1
    · refine List.map_congr_left fun b hb => ?_
      obtain ⟨C, hC, -⟩ := W.tidy.runs b hb
      have := (List.getElem?_eq_some_iff.1 hC).1
      rw [crowds_length] at this
      rw [OnlineRun.less, set_ne (by omega)]; rfl
    · exact List.map_congr_left fun x hx => by rw [m.boxKey (recs x hx)]
theorem Grown.atLevel (m : Grown l l') {key τ n} (h : AtLevel C key τ l n) : AtLevel C key τ l' n := by
  obtain ⟨k, hk, T, hT, h⟩ := h
  obtain ⟨k', e, -, -, -, e4⟩ := m _ k hk
  exact ⟨k', e, T, e4 _ _ _ hT, h⟩
theorem Sided.first {cs : List (Crowd G)} (Y : Sided g s cs γ l) (m : Grown l l') (hG : G.Ok) (ok : C.t.Ok)
    (far : ∀ C' ∈ cs, ∀ d, C'.Under d → ¬ C.Under d) (n : ℕ) (γ₀) : Sided g s (cs ++ [C]) (γ.set n γ₀) l' := by
  refine ⟨⟨Y.extra.1, fun no h => Y.extra.2 no (by simp at h; omega)⟩, fun C' hC S key K ht d u => ?_,
    fun d hd => (Y.known d hd).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩,
    ⟨Y.drawn.1, fun x hx h => by have := Y.drawn.2 x hx h; simp; omega⟩, fun of v hv => ?_⟩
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
  · obtain ⟨h1, h2⟩ := Y.base of v hv
    obtain ⟨k', e, -⟩ := m _ _ (List.getElem?_eq_getElem h1)
    exact ⟨(List.getElem?_eq_some_iff.1 e).1, m.boxKey h1 ▸ h2⟩
end MoulinHelped.Adaptive
