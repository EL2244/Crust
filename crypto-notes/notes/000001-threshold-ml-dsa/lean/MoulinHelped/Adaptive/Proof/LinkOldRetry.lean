import MoulinHelped.Adaptive.Proof.LinkOldFirstBase
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open Moulin.Proof.Box
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Stage)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l : List KeyState} {C : Crowd G} {key : KeyInfo} {σ σ' v : OutputShares} {τ : ℕ} {k : KeyState} {T : Attempt} {of : ℕ}
theorem Joined.retry (W : Well w g s ds) (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C) {S K}
    (ht : C.t = .batch S key K) {π} (H : HidesBatch g s C key σ π (γ.extra C.no) l)
    (all : ∀ j ∈ C.t.parties \ G.corrupt, s.Termed C.no j) (hτ : C.told τ ≠ none) (hk : l[key.keyNo]? = some k)
    (hT : k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T) (hv : OnTry τ v) {x : Moulin.Proof.Box.Stage} (hx : 1 ≤ level x)
    (H' : HidesTry g s C key (σ - γ.extra C.no - v) τ k.s { T with stage := x }) {mus : List Bytes}
    (hm : mus = k.tries.mus ∨ ∃ mu, mus = mu :: k.tries.mus ∧ (∃ y ∈ s.sessions, y.1 = key.keyNo ∧ s.Signed y.2.1 ∧ y.2.2.2 = mu) ∧
      T.stage = .made ∧ s.Opened C τ) :
    let l' := l.set key.keyNo (staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T x mus)
    Joined g w s ds p (γ.set C.no fun j => vanishing key.committee j • (σ - v) + Pi.single .pad (π j)) l' ∧
      HidesBatch g s C key (σ - v) π (γ.extra C.no) l' := by
  intro l'
  have bk (n) : boxKey l' n = boxKey l n := boxKey_set hk _ n
  have τ32 := told_lt W.tidy hC hτ
  have keeps {C' : Crowd G} (hC' : (w.crowds ds)[C'.no]? = some C') {key' : KeyInfo} {τ' k' T'} (h' : C'.told τ' ≠ none)
      (ne : ¬ (C'.no = C.no ∧ τ' = τ)) (hk' : l[key'.keyNo]? = some k') (hT' : k'.tries.get (8 * C'.no + τ' / 4) (.ofNat 4 τ') = some T') :
      ∃ k'' ∈ l'[key'.keyNo]?, k''.s = k'.s ∧ k''.tries.get (8 * C'.no + τ' / 4) (.ofNat 4 τ') = some T' := by
    by_cases c : key.keyNo = key'.keyNo
    · obtain rfl : k = k' := Option.some.inj (hk.symm.trans (c ▸ hk'))
      refine ⟨staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T x mus,
        c ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, rfl, ?_⟩
      rw [staged_get hT, if_neg fun h => ne (place_inj τ32 (told_lt W.tidy hC' h') h.1 h.2), hT']
    · exact ⟨k', (List.getElem?_set_ne c).trans hk', rfl, hT'⟩
  have z (x) (h1 : x ≠ .nonce τ) (h2 : x ≠ .noise τ) : (σ - v) x = σ x := by rw [Pi.sub_apply, hv x h1 h2, sub_zero]
  have z' (x) (h1 : x ≠ .nonce τ) (h2 : x ≠ .noise τ) : (σ - v - γ.extra C.no) x = (σ - γ.extra C.no) x := by
    rw [Pi.sub_apply, z x h1 h2, Pi.sub_apply]
  have HB : HidesBatch g s C key (σ - v) π (γ.extra C.no) l' := by
    refine ⟨by rw [z .key nofun nofun, z .keyMask nofun nofun]; exact H.load, by rw [z .key nofun nofun, bk]; exact H.whole, fun τ' h' => ?_,
      by rw [z .macKeys nofun nofun, z .part nofun nofun]; exact H.bare, fun j hj => .inl (all j hj), H.calm⟩
    by_cases c : τ' = τ
    · subst c
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, _, (staged_get hT ..).trans (if_pos ⟨rfl, rfl⟩), sub_right_comm σ _ v ▸ H'⟩
    · obtain ⟨k', hk', T', hT', H''⟩ := H.tries τ' h'
      obtain ⟨k'', h1, h2, h3⟩ := keeps hC h' (fun h => c h.2) hk' hT'
      exact ⟨k'', h1, T', h3, h2 ▸ H''.congr (z' _ (by simpa using c) nofun) (z' _ nofun nofun) (z' _ nofun nofun) (z' _ nofun (by simpa using c))⟩
  refine ⟨⟨J.rids, fun no D C' y hD hC' hy j hj hb => ?_, fun C' hC' => ?_, List.length_set.trans J.keys, fun of k' hk' => ?_⟩, HB⟩
  · by_cases c : no = C.no
    · subst c
      obtain rfl := Option.some.inj (hC.symm.trans hC')
      obtain ⟨b, h1, h2, h3, -⟩ := all j (by rw [ht] at hj ⊢; simpa [Task.receivers] using hj)
      exact absurd h3 (hb b h1 h2)
    · rw [set_ne c, ← J.due no D C' y hD hC' hy j hj hb]
      congr 3; unfold Task.fullKey; split <;> first | exact fullKey_congr (bk _) | rfl
  · by_cases c : C'.no = C.no
    · obtain rfl := Option.some.inj ((c ▸ crowd_at hC').symm.trans hC)
      unfold Hides; rw [ht, set_self]; exact ⟨_, _, rfl, HB⟩
    · rw [set_ne c]
      have h := J.hides C' hC'
      unfold Hides at h ⊢
      rcases ht' : C'.t with _ | ⟨S', key', K'⟩ | _ <;> rw [ht'] at h
      · exact h.congr (bk _) (List.length_set.symm ▸ h.lt) fun _ x => x.set hk _
      · obtain ⟨σ', π', e', H'⟩ := h
        refine ⟨σ', π', e', H'.load, bk _ ▸ H'.whole, fun τ' h' => ?_, H'.bare, H'.terms, H'.calm⟩
        obtain ⟨k', hk', T', hT', H''⟩ := H'.tries τ' h'
        obtain ⟨k'', h1, h2, h3⟩ := keeps (crowd_at hC') h' (fun h => c h.1) hk' hT'
        exact ⟨k'', h1, T', h3, h2 ▸ H''⟩
      · exact h.congr (bk _)
  · rcases set_cases hk _ hk' with ⟨rfl, rfl⟩ | ⟨-, hk'⟩
    · obtain ⟨⟨b1, b2⟩, sg, O, o1, o2⟩ := J.counted _ k hk
      have up {b i} (h : ∃ T' ∈ k.tries.get b i, 1 ≤ level T'.stage) :
          ∃ T' ∈ (staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T x mus).tries.get b i, 1 ≤ level T'.stage := by
        rw [staged_get hT]; split_ifs
        exacts [⟨_, rfl, hx⟩, h]
      refine (fun (h1 : _ ∧ _) (h2 : _ ∧ _) => Counted.mk h1 h2.1 h2.2) ⟨fun b hb => ?_, (List.length_map _).trans_le b2⟩ ?_
      · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        have := b1 b' hb'
        split_ifs with c
        exacts [c ▸ this, this]
      rcases hm with rfl | ⟨mu, rfl, sg', md, cm⟩
      · exact ⟨sg, O, o1, fun y hy => ⟨up (o2 y hy).1, (o2 y hy).2⟩⟩
      · have no : (C.no, τ) ∉ O := fun hy => by
          obtain ⟨T', h1, h2⟩ := (o2 _ hy).1
          obtain rfl := Option.some.inj (hT.symm.trans h1)
          rw [md] at h2; cases h2
        refine ⟨List.forall_mem_cons.2 ⟨sg', sg⟩, insert (C.no, τ) O, ?_, fun y hy => ?_⟩
        · rw [card_insert_of_notMem no]; exact Nat.succ_le_succ o1
        · rcases mem_insert.1 hy with rfl | hy
          · exact ⟨⟨_, (staged_get hT ..).trans (if_pos ⟨rfl, rfl⟩), hx⟩, C, hC, by rw [ht], cm⟩
          · exact ⟨up (o2 y hy).1, (o2 y hy).2⟩
    · exact J.counted of k' hk'
theorem Joined.room (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C)
    (hb : C.t matches .batch ..) (hk : l[of]? = some k) (hT : k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T)
    (md : T.stage = .made) (cm : s.Opened C τ) : k.tries.mus.length < G.maxAttempts := by
  obtain ⟨O, o1, o2⟩ := (J.counted _ k hk).opens
  have no : (C.no, τ) ∉ O := fun hy => by
    obtain ⟨T', h1, h2⟩ := (o2 _ hy).1
    obtain rfl := Option.some.inj (hT.symm.trans h1)
    rw [md] at h2; cases h2
  have := opened_card hG W (insert (C.no, τ) O) fun y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [⟨C, hC, hb, cm⟩, (o2 y hy).2]
  rw [card_insert_of_notMem no] at this; omega
end MoulinHelped.Adaptive.Link
