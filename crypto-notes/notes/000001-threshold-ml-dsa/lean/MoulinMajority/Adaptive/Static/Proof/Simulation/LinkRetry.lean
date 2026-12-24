-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.LinkRetry`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.Box
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkBase
open Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Stage)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l : List KeyState} {C : Crowd G} {key : KeyInfo} {σ σ' v : OutputShares} {τ : ℕ} {k : KeyState} {T : Attempt} {of : ℕ}

def OnTry (τ : ℕ) (v : OutputShares) : Prop := ∀ x, x ≠ .nonce τ → x ≠ .noise τ → v x = 0
theorem gvPoint_congr {t : Task G} {e : ℕ → Moulin.Fp} {c} (h1 : σ' (.nonce τ) = σ (.nonce τ)) (h2 : σ' (.cross τ) = σ (.cross τ))
    (h3 : σ' .key = σ .key) (h4 : σ' (.noise τ) = σ (.noise τ)) : testShare t e c τ σ' = testShare t e c τ σ := by
  simp only [testShare, h1, h2, h3, h4]
theorem HidesTry.congr {x : Pair} (H : HidesTry g s C key σ τ x T) (h1 : σ' (.nonce τ) = σ (.nonce τ)) (h2 : σ' (.cross τ) = σ (.cross τ))
    (h3 : σ' .key = σ .key) (h4 : σ' (.noise τ) = σ (.noise τ)) : HidesTry g s C key σ' τ x T := by
  have e (c) : testShare C.t (C.pool g key).maskedKey c τ σ' = testShare C.t (C.pool g key).maskedKey c τ σ := gvPoint_congr h1 h2 h3 h4
  refine ⟨H.gvTrue, H.hotTrue, by rw [h1, h4]; exact H.low, by rw [h1]; exact H.image, fun h c => (e c).trans (H.gv h c), H.opened,
    fun _ _ _ c _ h => by rw [e c]; exact H.gated _ _ _ c _ h, fun h => ?_, H.sent⟩
  obtain ⟨j, d, a, b, c, c', h5, h6, h7, h8⟩ := H.done h
  exact ⟨j, d, a, b, c, c', h5, (e c').trans h6, by rw [h4]; exact h7, fun x => by have := h8 x; unfold signZ at this ⊢; rwa [h1, h3]⟩
theorem boxKey_set (hk : l[of]? = some k) (t : Attempts) (n : ℕ) : boxKey (l.set of { k with tries := t }) n = boxKey l n := by
  unfold boxKey
  by_cases e : of = n
  · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, hk]; rfl
  · rw [List.getElem?_set_ne e]
theorem set_cases (hk : l[of]? = some k) (k₁ : KeyState) {n : ℕ} {k' : KeyState} (h : (l.set of k₁)[n]? = some k') :
    n = of ∧ k' = k₁ ∨ n ≠ of ∧ l[n]? = some k' := by
  by_cases e : of = n
  · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr ⟨Ne.symm e, (List.getElem?_set_ne e).symm.trans h⟩
theorem Has.set {key : KeyInfo} (h : Has (G := G) g l key) (hk : l[of]? = some k) (t : Attempts) :
    Has (G := G) g (l.set of { k with tries := t }) key := by
  obtain ⟨k', hk', h⟩ := h
  by_cases e : of = key.keyNo
  · subst e; obtain rfl := Option.some.inj (hk.symm.trans hk')
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, h⟩
  · exact ⟨k', (List.getElem?_set_ne e).trans hk', h⟩
theorem staged_get {b b' : ℕ} {i i' : Fin 4} (hT : k.tries.get b i = some T) (x : Stage) (mus) :
    (staged k b i T x mus).tries.get b' i' = if b' = b ∧ i' = i then some { T with stage := x } else k.tries.get b' i' := by
  have := tries_get_put k.tries b b' i i' { T with stage := x }
  rw [hT] at this; exact this
theorem place_inj {n n' a a' : ℕ} (ha : a < 32) (ha' : a' < 32) (h : 8 * n' + a' / 4 = 8 * n + a / 4)
    (h' : Fin.ofNat 4 a' = Fin.ofNat 4 a) : n' = n ∧ a' = a := by
  have := congrArg Fin.val h'; simp only [Fin.val_ofNat] at this; omega
theorem told_lt (Y : s.Tidy g (w.crowds ds)) {n : ℕ} (hC : (w.crowds ds)[n]? = some C) (h : C.told τ ≠ none) : τ < 32 := by
  obtain ⟨-, ok, -, -, lt⟩ := Y.crowds.2 n C hC
  have := lt τ (Option.isSome_iff_ne_none.2 h)
  have h32 : C.t.attempts ≤ 32 := by
    have := ok.2.2.2
    rcases ht : C.t with _ | _ | _ <;> rw [ht] at this
    exacts [Nat.zero_le _, this.2.1, Nat.zero_le _]
  omega

theorem Joined.retry (W : Well w g s ds) (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C) {S K}
    (ht : C.t = .batch S key K) (e : γ C.no = fun j => vanishing key.committee j • σ) (H : HidesBatch g s C key σ l)
    (all : ∀ j ∈ C.t.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no) (hτ : C.told τ ≠ none) (hk : l[key.keyNo]? = some k)
    (hT : k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T) (hv : OnTry τ v) {x : Stage} (hx : 1 ≤ level x)
    (H' : HidesTry g s C key (σ - v) τ k.s { T with stage := x }) {mus : List Bytes}
    (hm : mus = k.tries.mus ∨ ∃ mu, mus = mu :: k.tries.mus ∧ (∃ y ∈ s.sessions, y.1 = key.keyNo ∧ s.Signed y.2.1 ∧ y.2.2.2 = mu) ∧
      T.stage = .made ∧ s.Came C τ 4 fun _ => True) :
    let l' := l.set key.keyNo (staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T x mus)
    Joined g w s ds p (update γ C.no fun j => vanishing key.committee j • (σ - v)) l' ∧ HidesBatch g s C key (σ - v) l' := by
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
  have HB : HidesBatch g s C key (σ - v) l' := by
    refine ⟨by rw [z .key nofun nofun, z .keyMask nofun nofun]; exact H.load, by rw [z .key nofun nofun, bk]; exact H.whole, fun τ' h' => ?_⟩
    by_cases c : τ' = τ
    · subst c
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, _, (staged_get hT ..).trans (if_pos ⟨rfl, rfl⟩), H'⟩
    · obtain ⟨k', hk', T', hT', H''⟩ := H.tries τ' h'
      obtain ⟨k'', h1, h2, h3⟩ := keeps hC h' (fun h => c h.2) hk' hT'
      exact ⟨k'', h1, T', h3, h2 ▸ H''.congr (z _ (by simpa using c) nofun) (z _ nofun nofun) (z _ nofun nofun) (z _ nofun (by simpa using c))⟩
  refine ⟨⟨J.rids, fun no D C' y hD hC' hy j hj hb => ?_, fun C' hC' => ?_, List.length_set.trans J.keys, fun of k' hk' => ?_⟩, HB⟩
  · by_cases c : no = C.no
    · subst c
      obtain rfl := Option.some.inj (hC.symm.trans hC')
      obtain ⟨b, h1, h2, h3⟩ := all j (by rw [ht] at hj ⊢; simpa [Task.receivers] using hj)
      exact absurd h3 (hb b h1 h2)
    · rw [update_of_ne c, ← J.due no D C' y hD hC' hy j hj hb]
      congr 3; unfold Task.boxKey; split <;> first | exact bk _ | rfl
  · by_cases c : C'.no = C.no
    · obtain rfl := Option.some.inj ((c ▸ crowd_at hC').symm.trans hC)
      unfold Hides; rw [ht, update_self]; exact ⟨_, rfl, HB⟩
    · rw [update_of_ne c]
      have h := J.hides C' hC'
      unfold Hides at h ⊢
      rcases ht' : C'.t with _ | ⟨S', key', K'⟩ | _ <;> rw [ht'] at h
      · exact ⟨h.sums, h.om, h.tz, h.more, bk _ ▸ h.store, List.length_set.symm ▸ h.lt, bk _ ▸ h.tot, fun key x => (h.has key x).set hk _⟩
      · obtain ⟨σ', e', H'⟩ := h
        refine ⟨σ', e', H'.load, bk _ ▸ H'.whole, fun τ' h' => ?_⟩
        obtain ⟨k', hk', T', hT', H''⟩ := H'.tries τ' h'
        obtain ⟨k'', h1, h2, h3⟩ := keeps (crowd_at hC') h' (fun h => c h.1) hk' hT'
        exact ⟨k'', h1, T', h3, h2 ▸ H''⟩
      · exact ⟨h.coin, bk _ ▸ h.rest⟩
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
    (md : T.stage = .made) (cm : s.Came C τ 4 fun _ => True) : k.tries.mus.length < G.maxAttempts := by
  obtain ⟨O, o1, o2⟩ := (J.counted _ k hk).opens
  have no : (C.no, τ) ∉ O := fun hy => by
    obtain ⟨T', h1, h2⟩ := (o2 _ hy).1
    obtain rfl := Option.some.inj (hT.symm.trans h1)
    rw [md] at h2; cases h2
  have := W.tidy.spent_card hG (insert (C.no, τ) O) fun y hy => by
    rcases mem_insert.1 hy with rfl | hy
    · obtain ⟨j, d, h1, h2, h3, -⟩ := cm; exact ⟨C, hC, hb, j, d, h1, h2, h3⟩
    · obtain ⟨C', h0, h, j, d, h1, h2, h3, -⟩ := (o2 y hy).2; exact ⟨C', h0, h, j, d, h1, h2, h3⟩
  rw [card_insert_of_notMem no] at this; omega
end MoulinMajority.Adaptive
