-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkRetry`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyFacts
import MoulinHelped.Adaptive.Static.Proof.Simulation.Box
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkBase
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Stage)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l : List KeyState} {C : Crowd G} {key : KeyInfo} {σ σ' v : OutputShares} {τ : ℕ} {k : KeyState} {T : Attempt} {of : ℕ}

def OnTry (τ : ℕ) (v : OutputShares) : Prop := ∀ x, x ≠ .nonce τ → x ≠ .noise τ → v x = 0
theorem gvPoint_same {t : Task G} {e : ℕ → Moulin.Fp} {c} (h1 : σ' (.nonce τ) = σ (.nonce τ)) (h2 : σ' (.cross τ) = σ (.cross τ))
    (h3 : σ' .key = σ .key) (h4 : σ' (.noise τ) = σ (.noise τ)) : testShare t e c τ σ' = testShare t e c τ σ := by
  simp only [testShare, h1, h2, h3, h4]
theorem HidesTry.congr {x : Pair} (H : HidesTry g s C key σ τ x T) (h1 : σ' (.nonce τ) = σ (.nonce τ)) (h2 : σ' (.cross τ) = σ (.cross τ))
    (h3 : σ' .key = σ .key) (h4 : σ' (.noise τ) = σ (.noise τ)) : HidesTry g s C key σ' τ x T := by
  have e (c) : testShare C.t (C.pool g key).maskedKey c τ σ' = testShare C.t (C.pool g key).maskedKey c τ σ := gvPoint_same h1 h2 h3 h4
  refine ⟨H.gvTrue, H.hotTrue, by rw [h1, h4]; exact H.low, by rw [h1]; exact H.image, fun h c => (e c).trans (H.gv h c), H.opened,
    fun _ _ _ c _ h => by rw [e c]; exact H.gated _ _ _ c _ h, fun h => ?_, H.sent⟩
  have z (c : Shared.Gauss.Chal) : signZ (fun _ => some c) σ' τ = signZ (fun _ => some c) σ τ := by unfold signZ; rw [h1, h3]
  rcases H.done h with ⟨j, d, a, b, c, c', h5, h6, h7, h8⟩ | ⟨d, a, b, c, c₁, c', h5, h7, h8⟩
  · exact .inl ⟨j, d, a, b, c, c', h5, (e c').trans h6, by rw [h4]; exact h7, fun x => (z c').trans (h8 x)⟩
  · exact .inr ⟨d, a, b, c, c₁, c', h5, by rw [h4]; exact h7, fun x => (z c').trans (h8 x)⟩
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

def State.Opened (s : State G) (C : Crowd G) (τ : ℕ) : Prop := (s.Came C τ 4 fun _ => True) ∨ s.Shut C τ 3 fun _ => True
theorem Joined.retry (W : Well w g s ds) (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C) {S K}
    (ht : C.t = .batch S key K) {π} (H : HidesBatch g s C key σ π (γ.extra C.no) l)
    (all : ∀ j ∈ C.t.parties \ G.corrupt, s.Termed C.no j) (hτ : C.told τ ≠ none) (hk : l[key.keyNo]? = some k)
    (hT : k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T) (hv : OnTry τ v) {x : Stage} (hx : 1 ≤ level x)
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
      congr 3; unfold Task.boxKey; split <;> first | exact bk _ | rfl
  · by_cases c : C'.no = C.no
    · obtain rfl := Option.some.inj ((c ▸ crowd_at hC').symm.trans hC)
      unfold Hides; rw [ht, set_self]; exact ⟨_, _, rfl, HB⟩
    · rw [set_ne c]
      have h := J.hides C' hC'
      unfold Hides at h ⊢
      rcases ht' : C'.t with _ | ⟨S', key', K'⟩ | _ <;> rw [ht'] at h
      · exact ⟨h.sums, h.om, h.tz, h.more, bk _ ▸ h.store, List.length_set.symm ▸ h.lt, bk _ ▸ h.tot, fun key x => (h.has key x).set hk _,
          h.guard, bk _ ▸ h.test⟩
      · obtain ⟨σ', π', e', H'⟩ := h
        refine ⟨σ', π', e', H'.load, bk _ ▸ H'.whole, fun τ' h' => ?_, H'.bare, H'.terms, H'.calm⟩
        obtain ⟨k', hk', T', hT', H''⟩ := H'.tries τ' h'
        obtain ⟨k'', h1, h2, h3⟩ := keeps (crowd_at hC') h' (fun h => c h.1) hk' hT'
        exact ⟨k'', h1, T', h3, h2 ▸ H''⟩
      · exact ⟨bk _ ▸ h.test, h.pads, bk _ ▸ h.rest⟩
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
theorem opened_card (hG : G.Ok) (W : Well w g s ds) (O : Finset (ℕ × ℕ))
    (h : ∀ y ∈ O, ∃ C ∈ (w.crowds ds)[y.1]?, C.t matches .batch .. ∧ s.Opened C y.2) : #O ≤ G.maxAttempts :=
  W.tidy.spent_card W.shorts hG O fun y hy => by
    obtain ⟨C, hC, hb, ⟨j, d, h1, h2, h3, -⟩ | ⟨d, h1, h2, -, h3, -⟩⟩ := h y hy
    exacts [⟨C, hC, hb, d, h3, .inl ⟨j, h1, h2.ge⟩⟩, ⟨C, hC, hb, d, h3, .inr ⟨h1, h1.t ▸ h2⟩⟩]
theorem not_shut (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) {S K} (hb : C.t = .batch S key K) {i d}
    (re : s.Reached C i d) (h4 : 4 ≤ C.at d) (hτ : τ ∈ C.ts d) (n P) : ¬ s.Shut C τ n P := fun ⟨_, u, dn, _, h, _⟩ =>
  let ⟨j, hj⟩ := (keepers_card hG (W.tidy.ok hC) hb).2.2.2
  W.tidy.short_long hC W.shorts (dn j (u.t ▸ hj)) u re h4 h hτ
theorem HidesBatch.long {π x} (H : HidesBatch g s C key σ π x l) (ns : ∀ n P, ¬ s.Shut C τ n P) :
    x (.nonce τ) = 0 ∧ x (.cross τ) = 0 ∧ x .key = 0 ∧ x (.noise τ) = 0 := by
  refine ⟨by_contra fun h => ?_, by_contra fun h => ?_, by_contra fun h => ?_, by_contra fun h => ?_⟩ <;>
    obtain ⟨τ', e | e, c⟩ := H.calm _ h <;> cases e <;> exact ns _ _ c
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
theorem rises_staged (hk : l[of]? = some k) {b : ℕ} {i : Fin 4} (hT : k.tries.get b i = some T) {x : Stage} (h : level T.stage ≤ level x)
    (mus) : Rises (G := G) l (l.set of (staged k b i T x mus)) := by
  refine ⟨List.length_set, boxKey_set hk _, fun C key τ n ⟨k', hk', T', hT', hn⟩ => ?_⟩
  by_cases e : of = key.keyNo
  · subst e
    obtain rfl := Option.some.inj (hk.symm.trans hk')
    refine ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1, ?_⟩
    simp only [Option.mem_def, staged_get hT]
    split_ifs with c
    · obtain rfl : T = T' := Option.some.inj (hT.symm.trans (c.1 ▸ c.2 ▸ hT'))
      exact ⟨_, rfl, hn.trans h⟩
    · exact ⟨T', hT', hn⟩
  · exact ⟨k', (List.getElem?_set_ne e).trans hk', T', hT', hn⟩
theorem Rises.trans {l' l'' : List KeyState} (h : Rises (G := G) l l') (h' : Rises (G := G) l' l'') : Rises (G := G) l l'' :=
  ⟨h'.1.trans h.1, fun n => (h'.2.1 n).trans (h.2.1 n), fun C key τ n x => h'.2.2 C key τ n (h.2.2 C key τ n x)⟩
end MoulinHelped.Adaptive
