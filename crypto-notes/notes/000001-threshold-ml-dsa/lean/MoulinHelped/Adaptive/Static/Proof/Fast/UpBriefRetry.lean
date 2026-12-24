-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefRetry`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkBefore
open Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Stage)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l₁ : List KeyState} {C : Crowd G} {key : KeyInfo} {σ V v : OutputShares} {π : Party G → Vals} {τ : ℕ} {k : KeyState} {T : Attempt}

def more (γ : Gap G) (no : ℕ) (V : OutputShares) : Gap G := { γ with extra := update γ.extra no (γ.extra no + V) }
theorem more_zero (no : ℕ) : more γ no 0 = γ := by simp only [more, add_zero, update_eq_self]
variable (g w s ds p γ l C key σ π) in
def Mid (V : OutputShares) (l₁ : List KeyState) : Prop := Joined g w s ds p (more γ C.no V) l₁ ∧
  HidesBatch g s C key σ π (γ.extra C.no + V) l₁ ∧ Rises (G := G) l l₁
variable (g w s ds p γ l C key σ π) in
def Turns (R : ℕ → ℕ → Prop) (τ : ℕ) (V : OutputShares) (l₁ : List KeyState) (x : OverIdeal OutputShares) : Prop := ∃ v l₂,
  onBox G g x l₁ = PMF.pure (v, l₂) ∧ OnTry τ v ∧ Mid g w s ds p γ l C key σ π (V + v) l₂ ∧ TryMeets C key R τ l₂ ∧
    ∀ R', ∀ τ' < 32, τ' ≠ τ → TryMeets C key R' τ' l₁ → TryMeets C key R' τ' l₂
variable {R R₀ : ℕ → ℕ → Prop} {x : OverIdeal OutputShares}
theorem turns_none (M : Mid g w s ds p γ l C key σ π V l₁) (e : onBox G g x l₁ = PMF.pure (0, l₁)) (h : TryMeets C key R τ l₁) :
    Turns g w s ds p γ l C key σ π R τ V l₁ x := ⟨0, l₁, e, onTry_zero, (add_zero V).symm ▸ M, h, fun _ _ _ _ => id⟩
theorem turns_stage (W : Well w g s ds) (M : Mid g w s ds p γ l C key σ π V l₁) (hC : (w.crowds ds)[C.no]? = some C) {S K}
    (ht : C.t = .batch S key K) (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) (sh : s.Shut C τ 3 fun _ => True)
    (hτ : C.told τ ≠ none) (hk : l₁[key.keyNo]? = some k) (hT : k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T) (hv : OnTry τ v)
    {y : Stage} (hy : 1 ≤ level y) (up : level T.stage ≤ level y)
    (H' : HidesTry g s C key (σ - (γ.extra C.no + V) - v) τ k.s { T with stage := y }) {mus : List Bytes}
    (hm : mus = k.tries.mus ∨ ∃ mu, mus = mu :: k.tries.mus ∧ (∃ y ∈ s.sessions, y.1 = key.keyNo ∧ s.Signed y.2.1 ∧ y.2.2.2 = mu) ∧
      T.stage = .made)
    (e : onBox G g x l₁ = PMF.pure (v, l₁.set key.keyNo (staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T y mus))) (h : R τ (level y)) :
    Turns g w s ds p γ l C key σ π R τ V l₁ x := by
  obtain ⟨J, H, r⟩ := M
  set l' := l₁.set key.keyNo (staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T y mus) with hl'
  have bk (n) : boxKey l' n = boxKey l₁ n := boxKey_set hk _ n
  have hl : l'[key.keyNo]? = some (staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T y mus) := List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1
  have τ32 := told_lt W.tidy hC hτ
  have keeps {C' : Crowd G} (hC' : (w.crowds ds)[C'.no]? = some C') {key' : KeyInfo} {τ' k' T'} (h' : C'.told τ' ≠ none)
      (ne : ¬ (C'.no = C.no ∧ τ' = τ)) (hk' : l₁[key'.keyNo]? = some k') (hT' : k'.tries.get (8 * C'.no + τ' / 4) (.ofNat 4 τ') = some T') :
      ∃ k'' ∈ l'[key'.keyNo]?, k''.s = k'.s ∧ k''.tries.get (8 * C'.no + τ' / 4) (.ofNat 4 τ') = some T' := by
    by_cases c : key.keyNo = key'.keyNo
    · obtain rfl : k = k' := Option.some.inj (hk.symm.trans (c ▸ hk'))
      refine ⟨staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T y mus, c ▸ hl, rfl, ?_⟩
      rw [staged_get hT, if_neg fun h => ne (place_inj τ32 (told_lt W.tidy hC' h') h.1 h.2), hT']
    · exact ⟨k', (List.getElem?_set_ne c).trans hk', rfl, hT'⟩
  have z (x) (h1 : x ≠ .nonce τ) (h2 : x ≠ .noise τ) : (σ - (γ.extra C.no + (V + v))) x = (σ - (γ.extra C.no + V)) x := by
    simp only [Pi.sub_apply, Pi.add_apply, hv x h1 h2, add_zero]
  have HB : HidesBatch g s C key σ π (γ.extra C.no + (V + v)) l' := by
    refine ⟨H.load, by rw [bk]; exact H.whole, fun τ' h' => ?_, H.bare, H.terms, fun y hy => ?_⟩
    · by_cases c : τ' = τ
      · subst c
        exact ⟨_, hl, _, (staged_get hT ..).trans (if_pos ⟨rfl, rfl⟩), by rw [← add_assoc, ← sub_sub]; exact H'⟩
      · obtain ⟨k', hk', T', hT', H''⟩ := H.tries τ' h'
        obtain ⟨k'', h1, h2, h3⟩ := keeps hC h' (fun h => c h.2) hk' hT'
        exact ⟨k'', h1, T', h3, h2 ▸ H''.congr (z _ (by simpa using c) nofun) (z _ nofun nofun) (z _ nofun nofun) (z _ nofun (by simpa using c))⟩
    · by_cases c : y = .nonce τ ∨ y = .noise τ
      · exact ⟨τ, c, sh⟩
      · refine H.calm y ?_
        rwa [← add_assoc, Pi.add_apply, hv y (not_or.1 c).1 (not_or.1 c).2, add_zero] at hy
  refine ⟨v, l', e, hv, ⟨⟨J.rids, fun no D C' y hD hC' hy j hj hb => ?_, fun C' hC' => ?_, List.length_set.trans J.keys,
    fun of k' hk' => ?_⟩, HB, r.trans (rises_staged hk hT up mus)⟩, meets_of hl ((staged_get hT ..).trans (if_pos ⟨rfl, rfl⟩)) h,
    fun R' τ' h32 ne m k' hk' T' hT' => ?_⟩
  · refine Eq.trans ?_ (J.due no D C' y hD hC' hy j hj hb)
    congr 3; unfold Task.boxKey; split <;> first | exact bk _ | rfl
  · by_cases c : C'.no = C.no
    · obtain rfl := Option.some.inj ((c ▸ crowd_at hC').symm.trans hC)
      unfold Hides; rw [ht]; exact ⟨σ, π, eγ, by simpa only [more, update_self] using HB⟩
    · have h := J.hides C' hC'
      simp only [more, update_of_ne c] at h ⊢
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
          ∃ T' ∈ (staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T y mus).tries.get b i, 1 ≤ level T'.stage := by
        rw [staged_get hT]; split_ifs
        exacts [⟨_, rfl, hy⟩, h]
      refine (fun (h1 : _ ∧ _) (h2 : _ ∧ _) => Counted.mk h1 h2.1 h2.2) ⟨fun b hb => ?_, (List.length_map _).trans_le b2⟩ ?_
      · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        have := b1 b' hb'
        split_ifs with c
        exacts [c ▸ this, this]
      rcases hm with rfl | ⟨mu, rfl, sg', md⟩
      · exact ⟨sg, O, o1, fun y hy => ⟨up (o2 y hy).1, (o2 y hy).2⟩⟩
      · have no : (C.no, τ) ∉ O := fun hy => by
          obtain ⟨T', h1, h2⟩ := (o2 _ hy).1
          obtain rfl := Option.some.inj (hT.symm.trans h1)
          rw [md] at h2; cases h2
        refine ⟨List.forall_mem_cons.2 ⟨sg', sg⟩, insert (C.no, τ) O, ?_, fun z hz => ?_⟩
        · rw [card_insert_of_notMem no]; exact Nat.succ_le_succ o1
        · rcases mem_insert.1 hz with rfl | hz
          · exact ⟨⟨_, (staged_get hT ..).trans (if_pos ⟨rfl, rfl⟩), hy⟩, C, hC, by rw [ht], .inr sh⟩
          · exact ⟨up (o2 z hz).1, (o2 z hz).2⟩
    · exact J.counted of k' hk'
  · obtain rfl := Option.some.inj (hl.symm.trans hk')
    rw [Option.mem_def, staged_get hT, if_neg fun c => ne (place_inj τ32 h32 c.1 c.2).2] at hT'
    exact m k hk T' hT'
theorem loop (M : Mid g w s ds p γ l C key σ π 0 l) (f : ℕ → OverIdeal OutputShares) (pre : ∀ τ < 32, TryMeets C key R₀ τ l)
    (h : ∀ τ < 32, ∀ V l₁, Mid g w s ds p γ l C key σ π V l₁ → V (.nonce τ) = 0 → TryMeets C key R₀ τ l₁ →
      Turns g w s ds p γ l C key σ π R τ V l₁ (f τ)) :
    ∃ V l', onBox G g ((∑ τ, · τ) <$> each 32 fun τ : Fin 32 => f τ) l = PMF.pure (V, l') ∧ Mid g w s ds p γ l C key σ π V l' ∧
      ∀ τ < 32, TryMeets C key R τ l' := by
  obtain ⟨v, l', e, M', m, -⟩ := onBox_loop (G := G) (g := g) 32 (fun τ : Fin 32 => f τ) (fun n V l₁ =>
    Mid g w s ds p γ l C key σ π V l₁ ∧ (∀ τ < n, τ < 32 → TryMeets C key R τ l₁) ∧
      ∀ τ, n ≤ τ → V (.nonce τ) = 0 ∧ (τ < 32 → TryMeets C key R₀ τ l₁)) 0 l
    ⟨M, nofun, fun τ _ => ⟨rfl, pre τ⟩⟩ fun i V l₁ ⟨M, m, z⟩ => by
      obtain ⟨v, l₂, e, hv, M', m', keep⟩ := h i i.2 V l₁ M (z i le_rfl).1 ((z i le_rfl).2 i.2)
      refine ⟨v, l₂, e, M', fun τ h1 h2 => ?_, fun τ h1 => ⟨?_, fun h2 => keep _ τ h2 (by omega) ((z τ (by omega)).2 h2)⟩⟩
      · by_cases c : τ = i
        exacts [c ▸ m', keep _ τ h2 c (m τ (by omega) h2)]
      · rw [Pi.add_apply, (z τ (by omega)).1, hv (.nonce τ) (fun c => by have := Output.nonce.inj c; omega) nofun, add_zero]
  exact ⟨_, l', by rw [onBox_map, e, PMF.pure_map], zero_add (∑ τ, v τ) ▸ M', fun τ h => m τ h h⟩

theorem next3_other {of b : ℕ} {i : Fin 4} {pk T₀} (hk : l[of]? = some k) (hl : k.live = some (pk, T₀)) (hT : k.tries.get b i = some T)
    {mu v q c y} (h : T.stage = .gated mu v q c y) (ne : q.map (·.c) ≠ some c) :
    onBox G g (under of (.use (.release b i))) l = PMF.pure (none, l) := by
  obtain ⟨x, gn, gr, a, e, y', st⟩ := T
  obtain rfl : st = _ := h
  rw [onBox_use hk hl]
  cases q with
  | none => simp only [IdealSigner.use, hT, Up.fixed_pure, PMF.pure_map]; rfl
  | some q => simp only [IdealSigner.use, hT, Up.fixed_pure, PMF.pure_map, if_neg fun e : q.c = c => ne (congrArg some e)]; rfl
theorem to_done {x : Pair} {c : Chal} (H : HidesTry g s C key σ τ x T) {mu v q y gv} (h : T.stage = .gated mu v q c y) {r : Row}
    (hk : σ .key = keyAndGram r x) (cm : s.Shut C τ 5 fun d => C.c' g d key τ = some c ∧ gvOf (C.live' g d key) (C.rep d 5).sum τ = some gv) :
    HidesTry g s C key (σ - if Accepts C.t.row y T.gr then addZ C.t.row τ gv (modq (T.y.1 + scale c x.1)) else 0) τ x
      { T with stage := .done } := by
  have l3 : level T.stage < 3 := by rw [h]; exact (by decide : 2 < 3)
  obtain ⟨hy, -⟩ := H.gated _ _ _ _ _ h
  refine ⟨H.gvTrue, H.hotTrue, fun h => absurd h (lt_irrefl 3), fun h => absurd h (lt_irrefl 3), fun h => absurd h (by decide : ¬ 3 < 2),
    nofun, nofun, fun _ => .inr ?_, H.sent_le l3.le⟩
  obtain ⟨d, h1, h2, h3, h4, h5, h6⟩ := cm
  refine ⟨d, h1, h2, h3, h4, c, h5, ?_⟩
  dsimp only
  rw [← hy, h6]
  have hot : ∑ j ∈ range 120 with Admitted C.t.row y j, (σ (.noise τ) (1 + j)).1 = if Accepts C.t.row y T.gr then 1 else 0 := by
    rw [← sum_hot]; exact sum_congr rfl fun j _ => (H.low l3).2 j
  by_cases a : Accepts C.t.row y T.gr
  · rw [if_pos a] at hot ⊢
    generalize hz : modq (T.y.1 + scale c x.1) = z
    have n0 : addZ C.t.row τ gv z (.nonce τ) = ofQ (nth z) := by
      rw [addZ, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne coin_ne_nx.symm, add_zero]
    refine ⟨fun e => ?_, fun _ => funext fun k => ?_⟩
    · obtain rfl := Option.some.inj e
      set i := (List.range 120).findIdx (Admitted C.t.row gv ·) with hi
      have c0 : addZ C.t.row τ gv z (.noise τ) = ofP (Pi.single (1 + i) 1) := by
        rw [addZ, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne coin_ne_nx, zero_add]
      have lt : i < (List.range 120).length :=
        List.findIdx_lt_length_of_exists ⟨_, List.mem_range.2 (cell_lt T.gr), decide_eq_true a⟩
      have ad : Admitted C.t.row gv i := by
        have := List.findIdx_getElem (w := lt)
        rwa [List.getElem_range, decide_eq_true_eq] at this
      simp only [Pi.sub_apply, c0, Prod.fst_sub, sum_sub_distrib, hot, ofP, Pi.single_apply, add_right_inj]
      rw [sum_ite_eq', if_pos (mem_filter.2 ⟨mem_range.2 (by simpa using lt), ad⟩), sub_self]
    · have k0 : (σ - addZ C.t.row τ gv z) .key = keyAndGram r x := by rw [Pi.sub_apply, onTry_addZ _ _ _ .key nofun nofun, sub_zero, hk]
      show ((σ - _) (.nonce τ) k).2 + scale c (fun k => ((σ - _) .key k).2) k = 0
      rw [k0, funext (plain_q r x), ← modq_scale, Pi.sub_apply, n0]
      show (σ (.nonce τ) k).2 - nth z k + _ = 0
      rw [(H.low l3).1 k, nth_fin, ← hz]
      simp only [modq, Pi.add_apply, Int.cast_add]; ring
  · rw [if_neg a] at hot ⊢
    rw [sub_zero]; exact ⟨fun _ => hot, fun h => absurd h a⟩
end MoulinHelped.Adaptive.UpBrief
