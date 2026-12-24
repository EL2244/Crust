import MoulinMajority.Adaptive.Proof.SplitDefs
import MoulinMajority.Adaptive.Proof.SaneBase
/-! # With no root no key is split -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt curve_at_zero curve_add_const map_curve')
open scoped ENNReal
variable {G : Setup} {l : Ledger G} {F : Finset (Party G)} {s : State G} {D : ℕ → Finset (Party G)} {I : SessionId G} {d d' : Transcript G}

theorem task_of_sid (h : d.sid = some I) : d.task = I.1 := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl
theorem low_subset (K : Finset (Party G)) (f : ℕ) : low K f ⊆ K := fun _ h => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem card_low {K : Finset (Party G)} {f : ℕ} (h : f + 1 ≤ #K) : #(low K f) = f + 1 := by
  rw [low, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist ..)), List.length_take, length_sort]
  omega
theorem fit_points (hG : G.Fit) (ρ : ℕ) : Set.InjOn G.point (G.members ρ : Set (Party G)) ∧ ∀ j, G.point j ≤ 128 :=
  let _ := Bad.of (G := G) ∅; ⟨point_injOn hG ρ, fun j => (point_le hG j).2⟩
theorem through_low {V : Type} [AddCommGroup V] [Module Twin V] (hG : G.Fit) {K : Finset (Party G)} {ρ f : ℕ} (sub : K ⊆ G.members ρ)
    (card : f + 1 ≤ #K) {v : Party G → V} {c : ℕ → V} (h : ∀ j ∈ K, v j = curve f c (G.point j)) : through G.point (low K f) v 0 = c 0 := by
  let _ := Bad.of (G := G) ∅
  rw [← curve_at_zero f c, ← through_curve ((fit_points hG ρ).1.mono fun _ h => sub (low_subset _ _ h)) (fun j _ => (fit_points hG ρ).2 j)
    (card_low card).ge c 0]
  exact sum_congr rfl fun j hj => congrArg _ (h j (low_subset _ _ hj))
theorem honest_card (hG : G.Fit) (hF : G.Bears F) {t : Task G} (ht : t.Ok) : t.f + 1 ≤ #(t.parties \ F) := by
  let _ := Bad.of F
  have := Hand.honest_old (hG.ok hF) ht
  rwa [corrupt_of] at this
theorem Told.same (T : Told l F s) {h : Party G} (t : s.Tagged h d) (t' : s.Tagged h d') (e : d.sid = some I) (e' : d'.sid = some I)
    (plain : ¬ I.1 matches .batch ..) (n : d'.past.length = d.past.length) : d' = d := by
  obtain ⟨τ, hτ, rfl, rfl⟩ := t
  obtain ⟨τ', hτ', p, rfl⟩ := t'
  exact (T.tags τ hτ (by rw [task_of_sid e]; exact plain)).2 τ' hτ' p (e'.trans e.symm) n
theorem key_curve (f : ℕ) (c : ℕ → OutputShares) (r : Vals) : ∃ c' : ℕ → Vals, c' 0 = keyStored r (c 0) ∧ ∀ (o : OutputShares) (e : ℕ),
    (∀ x ≠ .pad, o x = curve f (c · x) e) → keyStored r o = curve f c' e := by
  let _ := Bad.of (G := (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => .c32⟩ : Setup)) ∅
  let L : Vals × Vals →ₗ[Twin] Vals := cutL (2944, 1280) ∘ₗ
    { toFun := fun p k => ((p.1 k).1, (p.2 k).2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have split (o : OutputShares) : keyStored r o = L (o .key, o .tieMask) + keyStored r 0 := by
    funext k
    refine Prod.ext ?_ ?_
    · show (if k < 2944 then _ else _) = (if k < 2944 then _ else _) + (if k < 2944 then _ else _ : Moulin.Fp)
      split_ifs <;> simp
    · show (if k < 1280 then _ else _) = (if k < 1280 then _ else _) + (if k < 1280 then _ else _ : Fq)
      split_ifs <;> simp [add_assoc]
  refine ⟨fun k => L (c k .key, c k .tieMask) + if k = 0 then keyStored r 0 else 0, (split (c 0)).symm, fun o e h => ?_⟩
  rw [curve_add_const, ← map_curve', split, h .key nofun, h .tieMask nofun]
  congr 2
  simp only [curve, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, and_self]
theorem row_through (n : ℕ × ℕ) (r : KP × ResharingField.Kq) (K : Finset (Party G)) (a b : Party G → Vals) :
    ResharingField.fitSum n r (cat n (through G.point K a 0) (through G.point K b 0)) =
      through G.point K (fun j => ResharingField.fitSum n r (cat n (a j) (b j))) 0 := by
  let _ := Bad.of (G := G) ∅
  have pair : (through G.point K a 0, through G.point K b 0) = through G.point K (fun j => (a j, b j)) 0 := by
    simp only [through, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, and_self]
  have lin {V : Type} [AddCommGroup V] [Module Twin V] (L : V →ₗ[Twin] Vals) (v : Party G → V) :
      L (through G.point K v 0) = through G.point K (fun j => L (v j)) 0 := by
    simp only [through, map_sum, map_smul]
  have e : cat n (through G.point K a 0) (through G.point K b 0) = through G.point K (fun j => cat n (a j) (b j)) 0 := by
    have := lin (catL n) fun j => (a j, b j)
    rw [← pair] at this
    exact this
  rw [e, ← ResharingField.fitSumL_apply, lin]
  simp only [ResharingField.fitSumL_apply]
theorem of_lt {n n' ρ : ℕ} (h : l.cm[n]? = some I) (m : I.1 = .keygen ρ) (lt : n < n') : l.of n < l.of n' := by
  have : l.of (n + 1) = l.of n + 1 := by
    rw [Ledger.of, List.take_add_one, h, List.countP_append]; simp [Ledger.of, m]
  have le : l.of (n + 1) ≤ l.of n' := (List.take_prefix_take_left lt).sublist.countP_le
  omega

/-- The value that the key generation of key number of has fixed. -/
def Source (l : Ledger G) (F : Finset (Party G)) (s : State G) (of : ℕ) (v : Vals) : Prop := ∃ (n : ℕ) (I : SessionId G) (ρ : ℕ)
  (d : Transcript G) (c : ℕ → OutputShares), l.cm[n]? = some I ∧ I.1 = .keygen ρ ∧ of = l.of n ∧ d.sid = some I ∧ d.past.length = l.L I + 1 ∧
    (∀ h ∈ I.1.parties \ F, s.Tagged h d) ∧ (∀ j ∈ I.1.parties \ F, ∀ x ≠ .pad, l.E I j x = curve I.1.f (c · x) (G.point j)) ∧
    v = keyStored (d.reply (l.L I + 1)).sum (c 0)
/-- The shares of parties outside F under the key lie on a polynomial through v. -/
def On (F : Finset (Party G)) (s : State G) (key : KeyInfo) (v : Vals) : Prop := ∃ c : ℕ → Vals, c 0 = v ∧
  ∀ j ∈ G.members key.committee \ F, ∀ y, (j, key, y) ∈ s.stored → y = curve (G.f key.committee) c (G.point j)
variable (hG : G.Fit) (hF : G.Bears F) (T : Told l F s)
include hG hF T
theorem Source.unique {of : ℕ} {v v' : Vals} (h : Source l F s of v) (h' : Source l F s of v') : v = v' := by
  obtain ⟨n, I, ρ, d, c, hI, m, o, sid, len, tag, lie, rfl⟩ := h
  obtain ⟨n', I', ρ', d', c', hI', m', o', sid', len', tag', lie', rfl⟩ := h'
  obtain rfl : n = n' := by
    rcases lt_trichotomy n n' with x | x | x
    exacts [absurd (o.symm.trans o') (of_lt hI m x).ne, x, absurd (o.symm.trans o') (of_lt hI' m' x).ne']
  obtain rfl := Option.some.inj (hI.symm.trans hI')
  have ok := (T.sessions.2 n I hI).1
  have card := honest_card hG hF ok
  obtain ⟨h, hh⟩ := card_pos.1 (Nat.zero_lt_of_lt card)
  obtain rfl := T.same (tag h hh) (tag' h hh) sid sid' (by simp [m]) (len'.trans len.symm)
  have same (x : Output) (hx : x ≠ .pad) : c 0 x = c' 0 x :=
    (through_low hG (sdiff_subset.trans ok.1) card fun j hj => lie j hj x hx).symm.trans
      (through_low hG (sdiff_subset.trans ok.1) card fun j hj => lie' j hj x hx)
  simp only [keyStored, same .key nofun, same .tieMask nofun]
theorem made_on (fits : l.Fits F) {x} (h : Made l F s x) : ∃ v, Source l F s x.2.1.keyNo v ∧ On F s x.2.1 v := by
  obtain ⟨I, ρ, d, hI, m, o, com, -, sid, len, tag, -⟩ := h
  obtain ⟨c, lie⟩ := fits I (List.mem_of_getElem? hI) (by simp [m])
  obtain ⟨c', c0, hc⟩ := key_curve I.1.f c (d.reply (l.L I + 1)).sum
  obtain ⟨h, hh⟩ := card_pos.1 (Nat.zero_lt_of_lt (honest_card hG hF (T.sessions.2 _ I hI).1))
  refine ⟨_, ⟨_, I, ρ, d, c, hI, m, o, sid, len, tag, lie, rfl⟩, c', c0, fun j hj y hy => ?_⟩
  rcases T.stored _ hy (mem_sdiff.1 hj).2 with ⟨I', ρ', d', hI', -, -, -, seat, sid', len', tag', e⟩ | ⟨I', _, _, _, _, hI', m', -⟩
  · obtain rfl := Option.some.inj (hI.symm.trans hI')
    obtain rfl := T.same (tag h hh) (tag' h hh) sid sid' (by simp [m]) (len'.trans len.symm)
    rw [show G.f x.2.1.committee = I.1.f by rw [com, m]; rfl]
    exact e.trans (hc _ _ (lie j (mem_sdiff.2 ⟨seat, (mem_sdiff.1 hj).2⟩)))
  · obtain rfl := Option.some.inj (hI.symm.trans hI')
    cases m.symm.trans m'
theorem moved_on (hD : Covers D) (U : Unrooted D l F s) {x} (h : Moved l F s x)
    (ih : ∀ y ∈ s.stored, y.1 ∉ F → y.2.1.runNo < x.2.1.runNo → ∃ v, Source l F s y.2.1.keyNo v ∧ On F s y.2.1 v) :
    ∃ v, Source l F s x.2.1.keyNo v ∧ On F s x.2.1 v := by
  let _ := Bad.of F
  obtain ⟨I, S, key, ρ, d, hI, m, e, -, sid, len, tag, -, c, u, y, old, new, test⟩ := h
  obtain ⟨ok, hand⟩ := T.sessions.2 _ I hI
  obtain ⟨lt, held⟩ := hand S key ρ m
  have card : I.1.f + 1 ≤ #(S \ F) := by have := honest_card hG hF ok; rwa [show I.1.parties = S by rw [m]; rfl] at this
  have home : I.1.f = G.f key.committee := by rw [m]; rfl
  rw [m] at ok
  have sub : S ⊆ G.members key.committee := ok.1
  have sub' : S \ F ⊆ G.members key.committee := sdiff_subset.trans sub
  obtain ⟨h, hh⟩ := card_pos.1 (Nat.zero_lt_of_lt card)
  obtain ⟨vh, hvh⟩ := held h hh
  obtain ⟨v, src, c₀, rfl, lie⟩ := ih _ hvh (mem_sdiff.1 hh).2 lt
  have lie' (j) (hj : j ∈ S \ F) (w) (hw : (j, key, w) ∈ s.stored) : w = curve I.1.f c₀ (G.point j) :=
    home ▸ lie j (mem_sdiff.2 ⟨sub' hj, (mem_sdiff.1 hj).2⟩) w hw
  obtain ⟨i, hi, ei⟩ := hD.2 F hF key.committee ⟨h, sub' hh⟩
  obtain ⟨i', hi', ei'⟩ := hD.2 F hF ρ ok.2.2.2.2.2
  have cutout {A B : Finset (Party G)} {n : ℕ} (hA : A ⊆ B) (e : B ∩ D n = B ∩ F) : A \ D n = A \ F ∧ F ∩ A ⊆ D n := by
    have x (j) (hj : j ∈ A) : j ∈ D n ↔ j ∈ F := by simpa [hA hj] using Finset.ext_iff.1 e j
    exact ⟨ext fun j => by simp only [mem_sdiff, and_congr_right_iff]; exact fun hj => not_congr (x j hj),
      fun j hj => (x j (mem_inter.1 hj).2).2 (mem_inter.1 hj).1⟩
  obtain ⟨eS, inS⟩ := cutout sub ei
  obtain ⟨eR, inR⟩ := cutout Subset.rfl ei'
  have plain : ¬ I.1 matches .batch .. := by simp [m]
  obtain ⟨τ, hτ, lists, v', hv', no⟩ := U I (List.mem_of_getElem? hI) S key ρ m i hi i' hi' inS inR (by
    obtain ⟨τ, hτ, p, q⟩ := tag h hh
    exact ⟨τ, hτ, by rw [p, eS]; exact hh, by rw [q]; exact sid, by rw [q]; exact len⟩)
  rw [eS] at lists no
  rw [eR, T.same (tag _ lists.1) ⟨τ, hτ, rfl, rfl⟩ sid lists.2.1 plain (lists.2.2.trans len.symm)] at no
  have topKey : through G.point (low (S \ F) I.1.f) v' 0 = c₀ 0 := through_low hG sub' card fun j hj => lie' j hj _ (hv' j hj)
  have topCoin : through G.point (low (S \ F) I.1.f) (fun j => l.E I j .checkCoin) 0 = c 0 := through_low hG sub' card fun j hj => (old j hj).1
  have topRow : ResharingField.fitSum (2944, 1280) (ResharingField.wide (c 0)) (cat (2944, 1280) (through G.point (low (S \ F) I.1.f) v' 0)
      (through G.point (low (S \ F) I.1.f) (fun j => l.E I j .blind) 0)) = u 0 := by
    refine (row_through ..).trans (through_low hG sub' card fun j hj => ?_)
    obtain ⟨w, hw, row⟩ := (old j hj).2
    rw [lie' j hj _ (hv' j hj), ← lie' j hj w hw]; exact row
  obtain ⟨c', c0, whole⟩ : WholeAt G.point (G.members ρ \ F) (G.f ρ) (fun j => l.E I j .keyMask) (c₀ 0) (d.reply 4).sum := by
    by_contra x
    refine no ⟨⟨y, ?_, ?_⟩, by beta_reduce; rw [topKey]; exact x⟩ <;> beta_reduce
    · rw [topCoin]; exact new
    · rw [topCoin, topRow]; exact test
  have fixed : cut (2944, 1280) (c₀ 0) = c₀ 0 := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, e⟩ := src
    rw [e]; exact Hand.cut_keyStored ..
  have com : x.2.1.committee = ρ := by rw [e]
  refine ⟨c₀ 0, by rw [e]; exact src, c', c0.trans fixed, fun j hj w hw => ?_⟩
  rw [com] at hj ⊢
  rcases T.stored _ hw (mem_sdiff.1 hj).2 with ⟨I', _, _, hI', m', -⟩ | ⟨I', S', key', ρ', d', hI', m', -, -, sid', len', tag', e', -⟩
  · obtain rfl := Option.some.inj (hI.symm.trans hI')
    cases m.symm.trans m'
  · obtain rfl := Option.some.inj (hI.symm.trans hI')
    cases m.symm.trans m'
    obtain rfl := T.same (tag h hh) (tag' h hh) sid sid' plain (len'.trans len.symm)
    exact e'.trans (whole j hj)
theorem agrees (hD : Covers D) (fits : l.Fits F) (U : Unrooted D l F s) (n : ℕ) : ∀ x ∈ s.stored, x.1 ∉ F → x.2.1.runNo = n →
    ∃ v, Source l F s x.2.1.keyNo v ∧ On F s x.2.1 v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx up hn
  exact (T.stored x hx up).elim (made_on hG hF T fits) fun h => moved_on hG hF T hD U h fun y hy up' lt => ih _ (hn ▸ lt) y hy up' rfl
omit hG hF T

theorem unsplit (hG : G.Fit) (hF : G.Bears F) (hD : Covers D) (T : Told l F s) (fits : l.Fits F) (U : Unrooted D l F s) :
    ¬ @State.Split (Bad.of F) G s := by
  rintro ⟨of, no⟩
  obtain ⟨v, hv⟩ : ∃ v, ∀ v', Source l F s of v' → v' = v := by
    by_cases ex : ∃ v, Source l F s of v
    · obtain ⟨v, h⟩ := ex; exact ⟨v, fun v' h' => h'.unique hG hF T h⟩
    · exact ⟨0, fun v' h => absurd ⟨v', h⟩ ex⟩
  refine no ⟨v, fun x _ e => ?_⟩
  have : On F s x.2.1 v := by
    by_cases ex : ∃ j ∉ F, ∃ y, (j, x.2.1, y) ∈ s.stored
    · obtain ⟨j, up, y, hy⟩ := ex
      obtain ⟨v', src, lie⟩ := agrees hG hF T hD fits U _ _ hy up rfl
      rwa [hv v' (e ▸ src)] at lie
    · exact ⟨fun _ => v, rfl, fun j hj y hy => absurd ⟨j, (mem_sdiff.1 hj).2, y, hy⟩ ex⟩
  simpa only [State.Agrees, corrupt_of, On] using this
end MoulinMajority.Adaptive.Apart
