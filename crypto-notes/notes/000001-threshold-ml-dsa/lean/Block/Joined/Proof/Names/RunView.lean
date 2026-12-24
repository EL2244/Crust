import Block.Engine.Statement.Network
import Block.Joined.Proof.Names.RunTied
/-! # The view that a run of the rounds leaves -/
open Moulin
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function Block.Joined.Layout Shared.Games
open MoulinUnaided.Box hiding whole slots plain
open MoulinBlock.Engine (Form Cell Heard Layout OnePolynomial Rounds Results)
variable {G : Engine.Setup} {P : Placing} {V : View} {s : Lab → Fp} {n : ℕ}

theorem mem_order {x : Lab} : x ∈ V.order P n ↔ V.Shows x ∧ x.round V.k = n := by
  rw [View.order, List.mem_mergeSort, mem_toList, mem_filter, and_iff_right (mem_univ _)]
theorem nodup_order : (V.order P n).Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _)
theorem shows_re (h : ∀ x, x.round V.k < n → V.sh x = s x) {x : Lab} (hx : x.round V.k ≤ n) :
    V.Shows x ↔ (V.re s).Shows x := by
  rcases x with m | _ | _ | _ | _ | _
  · refine and_congr_right' (and_congr_right' (forall₂_congr fun t i => imp_congr_right fun e => ?_))
    have hn : 10 < n := by
      rcases e with ⟨rfl, e⟩ | ⟨j, rfl⟩
      · exact (show 11 ≤ n by simpa [Lab.round, Mask.round, RowId.at, e] using hx)
      · exact hx
    simp only [View.taken, takenBy, h (.good _) hn]
  all_goals rfl
theorem flight_le {x} (hx : V.Shows x) : 4 ≤ x.round V.k ∧ x.round V.k ≤ V.k.last := by
  have blk (h : V.k = .block) : V.k.last = 11 := by rw [h]; rfl
  have mk (h : V.k = .keygen) : V.k.last = 17 := by rw [h]; rfl
  have l5 : 5 ≤ V.k.last := by cases V.k <;> simp [Kind.last]
  have cand {c : Cand} (h : c.Uses V.k) : 11 ≤ V.k.last := by cases c; exacts [(blk h).ge, by rw [mk h]; omega]
  rcases x with m | c | _ | _ | _ | _
  · obtain ⟨hu, h0, -⟩ := hx
    rcases m with _ | ⟨r, i⟩ | (_ | ⟨c, r, j, t⟩ | _ | _) | (_ | _) | (_ | _) | _ | _ | _ <;> simp only [Lab.round, Mask.round] at h0 ⊢
    · split_ifs at h0 ⊢ <;> omega
    · cases r <;> simp only [RowId.at] at h0 ⊢
      case bits => exact ⟨by omega, (mk hu).ge⟩
      case tz => have := mk hu; omega
      case tag => split_ifs with e; exacts [by have := mk e; omega, by omega]
      case tie => by_cases e : V.k = .keygen <;> simp only [e, if_true, if_false] at h0 ⊢ <;> split_ifs at h0 ⊢ <;> first | omega | simp [Kind.last]
      case gate => have := blk hu; split_ifs <;> omega
      case cell => have := blk hu; omega
      all_goals first | omega | (split_ifs at h0 ⊢ <;> omega) | exact absurd rfl h0
    · omega
    · have := r.2
      rcases c with _ | c | _
      · have := blk hu.1; simp only [Cmp.at]; omega
      · have := cand hu.1; cases c <;> simp only [Cmp.at] <;> omega
      · have := mk hu.1; simp only [Cmp.at]; omega
    · have := blk hu.1; split_ifs <;> omega
    all_goals first | omega | (have := mk hu; omega)
  · exact ⟨by simp [Lab.round], (Nat.le_succ 10).trans (cand hx)⟩
  · exact ⟨by simp [Lab.round], by rw [mk hx]; simp [Lab.round]⟩
  · exact ⟨le_rfl, (Nat.le_succ 4).trans l5⟩
  · exact ⟨by simp [Lab.round], (mk hx).ge⟩
  · exact ⟨by simp [Lab.round], l5⟩
theorem near_same {φ φ' : Lin →ₗ[Fp] Fp} (h : ∀ x, x.round V.k < n → V.sh x = s x) (h1 : φ 1 = φ' 1)
    (hc : ∀ x, φ (atom (.cell x)) = φ' (atom (.cell x))) (hp : ∀ p, φ (prod p) = φ' (prod p)) : Near n V s φ φ' :=
  ⟨h, h1, fun x _ => hc x, fun p _ _ _ => hp p⟩
theorem zip_true {α β : Type} {l : List α} (hl : l.Nodup) {v : List Fp} (hv : l.length ≤ v.length) (f : α → β) (p : β → Fp) :
    (∀ y ∈ (l.map f).zip v, y.2 = p y.1) ↔ ∀ x ∈ l, v.getD (l.idxOf x) 0 = p (f x) := by
  rw [List.forall_mem_iff_getElem, List.forall_mem_iff_getElem]
  refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
  · have := h (by simp; omega)
    rw [List.getElem_zip, List.getElem_map] at this
    rw [hl.idxOf_getElem, List.getD_eq_getElem _ _ (by omega)]
    exact this
  · have hi' : i < l.length := by simp at hi; omega
    have := h hi'
    rw [hl.idxOf_getElem, List.getD_eq_getElem _ _ (by omega)] at this
    rw [List.getElem_zip, List.getElem_map, this]
theorem ran_step {β : Type} {say v} {c : Heard G → Rounds G β} {h₀ seen b last} (h : (Rounds.step false say v c).Ran h₀ seen b last) :
    ∃ (h' : Heard G) (rest : _), h'.g = h₀.g ∧ (say = false → h'.y = h₀.y) ∧ v.length ≤ h'.v.length ∧
      seen = v.zip h'.v ++ rest ∧ (c h').Ran h' rest b last :=
  let ⟨_, y, vals, rest, a, b, c⟩ := h
  ⟨⟨h₀.g, if say then y else h₀.y, vals⟩, rest, rfl, fun e => by simp [e], a, b, c⟩
theorem ran_steps (dst : Option ℕ) {out : Results} {last : Heard G} : ∀ f n (V : View) (h₀ : Heard G) seen, 4 ≤ n →
    (steps P dst f n V).Ran h₀ seen (some out) last → ∃ s, (∀ x, x.round V.k < n → V.sh x = s x) ∧
      out = (V.re s).outs P ∧ last.g = h₀.g ∧ (n ≠ 4 → last.y = h₀.y) ∧
      (n = 4 → 0 < f → ∀ ρ ∈ dst, OnePolynomial ρ (fun l => s (.Y l)) last.y) ∧
      ((n ≤ 10 → 10 < n + f → (V.re s).Goods) ∧ (n ≤ 5 → 5 < n + f → (V.re s).Cubes)) ∧
      ∀ (e : Form → Fp) (φ φ' : Lin →ₗ[Fp] Fp), (∀ x, e (P.form V.k x) = φ x) → φ 1 = φ' 1 →
        (∀ x, φ (atom (.cell x)) = φ' (atom (.cell x))) → (∀ p, φ (prod p) = φ' (prod p)) →
        ((∀ y ∈ seen, y.2 = e y.1) ↔
          ∀ x, (V.re s).Shows x → n ≤ x.round V.k → x.round V.k < n + f → s x = φ' ((V.re s).told x))
  | 0, n, V, h₀, seen, _, ⟨e1, e2, e3⟩ => ⟨V.sh, fun _ _ => rfl, Option.some.inj e2, by rw [e3], fun _ => by rw [e3],
      fun _ h => absurd h (lt_irrefl 0), ⟨fun _ _ => by omega, fun _ _ => by omega⟩, fun _ _ _ _ _ _ _ => by
        rw [e1]; exact ⟨fun _ _ _ _ _ => by omega, fun _ _ h => nomatch h⟩⟩
  | f + 1, n, V, h₀, seen, hn, hr => by
    obtain ⟨⟨g, y, vals⟩, rest, g', y', hlen, hs, hr⟩ := ran_step hr
    dsimp only at hr hs hlen
    split_ifs at hr with ht
    swap
    · exact nomatch hr.2.1
    obtain ⟨s, a, o, hg, hy, -, hG, hT⟩ := ran_steps dst f (n + 1) _ _ rest (by omega) hr
    have low (x) (hx : x.round V.k < n) : V.sh x = s x :=
      Eq.trans (if_neg fun h => by have := (mem_order.1 h).2; omega).symm (a x (by show x.round V.k < _; omega))
    refine ⟨s, low, o, hg.trans g', fun h4 => (hy (by omega)).trans (y' (by simp [h4])), fun h4 _ ρ hρ => ?_, ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩,
      fun e φ φ' he h1 hc hp => ?_⟩
    · rw [hy (by omega), ← funext fun l => a (.Y l) (by show 4 < _; omega)]
      exact ht.1 h4 ρ hρ
    · by_cases h10 : n = 10
      · have gd := ht.2.1 h10
        have e (c) := a (.good c) (by show 10 < _; omega)
        exact ⟨fun c hc => by simpa only [e] using gd.1 c hc, fun hk => by simpa only [View.goods, e] using gd.2 hk⟩
      · exact hG.1 (by omega) (by omega)
    · by_cases h5 : n = 5
      · have e (i) := a (.cube i) (by show 5 < _; omega)
        exact fun hk i => by simpa only [e] using ht.2.2 h5 hk i
      · exact hG.2 (by omega) (by omega)
    · rw [List.length_map] at hlen
      rw [hs, List.forall_mem_append, hT e φ φ' he h1 hc hp, zip_true nodup_order hlen]
      have one (x) (hx : x.round V.k = n) : (x ∈ V.order P n → vals.getD ((V.order P n).idxOf x) 0 = e ((P.form V.k ∘ V.told) x)) ↔
          ((V.re s).Shows x → s x = φ' ((V.re s).told x)) := by
        rw [← shows_re low hx.le, mem_order, and_iff_left hx]
        refine imp_congr_right fun hx' => ?_
        rw [comp_apply, he, (near_same low h1 hc hp).told hx' hx.le fun m _ => hc _,
          ← a x (by show x.round V.k < _; omega)]
        exact Eq.congr_left (if_pos (mem_order.2 ⟨hx', hx⟩)).symm
      refine ⟨fun h x hx b c => ?_, fun h => ⟨fun x hx => ?_, fun x hx b c => h x hx (Nat.le_of_succ_le b) (by
        have : x.round V.k < n + 1 + f := c; omega)⟩⟩
      · rcases b.eq_or_lt with b | b
        · exact (one x b.symm).1 (h.1 x) hx
        · exact h.2 x hx b (by show x.round V.k < _; omega)
      · have e := (mem_order.1 hx).2
        exact (one x e).2 (fun hx' => h x hx' e.ge (by omega)) hx
theorem unlisted_listed {ι : Type} [Fintype ι] (f : ι → Fp) : unlisted (listed f) = f := funext fun i => by
  rw [unlisted, listed, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp
attribute [local irreducible] MoulinUnaided.Layout.listed MoulinUnaided.Layout.unlisted
theorem opened_outs (P : Placing) (V : View) : opened (V.outs P).told = V.sh := funext fun x =>
  congrFun (unlisted_listed (ι := Told) _) (.inl x)
theorem coinOf_outs (P : Placing) (V : View) : coinOf (V.outs P).told = V.pub := funext₂ fun l k => by
  have e : unlisted (V.outs P).told (.inr (l, k) : Told) = ((V.pub l k).toNat : Fp) := congrFun (unlisted_listed (ι := Told) _) (.inr (l, k))
  rw [coinOf, e]
  cases V.pub l k <;> simp
end Block.Joined.Names
