import MoulinUnaided.Proof.Whole.Committees.ToldNetMarks
open Moulin.Engine MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed.Side
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Holds Cross wide widen apart Shares chain_on lost_on splits_on wide_line wide_div eq_wide apart_old apart_new apart_ok alike_apart)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ} {route : ℕ → Fin (n + 1)} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop}
  {view : ∀ x, Λ.σ x → View G It} {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

variable {s s' : St G It Λ} {T T' : Tab Λ.V} {x x' : Fin (n + 1)}
theorem of_widen {K : Kinds} {d d' : Done K} (h : widen x d = d') : d = d' ∨ ∃ no, d = .gated no ∧ d' = .gated (wide x no) := by
  cases d <;> first | exact .inl h | exact .inr ⟨_, rfl, h.symm⟩
theorem widen_eq {K : Kinds} {d d' : Done K} (h : widen x d = d') (hd : ∀ no, d' ≠ .gated no := by nofun) : d = d' :=
  (of_widen h).resolve_right fun ⟨_, _, e⟩ => hd _ e
theorem went_lines (hz : Fit A nb route S Good Has q s) (hz' : Fit A nb route S Good Has q s') (le : ∀ x, (s x).1.1.Le (s' x).1.1)
    (hs : ∀ x' ≠ x, s' x' = s x') {a d} (h : (mark A Y nb S Good view Has q x).Went ((), s x, T) a d ((), s' x, T')) :
    (marks A Y nb route S Good view Has).Went (q, (q, s), T) (a.map (spread x)) (widen x d) (q, (q, s'), T') := by
  have mem {b} (hb : b ∈ a) : spread x b ∈ a.map (spread x) := Option.mem_map_of_mem _ hb
  have root {c t r} (e : (mark A Y nb S Good view Has q x).root ((), s' x, T') c = some (t, r)) :
      (marks A Y nb route S Good view Has).root (q, (q, s'), T') c = some (apart x t, r) := by
    rw [root_at (hz'.sole (owns_of_root e).1), e]; rfl
  have gate {x' r} (e : ∃ g ∈ (s x').1.1.gates, g.rid = r) : (s x').1.1.Owns r := let ⟨g, hg, e⟩ := e; e ▸ owns_of_gate (hz.fine x').sound hg
  refine ⟨grows_all hz hz' le fun x' => ?_, fun e => ?_, fun c => ?_, fun b hb r label h1 k c' y e => ?_, fun c => ?_, fun c => ?_,
    fun k c y e => ?_, fun no e => ?_, fun r => ⟨fun ⟨x', g, hg, e⟩ => ⟨x', g, (le x').gates.subset hg, e⟩, fun ⟨x', e⟩ => ?_⟩,
    fun k c e => ?_, fun k c => ?_⟩
  · by_cases e : x' = x
    · subst e; exact h.1
    · rw [hs x' e]; exact ⟨hz.fine x', fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl⟩
  · obtain ⟨b, hb, h1, h2, h3, h4, h5⟩ := h.started (widen_eq e)
    exact ⟨_, mem hb, h1, (born_wide x b.run).trans (by rw [h2]; rfl), (born_wide x b.run).trans (by rw [h3]; rfl), apart_ok x h4,
      by simpa only [spread, apart_old, apart_new] using h5⟩
  · obtain ⟨x', k, rfl⟩ := eq_wide (n := n) c
    rw [born_wide, born_wide]
    by_cases e : x' = x
    · subst e
      exact (h.born k).imp (congrArg _) fun ⟨h1, b, hb, h2⟩ => ⟨congrArg (widen x') h1, _, mem hb, h2 ▸ rfl⟩
    · rw [hs x' e]; exact .inl rfl
  · obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨h0, h2, h3, h4⟩ := h.first b hb' r label h1 k c' y (widen_eq e)
    refine ⟨h0, (rid_wide x b.run).trans h2, (rid_wide x b.run).trans h3, fun c j t h5 h6 => ?_⟩
    obtain ⟨x', k, rfl⟩ := eq_wide (n := n) c
    rw [rid_wide] at h6
    cases hz'.sole ⟨_, h3⟩ x' (Book.Owns.mono (le x') ⟨_, h6⟩)
    rw [born_wide] at h5
    obtain ⟨⟨j', t'⟩, h7, ⟨⟩⟩ := Option.map_eq_some_iff.1 h5
    exact ⟨(h4 k j' t' h7 h6).1, congrArg (apart x) (h4 k j' t' h7 h6).2⟩
  · obtain ⟨x', k, rfl⟩ := eq_wide (n := n) c
    rw [rid_wide, rid_wide]
    by_cases e : x' = x
    · subst e
      exact (h.rid k).imp_right fun ⟨b, hb, h1, h2, k', d', y, h3⟩ => ⟨_, mem hb, h1 ▸ rfl, h2, k', d', y, congrArg (widen x') h3⟩
    · rw [hs x' e]; exact .inl rfl
  · obtain ⟨x', k, rfl⟩ := eq_wide (n := n) c
    rw [met_wide, met_wide]
    by_cases e : x' = x
    · subst e
      exact ⟨(h.met k).1, fun e => ((h.met k).2 e).imp_right fun ⟨b, hb, h1, h2⟩ => ⟨_, mem hb, h1 ▸ rfl, h2⟩⟩
    · rw [hs x' e]; exact ⟨id, .inl⟩
  · obtain ⟨b, hb, h1, r, hr, h2, h3, h4, h5⟩ := h.echo k c y (widen_eq e)
    exact ⟨_, mem hb, h1, r, (rid_wide x b.run).trans hr, root h2, ⟨x, h3⟩, h4, fun e => (met_wide x b.run).mpr (h5 e)⟩
  · obtain ⟨no', e'⟩ : ∃ no', d = .gated no' := (of_widen e).elim (⟨_, ·⟩) fun ⟨_, h, _⟩ => ⟨_, h⟩
    obtain ⟨b, hb, h1, h2⟩ := h.gated no' e'
    refine ⟨_, mem hb, h1, fun r hr => ?_⟩
    replace hr := (rid_wide x b.run).symm.trans hr
    refine ⟨fun ⟨x', h3⟩ => ?_, x, (h2 r hr).2⟩
    cases hz.sole ⟨_, hr⟩ x' (gate h3)
    exact (h2 r hr).1 h3
  · by_cases e' : x' = x
    · subst e'
      exact ((h.passed r).2 e).imp (⟨x', ·⟩) fun ⟨⟨no, h1⟩, b, hb, h2⟩ => ⟨⟨_, congrArg (widen x') h1⟩, _, mem hb, (rid_wide x' b.run).trans h2⟩
    · exact .inl ⟨x', by dsimp only at e ⊢; rwa [← hs x' e']⟩
  · obtain ⟨b, hb, h1, r, hr, h2, h3⟩ := h.wave k c (widen_eq e)
    exact ⟨_, mem hb, h1, r, (rid_wide x b.run).trans hr, root h2, x, h3⟩
  · obtain ⟨x', hx⟩ := hz'.pick c.1
    rw [stored_at (fun x => (hz'.fine x).sound) hx, stored_at (fun x => (hz.fine x).sound) (hx.anti le)]
    by_cases e : x' = x
    · subst e; exact (h.stored k c).imp_right fun ⟨h1, h2⟩ => ⟨congrArg (widen x') h1, h2⟩
    · rw [hs x' e]; exact .inl rfl
theorem went_nothing (hz : Fit A nb route S Good Has q s) (a) :
    (marks A Y nb route S Good view Has).Went (q, (q, s), T) a .nothing (q, (q, s), T') :=
  ⟨(still_same hz).1, fun h => (nomatch h), fun _ => .inl rfl, fun _ _ _ _ _ _ _ _ h => (nomatch h), fun _ => .inl rfl,
    fun _ => ⟨id, .inl⟩, fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ => ⟨id, .inl⟩, fun _ _ h => (nomatch h),
    fun _ _ => .inl rfl⟩
theorem le_update {t : Seeded.Book G It × Λ.σ x} (h : (s x).1.1.Le t.1.1) (x') : (s x').1.1.Le (Function.update s x t x').1.1 := by
  by_cases e : x' = x
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]; exact .refl _
theorem Fit.step (hz : Fit A nb route S Good Has q s) {y off r} (ha : Admits B A route q (s · |>.1.1) x y)
    (hr : r ∈ (Seeded.passing (Λ := Λ.at x) (B := on B (S x)) (A q) Y nb (view x) y off (s x, T)).support)
    (hf : Fine (Λ := Λ.at x) (A q) nb (on B (S x)) (Good x) (Has x) r.2.1.1.1 r.2.1.2)
    (hc : ¬ Cross B A q (Function.update s x r.2.1 · |>.1.1)) : Fit A nb route S Good Has q (Function.update s x r.2.1) := by
  have hn := moved_of_passing hr
  refine ⟨fun x' => ?_, fun x' => ?_, fun x' => ?_, hc⟩ <;> by_cases e : x' = x
  any_goals rw [Function.update_of_ne e]
  any_goals subst e; rw [Function.update_self]
  · exact hf
  · exact hz.fine x'
  · exact hn.rooted (hz.rooted x')
  · exact hz.rooted x'
  · intro y hy ρ e
    rcases hn.runs y hy with h | ⟨-, j, name, e', -⟩
    · exact hz.routed x' y h ρ e
    · simpa only [Admits, Lines.Admits, e', e] using ha
  · exact hz.routed x'
theorem cross_mono (le : ∀ x, (s x).1.1.Le (s' x).1.1) (h : Cross B A q (s · |>.1.1)) : Cross B A q (s' · |>.1.1) :=
  let ⟨x, x', N, e, ⟨y, hy, h⟩, y', hy', h'⟩ := h; ⟨x, x', N, e, ⟨y, (le x).names hy, h⟩, y', (le x').names hy', h'⟩
end MoulinUnaided.Whole.DigestLayer.Handed.Side
