import Rime.Mldsa87.Masked.Proof.Sessions.BoxRel
import Rime.Mldsa87.Masked.Proof.Sessions.Eval
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W}
theorem take_head (o : Out) : take 64 o = List.ofFn (head o) := by
  refine List.ext_getElem (by rw [take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i h1 h2 => ?_
  simp only [take, head, List.getElem_take, List.getElem_ofFn]; rfl
theorem same_msg {K : Kept ρ W} (A : K.Apart) {k : PK} {m m' : Bytes} (h : (Low.f (muIn g.f k m), head (g.f (muIn g.f k m))) ∈ K.log)
    (h' : (Low.f (muIn g.f k m'), head (g.f (muIn g.f k m'))) ∈ K.log)
    (e : take 64 (g.f (muIn g.f k m)) = take 64 (g.f (muIn g.f k m'))) : m = m' := by
  rw [take_head, take_head] at e
  exact List.append_cancel_left (Low.f.inj (A _ h _ h' (List.ofFn_injective e)))
theorem wins {s a t G} (inv : Inv g s) (tie : Tie g s a t) (hG : s.base.group = some G) {K : Kept ρ W} (grown : Grown g s.kept K)
    (A : K.Apart) {msg x : Bytes} (hx : x.take 64 = take 64 (g.f (muIn g.f G.pk msg)))
    (seen : (Low.f (muIn g.f G.pk msg), head (g.f (muIn g.f G.pk msg))) ∈ K.log) (weak : Bool)
    (win : if weak then ∀ i S ct, (i, .bind S ct msg) ∉ s.base.log else ¬ Masked.Released s.base.log msg x) : Sums.Wins weak t x := by
  intro b hb
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hb
  have hm' : m < a.entries.length := tie.length ▸ hm
  have both := tie.both G hG m _ _ (List.getElem?_eq_getElem hm') (List.getElem?_eq_getElem hm)
  obtain ⟨i, tok, c, o, e⟩ := both.made
  obtain ⟨hS, hmu, -⟩ := both.opened i tok c o e
  obtain ⟨-, -, -, -, -, -, msg', note, mu, logged⟩ := (inv.named G hG).2.2.2.2.opened i tok c o
  have key (h : x.take 64 = c.mu) : msg' = msg := same_msg A (grown.mem logged) seen (mu.symm.trans (h.symm.trans hx))
  cases weak with
  | true => exact fun h => win i _ _ (key (h.trans hmu) ▸ note)
  | false =>
    intro p hp k rel y hy ey
    obtain ⟨-, -, w1, ew⟩ := steerAt_spec (show steerAt _ _ _ _ _ _ = some y from (both.picks p hp).2 i tok c o e ▸ hy)
    refine win ⟨c.S, c.ssid, k, ⟨i, key ?_ ▸ note⟩, fun h hS' hh => ?_⟩
    · rw [← ey, ew, List.take_left' (by rw [mu, length_take])]
    · obtain ⟨f, hf, fk⟩ := rel h (by rw [Sums.Content.honest, hS]; exact mem_sdiff.2 ⟨hS', hh⟩)
      exact e ▸ ey ▸ both.give h f hf k fk p hp y hy
theorem last : Last g := by
  intro weak o s a t inv tie
  unfold final
  split_ifs with lost
  · simp [fixed_pure]
  rcases hG : s.base.group with _ | G
  · simp [fixed_pure]
  obtain ⟨hA, hrho, himg, -⟩ := inv.named G hG
  have pk : (⟨t.rho, t.A, high (∑ C, G.img C)⟩ : PK) = G.pk := by rw [tie.rho.2, tie.A.2, ← hA, ← hrho]; rfl
  simp only [Option.elim, ends, tie.img.2, himg, pk, fixed_map]
  rw [fixed_onF g (fun _ => rfl) (noDraw_verdict noDraw_call ..), fixed_eval g.f (noDraw_pointOf noDraw_call ..), PMF.pure_map,
    PMF.pure_map, PMF.pure_apply, PMF.pure_apply]
  split_ifs with h h'
  · exact le_rfl
  · refine absurd ?_ h'
    simp only [Bool.not_true, Bool.false_or, Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq, verdict, eval_bind, eval_pure] at h ⊢
    obtain ⟨⟨-, x, hx, win⟩, A⟩ := h
    obtain ⟨e, asked⟩ := pointOf_spec hx
    refine ⟨tie.lost ▸ lost, x, hx, wins inv tie hG (grown_heard g _ _) (of_decide_eq_true A) e (mem_heard g ?_ _) weak ?_⟩
    · rw [asked_bind]; exact List.mem_append_right _ asked
    · cases weak <;> exact win
  all_goals exact bot_le
end Rime.Mldsa87.MaskedForm.Share.Box
