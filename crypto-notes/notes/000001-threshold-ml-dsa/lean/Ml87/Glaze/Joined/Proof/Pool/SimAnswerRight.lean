import Ml87.Glaze.Joined.Proof.Pool.SimClaims
-- A copy of `Glaze.Joined.Proof.Pool.SimAnswerRight` at the constants of ML-DSA-87.
/-! # Answer: the proofs of cheaters, the party over the check, and the masks -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {i : Party Γ.ρ} {id : Sid} {n : ℕ} {q : Pool Γ} {g : Game₁ Γ}

theorem top_mask {l} (ne : i ≠ l) (label) (u : Below Γ) : lawWith (topHost ν C Qa) (mid (.mask i l label)) u =
    let z : Ora Γ := .mask (u.2.2.2.1.pair i l) label
    (peek (u.2.2.2.1.ora z) z.law).map fun v => (v, u.setOra (update u.2.2.2.1.ora z (some v))) := by
  rw [mid, lawWith_call, top_mid, upper, lawWith_map]
  erw [lowL_keyed]
  simp only [keyHost, if_neg ne, KeySt.readOra, ro_eq, PMF.map_comp]; rfl
theorem opL_respond (sent S ct label c os ls) (v : Vault Γ) (u : Below Γ) : opL ν C Qa k i sent (.respond id S n ct label c os ls) (v, u) =
    (lawWith (topHost ν C Qa) (masks (fun l => mid (.mask i l label)) S i) u).map fun r =>
      (modp ((v.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c.2 (v.key.share S i) + r.1, v, r.2) := by
  simp only [opL, under, operating, lawWith_map, PMF.map_comp]; rfl
theorem opG_respond (S ct label c os ls) (v : Vault Γ) (u : Under Γ) : opG k i (.respond id S n ct label c os ls) (v, u) =
    (lawWith (callG i) (masks (fun l => ora (.mask (v.pair l) label)) S i) u).map fun r =>
      (modp ((v.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c.2 (v.key.share S i) + r.1, v, r.2) := by
  simp only [opG, under, operate, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
/-- A loop in which the check takes one proof for each member of `S`. -/
theorem proving (hq : g.1.shared id = some q) {S : Finset (Party Γ.ρ)} {f : Party Γ.ρ → OnCheck Γ (Option Bool)} {y : Party Γ.ρ → Claimed Γ} {r : Party Γ.ρ → ℤ}
    (step : ∀ l ∈ S, ∀ pr, lawWith (checkHost Qa Qs) (f l) (g.put id { q with proved := pr }) =
      .pure (some true, g.put id { q with proved := update pr (y l) (some (r l)) })) :
    ∃ v pr, lawWith (checkHost Qa Qs) (forMembers S none f) g = .pure (v, g.put id { q with proved := pr }) ∧
      (∀ x, q.proved x ≠ none → pr x ≠ none) ∧ ∀ l ∈ S, pr (y l) ≠ none := by
  let proved (g : Game₁ Γ) (x) : Prop := (g.1.shared id).bind (·.proved x) ≠ none
  obtain ⟨v, _, e, ⟨pr, rfl⟩, grow, all⟩ := lawWith_each_grow (h := checkHost Qa Qs) (Inv := fun g' => ∃ pr, g' = g.put id { q with proved := pr })
    (P := fun l g' => l ∈ S → proved g' (y l)) (K := fun a b => ∀ x, proved a x → proved b x) (f := fun l => if l ∈ S then f l else pure none)
    (fun _ _ e => e) (fun _ _ _ e e' x y => e' x (e x y)) (fun _ _ _ e y hl => e _ (y hl)) (s := g) (by
      rintro l _ ⟨pr, rfl⟩
      by_cases hl : l ∈ S
      · refine ⟨_, _, by rw [if_pos hl]; exact step l hl pr, ⟨_, rfl⟩, fun x => ?_, fun _ => by simp [proved, Game₁.put_shared]⟩
        simp only [proved, Game₁.put_shared, Option.bind_some]
        exact update_ne_none
      · exact ⟨none, _, by rw [if_neg hl]; rfl, ⟨pr, rfl⟩, fun _ e => e, fun e => absurd e hl⟩) ⟨q.proved, (Game₁.put_self hq).symm⟩
  exact ⟨v, pr, e, fun x y => by simpa [proved, Game₁.put_shared] using grow x (by simpa [proved, hq] using y),
    fun l hl => by simpa [proved, Game₁.put_shared] using all l hl⟩
/-- The party over the check answers once the link fits and all statements are proved. -/
theorem stepping_answer {run b H ct c os ℓ ls τ w label} (good : ¬ g.1.log.Corrupt i) (cap : #(insert (id, b) (answers g.1.log)) ≤ Qs)
    (hq : g.1.shared id = some q) (hH : (g.1.state i).2.1.pools id = some H) (stage : H.stage b = .proved ct n c os ℓ) (tossed : q.tossed = some τ)
    (links : q.links = some w) (hn : H.order.number b n / 4 < q.order.quartets) (own : ls i = ℓ)
    (link : q.link τ (H.order.number b n / 4) (w (H.order.number b n / 4)) = ∑ j ∈ H.set, ls j)
    (all : ∀ l ∈ before H.set i, q.proved ⟨H.order.number b n, l, ct, c, os l, ls l⟩ ≠ none)
    (fix : Fixed (reading (.label ct n (onSet H.set os) (onSet H.set ls))) label g.2) :
    lawWith (checkHost Qa Qs) (Joined.stepping i run (.answer id b ls)) g =
      (opG (g.1.state i).1 i (.respond id H.set (H.order.number b n) ct label c os ls) ((g.1.state i).2.2, g.1.shared, g.2)).map fun r =>
        (.response r.1, ⟨g.1.log.add (.step i run (.inr (.answer id b ls)) (.response r.1) []),
          update g.1.state i ((g.1.state i).1, (g.1.state i).2.1.staged id H b .used, r.2.1), r.2.2.1⟩, r.2.2.2) := by
  rw [law_stepping (x := .answer id b ls) Qa Qs good cap]
  simp only [control, hH, stage, lawWith_seq, forMembers]
  rw [op, lawWith_call, opG_eq, operate, lawWith_map, ask, lawWith_call, callG_link hq tossed links hn, PMF.pure_map, PMF.pure_map, PMF.pure_bind,
    lawWith_each_pure (v := fun _ => true) fun l => ?_, PMF.pure_bind, if_pos ⟨own, congrArg some link, fun _ => rfl⟩, lawWith_seq, ← via_reading, fix.party,
    PMF.pure_bind]
  · simp only [lawWith_seq, op, lawWith_call, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
  · split_ifs with hl
    · rw [op, lawWith_call, opG_eq, operate, lawWith_map, ask, lawWith_call, callG_check hq, decide_eq_true (all l hl), PMF.pure_map, PMF.pure_map]
    · rfl
/-- Both sides read the same masks. -/
theorem Rel.masked {s : Left Γ ν} {t : Right Γ ν} (h : Rel C k s t) (hi : i ∉ C) (S label) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1 = t.cfg.shared ∧ Rel C k (s.1, r.2) (t.1, t.cfg, r'.2.2)) 1 0
      (lawWith (topHost ν C Qa) (masks (fun l => mid (.mask i l label)) S i) s.2)
      (lawWith (callG i) (masks (fun l => Joined.ora (.mask ((t.cfg.state i).2.2.pair l) label)) S i) (t.cfg.shared, t.table)) := by
  simp only [Joined.masks, lawWith_map, forMembers]
  refine Coupled.map (coupled_mono (coupled_each (Inv := fun u v => v.1 = t.cfg.shared ∧ Rel C k (s.1, u) (t.1, t.cfg, v.2)) ?_ ⟨rfl, h⟩)
    fun r r' e => ⟨by rw [e.1], e.2⟩)
  rintro l u v ⟨e, h'⟩
  split_ifs with hl
  · rw [top_mask (ne_of_mem_erase hl).symm, Joined.ora, lawWith_call, callG_oracle, show (t.cfg.state i).2.2 = _ from (h'.parties.key i hi).2,
      show v.2 (.inr _) = _ from h'.tables.ora _]
    exact coupled_maps _ fun y _ => ⟨rfl, e, h'.ora _ y⟩
  · exact Coupled.pure ⟨rfl, e, h'⟩

end Glaze.Game.Joined.Hybrid
