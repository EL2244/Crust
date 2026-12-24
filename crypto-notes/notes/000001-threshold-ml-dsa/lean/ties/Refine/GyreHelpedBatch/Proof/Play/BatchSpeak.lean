import Refine.GyreHelpedBatch.Proof.Play.BatchHear
/-! # Coins, and what a node sends -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {ω : Table c.p lock} {n : ℕ} {pk : Rho × Vec 6 Fq} {g : F11} {T : Tab c} {s s' : Rec c} {e : Entry c} {O' : Oracles}
theorem coin_eq {g : Geometry} (O : Oracles) (y : Helper g) (t : Tag) :
    y.coin O t = fun i : Fin 16 => O.values (coinInput y t).1 (coinInput y t).2 i := by cases t <;> rfl
theorem coin_label {g : Geometry} (y : Helper g) (t : Tag) : (coinInput y t).1 ≠ label "deal" := by
  cases t <;> (dsimp only [coinInput]; decide)
theorem toss_spec (h : Up O key ω n pk s e) {e' coin} (d : Did g ω T (toss O key n e) s (e', coin) s') :
    ∃ y', e' = { e with y := y' } ∧ y'.rid = e.y.rid ∧ y'.stage = e.y.stage ∧ Up O key ω n pk s' e' ∧ Moved n s s' [] ∧
      (∀ z ∈ coin, z.1.1 ≠ label "deal") ∧ ∀ O', Serves O key ω n e O' →
        (∀ z ∈ coin, ∀ i : Fin 16, O'.values z.1.1 z.1.2 i = z.2 i) → e.y.toss O' (partOf key pk e) = y' := by
  have lk := like (O := O) (key := key) (ω := ω) (pk := pk) e
  unfold toss at d
  split at d
  · rename_i t f hb
    rw [hb] at lk
    obtain ⟨f', hn, -⟩ := Plan.map_eq_coin lk
    obtain ⟨_, s₁, d1, d2⟩ := did_bind.1 d
    obtain ⟨r, s₂, d3, d4⟩ := did_bind.1 d2
    obtain ⟨e1, rfl⟩ := did_pure.1 d4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    obtain ⟨a, ⟨v, hv, rfl⟩, e2⟩ := under_map.1 (did_move.1 d3)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    obtain ⟨u, m⟩ := h.toss hn hv d1
    refine ⟨_, rfl, rfl, rfl, u, m, fun z hz => by cases hz; exact coin_label _ _, fun O' sv hc => ?_⟩
    unfold Helper.toss
    rw [h.node sv, hn]
    dsimp only
    rw [coin_eq, funext (hc _ rfl)]
  · rename_i no
    obtain ⟨e1, rfl⟩ := did_pure.1 d
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    refine ⟨_, rfl, rfl, rfl, h, .refl h.proc, by simp, fun O' sv _ => ?_⟩
    unfold Helper.toss
    rw [h.node sv]
    split
    · rename_i t f hn
      rw [hn] at lk
      obtain ⟨_, hb, -⟩ := Plan.map_eq_coin lk.symm
      exact absurd hb (no _ _)
    · rfl

/-- What the helper sends: the process follows, and so does the specification under each serving oracle. -/
def Spoke (O : Oracles) (key : Keys c) (ω : Table c.p lock) (n : ℕ) (pk : Rho × Vec 6 Fq) (s s' : Rec c) (e : Entry c) :
    Except Abort (Bytes × Entry c × Bool) → Prop
  | .ok (v, e', made) => ∃ y' own, e' = { e with y := y', own := own } ∧ y'.rid = e.y.rid ∧
      (y'.stage = e.y.stage ∨ y'.stage = .passed ∧ (nodeOf O key ω pk e').Passed) ∧ Up O key ω n pk s' e' ∧
      Moved n s s' (if made then [(e.j, .echo e.rid y'.view)] else []) ∧ (∀ x f, nodeOf O key ω pk e' = .list x f → own = x.map (·.1)) ∧
      ((∃ f, nodeOf O key ω pk e' = .echo f) → made = true) ∧ ∀ O', Serves O key ω n e O' → O'.short = O.short → e.y.speak O' (partOf key pk e) = .ok (v, y')
  | .error a => s' = s ∧ ∀ O', Serves O key ω n e O' → e.y.speak O' (partOf key pk e) = .error a
theorem speak_spec (h : Up O key ω n pk s e) {r} (d : Did g ω T (speak O key n e) s r s') : Spoke O key ω n pk s s' e r := by
  have lk := like (O := O) (key := key) (ω := ω) (pk := pk) e
  have sk := node_skel' (O := O) (key := key) (ω := ω) (pk := pk) e
  obtain ⟨hj, hc⟩ := counted_of h.reach h.proc
  unfold speak at d
  dsimp only at d
  generalize e.blank O key = K at d lk
  have other {a} (hK : ∀ O', Serves O key ω n e O' → e.y.speak O' (partOf key pk e) = .error a)
      (d : Did g ω T (pure (.error a)) s r s') : Spoke O key ω n pk s s' e r := by
    obtain ⟨rfl, rfl⟩ := did_pure.1 d
    exact ⟨rfl, hK⟩
  cases K with
  | deal a b x =>
    obtain ⟨x', hn, hx⟩ := Plan.map_eq_deal lk
    dsimp only at d
    split_ifs at d with big
    · exact other (fun O' sv => by unfold Helper.speak; rw [h.node sv, hn]; exact if_pos big) d
    obtain ⟨out, s₁, d1, d2⟩ := did_bind.1 d
    obtain ⟨rfl, u, m⟩ := h.deal hn d1
    have lt : e.y.counts.length < 2 := h.deals ▸ skel_deals (by rw [← sk, hn]; rfl)
    have nl (x f) : nodeOf O key ω pk { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨a, b⟩] } } ≠ .list x f := fun hl => by
      have := Shape.batch_list_takes _ _ _ _ _ _ _ hl
      have e1 : takesIn (e.y.view ++ [.dealt]) = takesIn e.y.view := by simp [takesIn]
      have := hc.2
      change 2 ≤ takesIn (e.y.view ++ [.dealt]) at *
      omega
    have sent (O') (sv : Serves O key ω n e O') : Deal.sent c.g ⟨a, b⟩ (e.y.streams O' (partOf key pk e) e.y.counts.length) e.j =
        fun j : Fin c.M => ((List.finRange c.M).map (Deal.sent c.g ⟨a, b⟩ ((procOf O key
          { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨a, b⟩] } } pk).streams ω (.inl (e.t, e.ns)) e.y.counts.length) e.j)).getD j [] := by
      rw [(sv.out hj (m := procOf O key { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨a, b⟩] } } pk) rfl rfl lt
        (by simp only [procOf, List.length_append, List.length_singleton, List.range_succ, List.map_append]
            rw [List.getElem?_append_right (by simp)]; simp; rfl)).sent]
      funext j
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]; rfl
    have l2 := node_skel' (O := O) (key := key) (ω := ω) (pk := pk) { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨a, b⟩] } }
    rw [show (skel c e.t).run (e.y.after [.dealt]).view = ((skel c e.t).run e.y.view).after .dealt from Plan.run_concat .., ← sk, hn] at l2
    have plain (ne : ∀ z, x ≠ .echo z) (d2 : Did g ω T (pure (.ok (e.y.route O (e.part key 0) (fun j : Fin c.M => ((List.finRange c.M).map
        (Deal.sent c.g ⟨a, b⟩ ((procOf O key { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨a, b⟩] } } pk).streams ω
          (.inl (e.t, e.ns)) e.y.counts.length) e.j)).getD j []) none,
        { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨a, b⟩] } }, false))) s₁ r s') : Spoke O key ω n pk s s' e r := by
      obtain ⟨rfl, rfl⟩ := did_pure.1 d2
      refine ⟨_, _, rfl, rfl, .inl rfl, u, m, fun x f hl => absurd hl (nl x f), fun ⟨f, hl⟩ => ?_, fun O' sv hs => ?_⟩
      · rw [hl] at l2
        obtain ⟨z, hz, -⟩ := Plan.map_eq_echo (hx.trans l2.symm)
        exact absurd hz (ne z)
      unfold Helper.speak
      rw [h.node sv, hn]
      refine (if_neg big).trans ?_
      rw [route_eq hs, ← sent O' sv]
      cases x' <;> first | rfl | (obtain ⟨z, hz, -⟩ := Plan.map_eq_echo hx; exact absurd hz (ne z))
    cases x with
    | echo z =>
      obtain ⟨z', rfl, -⟩ := Plan.map_eq_echo hx.symm
      obtain ⟨_, s₂, d3, d4⟩ := did_bind.1 d2
      obtain ⟨rfl, rfl⟩ := did_pure.1 d4
      obtain ⟨z'', hn', -⟩ := Plan.map_eq_echo l2
      obtain ⟨u', m'⟩ := u.echo hn' d3
      refine ⟨_, _, rfl, rfl, .inl rfl, u', m.trans m', fun x f hl => absurd hl (nl x f), fun _ => rfl, fun O' sv hs => ?_⟩
      unfold Helper.speak
      rw [h.node sv, hn]
      refine (if_neg big).trans ?_
      rw [route_eq hs, ← sent O' sv]
      rfl
    | _ => exact plain (fun _ => nofun) d2
  | «show» x f =>
    obtain ⟨x', f', hn, -⟩ := Plan.map_eq_show lk
    obtain ⟨out, s₁, d1, d2⟩ := did_bind.1 d
    obtain ⟨rfl, rfl⟩ := did_pure.1 d2
    obtain ⟨rfl, u, m⟩ := h.sendShow hn d1
    have few := skel_takes (c := c) (t := e.t) (V := e.y.view) (by rw [← sk, hn]; nofun)
    refine ⟨_, _, rfl, rfl, .inl rfl, u, m, fun x f hl => (by cases hn.symm.trans hl), fun ⟨_, hl⟩ => (by cases hn.symm.trans hl), fun O' sv hs => ?_⟩
    unfold Helper.speak
    rw [h.node sv, hn, sv.held hj hc pk (by omega)]
    rfl
  | echo x =>
    have st := stage_like e.y lk
    obtain ⟨x', hn, -⟩ := Plan.map_eq_echo lk
    obtain ⟨out, s₁, d1, d2⟩ := did_bind.1 d
    obtain ⟨rfl, rfl⟩ := did_pure.1 d2
    obtain ⟨u, m⟩ := h.echo hn d1
    refine ⟨_, _, rfl, rfl, .inl rfl, u, m, fun x f hl => (by cases hn.symm.trans hl), fun _ => rfl, fun O' sv hs => ?_⟩
    unfold Helper.speak
    rw [h.node sv, ← st, hn]
    dsimp only
    rw [route_eq hs]
  | list x f =>
    obtain ⟨x', f', hn, -⟩ := Plan.map_eq_list lk
    obtain ⟨out, s₁, d1, d2⟩ := did_bind.1 d
    obtain ⟨rfl, rfl⟩ := did_pure.1 d2
    obtain ⟨rfl, u, m⟩ := h.sendList hn (x'.map (·.1)) d1
    refine ⟨_, _, rfl, rfl, .inl rfl, u, m, fun x f hl => (by cases hn.symm.trans hl; rfl), fun ⟨_, hl⟩ => (by cases hn.symm.trans hl), fun O' sv hs => ?_⟩
    unfold Helper.speak
    rw [h.node sv, hn]
    rfl
  | pass o =>
    obtain ⟨o', hn, -⟩ := Plan.map_eq_pass lk
    obtain ⟨rfl, rfl⟩ := did_pure.1 d
    refine ⟨_, _, rfl, rfl, .inr ⟨rfl, show (nodeOf O key ω pk e).Passed by rw [hn]; trivial⟩, ⟨h.reach, h.proc, h.deals⟩, .refl h.proc,
      fun x f hl => (by cases hn.symm.trans hl), fun ⟨_, hl⟩ => (by cases hn.symm.trans hl), fun O' sv hs => ?_⟩
    unfold Helper.speak
    rw [h.node sv, hn]
  | take _ =>
    obtain ⟨_, hn, -⟩ := Plan.map_eq_take lk
    exact other (fun O' sv => by unfold Helper.speak; rw [h.node sv, hn]
                                 dsimp only; generalize List.getLast? _ = z; rcases z with _ | z; rfl; cases z <;> rfl) d
  | coin _ _ =>
    obtain ⟨_, hn, -⟩ := Plan.map_eq_coin lk
    exact other (fun O' sv => by unfold Helper.speak; rw [h.node sv, hn]
                                 dsimp only; generalize List.getLast? _ = z; rcases z with _ | z; rfl; cases z <;> rfl) d
  | sealed _ _ =>
    obtain ⟨_, _, hn, -⟩ := Plan.map_eq_sealed lk
    exact other (fun O' sv => by unfold Helper.speak; rw [h.node sv, hn]
                                 dsimp only; generalize List.getLast? _ = z; rcases z with _ | z; rfl; cases z <;> rfl) d
  | stop =>
    exact other (fun O' sv => by unfold Helper.speak; rw [h.node sv, Plan.map_eq_stop lk]
                                 dsimp only; generalize List.getLast? _ = z; rcases z with _ | z; rfl; cases z <;> rfl) d
end Refine.GyreHelpedBatch.Play
