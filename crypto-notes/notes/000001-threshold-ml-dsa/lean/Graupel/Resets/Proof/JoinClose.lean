import Graupel.Resets.Proof.JoinSend
/-! # The join under copies: the last message -/
noncomputable section
namespace Graupel.Resets.Wide.Scene
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law run_response run_lock)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low Tossed)
variable {E : Evaluator} {G : Scene E} {m : Memory E}

/-- The list of released messages after a step that may give a lock. -/
def freedAt (G : Scene E) (m : Memory E) (c : Prop) (z : Spot E) (l' : Fin P4) : List Bytes :=
  if c ∧ ∀ k ∈ G.hon z.W.toFixed, ∃ y ∈ m.live { z with j := k }, frees G.P G.dealt y l' then z.W.μ :: m.freed else m.freed
theorem note_left {c : Prop} [Decidable c] {z l'} :
    (if c then G.codeL.note G.P m z l' else m) = { m with freed := G.freedAt m c z l' } := by
  unfold Code.note freedAt
  by_cases q : c <;> by_cases q' : ∀ k ∈ G.hon z.W.toFixed, ∃ y ∈ m.live { z with j := k }, frees G.P G.dealt y l'
  · rw [if_pos q, if_pos (And.intro q q')]; exact if_pos q'
  · rw [if_pos q, if_neg fun d : c ∧ _ => q' d.2]; exact if_neg q'
  all_goals rw [if_neg q, if_neg fun d => q d.1]
theorem note_right {c : Prop} [Decidable c] {z l'} : (if c then G.codeR.note G.P m z l' else m) =
    { m with freed := (if c then G.codeR.note G.P m z l' else m).freed } := by
  unfold Code.note; split_ifs <;> rfl
theorem freed_sub {c z l'} : m.freed ⊆ G.freedAt m c z l' := by
  unfold freedAt; split_ifs; exacts [List.subset_cons_self .., List.Subset.refl _]

set_option maxHeartbeats 800000 in
theorem goal_close (p v') : G.Goal (.close p v') := fun m w s t l z => by
  simp only [Code.serve, freed_live]
  split
  · exact z.no _
  swap; · exact z.no _
  rename_i y l' n e ev
  refine J.ite Iff.rfl (fun g => J.ite Iff.rfl (fun _ => z.spoiled _) fun free => ?_) fun _ => z.no _
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := live_data e
  obtain ⟨⟨j, str, B, a, b⟩, W, o, c⟩ := y
  obtain ⟨j', W', o', a'⟩ := p
  dsimp only at d1 d2 d3 d4 d5 ev; subst d1 d2 d3 d4 d5
  set y : Live E := ⟨⟨j, str, W.toFixed, a, b⟩, W, o, c⟩
  set xz := y.onResponse G.P v'; set xl := y.onLock G.P v' l'
  let b₁ := G.sent m.book xz j
  let fr := G.freedAt m (m.Last G.P xl j) ⟨j, W, o, a⟩ l'
  let next (v : LockShare × ResponseShare) : Memory E :=
    { (m.send G.P xz j).send G.P xl j with closed := update m.closed (⟨j, W, o, a⟩, v') (some v), freed := fr }
  have st (v) : Step G.P m (next v) := .close v fr n e ev g (fun q => free (.inl q)) (fun q => free (.inr q)) freed_sub
  have r := z.good.grows (st 0); have g' := z.good.step (st 0)
  have jH : j ∈ G.hon W.toFixed := z.good.honest e
  have ne : xl ≠ xz := nofun
  have same : b₁.sent xl = m.book.sent xl := (Book.send_sent ..).trans (if_neg ne)
  have fresh (x) (k : x = xz ∨ x = xl) (q : m.Closed G.P x) : False := by
    rcases k with rfl | rfl
    · obtain ⟨_, -, -, d⟩ := (z.good.pads.sent _ _ (q.2 jH)).2; exact nomatch n ▸ d
    · obtain ⟨_, -, _, -, -, d⟩ := (z.good.pads.sent _ _ (q.2 jH)).2; exact nomatch n ▸ d
  have back {x : Input E} (k : x.masked = .response) (c : (next 0).Closed G.P x) : Memory.Closed G.P { m with book := b₁ } x :=
    closed_send (by rintro rfl; cases k) rfl c
  obtain ⟨t₁, law₁, k₁, kl⟩ : ∃ t₁, (m.Last G.P xz j → lawWith G.right (total G.P { m with freed := l } xz) t =
        .pure (∑ k ∈ G.P.among xz, G.worth m xz k, t₁)) ∧
      let t' := if m.Last G.P xz j then t₁ else t
      G.After (next 0) s.tossed t t' ∧ t'.1.locked = t.1.locked := by
    by_cases c : m.Last G.P xz j
    swap
    · refine ⟨t, (absurd · c), ?_⟩
      rw [if_neg c]
      refine ⟨⟨rfl, rfl, z.flags.grows r (fun _ _ => id) rfl fun x k q => closed_send ?_ rfl (back k q)⟩, rfl⟩
      rintro rfl; exact c ((last_closed (m' := { m with book := b₁ }) rfl).1 (back k q))
    have cl := (last_closed (m' := { m with book := b₁ }) rfl).2 c
    have gr := Book.grows_send (name := Falls.Wide.Input.name G.P) (set := G.P.among) b₁ xl j
    obtain ⟨t₁, a1, a2, a3⟩ := closing_response (M := { m with freed := l }) z g' r (fun _ => rfl) rfl
      ⟨gr.seen cl.1, cl.2.trans (gr.sent _ cl.1)⟩ (fresh _ (.inl rfl))
      (fun x k q => (Classical.em _).imp id fun d => closed_send d rfl (back k q)) rfl
    exact ⟨t₁, fun _ => a3, by rw [if_pos c]; exact ⟨a1, a2⟩⟩
  generalize ht : (if m.Last G.P xz j then t₁ else t) = t' at k₁ kl
  obtain ⟨t₂, law₂, k₂⟩ : ∃ t₂, (m.Last G.P xl j → lawWith G.right (total G.P { m with freed := l } xl) t' =
        .pure (∑ k ∈ G.P.among xl, G.worth m xl k, t₂)) ∧ G.After (next 0) s.tossed t (if m.Last G.P xl j then t₂ else t') := by
    by_cases c : m.Last G.P xl j
    swap; · exact ⟨t, (absurd · c), by rwa [if_neg c]⟩
    have cl : (next 0).Closed G.P xl := (last_closed (b := b₁) rfl).2 (same ▸ c)
    obtain ⟨t₂, a1, a2⟩ := closing_lock (M := { m with freed := l }) z g' r (fun _ => rfl) k₁ cl
      (fun q => not_given g' r cl (fresh _ (.inr rfl)) (z.flags.locked _ (kl ▸ q))) fun q => by
        rw [ev] at q
        have e : fr = W.μ :: m.freed := if_pos ⟨c, q⟩
        show W.μ ∈ fr
        rw [e]; exact List.mem_cons_self
    exact ⟨t₂, fun _ => a2, by rwa [if_pos c]⟩
  have wz : G.worth m xz j = (0, 0, 0, y.responseV G.top G.coins G.P.toSetting (G.κ.2 j) v' l') := by
    simp only [worth, xz, Falls.Wide.Live.onResponse, y, e, ev]; rfl
  have wl : G.worth m xl j = (0, 0, y.lockV G.top G.coins G.P.toSetting (G.κ.2 j) v' l', 0) := by
    simp only [worth, xl, Falls.Wide.Live.onLock, y, e, ev]; rfl
  have e0 := z.tied.book ▸ z.good.pads.marked
  have e1 := z.tied.book ▸ z.good.pads.out
  refine J.map (mid := fun a b t' => a.1 = b.1 ∧ ∀ v, G.Inv (next v) a.2 b.2 t')
    (J.left (run_response G.left_top (fun z _ => G.left_read z) rfl ..) (J.bind (J.send (M := { m with freed := l }) (v := G.worth m xz) e0 e1
      (by rw [z.tied.book]) fun c => ⟨jH, fun k q => z.tied.inner xz nofun k (c q), law₁ c⟩) ?_)) fun a b _ q => .inr ?_
  swap
  · dsimp only
    rw [note_left, note_right, q.1]
    exact ⟨rfl, ⟨_, rfl⟩, q.2 _⟩
  rintro ⟨p₁, _⟩ ⟨_, _⟩ _ ⟨u₁, rfl, rfl, rfl, rfl⟩
  erw [ht]
  refine J.left (run_lock G.left_top (fun z _ => G.left_read z) rfl ..) (J.bind (J.send (M := { m with freed := l }) (v := G.worth m xl)
    ((Book.send_marked ..).trans e0) (touch_none e0 e1 _) (by rw [z.tied.book]; exact same) fun c => ⟨jH, fun k q => ?_, law₂ c⟩) ?_)
  · show update s.inner xz _ xl k = _ + update w.pads.2.2 xz _ xl k
    rw [update_of_ne ne, update_of_ne ne]; exact z.tied.inner xl nofun k (c q)
  rintro ⟨p₂, _⟩ ⟨_, _⟩ _ ⟨u₂, rfl, rfl, rfl, rfl⟩
  refine .ret ⟨by rw [wz, wl]; rfl, fun v => ?_⟩
  exact z.pads (st v) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl (by rw [z.tied.book]; rfl)
    (inner_send (v := G.worth m) (inner_send (v := G.worth m) z.tied.inner)) k₂.1 k₂.2.1 { k₂.2.2 with }
end Graupel.Resets.Wide.Scene
