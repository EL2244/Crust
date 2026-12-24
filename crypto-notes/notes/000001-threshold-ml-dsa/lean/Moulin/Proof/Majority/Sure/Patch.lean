import Moulin.Proof.Majority.Sure.Books
import Moulin.Proof.Majority.Sure.Sim
open Moulin.Proof Moulin.Proof.Real.Firm.Scribe MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join hiding serve_call
open Moulin.Proof.FirmUp (Book Plea Entry noting)
open Moulin.Proof.Real.Firm.Scribe (Sure Only serve_call serve_map serve_bind low mid bare Left gate_noting)
open Moulin.Proof.Box (X)
variable {G : Setup} (D : Owed) (s : State G) {x : Call G} {a b : Request G} {c r : ℕ} {j : Party G} {κ K : Tally G} {l : Book}

theorem patch_member : (patch D s).place = s.place := rfl
theorem patch_runs : (patch D s).runs = s.runs := rfl
def onTry (o : Option (Msg × State G)) : Option (Msg × State G) := o.map fun p => (p.1, patch D p.2)
theorem ite_try {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a a' : Msg × State G} (h : p ↔ q) (e : a' = (a.1, patch D a.2)) :
    (if p then some a' else none) = onTry D (if q then some a else none) := by
  subst e
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq)]; rfl
  · rw [if_neg hq, if_neg (mt h.1 hq)]; rfl
theorem patch_after (r j u L y yq) (k : Then G) : (patch D s).after r j u L y yq k = onTry D <$> s.after r j u L y yq k := by
  cases k with
  | rho dq db tie tee => simp only [State.after, _root_.map_bind, map_pure]; rfl
  | tee rho g dq yq => exact congrArg pure (ite_try D Iff.rfl rfl)
  | serve d dw pool => rfl
  | weights d dq db tie => simp only [State.after, _root_.map_bind, map_pure]; rfl
  | tie g dq => exact congrArg pure (ite_try D Iff.rfl rfl)
theorem patch_begin (h : D s.requests.length = none) (r j u key L d dw pool ts m) :
    (patch D s).begin r j u key L d dw pool ts m = onTry D <$> s.begin r j u key L d dw pool ts m := by
  unfold State.begin
  dsimp only [patch]
  generalize (if lead u.parties = some j then #ts else 0) = n
  split_ifs with hc
  · simp only [_root_.map_bind, map_pure]
    refine bind_congr fun _ => congrArg pure ?_
    simp [onTry, patch, h, State.put, List.mapIdx_append]
  · rfl
theorem patch_step (h : D s.requests.length = none) (r j u x) : (patch D s).step r j u x = onTry D <$> s.step r j u x := by
  unfold State.step
  dsimp only [patch_member]
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrArg pure (ite_try D Iff.rfl rfl)
  · show ite _ _ _ = _
    split_ifs with h h' h'
    exacts [patch_after .., absurd h h', absurd h' h, rfl]
  · exact congrArg pure (ite_try D Iff.rfl rfl)
  · exact patch_begin D s h ..
  all_goals rfl
theorem patch_follow (r j u L) : (patch D s).follow r j u L = onTry D <$> s.follow r j u L := by
  unfold State.follow
  dsimp only [patch_member]
  split
  · show ite _ _ _ = _
    split_ifs with h h' h'
    · simp only [_root_.map_bind, map_pure]; rfl
    exacts [absurd h h', absurd h' h, rfl]
  · exact congrArg pure (ite_try D Iff.rfl rfl)
  · rfl
theorem patch_wave (c) (b : Request G) : patch D (s.request c b) = (patch D s).request c ((D c).elim b fun w => closed w.1 b) := by
  simp only [patch, State.request, List.mapIdx_set]
theorem patch_turn (h : D c = none) (u a x) : (patch D s).turn u c a x = onTry D <$> s.turn u c a x := by
  have w (b : Request G) : (patch D s).request c b = patch D (s.request c b) := by rw [patch_wave, h]; rfl
  unfold State.turn
  dsimp only
  split
  · simp only [_root_.map_bind, map_pure]
    refine bind_congr fun _ => congrArg pure ?_
    split_ifs <;> simp only [State.padded, w] <;> rfl
  · simp only [State.padded, w]; rfl
  · simp only [w]; rfl
  · rfl
theorem patch_inRun (r) {f f' : Run G → X (Option (Msg × State G))} (h : ∀ u, f' u = onTry D <$> f u) :
    (patch D s).inRun r f' = (fun o => (o.1, patch D o.2)) <$> s.inRun r f := by
  unfold State.inRun State.tried
  dsimp only [patch_runs]
  rcases e : s.runs[r]? with _ | u
  · rfl
  · simp only [Option.elim_some, h u, Functor.map_map]
    exact congrArg (· <$> f u) (funext fun o => by cases o <;> rfl)
theorem patch_answer (h : D s.requests.length = none) (hx : Easy D x ∨ (∃ c y, x = .turn c y ∧ D c = none)) (hl : x ≠ .look) :
    Box.answer x (patch D s) = (fun o => (o.1, patch D o.2)) <$> Box.answer x s := by
  cases x with
  | ora z => rfl
  | look => exact (hl rfl).elim
  | toss ρ v =>
    simp only [Box.answer, State.toss]
    by_cases c : s.tosses.length < G.coins
    · rw [if_pos c, if_pos (show (patch D s).tosses.length < _ from c)]; rfl
    · rw [if_neg c, if_neg (show ¬ (patch D s).tosses.length < _ from c)]; rfl
  | net r j x => exact patch_inRun _ _ _ fun u => patch_step D s h ..
  | relay r j L => exact patch_inRun _ _ _ fun u => patch_follow ..
  | turn c y =>
    have hc : D c = none := by
      rcases hx with hx | ⟨_, _, e, hc⟩
      · cases y <;> first | exact hx | exact hx.elim
      · cases e; exact hc
    simp only [Box.answer, State.inRequest, patch_at, hc]
    rcases s.requests[c]? with _ | a
    exacts [rfl, patch_inRun _ _ _ fun u => patch_turn D s hc ..]
  | unpad c =>
    simp only [Box.answer, State.inRequest, patch_at]
    rcases s.requests[c]? with _ | a
    · rfl
    have e : ((D c).elim a fun w => closed w.1 a).run = a.run := by cases D c <;> rfl
    simp only [Option.map_some, Option.elim_some, e]
    refine patch_inRun _ _ _ fun u => congrArg pure ?_
    have w (b : Request G) := patch_wave D s c b
    cases e : D c <;> simp only [e, Option.elim] at w ⊢ <;> unfold State.unpad <;> (try dsimp only [closed]) <;> split <;>
      first | (refine ite_try D Iff.rfl ?_; dsimp only; rw [w]; try rfl) | rfl
  | _ => rcases hx with hx | ⟨_, _, e, _⟩ <;> first | exact hx.elim | cases e
theorem patch_gate (rid a u out) : (Join.translate (.gate rid a u out)).serve Box.answer (patch D s) =
    (fun o => (o.1, patch D o.2)) <$> (Join.translate (.gate rid a u out)).serve Box.answer s := by
  unfold Join.translate
  dsimp only
  split
  · rw [Real.Firm.Scribe.serve_call, Real.Firm.Scribe.serve_call, Box.answer, Box.answer, show (patch D s).canKeygen _ = s.canKeygen _ from rfl]
    rcases s.canKeygen _ with _ | ⟨h, o⟩
    · rfl
    · simp only [_root_.map_bind, map_pure]; rfl
  · split_ifs
    swap; · rfl
    rw [Real.Firm.Scribe.serve_call, Real.Firm.Scribe.serve_call, Box.answer, Box.answer, show (patch D s).canBatch _ _ _ _ = s.canBatch _ _ _ _ from rfl]
    rcases s.canBatch _ _ _ _ with _ | ⟨h, o⟩
    · rfl
    · simp only [_root_.map_bind, map_pure]; rfl
  · split_ifs
    swap; · rfl
    rw [Real.Firm.Scribe.serve_call, Real.Firm.Scribe.serve_call, Box.answer, Box.answer, show (patch D s).canReshare _ _ _ = s.canReshare _ _ _ from rfl]
    rcases s.canReshare _ _ _ with _ | ⟨h, o⟩
    · rfl
    · simp only [_root_.map_bind, map_pure]; rfl
theorem look_patch : (patch D s).look = (s.look.1, ahead D s.look.2.1, s.look.2.2) := by
  refine congrArg (fun l => (_, l, _)) (List.ext_getElem? fun c => ?_)
  simp only [List.getElem?_map, patch_at, ahead, State.look, List.getElem?_mapIdx, Option.map_map]
  exact congrArg (Option.map · _) (funext fun a => by dsimp only [comp]; cases D c <;> rfl)
variable {D s}
theorem led_patch (h : D c = none) : (patch D s).led c = s.led c := by
  simp only [State.led, patch_at, h, Option.elim_none, Option.map_id']; rfl
theorem Books.fresh (B : Books D κ K s l) (h : s.requests.length ≤ c) : D c = none := by
  rcases e : D c with _ | ⟨y, p⟩
  · rfl
  obtain ⟨u, b, ts, h1, -⟩ := B.owed c y p e
  exact absurd (List.getElem?_eq_some_iff.1 (KeepWave.led_iff.1 h1).1).1 (not_lt.2 h)
theorem wipe_adds (hx : Easy D x) {l l' : Book} (h : wipe l = wipe l') (v s₁ s₂) :
    wipe (FirmUp.adds x v (patch D s) s₁ l) = wipe (FirmUp.adds x v s s₂ l') := by
  unfold FirmUp.adds
  split
  · rw [led_patch hx]
    split
    · split
      · simp only [wipe, List.map_append] at h ⊢; rw [h]
      · exact h
    · exact h
  · exact hx.elim
  · exact h
theorem noting_sim {z z'} (h : Low D κ K z z') (hx : Easy D x) (hl : x ≠ .look) :
    Sim (fun r r' => r.1 = r'.1 ∧ Low D κ K r.2 r'.2 ∧ Went x z'.1 r'.2.1) (noting Box.answer FirmUp.adds x z)
      (noting Box.answer FirmUp.adds x z') := by
  obtain ⟨s₀, l⟩ := z
  obtain ⟨rfl, h2, B⟩ := h
  rw [noting, noting, patch_answer D _ (B.fresh le_rfl) (.inl hx) hl, Functor.map_map]
  exact .same ((B.step hx).mono fun r k => ⟨rfl, ⟨rfl, wipe_adds hx h2 .., k.1⟩, k.2⟩)
end MoulinUnaided.Whole.StrongWin
