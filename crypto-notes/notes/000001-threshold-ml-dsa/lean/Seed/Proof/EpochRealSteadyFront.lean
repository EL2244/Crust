import Seed.Proof.EpochRealSteadyStep
import Seed.Proof.EpochGone
/-! # The outer layer starts the phase on enough holders, and exposes only parties whose points the session shows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World.Drift
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go Seed.Go.Drift
open Session.Real (XCall xAnswer Steady Grows Off)
variable {w : World} {c : Phase.Real.Code w.keys.keys w.Dg} {y : w.Seeds} {x : w.Fixed} {z : (sim x).Draws w.Lb}
  {g : Option (w.Run → w.U → w.Y)} {β : Type} {r : w.Run} {σ : (sim x).State w.Lb} {t : StB x}

abbrev firstOf (r : w.Run) := parties r \ Session.dom (p := w.p) r.1 r.2
variable (y) in
def Pre : w.Inner → StB x → Prop
  | .begin r v a, t => t.1.1 = none ∧ t.2.1.named = none ∧ w.p.f r.1 = w.f ∧ a = holders y t.2.2 r ∧ w.f < #a ∧
      (r, w.row v) ∈ (st y t.2.2).book.tailTests ∧ ∀ v' ≠ v, (r, w.row v') ∈ (st y t.2.2).book.tails
  | .keys (.act (.corrupt j)), t => ∀ r T, t.1.1 = some (r, T) →
      j ∈ (fr y).exposedIn (st y t.2.2).book.exposedTail r ∨ j ∈ t.2.1.keys.wiped ∨ ∃ n ∈ t.2.1.named, j ∈ n.1
  | _, _ => True
def Plain : w.Inner → Prop
  | .begin .. | .keys (.act (.corrupt _)) => False
  | .seed u => ∀ r v, u ≠ onGame (.testTail r v)
  | _ => True
variable (y) in
def Before (t : StB x) : Prop := t.1.1 = none ∧ t.2.1.named = none ∧ (st y t.2.2).book.tailTests = ∅
def After (r : w.Run) (t : StB x) : Prop := (∃ T, t.1.1 = some (r, T)) ∧ ∃ b u, t.2.1.named = some (firstOf r, b, u)

theorem host_keeps (T v) : (Frame.host false z (.keys T v) σ).2.named = σ.named ∧
    σ.keys.wiped ⊆ (Frame.host false z (.keys T v) σ).2.keys.wiped := by
  simp only [Frame.host]
  split
  · by_cases a : Frame.Taken σ v
    · rw [if_pos a]
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [Phase.Game.wiped_step]
      split
      exacts [@subset_insert _ (_) _ _, subset_rfl]
    · rw [if_neg a]
      exact ⟨rfl, subset_rfl⟩
  · exact ⟨rfl, subset_rfl⟩
theorem dn_keeps (T u L) : (ev (Frame.host false z) (dn c x T u L) σ).2.named = σ.named ∧
    σ.keys.wiped ⊆ (ev (Frame.host false z) (dn c x T u L) σ).2.keys.wiped := by
  rcases dn_shape c x u L with ⟨a, e⟩ | ⟨v, k, e, -⟩ <;> rw [e]
  exacts [⟨rfl, subset_rfl⟩, host_keeps T v]
theorem keys_after (h : After r t) (u) : After r (hB c y x z g (.keys u) t).2 ∧
    st y (hB c y x z g (.keys u) t).2.2.2 = st y t.2.2 ∧
    t.2.1.keys.wiped ⊆ (hB c y x z g (.keys u) t).2.2.1.keys.wiped := by
  obtain ⟨⟨s, L⟩, σ, xs⟩ := t
  obtain ⟨⟨T, rfl⟩, b, v, e⟩ := h
  rw [hB_keys]
  exact ⟨⟨⟨_, rfl⟩, b, v, (dn_keeps _ u L).1.trans e⟩, (eqv_point u).1.symm, (dn_keeps _ u L).2⟩
theorem erase_wipes (h : After r t) (j) : j ∈ (hB c y x z g (.keys (.act (.erase j))) t).2.2.1.keys.wiped := by
  obtain ⟨⟨s, L⟩, σ, xs⟩ := t
  obtain ⟨⟨T, rfl⟩, b, v, e⟩ := h
  rw [hB_keys]
  change j ∈ (Frame.host false z (.keys T (.erase j)) σ).2.keys.wiped
  dsimp only at e
  simp only [Frame.host, e]
  rw [if_pos (show Frame.Taken σ (.erase j) from trivial)]
  exact @mem_insert_self _ (_) _ _
theorem plain_pre {u} (h : Plain u) : Pre y u t := by
  rcases u with _ | _ | ((_ | _ | _ | _) | _ | _ | _ | _) | _ | _ | _ <;> first | trivial | exact h.elim
theorem plain_after (u t) (h : Plain u) (a : After r t) : Pre y u t ∧ After r (hB c y x z g u t).2 := by
  refine ⟨plain_pre h, ?_⟩
  cases u with
  | begin => exact h.elim
  | keys u => exact (keys_after a u).1
  | _ => exact a
theorem plain_before (u t) (h : Plain u) (a : Before y t) : Pre y u t ∧ Before y (hB c y x z g u t).2 := by
  refine ⟨plain_pre h, ?_⟩
  cases u with
  | begin => exact h.elim
  | seed u => exact ⟨a.1, a.2.1, ((st_step (steady_st _) u).2 h).trans a.2.2⟩
  | keys u =>
    obtain ⟨⟨s, L⟩, σ, xs⟩ := t
    obtain ⟨rfl, b⟩ := a
    exact ⟨rfl, b⟩
  | _ => exact a
theorem only_ask {u : w.Inner} (h : Plain u) : Only Plain (ask u) := only_call h
theorem only_seed {u : w.SeedCall} (h : ∀ r v, u ≠ onGame (.testTail r v)) : Only Plain (ask (.seed u)) := only_call h
theorem only_gather {P : w.Inner → Prop} {T d} {k : Zp → w.Back β} (h : ∀ j, Only P (k j)) : Only P (gather T d k) :=
  only_map _ (only_mapM (fun j => only_map _ (h j)) _)

theorem stand_congr {xs xs'} (e : st y xs = st y xs') (j) : stand y xs r j = stand y xs' r j := by
  rw [stand, stand, ans_game id, ans_game id, e]
theorem wp_standing : wp (hB c y x z g) (Pre y) (fun a t' => (∀ j ∈ parties r, a j = stand y t.2.2 r j) ∧
    t'.1 = t.1 ∧ t'.2.1 = t.2.1 ∧ st y t'.2.2 = st y t.2.2) (standing r) t := by
  unfold standing gather
  refine wp_map (wp_mono ?_ (wp_mapM (v := fun j b => b = (j, stand y t.2.2 r j))
    (I := fun t' => t'.1 = t.1 ∧ t'.2.1 = t.2.1 ∧ st y t'.2.2 = st y t.2.2) (fun j s b => ?_) _ ⟨rfl, rfl, rfl⟩))
  · refine fun l t' a => ⟨fun j hj => ?_, a.2⟩
    have m := mem_toList.2 hj
    have := a.1
    clear a
    generalize (parties r).toList = L at m this
    induction this with
    | nil => cases m
    | @cons i b L l e _ ih =>
      subst e
      by_cases d : i = j
      · simp [d]
      · simpa [d] using ih ((List.mem_cons.1 m).resolve_left (Ne.symm d))
  · exact ⟨trivial, congrArg (j, ·) (stand_congr b.2.2 j), b.1, b.2.1, (st_standing j).trans b.2.2⟩
theorem wp_follow (h : After r t) : wp (hB c y x z g) (Pre y) (fun _ => After r) (follow r) t := by
  refine wp_seq wp_standing fun a t₁ ⟨ha, e1, e2, e3⟩ => ?_
  have h1 : After r t₁ := ⟨e1 ▸ h.1, e2 ▸ h.2⟩
  rw [forM_append', forM_append']
  have one : ∀ (I : StB x → Prop) (J : Phase.Act Zp w.τ → StB x → Prop) u s, After r s → st y s.2.2 = st y t.2.2 →
      Pre y (.keys (.act u)) s → (∀ s', s.2.1.keys.wiped ⊆ s'.2.1.keys.wiped → I s' ∧ ∀ j, J j s → J j s') →
      J u (hB c y x z g (.keys (.act u)) s).2 → wp (hB c y x z g) (Pre y) (fun _ s' =>
        (After r s' ∧ st y s'.2.2 = st y t.2.2 ∧ I s') ∧ J u s' ∧ ∀ j, J j s → J j s')
        ((fun _ => ()) <$> ask (.keys (.act u))) s := fun I J u s a1 a2 a3 a4 a5 =>
    have k := keys_after (c := c) (y := y) (z := z) (g := g) a1 (.act u)
    ⟨a3, ⟨k.1, k.2.1.trans a2, (a4 _ k.2.2).1⟩, a5, (a4 _ k.2.2).2⟩
  refine wp_mono (fun _ t₂ b => ?_) (wp_forM (J := fun _ _ => True)
    (I := fun s => After r s ∧ st y s.2.2 = st y t.2.2 ∧ True) _ (fun u hu s b => ?_) ⟨h1, e3, trivial⟩)
  swap
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    obtain ⟨m1, m2⟩ := mem_filter.1 (mem_toList.1 hj)
    refine one _ _ _ s b.1 b.2.1 (fun r' T e => .inl ?_) (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) trivial
    obtain ⟨T', e'⟩ := b.1.1
    cases e.symm.trans e'
    rw [b.2.1]
    exact (stand_iff j).1.1 (ha j m1 ▸ m2)
  refine wp_mono (fun _ t₃ d => ?_) (wp_forM (J := fun u (s : StB x) => ∀ j, u = .erase j → j ∈ s.2.1.keys.wiped)
    (I := fun s => After r s ∧ st y s.2.2 = st y t.2.2 ∧ True) _ (fun u hu s b => ?_) b.1)
  · refine wp_mono (fun _ _ k => k.1.1) (wp_forM (J := fun _ _ => True) (I := fun s => After r s ∧
      st y s.2.2 = st y t.2.2 ∧ t₃.2.1.keys.wiped ⊆ s.2.1.keys.wiped) _ (fun u hu s b => ?_)
      ⟨d.1.1, d.1.2.1, subset_rfl⟩)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    obtain ⟨m1, m2⟩ := mem_filter.1 (mem_toList.1 hj)
    refine one _ _ _ s b.1 b.2.1 (fun r' T e => ?_) (fun _ k => ⟨b.2.2.trans k, fun _ _ => trivial⟩) trivial
    obtain ⟨T', e'⟩ := b.1.1
    cases e.symm.trans e'
    rw [b.2.1]
    have hc := (stand_iff j).2.2.1.1 (ha j m1 ▸ m2)
    by_cases ex : j ∈ (fr y).exposedIn (st y t.2.2).book.exposedTail r
    · exact .inl ex
    obtain ⟨n1, n2, e3⟩ := b.1.2
    cases hk : r.2 j with
    | none => exact .inr (.inr ⟨_, e3, mem_sdiff.2 ⟨m1, fun k => by simpa [hk] using (Session.mem_dom.1 k).2⟩⟩)
    | some k =>
      obtain ⟨π, p1, p2, p3, p4⟩ := not_not.1 fun n => ex (@mem_filter _ _ (_) _ _ |>.2 ⟨m1, k, hk, n⟩)
      have := ((steady_st (y := y) t.2.2).book.taken π (by rw [p2, p3]; exact hc)).resolve_right p1
      refine .inr (.inl (b.2.2 (d.2.1 _ (List.mem_map.2 ⟨j, mem_toList.2 (mem_filter.2 ⟨m1, ?_⟩), rfl⟩) j rfl)))
      rw [ha j m1]
      exact (stand_iff j).2.1.2 ⟨π, this, p2, p3, p4 ▸ hk⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    refine one _ (fun u s => ∀ j, u = .erase j → j ∈ s.2.1.keys.wiped) (.erase j) s b.1 b.2.1 trivial
      (fun _ k => ⟨trivial, fun _ a i e => k (a i e)⟩) fun i e => ?_
    cases e
    exact erase_wipes b.1 j

variable (y) in
def Held (s : Option w.Run × Bool) (t : StB x) : Prop := (s.1 = none → Before y t) ∧ ∀ r, s.1 = some r → After r t
variable {N B B' L : ℕ} {ε η η' γ : ℝ} (hw : w.Ok N B B' L ε η η' γ)
include hw
theorem wp_start {u n} (h : Before y t) :
    wp (hB c y x z g) (Pre y) (fun a => Held y a.2) (front (.start r u) (none, n)) t := by
  have stop : ∀ {t' : StB x}, Before y t' → Held y (none, n) t' := fun a => ⟨fun _ => a, nofun⟩
  simp only [front]
  split_ifs with c1
  · exact stop h
  refine wp_seq wp_standing fun a t₁ ⟨ha, e1, e2, e3⟩ => ?_
  have ea : {j ∈ parties r | (a j).2.2.2 = true} = holders y t.2.2 r :=
    filter_congr fun j hj => by rw [ha j hj, (stand_iff j).2.2.2]
  rw [ea]
  split_ifs with c2
  · exact stop ⟨e1 ▸ h.1, e2 ▸ h.2.1, e3 ▸ h.2.2⟩
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt (not_le.1 c2))
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hi).2
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (Session.Real.kept_mem (steady_st t.2.2) hk).2
  have sub : (st y (onGame (.testTail r (w.row u)) :: t₁.2.2)).book.tailTests ⊆ {(r, w.row u)} := by
    rw [st_test, e3]
    simp only [Session.Frame.Book.step, Session.Frame.Book.move]
    split_ifs <;> simp [h.2.2]
  refine ⟨trivial, ?_⟩
  change wp _ _ _ (if Option.join (ans y t₁.2.2 (onGame (.testTail r (w.row u)))) = none then _ else _)
    (t₁.1, t₁.2.1, onGame (.testTail r (w.row u)) :: t₁.2.2)
  rw [ans_test, e3, hD, Option.bind_some, Option.join_some]
  by_cases c3 : (r, w.row u) ∈ (st y (onGame (.testTail r (w.row u)) :: t₁.2.2)).book.tailTests
  swap
  · rw [if_neg c3, if_pos rfl]
    exact stop ⟨e1 ▸ h.1, e2 ▸ h.2.1, eq_empty_of_forall_notMem fun v a => c3 (mem_singleton.1 (sub a) ▸ a)⟩
  rw [if_pos c3, if_neg nofun]
  refine wp_seq (wp_forM (J := fun v (s : StB x) => (r, w.row v) ∈ (st y s.2.2).book.tails)
    (I := fun s : StB x => s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ (st y s.2.2).mem = (st y t.2.2).mem ∧
      (st y s.2.2).book.tailTests = {(r, w.row u)}) _
    (fun v hv s b => ?_) ⟨e1, e2, by rw [st_test, e3], sub.antisymm (singleton_subset_iff.2 c3)⟩) fun _ s b => ?_
  · refine ⟨trivial, ?_⟩
    change (s.1 = _ ∧ s.2.1 = _ ∧ (st y (onGame (.tail r (w.row v)) :: s.2.2)).mem = _ ∧
      (st y (onGame (.tail r (w.row v)) :: s.2.2)).book.tailTests = _) ∧
      _ ∈ (st y (onGame (.tail r (w.row v)) :: s.2.2)).book.tails ∧
      ∀ j, _ → _ ∈ (st y (onGame (.tail r (w.row v)) :: s.2.2)).book.tails
    rw [st_tail]
    have k := Session.Real.steady_grows (st y s.2.2).book (.tail r (w.row v))
    refine ⟨⟨b.1, b.2.1, b.2.2.1, (k.2.2.2 nofun).trans b.2.2.2⟩, (steady_st s.2.2).book.tail ?_, fun j a => k.2.1 a⟩
    rw [b.2.2.2, mem_singleton]
    exact fun e => (mem_erase.1 (mem_toList.1 hv)).1 (hw.row.1 (congrArg Prod.snd e))
  have t1 : (r, w.row u) ∈ (st y s.2.2).book.tailTests := by rw [b.1.2.2.2]; exact mem_singleton_self _
  have t2 : ∀ v ≠ u, (r, w.row v) ∈ (st y s.2.2).book.tails := fun v a => b.2.1 v (by simp [a])
  have s1 : s.1.1 = none := b.1.1 ▸ h.1
  have s2 : s.2.1.named = none := b.1.2.1 ▸ h.2.1
  refine ⟨⟨s1, s2, not_not.1 (not_or.1 (not_or.1 (not_or.1 c1).2).2).1, ?_, not_le.1 c2, t1, t2⟩, ?_⟩
  · exact filter_congr fun j _ => by unfold Session.Real.kept; rw [b.1.2.2.1]
  obtain ⟨T, xs', -, -, e⟩ := hB_begin (c := c) (z := z) (g := g) (σ := s.2.1) (a := holders y t.2.2 r) (s := s.1) t1 t2
  change wp _ _ _ (follow r >>= fun _ => pure (true, some r, n))
    (hB c y x z g (.begin r u (holders y t.2.2 r)) (s.1, s.2.1, s.2.2)).2
  rw [e]
  refine wp_seq (wp_follow (r := r) ⟨⟨T, congrArg (· <|> some (r, T)) s1⟩, _, u,
    congrArg Frame.State.named (if_pos s2)⟩) fun _ _ a => ?_
  exact ⟨nofun, fun _ e => by cases e; exact a⟩
theorem wp_front (u s t) (h : Held y s t) : wp (hB c y x z g) (Pre y) (fun a => Held y a.2) (front u s) t := by
  obtain ⟨s, n⟩ := s
  have plain : ∀ {β} {q : w.Back β}, Only Plain q → ∀ {t}, Held y (s, n) t →
      wp (hB c y x z g) (Pre y) (fun _ => Held y (s, n)) q t := fun o _ a => wp_only (P := Plain)
    (h := hB c y x z g) (Pre := Pre y) (I := Held y (s, n)) (fun u t p a =>
      ⟨plain_pre p, fun e => (plain_before u t p (a.1 e)).2, fun r e => (plain_after u t p (a.2 r e)).2⟩) o a
  cases u with
  | seed u =>
    simp only [front]
    split_ifs with b
    · exact h
    refine wp_seq (plain (only_seed fun r v e => b (by subst e; trivial)) h) fun _ t a => ?_
    cases s with
    | none => exact a
    | some r => exact wp_seq (wp_follow (a.2 r rfl)) fun _ _ k => ⟨nofun, fun _ e => by cases e; exact k⟩
  | start r u =>
    cases s with
    | none => exact wp_start hw (h.1 rfl)
    | some r' => simp only [front]; rw [if_pos (.inl nofun)]; exact h
  | round j i sg k =>
    cases s with
    | none => exact h
    | some r =>
      refine wp_seq (plain (only_gather fun j => ?_) h) fun _ _ a => wp_seq (plain ?_ a) fun o _ a =>
        wp_seq (plain ?_ a) fun _ _ a => a
      · split <;> first | exact only_map _ (only_seed nofun) | trivial
      · exact only_ask trivial
      · rcases (o : Option (Option (Option _))).join.join with _ | m
        · trivial
        · simp only [Option.map_some, Option.getD_some, signPost]
          split
          exacts [only_seed nofun, only_map _ (only_ask trivial), trivial]
  | fix i sg =>
    cases s with
    | none => exact h
    | some r =>
      refine wp_seq (plain (only_gather fun j => ?_) h) fun _ _ a =>
        wp_seq (plain (only_gather fun j => ?_) a) fun _ _ a => ?_
      · exact only_seed nofun
      · exact only_seed nofun
      split_ifs
      · refine wp_seq (plain ?_ a) fun _ _ a => ⟨nofun, a.2⟩
        exact only_map _ (only_ask trivial)
      · exact ⟨nofun, a.2⟩
  | look u =>
    simp only [front]
    split_ifs with b
    · exact h
    · refine wp_map (plain (only_ask ?_) h)
      rcases u with _ | _ | _ | _ | _ <;> first | trivial | exact absurd rfl b
  | phaseSeed π =>
    refine wp_seq (plain ?_ h) fun _ _ a => ?_
    · exact only_seed nofun
    split_ifs
    · refine wp_map (plain ?_ a)
      exact only_ask trivial
    · exact a
  | «seal» u =>
    refine wp_map (plain ?_ h)
    exact only_ask trivial
theorem wp_inner (𝒜 : w.Adversary) (L₀) :
    wp (hB c y x z g) (Pre y) (fun _ _ => True) (inner 𝒜) ((none, L₀), {}, []) :=
  wp_map (wp_serve (wp_front hw) 𝒜 ⟨fun _ => ⟨rfl, rfl, rfl⟩, nofun⟩)
end Seed.EpochReal.World.Drift
