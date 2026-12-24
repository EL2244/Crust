import Glaze.Game.Quantum.Proof.Pool.PartedTabs
import Glaze.Game.Quantum.Proof.Pool.PartedLists
/-! # Points under seeds: the steps outside the draw of seeds -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Common.Hop (Keyed.Call Keyed.Cell Keyed.Call.Reply Keyed.Cell.Ans Keyed.Cell.law)
open Finset hiding image
open Hybrid (PadOp Rest)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr m : ℕ}

/-- The bureau with no listed seed and no value under a seed. -/
def strip (b : Bureau Γ) : Bureau Γ := { b with written := fun z => if seedOf z = none then b.written z else none, seeds := ∅ }
/-- What the draws of seeds from number c on may still cost. -/
def rest (m c : ℕ) : ℝ≥0∞ := (∑ j ∈ Ico c m, j : ℕ) / 2 ^ 512
theorem rest_step {c : ℕ} (l : c < m) : rest m (c + 1) + c / 2 ^ 512 = rest m c := by
  rw [rest, rest, sum_eq_sum_Ico_succ_bot l, Nat.cast_add, ENNReal.add_div, add_comm]
/-- The desk over the late box and the bureau of level 6, while no flag of that level is up. -/
structure Step (top : ℕ) (e : ℝ≥0∞) (n : ℕ) (w : Scene Γ) (s : (Bureau Γ × ℕ) × Box V Γ m) (s' : Bureau Γ × Tab (Ground (Γ := Γ) V)) : Prop where
  same : s.1.1 = strip s'.1
  tabs : Tabs s.1.2 s'.1.written s'.1.seeds s.2 s'.2
  sound : Sound top n s.1.2 w s'.1
  pays : n / 2 ^ 248 + rest m s.1.2 ≤ e
variable {ν : (z : Z) → PMF (V z)} {a : Box V Γ m} {t : Tab (Ground (Γ := Γ) V)} {e : ℝ≥0∞} {top n c : ℕ} {w w' : Scene Γ} {b : Bureau Γ}
  {W : Tab (Ora₂.Ans (Γ := Γ))} {S : Set Dig}
theorem twins_mono {J J' : ℝ≥0∞ → Box V Γ m → Tab (Ground (Γ := Γ) V) → Prop} {f f'} (h : (hosts ν m).Twins (α := α) J e f a f' t)
    (i : ∀ e a t, J e a t → J' e a t) : (hosts ν m).Twins (C := Cell₂ Γ) (T := Label Γ × Dig) (Y := Dig) J' e f a f' t :=
  h.imp (fun u => ⟨u.1, i _ _ _ u.2⟩) fun ⟨g, g', u, u', v⟩ => ⟨g, g', u, u', v.mono fun _ _ _ r => ⟨r.1, i _ _ _ r.2⟩⟩
/-- A simulation keeps a lower bound on the error that costs nothing. -/
theorem sim_keep {β : Type} {Rel : α × Box V Γ m → β × Tab (Ground (Γ := Γ) V) → Prop} {p : On Γ (Both V Γ m) α} {p' : Work V Γ β}
    (h : (hosts ν m).Sim (fun _ => Rel) 0 p a p' t) : (hosts ν m).Sim (fun e' r r' => Rel r r' ∧ e' = e) e p a p' t := fun D d F F' one good le => by
  have := h D d F (fun r => F' r + e) one good fun e' x a y t d r => (le e x a y t d ⟨r, rfl⟩).trans le_self_add
  rwa [add_zero, mean_add_const] at this
theorem twins_keep {J : Box V Γ m → Tab (Ground (Γ := Γ) V) → Prop} {f : On Γ (Both V Γ m) α} {f'} (h : (hosts ν m).Twins (fun _ => J) 0 f a f' t) :
    (hosts ν m).Twins (fun e' a t => J a t ∧ e' = e) e f a f' t :=
  h.imp (fun u => ⟨u.1, u.2, rfl⟩) fun ⟨g, g', u, u', v⟩ => ⟨g, g', u, u', (sim_keep (e := e) v).mono fun _ _ _ r => ⟨r.1.1, r.1.2, r.2⟩⟩
theorem twins_commitment (h : Tabs c W S a t) (s : Lists Γ) (l x salt) : (hosts ν m).Twins (fun _ a t => Tabs c W S a t) e
    ((lifted (s.commitment l x salt)).via route) a (lifted (s.commitment l x salt)) t := by
  unfold Lists.commitment
  dsimp only
  cases (s.opened l).filter (·.1 = salt) with
  | none => exact .inl ⟨⟨_, id, rfl, rfl⟩, h⟩
  | some y => rw [Option.elim_some]; split_ifs; exacts [.pure _ h, .inl ⟨⟨_, id, rfl, rfl⟩, h⟩]
theorem twins_read (h : Tabs c b.written b.seeds a t) (z : Ora₂ Γ) : (hosts ν m).Twins (fun _ a t => Tabs c b.written b.seeds a t) e
    ((lifted ((strip b).read z)).via route) a (lifted (b.read z)) t := by
  have root (z : Ora₂ Γ) (u : seedOf z = none) : (hosts ν m).Twins (fun _ a t => Tabs c b.written b.seeds a t) e
      ((lifted (((strip b).written z).elim (if ∃ x ∈ seedOf z, x ∈ (strip b).seeds then mine₂ (.inr z) else mine₂ (.inl (.inr z))) pure)).via route) a
      (lifted ((b.written z).elim (if ∃ x ∈ seedOf z, x ∈ b.seeds then mine₂ (.inr z) else mine₂ (.inl (.inr z))) pure)) t := by
    simp only [strip, u, if_true, Option.not_mem_none, false_and, exists_false, if_false]
    cases b.written z
    exacts [h.ground (g := one z) u nofun, .pure _ h]
  have leg (x : Leg Γ) (n : Dig) : (hosts ν m).Twins (fun _ a t => Tabs c b.written b.seeds a t) e
      ((lifted (((strip b).written (x.point n)).elim (if ∃ y ∈ seedOf (x.point n), y ∈ (strip b).seeds then mine₂ (.inr (x.point n))
        else mine₂ (.inl (.inr (x.point n)))) pure)).via route) a
      (lifted ((b.written (x.point n)).elim (if ∃ y ∈ seedOf (x.point n), y ∈ b.seeds then mine₂ (.inr (x.point n))
        else mine₂ (.inl (.inr (x.point n)))) pure)) t := by
    have l : (lifted (V := V) (mine₂ (.inl (.inr (x.point n))))).via route = Extract.lift (asked (m := m) x n) :=
      (via_call ..).trans (congrArg Extract.lift (below_point x n))
    simp only [strip, x.seed, reduceCtorEq, if_false, Set.mem_empty_iff_false, and_false, exists_false, Option.elim_none, l, Option.mem_def,
      Option.some.injEq, exists_eq_left']
    have := h.point (ν := ν) (e := e) x n
    refine .inr ⟨_, (b.written (x.point n)).elim (if n ∈ b.seeds then call (two (x.point n)) else call (one (x.point n))) pure, rfl, ?_, ?_⟩
    · cases b.written (x.point n)
      · simp only [Option.elim_none]; split_ifs <;> rfl
      · rfl
    · convert this using 1
      cases b.written (x.point n)
      · simp only [Option.elim_none]; split_ifs <;> rfl
      · rfl
  cases z
  case tossCommit => exact twins_commitment h b.toLists ..
  case checkCommit => exact twins_commitment h b.toLists ..
  case shareCommit => exact twins_commitment h b.toLists ..
  case link n => exact leg .link n
  case tossOut n i k => exact leg (.tossOut i k) n
  case weights n k => exact leg (.weights k) n
  case view s n l => exact leg (.view s l) n
  all_goals exact root _ rfl
theorem twins_session (h : Tabs c W S a t) (z : Ora Γ) : (hosts ν m).Twins (fun _ a t => Tabs c W S a t) e
    ((Bureau.session z).via route) a (Bureau.session z) t := by
  cases z <;> exact h.ground trivial nofun
variable {s : Bureau Γ × ℕ}
theorem Step.twins (j : Step top e n w (s, a) (b, t)) {f : On Γ (Both V Γ m) α} {f'}
    (h : (hosts ν m).Twins (fun _ a t => Tabs s.2 b.written b.seeds a t) 0 f a f' t) : (hosts ν m).Twins (fun e a t => Step top e n w (s, a) (b, t)) e f a f' t :=
  twins_mono (twins_keep (e := e) h) fun _ _ _ u => ⟨j.same, u.1, j.sound, u.2 ▸ j.pays⟩
/-- Fields that the relation does not read may change alike. -/
theorem Step.same' (j : Step top e n w (s, a) (b, t)) {b₀ b' : Bureau Γ} (u : b₀ = strip b') (e₁ : b'.toLists = b.toLists) (e₂ : b'.salts = b.salts)
    (e₃ : b'.listed = b.listed) : Step top e n w ((b₀, s.2), a) (b', t) := ⟨u, e₁ ▸ j.tabs, j.sound.same e₁ e₂ e₃, j.pays⟩
theorem zero_rare : Common.mean (Common.unif B32) (fun r => ind (∀ k : Fin 32, k ≠ 0 → (r k : ℕ) = 0)) ≤ 1 / 2 ^ 248 := by
  have : ({r : B32 | ∀ k : Fin 32, k ≠ 0 → (r k : ℕ) = 0}).encard ≤ (256 : ℕ) := by
    refine (Set.encard_le_encard (t := (fun y : Fin 256 => update (0 : B32) 0 y) '' Set.univ) fun r u => ⟨r 0, trivial, funext fun k => ?_⟩).trans
      ((Set.encard_image_le ..).trans (by simp))
    by_cases d : k = 0
    · subst d; simp
    · exact (update_of_ne d ..).trans (Fin.ext (u k d)).symm
  refine (mean_unif_set _ 256 this).trans_eq ?_
  have c : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 8 * 2 ^ 248 := by simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]; norm_num
  rw [c, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 * 1 by norm_num, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
theorem listed_rare (small : top ≤ 2 ^ 264) {L : Set (Label Γ × Dig)} (l : L.encard ≤ top) (h : Label Γ) :
    Common.mean (Common.unif Dig) (fun v => ind ((h, v) ∈ L)) ≤ 1 / 2 ^ 248 := by
  have : ({v : Dig | (h, v) ∈ L}).encard ≤ (2 ^ 264 : ℕ) := by
    refine (Set.encard_le_encard (t := Prod.snd '' L) fun v u => ⟨_, u, rfl⟩).trans ((Set.encard_image_le ..).trans (l.trans ?_))
    exact_mod_cast small
  refine (mean_unif_set _ _ this).trans_eq ?_
  rw [card_Dig, show (2 : ℝ≥0∞) ^ 512 = 2 ^ 264 * 2 ^ 248 by rw [← pow_add], show ((2 ^ 264 : ℕ) : ℝ≥0∞) = 2 ^ 264 * 1 by norm_num,
    ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
theorem pays_one {n' : ℕ} (l : n' + 1 ≤ n) {x : ℝ≥0∞} (u : n / 2 ^ 248 + x ≤ e) : (n' / 2 ^ 248 + x) + 1 / 2 ^ 248 ≤ e := by
  refine le_trans ?_ u
  rw [add_right_comm, ← ENNReal.add_div]
  gcongr; exact_mod_cast l
theorem strip_showing {h r} (u : ¬ ∀ k : Fin 32, k ≠ 0 → (r k : ℕ) = 0) : showing 5 (strip b) h r = strip (showing 6 b h r) := by
  simp only [showing, strip, u, and_false, show ¬ 6 ≤ 5 by norm_num]
/-- A secret or a salt opens. -/
theorem Step.show (j : Step top e n w (s, a) (b, t)) {h} (new : h ∉ w.shown) {n'} (l : n' + 1 ≤ n) : (hosts ν m).Sim
    (fun e r r' => ∃ x, r = ((x, strip (showing 6 b h x)), a) ∧ r' = ((x, showing 6 b h x), t) ∧ n' / 2 ^ 248 + rest m s.2 ≤ e) e
    ((s.1.show (V := V) 5 h).via route) a (b.show 6 h) t := by
  have u := j.sound.knows.salts h new
  rw [j.same, show_eq (by norm_num) (s := strip b) u, show_eq (by norm_num) u]
  exact .unless _ (.draw _ _) (.draw _ _) (fun r _ v => .pure ⟨r, by rw [strip_showing v]; rfl, rfl, le_rfl⟩) zero_rare (pays_one l j.pays)
theorem Step.serve (small : top ≤ 2 ^ 264) (x) (ok : allowed x (w, n)) (j : Step top e n w (s, a) (b, t)) : (hosts ν m).Sim (fun e r r' => r.1.1 = r'.1.1 ∧
    Step top e (moved x r.1.1 (w, n)).2 (moved x r.1.1 (w, n)).1 (r.1.2, r.2) (r'.1.2, r'.2)) e ((named C m).serve x s) a ((desk C 6).serve x b) t := by
  obtain ⟨s, c⟩ := s
  obtain rfl : s = strip b := j.same
  have pad (i l z) {δ : Type} (u : ∀ k, (z k).Ans = δ) : (hosts ν m).Sim (fun e r r' => r.1.1 = r'.1.1 ∧ Step top e n w ((r.1.2, c), r.2) (r'.1.2, r'.2)) e
      (((strip b).pad (V := V) C 5 i l z u).via route) a (b.pad C 6 i l z u) t := by
    unfold Bureau.pad
    simp only [show 1 ≤ 5 by norm_num, show 1 ≤ 6 by norm_num, true_and]
    split_ifs
    · show Hosts.Sim _ _ _ (Prog.via _ ((b.pairs (z 0)).elim _ _)) _ _ _
      cases b.pairs (z 0)
      exacts [.draw fun _ _ => .pure ⟨rfl, j.same' rfl rfl rfl rfl⟩, .pure ⟨rfl, j⟩]
    · rw [via_map]
      exact .map ((j.twins (twins_read j.tabs _)).sim.mono fun _ _ _ v => ⟨congrArg (cast _) v.1, v.2⟩)
  refine .map_left ?_
  rcases x with ⟨id, i, l, k⟩ | x | x | x
  · simp only [desk, Bureau.serve]; split_ifs; exacts [.pure ⟨rfl, j⟩, pad _ _ _ _]
  · cases x <;> simp only [desk, Bureau.serve]
    · exact ok.elim
    · exact ok.elim
    · exact .pure ⟨rfl, j⟩
    · simp only [show 1 ≤ 5 by norm_num, show 1 ≤ 6 by norm_num, true_and]
      split_ifs
      · exact .pure ⟨rfl, j⟩
      · show Hosts.Sim _ _ _ (Prog.via _ (_ <$> cell b.masks _ _)) _ _ _
        unfold cell
        cases b.masks _
        exacts [.draw fun _ _ => .pure ⟨rfl, j.same' rfl rfl rfl rfl⟩, .pure ⟨rfl, j⟩]
      · rw [via_map]
        exact .map (j.twins (ν := ν) (twins_session j.tabs (.mask (b.key _ _) _ _))).sim
    · split_ifs; exacts [.pure ⟨rfl, j⟩, pad _ _ _ _]
    · split_ifs; exacts [.pure ⟨rfl, j⟩, pad _ _ _ _]
  · cases x with
    | ask z =>
      simp only [desk, Bureau.serve, Bureau.look, via_map]
      refine .map ((j.twins (twins_commitment j.tabs b.toLists ..)).sim.mono fun _ r r' v => ⟨v.1, v.2.same' ?_ rfl rfl rfl⟩)
      simp only [strip, v.1, show 4 ≤ 5 by norm_num, show 4 ≤ 6 by norm_num]; rfl
    | make h x =>
      simp only [desk, Bureau.serve]
      rw [make_eq (by norm_num), make_eq (by norm_num)]
      refine .unless _ (.draw _ _) (.draw _ _) (fun v _ u => .pure ⟨rfl, ?_, j.tabs, (j.sound.fixing ok.1 ok.2.1 u).down (Nat.sub_le ..), le_rfl⟩)
        (listed_rare small (le_self_add.trans j.sound.listed) h) (pays_one (n' := n - 1) (Nat.sub_add_cancel ok.2.2).le j.pays)
      simp only [fixing, strip, u, and_false, show ¬ 6 ≤ 5 by norm_num]
    | «show» h =>
      refine (j.show ok.2.2.1 (n' := n - 1) (by have := ok.2.2.2; dsimp only at this; omega)).mono ?_
      rintro e _ _ ⟨x, rfl, rfl, u⟩
      exact ⟨rfl, rfl, j.tabs, (j.sound.showing ok.1 x).down (Nat.sub_le ..), u⟩
    | seen => exact ok.elim
  · cases x <;> simp only [desk, Bureau.serve]
    · rw [via_map]; exact .map (j.twins (twins_read j.tabs _)).sim
    · exact ok.elim
    · exact .pure ⟨trivial, j⟩
/-- A list is measured. -/
theorem Step.hold (hN : Γ.ρ.N ≤ 20) (j : Step top e (n + 20) w (s, a) (b, t)) (k id S cms) : (hosts ν m).Sim
    (fun e r r' => Step top e n w r r' ∧ ∃ f, Took b.made (entries k id S cms) b.found f ∧ r'.1 = took b (entries k id S cms) f) e
    ((named C m).hold k id S cms s) a ((desk C 6).hold k id S cms b) t := by
  obtain ⟨s, c⟩ := s
  obtain rfl : s = strip b := j.same
  simp only [named, desk, hold_eq (show 3 ≤ 5 by norm_num), hold_eq (show 3 ≤ 6 by norm_num), via_map, Functor.map_map]
  rw [finds_via (r := route) fun _ => rfl]
  refine .map ((sim_finds (H := hosts ν m) b.made _ b.found e a t).mono ?_)
  rintro _ ⟨f, _⟩ ⟨_, _⟩ ⟨rfl, u, rfl, rfl, rfl⟩
  exact ⟨⟨rfl, j.tabs, j.sound.took u (length_entries.trans_le ((card_le_univ S).trans (by simpa using hN))),
    le_trans (by gcongr; exact_mod_cast Nat.le_add_right ..) j.pays⟩, f, u, rfl⟩

end Glaze.Game.Quantum.Pool.Seeds.Apart
