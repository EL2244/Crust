import MoulinMajority.Sessions.Proof.Top
import MoulinMajority.Witness.Runs.RestQuad
/-! # A set-up that gives a key -/
open Common.Hop MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Mch MoulinMajority.Approvals.Core
open MoulinMajority.Approvals (Does Flew Moved)
variable {G : Setup} {o : Oracles}

def Makes (t : Task G) : Prop := ∃ ρ, t = .keygen ρ
def drive : List (Move G) → Moves G Unit
  | [] => .ret () | x :: l => .ask x fun _ => drive l
theorem drive_calls (c : Move G → Bool) (l : List (Move G)) : Law.Calls c (drive l) (l.countP c) := by
  induction l with
  | nil => trivial
  | cons x l ih => cases e : c x <;> simp [drive, Law.Calls, e, ih]
theorem driven_path (hG : G.Ok) {u v : Play G} {xs} (h : Witness.Path Task.plan o u xs v) (i : Approvals.Core.Inv (u.1, u.2.1))
    (e : ∀ a ∈ Approvals.early (v.1, v.2.1), Makes a.2.task) : (∀ a ∈ Approvals.early (u.1, u.2.1), Makes a.2.task) ∧ ∃ l : List (Move G),
      l.countP startsBatch = 0 ∧ l.countP isStart + u.1.runs.length ≤ v.1.runs.length ∧
      ((), v.1, v.2.1) ∈ (fixed o ((drive l).serve core (u.1, u.2.1))).support := by
  induction h with
  | nil => exact ⟨e, [], rfl, by simp, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | cons x u r y xs v m _ ih =>
    have d : Does o x (u.1, u.2.1) r (y.1, y.2.1) := by
      obtain ⟨r₁, m₁, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      rw [← answer_φ] at m₁
      obtain ⟨r₀, m₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m₁
      cases e
      unfold Does host; rw [fixed_map]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨r₀, m₀, rfl⟩
    obtain ⟨i', mv⟩ := Approvals.Core.step hG x _ r _ i d
    obtain ⟨a, l, c₁, c₂, w⟩ := ih i' e
    generalize hz : ((u.1, u.2.1) : GameState G) = z at *
    generalize hz' : ((y.1, y.2.1) : GameState G) = z' at *
    have l₁ : u.1.runs.length = (Approvals.early z).length := by rw [← hz]; exact (List.length_map _).symm
    have l₂ : y.1.runs.length = (Approvals.early z').length := by rw [← hz']; exact (List.length_map _).symm
    have more (b : ∀ a ∈ Approvals.early z, Makes a.2.task) (no : startsBatch x = false) (ln : (Approvals.early z).length + (isStart x).toNat ≤ (Approvals.early z').length) :
        (∀ a ∈ Approvals.early z, Makes a.2.task) ∧ ∃ l : List (Move G), l.countP startsBatch = 0 ∧ l.countP isStart + u.1.runs.length ≤ v.1.runs.length ∧
          ((), v.1, v.2.1) ∈ (fixed o ((drive l).serve core z)).support :=
      ⟨b, x :: l, by simp [c₁, no], by rw [List.countP_cons]; cases s : isStart x <;> simp [s] at ln ⊢ <;> omega,
        (fixed_bind ..).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, d, w⟩⟩
    have still (u : Approvals.early z' = Approvals.early z) (no : startsBatch x = false) (s : isStart x = false) := more (u ▸ a) no (by simp [u, s])
    rcases x with ⟨j, t⟩ | ⟨c, r', p⟩ | _ | _ | _ | _ | _ | _
    · rcases (does_at d (at_start o hG i.waits j t)).2.2.2 with n | n
      · obtain rfl : z' = z := does_at (U := fun r => ¬ Flew r.1.1 → (r.1.2, r.2) = z) d (by
          rw [answer_start]
          refine at_then o (at_pure (P := (·.2 = z.2)) rfl) fun b s' v => ?_
          cases v; split_ifs
          exacts [at_pure fun n => (n ⟨_, rfl⟩).elim, at_pure fun _ => rfl]) n.1
        exact ⟨a, l, c₁, by omega, w⟩
      have n' : Approvals.early z' = Approvals.early z ++ [(j, ⟨t, []⟩)] := n.2.1
      obtain ⟨_, rfl⟩ : Makes t := a _ (n' ▸ List.mem_append_right _ (.head _))
      exact more (fun b m => a b (n' ▸ List.mem_append_left _ m)) rfl (by simp [n', isStart])
    · rcases mv with n | ⟨j, d', n, n', -⟩
      · exact still n.2.1 rfl rfl
      refine more (fun b m => ?_) rfl (by simp [n', isStart])
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 m
      by_cases q : c = k
      · subst q; cases n.symm.trans hk
        exact a (j, ⟨d'.task, r' :: d'.past⟩) (List.mem_of_getElem? (i := c) (by rw [n']; simp [(List.getElem?_eq_some_iff.1 n).1]))
      · exact a b (List.mem_of_getElem? (by rw [n', List.getElem?_set_ne q, hk]))
    all_goals first | exact still mv.1 rfl rfl | exact still (congrArg _ mv) rfl rfl
open MoulinMajority.Witness in
theorem keyIsGiven : KeyIsGiven := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, -, he, hl⟩ := quad_values_of planned (quadAlgebra_of (quadAlgebra2_of quad_algebra3'))
  obtain ⟨xs, w, s, path, three, tasks, all, -⟩ := keys_stateX' pins he hl
  obtain ⟨-, xs, no, st, m⟩ := driven_path quad_ok path Lineage.inv_init.duty fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact ⟨_, tasks b mb⟩
  let D : Form quad Unit (Out quad) := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Moves _ _), fun _ _ => 3, id⟩
  let o : (z : Oracle quad) → Oracle.Ans quad z := fun | .inl z => g z | .inr x => (x.2.law.support_nonempty).some
  let kept := s.stored.filter fun y => decide (y.2.1 = key)
  have mk : key ∈ kept.map (·.2.1) := let ⟨v, u⟩ := all ⟨1, by decide⟩ (by rw [quad_on0]; decide)
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp⟩, rfl⟩
  refine ⟨quad, D, _, _, 3, o, quad_ok, ⟨Law.calls_map.2 (no ▸ drive_calls startsBatch xs), Law.calls_map.2 (drive_calls ..),
    Law.calls_map.2 (drive_calls ..), Law.calls_map.2 (Law.calls_mono (n := xs.countP isStart)
      (by convert drive_calls isStart xs using 2; rename_i x; cases x <;> rfl) ((Nat.le_add_right ..).trans (three ▸ st))), by decide, by decide, by decide⟩,
    ((kept.map (·.2.1), ()), fun i => (mine kept i, fun _ => 0)), ?_, key, mk, ⟨.inl ⟨key, mk, rfl, fun k u _ => ?_⟩, fun h u => ?_⟩,
    by rw [hl.home]; decide, by rw [hl.home, quad_on0, univ_inter]; rfl,
    fun j hj => (all j (hl.home ▸ hj)).imp fun v u => List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp⟩, if_pos rfl⟩⟩
  · rw [setup, fixed_bind, lift, fixed_via _ g o fun _ => rfl, Threshold.serve_map', fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    rw [show y.2.1 = key from of_decide_eq_true (List.mem_filter.1 my).2]
    exact ⟨rfl, Nat.le_add_right ..⟩
  have T3 : (holding quad Unit D.level (kept.map (·.2.1)) key).com.T = 3 := rfl
  have bad (c) (u : ¬ (model D).Honest ⟨(kept.map (·.2.1), ()), quad.corrupt.toList.map .corrupt⟩ (holding quad Unit D.level (kept.map (·.2.1)) key) c) :
      c ∈ quad.corrupt := by simpa [Threshold.Log.Corrupt] using mt honest_iff.2 u
  obtain rfl : h = holding _ Unit D.level (kept.map (·.2.1)) key := by
    induction u with
    | first => rfl
    | next _ a ih =>
      subst ih
      obtain ⟨aux, a⟩ := a
      refine absurd (T3.symm.trans_le (le_trans a (card_le_card (t := quad.corrupt) fun c m => (mem_filter.1 m).2.elim ?_ (bad c)))) (by decide)
      rintro ⟨i, -, run, _, _, m⟩; simp at m
  exact ⟨(card_le_card (t := quad.corrupt) fun c m => bad c (mem_filter.1 m).2).trans_lt (by rw [T3]; decide),
    (card_le_card (t := quad.corrupt) fun c m => bad c (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T3]; decide)⟩
theorem overlaps : Overlaps := fun G V pub hG key m h => by
  refine ⟨#((holding G V (fun _ _ => 0) pub.1 key).com.parties ∩ G.corrupt) + 1, fun level e => ⟨⟨key, m, rfl, fun k mk u => ⟨?_, ?_⟩⟩, Nat.lt_succ_self _⟩⟩
  · simp only [holding, u, h k mk u]
  have a := (hG.2 k.committee).2.1
  have b := ((hG.2 k.committee).2.2.resolve_left (h k mk u).2.2.ne_empty).1
  have c := card_sdiff_add_card_inter ((holding G V (fun _ _ => 0) pub.1 key).com.parties ∩ G.corrupt) (G.members k.committee)
  have d := card_le_card (show (holding G V (fun _ _ => 0) pub.1 key).com.parties ∩ G.corrupt ∩ G.members k.committee ⊆ G.members k.committee ∩ G.corrupt from fun j m =>
    mem_inter.2 ⟨(mem_inter.1 m).2, (mem_inter.1 (mem_inter.1 m).1).2⟩)
  unfold Setup.f at a
  show level pub.1 key.keyNo ≤ G.threshold k.committee + #(((holding G V (fun _ _ => 0) pub.1 key).com.parties ∩ G.corrupt) \ G.members k.committee)
  omega
end MoulinMajority.Sessions
