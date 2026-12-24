import MoulinHelped.Proof.All
import MoulinHelped.Proof.Approvals.CoreAll
import MoulinHelped.Proof.Approvals.GateEnds
import MoulinHelped.Proof.Approvals.JoinAll
import MoulinHelped.Proof.Approvals.WireAll
import MoulinHelped.Proof.Combined.Front
import MoulinHelped.Proof.Combined.LowLast
import MoulinHelped.Proof.LinkJoin
import MoulinHelped.Proof.LinkKept
import MoulinHelped.Proof.LinkMachClash
import MoulinHelped.Proof.LinkMachJoin
import MoulinHelped.Proof.LinkPlaceAll
import MoulinHelped.Proof.LinkStepAll
open Common.Hop MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinHelped.Approvals MoulinHelped.Approvals.Join MoulinHelped.Linking
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {α β : Type}

theorem reduced_union (B : ByteAdversary G α) {last l₁ : α → State G → X Bool} (f : α → β) {l₂ : β → State G → X Bool}
    (d₁ : ∀ a s, ByteMove.Drawless (l₁ a s)) (d₂ : ∀ a s, ByteMove.Drawless (l₂ a s)) (h : ∀ g a s, true ∈ (fixed g (last a s)).support →
      true ∈ (fixed g (l₁ a s)).support ∨ true ∈ (fixed g (l₂ (f a) s)).support) :
    (MoulinHelped.game last).chance (reduced (k := k) B) ≤
      (MoulinHelped.game l₁).chance (reduced (k := k) B) + (MoulinHelped.game l₂).chance (reduced (k := k) fun i => f <$> B i) := by
  rw [reduced_eq, reduced_eq, ideal_eq, ideal_eq, ideal_eq, Join.flat, Join.flat, Join.flat, chance_on, chance_on,
    chance_on, play_eq, play_eq, play_eq, run_map, bind_map_left]
  refine ((fixes _ _ _ _ _ _ _ (laws Cell.law Ora.law) (firstL k) (hostL k) (fun _ _ => pure true) (beneath k B)).2.2 _
    (runL k B >>= fun r => second (l₁ r.1 r.2.2.2)) (runL k B >>= fun r => second (l₂ (f r.1) r.2.2.2))
    1 0 (by simp) (by simp) fun g => ?_).trans (le_of_eq (by simp))
  have e (p : Lc (α × HiddenStore G × GameState G)) (f : _ → Lc Bool) : fixed g (p >>= f) true = avg (fixed g p) fun r => fixed g (f r) true := by
    rw [fixed_bind]; exact PMF.bind_apply ..
  rw [e, e, e, add_zero, one_mul]
  unfold avg
  rw [← ENNReal.tsum_add]
  simp only [← mul_add]
  refine avg_le_avg fun r _ => ?_
  rw [fixed_second, fixed_second, fixed_second]
  by_cases c : true ∈ (fixed (oOf g) (last r.1 r.2.2.2)).support
  · refine (PMF.coe_le_one ..).trans ?_
    rcases h _ _ _ c with d | d
    · rw [fixed_true _ (d₁ ..) d]; exact le_of_eq_of_le (PMF.pure_apply_self _).symm le_self_add
    · rw [fixed_true _ (d₂ ..) d]; exact le_of_eq_of_le (PMF.pure_apply_self _).symm le_add_self
  · exact ((PMF.apply_eq_zero_iff _ _).2 c).trans_le zero_le

def gated' (o : LayerOutput G (End G)) (s : State G) : X Bool :=
  (· || decide (SharesMisfiled o.2.2 s ∨ RunUnapproved o.2.2 s)) <$> outputWins o.2.1 o.2.2 s o.1.1
theorem gated_iff (g) (o : LayerOutput G (End G)) (s : State G) : true ∈ (fixed g (gated' o s)).support ↔
    true ∈ (fixed g (outputWins o.2.1 o.2.2 s o.1.1)).support ∨ SharesMisfiled o.2.2 s ∨ RunUnapproved o.2.2 s := by
  obtain ⟨w, e⟩ := fixed_one g (drawless_wins o.2.1 o.2.2 s o.1.1)
  rw [gated', ← bind_pure_comp, fixed_bind, e, PMF.pure_bind]
  show true ∈ (PMF.pure _).support ↔ _
  simp only [PMF.mem_support_pure_iff, eq_comm (a := true), Bool.or_eq_true, decide_eq_true_eq]
theorem wins_forged (g) (u : Bool × Win) (d : Hosts G) (s : State G) (no m σ)
    (t : true ∈ (fixed g (outputWins u d s (.inl (.forged no m σ)))).support) :
    true ∈ (fixed g (adversaryWins false (.forged no m σ) s)).support ∨ true ∈ (fixed g (unapproved ((no, m, σ), u, d) s)).support := by
  obtain ⟨a, e₁⟩ := fixed_one g (drawless_verdict false (.forged no m σ) s)
  obtain ⟨b, e₂⟩ := fixed_one g (drawless_unapproved ((no, m, σ), u, d) s)
  have e : outputWins u d s (.inl (.forged no m σ)) = adversaryWins false (.forged no m σ) s >>= fun a =>
      unapproved ((no, m, σ), u, d) s >>= fun b => pure (a || b) := by
    simp only [outputWins, seq_eq_bind_map, bind_map_left, bind_pure_comp]
  rw [e, fixed_bind, e₁, PMF.pure_bind, fixed_bind, e₂, PMF.pure_bind] at t
  rw [e₁, e₂]
  have := (PMF.mem_support_pure_iff _ _).1 t
  simpa only [PMF.mem_support_pure_iff, eq_comm (a := true), Bool.or_eq_true] using this

theorem tested_saw {o h} (a : Aim) (d : Hosts G) (z : Approvals.St G) :
    Approvals.Wp k o h (tested a) d z fun _ d' z' => z' = z ∧ ∃ l, d' = d.saw l := by
  rcases a with w | a | a
  · exact (wp_pure _).2 ⟨rfl, [], rfl⟩
  all_goals simp only [tested, wp_bind, wp_certified, wp_holding, wp_keyHash, wp_pure, saw_saw]; exact ⟨trivial, _, rfl⟩

theorem event_of {o : Oracles} {p : LayerOutput G α → State G → Prop} {a s} (u : p a s) : true ∈ (fixed o (event p a s)).support :=
  (PMF.mem_support_pure_iff _ _).2 (@decide_eq_true _ (propDecidable _) u).symm

theorem gated_ends (W : Wired) (ok : k.Ok) : Approvals.Ends k (fun o : End G => tested o.1) gated' True := by
  intro o h z reach a r z' p b t
  rcases (gated_iff ..).1 t with t | t
  · rcases a with ⟨w | a | a, y⟩
    · obtain ⟨e, e'⟩ := p
      obtain ⟨rfl, e₁⟩ := Prod.mk.inj e
      cases w with
      | forged no m σ =>
        rcases wins_forged _ _ _ _ _ _ _ t with t | t
        · exact .inr ⟨trivial, fixed_true _ (drawless_verdict ..) t⟩
        · exact approved_ends W ok o h z reach (no, m, σ) _ z' ⟨e, e'⟩ t
      | key no x => exact .inr ⟨trivial, fixed_true _ (drawless_verdict false (.key no x) _) t⟩
      | shareModP no x => exact .inr ⟨trivial, fixed_true _ (drawless_verdict false (.shareModP no x) _) t⟩
      | shareModQ no x => exact .inr ⟨trivial, fixed_true _ (drawless_verdict false (.shareModQ no x) _) t⟩
    · exact certified_ends W ok o h z reach a r z' p (event_of (of_decide_eq_true ((PMF.mem_support_pure_iff _ _).1 t).symm))
    · exact trusted_ends W ok o h z reach a r z' p (event_of (of_decide_eq_true ((PMF.mem_support_pure_iff _ _).1 t).symm))
  · obtain ⟨e, l, e'⟩ := tested_saw a.1 z.1 z.2 _ _ _ p
    have c : Approvals.Clash h z.1.seen := by
      rw [e, e'] at t
      rcases t with t | t
      · exact (filed_ends W ok o h z reach () _ z ⟨rfl, rfl⟩ (event_of t)).resolve_right fun u => u.1
      · exact (granted_ends W ok o h z reach () _ z ⟨rfl, rfl⟩ (event_of t)).resolve_right fun u => u.1
    exact .inl (e' ▸ c.mono (grows_saw l).seen)

theorem unpadded_lost (level : ℕ) : Unpadded (G := G) (lost level) := fun o s p => by
  rcases o with ⟨⟨a, y, b⟩, u, d⟩
  rcases a with w | w | w
  · cases w <;> rfl
  · rfl
  · rfl
theorem lowKeys : LowKeys := fun G k a D v M ok a1 a2 hv hM => by
  intro B w
  obtain ⟨c, m⟩ := gate_counts k _ D small_tested v M hv hM
  obtain ⟨c', m'⟩ := counts_map _ (·.2.1.2) _ _ c m
  have low := Join.lower_part k (lost 0) Linking.joined Linking.placing Linking.stepped Linking.kept Linking.clash Linking.hit Linking.counts ok (unpadded_lost 0) c m
  have two := reduced_union (k := k) B (last := lost 0) (l₁ := gated') (fun _ => ()) (l₂ := inconsistent)
    (fun _ _ => drawless_map _ (drawless_wins ..)) (fun _ s => drawless_broken s) fun g o s t => by
      have := told_zero g o s
      rw [lost_iff] at t; rw [gated_iff]; tauto
  have one := split_le k True small_tested (gated_ends (wired cored) ok) D hM
  rw [if_pos trivial] at one
  obtain ⟨hu, hs⟩ := Byte.reduced_counts G k Win ok _ w (M + 2) c' m'
  have win := ((security.2.2.1 G a ok.1 a1 a2).1 (reduced (k := k) fun i => (·.2.1.2) <$> B i) _ (2 ^ 30 * (M + 2 + 2)) hu hs).2
  have key := security.2.1 G (reduced (k := k) fun i => (fun _ => ()) <$> B i) ok.1
  have cl := Join.clash_le k ok B w M c m
  exact low.trans (add_le_add (two.trans ((add_le_add (one.trans (add_le_add win cl)) key).trans_eq (add_right_comm ..))) le_rfl)
end MoulinHelped.OnBytes
