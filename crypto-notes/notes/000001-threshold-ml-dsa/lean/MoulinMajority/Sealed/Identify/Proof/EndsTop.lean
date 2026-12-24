import MoulinMajority.Sealed.Identify.Proof.EndsWalk
/-! # The claim on loads and phases with no finding -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
theorem Right.out {e : Outcome G} (u : Right w z e) : eval (ora w) (e.right fun i => (z.1.state i).2) := by
  cases e with
  | load t c key got => obtain ⟨o, own, u⟩ := u; rw [Outcome.right, eval_map, own.whole]; exact u
  | phase t c p part ts m got => obtain ⟨o, own, u, -⟩ := u; rw [Outcome.right, eval_map, own.whole]; exact u
theorem noDraw_right (q : Party G → Desk G V) (e : Outcome G) : NoDraw (e.right q) := by
  have a (x : Ask) : NoDraw (answered x) := (show answered x = x.code by cases x <;> rfl) ▸ noDraw_code x
  cases e with
  | load => exact Hop.noDraw_map _ fun _ => trivial
  | phase => exact Hop.noDraw_map _ (Hop.noDraw_bind (p := call _) (fun _ => trivial) fun _ => Hop.noDraw_bind (a _) fun _ =>
      Hop.noDraw_bind (a _) fun _ => trivial)
theorem ends_right (hG : G.Ok) (reads : Reads D dec) (B : Cheaters D) (n) (o : Table G) : ∀ y ∈ (fixed o ((model D).play G.corrupt (B.kept dec n))).support,
    ∃ (w : World D) (tr : _), w.o = o ∧ Base w (y.2, tr) ∧ ((∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨ ∀ e ∈ y.1.1.2, Right w (y.2, tr) e) := fun y hy => by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨w, r, rfl, e₁, e₂, kept, -, -⟩ := setup_ends hs
  dsimp only at e₁ e₂ hy
  subst e₁ e₂
  have b₀ : Base w ((⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), sh⟩, []) : St D) := ⟨rfl, fun i => by simp [Log.Corrupt], fun _ => rfl, kept⟩
  rw [kept_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  have g : Gives w.o (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec w.pub.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
      Coordinator D _) {} ((⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), sh⟩, []) : St D)
      fun y m z => Base w z ∧ (Clashed w m ∨ ∀ e ∈ y.2.2, Right w z e) :=
    Gives.bind (Gives.hear fun a z' fr => by
      have b := base_steady.free fr b₀
      refine Gives.bind ((life_true (p := {}) hG reads ?_ n b nofun).both base_steady b fun _ _ _ b u => ⟨b, u⟩)
      split_ifs with e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; omega
      · omega)
  obtain ⟨tr, b, q⟩ := Wp.sound B g _ u hu
  refine ⟨w, tr, rfl, b, q.imp_left fun ⟨x, a, c⟩ => ⟨x, a, ?_⟩⟩
  rw [show (fun i => (u.2.state i).1.2.1) = w.keys from funext fun i => by rw [b.st i]; rfl]; exact c
theorem Tally.unmap {Q : Type} {R : Q → Type} {c : Q → Bool} {n k : ℕ} {f : α → β} {P : β → ℕ → Prop} {p : Prog Q R α} (u : Tally c n (f <$> p) k P) :
    Tally c n p k fun a => P (f a) := by
  induction p generalizing k with
  | ret a => exact u
  | draw q g ih => exact fun b => ih b (u b)
  | ask x g ih => exact fun r => ih r (u r)
/-- If at each table a win shows a clash, it costs two collisions. -/
theorem clash_by (hG : G.Ok) {A : Threshold.Adversary (layered D) (α × List (Read G))} {M} {v : Gains} (gr : Grows v)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (tally : ∀ z, Tally (!·.isOracle) G.n (A z) 0 fun y k => y.2.length ≤ k) (W : Goal (layered D) (α × List (Read G))) (still : ∀ y g, NoDraw (W y g))
    (h : ∀ o : Table G, ∀ y ∈ (fixed o ((model D).play G.corrupt A)).support, eval o (W y.1 y.2) → ∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) :
    (model D).adv (.random (Oracle.law G)) G.corrupt W A ≤ v.collide 1 (Sealed.own G M) (1 / 2 ^ 384) + v.collide 1 (Sealed.own G M) (1 / 2 ^ 512) := by
  have := countable_oracle (G := G)
  refine le_trans ?_ (add_le_add (clash_le hG false gr hv hM le_rfl tally) (clash_le hG true gr hv hM le_rfl tally))
  rw [adv_eq']
  simp only [Hop.chance_on, play_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (ByteBlame.Finding.lazy_le_sum (Oracle.law G) _ [_, _] 0 fun o => ?_).trans_eq (by simp; rfl)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Hop.fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases m : y ∈ (fixed o ((model D).play G.corrupt A)).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  rw [Hop.fixed_eval o (Hop.noDraw_map _ (still _ _)), eval_map]
  by_cases w : eval o (W y.1 y.2)
  swap; · exact le_of_eq_of_le (by simp [w]) zero_le
  refine (PMF.coe_le_one _ _).trans ?_
  obtain ⟨x, mx, u⟩ := h o y m w
  obtain ⟨b, e⟩ := test_true o _ u
  obtain ⟨r, e', u⟩ := any_true o (test_sure o (fun i => (y.2.state i).1.2.1) b) y.1.2
  cases u x mx e
  cases b <;> rw [e', PMF.pure_apply_self]
  exacts [le_self_add, le_add_self]
theorem endsTrue : EndsTrue := fun G V D dec B n _ _ hG reads gr hv hM =>
  clash_by hG gr hv hM (fun z => by have := tally_joined dec B n z; rw [same G V D dec B n z] at this; exact Tally.unmap this) _
    (fun _ _ => Hop.noDraw_map _ (Hop.noDraw_via (noDraw_mapM (noDraw_right _) _) fun _ _ => trivial)) fun o y m w => by
      obtain ⟨w', tr, rfl, -, u⟩ := ends_right hG reads B n o y m
      refine u.resolve_right fun u => ?_
      rw [eval_map, eval_via, Seen.eval_mapM] at w
      obtain ⟨P, hP, n⟩ := w
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hP
      exact n (u e he).out
end MoulinMajority.Sealed.Identify.Sure
