import Refine.Freshet.Proof.Carry.Safety
/-! # A conflict costs one win -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open scoped ENNReal
namespace Safety
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {s : State Y}

/-- The list holds each finalize vote, and each of its entries is a finalize vote of an honest party. -/
def Lists (s : State Y) (L : List (Party Y × Bytes)) : Prop :=
  (∀ e ∈ s.finals, (e.1, e.2.2) ∈ L) ∧ ∀ e ∈ L, e.1 ∉ Y.C ∧ ∃ κ, (κ, e.1, true, e.2) ∈ s.votes
theorem Adds.lists {x : Move Y} {u L} (A : Adds x s u) (h : Lists s L) : Lists u.2 (heard x u.1 ++ L) := by
  rcases A with ⟨v, f, -, e⟩ | ⟨κ, l, M, v, f, -, e⟩ | ⟨κ, l, pk, M, hl, v, f, -, e⟩ <;> rw [Lists, v, f, e]
  · exact h
  · exact ⟨h.1, fun y hy => (h.2 y hy).imp_right (.imp fun _ => List.mem_cons_of_mem _)⟩
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> rcases List.mem_cons.1 hy with rfl | hy
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ (h.1 y hy), ⟨hl, κ, List.mem_cons_self⟩,
      (h.2 y hy).imp_right (.imp fun _ => List.mem_cons_of_mem _)]
/-- The output that pick gives on the list L. -/
def picked (o : Code.Output × Code.Output) (L : List (Party Y × Bytes)) : Code.Output :=
  if (Finset.univ.filter fun i => (i, bytes o.1.M.val) ∈ L).card < Y.s.n - 2 * Y.s.f then o.1 else o.2
theorem pick_le {F F' : _ → ℝ≥0∞} (h : ∀ o s L, Lists s L → F (o, s) ≤ F' (picked o L, s)) (p : Prog (Move Y) Move.Reply (Code.Output × Code.Output))
    {L} (hL : Lists s L) : mean (Common.fixed (fun _ => ()) (p.serve (host T a k) s)) F ≤
      mean (Common.fixed (fun _ => ()) ((pick p L).serve (host T a k) s)) F' := by
  induction p generalizing s L with
  | ret o => exact (mean_pure ..).trans_le ((h o s L hL).trans_eq (mean_pure ..).symm)
  | draw q f ih => exact (mean_bind ..).trans_le ((mean_mono _ fun b _ => ih b hL).trans_eq (mean_bind ..).symm)
  | ask x f ih =>
    show mean (Common.fixed _ (host T a k x s >>= _)) F ≤ mean (Common.fixed _ (host T a k x s >>= _)) F'
    rw [Fix.bind, Fix.bind, mean_bind, mean_bind]
    exact mean_mono _ fun u hu => ih u.1 ((Keyed.fixed_leaves _ (host_adds x s) u hu).lists hL)
theorem pick_calls (f : Move Y → Bool) (p : Prog (Move Y) Move.Reply (Code.Output × Code.Output)) (L n) (h : (Prod.fst <$> p).Calls f n) :
    (pick p L).Calls f n := by
  induction p generalizing L n with
  | ret o => trivial
  | draw q g ih => exact fun b => ih b _ _ (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
theorem picked_wins (ok : Y.Ok) (run : Ends T a k s) {o : Code.Output × Code.Output} {L} (hL : Lists s L) (once : s.Once (bytes o.1.M.val)) (h : Final T a o.1 s)
    (h' : Final T a o.2 s) (same : SameView Y (bytes o.1.M.val) (bytes o.2.M.val)) (ne : bytes o.1.M.val ≠ bytes o.2.M.val) :
    Forged T a (picked o L) s := by
  unfold picked
  split
  · next few =>
    by_contra w
    obtain ⟨S, c, hS⟩ := many h w
    exact c (lt_of_le_of_lt (Finset.card_le_card fun i hi => by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, let ⟨_, _, b⟩ := hS i hi; hL.1 _ b⟩) few)
  · next c =>
    by_contra w
    obtain ⟨S, c', hS⟩ := many h' w
    have twice : ¬ s.Twice := fun c => w (.inl (.inr (.inr (.inl c))))
    refine apart (final := true) ok once ne same c (fun i hi => ?_) c' fun i hi => let ⟨a, _, b⟩ := hS i hi; ⟨a, (Ends.logged run).finals _ b⟩
    rw [Finset.mem_filter] at hi
    exact (hL.2 _ hi.2).imp_right (.imp fun _ v => ⟨v, calm twice v⟩)
end Safety
open Safety

theorem conflict : Conflict := by
  intro _ Y ok
  refine ⟨fun A => lintegral_mono fun T => ?_, fun B => ⟨lintegral_mono fun T => ?_, fun q n u h i =>
    ⟨pick_calls _ _ _ _ (h i).1, pick_calls _ _ _ _ (h i).2.1, pick_calls _ _ _ _ (h i).2.2⟩⟩⟩
  all_goals
    simp only [← mean_ind_true, game, Fix.bind, Fix.map, Fix.sample, Fix.pure, Fix.each, mean_bind, mean_map, mean_pure]
    refine mean_mono _ fun a _ => mean_mono _ fun k _ => ?_
  · exact mean_mono _ fun r hr => ind_mono fun ⟨h, c⟩ => (backed Y T a k r.2 ok ⟨_, _, _, hr⟩ _ h).resolve_right fun B =>
      c.elim (· B) fun ⟨once, plain, c⟩ => Backs.alone ok B once plain c
  · rw [mean_congr _ (g' := fun r => ind (Ends T a k r.2 ∧ r.2.Once (bytes r.1.1.M.val) ∧ Final T a r.1.1 r.2 ∧ Final T a r.1.2 r.2 ∧
      SameView Y (bytes r.1.1.M.val) (bytes r.1.2.M.val) ∧ bytes r.1.1.M.val ≠ bytes r.1.2.M.val)) fun r hr => by
        rw [and_iff_right (show Ends T a k r.2 from ⟨_, _, _, hr⟩)]]
    exact pick_le (F' := fun r => ind (Forged T a r.1 r.2)) (fun o s L hL => ind_mono fun ⟨run, once, h, h', same, ne⟩ =>
      picked_wins ok run hL once h h' same ne) _ ⟨fun _ c => absurd c List.not_mem_nil, fun _ c => absurd c List.not_mem_nil⟩

end Refine.Freshet.Whole
