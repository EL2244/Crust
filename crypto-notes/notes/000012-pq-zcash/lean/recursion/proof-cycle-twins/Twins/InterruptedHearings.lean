import Twins.UnfoldingLastStep
/-! Unfolding for the judge in hearings that others interrupt: the judge reads the log of each moment. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D G E D0 : L T}
/-- a judge that started on u at the moment D has gone down n slots and reaches a at the moment G -/
inductive Walk (S : Sys T) (D : L T) (u : Node T) : ℕ → L T → Node T → Prop
  | zero : Walk S D u 0 D u
  | down {n G a G1 G2 W c} : Walk S D u n G a → G <:+ G1 → S.tab G1 a = some W → G1 <:+ G2 →
      S.Opened (get G2) a.id (S.Lam a.id W) → c ∈ (S.frame a.id W).kids → Walk S D u (n + 1) G2 c
/-- After Check no path is as long as size D; each table read satisfies; true pairs leave no use of the branch. -/
def Firm (S : Sys T) (D0 E : L T) : Prop := ∀ D u o n G a, D0 <:+ D → S.Semi D u o → S.Walk D u n G a → ∀ G1, G <:+ G1 → G1 <:+ E →
  n < S.size D ∧ ∃ W ∈ S.tab G1 a, S.Sat G1 a W ∧ ∀ G2, G1 <:+ G2 → G2 <:+ E → S.Opened (get G2) a.id (S.Lam a.id W) →
    run (get G2) (S.app a.id W ((S.frame a.id W).kids.map (·.root))) = some a.root ∧
    ∀ q ∈ S.pairs a.id (S.Lam a.id W), ∀ v ∈ get G2 q.1, ¬ S.trap q.1 v
theorem Semi.later {ev} (h : Free ev E) (s : D <:+ E) {u o} (a : S.Semi D u o) : S.Semi E u o :=
  ⟨run_mono (h.get_mono s) a.1, a.2⟩
theorem Walk.good (H : S.SoundL) (k : S.Keys D) {u o n a} (x : S.Semi D u o) (w : S.Walk D u n G a) (h : Free S.EvLast G) :
    D <:+ G ∧ ∃ o z, S.Semi G a o ∧ S.At G a (S.len a.id) z ∧ S.size (older G z) + n < S.size D := by
  induction w with
  | zero =>
    obtain ⟨z, az⟩ := ver_at k h List.suffix_rfl x.1 le_rfl
    obtain ⟨_, _, _, v, -, -, -, m, p⟩ := az.ch k
    exact ⟨List.suffix_rfl, o, z, x, az, size_lt (older_cons (h.get m)) p⟩
  | down _ s1 t s2 op m ih =>
    obtain ⟨s0, o', z, a, az, l⟩ := ih (h.suffix (s1.trans s2))
    have k2 := k.mono h (s0.trans (s1.trans s2))
    have a2 := a.later h (s1.trans s2)
    have t2 := tab_fixed (k.mono (h.suffix s2) (s0.trans s1)) (freeClash (freeLast h)) s2 t
    obtain ⟨W, t3, va⟩ := readout_table_log H k2 (freeLast h) a2
    cases t2.symm.trans t3
    obtain ⟨z', f, j⟩ := children_step H.toBase k2 h a2 t2 va op
    cases f.node.uniq (az.mono (h.get_mono (s1.trans s2)))
    obtain ⟨⟨r, c1⟩, c2⟩ := j _ m
    obtain ⟨y, ay⟩ := ver_at k2 h List.suffix_rfl c1.1 le_rfl
    obtain ⟨_, _, _, v, -, -, -, mz, -⟩ := az.ch k
    have := (c2 y ay).2
    rw [h.older_eq (s1.trans s2) mz] at this
    exact ⟨s0.trans (s1.trans s2), r, y, c1, ay, by omega⟩
theorem firm (H : S.SoundL) (K : S.Keys D0) (h : Free S.EvLast E) : S.Firm D0 E := by
  intro D u o n G a s x w G1 s1 s2
  have sD : D <:+ G := by
    clear s1
    induction w with
    | zero => exact List.suffix_rfl
    | down _ a _ c _ _ ih => exact ih.trans (a.trans c)
  have h1 := h.suffix s2
  obtain ⟨-, o', z, y, -, l⟩ := w.good H (K.mono (h1.suffix (sD.trans s1)) s) x (h1.suffix s1)
  have k1 := K.mono h1 (s.trans (sD.trans s1))
  obtain ⟨W, t, va⟩ := readout_table_log H k1 (freeLast h1) (y.later h1 s1)
  refine ⟨by omega, W, t, va, fun G2 s3 s4 op => ⟨?_, fun q _ v e x =>
    (h.suffix s4).at (get_mem e) (.inl (.inr (.inr (.inr x))))⟩⟩
  have h2 := h.suffix s4
  obtain ⟨z, f, -⟩ := children_step H.toBase (k1.mono h2 s3) h2 (y.later h2 (s1.trans s3)) (tab_fixed k1 (freeClash (freeLast h2)) s3 t)
    (va.imp fun _ b => ⟨run_mono (h2.get_mono s3) b.1, b.2⟩) op
  exact run_mono (h2.get_mono (upto_suffix G2 z)) f.app
/-- **Unfolding for the judge**, any caller: no judge concedes or runs on, and what no judge would refuse unfolds. -/
theorem judge_unfold_any [Fintype T.V] [Nonempty T.V] {J α : Type} [Fintype J] {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ}
    {a Q : ℕ} {P : P T α} (H : S.SoundL) (R : S.RareRows fam p ε t εf a) (K : S.Keys D0) (f : Free S.EvLast D0)
    (s : S.Upto S.EvLast P D0 Q) : pr P D0 (fun E => ¬ (S.Firm D0 E ∧ S.AlwaysLast S.AccL D0 E)) ≤ kapRows p ε t εf a Q + Q * p :=
  (pr_mono fun _ _ _ n g => n ⟨firm H K g, .of H.toBase K g fun _ _ k h _ x => x.accG H k (freeLast h)⟩).trans (eventLast_le R f s)
end LazyTwins.Sys
