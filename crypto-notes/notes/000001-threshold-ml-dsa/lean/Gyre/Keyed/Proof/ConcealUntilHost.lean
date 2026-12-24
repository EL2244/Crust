import Gyre.Keyed.Proof.ConcealUntilPath
/-! # Game 1 with its reads as a parameter, on one table or two -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {Z Q α β σ : Type} {V : Z → Type} {R : Q → Type}

/-- Equal results on one random table, in any context. -/
def Eqv (c c' : One p π α) : Prop := ∀ (β : Type) (k : α → One p π β) T (φ : β → ℝ≥0∞),
  mean (lawWith (ro In.law) (c >>= k) T) (fun r => φ r.1) = mean (lawWith (ro In.law) (c' >>= k) T) fun r => φ r.1
theorem Eqv.refl (c : One p π α) : Eqv c c := fun _ _ _ _ => rfl
theorem Eqv.bind {c c' : One p π α} {f f' : α → One p π β} (h : Eqv c c') (hf : ∀ a, Eqv (f a) (f' a)) :
    Eqv (c >>= f) (c' >>= f') := fun γ k T φ => by
  rw [bind_assoc, bind_assoc, h, mean_lawWith_seq, mean_lawWith_seq]
  exact mean_congr _ fun r _ => hf r.1 γ k r.2 φ
theorem Eqv.map {c c' : One p π α} (f : α → β) (h : Eqv c c') : Eqv (f <$> c) (f <$> c') := h.bind fun _ => .refl _
theorem Eqv.serve {h h' : (x : Q) → σ → One p π (R x × σ)} (e : ∀ x s, Eqv (h x s) (h' x s)) (c : Prog Q R α) (s : σ) :
    Eqv (c.serve h s) (c.serve h' s) := by
  induction c generalizing s with
  | ret a => exact .refl _
  | draw l k ih => exact (Eqv.refl (sample l)).bind fun b => ih b s
  | ask x k ih => exact (e x s).bind fun r => ih r.1 r.2
theorem Eqv.unused (pre : One p π Unit) (c : One p π α) : Eqv (pre >>= fun _ => c) c := fun _ k T φ => by
  rw [bind_assoc, mean_lawWith_seq, unused_prog]

variable (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def backing (rd : (x : In p π) → Prog Z V x.Out) :
    (x : Service p.N π ⊕ In p π) → Book p.N π → Prog Z V (Two Service.Reply In.Out x × Book p.N π)
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> rd x
def dealt (m : Mem p π) (n : ℕ) (x : Proc p π) (M : Members p) (b : Book p.N π) (u : Party p → Rows p Fq) : Mem p π :=
  { m with book := b, streams := Function.update m.streams n fun l t =>
    (trim (Batch.rows (x.job, M)) (ω.of n) t).at l - gaps (x.job, M) x.party u l t }
def hostBy (rd : Prop → Mem p π → (x : In p π) → Prog Z V x.Out) :
    (x : In p π ⊕ Move p π) → Mem p π → Prog Z V (Two In.Out (fun _ => Sent p π) x × Mem p π)
  | .inl x, m => (·, m) <$> rd False m x
  | .inr mv, m => match mv, m.state.procs[mv.proc]? with
    | .deal n M e a b, some x => sample (unif (Party p → Key)) >>= fun c => (checkList enc n x M e a b c).serve (backing z (rd True m)) m.book >>= fun o =>
      o.1.elim (pure ({}, { m with book := o.2 })) fun links => sample (unif (Party p → Rows p Fq)) >>= fun u =>
        (fun y => (y.1.1, { dealt ω m n x M y.2 u with state := { m.state with procs := m.state.procs.set n y.1.2 } })) <$>
          (dealRest enc x M e links c (keys n)).serve (backing z (rd True (dealt ω m n x M o.2 u))) o.2
    | mv, _ => (fun y => (y.1.1, { m with
        state := y.1.2, book := y.2, opened := if mv.tells ∧ y.1.1.keys ≠ [] then mv.proc :: m.opened else m.opened })) <$>
      (drive enc Γ H E mv m.state).serve (backing z (rd True m)) m.book
theorem hostBy_other (rd : Prop → Mem p π → (x : In p π) → Prog Z V x.Out) {mv : Move p π} (m : Mem p π)
    (h : mv.kind ≠ 3 ∨ m.state.procs[mv.proc]? = none) : hostBy z keys ω enc Γ H E rd (.inr mv) m = (fun y => (y.1.1, { m with
        state := y.1.2, book := y.2, opened := if mv.tells ∧ y.1.1.keys ≠ [] then mv.proc :: m.opened else m.opened })) <$>
      (drive enc Γ H E mv m.state).serve (backing z (rd True m)) m.book := by
  cases mv with
  | deal n M e a b =>
    have : m.state.procs[n]? = none := h.resolve_left fun h => h rfl
    simp only [hostBy, Move.proc, this]
  | _ => simp only [hostBy]
theorem move_cases (mv : Move p π) (s : State p π) : (mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none) ∨
    ∃ n M e a b x, mv = .deal n M e a b ∧ s.procs[n]? = some x := by
  by_cases h : mv.kind = 3
  · obtain ⟨n, M, e, a, b, rfl⟩ := Move.of_three h
    cases hx : s.procs[n]? with
    | none => exact .inl (.inr hx)
    | some x => exact .inr ⟨n, M, e, a, b, x, rfl, hx⟩
  · exact .inl (.inl h)
theorem inside_by (g) (m : Mem p π) (c : Code p π α) : inside g z keys m c = c.serve (backing z (look g z keys True m)) m.book := by
  unfold inside; congr 1
theorem within_by (b) (c : Code p π α) : within z b c = c.serve (backing z call) b := by
  unfold within; congr 1
theorem host_one (x m) : host 1 z keys ω enc Γ H E x m = hostBy z keys ω enc Γ H E (look 1 z keys) x m := by
  rcases x with x | mv
  · rfl
  rcases move_cases mv m.state with h | ⟨n, M, e, a, b, x, rfl, hx⟩
  · rw [host_plain 1 m h, hostBy_other z keys ω enc Γ H E _ m h, inside_by, show strict 1 m mv = mv from if_pos (.inl (by decide))]
  · simp only [host, hostBy, Move.proc, hx, dealAt, inside_by]
    refine congrArg (sample _ >>= ·) (funext fun c => congrArg _ (funext fun o => ?_))
    rcases o with ⟨_ | l, bk⟩
    · rfl
    · dsimp only [Option.elim]
      refine congrArg (sample (unif (Party p → Rows p Fq)) >>= ·) (funext fun u => ?_)
      rw [map_eq_pure_bind]; rfl
theorem hostBy_eqv {rd rd' : Prop → Mem p π → (x : In p π) → One p π x.Out} (e : ∀ b m x, Eqv (rd b m x) (rd' b m x)) (x m) :
    Eqv (hostBy z keys ω enc Γ H E rd x m) (hostBy z keys ω enc Γ H E rd' x m) := by
  have back (m) {α : Type} (c : Code p π α) (b) : Eqv (c.serve (backing z (rd True m)) b) (c.serve (backing z (rd' True m)) b) :=
    .serve (fun x b => by cases x; exacts [.refl _, (e _ _ _).map _]) c b
  rcases x with x | mv
  · exact (e _ _ _).map _
  rcases move_cases mv m.state with h | ⟨n, M, e, a, b, x, rfl, hx⟩
  · rw [hostBy_other z keys ω enc Γ H E _ m h, hostBy_other z keys ω enc Γ H E _ m h]
    exact (back _ _ _).map _
  · simp only [hostBy, Move.proc, hx]
    refine (Eqv.refl _).bind fun c => (back _ _ _).bind fun o => ?_
    rcases o with ⟨_ | l, bk⟩
    · exact .refl _
    · exact (Eqv.refl _).bind fun u => (back _ _ _).map _
theorem hostBy_one (κ : Keys p) (x) (m : Mem p π) (hm : m.state.procs.length ≤ p.procs) :
    ((fun r => (r.1, r.2.state, r.2.book)) <$> hostBy z (nth κ) ω enc Γ H E (fun _ _ => call) x m).Same
      (hostWith z enc Γ H E (keyAt κ) x (m.state, m.book)) := by
  rcases x with x | mv
  · exact .of_eq (by simp only [hostBy, hostWith, answerWith, answer, within, ask, serve_map, serve_call, Functor.map_map])
  rcases move_cases mv m.state with h | ⟨n, M, e, a, b, x, rfl, hx⟩
  · have : answerWith enc Γ H E (keyAt κ) (.inr mv) m.state = drive enc Γ H E mv m.state := by
      cases mv with
      | deal n M e a b =>
        have : m.state.procs[n]? = none := h.resolve_left fun h => h rfl
        simp only [answerWith, drive, Move.proc, this]; rfl
      | _ => simp only [answerWith, answer]
    rw [hostBy_other z _ ω enc Γ H E _ m h]
    exact .of_eq (by simp only [hostWith, this, within_by, Functor.map_map])
  · have hn : n < p.procs := (List.getElem?_eq_some_iff.1 hx).1.trans_le hm
    have e1 : m.state.procs.set n x = m.state.procs := by
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx; simp
    have hk : nth κ n = κ ⟨n, hn⟩ := dif_pos hn
    simp only [hostBy, Move.proc, hx, hostWith, answerWith, Option.elim, dealWith, keyAt, dif_pos hn, pure_bind, within_by,
      serve_map, serve_seq, serve_sample, map_bind, Functor.map_map, hk]
    refine .right _ fun c => .right _ fun o => ?_
    rcases o with ⟨_ | l, bk⟩
    · exact .of_eq (by simp [e1])
    · dsimp only
      rw [map_bind]
      refine .trans (.right _ fun u => .of_eq ?_) (.sample_const (unif (Party p → Rows p Fq)) _)
      rw [Functor.map_map]; rfl
/-- The single table, with the reads ahead that game 1 makes. -/
theorem one_table (κ : Keys p) (𝒜 : Player p π α) (φ : α → State p π → ℝ≥0∞) :
    mean (lawWith (hostOn z enc Γ H E (keyAt κ)) 𝒜 ((⟨[], [], []⟩, .empty), fun _ => none)) (fun r => φ r.1 r.2.1.1) =
      mean (lawWith (under (ro In.law) (hostBy z (nth κ) ω enc Γ H E fun b m x => before (nth κ) b m x >>= fun _ => call x)) 𝒜
        (Mem.start.1, fun _ => none)) fun r => φ r.1 r.2.1.state := by
  rw [← mean_lawWith_serve (ro In.law) _ 𝒜 Mem.start.1 _ fun r => φ r.1.1 r.1.2.state]
  have := Eqv.serve (hostBy_eqv z (nth κ) ω enc Γ H E fun b m x => Eqv.unused (before (nth κ) b m x) (call x)) 𝒜 Mem.start.1 _ pure
    (fun _ => none) fun r => φ r.1 r.2.state
  rw [bind_pure, bind_pure] at this
  rw [this, mean_lawWith_serve]
  refine (abs_inv (fun u : Mem p π × Tab In.Out => ((u.1.state, u.1.book), u.2)) (Inv := fun u => u.1.state.procs.length ≤ p.procs)
    (fun x u hu => ?_) (fun x u hu r hr => ?_) 𝒜 (s := (Mem.start.1, fun _ => none)) (Nat.zero_le _) fun r => φ r.1 r.2.1.1).symm
  · rw [hostOn, under, under, ← hostBy_one z ω enc Γ H E κ x u.1 hu, lawWith_map, PMF.map_comp, PMF.map_comp]
    rfl
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have : ((y.1.1, y.1.2.state, y.1.2.book), y.2) ∈ (lawWith (ro In.law) (hostWith z enc Γ H E (keyAt κ) x
        (u.1.state, u.1.book)) u.2).support := by
      rw [← hostBy_one z ω enc Γ H E κ x u.1 hu]
      exact mem_lawWith_map.2 ⟨y, hy, rfl⟩
    obtain ⟨w, hw, e⟩ := mem_lawWith_map.1 this
    have := (lawWith_leaves (lv_serve (answerWith_keeps enc Γ H E (keyAt κ) x u.1.state) _ _) _ w hw).2 hu
    simp only [Prod.mk.injEq] at e
    exact e.1.2.1 ▸ this
end Gyre.Keyed
