import Common.Hops.Proof.Eval
import Cost.Proof.BoxDraw
import Cost.Proof.ShapeSet
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.BoxAnnex
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Library.Programs.Sparse
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common Function
open Cost.Data (code)
open scoped ENNReal
variable {Q α β ι : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {n n' n'' k b s : ℕ}
  {r : Cost.Rep α}

theorem ex_fold {f : β → α → Prog Q R β} {b : β} {l : List α} (I : List α → Cost.Rep β) (h : Ev E v l (many r k) c n)
    (h' : Ev E v b (I l) c' n') (step : ∀ d a t, l = d ++ a :: t → ∀ y u w, r a u → I (a :: t) y w →
      Cost.Ex E δ J (pair (pair v w) u) (f y a) (I t) c'' n'') :
    Cost.Ex E δ J v (l.foldlM f b) (I []) (foldCode c c' c'') (n + n' + k * (n'' + k.size + 23) + 16) := by
  obtain ⟨x, y, m, e₁, h1, h4, h5⟩ := evTwice h h'
  refine ⟨?_⟩
  rw [foldlM_rounds, run, run, run, run, e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Cost.again _ x.rounds (pair v (pair x y))) _) _)
  rw [h1.2.1]
  refine ((Sim.again (r' := fun b w => I [] b w.snd.snd) (left := fun i _ => i * (n'' + k.size + 23) + 1)
    (S := fun i s w => (∃ d, l = d ++ s.1) ∧ s.1.length = i ∧ w.fst = v ∧ many r k s.1 w.snd.fst ∧ I s.1 s.2 w.snd.snd)
    (fun s w h => ⟨List.length_eq_zero_iff.1 h.2.1 ▸ h.2.2.2.2, by omega⟩) ?_ _ _ _ ⟨⟨[], rfl⟩, rfl, rfl, h1, h4⟩).right' _).right _ ?_
  · rintro i ⟨_ | ⟨a, l'⟩, b⟩ w ⟨⟨d, g1⟩, g2, rfl, g4, g5⟩
    · cases g2
    obtain ⟨u, t, e, g6, g7⟩ := g4.split
    have := step d a l' g1 b w.snd.fst.fst _ (by rw [e]; exact g6) g5
    refine ((((this.out.maps (fun b => Sum.inl (l', b)) _).right' _).right' _).right' _).mono ?_
    rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨b', z, ⟨k1, k2⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have := Nat.size_le_size (g2 ▸ g4.1 : i + 1 ≤ k)
    exact ⟨by simp [Val.fst], ⟨⟨d ++ [a], by simpa using g1⟩, by simpa using g2, rfl,
      by change many r k l' w.snd.fst.snd; rw [e]; exact g7, k1⟩, by simp only [Nat.size_one, Nat.succ_mul]; omega⟩
  · rintro b _ g ⟨z, ⟨k1, k2⟩, rfl⟩
    have := Nat.mul_le_mul_right (n'' + k.size + 23) h1.1
    exact ⟨k1, by simp only; omega⟩
theorem ex_skip {l : PMF α} {p : α → Prog Q R β} {r' : Cost.Rep β} (h : ∀ x, Cost.Ex E δ J v (p x) r' c n) : Cost.Ex E δ J v (sample l >>= p) r' c n := by
  have e := Sim.drawn (δ := δ) (J := J) l id (fun _ => ()) (k := p) (k' := fun _ => run E c v) fun x _ => (h x).out
  rw [PMF.map_id, show l.map (fun _ => ()) = PMF.pure () from PMF.map_const ..] at e
  exact ⟨.alike (.refl _) (Alike.sure () fun _ => run E c v).symm e⟩
variable [Fintype (ι → α)] [Nonempty (ι → α)] [Fintype α] [Nonempty α]
theorem unif_update (i : ι) : (unif (ι → α)).bind (fun f => (unif α).map (update f i)) = unif (ι → α) := by
  have e : Bijective fun x : (ι → α) × α => (update x.1 i x.2, x.1 i) :=
    Involutive.bijective fun x => by simp
  have h := congrArg (PMF.map Prod.fst) (@unif_bij _ _ inferInstance inferInstance inferInstance inferInstance _ e)
  rw [PMF.map_comp, unif_pair, PMF.map_bind, PMF.map_bind] at h
  simp only [PMF.map_comp] at h
  exact h.trans (by simp [Function.comp_def, PMF.map, PMF.bind_pure])
theorem alike_sparse : ∀ l : List ι, Alike (sample (unif (ι → α)) : Prog Q R _)
    (sample (unif (ι → α)) >>= fun f => l.foldlM (fun f i => update f i <$> sample (unif α)) f)
  | [] => .refl _
  | i :: l => by
    refine (alike_sparse l).trans ?_
    conv => lhs; rw [← unif_update i]
    refine ((alike_bind _ _).bind_left _).trans ?_
    change Alike (Prog.bind (Prog.bind _ _) _) _
    rw [bind_bind]
    exact Alike.bind_right _ fun x => (alike_map _ _).bind_left _
theorem mute_sparse : ∀ (l : List ι) (f : ι → α), Cost.Mute (l.foldlM (fun f i => update f i <$> sample (unif α)) f : Prog Q R _)
  | [], _ => trivial | _ :: l, _ => fun _ => mute_sparse l _
def atList [Data ι] (l : List ι) (e : ℕ) (r : Cost.Rep α) : Cost.Rep (ι → α) :=
  fun f w => (∀ i ∈ l, r (f i) (w.get (code i).path)) ∧ w.size ≤ l.length * e + 1
abbrev putCode : Code := ap .put (.comp .snd (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd)
theorem ev_put [Data ι] [j : Inj ι] {d : List ι} {a : ι} {f : ι → α} {x : α} {w u y : Val} (hw : atList d (4 * b + s) r f w)
    (hu : sized b a u) (hy : r x y) (hs : y.size ≤ s) :
    Ev E (pair (pair (pair v w) u) y) (update f a x) (atList (d ++ [a]) (4 * b + s) r) putCode (2 * b + 12) := by
  refine ⟨w.put u.path y, 5 + 5 + 1 + 2 * u.size + 1, rfl, ⟨fun i hi => ?_, ?_⟩, by have := hu.2; omega⟩
  · rw [hu.1, get_put]
    by_cases e : i = a
    · rw [e, if_pos rfl, update_self]; exact hy
    · rw [if_neg fun e' => e (j.out e'), update_of_ne e]; exact hw.1 i (by simpa [e] using hi)
  · have := size_put y u.path w; have := length_path u; have := hu.2; have := hw.2
    rw [List.length_append, List.length_singleton, Nat.succ_mul]; omega
abbrev sparseCode (c c' : Code) : Code := foldCode c (.num 0) (.comp putCode (.pair .id (.comp c' (.comp .fst .fst))))
theorem ex_sparse [Data ι] [Inj ι] {l : List ι} (h : Ev E v l (many (sized b) k) c n) (h' : Cost.Ex E δ J v (sample (unif α)) r c' n')
    (hs : ∀ x w, r x w → w.size ≤ s) : Cost.Ex E δ J v (sample (unif (ι → α))) (atList l (4 * b + s) r) (sparseCode c c')
      (n + 1 + k * (n' + 2 * b + 19 + k.size + 23) + 16) := by
  refine Ex.alike (alike_sparse l) (ex_skip fun f => ?_) (.mute _ (mute_sparse l))
  refine (ex_fold (n'' := n' + 2 * b + 19) (fun t f w => ∀ d, l = d ++ t → atList d (4 * b + s) r f w) h
    ⟨_, _, rfl, fun d e => ?_, le_rfl⟩ fun d a t e y u w hu hw => ?_).mono (fun f w g => g l (by simp)) le_rfl
  · obtain rfl : d = [] := by simpa using e
    exact ⟨by simp, by simp [Val.size]⟩
  · refine ((h'.after (v := pair (pair v w) u) (c' := .comp .fst .fst) rfl).mapThrough fun z =>
      (ev_put (hw d e) hu z.ok (hs _ _ z.ok)).as fun _ g d' e' => ?_).mono (fun _ _ => id) (by omega)
    obtain rfl : d' = d ++ [a] := List.append_cancel_right (e'.symm.trans (by simpa using e))
    exact g
end Rime.Counted.Library.Programs.Sparse
