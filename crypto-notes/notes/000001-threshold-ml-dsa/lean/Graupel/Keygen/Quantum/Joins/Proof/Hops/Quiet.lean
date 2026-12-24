import Graupel.Keygen.Quantum.Joins.Proof.Plan
import Graupel.Keygen.Quantum.Proof.Late.HopClash
import Graupel.Keygen.Quantum.Proof.Late.HopCounts
/-! # Programs over the key store, with the oracles of signing and the streams private -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Hush
open Classical Finset Function Common Whole Links
open Common.Channels (win)
open scoped ENNReal
variable {Λ : Tools} {N : ℕ} {C : Finset Party} {β γ σ τ : Type}

def back (P : Prog (Prim Λ) (Prim.Ans Λ) β) : Steps Λ β := P.via fun x => .ask (.inr x) .ret
def turn : (y : (Oracle ⊕ Stream) ⊕ Prim Λ) → Prog (Prim Λ ⊕ Oracle ⊕ Stream) (Two (Prim.Ans Λ) (Two Oracle.Ans Stream.Ans))
    (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ) y)
  | .inl z => .ask (.inr z) .ret | .inr x => .ask (.inl x) .ret
def quietAt (T : Whole.Answers) (Z : Steps Λ β) : Prog (Prim Λ) (Prim.Ans Λ) β := Prod.fst <$> (Z.via turn).serve (keeps Whole.dist) T
theorem quiet_eq (Z : Steps Λ β) : quiet Z = quietAt (fun _ => none) Z := by
  unfold quiet aside quietAt
  congr 3
theorem quiet_some {T : Whole.Answers} {z v} (e : T z = some v) (k : _ → Steps Λ β) : quietAt T (.ask (.inl z) k) = quietAt T (k v) := by
  show Prod.fst <$> (keeps Whole.dist (.inr z) T >>= _) = _
  simp only [keeps, e]; rfl
theorem quiet_none {T : Whole.Answers} {z} (e : T z = none) (k : _ → Steps Λ β) :
    quietAt T (.ask (.inl z) k) = .draw (Whole.dist z) fun v => quietAt (@update _ _ (fun _ _ => propDecidable _) T z (some v)) (k v) := by
  show Prod.fst <$> (keeps Whole.dist (.inr z) T >>= _) = _
  simp only [keeps, e]; rfl
theorem quiet_prim (T : Whole.Answers) (x) (k : _ → Steps Λ β) : quietAt T (.ask (.inr x) k) = .ask x fun r => quietAt T (k r) := rfl
theorem quiet_back (T : Whole.Answers) (P : Prog (Prim Λ) (Prim.Ans Λ) β) : quietAt T (back P) = P := by
  induction P with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem quiet_bind (T : Whole.Answers) (Z : Steps Λ β) (E : β → Prog (Prim Λ) (Prim.Ans Λ) γ) :
    quietAt T (Z >>= fun r => back (E r)) = quietAt T Z >>= E := by
  induction Z generalizing T with
  | ret a => exact quiet_back T _
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with z | x
    · rcases e : T z with _ | v
      · exact (quiet_none e _).trans ((congrArg (Prog.draw _) (funext fun v => ih v _)).trans (congrArg (· >>= E) (quiet_none e k)).symm)
      · exact (quiet_some e _).trans ((ih v T).trans (congrArg (· >>= E) (quiet_some e k)).symm)
    · exact congrArg (Prog.ask x) (funext fun r => ih r T)
theorem same_quiet (T : Whole.Answers) (Z : Steps Λ β) : (inLeft (ro Whole.dist) Z T).Same (quietAt T Z) := by
  induction Z generalizing T with
  | ret a => exact .refl _
  | draw l k ih => exact Prog.Same.right (sample l) fun b => ih b T
  | ask y k ih =>
    rcases y with z | x
    · rw [inLeft, Prog.draw_eq]
      rcases e : T z with _ | v
      · rw [ro_none _ e, quiet_none e]
        exact (Prog.Same.sample_map _ _ _).trans (Prog.Same.right (sample (Whole.dist z)) fun v => ih v _)
      · rw [ro_some _ e, quiet_some e]
        exact (Prog.Same.sample_pure _ _).trans (ih v T)
    · exact Prog.Same.call_right x fun r => ih r T
theorem win_quiet (h : Hosting (Prim.Ans Λ) σ) (Z : Steps Λ Prop) (s : σ) :
    win (both (ro Whole.dist) h) (back (quiet Z)) (fun _ => none, s) = win (both (ro Whole.dist) h) Z (fun _ => none, s) := by
  rw [win_inLeft, win_inLeft, win, win, same_quiet, same_quiet, quiet_back, quiet_eq]
theorem fresh_quiet {Z : Steps Λ β} {S} (T : Whole.Answers) (u : Fresh Λ N C Z S) : Fresh Λ N C (back (quietAt T Z)) S := by
  induction Z generalizing T S with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b T (u b hb)
  | ask y k ih =>
    rcases y with z | x
    · rcases e : T z with _ | v
      · rw [quiet_none e]; exact fun v _ => ih v _ (u v)
      · rw [quiet_some e]; exact ih v T (u v)
    · cases x <;> first | exact ⟨u.1, fun r => ih r T (u.2 r)⟩ | exact ⟨u.1, u.2.1, fun r => ih r T (u.2.2 r)⟩
theorem calls_quiet {o : (Oracle ⊕ Stream) ⊕ Prim Λ → Bool} {Z : Steps Λ β} {n} (T : Whole.Answers) (u : Law.Calls o Z n) :
    Law.Calls o (back (quietAt T Z)) n := by
  induction Z generalizing T n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b T (u b hb)
  | ask y k ih =>
    rcases y with z | x
    · rcases e : T z with _ | v
      · rw [quiet_none e]; exact fun v _ => Law.calls_mono (ih v _ (u.2 v)) (Nat.sub_le ..)
      · rw [quiet_some e]; exact Law.calls_mono (ih v T (u.2 v)) (Nat.sub_le ..)
    · exact ⟨u.1, fun r => ih r T (u.2 r)⟩
theorem acts_back {q d k} {P : Prog (Prim Λ) (Prim.Ans Λ) β} [Nonempty β] (u : Acts onG q d k fun _ : Unit => P) :
    Acts Late.onSteps q d k fun _ : Unit => back P := by
  refine (u.serve (g := fun _ x (s : Unit) => (·, s) <$> (.ask (.inr x) .ret : Steps Λ _)) (fun _ => ())
    (fun _ x s hx => ⟨.ask (.inr x) .ret, ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩)
    fun _ x s hx => ⟨by cases x <;> first | exact le_rfl | exact absurd rfl hx, fun _ => trivial⟩).same fun _ => Prog.Same.of_eq ?_
  rw [serve_still, Functor.map_map]; exact (id_map _).symm

/-! ## The real store -/
abbrev Cells (Λ : Tools) := Tab (Two Links.Public.Ans (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)))
def signing : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist → Bool | .inl (.inl _) => true | _ => false
def blank (T : Cells Λ) : Cells Λ := fun z => if signing z then none else T z
def signs (T : Cells Λ) : Whole.Answers := fun z => T (.inl (.inl z))
theorem law_blank (p : Base Λ β) (u : Law.Calls signing p 0) (T : Cells Λ) :
    (lawWith (ro (Late.Clash.law Λ)) p T).map (fun r => (r.1, signs r.2, blank r.2)) =
      (lawWith (ro (Late.Clash.law Λ)) p (blank T)).map fun r => (r.1, signs T, r.2) := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : β × Cells Λ => (r.1, signs T, r.2)) (a, blank T)).symm
  | draw l k ih =>
    refine ext_mean fun φ => ?_
    simp only [lawWith, PMF.map_bind, mean_bind]
    exact mean_congr _ fun b hb => congrArg (mean · φ) (ih b (u b hb) T)
  | ask z k ih =>
    have no : signing z = false := by simpa using u.1
    have e : blank T z = T z := by simp [blank, no]
    have next (v) (T : Cells Λ) := ih v (Law.calls_mono (u.2 v) (Nat.sub_le ..)) T
    simp only [lawWith, PMF.map_bind]
    rcases e' : T z with _ | v
    · rw [ro_none _ e', ro_none _ (e.trans e'), PMF.bind_map, PMF.bind_map]
      refine congrArg _ (funext fun v => (next v _).trans ?_)
      have a : blank (update T z (some v)) = update (blank T) z (some v) := funext fun y => by
        by_cases c : y = z
        · subst c; simp [blank, no]
        · simp [blank, update_of_ne c]
      have b : signs (update T z (some v)) = signs T := funext fun y => update_of_ne (fun c => by subst c; cases no) ..
      rw [a, b]; rfl
    · rw [ro_some _ e', ro_some _ (e.trans e'), PMF.pure_bind, PMF.pure_bind]
      exact next v T
theorem ring_quiet (x) (w : Links.Ring Λ) : Law.Calls signing (Links.Ring.answer N C x w) 0 := by
  have st (i j y) : Law.Calls signing (w.stream C i j y) 0 := by
    unfold Ring.stream; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  have zero (i ι h) : Law.Calls signing (w.zeroShare N C i ι h) 0 := Law.calls_map.2 (Hop.calls_each (n := 0) fun j => by
    split_ifs; exacts [Law.calls_map.2 (st ..), trivial])
  cases x with
  | link | reveal => trivial
  | pad => exact Law.calls_map.2 (zero ..)
  | tag | test | point | encrypt | decrypt | stored => exact Law.calls_map.2 (st ..)
  | masks | errors | coinKey | G => exact ⟨le_rfl, fun _ => trivial⟩
  | vow i h x =>
    simp only [Links.Ring.answer]; split
    · trivial
    · exact Hop.calls_le (m := 0) (zero ..) (fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) le_rfl
theorem store_split (Z : Steps Λ Prop) : win (store Λ N C) Z (.init Λ, fun _ => none) =
    win (both (ro Whole.dist) fun x => store Λ N C (.inr x)) Z (fun _ => none, .init Λ, fun _ => none) := by
  have := lawWith_abs (h := store Λ N C) (h' := both (ro Whole.dist) fun x => store Λ N C (.inr x))
    (fun u : Links.Ring Λ × Cells Λ => (signs u.2, u.1, blank u.2)) (fun y ⟨w, T⟩ => ?_) Z (.init Λ, fun _ => none)
  · rw [win, win, ← show _ = lawWith _ Z (fun _ => none, .init Λ, fun _ => none) from
      this.trans (congrArg (lawWith _ Z) (Prod.ext rfl (Prod.ext rfl (funext fun _ => ite_self _)))), mean_map]
  rcases y with z | x
  · have law : Late.Clash.law Λ (.inl (.inl z)) = Whole.dist z := by cases z <;> rfl
    show PMF.map _ (PMF.map _ (lawWith (ro (Late.Clash.law Λ)) (.ask (.inl (.inl z)) fun r => .ret (r, w)) T)) = PMF.map _ (ro Whole.dist z (signs T))
    simp only [lawWith]
    rcases e : T (.inl (.inl z)) with _ | v
    · rw [ro_none _ e, ro_none (T := signs T) _ e, PMF.bind_map, law, PMF.map_comp, PMF.map_comp, PMF.map_bind]
      refine congrArg _ (funext fun v => (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)))))
      · funext y
        by_cases c : y = z
        · subst c; simp [signs]
        · refine (dif_neg fun a => c (Sum.inl.inj (Sum.inl.inj a))).trans ?_
          simp only [comp_apply, update, dif_neg c]; rfl
      · funext y
        by_cases c : y = .inl (.inl z)
        · subst c; rfl
        · simp [blank, update_of_ne c]
    · rw [ro_some _ e, ro_some (T := signs T) _ e, PMF.pure_bind, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · have := congrArg (PMF.map fun r : (_ × Links.Ring Λ) × Whole.Answers × Cells Λ => (r.1.1, r.2.1, r.1.2, r.2.2)) (law_blank _ (ring_quiet (N := N) (C := C) x w) T)
    rw [PMF.map_comp, PMF.map_comp] at this
    refine (PMF.map_comp ..).trans (this.trans ?_)
    rw [both, store, under, PMF.map_comp]; rfl
theorem store_quiet (Z : Steps Λ Prop) :
    win (store Λ N C) (back (quiet Z)) (.init Λ, fun _ => none) = win (store Λ N C) Z (.init Λ, fun _ => none) := by
  rw [store_split, store_split, win_quiet]
end Graupel.Keygen.Quantum.Joins.Hush
