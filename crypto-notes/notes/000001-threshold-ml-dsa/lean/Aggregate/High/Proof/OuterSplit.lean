import Aggregate.Flat.Proof.Shape
import Aggregate.Flat3.Proof.Fields
import Aggregate.Flat3.Proof.Play
import Aggregate.High.Statement.Outer
import Aggregate.Proof.Lazy
import Aggregate.Proof.Moduli
import Aggregate.Statement.QuantumKeys
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Same
import Fips204.Proof.Number
import Fips204.Proof.Ring
import Quantum.Extract.Proof.CellsBase
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
open Aggregate.Iop.Compile

/-! # A run in two parts, with the proof words changed between them -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Outer
open Aggregate.Flat3
open Aggregate.Reader (Nw cut NoSend)
variable {A B : Type} {D : Log}

/-- The step keeps the transcript and the tree. -/
def Spares (tr : Compile.Tree) (a : Act A) : Prop := ∀ ⦃D t x t'⦄, Yields D a t x t' → t'.link = t.link ∧ Same t t' tr
variable {tr : Compile.Tree}
theorem Spares.bind {a : Act A} {k : A → Act B} (ha : Spares tr a) (hk : ∀ x, Spares tr (k x)) : Spares tr (a >>= k) :=
  fun _ _ _ _ h => by
    obtain ⟨x, s, h1, h2⟩ := yields_bind.1 h
    exact ⟨(hk x h2).1.trans (ha h1).1, (ha h1).2.trans (hk x h2).2⟩
theorem spares_pure (x : A) : Spares tr (pure x) := fun _ _ _ _ h => by
  obtain ⟨-, rfl⟩ := yields_pure.1 h
  exact ⟨rfl, Same.of_eq rfl rfl _⟩
theorem spares_hint (n : ℕ) : Spares tr (hint n) := fun _ _ _ _ h =>
  let ⟨_, a, b, c⟩ := hint_still h; ⟨a, Same.of_eq b c _⟩
theorem spares_mapM {f : A → Act B} (hf : ∀ x, Spares tr (f x)) : ∀ l : List A, Spares tr (l.mapM f)
  | [] => fun _ _ _ _ h => by obtain ⟨-, rfl⟩ := yields_mapM_nil.1 h; exact ⟨rfl, Same.of_eq rfl rfl _⟩
  | a :: l => fun _ _ _ _ h => by
    obtain ⟨b, s, z, h1, h2, -⟩ := yields_mapM_cons.1 h
    exact ⟨(spares_mapM hf l h2).1.trans (hf a h1).1, (hf a h1).2.trans (spares_mapM hf l h2).2⟩
theorem spares_foldlM {f : B → A → Act B} (hf : ∀ b x, Spares tr (f b x)) : ∀ (l : List A) b, Spares tr (l.foldlM f b)
  | [], b => spares_pure b
  | a :: l, b => by rw [List.foldlM_cons]; exact (hf b a).bind (spares_foldlM hf l)
theorem spares_beside (a) : Spares tr (beside a) := (spares_hint _).bind fun _ => spares_pure _
theorem spares_paired : ∀ l, Spares tr (paired l)
  | [] => spares_pure _
  | [a] => (spares_beside a).bind fun _ => spares_pure _
  | a :: c :: l => by
    rw [paired]
    split
    · exact (spares_paired l).bind fun _ => spares_pure _
    · exact (spares_beside a).bind fun _ => (spares_paired (c :: l)).bind fun _ => spares_pure _
theorem spares_climb {tree : Compile.Tree} (ne : tr ≠ tree) (depth rows root) : Spares tr (climb tree depth rows root) := by
  refine (spares_mapM (fun x _ _ _ _ h => ?_) _).bind fun _ => (spares_foldlM (fun _ k =>
    (spares_paired _).bind fun _ => spares_mapM (fun x _ _ _ _ h => ?_) _) _ _).bind fun _ _ _ _ _ h => ?_
  · obtain ⟨u, -, -, rfl⟩ := yields_hashLeaf h
    exact ⟨rfl, funext fun j => if_neg fun e => ne e.1, fun _ _ => rfl⟩
  · obtain ⟨u, -, -, rfl⟩ := yields_hashNode h
    exact ⟨rfl, rfl, fun p e => if_neg fun e' => ne (by rw [← e, e']; rfl)⟩
  · obtain ⟨-, rfl⟩ := yields_need.1 h
    exact ⟨rfl, Same.of_eq rfl rfl _⟩

/-- The check reads no row of the tree. -/
def Misses (tr : Compile.Tree) : Iop Frame.Row A → Prop
  | .done _ => True
  | .send _ k => ∀ m, Misses tr (k m)
  | .commit _ _ k => ∀ m, Misses tr (k m)
  | .chal _ _ k => ∀ m, Misses tr (k m)
  | .read i _ _ k => tr ≠ Frame.tree i ∧ ∀ m, Misses tr (k m)
theorem misses_after {T : Type} {g : T → Iop Frame.Row A} (h : ∀ a, Misses tr (g a)) : ∀ p : Prot T, Misses tr (.after p g)
  | .done none => trivial
  | .done (some a) => h a
  | .send _ c => fun m => misses_after h (c m)
  | .chal _ _ c => fun m => misses_after h (c m)
/-- Whether the last step is a run of draws, or `b` if there is none. -/
def endsDrawn : List (Bool × ℕ) → Bool → Bool
  | [], b => b
  | x :: l, _ => endsDrawn l !x.1

theorem play_spares {p : Plan} {x : A} {t' : Tx} : ∀ {q : Iop Frame.Row A} {ss gs roots t b}, FollowsQ q ss → Misses tr q →
    (b = true → t.link.msg = []) → Yields D (play p q ss gs roots) t x t' →
    Same t t' tr ∧ (endsDrawn (ss.map Flat.shape) b = true → t'.link.msg = [])
  | .done none, _, _, _, _, _, _, _, _, h => by rw [play_done] at h; exact (yields_refuse h).elim
  | .done (some s), ss, _, _, _, _, hf, _, hb, h => by
    obtain rfl : ss = [] := by cases ss <;> exact hf
    rw [play_done] at h
    obtain ⟨rfl, rfl⟩ := yields_pure.1 h
    exact ⟨Same.of_eq rfl rfl _, hb⟩
  | .send M c, _, _, _, _, _, hf, hm, _, h => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_send hf
    rw [play_send] at h
    obtain ⟨w, s, h1, h2⟩ := yields_bind.1 h
    obtain ⟨-, -, e2, e3, -⟩ := yields_recv h1
    have := play_spares (b := false) (hf _) (hm _) nofun h2
    exact ⟨(Same.of_eq e2 e3 _).trans this.1, this.2⟩
  | .commit i M c, _, _, _, _, _, hf, hm, _, h => by
    obtain ⟨d, ss, rfl, -, -, hf⟩ := fq_commit hf
    rw [play_commit] at h
    obtain ⟨w, s, h1, h2⟩ := yields_bind.1 h
    obtain ⟨-, -, e2, e3, -⟩ := yields_recv h1
    have := play_spares (b := false) (hf _) (hm _) nofun h2
    exact ⟨(Same.of_eq e2 e3 _).trans this.1, this.2⟩
  | .chal C μ c, _, gs, _, _, _, hf, hm, _, h => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_chal hf
    rcases gs with _ | ⟨g, gs⟩
    · rw [play_none] at h
      exact (yields_refuse h).elim
    rw [play_chal] at h
    obtain ⟨m, s, h1, h2⟩ := yields_bind.1 h
    obtain ⟨w, u, hd, -, -, rfl, e1, e2, e3⟩ := yields_draws h1
    have := play_spares (b := true) (hf _) (hm _) (fun _ => by rw [e1]; rfl) h2
    exact ⟨(Same.of_eq e2 e3 _).trans this.1, this.2⟩
  | .read i n xs c, _, _, _, _, _, hf, hm, hb, h => by
    rw [play_read] at h
    obtain ⟨rows, s, h1, h⟩ := yields_bind.1 h
    obtain ⟨_, s', h2, h3⟩ := yields_bind.1 h
    have a := spares_mapM (tr := tr) (fun x => (spares_hint _).bind fun _ => spares_pure _) _ h1
    have b := spares_climb hm.1 _ _ _ h2
    have := play_spares (fq_read hf _) (hm.2 _) (by rw [b.1, a.1]; exact hb) h3
    exact ⟨(a.2.trans b.2).trans this.1, this.2⟩

theorem told_said : ∀ ch : Chain Srt, (told D ch).map Prod.fst = said ch
  | .first _ _ => rfl
  | .next ch _ _ _ => by rw [told, said, List.map_append, told_said ch]; rfl

/-- The first part opens the first tree and ends with draws. The second part opens the second tree, under the root that
the transcript holds. -/
theorem split {y : More.Pinned} (hp : (trees y).Small) {C μ} {c : C → Iop Frame.Row A} {k : A → Iop Frame.Row Unit}
    {ss ss' gs gs' roots} (hf : FollowsQ (.chal C μ c) ss) (hf' : ∀ a, FollowsQ (k a) ss')
    (hK : (trees y).Keeps (.chal C μ c) 0 1 0) (hK' : ∀ a r, (trees y).Keeps (k a) r 2 1)
    (hm : Misses (Frame.tree 1) (.chal C μ c)) (he : endsDrawn (ss.map Flat.shape) false = true)
    (hr : (trees y).round 1 < rounds ss) (ha : AllFit 8192 208 (ss ++ ss')) (hs : Single (ss ++ ss')) {t t' T : Tx} {a : A} {π}
    (h0 : t.link.past = none) (hb : ∀ tree, Bare t tree)
    (h : Yields D (play (trees y) (.chal C μ c) ss (0 :: gs) roots) t a t')
    (h' : Yields D (play (trees y) (k a) ss' gs' fun _ => secondRoot y t') { t' with rest := π } () T) :
    (∃ z, (hist D T.link)[0]? = some (cut t.link.msg, z)) ∧
    Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 (andThen (.chal C μ c) k) (ss ++ ss')) t.link ∧
    Grows D t.link T.link (rounds (ss ++ ss')) ∧ (∀ tree, (∀ i < 2, tree ≠ Frame.tree i) → Bare T tree) ∧
    ∀ i < 2, Bare T (Frame.tree i) ∨ ∃ rt, Planted D T (Frame.tree i) ((trees y).depth i) ((trees y).width i) rt ∧
      (i < 1 → rt = roots i) ∧ (1 ≤ i → ∃ a ∈ (hist D T.link)[(trees y).round i]?, ∀ j : Fin Frame.hw, a.1.at j = rt j) := by
  obtain ⟨f1, f2⟩ := allFit_append.1 ha
  have z : (hist D t.link).length = 0 := by rw [hist, h0]; rfl
  have loud : NoSend (ss ++ ss') := by obtain ⟨d, _, rfl, -⟩ := fq_chal hf; trivial
  obtain ⟨s1, quiet⟩ := play_spares (b := false) hf hm nofun h
  have b1 : Bare t' (Frame.tree 1) := (hb _).same s1
  obtain ⟨a1, g2, s2, p2⟩ := play_sound (T := T) (k := fun a => .done (some a)) (rest := []) (r' := [])
    (t := { t' with rest := π }) hp (fun _ _ _ h => h) (by rw [readQ_done]; exact ok_done) (hf' a) f2
    (by rw [List.append_nil]; exact Reader.single_right hs) (.inr (quiet he)) (hK' a _) le_rfl
    (fun i h1 h2 => by obtain rfl : i = 1 := by have : i < 2 := h2; omega
                       exact b1) h'
  rw [andThen_done, List.append_nil] at a1
  have keep : ∀ tree, tree ≠ Frame.tree 1 → Same t' T tree := fun tree e => s2 tree fun i h1 h2 => by
    obtain rfl : i = 1 := by have : i < 2 := h2; omega
    exact e
  have hT : ∀ tree j w, t'.rows tree j = some w → T.rows tree j = some w := fun tree j w e => by
    by_cases c : tree = Frame.tree 1
    · rw [c, b1.1] at e; cases e
    · rw [(keep tree c).1]; exact e
  have hK0 : (trees y).Keeps (.chal C μ c) (hist D t.link).length 1 0 := by rw [z]; exact hK
  obtain ⟨a2, g1, s3, p1⟩ := play_sound (k := k) hp hT a1 hf f1 hs (.inl loud) hK0 one_le_two (fun _ _ _ => hb _) h
  have a0 := play_first (k := k) hp hT a1 hf f1 hs hK0 one_le_two (fun _ _ _ => hb _) h
  refine ⟨z ▸ a0, a2, rounds_append _ _ ▸ g1.trans g2, fun tree e =>
    ((hb tree).same (s3 tree fun i _ hi => e i hi)).same (keep tree (e 1 one_lt_two)), fun i hi => ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have k0 := keep (Frame.tree 0) (by decide)
    exact (p1 0 le_rfl two_pos).imp (·.same k0) fun ⟨rt, c1, c2, _⟩ => ⟨rt, c1.same k0, c2, nofun⟩
  · refine (p2 1 le_rfl one_lt_two).imp_right fun ⟨rt, c1, c2, _⟩ => ⟨rt, c1, nofun, fun _ => ?_⟩
    obtain ⟨new, n1, -⟩ := a1
    have len : (trees y).round 1 < (hist D t'.link).length := by rw [g1.2.2, z]; omega
    refine ⟨(hist D t'.link)[(trees y).round 1], by
      rw [Option.mem_def, n1, List.getElem?_append_left len, List.getElem?_eq_getElem len], fun j => ?_⟩
    have e : t'.link.past.elim [] said = (hist D t'.link).map Prod.fst := by
      rw [hist]; cases t'.link.past
      · rfl
      · exact (told_said _).symm
    rw [c2 one_lt_two, secondRoot, e, List.getD_eq_getElem _ _ (by simpa using len), List.getElem_map]

end Aggregate.High
