import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.KeyMakingRuns
import Refine.MoulinMajorityFull.Proof.KeyRunOnRounds
import Refine.MoulinMajorityFull.Proof.WireRounds
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset

theorem map_getD_range6 {α β : Type} (l : List α) (d : α) (f : α → β) {n : ℕ} (hl : l.length = n) :
    (List.range n).map (fun i => f (l.getD i d)) = l.map f := by
  subst hl
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < l.length := by simpa using h2
  simp [List.getElem?_eq_getElem hj]

theorem round_live6 : ∀ l : List (Fp × Fp), (mergeRound l).Live
  | x :: y :: l => by
    show ((fun z => (x.1 + z.1 0, z.1 1) :: z.2) <$> (mulShared (if l = [] then 1 else 2) (fun _ => x.2)
      fun i => if i = 0 then y.1 else y.2).par (mergeRound l)).Live
    rw [Program.live_map]
    exact Program.live_par (by unfold mulShared maskedOpen openRelations; exact trivial) (round_live6 l)
  | [_] => trivial
  | [] => trivial

theorem rounds_sends_two {n : ℕ} {l : List (Fp × Fp)} (h : 2 ≤ l.length) : (mergeRounds (n + 1) l).Flies := by
  match l, h with
  | x :: y :: l', _ =>
    show (mergeRound (x :: y :: l') >>= mergeRounds n).Flies
    refine (Program.Flies.bind ?_ _).1
    show ((fun z => (x.1 + z.1 0, z.1 1) :: z.2) <$> (mulShared (if l' = [] then 1 else 2) (fun _ => x.2)
      fun i => if i = 0 then y.1 else y.2).par (mergeRound l')).Flies
    rw [Program.flies_map]
    exact Program.flies_par (by unfold mulShared maskedOpen openRelations; exact trivial) (round_live6 l')
      (.inl (by unfold mulShared maskedOpen openRelations; exact trivial))

theorem clog_6 : Nat.clog 2 6 = 3 := by
  repeat (rw [Nat.clog_of_two_le (by norm_num) (by norm_num)]; norm_num)

theorem clog_3 : Nat.clog 2 3 = 2 := by
  repeat (rw [Nat.clog_of_two_le (by norm_num) (by norm_num)]; norm_num)

def Keeps (m m' : Prog) : Prop :=
  m.wires ≤ m'.wires ∧ m.lists <+: m'.lists ∧ ∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w

theorem Keeps.of_grows {m m' : Prog} {n : ℕ} (g : m.Grows m' n) : Keeps m m' :=
  ⟨g.wires.1, g.lists.1, fun w hw ys => (g.old w hw).2 ys⟩
theorem Keeps.land (m : Prog) (s : List Fp) : Keeps m (m.land s) := ⟨le_rfl, List.prefix_rfl, fun _ _ _ => rfl⟩
theorem Keeps.trans {m m' m'' : Prog} (a : Keeps m m') (b : Keeps m' m'') : Keeps m m'' :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, fun w hw ys => (b.2.2 w (lt_of_lt_of_le hw a.1) ys).trans (a.2.2 w hw ys)⟩

theorem _root_.Refine.MoulinMajorityFull.Prog.Has.keep {m m' : Prog} {v : Wv} {k : ℕ} {f : Ys → ℕ → Fp} (h : m.Has v k f) (g : Keeps m m') : m'.Has v k f := by
  have get : ∀ i < k, v.get m'.lists i = v.get m.lists i := by
    intro i hi
    unfold Wv.get
    split
    · rfl
    · next e =>
      obtain ⟨t, ht⟩ := g.2.1
      have := h.listed e
      rw [← ht, List.getD_append _ _ _ _ (by omega)]
  refine ⟨h.len, fun e => (h.listed e).trans g.2.1.length_le, fun i hi => ?_⟩
  rw [get i hi]
  have a := h.val i hi
  exact ⟨lt_of_lt_of_le a.1 g.1, fun ys => (g.2.2 _ a.1 ys).trans (a.2 ys)⟩

theorem _root_.Refine.MoulinMajorityFull.Circ.Holds.keep {m m' : Prog} {w : program.Wires} {k : ℕ} {f : Ys → ℕ → Fp} (h : Holds m w k f) (g : Keeps m m')
    (hw : ∀ x, m'.wait x = false) : Holds m' w k f :=
  ⟨h.plain, h.has.keep g, fun ⟨_, _, e⟩ => by rw [hw] at e; cases e⟩

theorem FourthAt.keep {m m' : Prog} {x : key.Fourth} {e : ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp}
    (h : FourthAt m x e pv) (g : Keeps m m') (hw : ∀ x, m'.wait x = false) : FourthAt m' x e pv :=
  ⟨h.cands, h.pairs, fun i hi =>
    let ⟨a, b, c', d⟩ := h.each i hi; ⟨a.keep g hw, b, c'.keep g, d⟩⟩

theorem getD_mem_of {α : Type} {l : List α} {j : ℕ} (d : α) (h : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem afterRounds_sends {k : ℕ} (r : Row) (kept e tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp)
    (L : ℕ → List (Fp × Fp)) (fl : ∀ i < 6, (mergeRounds (k + 1) (L i)).Flies) :
    (afterRounds r kept e tv gs pv (k + 1) L).Flies := by
  exact (keyAnd_sends (by exact trivial) fl).2

theorem after4_stage_sends (row : Row) (kept E sq : ℕ → Fp) (pv : ℕ → ℕ → Fp) : (after4 row kept E sq pv).Flies := by
  have ft : (reveal 5632 [(after 33 kept, sq)] (0 : ℕ → Fp)).Flies := trivial
  rw [after4_eq row kept E sq pv (fun i => (candNum E i (pv i)).segmentsC P) fun _ _ => rfl]
  exact (keyAnd_sends ((ft.bind _).1.bind _).1.live fun j _ => by
    rw [← segments_eq]; exact rounds_sends_two (by simp [Num.segments, candNum])).2

theorem six_send {m : Prog} {ys : Ys} {L : List (List (ℕ × ℕ))} {K : List (List (Fp × Fp))} (h : m.SegsAt ys L K) {n : ℕ}
    (hl : L.map (·.length) = List.replicate 6 n) (hn : 2 ≤ n) : K.length = 6 ∧ ∀ k, ∀ j < 6, (mergeRounds (k + 1) (K.getD j [])).Flies := by
  rw [segsAt_lengths h] at hl
  have h6 : K.length = 6 := by simpa using congrArg List.length hl
  refine ⟨h6, fun k j hj => rounds_sends_two ?_⟩
  have : (K.getD j []).length ∈ K.map (·.length) := List.mem_map_of_mem (getD_mem_of [] (by omega))
  rw [hl] at this
  rw [List.eq_of_mem_replicate this]; exact hn
theorem six_halved {L L' : List (List (ℕ × ℕ))} {n : ℕ} (hl : L.map (·.length) = List.replicate 6 n)
    (h : L'.map (·.length) = L.map fun l => (l.length + 1) / 2) : L'.map (·.length) = List.replicate 6 ((n + 1) / 2) := by
  rw [h, show L.map (fun l => (l.length + 1) / 2) = (L.map (·.length)).map (fun n => (n + 1) / 2) by
    simp [List.map_map, Function.comp_def], hl]
  simp
theorem six_sizes {L : List (List (ℕ × ℕ))} {n : ℕ} (hl : L.map (·.length) = List.replicate 6 n) :
    roundsLeft L = Nat.clog 2 n ∧ roundSize L = 6 * joinCount n ∧ roundRoom L = 24 * joinCount n + 6 * (n / 2) := by
  have e1 : roundsLeft L = ((L.map (·.length)).map (Nat.clog 2)).foldl max 0 := by simp [roundsLeft, List.map_map, Function.comp_def]
  have e2 : roundSize L = ((L.map (·.length)).map joinCount).sum := by simp [roundSize, List.map_map, Function.comp_def]
  have e3 : roundRoom L = 4 * roundSize L + ((L.map (·.length)).map (· / 2)).sum := by simp [roundRoom, List.map_map, Function.comp_def]
  rw [e3, e2, e1, hl]
  simp; omega

def bStage (row : Row) (kept e : ℕ → Fp) (tv hv : Ys → ℕ → Fp) (pv : ℕ → Ys → ℕ → Fp) (sv : Ys → Fp) (k : ℕ)
    (K : Ys → List (List (Fp × Fp))) (ys : Ys) : Program Fp (Outputs Fp) :=
  afterRounds row kept e (tv ys) (gmOf (hv ys), sv ys) (fun j => pv j ys) k (fun j => (K ys).getD j [])

end Refine.MoulinMajorityFull.Key
