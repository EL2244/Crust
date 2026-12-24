import RobustTables.Proof.Coded.Tidy
import RobustTables.Proof.Coded.Yields

/-! # Messages of honest provers, on lists and on functions -/
noncomputable section
namespace RobustTables.Coded
open Common Finset Function Classical RobustTools
namespace Talking
open Tidy
variable {G : Checks} {W : G.Rg → Type} (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G W)

theorem write_read (n : ℕ) (t : Talk G) (h : t.Short n) : Talk.write n t.read = t := by
  simp only [Talk.write, Talk.read, List.map_map]
  conv_rhs => rw [← List.map_id t]
  refine List.map_congr_left fun y hy => Prod.ext (funext fun c => ?_) rfl
  show trim ((List.range n).map ((y.1 c).getD · 0)) = y.1 c
  rw [range_getD _ (h y hy c).2, trim_zeros, (h y hy c).1]
theorem read_concat (t : Talk G) (e : Part G) (a : G.Coins) : Talk.read (t ++ [(e, a)]) = t.read ++ [(e.read, a)] := by simp [Talk.read]
theorem length_read (t : Talk G) : t.read.length = t.length := List.length_map _
theorem short_concat {n : ℕ} {t : Talk G} (h : t.Short n) {e : Part G} (he : e.Short n) (a : G.Coins) : Talk.Short n (t ++ [(e, a)]) := fun y hy => by
  rcases List.mem_append.1 hy with c | c
  · exact h y c
  · rw [List.mem_singleton.1 c]; exact he
theorem laid_short {n : ℕ} (hn : 16 ≤ n) (small : Small n S) (c : G.Rg) (k : ℕ) (g : ℕ → G.K c) : trim (laid S c k g) = laid S c k g ∧ (laid S c k g).length ≤ n := by
  refine ⟨trim_trim _, (length_trim _).trans ?_⟩
  have b : (S c).blocks.getD (k - 1) 0 ≤ 8 := by
    by_cases h : k - 1 < (S c).blocks.length
    · rw [List.getD_eq_getElem _ _ h]; exact (small c).2 _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  split_ifs
  · simpa using (small c).1
  · simp only [List.length_cons, List.length_map, List.length_range']; omega
  · simp
  · simp only [List.length_singleton]; omega
theorem laid_getD (tests : CodedTests) (c : G.Rg) (k : ℕ) (g : ℕ → G.K c) (m : ℕ) :
    (laid S c k g).getD m 0 = if Checks.Used (S.read pt) c k m then g m else 0 := by
  obtain ⟨-, -, d, e, -⟩ := tests G W pt S []
  have plain : (S.read pt c).Plain ↔ (S c).count = 0 := by rw [Claim.Plain, ← List.length_eq_zero_iff, (e c).2]
  have inner : (S.read pt c).inner.length = (S c).inner.length := List.length_map _
  have blocks : (S.read pt c).blocks = (S c).blocks := rfl
  rw [laid, getD_trim, Checks.Used, d, plain, inner, blocks]
  by_cases h₀ : k = 0
  · simp only [if_pos h₀]
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
    · exact List.getD_eq_default _ _ (by simpa using h)
  · simp only [if_neg h₀]
    by_cases h₁ : k ≤ depth S
    · simp only [if_pos h₁]
      rcases m with _ | m
      · simp
      · rw [List.getD_cons_succ]
        split_ifs with h
        · rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range']; omega)]
          simp [add_comm]
        · exact List.getD_eq_default _ _ (by simp only [List.length_map, List.length_range']; omega)
    · simp only [if_neg h₁]
      by_cases h₂ : (S c).count = 0
      · simp [h₂]
      · rcases m with _ | m <;> simp [h₂]

variable {Q Dg : Type} {R : Q → Type} (hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins))
theorem talk_yields {n : ℕ} (hash : ℕ → Dg → Part G → Prog Q R (Dg × G.Coins)) {next : Talk G → Prog Q R (Part G)} (hy : ∀ t, Yields (Part.Short n) (next t))
    (k : ℕ) (g : Dg) (t : Talk G) (ht : t.Short n) : Yields (fun r => ∀ t ∈ r, Talk.Short n t) (talk S hash next k g t) := by
  induction k generalizing g t with
  | zero => exact fun u hu => by cases hu; exact ht
  | succ k ih =>
    refine (hy t).bind fun e he => Yields.bind_all _ fun a => Yields.ite (fun _ => ?_) fun _ => ih _ _ (short_concat ht he _)
    exact Yields.pure nofun
theorem talk_eq (tests : CodedTests) {n : ℕ} {part : G.Talk → G.Part} {part' : Talk G → Part G} (hp : ∀ t, part t.read = (part' t).read)
    (hs : ∀ t, (part' t).Short n) (k : ℕ) (g : Dg) (t : Talk G) :
    Checks.talk (S.read pt) hash (fun t => pure (part t)) k g t.read =
      Option.map Talk.read <$> talk S (fun r g e => hash r g e.mark) (fun t => pure (part' t)) k g t := by
  induction k generalizing g t with
  | zero => rfl
  | succ k ih =>
    simp only [Checks.talk, talk, pure_bind, _root_.map_bind, hp, length_read, mark_eq _ fun c => (hs t c).1]
    refine congrArg _ (funext fun a => ?_)
    rw [← read_concat, (tests G W pt S _).2.2.2.2.1]
    split_ifs
    · rfl
    · exact ih _ _
theorem talk_same (tests : CodedTests) {n : ℕ} {next : G.Talk → Prog Q R G.Part} {next' : Talk G → Prog Q R (Part G)}
    (hp : ∀ t, (next t.read).Same (Part.read <$> next' t)) (hy : ∀ t, Yields (Part.Short n) (next' t)) (k : ℕ) (g : Dg) (t : Talk G) :
    (Checks.talk (S.read pt) hash next k g t.read).Same (Option.map Talk.read <$> talk S (fun r g e => hash r g e.mark) next' k g t) := by
  induction k generalizing g t with
  | zero => exact .refl _
  | succ k ih =>
    simp only [Checks.talk, talk, _root_.map_bind, length_read]
    refine ((hp t).left _).trans ?_
    rw [bind_map_left]
    refine (hy t).right fun e he => ?_
    rw [mark_eq _ fun c => (he c).1]
    refine .right _ fun a => ?_
    rw [← read_concat, (tests G W pt S _).2.2.2.2.1]
    split_ifs
    · exact .refl _
    · exact ih _ _
theorem prove_eq (tests : CodedTests) (steps : CodedSteps) (h : G.Hand) (st : Dg) {n : ℕ} (hn : 16 ≤ n) (small : Small n S) :
    Checks.prove (S.read pt) hash h st = Option.map Talk.read <$> prove S (fun r g e => hash r g e.mark) (fun c => (pt c (h c).1, (h c).2)) st := by
  have first := (steps G W pt S [] h).2.1
  obtain ⟨-, -, d, -, -, sound⟩ := tests G W pt S []
  rw [Checks.prove, prove, show Checks.part (S.read pt) [] h = _ from first, sound, d]
  split_ifs
  · exact talk_eq pt S hash tests (n := n) (fun t => (steps G W pt S t h).2.1) (fun t c => laid_short S hn small c _ _) _ _ []
  · rfl
theorem prove_yields (hash : ℕ → Dg → Part G → Prog Q R (Dg × G.Coins)) (h : Hand G W) (st : Dg) {n : ℕ} (hn : 16 ≤ n) (small : Small n S) :
    Yields (fun r => ∀ t ∈ r, Talk.Short n t) (prove S hash h st) :=
  Yields.ite (fun _ => talk_yields S hash (n := n) (next := fun t => pure (part S t h)) (fun _ => Yields.pure fun c => laid_short S hn small c _ _) _ _ [] nofun) fun _ => Yields.pure nofun
end Talking

namespace Talking
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {W : G.Rg → Type} (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G.toChecks W)
theorem drawn_read (tests : CodedTests) (t : Talk G.toChecks) : (drawn S t).map Part.read = Accounting.drawn (S.read pt) t.read := by
  rw [drawn, Accounting.drawn, PMF.map_comp, length_read]
  congr 1
  funext u c m
  exact laid_getD pt S tests c _ _ m
theorem drawn_short {n : ℕ} (hn : 16 ≤ n) (small : Small n S) (t : Talk G.toChecks) : ∀ e ∈ (drawn S t).support, Part.Short n e := fun e he => by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 he
  exact fun c => laid_short S hn small c _ _
theorem sample_read {Q α β : Type} {R : Q → Type} (l : PMF α) (g : α → β) : (sample (l.map g) : Prog Q R β).Same (g <$> sample l) := by
  have := Prog.Same.sample_map (Q := Q) (R := R) l g pure
  simpa only [bind_pure, bind_pure_comp] using this
end Talking
open Talking

theorem talks_of (tests : CodedTests) (steps : CodedSteps) : Talks := by
  refine ⟨fun _ n t => write_read n t, fun G W pt S Q Dg R hash h st n hn small => ⟨prove_eq pt S hash tests steps h st hn small, prove_yields S _ _ st hn small⟩,
    fun H _ f G W pt S Q R hash st n k hn small => ⟨?_, talk_yields S _ (fun t => Yields.sample (drawn_short S hn small t)) k st [] nofun⟩⟩
  refine talk_same pt S hash tests (n := n) (fun t => ?_) (fun t => Yields.sample (drawn_short S hn small t)) k st []
  rw [← drawn_read pt S tests]
  exact sample_read _ _

end RobustTables.Coded
