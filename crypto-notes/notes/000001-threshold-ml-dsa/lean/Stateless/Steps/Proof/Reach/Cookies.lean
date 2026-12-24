import Stateless.Steps.Statement.Game
import Stateless.Proof.Sessions.Top
/-! # Started sessions stay within reach

In the game of sessions the cookies of honest parties are true facts until a false claim passes a tag (`cookies_le`). A session that
follows the rules on lists, and whose facts are true, counts only attempts within reach (`count_le_reach`). -/
noncomputable section
namespace Stateless.Steps.Reach
open Classical Finset Function Common
open Nunatak (NoncePiece)
open Stateless.Sessions
open scoped ENNReal

section Truth
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (pk : PK) (F : Pieces)
/-- The cookies of honest parties are true, and so are the facts of each session that passed. -/
def Sound (b : Book) : Prop :=
  (∀ e l f, (e, l, f) ∈ b.cookies → e ≠ J → TrueFact H A s F (List.ofFn l) f) ∧ ∀ S ∈ b.passed, FactsTrue H A s pk F S

variable {H A s J pk F}
theorem agree_self {t : Vec 6 Fq} {S : Session} {v : Values} : Reads.Agree H pk t J S v v :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- One honest evaluator's facts make the facts of a list true. -/
theorem factsTrue_of_holds {b : Book} {S : Session} (hd : S.Distinct)
    (hC : ∀ e l f, (e, l, f) ∈ b.cookies → e ≠ J → TrueFact H A s F (List.ofFn l) f) {e : Party}
    (he : e = S.E₁ ∨ e = S.E₂) (heJ : e ≠ J) (hF : FactsHold J b.cookies (S.label H pk) S e) : FactsTrue H A s pk F S := by
  have tr := fun f (h : Takes J b.cookies (S.label H pk) S e f) => takes_true (H := H) (A := A) (s := s) (F := F) hd hC he heJ h
  simp only [Session.label, ofFn_label_muOf] at tr
  intro ν
  exact ⟨fun r hr a ha => tr _ ((hF ν).1 r hr |>.2 a ha), fun hn hl => Or.inl (tr _ ((hF ν).2 hn hl))⟩

/-- A step under the simulator's check of claims keeps the book sound. -/
theorem respond_sound {n : Named} {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {U : Party → Poly → Fin 256 → Tag}
    {Hd : Dig → Party → Item → Poly → Tag} (x : Ask) {b : Book} (hb : Sound H A s J pk (piecesOf n J own) b) :
    Sound H A s J pk (piecesOf n J own) (respond H A pk (image A s) J
      (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd) x b).2 := by
  obtain ⟨hC, hP⟩ := hb
  have fine : ∀ S ∈ b.passed, Reads.Fine H pk (image A s) J (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd)
      (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd) S :=
    fun S h => ⟨agree_self, factsP_sim.2 (hP S h), okTrue_sim _⟩
  cases x with
  | nonces S =>
    simp only [respond]
    split_ifs
    · refine ⟨fun e l f hy he => ?_, hP⟩
      rcases hy with hy | ⟨_, _, _, ν, hν, _⟩
      · exact hC e l f hy he
      · simp only at hν; subst hν; trivial
    · exact ⟨hC, hP⟩
  | attempts S =>
    simp only [respond]
    by_cases hs : Starts H pk J b S
    · rw [if_pos hs]
      refine ⟨hC, fun S' h => ?_⟩
      rcases h with rfl | h
      exacts [factsTrue_of_starts hs hC, hP S' h]
    · rw [if_neg hs]; exact ⟨hC, hP⟩
  | step6 S => exact ⟨hC, hP⟩
  | step7 S m6 =>
    refine ⟨fun e l f hy he => ?_, fun S' h => hP S' (by simp only [respond] at h; split_ifs at h <;> exact h)⟩
    exact ((Reads.respond_step7 (A := A) (m6 := m6) (held := hdRead Hd) (held' := hdRead Hd) (fine S)).2 _ hy).elim
      (fun h => hC e l f h he) cookie_of_fact
  | step8 S m7 =>
    refine ⟨fun e l f hy he => ?_, fun S' h => hP S' (by simp only [respond] at h; split_ifs at h <;> exact h)⟩
    exact ((Reads.respond_step8 (A := A) (m7 := m7) (held := hdRead Hd) (held' := hdRead Hd) (fine S)).2 _ hy).elim
      (fun h => hC e l f h he) cookie_of_fact
  | step9 S m6 m8 =>
    refine ⟨fun e l f hy he => ?_, fun S' h => hP S' (by simp only [respond] at h; split_ifs at h <;> exact h)⟩
    exact ((Reads.respond_step9 (A := A) (m6 := m6) (m8 := m8) (held := hdRead Hd) (held' := hdRead Hd) (fine S)).2 _ hy).elim
      (fun h => hC e l f h he) cookie_of_fact
  | check S W l => exact ⟨hC, hP⟩

/-- The attempts that a session counts are within reach, if it follows the rules on lists and its facts are true. -/
theorem inReach_of {S : Session} (hv : (Sess.mk .attempts false S).Valid) (hf : FactsTrue H A s pk F S) {i : Item}
    (hi : ((∃ ν > i.1, (S.items ν).isSome) ∧ NoneBefore H A s F (muOf H pk S.msg) i) ∨ ∃ r ∈ S.items i.1, (i.2 : ℕ) < r.2) :
    InReach H A s F (muOf H pk S.msg) i := by
  obtain ⟨-, -, hr, hw⟩ := hv
  obtain ⟨ν₁, h₁, hle⟩ : ∃ ν₁, (S.items ν₁).isSome ∧ i.1 ≤ ν₁ := by
    rcases hi with ⟨⟨ν, hν, h⟩, -⟩ | ⟨r, h, -⟩
    · exact ⟨ν, h, hν.le⟩
    · exact ⟨i.1, by rw [show S.items i.1 = some r from h]; rfl, le_rfl⟩
  refine ⟨?_, ?_⟩
  · rcases hi with ⟨-, h⟩ | ⟨r, h, hlt⟩
    · exact ⟨i.2, h, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hr i.1 r h
      exact ⟨⟨r.1, by omega⟩, fun a ha => (hf i.1).1 r h a ha, by show (i.2 : ℕ) < r.1 + 16; omega⟩
  · obtain ⟨ν₀, h₀, hmin⟩ := Finset.exists_min_image (univ.filter fun ν => (S.items ν).isSome) id ⟨ν₁, by simpa using h₁⟩
    have h₀ : (S.items ν₀).isSome := by simpa using h₀
    refine ⟨ν₀, fun ν hν a hs => ?_, lt_of_le_of_lt (Fin.le_def.1 hle) (hw ν₁ ν₀ h₁ h₀)⟩
    have hn : S.items ν = none := by
      by_contra h
      exact absurd (hmin ν (by simpa using Option.ne_none_iff_isSome.1 h)) (not_le.2 hν)
    exact ((hf ν).2 hn ⟨ν₀, hν, h₀⟩).elim (fun h => h a hs) fun h => h a hs.2.1

/-- The count of a set of such sessions is at most the count within reach. -/
theorem count_le_reach {T : Set Session} (h : ∀ S ∈ T, (Sess.mk .attempts false S).Valid ∧ FactsTrue H A s pk F S) :
    settledCount H A pk s F ⟨T, ∅, ∅⟩ ≤ reachCount H A pk s F T := by
  refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
  obtain ⟨S, hS, hl, hi⟩ := hx
  exact ⟨S, hS, hl, inReach_of (h S hS).1 (h S hS).2 hi⟩
end Truth

set_option synthInstance.maxSize 2048 in
/-- **Cookies are true until a false claim passes a tag.** -/
theorem cookies_le (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Sessions.Forger) (a : Rho × Mat) (s : Pair) (n : Named)
    (x : B.σ) (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) {m : ℕ} (hB : ∀ U, (B.rest x U).Calls Ask.checks m) :
    mean (unif (Party → TagKey)) (fun κJ =>
      mean (lawWith (fun y (u : Book × (World.plain H expandA).env.σ) =>
          PMF.pure ((respond H a.2 (PK.of a (image a.2 s)) (image a.2 s) J
              (trueValues H a.2 s (keyOf n J s) (piecesOf n J own) (update n.tagKey J κJ))
              (fun mu W i => itemTags (update n.tagKey J κJ J W) (label mu) i
                (itemPart a.2 ((piecesOf n J own (label mu) i.1).1 W) ((piecesOf n J own (label mu) i.1).2 i.2 W))) y u.1).1,
            (respond H a.2 (PK.of a (image a.2 s)) (image a.2 s) J
              (trueValues H a.2 s (keyOf n J s) (piecesOf n J own) (update n.tagKey J κJ))
              (fun mu W i => itemTags (update n.tagKey J κJ J W) (label mu) i
                (itemPart a.2 ((piecesOf n J own (label mu) i.1).1 W) ((piecesOf n J own (label mu) i.1).2 i.2 W))) y u.1).2,
            u.2))
        (B.rest x fun W => keyTags (update n.tagKey J κJ J W) (keyOf n J s W)) (⟨∅, ∅, ∅⟩, w0 H expandA))
        (fun r => ind (¬ Sound H a.2 s J (PK.of a (image a.2 s)) (piecesOf n J own) r.2.1))) ≤ m * ((q : ℝ≥0∞) ^ 9)⁻¹ := by
  refine (tags_le H expandA J B a s n x own hB
    (fun _ b => ind (¬ Sound H a.2 s J (PK.of a (image a.2 s)) (piecesOf n J own) b)) fun _ _ => ind_le_one _).trans ?_
  refine (add_le_add_left (mean_le _ fun U _ => mean_le _ fun Hd _ => mean_le _ fun r hr => (ind_neg (not_not.2 ?_)).le) _).trans
    (zero_add _).le
  refine lawWith_inv (Inv := Sound H a.2 s J (PK.of a (image a.2 s)) (piecesOf n J own)) (fun y b hb r hr => ?_) _
    ⟨fun _ _ _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩ r hr
  rw [PMF.support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact respond_sound y hb
end Stateless.Steps.Reach
