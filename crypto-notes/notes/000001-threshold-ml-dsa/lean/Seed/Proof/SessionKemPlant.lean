import Seed.Proof.SessionKemGuess
/-! # The reduction's world, and the world in which one link has coins of its own -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Uq Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

variable (kem : Kem Sd Cn EK DK Ct K) (c : Link Pr F) {W W' : World w} {z : Draws w Dg Y} {σ σ' : State w Dg}
  {xs ys : List (KCall w Dg)} {real : Bool} {N : ℕ}

/-- The planted frame as a world. -/
def PW (x : Secrets w) (m : Cn) (ek : EK) (y : Ct × K) (dec : Ct → K) : World w :=
  ((x.1, x.2.1, (planted kem c x m ek y dec).coins), (planted kem c x m ek y dec).base.kem)
theorem planted_eq (x : Secrets w) (m ek y dec) : planted kem c x m ek y dec = (PW kem c x m ek y dec).fr := rfl
/-- The challenge's draws and the reduction's. -/
abbrev Both (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) (Dg Y : Type) :=
  (Sd × Cn × K) × ((Secrets w × Draws w Dg Y) × Cn)
def challenge (b : Bool) (d : Sd × Cn × K) : Ct × K :=
  ((kem.encaps (kem.keygen d.1).1 d.2.1).1, if b then (kem.encaps (kem.keygen d.1).1 d.2.1).2 else d.2.2)
/-- The reduction's world with the true decapsulation in the place of the oracle's answers. -/
def QW (b : Bool) (ω : Both w Dg Y) : World w :=
  PW kem c ω.2.1.1 ω.2.2 (kem.keygen ω.1.1).1 (challenge kem b ω.1) (kem.decaps (kem.keygen ω.1.1).2)
/-- The link is open in the state σ. -/
def Opened (σ : State w Dg) : Prop := c.Open w σ
theorem open_to (W : World w) : c.Open W.fr (σ.to W.fr) ↔ Opened c σ := by
  obtain ⟨π, ρ | j⟩ := c <;> rfl
theorem Opened.later (h : Later σ σ') (ho : Opened c σ) : Opened c σ' := by
  refine ho.imp (h.exposed ·) (.imp (fun a => ?_) fun ⟨a, d, y, b, e⟩ => ⟨a, d, y, h.log b, e⟩)
  obtain ⟨π, ρ | j⟩ := c
  · exact h.exposed a
  · exact h.corrupt a
/-- A call hands H the key κ before the link opens. -/
def Flag (W : World w) (z : Draws w Dg Y) (κ : K) (xs : List (KCall w Dg)) : Prop :=
  ∃ x ys, x :: ys <:+ xs ∧ ¬ Opened c (kst W z ys) ∧ x.key = some κ

/-- In the second world of IND-CCA the flag is a guess. -/
theorem flag_false (hN : ∀ s, #(p.committee s) ≤ N) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (q r : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hr : 𝒜.Calls isRound r) :
    (Tree.prob (repOf real (QW kem c false) (·.2.1.2)) 𝒜 fun _ (ω : Both w Dg Y) xs =>
      Flag c (QW kem c false ω) ω.2.1.2 (challenge kem false ω.1).2 xs).toReal ≤
      2 * (q + (N + 2) ^ 2 * r) / Fintype.card K := by
  refine le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ y xs ⟨x, ys, h1, _, h3⟩ =>
    ⟨x, ys, h1, trivial, h3, id⟩)) (owned_le hN (QW kem c false) (·.2.1.2) (fun ω : Both w Dg Y => ω.1.2.2)
    (fun ω u => ((ω.1.1, ω.1.2.1, u), (ω.2.1.1, ω.2.1.2.swap ω.1.2.2 u), ω.2.2))
    (fun ω o => match o with
      | .slot ek r i j t => (ek, (QW kem c false ω).1.2.2 r i j t) = ((kem.keygen ω.1.1).1, ω.2.2)
      | .named ek m => (ek, m) = ((kem.keygen ω.1.1).1, ω.2.2)
      | .dec a t => ω.2.1.1.1 a = ω.2.1.1.1 (c.holder w) ∧ t = (challenge kem false ω.1).1
      | _ => False) (fun _ _ => True) (fun _ _ => rfl) (fun ω u => by simp only [swap_back]) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun ω u o => ?_) (fun _ _ _ _ _ => trivial) (fun y u σ x h => ?_) 𝒜 q r hq hr)
  · have enc : ∀ e n, ((QW kem c false ((ω.1.1, ω.1.2.1, u), (ω.2.1.1, ω.2.1.2.swap ω.1.2.2 u),
        ω.2.2)).2.encaps e n).1 =
        ((QW kem c false ω).2.encaps e n).1 ∧ ((e, n) = ((kem.keygen ω.1.1).1, ω.2.2) →
          ((QW kem c false ω).2.encaps e n).2 = ω.1.2.2) ∧ (¬ (e, n) = ((kem.keygen ω.1.1).1, ω.2.2) →
        ((QW kem c false ((ω.1.1, ω.1.2.1, u), (ω.2.1.1, ω.2.1.2.swap ω.1.2.2 u), ω.2.2)).2.encaps e n).2 =
          ((QW kem c false ω).2.encaps e n).2) := fun e n => by
      simp only [QW, PW, planted, withSecrets]
      split_ifs with h
      · exact ⟨rfl, fun _ => rfl, fun a => absurd h a⟩
      · exact ⟨rfl, fun a => absurd a h, fun _ => rfl⟩
    cases o with
    | slot ek r i j t => exact ⟨Iff.rfl, congrArg some (enc ..).1, (enc ..).2⟩
    | named ek m => exact ⟨Iff.rfl, congrArg some (enc ..).1, (enc ..).2⟩
    | dec a t =>
      refine ⟨Iff.rfl, rfl, fun ⟨h1, h2⟩ => (if_pos h1).trans (if_pos h2), fun h => ?_⟩
      refine ite_congr rfl (fun h1 => ?_) fun _ => rfl
      exact (if_neg fun h2 => h ⟨h1, h2⟩).trans (if_neg fun h2 => h ⟨h1, h2⟩).symm
    | _ => exact ⟨Iff.rfl, rfl, False.elim, fun _ => rfl⟩
  · rcases x with x | _ | _ | a' | _
    · cases x <;> first | trivial | exact fun _ _ _ _ _ _ _ => rfl
    all_goals first | trivial | exact fun _ => rfl

theorem asked_find {O : Ct → K} {l : List Ct} {t : Ct} (ht : t ∈ l) (d : K) :
    (((l.map fun t => (t, O t)).find? (·.1 = t)).map (·.2)).getD d = O t := by
  cases e : (l.map fun t => (t, O t)).find? (·.1 = t) with
  | none => exact absurd (List.find?_eq_none.1 e _ (List.mem_map_of_mem ht)) (by simp)
  | some y =>
    have h1 : y.1 = t := by simpa using List.find?_some e
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    exact congrArg O h1
theorem alike_kept {x : Secrets w} {m ek y} {dec dec' : Ct → K} {u : KCall w Dg}
    (h : ∀ t ∈ u.ciphertexts, t ≠ y.1 → dec' t = dec t) :
    Alike (PW kem c x m ek y dec) (PW kem c x m ek y dec') z z.key z.stream xs u := by
  refine ⟨fun o ho => ?_, ?_⟩
  · have : o.key (PW kem c x m ek y dec') = o.key (PW kem c x m ek y dec) := by
      cases o with
      | dec a t => exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) (h t (dec_mem ho))) fun _ => rfl
      | _ => rfl
    exact ⟨by cases o <;> rfl, fun _ _ _ => by rw [this], fun _ _ _ _ => by rw [this]⟩
  · rcases u with u | _ | _ | a' | _
    · cases u <;> first | trivial | exact fun _ _ _ _ _ _ _ => rfl
    all_goals first | trivial | exact fun _ => rfl

theorem cca_eq (b : Bool) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) :
    kem.cca (toCca real kem c 𝒜) b = (Tree.prob (repOf real (QW kem c b) (·.2.1.2)) 𝒜 fun _ (ω : Both w Dg Y) xs =>
      Flag c (QW kem c b ω) ω.2.1.2 (challenge kem b ω.1).2 xs).toReal := by
  let O (d : Sd × Cn × K) (t : Ct) : K := if t = (kem.encaps (kem.keygen d.1).1 d.2.1).1 then
    Classical.choice ‹Nonempty K› else kem.decaps (kem.keygen d.1).2 t
  let LW (ω : Both w Dg Y) (x : KCall w Dg) : World w := PW kem c ω.2.1.1 ω.2.2 (kem.keygen ω.1.1).1
    (challenge kem b ω.1) fun t => ((((x.ciphertexts.filter (· ≠ (challenge kem b ω.1).1)).map
      fun t => (t, O ω.1 t)).find? (·.1 = t)).map (·.2)).getD (challenge kem b ω.1).2
  let h' (ω : Both w Dg Y) (x : KCall w Dg) (st : State w Dg × Bool) : x.Reply Y × State w Dg × Bool :=
    (answerAt (LW ω x).fr real ω.2.1.2 (st.1.to _) x, (stepAt (LW ω x).fr ω.2.1.2 (st.1.to _) x).to w,
      st.2 || decide (¬ c.Open (LW ω x).fr (st.1.to _) ∧ x.key = some (challenge kem b ω.1).2))
  have al : ∀ ω x xs, Alike (QW kem c b ω) (LW ω x) ω.2.1.2 ω.2.1.2.key ω.2.1.2.stream xs x := fun ω x xs =>
    alike_kept kem c fun t ht h0 => (asked_find (List.mem_filter.2 ⟨ht, by simpa using h0⟩) _).trans (if_neg h0)
  have st : ∀ ω xs, xs.foldr (fun x s => (h' ω x s).2) ({}, false) = (kst (QW kem c b ω) ω.2.1.2 xs,
      decide (Flag c (QW kem c b ω) ω.2.1.2 (challenge kem b ω.1).2 xs)) := fun ω xs => by
    induction xs with
    | nil => exact Prod.ext rfl (by simp [Flag])
    | cons x xs ih =>
      rw [List.foldr_cons, ih]
      refine Prod.ext ((stepAt_to ..).trans ((kstep_congr (W := QW kem c b ω) (W' := LW ω x) tidy_kst (fun _ => rfl)
        (al ω x xs).1 (al ω x xs).2).trans (kst_cons ..).symm)) (Bool.eq_iff_iff.2 ?_)
      simp only [h', Bool.or_eq_true, decide_eq_true_eq, open_to]
      simp only [Flag, List.suffix_cons_iff]
      constructor
      · rintro (⟨y, ys, h1, h2⟩ | h)
        · exact ⟨y, ys, .inr h1, h2⟩
        · exact ⟨x, xs, .inl rfl, h⟩
      · rintro ⟨y, ys, h1 | h1, h2⟩
        · cases h1; exact .inr h2
        · exact .inl ⟨y, ys, h1, h2⟩
  unfold Kem.cca toCca
  dsimp only
  refine (Tree.odds_served O _ h' (fun d r y s => ?_) _ (fun s => s.2) 𝒜).trans ?_
  · exact Tree.Gives.map _ (Tree.Gives.mapM _ (fun t => (t, O d t)) (fun t => (Tree.Gives.call t).map _) _)
  · simp only [st, decide_eq_true_eq]
    congr 2
    funext ω xs x
    exact (answerAt_congr (W := QW kem c b ω) (W' := LW ω x) tidy_kst (fun _ => rfl) (al ω x xs).1
      (al ω x xs).2).trans (answerOf_at ..).symm
end Seed.Session.Real
