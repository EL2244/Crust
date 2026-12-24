import Seed.Statement.SessionSigned
import Seed.Proof.SessionSignedTree
/-! # Along a path with no forgery, each post and root that verifies was signed or its key was read -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK O Rn Sg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss]

variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (vk : Pr ⊕ P → VK) (W : World w) (z : Draws w Dg Y)
def sAfter (xs : List (SCall w Dg O Rn Sg)) : State W.fr Dg := xs.foldr (fun x σ => sStep sig vk W.fr z σ x) {}
/-- The messages signed under a's key. -/
def signedBy (a : Pr ⊕ P) : List (SCall w Dg O Rn Sg) → List (Msg w Dg O)
  | [] => []
  | x :: xs => (((asked sig vk W.fr z (sAfter sig vk W z xs) x).filter (·.1.1 = a)).map (·.1.2)).toList ++ signedBy a xs
/-- The call x hands in a signature under a's unread key on a message that was not signed. -/
def Forged (a : Pr ⊕ P) (xs : List (SCall w Dg O Rn Sg)) (x : SCall w Dg O Rn Sg) : Prop :=
  ¬ Read W.fr (sAfter sig vk W z xs).book a ∧ ∃ o ∈ offered vk W.fr z (sAfter sig vk W z xs) x, o.1 = a ∧
    (sig (some a)).verify (vk a) o.2.1 o.2.2 ∧ o.2.1 ∉ signedBy sig vk W z a xs

variable {sig vk W z} {σ : State W.fr Dg} {xs ys : List (SCall w Dg O Rn Sg)} {x : SCall w Dg O Rn Sg} {a : Pr ⊕ P}
theorem sAfter_cons : sAfter sig vk W z (x :: xs) = sStep sig vk W.fr z (sAfter sig vk W z xs) x := rfl
theorem sOut_tells {π u sg m y} (h : sOut sig vk W.fr z σ π u sg = some (m, y)) : ∃ J,
    Tells (plan (w := W.fr) (z.to W.fr)) (env (w := W.fr) (z.to W.fr) π J) (σ.mem π) (fun j =>
      (verified sig vk (viewOf W.fr z σ π) (w.attempt π) u sg j).filter fun y =>
        Parses (w := W.fr) (z.to W.fr) (w.attempt π) y.1) m y :=
  ⟨_, round_tells (Option.ite_none_right_eq_some.1 h).2⟩
/-- A step that is no round leaves members and log, and no step makes a read key unread. -/
theorem sStep_keeps : ((∀ π u sg c, x ≠ .round π u sg c) → (sStep sig vk W.fr z σ x).mem = σ.mem) ∧
    σ.log ⊆ (sStep sig vk W.fr z σ x).log ∧ (Read W.fr σ.book a → Read W.fr (sStep sig vk W.fr z σ x).book a) := by
  cases x with
  | kem u =>
    cases u with
    | game u =>
      simp only [sStep]
      split_ifs with hb
      · exact ⟨fun _ => rfl, List.Subset.refl _, id⟩
      · obtain ⟨e1, e2, -, e4⟩ := kstep_other (W := W) (z := z) (σ := σ.to w) (x := .game u)
          fun π y e => hb (by rw [e]; trivial)
        refine ⟨fun _ => e1, (show _ = σ.log from e2) ▸ List.Subset.refl _, fun h => ?_⟩
        have g : (σ.to w).book.corrupt ⊆ (kstep W z (σ.to w) (.game u)).book.corrupt ∧
            (σ.to w).book.exposed ⊆ (kstep W z (σ.to w) (.game u)).book.exposed := by
          rcases e4 with e | ⟨c, e⟩ <;> rw [e]
          · exact ⟨Subset.refl _, Subset.refl _⟩
          · exact ⟨(move_grows _ c).1, (move_grows _ c).2.1⟩
        cases a
        · exact g.2 h
        · exact g.1 h
    | _ => exact ⟨fun _ => rfl, List.Subset.refl _, id⟩
  | round π u sg c =>
    refine ⟨fun h => absurd rfl (h π u sg c), ?_⟩
    simp only [sStep]
    rcases sOut sig vk W.fr z σ π u sg with _ | ⟨m, y⟩
    · exact ⟨List.Subset.refl _, id⟩
    · exact ⟨List.subset_cons_self _ _, id⟩
  | fix t sg =>
    simp only [sStep]
    split_ifs <;> exact ⟨fun _ => rfl, List.Subset.refl _, id⟩
  | _ => exact ⟨fun _ => rfl, List.Subset.refl _, id⟩
theorem read_later (h : ys <:+ xs) (hr : Read W.fr (sAfter sig vk W z ys).book a) :
    Read W.fr (sAfter sig vk W z xs).book a := by
  induction xs with
  | nil => rwa [← List.suffix_nil.1 h]
  | cons x xs ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact hr
    · exact sStep_keeps.2.2 (ih h)

theorem joins_mem {π j} (h : (((sAfter sig vk W z xs).mem π).joins j).isSome) : j ∈ p.committee (w.attempt π) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases hx : ∃ ρ u sg c, x = .round ρ u sg c
    · obtain ⟨ρ, u, sg, c, rfl⟩ := hx
      simp only [sAfter_cons, sStep] at h
      rcases ho : sOut sig vk W.fr z (sAfter sig vk W z xs) ρ u sg with _ | ⟨m, y⟩ <;> rw [ho] at h
      · exact ih h
      · obtain ⟨J, t⟩ := sOut_tells ho
        by_cases e : π = ρ
        · subst e
          simp only [Function.update_self, t.joins] at h
          split_ifs at h
          · exact listIn_mem h
          · exact ih h
        · simp only [Function.update_of_ne e] at h
          exact ih h
    · rw [sAfter_cons, (sStep_keeps (a := .inl π)).1 fun ρ u sg c e => hx ⟨ρ, u, sg, c, e⟩] at h
      exact ih h
theorem signed_log {m : Msg w Dg O} (h : m ∈ signedBy sig vk W z a xs) : (∃ o, m = .inr o) ∨ ∃ ρ c b,
    (ρ, c, b) ∈ (sAfter sig vk W z xs).log ∧ OneName (w := w) vk b ∧ (∀ s, c = .sid s → s = w.attempt ρ) ∧
      a = (toSign (w := w) (O := O) vk ρ (c, b, fun _ => none, fun _ => none)).1 ∧
      m = msg (w := w) vk (w.point ρ) c b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
      obtain ⟨hr, ha⟩ := Option.filter_eq_some_iff.1 hr
      cases x with
      | round π u sg c =>
        obtain ⟨⟨m', y⟩, ho, rfl⟩ := Option.map_eq_some_iff.1 hr
        obtain ⟨J, t⟩ := sOut_tells ho
        refine .inr ⟨π, y.1, y.2.1, ?_, fun ek v ρ e => ?_, t.sid, (of_decide_eq_true ha).symm, rfl⟩
        · simp only [sAfter_cons, sStep, ho]
          exact List.mem_cons_self ..
        · cases t.key ek _ e
      | sign b o c => cases hr; exact .inl ⟨o, rfl⟩
      | _ => cases hr
    · exact (ih h).imp_right fun ⟨ρ, c, b, h1, h2⟩ => ⟨ρ, c, b, (sStep_keeps (a := a)).2.1 h1, h2⟩

theorem said_cons : said (x :: xs) = said [x] ++ said xs := by cases x <;> rfl
/-- An outside message under a party's key was signed by a call sign. -/
theorem signed_said {b : P} {o : O} (h : (.inr o : Msg w Dg O) ∈ signedBy sig vk W z (.inr b) xs) :
    (b, o) ∈ said xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [said_cons]
    refine List.mem_append.2 ((List.mem_append.1 h).imp (fun h => ?_) ih)
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
    obtain ⟨hr, ha⟩ := Option.filter_eq_some_iff.1 hr
    cases x with
    | round π u sg c => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hr; cases e
    | sign b o c => cases hr; cases e; cases of_decide_eq_true ha; exact List.mem_cons_self
    | _ => cases hr

theorem msg_inj (hv : Function.Injective fun π => vk (.inl π)) {j j' c c'} {b b' : Body p (τ w Dg)}
    (hb : OneName (w := w) vk b) (hb' : OneName (w := w) vk b') (h : (msg vk j c b : Msg w Dg O) = msg vk j' c' b') :
    j = j' ∧ c = c' ∧ b = b' := by
  simp only [msg, Sum.inl.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨h1, h2, ?_⟩
  by_cases e : ∃ ek v, b = .join ek v
  · obtain ⟨ek, v, rfl⟩ := e
    cases b' with
    | join ek' v' =>
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases v with π | v <;> rcases v' with π' | v'
      · rw [show π = π' from hv h]
      · exact absurd h (hb' _ _ π rfl)
      · exact absurd h.symm (hb _ _ π' rfl)
      · rw [show v = v' from h]
    | _ => cases h
  · cases b <;> first | exact absurd ⟨_, _, rfl⟩ e | (cases b' <;> first | exact Sum.inr.inj h | cases h)

/-- A signature that verifies under a party's long-term key, with no forgery, is on a signed body. -/
theorem signed_of (hv : Function.Injective fun π => vk (.inl π)) {s j b sg} (hj : j ∈ p.committee s)
    (hf : ¬ Forged sig vk W z (.inr (p.party s j)) xs x) (hb : OneName (w := w) vk b)
    (ho : (.inr (p.party s j), msg vk j (.sid s) b, sg) ∈ offered vk W.fr z (sAfter sig vk W z xs) x)
    (h : Verifies sig vk (.inl (.inr (p.party s j))) (msg vk j (.sid s) b) sg) :
    Signed (w := W.fr) (sAfter sig vk W z xs) s j b := by
  refine ⟨hj, or_iff_not_imp_left.2 fun hc => ?_⟩
  have hm : msg vk j (.sid s) b ∈ signedBy sig vk W z (.inr (p.party s j)) xs :=
    by_contra fun hn => hf ⟨hc, _, ho, rfl, h, hn⟩
  rcases signed_log hm with ⟨o, e⟩ | ⟨ρ, c, b', h1, h2, h3, -, h5⟩
  · cases e
  · obtain ⟨rfl, rfl, rfl⟩ := msg_inj hv hb h2 h5
    exact ⟨ρ, (h3 s rfl).symm, rfl, h1⟩
theorem counts_of (hv : Function.Injective fun π => vk (.inl π)) {π u sg c j y}
    (hf : ∀ a, ¬ Forged sig vk W z a xs (.round π u sg c))
    (h : verified sig vk (viewOf W.fr z (sAfter sig vk W z xs) π) (w.attempt π) u sg j = some y) :
    Counts (w := W.fr) (z.to W.fr) (sAfter sig vk W z xs) π j y.1 := by
  obtain ⟨hu, h⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨hb, b, hs, h⟩ := of_decide_eq_true h
  have off : ∀ a, j ∈ p.committee (w.attempt π) → b = .inl a → (a, msg vk j
      (viewOf W.fr z (sAfter sig vk W z xs) π).2.1 y.1, sg j) ∈
      offered vk W.fr z (sAfter sig vk W z xs) (.round π u sg c : SCall w Dg O Rn Sg) := fun a hj e => by
    subst e
    exact List.mem_filterMap.2 ⟨j, mem_toList.2 hj, by rw [hu, Option.bind_some, Option.mem_def.1 hs]; rfl⟩
  unfold Counts
  split_ifs with hl
  · have e : (viewOf W.fr z (sAfter sig vk W z xs) π).2.1 = .sid (w.attempt π) := by
      simp only [viewOf, context, hl]; rfl
    simp only [signer, viewOf, hl, decide_true, if_true, Option.mem_def, Option.ite_none_right_eq_some,
      Option.some.injEq] at hs
    obtain ⟨hj, rfl⟩ := hs
    exact signed_of hv hj (hf _) hb (e ▸ off _ hj rfl) (e ▸ h)
  · simp only [signer, viewOf, hl, decide_false, Bool.false_eq_true, if_false, Option.mem_def,
      Option.map_eq_some_iff] at hs
    obtain ⟨v, hv', rfl⟩ := hs
    refine ⟨v, hv', fun ρ e => or_iff_not_imp_left.2 fun hc => ?_⟩
    rw [e] at h off
    have hm := by_contra fun hn => hf (.inl ρ) ⟨hc, _, off _ (joins_mem (by rw [hv']; rfl)) rfl, rfl, h, hn⟩
    rcases signed_log hm with ⟨o, e⟩ | ⟨ρ', c, b', h1, h2, -, h4, h5⟩
    · cases e
    · obtain ⟨rfl, rfl, rfl⟩ := msg_inj hv hb h2 h5
      simp only [toSign] at h4
      split_ifs at h4
      cases h4
      exact ⟨rfl, h1⟩
end Seed.Session.Real
