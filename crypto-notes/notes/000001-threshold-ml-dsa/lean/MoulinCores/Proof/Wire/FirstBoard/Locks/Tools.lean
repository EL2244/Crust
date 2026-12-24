import MoulinCores.Proof.Wire.FirstBoard.Defs
import MoulinCores.Proof.Wire.FirstBoard.Guess
import MoulinCores.Proof.Wire.Locks.Tools

/-! # Code that reads some cells, small couplings, and the parts of a board -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Locks
open Common Common.KeyOnly MoulinCores.Wire.Locks Finset Function Classical
open scoped ENNReal

section General
variable {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem reads_pure (A : Z → Prop) (a : α) : Reads A (pure a : Prog Z V α) := trivial
theorem reads_sample (A : Z → Prop) (l : PMF α) : Reads A (sample l : Prog Z V α) := fun _ => trivial
theorem reads_call {A : Z → Prop} {z : Z} (h : A z) : Reads A (call (R := V) z) := ⟨h, fun _ => trivial⟩
/-- Code that reads cells on which two tables agree. -/
theorem reads_couple {A : Z → Prop} {x : Prog Z V α} (hx : Reads A x) {T U : Tab V} (e : ∀ z, A z → T z = U z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, A z → r.2 z = r'.2 z) ∧ ∀ z, ¬ A z → r.2 z = T z ∧ r'.2 z = U z) 1 0
      (lawWith (ro ν) x T) (lawWith (ro ν) x U) := by
  induction x generalizing T U with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b (hx b) e
  | ask z k ih =>
    have : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ y, A y → r.2 y = r'.2 y) ∧ ∀ y, ¬ A y → r.2 y = T y ∧ r'.2 y = U y) 1 0 (ro ν z T) (ro ν z U) := by
      rcases h : T z with _ | v
      · rw [ro_none _ h, ro_none _ ((e z hx.1).symm.trans h)]
        refine coupled_maps _ fun v _ => ⟨rfl, fun y hy => ?_, fun y hy => ?_⟩
        · by_cases n : y = z
          · subst n; simp only [update_self]
          · simp only [update_of_ne n, e y hy]
        · have n : y ≠ z := fun c => hy (c ▸ hx.1)
          exact ⟨update_of_ne n .., update_of_ne n ..⟩
      · rw [ro_some _ h, ro_some _ ((e z hx.1).symm.trans h)]; exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩⟩
    refine coupled_seq this ?_
    rintro ⟨v, T'⟩ ⟨_, U'⟩ ⟨rfl, a, b⟩
    exact (ih v (hx.2 v) a).mono (fun r r' c => ⟨c.1, c.2.1, fun y hy =>
      ⟨(c.2.2 y hy).1.trans (b y hy).1, (c.2.2 y hy).2.trans (b y hy).2⟩⟩) le_rfl le_rfl
theorem reads_keep {A : Z → Prop} {x : Prog Z V α} (hx : Reads A x) {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) x T).support) {z : Z}
    (hz : ¬ A z) : r.2 z = T z := by
  induction x generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]
  | draw l k ih =>
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hx b) hb
  | ask y k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [ih b.1 (hx.2 _) hr, (mem_ro _ hb).1, update_of_ne fun c : z = y => hz (c ▸ hx.1)]
/-- Cells that stand keep their values. -/
theorem grows {x : Prog Z V α} {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) x T).support) {z : Z} {v} (h : T z = some v) : r.2 z = some v := by
  induction x generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih =>
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b hb h
  | ask y k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih b.1 hr ?_
    rw [(mem_ro _ hb).1]
    by_cases c : z = y
    · subst c; rw [update_self, (mem_ro _ hb).2 v h]
    · rw [update_of_ne c, h]
theorem read_call {z : Z} {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) (call (R := V) z) T).support) :
    r.2 = update T z (some r.1) ∧ ∀ y, T z = some y → r.1 = y := by rw [lawWith_call] at hr; exact mem_ro _ hr
theorem coupled_on {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') :
    Coupled (fun a b => Rel a b ∧ b ∈ μ'.support) 1 0 μ μ' := fun F F' h1 hF => by
  rw [mean_congr μ' (g := F') (g' := fun b => if b ∈ μ'.support then F' b else 1) fun b hb => (if_pos hb).symm]
  refine c F _ h1 fun a b r => ?_
  split_ifs with e
  exacts [hF a b ⟨r, e⟩, h1 a]
/-- Two pairs of uniform draws along a bijection. -/
theorem coupled_pairs {δ σ τ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] [Fintype δ] [Nonempty δ]
    (e : α × β ≃ γ × δ) {Rel : σ → τ → Prop} {f : α → β → PMF σ} {g : γ → δ → PMF τ}
    (h : ∀ a b, Coupled Rel 1 0 (f a b) (g (e (a, b)).1 (e (a, b)).2)) :
    Coupled Rel 1 0 ((unif α).bind fun a => (unif β).bind (f a)) ((unif γ).bind fun c => (unif δ).bind (g c)) := by
  have l : ((unif α).bind fun a => (unif β).bind (f a)) = (unif (α × β)).bind fun x => f x.1 x.2 :=
    ext_mean fun φ => by simp only [mean_bind, mean_unif_prod]
  have r : ((unif γ).bind fun c => (unif δ).bind (g c)) = (unif (γ × δ)).bind fun x => g x.1 x.2 :=
    ext_mean fun φ => by simp only [mean_bind, mean_unif_prod]
  rw [l, r]
  exact coupled_seq (coupled_unif e) fun x y c => c ▸ h x.1 x.2
theorem unif_split [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {i : Fintype (α × β)} (f : α × β → PMF γ) :
    (@unif (α × β) i _).bind f = (unif α).bind fun a => (unif β).bind fun b => f (a, b) := by
  obtain rfl : i = instFintypeProd α β := Subsingleton.elim _ _
  exact ext_mean fun φ => by simp only [mean_bind, mean_unif_prod]
end General

variable {p : Profile} (R : Rings p)
/-- The name of an answer. -/
abbrev Lab := Name × View × Twin R
variable {R}
abbrev ans (y : Lab R) : Label R := .answer y.1 y.2.1 y.2.2
theorem ans_inj {y y' : Lab R} (h : ans y = ans y') : y = y' := by obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'; cases h; rfl
abbrev keysZ (y : Lab R) : Z R := .inr (.keys y.1 y.2.1 y.2.2)
abbrev oneZ (y : Lab R) : Z R := .inl (.inr (.key₁ y.1 y.2.1 y.2.2))
abbrev twoZ (y : Lab R) : Z R := .inl (.inr (.key₂ y.1 y.2.1 y.2.2))
abbrev innZ (y : Lab R) : Z R := .inl (.inr (.inner y.1 y.2.1 y.2.2))
abbrev hashZ (z : Hash R) : Z R := .inr (.hash z)
def labOf : Hash R → Lab R | .wrap a v e .. | .lock a v e .. => (a, v, e)
def ownerOf : Hash R → p.Party | .wrap _ _ _ j _ | .lock _ _ _ j _ => j
/-- The cells that are no keys, no values of the hash and no hidden values. -/
def Plain : Z R → Prop
  | .inr (.keys ..) | .inr (.hash _) | .inl (.inr (.key₁ ..)) | .inl (.inr (.key₂ ..)) | .inl (.inr (.inner ..)) => False
  | _ => True

variable {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party}
theorem reads_deposit {A : Z R → Prop} (h : ∀ y, A (.inr (.hands y))) (y : Lot) : Reads A (deposit y : Run R _) := (reads_call (h y)).map _
theorem reads_sums {A : Z R → Prop} (h : ∀ y, A (.inr (.hands y))) (J : Job R) : Reads A (sums panel C C' J) :=
  ((reads_deposit h _).map _).bind fun _ => ((reads_deposit h _).map _).bind fun _ => ((reads_deposit h _).map _).bind fun _ => trivial

variable (C) in
/-- The signer that is treated apart. -/
def Lone (J : Job R) (i : p.Party) : Prop := i ∈ crowd C J ∧ apart C J.crew i = i
theorem lone_iff {J : Job R} {j i : p.Party} (hj : j ∈ crowd C J) : Lone C J i ↔ i = apart C J.crew j := by
  have ne : (p.signers J.crew \ C).Nonempty := ⟨j, hj⟩
  simp only [Lone, apart, dif_pos ne]
  exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ ne.choose_spec, h.symm⟩⟩
theorem Lone.unique {J : Job R} {i i' : p.Party} (h : Lone C J i) (h' : Lone C J i') : i = i' :=
  ((lone_iff h.1).1 h).trans ((lone_iff h.1).1 h').symm

theorem jobs_send (B : Record R) (j l J r) : (B.note (.send j l J) r).jobs = update B.jobs l (some J) := by
  cases l <;> simp only [Record.note] <;> (try split_ifs) <;> rfl
theorem jobs_other (B : Record R) {x : Post R} (h : ∀ j l J, x ≠ .send j l J) (r) : (B.note x r).jobs = B.jobs := by
  cases x with
  | send j l J => exact absurd rfl (h j l J)
  | _ => rfl
theorem who_noted (M : Notes R) (j l y) (l' : Label R) : (noted M j l y).who l' = if l' = l then insert j (M.who l) else M.who l' := by
  split_ifs with c
  · subst c; simp only [noted, update_self]
  · exact update_of_ne c ..
theorem sent_noted_ne (M : Notes R) (j l y) {l' : Label R} (h : l' ≠ l) : (noted M j l y).sent l' = M.sent l' := update_of_ne h ..
theorem sent_noted (M : Notes R) (j l y) : (noted M j l y).sent l = update (M.sent l) j y := by simp only [noted, update_self]
theorem closes {M : Notes R} {J : Job R} {j : p.Party} {l : Label R} (y) : crowd C J ⊆ (noted M j l y).who l ↔ Done C M J j l := by
  rw [who_noted, if_pos rfl]; exact subset_insert_iff
/-- The job of a label that takes a message. -/
theorem job_eq {B : Record R} {who} {j l J J'} (h : B.Allows panel C who (.send j l J)) (e : B.jobs l = some J') : J' = J := by
  rcases h.2.2.2.1 with c | c <;> rw [c] at e
  · cases e
  · exact (Option.some.inj e).symm
theorem not_closed {B : Record R} {who} {j l J J'} (h : B.Allows panel C who (.send j l J)) (e : B.jobs l = some J') :
    ¬ crowd C J' ⊆ who l := fun c => by obtain rfl := job_eq h e; exact h.2.1 (c h.1)

section Sides
variable {f : (x : Post R) → Board R → Run R (x.Reply × Notes R × (Name → p.Party → Tag R))} {B : Board R} {T : Tab (V R)}
theorem side_no {x : Post R} (h : ¬ B.1.Allows panel C B.2.1.who x) : side panel C f (.inr x) B = pure (x.refuse, B) := if_neg h
theorem side_yes {x : Post R} (h : B.1.Allows panel C B.2.1.who x) :
    side panel C f (.inr x) B = (fun r => (r.1, B.1.note x r.1, r.2)) <$> f x B := if_pos h
end Sides

theorem setAt_who (M : Notes R) (a v e j k w lock) : (setAt M a v e j k w lock).who = M.who := rfl
theorem setAt_sent (M : Notes R) (a v e j k w lock) : (setAt M a v e j k w lock).sent = M.sent := rfl
theorem setAt_all {M : Notes R} {a v e j k w lock} {P : (z : Hash R) → z.Val → Prop} (h₀ : ∀ z y, M.set z = some y → P z y)
    (h₁ : P (.wrap a v e j k) w) (h₂ : ∀ x, lock = some x → P (.lock a v e j (k, x.1)) x.2) (z y)
    (h : (setAt M a v e j k w lock).set z = some y) : P z y := by
  have one {y} (h : update M.set (.wrap a v e j k) (some w) z = some y) : P z y := by
    by_cases c : z = .wrap a v e j k
    · subst c; rw [update_self] at h; cases h; exact h₁
    · rw [update_of_ne c] at h; exact h₀ z y h
  rcases lock with _ | x
  · exact one h
  · by_cases c : z = .lock a v e j (k, x.1)
    · subst c
      have : update (update M.set (.wrap a v e j k) (some w)) (.lock a v e j (k, x.1)) (some x.2) (.lock a v e j (k, x.1)) = some y := h
      rw [update_self] at this; cases this; exact h₂ x rfl
    · exact one ((update_of_ne c ..).symm.trans h)
theorem update_ne_none {set : (z : Hash R) → Option z.Val} {y y' : Hash R} (h : set y ≠ none) (w : y'.Val) : update set y' (some w) y ≠ none := by
  by_cases e : y = y'
  · subst e; rw [update_self]; exact nofun
  · rwa [update_of_ne e]
theorem setAt_keeps {M : Notes R} {z} (h : M.set z ≠ none) (a v e j k w lock) : (setAt M a v e j k w lock).set z ≠ none := by
  rcases lock with _ | x
  exacts [update_ne_none h _, update_ne_none (update_ne_none h _) _]
theorem setAt_wrap (M : Notes R) (a v e j k w lock) : (setAt M a v e j k w lock).set (.wrap a v e j k) ≠ none := by
  have : update M.set (.wrap a v e j k) (some w) (.wrap a v e j k) ≠ none := by rw [update_self]; exact nofun
  rcases lock with _ | x
  exacts [this, update_ne_none this _]
theorem setAt_lock (M : Notes R) (a v e j k w x) : (setAt M a v e j k w (some x)).set (.lock a v e j (k, x.1)) ≠ none := by
  simp only [setAt, Option.elim, update_self]; exact nofun

end MoulinCores.Wire.First.Mid.Locks
