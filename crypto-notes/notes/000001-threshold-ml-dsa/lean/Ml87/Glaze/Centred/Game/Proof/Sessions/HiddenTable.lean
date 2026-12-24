import Ml87.Glaze.Centred.Game.Proof.Sessions.Stays
-- A copy of `Glaze.Centred.Game.Proof.Sessions.HiddenTable` at the constants of ML-DSA-87.
/-! # Sessions: the seeds and keys under which the simulator's table holds points -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-- A seed with its block and party, or a key. -/
abbrev Guess (Γ : Setting) := Place Γ × B32 ⊕ B32
def guess : Ora Γ → Option (Guess Γ)
  | .padCommit id i b sd | .cellPad id i b sd _ => some (.inl ((id, b, i), sd))
  | .mask key .. => some (.inr key)
  | .content .. => none
/-- The seeds and keys that a table holds. -/
def guesses (t : Table Γ) : Set (Guess Γ) := {m | ∃ z, t z ≠ none ∧ guess z = some m}
theorem touched_iff {t : Table Γ} {id i b sd} : Touched t id i b sd ↔ .inl ((id, b, i), sd) ∈ guesses t := by
  refine ⟨fun h => h.elim (fun h => ⟨_, h, rfl⟩) fun ⟨_, h⟩ => ⟨_, h, rfl⟩, fun ⟨z, h, e⟩ => ?_⟩
  cases z <;> cases e
  exacts [.inl h, .inr ⟨_, h⟩]
theorem guesses_update {t : Table Γ} {A : Set (Guess Γ)} (h : guesses t ⊆ A) {z : Ora Γ} (hz : ∀ m, guess z = some m → m ∈ A) (v) :
    guesses (update t z v) ⊆ A := fun m ⟨y, hy, e⟩ => by
  by_cases c : y = z
  · exact hz m (c ▸ e)
  · exact h ⟨y, by rwa [update_off c] at hy, e⟩
theorem guesses_ora {Q : Type} {R : Q → Type} {ok : Q → Prop} {A : Set (Guess Γ)} {z : Ora Γ} (hz : ∀ m, guess z = some m → m ∈ A)
    {s : Sim Γ} (h : guesses s.table ⊆ A) : Runs (R := R) ok (fun r => guesses r.2.table ⊆ A) (Sim.ora z s) :=
  Runs.elim (fun _ => Runs.map fun _ => guesses_update h hz _) fun _ _ => h
theorem guesses_serve {Q β : Type} {R : Q → Type} {ok : Q → Prop} {A : Set (Guess Γ)} {p : Prog (Ora Γ) Ora.Ans β}
    (hp : Runs (fun z => ∀ m, guess z = some m → m ∈ A) (fun _ => True) p) {s : Sim Γ} (h : guesses s.table ⊆ A) :
    Runs (R := R) ok (fun r => guesses r.2.table ⊆ A) (p.serve Sim.ora s) :=
  (hp.serve (J := fun s : Sim Γ => guesses s.table ⊆ A) (fun _ _ hz h => guesses_ora hz h) h).mono (fun _ h => h) fun _ h => h.2
theorem runs_among {Q β : Type} {R : Q → Type} {ok : Q → Prop} {S : Finset (Party Γ.ρ)} {d : β} {f : Party Γ.ρ → Prog Q R β}
    (h : ∀ l ∈ S, Runs ok (fun _ => True) (f l)) : Runs ok (fun _ => True) (forMembers S d f) :=
  (Runs.each (P := fun _ _ => True) fun l => Runs.ite (h l) fun _ => Runs.pure trivial).mono (fun _ h => h) fun _ _ => trivial

variable (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (o : Deal Γ.ρ) (K : Keys Γ)
/-- The cell of a seed is filled at Commit alone. -/
def Arms (y : Inner Γ) : Low U Z → Prop
  | .arm x => ∃ S B, y = .act x.2.2 (.commit x.1 S B x.2.1)
  | _ => True
/-- The seeds and keys that a call other than an opening can add. -/
def added : Inner Γ → Set (Guess Γ)
  | .ora z | .act _ (.ora z) => {m | guess z = some m}
  | .act i (.respond ..) => Set.range fun l => .inr (K (min i l) (max i l))
  | _ => ∅
theorem added_le (y : Inner Γ) : (added K y).encard ≤ y.cost := by
  have one (z : Ora Γ) : {m | guess z = some m}.encard ≤ (1 : ℕ) :=
    Set.encard_le_one_iff.2 fun _ _ e e' => Option.some.inj (Eq.trans (Eq.symm e) e')
  rcases y with x | z | ⟨c, x⟩ | ⟨i, x⟩
  any_goals first | exact one _ | exact Set.encard_empty.le.trans zero_le
  cases x
  any_goals first | exact one _ | exact Set.encard_empty.le.trans zero_le
  rw [added, ← Set.image_univ]
  exact (Set.encard_image_le ..).trans (by simp [Inner.cost])
theorem check_table {y} (s : Sim Γ) (c x) : Runs (Arms U Z y) (fun r => r.2.table = s.table) (midCheck U Z j s c x) := by
  refine Runs.elim (fun _ => rfl) fun p _ => Runs.map ((runs_poolServe (Runs.sample _) (fun p n => ?_) (fun p => ?_) p c x).mono
    (fun _ h => h) fun _ _ => rfl)
  · exact Runs.dite (fun _ => Runs.call_bind trivial fun _ => Runs.call_bind trivial fun ω => Runs.elim (fun _ => Runs.sample _)
      fun _ _ => trivial) fun _ => Runs.call_bind trivial fun ω => Runs.elim (fun _ => Runs.sample _) fun _ _ => trivial
  · cases x <;> first | exact Runs.sample _ | exact Runs.call trivial
theorem other_guesses (y : Inner Γ) (hy : ∀ i id b v, y ≠ .act i (.open id b v)) (s : Sim Γ) :
    Runs (Arms U Z y) (fun r => guesses r.2.table ⊆ guesses s.table ∪ added K y) (midBare U Z j o K y s) := by
  have r : guesses s.table ⊆ guesses s.table ∪ added K y := Set.subset_union_left
  have check {t : Sim Γ} (h : guesses t.table ⊆ guesses s.table ∪ added K y) (c x) :
      Runs (Arms U Z y) (fun r => guesses r.2.table ⊆ guesses s.table ∪ added K y) (midCheck U Z j t c x) :=
    (check_table U Z j t c x).mono (fun _ h => h) fun _ e => e ▸ h
  rcases y with x | z | ⟨c, x⟩ | ⟨i, x⟩
  · exact Runs.map ⟨trivial, fun _ => r⟩
  · exact guesses_ora (fun _ e => .inr e) r
  · exact check r c x
  cases x with
  | hash x => exact Runs.map ⟨trivial, fun _ => r⟩
  | ora z => exact guesses_ora (fun _ e => .inr e) r
  | join id S B =>
    refine (check r _ _).bind fun u hu => Runs.ite (fun _ => (Runs.forM fun _ _ => Runs.call trivial).bind fun _ _ =>
      (check hu _ _).bind fun v hv => Runs.pure ?_) fun _ => hu
    dsimp only; split_ifs <;> exact hv
  | tag id => exact check r (some i) (.tag id)
  | commit id S B b =>
    have rest : Runs (R := Low.Ans) (Arms U Z (.act i (.commit id S B b)))
        (fun r => guesses r.2.table ⊆ guesses s.table ∪ added K (.act i (.commit id S B b))) (do
        let cm ← sample (Common.unif Dig)
        let (padded, s) ← (each B.K fun n => do
          let ω ← call (R := Two Ask.Ans Low.Ans) (.inl (.twist id (B.number b n)))
          ω.elim (pure ()) fun ω => call (R := Two Ask.Ans Low.Ans) (.inr (.grow id (B.number b n) S B i (ω i)))
          sample (Common.unif (Pad 11))).serve (both U Z j i) s
        pure ((cm, padWith 0 padded), ({ s with made := update s.made (id, b, i) (some (cm, padWith 0 padded)) } : Sim Γ))) := by
      refine Runs.sample_bind fun cm => Runs.bind (Runs.serve
        (ok := Sum.elim (fun _ => True) (Arms U Z (.act i (.commit id S B b)))) (P := fun _ => ∀ _ : Fin B.K, True)
        (J := fun t : Sim Γ => guesses t.table ⊆ guesses s.table ∪ added K (.act i (.commit id S B b))) (fun x t hx ht => ?_) ?_ r)
        fun u hu => hu.2
      · rcases x with x | x
        · exact check ht _ _
        · exact Runs.map ⟨hx, fun _ => ht⟩
      · refine Runs.each (P := fun _ _ => True) fun n => ?_
        refine Runs.call_bind trivial fun ω => ?_
        cases ω
        · exact fun _ => trivial
        · exact ⟨trivial, fun _ _ => trivial⟩
    exact Runs.ite (fun e => Runs.call_bind ⟨S, B, rfl⟩ fun _ => rest) fun _ => rest
  | «open» id b v => exact absurd rfl (hy i id b v)
  | score id S B n c =>
    exact (check r _ _).bind fun u hu => Runs.call_bind trivial fun v => Runs.bind
      (Runs.elim (P := fun _ => True) (fun _ => Runs.call trivial) fun _ _ => trivial) fun _ _ => hu
  | prove id n ct c x => exact r
  | check id x => exact check r (some i) (.check id x)
  | respond id S n ct c os =>
    refine Runs.bind (guesses_serve (Runs.bind (runs_among fun l _ => ?_) fun _ _ => Runs.pure trivial) r)
      fun u hu => Runs.ite (fun _ => ?_) fun _ => ?_
    · exact ⟨fun m e => .inr ⟨l, Option.some.inj e⟩, fun _ => trivial⟩
    · exact ⟨trivial, fun _ => hu⟩
    · exact fun _ => hu
/-- An opening reads its seed first, and adds points under this seed alone. -/
theorem open_guesses (i id b v) (s : Sim Γ) : ∃ f, midBare U Z j o K (.act i (.open id b v)) s = low (.seed (id, b, i)) >>= f ∧
    ∀ sd, Runs (Arms U Z (.act i (.open id b v))) (fun r => r.1 = sd ∧ guesses r.2.table ⊆ insert (.inl ((id, b, i), sd)) (guesses s.table))
      (f sd) := by
  refine ⟨_, rfl, fun sd => ?_⟩
  have r : guesses s.table ⊆ insert (.inl ((id, b, i), sd)) (guesses s.table) := Set.subset_insert ..
  split
  · rename_i p _
    split
    · rename_i cm padded _
      have seeds (w) (x) (e : closing U j s.table w s.closed id b p.set i cm = some x) :
          ∀ l ∈ p.set.erase i, .inl ((id, b, l), x.2 l) ∈ guesses s.table := fun l hl => by
        obtain ⟨v', -, e1⟩ := Option.bind_eq_some_iff.1 e
        split_ifs at e1
        obtain ⟨sds, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
        simp only [Sim.seeds] at e2
        split_ifs at e2 with c
        cases e2
        exact ⟨_, by rw [c.choose_spec l hl]; nofun, rfl⟩
      refine Runs.bind (Runs.foldlM (P := fun t => guesses t.table ⊆ insert (.inl ((id, b, i), sd)) (guesses s.table))
        (fun t n ht => ?_) r) fun t ht => ⟨rfl, guesses_update ht (fun _ e => by cases e; exact .inl rfl) _⟩
      unfold midOpening
      split
      · refine Runs.bind (P := fun u : _ × Sim Γ => guesses u.2.table ⊆ insert (.inl ((id, b, i), sd)) (guesses s.table))
          (Runs.elim (fun _ => ?_) fun x e => ?_) fun u hu => ?_
        · exact ⟨trivial, fun _ => ht⟩
        · refine Runs.bind (guesses_serve (runs_among fun l hl => ?_) ht) fun u hu => ?_
          · exact ⟨fun m e' => .inr (Option.some.inj e' ▸ seeds _ x e l hl), fun _ => trivial⟩
          · exact ⟨trivial, fun _ => hu⟩
        · exact guesses_update hu (fun _ e => by cases e; exact .inl rfl) _
      · exact ht
    · exact ⟨rfl, r⟩
  · exact ⟨rfl, r⟩
theorem late_other (m : Marks) (s : Sim Γ) (y : Inner Γ) (hy : ∀ i id b v, y ≠ .act i (.open id b v)) (v : y.Ans) :
    (m.note s y v).late = m.late := by
  rcases y with _ | _ | _ | ⟨i, x⟩
  any_goals rfl
  cases x <;> first | rfl | exact absurd rfl (hy _ _ _ _)

end Glaze.Game.Sess
