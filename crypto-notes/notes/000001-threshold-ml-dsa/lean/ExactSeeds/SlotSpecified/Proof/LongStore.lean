import ExactSeeds.SlotSpecified.Statement.Claims
import ExactSeeds.Specified.Proof.LongSolver
import ExactSeeds.SlotBatch.Proof.Joined.LongRun
/-! # The labels of seeds that batches and runs read, on the engine as specified -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Long
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call asks)
open SeedEngine.Specified (Top taking stream)
open SeedEngine.Specified.Proof (realStage_some)
open SeedEngine.Specified.Proof.Join (taking_ind)
open SeedEngine.Specified.Proof.JoinSets (named_aside)
open SeedEngine.Keyed.Proof (Named asks_reads reading_zero asks_named stepped_asks)
open ExactSeeds.Joined.Specified.Proof.Labels (reads reads_some)
open Joined.Proof
open Joined.Proof.Long (Sparse Grown Names begins sparse_map sparse_serve grown_serve calls_within engine_asking named_mono AllFine stray
  fine_asking)
open Joined.Proof.WholeCounts (Brief brief_asking weigh_host quiet_fetch)
open Joined.Proof.Label (leaves_map leaves_seq leaves_all leaves_mono leaves_serve_result)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H}
  {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}

/-- The start of a batch. -/
def opens {A : Mat} : Under Z A → Bool
  | .ask x => begins (J := S.J A) (.inr x)
  | _ => false
def opening : Act Z P B → Bool
  | .under _ x => opens x
  | _ => false
variable (Z) in
abbrev Stores := (kid : S.Kid) → Store Z kid

theorem quiet_idle {Q τ : Type} {R : Q → Type} {o : Q → Bool} (kid : S.Kid) (key x) (w : τ) :
    (idle (R := R) kid key x w).Calls o 0 := by
  rcases x with (z | z) | x
  exacts [(Prog.Calls.sample _ _).map, (Prog.Calls.sample _ _).map, trivial]
theorem host_same {Q τ : Type} {R : Q → Type} (engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)) (x : S.Calls) (s : S.Memory × τ) :
    Leaves (fun r => r.2.2 = s.2) (host engine C idle x s) := by
  obtain ⟨m, t⟩ := s
  rcases x with z | x
  · exact leaves_map.2 (leaves_all (fun _ => rfl) _)
  cases x <;> simp only [Suite.host]
  case under kid y =>
    split
    · refine leaves_map.2 ?_
      rcases y with (z | z) | y
      exacts [leaves_map.2 (leaves_all (fun _ => rfl) _), leaves_map.2 (leaves_all (fun _ => rfl) _), rfl]
    · rfl
  case verdict =>
    split
    exacts [leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun o => by cases o <;> rfl) _)) _), rfl]
  case join => split; exacts [leaves_map.2 (leaves_all (fun o => by cases o <;> rfl) _), rfl]
  case round => split; exacts [leaves_map.2 (leaves_all (fun o => by cases o <;> rfl) _), rfl]
  case fix => exact leaves_map.2 (leaves_all (fun _ => rfl) _)
  case draw => exact leaves_map.2 (leaves_all (fun o => by cases o <;> rfl) _)
  case start => exact leaves_map.2 (leaves_all (fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl) _)

/-- The whole game names few labels, if each call under a key does. -/
theorem sparse_whole {I : (kid : S.Kid) → Finset kid.J.E.Dg → Lodger kid → Prop} {U : S.E.Sets} {long : Z.top.Other → Prop}
    {may : Names S → Finset Z.top.Other} {k n : ℕ} (mono : ∀ W W', W ⊆ W' → may W ⊆ may W') (few : ∀ W, #(may W) ≤ k * #W)
    (more : ∀ kid D D' w, D ⊆ D' → I kid D w → I kid D' w)
    (only : ∀ kid key x w W, I kid (Joined.Proof.Long.under W kid) w.1 → (onStore Z H C kid (streamed (RB := RB) kid) key x w).Calls
      (fun c => ∃ b ∈ reads (B := B) (P := P) U long c, b ∉ may W) 0)
    (keep : ∀ kid key x w D, I kid D w.1 →
      Leaves (fun r => Grown (I kid) D (opens x).toNat r.2.1) (onStore Z H C kid (streamed (P := P) (RB := RB) kid) key x w))
    (first : ∀ kid, I kid ∅ (Store.start Z kid).1) {A : Attacker Z P RB} (hA : A.Calls opening n) (cap strong) :
    Sparse (reads (B := B) (P := P) U long) (k * n) (whole H C cap strong A) ∅ := by
  let J (W : Names S) (s : S.Memory × Stores Z) : Prop := ∀ kid, I kid (Joined.Proof.Long.under W kid) (s.2 kid).1
  refine sparse_map _ (sparse_serve (I := J) mono few ?_ ?_ hA (Z := ∅)
    (fun kid => more _ _ _ _ (empty_subset _) (first kid)) (by simp) (empty_subset _))
  · intro c s W i
    have z {c : Above Z P B} (h : reads U long c = none) : (call (R := Above.Ans RB) c).Calls
        (fun c => ∃ b ∈ reads (B := B) (P := P) U long c, b ∉ may W) 0 := Prog.Calls.call_zero (by simp [h]) _
    cases c <;> simp only [parties]
    case setup => exact (z rfl).map
    case admit => exact (z rfl).map
    case hash => exact (z rfl).map
    case draw => exact weigh_host (fun c => by cases c <;> exact z rfl) _ _ fun _ _ _ _ => quiet_idle ..
    case clock i m u => refine .map ?_; cases (s.1.runs i)[m]?; exacts [trivial, z rfl]
    case under kid x => exact .ite (only kid _ x _ W (i kid)).map.map trivial
    all_goals exact weigh_host (fun c => z rfl) _ _ fun _ _ _ _ => quiet_idle ..
  · intro c s W i
    have same (m) {t : S.Memory × Stores Z} (e : t.2 = s.2) : Grown J W m t := ⟨W, Subset.rfl, le_self_add, fun kid => e ▸ i kid⟩
    cases c <;> simp only [parties]
    case setup => exact leaves_map.2 (leaves_all (fun _ => same _ rfl) _)
    case admit => exact leaves_map.2 (leaves_all (fun _ => same _ rfl) _)
    case hash => exact leaves_map.2 (leaves_all (fun _ => same _ rfl) _)
    case clock => exact leaves_map.2 (leaves_all (fun _ => same _ rfl) _)
    case under kid x =>
      split
      swap
      · exact same _ rfl
      refine leaves_map.2 (leaves_map.2 (leaves_mono (keep kid _ x _ _ (i kid)) fun r ⟨D, sub, le, n⟩ => ?_))
      refine ⟨W ∪ (D \ Joined.Proof.Long.under W kid).image (⟨kid, ·⟩), subset_union_left, (card_union_le ..).trans
        (Nat.add_le_add_left (card_image_le.trans ?_) _), fun k => ?_⟩
      · rw [card_sdiff_of_subset sub]; exact Nat.sub_le_of_le_add (le.trans_eq (Nat.add_comm ..))
      by_cases e : k = kid
      · subst e
        simp only [update_self]
        refine more _ _ _ _ (fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩) n
        by_cases d : y ∈ Joined.Proof.Long.under W k
        exacts [mem_union_left _ (mem_filter.1 d).2, mem_union_right _ (mem_image.2 ⟨y, mem_sdiff.2 ⟨hy, d⟩, rfl⟩)]
      · simp only [update_of_ne e]
        exact more _ _ _ _ (fun y hy => mem_filter.2 ⟨mem_univ _, mem_union_left _ (mem_filter.1 hy).2⟩) (i k)
    case draw i _ => exact leaves_mono (host_same _ (.inr (.draw i)) s) fun _ e => same _ e
    case start i x => exact leaves_mono (host_same _ (.inr (.start i x)) s) fun _ e => same _ e
    case join i m y => exact leaves_mono (host_same _ (.inr (.join i m y)) s) fun _ e => same _ e
    case round i m y => exact leaves_mono (host_same _ (.inr (.round i m y)) s) fun _ e => same _ e
    case verdict i m y => exact leaves_mono (host_same _ (.inr (.verdict i m y)) s) fun _ e => same _ e

variable {kid : S.Kid} {key : G.H → G.Wires}
section Code
variable {Q : Type} {R : Q → Type} {hash : (z : (Z.Y (mat kid)).Raw) → Prog Q R ((Z.Y _).Ans z)}
  {under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)} {o : Q → Bool}
theorem calls_stream (hh : ∀ z, (hash z).Calls o 0) {j l n} (hu : (under j l).Calls o n) :
    (stream (Z.low _) hash under j l).Calls o n :=
  Prog.Calls.bind (b := 0) hu fun _ => KeyCounts.quiet_via hh _
/-- The calls of the code behind a need, if each answer under a label costs its mark. -/
theorem supplies_calls {w : Z.Label (mat kid) → Bool} (hh : ∀ z, (hash z).Calls o 0) (hu : ∀ j l, (under j l).Calls o (w l).toNat)
    (salt) (c : Needs kid) (s)
    (h : ∀ c', c = .inl (.inl c') → (taking kid.J.X (filling (Z.fill _)) c' s.1).Calls (Sum.elim (fun _ => false) fun y => w (.inl y.2.2)) 0)
    (h' : ∀ i u, c = .inr (i, u) → w (Z.spot _ u) = false) : (supplies Z kid hash under salt c s).Calls o 0 := by
  obtain ⟨s, T⟩ := s
  rcases c with (c | z) | ⟨i, u⟩
  · have main : (SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) hash under c s).Calls o 0 := by
      refine (Prog.Calls.via (k := 1) ?_ (h c rfl)).mono le_rfl
      rintro (z | ⟨j, p, u⟩)
      exacts [KeyCounts.quiet_via hh _, ((calls_stream hh (hu ..)).mono (Nat.one_mul _).ge).map]
    cases c
    case fix => trivial
    case draw j =>
      cases salt
      · trivial
      · refine Prog.Calls.map ?_
        unfold SeedEngine.Specified.salted
        exact .ite (Prog.Calls.sample_bind fun _ => Prog.Calls.bind (a := 0) (b := 0) (hh _) fun _ => trivial) trivial
    all_goals exact main.map
  · exact (quiet_fetch ..).map
  · exact ((calls_stream hh (hu ..)).mono (by rw [h' i u rfl]; rfl)).map
theorem supplies_named (salt) (c : Needs kid) (s) (D : Finset kid.J.E.Dg) (n : Named D s.1) :
    Leaves (fun r => Grown (fun D (s : kid.J.E.Real × _) => Named D s.1) D
      (Sum.elim (onEngine Call.starts) (fun _ => false) c).toNat r.2) (supplies Z kid hash under salt c s) := by
  obtain ⟨s, T⟩ := s
  have same {m} {t : kid.J.E.Real × ((z : G.Hash) → Option z.Ans)} (h : Named D t.1) :
    Grown (fun D (s : kid.J.E.Real × _) => Named D s.1) D m t := ⟨D, Subset.rfl, le_self_add, h⟩
  rcases c with (c | z) | ⟨i, u⟩
  · have main : Leaves (fun r => ∃ D', D ⊆ D' ∧ #D' ≤ #D + c.starts.toNat ∧ Named D' r.2)
        (SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) hash under c s) :=
      Guess.leaves_via (taking_ind kid.J.X _ (J := Named D)
        (M := fun c p => Leaves (fun r => ∃ D', D ⊆ D' ∧ #D' ≤ #D + c.starts.toNat ∧ Named D' r.2) p) (named_aside _) n
        (leaves_mono (stepped_asks c s) fun _ => n.step)
        fun i m _ e y s' _ h => leaves_mono (stepped_asks (.reply i m e y) s') fun _ => h.step (c := .reply i m e y)) _
    cases c
    case fix => exact same n
    case draw j =>
      cases salt
      · exact same n
      · refine leaves_map.2 ?_
        unfold SeedEngine.Specified.salted
        split
        exacts [leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun _ => same n) _)) _), same n]
    all_goals exact leaves_map.2 main
  · exact leaves_map.2 (leaves_all (fun _ => same n) _)
  · exact leaves_map.2 (leaves_all (fun _ => same n) _)
end Code

theorem calls_store {Q : Type} {R : Q → Type} {under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)} {o : Q → Bool}
    {w : Z.Label (mat kid) → Bool} (hu : ∀ j l, (under j l).Calls o (w l).toNat) {x} {s : Store Z kid}
    (h : ∀ {Q' : Type} {R' : Q' → Type} {hash under} {o' : Q' → Bool}, (∀ z, (hash z).Calls o' 0) →
      (∀ j l, (under j l).Calls o' (w l).toNat) → (tenant (R := R') Z H C kid hash under key x s.1).Calls o' 0) :
    (onStore Z H C kid under key x s).Calls o 0 := by
  refine .map ((Prog.Calls.serve (o := Sum.elim o fun _ => false) (k := 1) ?_ (h (fun _ => Prog.Calls.call_zero rfl _) fun j l => ?_)
    _).mono le_rfl)
  · rintro (c | z) T
    · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
    · exact quiet_fetch _ z T _
  · refine (Prog.Calls.via (o := o) (k := 1) (fun c => ?_) (hu j l)).mono (Nat.one_mul _).le
    exact (Prog.Calls.call (Sum.inl c)).mono (Nat.one_mul _).ge
theorem calls_streamed {o : Above Z P B → Bool} {w : Z.Label (mat kid) → Bool}
    (h : ∀ j l, o (.inr (.stream j (Z.lift _ ((Z.low _).short.keyOf l)) ⟨kid, l⟩)) → w l) (j l) :
    (streamed (RB := RB) kid j l).Calls o (w l).toNat :=
  ((Prog.Calls.call _).mono ((toNat_le (h _ l)).trans (Nat.one_mul _).le)).map
theorem lift_seed {A : Mat} {a : (S.J A).E.KeyName} {U : S.E.Sets} (h : Z.lift A a = .inl U) : ∃ V, a = .inl V := by
  rcases a with V | a | a
  exacts [⟨V, rfl⟩, (nomatch h), (nomatch h)]
theorem lift_inj {A : Mat} {V V' : (S.J A).E.Sets} (h : Z.lift A (.inl V) = Z.lift A (.inl V')) : V = V' :=
  Subtype.ext (map_injective _ (congrArg Subtype.val (Sum.inl.inj h)))
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Long
