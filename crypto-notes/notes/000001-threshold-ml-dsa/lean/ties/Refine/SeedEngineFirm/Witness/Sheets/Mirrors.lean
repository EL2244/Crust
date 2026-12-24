import Refine.SeedEngineFirm.Witness.Sheets.Run
/-! # Mirrors on plans that keep no wire, and empty sheets -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Sheets
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Met.Plans Met.Audits Honest Prove
open Common (Bytes)

theorem kept_none {P : Plan} (h : ∀ p < P.steps.val.length, keptBy (step P p) = []) (w : ℕ) : keptAs P w = none := by
  rw [keptAs, List.flatMap_eq_nil_iff.2 fun p hp => by rw [h p (List.mem_range.1 hp)]; rfl]; rfl
theorem exists_mirror {g : Glass} (n : g.plan.nodes.val.length < 2 ^ 32) (h : ∀ w, keptAs g.plan w = none) (s : ∃ s, Stands g.bent s g.mem) :
    ∃ M, IsMirror M g := s.elim fun s hs => ⟨⟨g.bent, s, vec (List.replicate g.plan.nodes.val.length none), g.shadow, 0#u32, vec []⟩, ⟨rfl, rfl⟩, by
  rw [vec_val (by simpa using n), List.map_replicate, List.map_congr_left fun w _ => h w]; simp, hs⟩
/-- A mirror that holds all wanted wires forms none. -/
theorem form_there (aes) {g : Glass} {keys : Option keys.Keys} (names) {wanted : List ℕ} (k : keys.isNone = g.shadow)
    (h : ∀ w ∈ wanted, (g.mem.points w).There) : g.form aes keys names wanted = (true, g) := by
  have n (w) : ¬ Needs g wanted w := fun c => by
    induction c with
    | wanted a b => exact b (h _ a)
    | read _ _ _ ih => exact ih
  simp [Glass.form, n, k]
/-- The first two vectors of a family are zero, modulo q and modulo p. -/
def nils (w : ℕ) : Vec := if w = 0 then .q [0] else if w = 1 then .ten [0] else .none
theorem nils_typed {m a n : ℕ} {ring : ℕ → Ring} {count : ℕ → ℕ} (h : ring 0 = .Residue ∧ count 0 = 1 ∧ ring 1 = .Short ∧ count 1 = 1) :
    ∀ w < n, ∃ d, IsVec m a (ring w) (count w) d (nils w)
  | 0, _ => ⟨.Residues (vec [0#u32]), by rw [h.1, h.2.1]; simp [nils, IsVec, vec_val, Red, res, q]⟩
  | 1, _ => ⟨.Residues (vec [0#u32]), by rw [h.2.2.1, h.2.2.2]; simp [nils, IsVec, vec_val, RedS, resS]⟩
  | _ + 2, _ => ⟨.None, trivial⟩
theorem nils_narrow (w h l) : nils w ≠ .two h l := by unfold nils; split_ifs <;> simp
/-- The mirror of a holder whose points are one, and the shadow on replies that are one. -/
def holding (P : Plan) : Glass := ⟨P, false, ⟨ones, noVecs, nils, noVecs, []⟩⟩
def shading (P : Plan) : Glass := ⟨P, true, ⟨nils, noVecs, ones, noVecs, []⟩⟩
/-- The first two wires and public vectors lie modulo q and modulo p, and no wire is kept. -/
def Paired (P : Plan) : Prop := ((node P 0).ring = .Residue ∧ (node P 0).count.val = 1 ∧ (node P 1).ring = .Short ∧ (node P 1).count.val = 1) ∧
  (shown P 0).ring = .Residue ∧ (shown P 0).count.val = 1 ∧ (shown P 1).ring = .Short ∧ (shown P 1).count.val = 1
theorem typed {P : Plan} (b : Bool) (size : P.nodes.val.length < 2 ^ 32 ∧ (bent P b).nodes.val.length < 2 ^ 32 ∧ (bent P b).publics.val.length < 2 ^ 32 ∧
    (bent P b).steps.val.length < 2 ^ 32) (h : Paired (bent P b)) (k : ∀ w, keptAs P w = none) : ∃ M, IsMirror M (if b then shading P else holding P) := by
  cases b
  · exact exists_mirror size.1 k (exists_store size.2 (ones_typed h.1) (fun p hp => (nils_typed (ring := fun p => (shown _ p).ring)
      (count := fun p => (shown _ p).count.val) h.2 p hp).imp fun _ => .inl) ⟨rfl, rfl, rfl⟩ ones_narrow)
  · exact exists_mirror size.1 k (exists_store size.2 (nils_typed h.1) (fun p hp => (ones_typed (ring := fun p => (shown _ p).ring)
      (count := fun p => (shown _ p).count.val) h.2 p hp).imp fun _ => .inl) ⟨rfl, rfl, rfl⟩ nils_narrow)
theorem split {x : Member} (h : Paired x.plan) (n : x.plan.publics.val.length = 2) (m : (∃ M, IsMirror M (holding x.plan)) ∧ ∃ M, IsMirror M (shading x.plan))
    (p : ∀ w < 2, x.mem.points w = ones w) (u : ∀ w < 2, x.mem.publics w = ones w) : Split x (holding x.plan) (shading x.plan) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, m, fun w => ?_, fun w _ _ => ?_, fun w hw => ?_⟩
  · rcases w with _ | _ | w <;> simp [holding, shading, ones, nils, Vec.There, p, Vec.add]
  · rcases w with _ | _ | w <;> simp [holding, ones, Vec.There, p]
  · obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
    all_goals simp [holding, shading, ones, nils, Vec.There, u, n, h.2, Vec.zero]
/-- An empty sheet on prover 0. -/
def blank (keys : Option keys.Keys) : Page := ⟨four, 0, ownerOf keys, .empty, []⟩
theorem empty_ok : Book.empty.Ok ∧ Book.empty.Closed :=
  ⟨⟨by simp [Book.empty, Rows.Ok, cap], by simp [Book.empty], by simp [Book.empty, Book.sizes, cap]⟩, by simp [Book.empty, Book.Closed, Rows.Closed, Rows.start]⟩
theorem empty_clear : Clear .empty .empty := ⟨empty_ok.1, empty_ok.2, empty_ok.1, empty_ok.2, ⟨rfl, rfl, rfl⟩, by
  simp [Book.empty, Book.add, Book.enter, Book.Zero, Rows.Zero, Rows.add, Rows.enter]⟩
/-- A record of two digests, of which the first is zero. -/
theorem exists_record {g : Bytes} (h : g.length = 64) : ∃ r : firm.account.record.Record, logIn r = ⟨[nought, g], []⟩ ∧ Slots.view r.views.deref 0 = nought :=
  ⟨⟨vec [zeros, .from (unbytes g) (by simpa using h)], vec []⟩, by simp [logIn, vec_val, zeros_bytes], by
    simp [Slots.view, Rust.deref_val, vec_val, zeros_bytes]⟩

end Refine.SeedEngineFirm.Met.Sheets
