import ExactSeeds.Joined.Witness.BesideMet
import ExactSeeds.Joined.Witness.Deployed
/-! # One deployment among nine holders signs beside each corrupt set -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open Prep.Witness Proof.Deploy
open Prep.Design (program)
set_option maxRecDepth 4000

namespace Moving
theorem msg_forth {E : SeedEngine.Setting} (C : Finset E.H) (m : (Move.setting E C).Msg) :
    Move.msg C (Move.msg (E := Move.setting E C) E.corrupt m) = m := by
  funext x
  rcases x with _ | _ | _ | _ | _ | _ | ⟨_ | _ | _⟩ | ⟨_ | _ | _⟩ | _ <;> rfl

section Gen
variable {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f) (x : J.Session)
/-- A session under another pair of sets. -/
def moved : (J.under C U).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := Move.order _ _ x.y
  name := x.name
  write r m := x.write r (Move.msg (E := Move.setting J.E (C.map J.holder.toEmbedding)) J.E.corrupt m)
  O := x.O
  S := x.S
  msg := x.msg
theorem moved_program : program (moved C U x).y = Move.program (E := J.E) (C.map J.holder.toEmbedding) (program x.y) :=
  program_move x.y
theorem moved_fits {k} (f : x.Fits ∅ k) (read : ∀ r m, J.X.read (program x.y) r (x.write r m) = some m) :
    (moved C U x).Fits ∅ k := by
  refine ⟨fun ν => ?_, fun r m _ _ _ => ?_, f.unpacked, disjoint_empty_right _, f.sets, f.attempts, f.sizes⟩
  · obtain ⟨z, e, salts, get, onl⟩ := f.parse ν
    exact ⟨⟨Move.program (E := J.E) _ z.prog, z.salt, z.source⟩, congrArg (Option.map _) e, salts,
      (get_move _ _ J.π z.prog).trans (congrArg (Option.map _) get), onl⟩
  · rw [moved_program]
    have back := program_back (E := J.E) (C := C.map J.holder.toEmbedding) (program x.y)
    refine Eq.trans (congrArg (fun P => (J.X.read P r _).map (Move.msg (E := J.E) (C.map J.holder.toEmbedding))) back) ?_
    exact (congrArg (Option.map _) (read r _)).trans (congrArg some (msg_forth (E := J.E) _ m))
theorem moved_node : (program (moved C U x).y).nodeChance = (program x.y).nodeChance := by
  rw [moved_program]
  exact sum_congr rfl fun c _ => by cases c <;> rfl
theorem moved_loss (n k k') : (moved C U x).loss n k k' = x.loss n k k' := by
  unfold Session.loss
  rw [moved_node, term_move]; rfl
theorem moved_short (k) : short (moved C U x).y k = short x.y k := rfl
end Gen

theorem signs_of {Γ : Profile} (P : Deployment Γ) (ok : P.Ok (q ^ 11)) {A : Mat} (r : Further.Regular ((4 + 1) * 1023) A)
    (slots : Γ.σ = design) (x : (P.J A).Session) {k L l : ℕ} (X : x.Fits ∅ k)
    (read : ∀ r m, (P.J A).X.read (program x.y) r (x.write r m) = some m) (sh : short x.y k ≤ 7 / 2 ^ 70)
    (last : ∀ y z, (P.J A).X.parse y = some z → z.prog.last ≤ L) (lv : ∀ one, P.G.levels one ≤ l)
    (loss : x.loss (flat ((L + 6) * ((Γ.N + 1) * stepCalls (P.J A)) + (10 + x.y.r.attempts.length * (l + 7)) * (Γ.N + 1))) k (q ^ 11) <
      1 / 2 ^ 119) (C U) (within : C ⊆ U.1) (H : Bytes → Out) (rho : Rho) (s : Pair) (lead salt) (zero : s.1 = 0) (hs : size s.2 ≤ 4) :
    (moved C U x).Fits ∅ k ∧ 0.176 ≤ Session.deliversBeside (J := P.under C U A) H C (moved C U x) (rho, A) s lead salt := by
  obtain ⟨g, f, -⟩ := (Proof.deploys _ _ _ ok).1 C U within
  have Y := moved_fits C U x X read
  refine ⟨Y, beside_often Proof.signsBeside slots r (f A).1 g Y ((moved_short C U x k).trans_le sh) (fun H pk lead salt =>
    ⟨_, (moved_loss C U x _ _ _).trans_lt loss, beside_keeps (J := P.under C U A) H C pk (moved C U x) lead salt (L := L)
      (fun ν z e => ⟨((f A).1.programs _ z e).2.2.1, ?_⟩) lv⟩) H rho s lead salt zero hs⟩
  obtain ⟨z', e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact last _ z' e'
end Moving
open Moving

/-- **One deployment signs.** At some matrix, the deployment of `deployed_met` has at most `2²⁸` places, and beside each corrupt set within
a set of four, all online and following the code, one batch and one run give a signature with chance at least 0.176. -/
theorem deployed_signs : ∃ A, @Fintype.card _ ((deployment true).J A).E.places ≤ 2 ^ 28 ∧
    ∀ (C : Finset (Fin 9)) (U : SeedEngine.Sets (Fin 9) 4), C ⊆ U.1 → ∀ msg,
    ∃ x : ((deployment true).under C U A).Session, x.msg = msg ∧ C ⊆ x.O ∧
      ∀ (H : Bytes → Out) (rho : Rho) (s : Pair) lead salt, s.1 = 0 → size s.2 ≤ 4 →
        x.Fits ∅ 32 ∧ 0.176 ≤ Session.deliversBeside (J := (deployment true).under C U A) H C x (rho, A) s lead salt := by
  obtain ⟨A, r⟩ := exists_regular
  let plus : SeedEngine.Sets (Fin 9) 4 := ⟨{0, 1, 2, 3}, by decide⟩
  let κ := key ∅ plus (empty_subset _) A
  refine ⟨A, Full.places_le κ, fun C U within msg => ?_⟩
  let x : ((deployment true).J A).Session := session true ∅ plus (empty_subset _) A msg
  refine ⟨moved (J := (deployment true).J A) C U x, rfl, subset_univ _, fun H rho s lead salt zero hs =>
    signs_of (deployment true) (deployed_met true).1 r rfl x (L := 151) (l := 4) (session_fits true plus A msg)
      (fun r m => read_write κ _ r m) (short_le true ∅ plus (empty_subset _) A msg)
      (fun y z e => by cases e; exact (Full.last_eq κ _ _).le) (levels_le true ∅ plus (empty_subset _))
      (loss_lt true ∅ plus (empty_subset _) A msg (capped_flat ?_)) C U within H rho s lead salt zero hs⟩
  have e₁ : stepCalls ((deployment true).J A) = 2 + 9 * 406 :=
    (by decide : 2 + Fintype.card (Fin 9) * SeedEngine.parts 28 = 2 + 9 * 406)
  have e₂ : x.y.r.attempts.length = 32 := rfl
  have e₃ : (nine true).N = 9 := rfl
  rw [e₁, e₂, e₃]
  norm_num
end ExactSeeds.Joined.Witness
