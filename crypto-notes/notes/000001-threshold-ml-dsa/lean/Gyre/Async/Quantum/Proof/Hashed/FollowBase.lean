import Gyre.Async.Proof.Digests.StepHere
import Gyre.Async.Proof.Keys.Rel
import Gyre.Async.Quantum.Proof.Hashed.FollowPlan
open Gyre.Async.Coupling Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I} {S : Scene L}

section Script
variable {α σ : Type} (h : (x : Call₂ (V L)) → σ → x.Reply × σ) (f : α)
theorem script_prog : ∀ (l : List (Act ℕ (V L))) s n, (stage h (script f l) s n).prog = script f (l.drop n)
  | [], s, n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [stage_succ, Cfg.next]; simp only [List.drop_nil] at ih ⊢; rw [ih]; exact ih
  | _ :: _, _, 0 => rfl
  | a :: l, s, n + 1 => (congrArg Cfg.prog (CoverRun.stage_ask h _ _ s n)).trans (script_prog l _ n)
theorem script_next {l : List (Act ℕ (V L))} {n a} (e : l[n]? = some a) (s) :
    (stage h (script f l) s (n + 1)).st = (h (.old (.act a)) (stage h (script f l) s n).st).2 := by
  have k := script_prog h f l s n
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [List.drop_eq_getElem_cons hn] at k
  rw [stage_succ, Cfg.next, k]
  rfl
theorem script_plain : ∀ l : List (Act ℕ (V L)), Base.Plain (script f l)
  | [] => trivial
  | _ :: l => fun _ => script_plain l
end Script
theorem acts_succ {k y} (e : S.l[k]? = some y) : S.acts (k + 1) =
    S.acts k ++ (if S.Passes (S.at' k).1 y then S.lift (S.at' k).1 y.1 else none).toList := by
  have hk := (List.getElem?_eq_some_iff.1 e).1
  unfold Scene.acts
  rw [List.take_add_one, e, Option.toList_some, List.zipIdx_append, List.filterMap_append, List.length_take,
    Nat.min_eq_left hk.le]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil, zero_add]
  congr 1
theorem acts_prefix {k n} (h : k ≤ n) (hn : n ≤ S.l.length) : S.acts k <+: S.acts n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step n _ ih =>
    rw [acts_succ (List.getElem?_eq_getElem (by omega))]
    exact (ih (by omega)).trans (List.prefix_append ..)
theorem j_le {k} (h : k ≤ Z.n) : Z.j k ≤ Z.m := (acts_prefix h le_rfl).length_le
theorem capped (S : Scene L) : ∀ k, S.p.Capped (S.at' k).1
  | 0 => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | k + 1 => by
    cases e : S.l[k]? with
    | none =>
      have : S.at' (k + 1) = S.at' k := by
        have := List.getElem?_eq_none_iff.1 e
        simp only [Scene.at', List.take_of_length_le this, List.take_of_length_le (Nat.le_succ_of_le this)]
      exact this ▸ capped S k
    | some y =>
      rw [S.at_succ e]
      cases g : S.go (S.at' k).1 y with
      | none => exact capped S k
      | some σ => exact of_decide_eq_true (Option.filter_eq_some_iff.1 g).2

theorem fit (h : Z.Ok) : Z.E.Fit := ⟨h.ok.ok, h.ok.binds⟩
theorem bytes_lt (ω : Ω I) (x) : ω.ς x < 2 ^ 256 := (table I.R ω.1.2.2.2.2.1 x).isLt
theorem cover (h : Z.Ok) {τ υ} (h1 : ∀ x ∈ I.S, τ x = Z.ω.τ x) (h2 : ∀ x ∈ I.M, υ x = Z.ω.υ x) (n) :
    let c := Z.S.q.game Z.S.u Z.S.H τ υ Z.S.π
    stage (Z.S.q.reply Z.S.H τ υ Z.S.ς (c.step .none)) Z.a .init n = realAt Z.E Z.ω Z.a n ∧
      (c.NoLuck (realAt Z.E Z.ω Z.a n).st ↔ (Z.E.c Z.ω).NoLuck (realAt Z.E Z.ω Z.a n).st) := by
  have k := h.covers.1 Z.ω.τ τ Z.ω.υ υ Z.ω.ς Z.ω.ς Z.ω.π Z.ω.π h1 h2 (fun _ _ => rfl) (fun _ _ => rfl) (bytes_lt _) (bytes_lt _) n
  rw [← h.hash, ← h.tabs.2.2.1, ← h.tabs.2.2.2]
  exact k
theorem reply_state {p : Game.Setup L} {H τ υ ς step} (x σ) : (p.reply H τ υ ς step x σ).2 = σ ∨
    ∃ a', step a' σ = some (p.reply H τ υ ς step x σ).2 := by
  rcases x with (y | _ | _ | a) | _ | _
  · cases y <;> exact .inl rfl
  case old.act =>
    simp only [Setup.reply]
    cases e : p.move τ ς step a σ with
    | none => exact .inl rfl
    | some σ' => exact .inr ((Option.bind_eq_some_iff.1 (Option.eq_some_of_filter_eq_some e)).imp fun _ h => h.2)
  all_goals exact .inl rfl
theorem reach_stage {p : Game.Setup L} {H τ υ ς} {c : Ctx Fq (V L) ℕ} (a : Foe L) :
    ∀ n, c.Reachable .none (stage (p.reply H τ υ ς (c.step .none)) a .init n).st
  | 0 => .refl
  | n + 1 => by
    have ih := reach_stage (p := p) (H := H) (τ := τ) (υ := υ) (ς := ς) (c := c) a n
    rw [stage_succ]
    generalize stage _ a _ n = g at ih
    obtain ⟨_ | _ | ⟨x, k⟩, σ⟩ := g
    · exact ih
    · exact ih
    · rcases reply_state (p := p) (H := H) (τ := τ) (υ := υ) (ς := ς) (step := c.step .none) x σ with e | ⟨a', e⟩
      · exact (congrArg (c.Reachable .none) e).mpr ih
      · exact ih.tail ⟨a', e⟩
theorem placed_of {O : Opn ℕ (V L)} [Keep.Inj O] {c : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)} (hr : c.Reachable .none (O.state σ))
    {x} (hx : x ∈ σ.procs) : Placed x := fun s l y hy => by
  have hx' : O.proc x ∈ (O.state σ).procs := List.mem_map_of_mem hx
  have hL := Basic.loc_reach c _ hr _ hx'
  obtain ⟨j, sh, hj⟩ : ∃ j sh, Fact.joined s j sh ∈ (O.proc x).mem := by
    rcases hy with hy | hy | hy
    · exact (hL.1 _ (List.mem_map_of_mem (f := O.fact x.party) hy)).1
    · exact (hL.1 _ (hL.1 _ (List.mem_map_of_mem (f := O.fact x.party) hy))).1
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
      exact Fallback.got_joined _ _ (reach_from hr) i _ hi _ _ _ (List.mem_map_of_mem (f := O.fact x.party) hy)
  obtain ⟨z, hz⟩ : ∃ z, (O.proc x).joinedAt s = some z :=
    Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, hj, by simp⟩)
  have e := position_of_joined hL (Opening.joinedAt_mem hz)
  rw [Keep.joinedAt_proc] at hz
  rw [Both.Move.position, hz]
  exact e.symm
theorem base (hL : Lifts L) (hl : Lifting L) (hf : ∀ S : Scene L, S.Ok → ∀ k ≤ S.l.length, ∀ x ∈ (S.at' k).1.procs,
    ∀ s st run j pf, run ≠ 1 → .proofHeld s st run j pf ∈ x.mem ∨ .proved s st run j pf ∈ x.mem →
      fill S.p S.e s st j pf.hashes = pf.hashes) (h1 : ∀ S : Scene L, S.Ok → Opening.Single S.p S.D) (h : Z.Ok) : Z.Base := by
  have l := hl _ h.ok
  have c := cover h (fun x hx => (h.tabs.1 x hx).symm) (fun x hx => (h.tabs.2.1 x hx).symm)
  have real : ∀ k ≤ Z.n, (realAt Z.E Z.ω Z.a (Z.j k)).st = Z.S.N (Z.σ k) := fun k hk =>
    (congrArg Cfg.st (c _).1).symm.trans ((hL _ h.ok).1 _ Z.f k hk)
  have last : (realAt Z.E Z.ω Z.a Z.m).st = Z.S.N Z.S.last := real _ le_rfl
  have luck : (Z.E.c Z.ω).NoLuck (realAt Z.E Z.ω Z.a Z.m).st := (c _).2.1 (last ▸ h.luck)
  have := Keep.inj_of l.rel
  refine ⟨h, l, real, fun k hk => ?_, rel_all (fit h) (script_plain _ _) ⟨luck, fun j _ x hx => ?_⟩ h.linked,
    h1 _ h.ok, fun k hk x hx => placed_of (l.reach k hk) hx, capped _, hf _ h.ok⟩
  · rw [← real k hk, ← last]
    exact ⟨fit h, inside (fit h) _, inside (fit h) _, Coupling.below (j_le hk), luck, h.linked⟩
  · have k := script_prog (realH Z.E Z.ω) Z.f (Z.S.acts Z.n) .init j
    unfold Cfg.head realAt at hx
    rw [k] at hx
    cases e : (Z.S.acts Z.n).drop j with
    | nil => rw [e] at hx; cases hx
    | cons a l => rw [e] at hx; cases hx; exact id
end Gyre.Async.Hashed.Follow
