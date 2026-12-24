import Ogive.Proof.Three.RealRelease
import Common.Tools.Ring
/-! # Deal, pools and calls of oracles on both sides, and code that draws nothing -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Finset Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type} {g : Table Γ} {a : Rho × Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {σ : State Γ}

theorem vector_allOf (A : Mat) (r : Γ.Party → Pair) (x : Pair) : vector A (allOf r (some x)) = Common.image A x + Common.image A ((model Γ).rest r) := by
  rw [← image_add, vector]; congr 1
  show ∑ v, update r Γ.u x v = x + ∑ v, update r Γ.u 0 v
  rw [sum_update_of_mem (mem_univ _), sum_update_of_mem (mem_univ _), zero_add]
theorem good_deal (h : Rel g a x₀ β e σ) (rest) : Good g a x₀ (eval (ora g) (Three.answer a x₀ (.deal rest) σ))
    (onHost (vaultOn a x₀ g) (Clerk.answer (.deal rest) (stripS σ)) (β, e)) := by
  simp only [Three.answer, Clerk.answer, eval_pure, show (stripS σ).dealt = σ.dealt from rfl]
  rcases h.key with ⟨n, n', d⟩ | ⟨r, -, -, -, d⟩
  swap
  · simp only [d, if_true]; exact .inr (.inr ⟨rfl, rfl, h⟩)
  simp only [d, Bool.false_eq_true, if_false, on_map, on_ask, vault_fine _ _ _ _ _ _ h.fine, step, eval_pure]
  cases x₀ with
  | none => exact .inl ⟨rfl, rfl⟩
  | some x =>
  by_cases c : Checked (update rest Γ.u x)
  swap
  · exact .inl ⟨rfl, by simp only [Option.map_some, Option.filter_some, c, decide_false]; rfl⟩
  have k : (Option.map (update rest Γ.u) (some x)).filter (Checked ·) = some (allOf rest (some x)) := by
    simp only [Option.map_some, Option.filter_some, c, decide_true]; rfl
  refine .inr (.inr ⟨rfl, by simp only [stripS, k]; rfl, h.fine, .inr ⟨rest, by rw [vector_allOf]; rfl, k, c, rfl⟩, h.making, fun _ _ => by rw [k]; rfl, h.log, h.same,
    h.seated, h.empty, fun j => (h.kept j).agree rfl rfl rfl fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
theorem rel_pool (h : Rel g a x₀ β e σ) (k : σ.key.isSome) (pid) (m : Making Γ) (new : m.tossed = none) :
    Rel g a x₀ β e { σ with making := update σ.making pid (σ.making pid <|> some m) } := by
  refine ⟨h.fine, h.key, fun p => (h.making p).trans ?_, fun _ _ => k, h.log, h.same, h.seated, h.empty, h.kept⟩
  dsimp only
  by_cases c : p = pid
  · subst c; rw [upd_self]; cases σ.making p; exacts [by simp [new], rfl]
  · rw [upd_ne c]
theorem good_toss (h : Rel g a x₀ β e σ) {pid P} (named) (hP : σ.making pid = some P) (new : P.tossed = none) :
    Rel g a x₀ { β with pools := update β.pools pid (some ⟨P.S, 0, g (.toss pid), P.J, 0, 0, 0, named⟩), base := update β.base pid β.tosses, tosses := β.tosses + P.J }
      e (tossed σ pid P named (g (.toss pid))) := by
  have none' : β.pools pid = none := by rw [h.making, hP, Option.bind_some, new]; rfl
  have old {p} (x : (β.pools p).isSome) : p ≠ pid := fun c => by rw [c, none'] at x; cases x
  have seat {j p Q} (x : β.seat j p = some Q) : p ≠ pid := old (by cases y : β.pools p; exacts [by simp [Books.seat, y] at x, rfl])
  refine ⟨h.fine, by simpa only [tossed] using h.key, fun p => ?_, fun p _ => by simpa only [tossed] using h.keyed pid (by rw [hP]; rfl),
    by simpa only [tossed] using h.log, h.same, fun y l x => ?_, h.empty, fun j => ?_⟩
  · simp only [tossed]
    by_cases c : p = pid
    · subst c; rw [upd_self, upd_self]; rfl
    · rw [upd_ne c, upd_ne c]; exact h.making p
  · dsimp only; rw [upd_ne (old (h.seated y l x))]; exact h.seated y l x
  have k := h.kept j
  refine ⟨fun p Q x => ?_, k.committed, k.opened, fun d l x => ⟨(k.lists d l x).1, ?_⟩⟩
  · obtain ⟨y, J, z⟩ := k.pools p Q x
    exact ⟨y, J, by simp only [Books.seat]; rw [upd_ne (seat z)]; exact z⟩
  · obtain ⟨⟨m, y⟩, st⟩ := k.lists d l x
    generalize l.more.phase = ph at st ⊢
    cases ph with
    | listed | scored => simpa only [Step] using st
    | released s c =>
      obtain ⟨c, lb, real, z⟩ := st
      refine ⟨c, lb, fun L Q w => real L Q ?_, z⟩
      simp only [Books.at, Books.seat, y, Option.bind_eq_bind, Option.bind_some] at w ⊢
      rwa [upd_ne (old (h.seated _ _ y))] at w
theorem good_keep (h : Rel g a x₀ β e σ) (i pid) : Good g a x₀ (eval (ora g) (Three.answer a x₀ (.keep i pid) σ))
    (onHost (vaultOn a x₀ g) (Clerk.answer (.keep i pid) (stripS σ)) (β, e)) := by
  simp only [Three.answer, Clerk.answer, eval_pure, on_pure, show (stripS σ).making = σ.making from rfl]
  have same : Good g a x₀ ((), σ) (((), stripS σ), β, e) := .inr (.inr ⟨rfl, rfl, h⟩)
  rcases m : σ.making pid with _ | ⟨S, J, J', _ | ⟨toss, named⟩⟩
  · exact same
  · exact same
  dsimp only
  by_cases c : i ≠ Γ.u ∧ ∃ p, S p = i
  swap
  · rw [dif_neg c, dif_neg c]; exact same
  rw [dif_pos c, dif_pos c]
  refine .inr (.inr ⟨rfl, ?_, h.quiet ?_⟩)
  · rw [show (stripS σ).keepers i = strip (σ.keepers i) from rfl, ← strip_keep]; exact (strip_at σ i _ σ.log).symm
  have k := h.kept i
  unfold Keeper.keep
  split_ifs
  · exact k
  refine ⟨fun p Q x => ?_, k.committed, k.opened, k.lists⟩
  dsimp only at x
  by_cases y : p = pid
  · rw [y, upd_self] at x; cases x
    exact ⟨c.2.choose_spec, J, by rw [y, Books.seat, h.making, m]; simp only [Option.bind_some, Option.map_some, bare, dif_pos c.2]⟩
  · rw [upd_ne y] at x; exact k.pools p Q x
theorem good_ora (h : Rel g a x₀ β e σ) (z : Ora .three Γ) : ∃ l, vaultOn a x₀ g (.ora z) (β, e) = (eval (ora g) z.answer, { β with asked := l }, e) ∧
    Rel g a x₀ { β with asked := l } e σ := by
  refine ⟨Front.reads z (eval (ora g) z.answer) ++ β.asked, by simp only [vault_fine _ _ _ _ _ _ h.fine, step, eval_map, eval_open'], h.fine, h.key, h.making, h.keyed, h.log, h.same, h.seated, h.empty,
    fun j => (h.kept j).agree rfl rfl rfl fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
/-- With no key, no party has a list. -/
theorem good_keyless (h : Rel g a x₀ β e σ) (n : σ.key = none) (i d) : Good (α := Option α) g a x₀ (none, σ)
    ((none, { stripS σ with keepers := update (stripS σ).keepers i ((strip (σ.keepers i)).setList d none) }), β, e) ∧ (strip (σ.keepers i)).lists d = none := by
  have : (σ.keepers i).lists d = none := by
    cases x : (σ.keepers i).lists d with
    | none => rfl
    | some l =>
      obtain ⟨m, y⟩ := ((h.kept i).lists d l x).1
      have s := h.seated _ _ y
      have := h.keyed l.pid (by cases z : σ.making l.pid; exacts [by simp [h.making, z] at s, rfl])
      rw [n] at this; cases this
  have l : (strip (σ.keepers i)).lists d = none := by simp only [strip, this]; rfl
  refine ⟨.inr (.inr ⟨rfl, ?_, h⟩), l⟩
  rw [Keeper.setList, ← l, update_eq_self, show ({ strip (σ.keepers i) with lists := (strip (σ.keepers i)).lists } : Clerk.Desk Γ) = (stripS σ).keepers i from rfl, update_eq_self]

/-! ## No draws -/
section
variable (A : Mat) (t s) (i : Γ.Party) (k : Keeper Γ) (d₁ : Hash)
theorem nd {p : Three.Code Γ α} (h : Only (fun _ => True) p) : NoDraw p := h.noDraw
theorem noDraw_claim (pid P d st told c n) : NoDraw (claim (Γ := Γ) pid P d st told c n).run :=
  noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_up (nd (only_pieces (kt _)))) fun _ => noDraw_up (noDraw_H _)
theorem noDraw_score (r) : NoDraw (Three.score A t s k d₁ r) := by
  refine noDraw_orElse (noDraw_optionBind trivial fun l => noDraw_optionBind trivial fun P => noDraw_optionBind ?_ fun _ => noDraw_optionBind trivial fun _ => noDraw_up (nd ?_))
  · cases r <;> simp only [enter]
    · split
      exacts [noDraw_optionBind (noDraw_up (nd (only_own fun _ _ => only_halves fun _ => tr rfl ..))) fun _ => noDraw_optionBind trivial fun _ =>
        noDraw_optionBind (noDraw_up (noDraw_H _)) fun _ => trivial, trivial]
    · split; exacts [noDraw_optionBind (noDraw_claim ..) fun _ => trivial, trivial]
    · trivial
  · exact only_bind (only_H trivial) fun _ => only_bind (only_picks (fun _ => trivial) fun _ => trivial) fun _ => only_bind (only_H trivial) fun _ =>
      only_bind (only_own fun _ _ => only_staged fun _ _ _ => only_bind (only_mask fun _ => trivial) fun _ => only_bind (only_count (tr rfl ..) (tr rfl ..)) fun _ => trivial)
      fun _ => only_bind (only_own fun _ _ => only_stream (tr rfl ..)) fun _ => only_bind (only_veils fun _ _ => tr rfl ..) fun _ =>
        only_bind (only_veils fun _ _ => tr rfl ..) fun _ => only_bind (only_pieces (kt _)) fun _ => trivial
theorem noDraw_release (n told) : NoDraw (Three.release A s i k d₁ n told) := by
  refine noDraw_orElse (noDraw_optionBind trivial fun l => noDraw_optionBind trivial fun P => ?_)
  split
  · exact noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_claim ..) fun _ => noDraw_up (nd <|
      only_bind (only_H trivial) fun _ => only_bind (only_H trivial) fun _ => only_bind (only_sealOf fun _ => trivial) fun _ =>
      only_bind (only_own fun _ _ => only_map _ (only_nonce (tr rfl ..))) fun _ => only_bind (only_F trivial) fun _ => only_bind (only_H trivial) fun _ =>
      only_bind (only_H trivial) fun _ => only_bind (only_covered (fun _ => trivial) fun _ => tr rfl ..) fun _ => trivial)
  · trivial
end
/-- The move draws: pid, or the second toss. -/
def Draws : Move Γ → Prop | .pool .. | .toss .. => True | _ => False
theorem noDraw_move (m : Move Γ) (h : ¬ Draws m) : NoDraw (Three.answer a x₀ m σ) := by
  cases m with
  | pool | toss => exact absurd trivial h
  | deal | keep | reclaim => trivial
  | commit => exact noDraw_map _ (noDraw_commit ..)
  | «open» => exact noDraw_map _ (noDraw_open ..)
  | take => exact noDraw_map _ (noDraw_takeBlock ..)
  | list => exact noDraw_orElse (noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_optionBind (noDraw_list ..) fun _ =>
      noDraw_optionBind (noDraw_up (nd (only_own fun _ _ => only_halfOf (tr rfl ..)))) fun _ => trivial) fun _ => trivial)
  | score => exact noDraw_elim trivial fun _ => noDraw_map _ (noDraw_score ..)
  | release => exact noDraw_elim trivial fun _ => noDraw_map _ (noDraw_release ..)
theorem noDraw_clerk (m : Move Γ) (h : ∀ S J J', m ≠ .pool S J J') (s : Clerk.State Γ) : NoDraw (Clerk.answer m s) := by
  have ask (x : Op Γ) : NoDraw (Clerk.ask x) := noDraw_call x
  cases m with
  | pool => exact absurd rfl (h _ _ _)
  | keep => trivial
  | deal => exact noDraw_ite trivial (noDraw_map _ (ask _))
  | toss => exact noDraw_elim trivial fun _ => noDraw_map _ (ask _)
  | commit => exact noDraw_map _ (noDraw_elim trivial fun _ => noDraw_map _ (ask _))
  | «open» => exact noDraw_map _ (noDraw_orElse (noDraw_optionBind trivial fun _ => noDraw_optionBind (ask _) fun _ => trivial))
  | take =>
    refine noDraw_map _ (noDraw_orElse (noDraw_optionBind trivial fun _ => ?_))
    split; exacts [noDraw_optionBind trivial fun _ => noDraw_optionBind (ask _) fun _ => trivial, trivial]
  | list => exact noDraw_map _ (noDraw_orElse (noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ =>
      noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_lift (ask _)) fun _ => noDraw_optionBind trivial fun _ =>
      noDraw_optionBind (noDraw_lift (ask _)) fun _ => trivial))
  | score =>
    refine noDraw_map _ (noDraw_orElse (noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind ?_ fun _ =>
      noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_lift (ask _)) fun _ => trivial))
    split
    exacts [noDraw_optionBind (noDraw_lift (ask _)) fun _ => noDraw_optionBind trivial fun _ => trivial, noDraw_optionBind trivial fun _ => trivial, trivial]
  | release =>
    refine noDraw_map _ (noDraw_orElse (noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => ?_))
    split; exacts [noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_lift (ask _)) fun _ => trivial, trivial]
  | reclaim => refine noDraw_map _ ?_; simp only [Clerk.reclaim]; split; exacts [noDraw_map _ (ask _), trivial]
end Ogive.Three.Proof.RealStep
