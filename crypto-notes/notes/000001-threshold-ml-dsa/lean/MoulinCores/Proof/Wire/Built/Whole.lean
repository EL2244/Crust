import MoulinCores.Proof.Wire.Built.Call
import MoulinCores.Proof.Wire.Built.Calls
import MoulinCores.Proof.Wire.Built.Second

/-! # Built messages of the first kind: the whole game -/
noncomputable section
namespace MoulinCores.Wire.First.Built
open Common Common.KeyOnly Finset Function Classical Mid.Lift Ends
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (key : Key)
attribute [-instance] instDecidableEqSum

def hostR (x : Bytes ⊕ Move R) (u : Memo R × State R) : Code R (Two (fun _ => Out) Move.Reply x × Memo R × State R) :=
  served panel C C' N key (relayHost x u.1) u.2
def touchedL (x : Bytes ⊕ Move R) (u : Left R) := touch x u.1.desk.book >>= fun _ => hostL panel C C' N key x u
def touchedR (x : Bytes ⊕ Move R) (u : Memo R × State R) := touch x u.2.desk.book >>= fun _ => hostR panel C C' N key x u

variable {panel C C' N key}
theorem sim (ok : p.Ok) (hC : #C ≤ p.f) (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) :
    Sim (Rel panel C C' N key) (Common.under (ro (ν₀ R)) (touchedL panel C C' N key)) (Common.under (ro (ν₀ R)) (touchedR panel C C' N key)) := by
  rintro x ⟨_, U⟩ ⟨⟨M, s⟩, T⟩ h
  obtain rfl := h.1
  refine Coupled.map ?_
  show Coupled (Step panel C C' N key) 1 0 (law _ U) (law _ T)
  have tb : Tabs U T := h.2.1
  have plain {z : Z₀ R} (hz : Plain z) {γ : Type} (f : V₀ R z → γ) : Coupled (Step panel C C' N key) 1 0
      (law ((fun v => (f v, left s M)) <$> call z) U) (law ((fun v => (f v, M, s)) <$> call z) T) := by
    rw [law_map, law_map]
    refine Coupled.map (((calm_call hz).run tb).mono ?_ le_rfl le_rfl)
    rintro ⟨v, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k⟩
    exact ⟨rfl, h.keep k⟩
  rcases x with z | z | ⟨x, named, pool, reply⟩ | ⟨j, y, named⟩ | ⟨a, j, e⟩
  · exact plain (z := .inl z) trivial id
  · exact plain (z := .inr (.hash z)) trivial id
  · have go (x' : Call p) (n : ∀ n i j, x' ≠ .act n (.release i j)) := step_call ok hC hs h named pool reply x' fun a i j _ _ e => (n a i j e).elim
    cases x with
    | act n x =>
      cases x with
      | tell i j ψ D => exact go (.act n (.tell i j (ψ + M.terms (n, i)) D)) nofun
      | release i j =>
        simp only [touchedL, touchedR, touch, show (left s M).1.desk.book = s.desk.book from rfl]
        rcases e : s.desk.book.phase j (n, i) with _ | ⟨ph, v⟩
        · exact step_call ok hC hs h named pool reply (.act n (.release i j)) fun _ _ _ _ _ a b => by cases a; rw [e] at b; cases b
        · simp only [Option.elim_some, LawfulMonad.bind_assoc, pure_bind]
          simp only [law_seq]
          refine coupled_seq (step_hidden tb _) ?_
          rintro ⟨z, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k, has⟩
          exact step_call ok hC hs (h.keep k) named pool reply (.act n (.release i j)) fun _ _ _ _ _ a b => by
            cases a; rw [e] at b; cases b; exact ⟨z, has⟩
      | _ => exact go (.act n _) nofun
    | _ => exact go _ nofun
  · cases y with
    | nonce ν => exact step_nonce h j ν named
    | pool n =>
      simp only [touchedL, touchedR, touch, LawfulMonad.bind_assoc, pure_bind]
      simp only [law_seq]
      refine coupled_seq (step_pool tb n) ?_
      rintro ⟨_, U₁⟩ ⟨o, T₁⟩ ⟨rfl, k₁, e₁⟩
      refine coupled_seq (step_hidden k₁.tabs _) ?_
      rintro ⟨z, U₂⟩ ⟨_, T₂⟩ ⟨rfl, k₂, has⟩
      exact step_lot (y := .pool n) hs (h.keep (k₁.trans k₂)) trivial named (k₂.grows _ _ e₁) has (k₂.grows _ _ e₁) has
    | kit κ =>
      simp only [touchedL, touchedR, touch, LawfulMonad.bind_assoc, pure_bind]
      simp only [law_seq]
      refine coupled_seq (step_pool tb κ.1) ?_
      rintro ⟨_, U₁⟩ ⟨o, T₁⟩ ⟨rfl, k₁, e₁⟩
      refine coupled_seq (step_kit k₁.tabs κ) ?_
      rintro ⟨_, U₂⟩ ⟨t, T₂⟩ ⟨rfl, k₂, e₂⟩
      refine coupled_seq (step_hidden k₂.tabs _) ?_
      rintro ⟨z, U₃⟩ ⟨_, T₃⟩ ⟨rfl, k₃, a₃⟩
      refine coupled_seq (step_hidden k₃.tabs _) ?_
      rintro ⟨z', U₄⟩ ⟨_, T₄⟩ ⟨rfl, k₄, a₄⟩
      exact step_lot (y := .kit κ) hs (h.keep (((k₁.trans k₂).trans k₃).trans k₄)) trivial named (((k₂.trans k₃).trans k₄).grows _ _ e₁) a₄
        ((k₃.trans k₄).grows _ _ e₂) (a₃.grow k₄.grows)
  · exact step_answer h a j e

theorem pr_aside (c : Code R Prop) : Pr (aside Table.law c) = (mean (lazy (ν₀ R) c fun _ => none) ind).toReal := by
  have n : (World.romWith (Table.law (R := R))).env = Env.random (ν₀ R) := congrArg Env.random (funext fun c => by cases c <;> rfl)
  refine ((World.rom_pr _).symm.trans (Ladder.pr_aside _ _).symm).trans ?_
  refine (congrArg (fun E : Env (Z₀ R) (V₀ R) => E.Pr c) n).trans ?_
  rw [Env.pr_eq_mean, Blur.lazy_ro, mean_map]
  exact congrArg _ (mean_pure _ _)
theorem aside_sample (l : PMF α) (f : α → Code R β) : aside Table.law (sample l >>= f) = sample l >>= fun a => aside Table.law (f a) := by
  simp only [aside, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
theorem calm_hashes (c : P α) : Calm (c.via (hashWith (R := R))) := by
  induction c with
  | ret => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem translate_eq' (A : Player R α) : translate A = Prod.fst <$> A.serve relayHost {} := by
  rw [translate]
  refine congrArg (fun g => Prod.fst <$> Prog.serve g A ({} : Memo R)) (funext₂ ?_)
  rintro (z | z) M <;> rfl
theorem game_eq' (A : Player R (Bytes × Sig)) : game panel C C' N A = aside Table.law (sample (ideal Stock.key) >>= fun key =>
    A.serve (hostL panel C C' N key) ({}, 0) >>= fun r => (Ends.won key r.1 r.2.1.desk.book).via hashWith) := by
  simp only [aside_sample, aside_then]
  rw [game]
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g A _)) (funext₂ ?_)) (funext fun r => ?_))
  · rintro (x | x) s <;> rfl
  · rw [Ends.won, ← bind_pure_comp]
theorem model_eq (A : Player R (Bytes × Sig)) : First.game panel C C' N (translate A) = aside Table.law (sample (ideal Stock.key) >>= fun key =>
    A.serve (hostR panel C C' N key) ({}, {}) >>= fun r => (Ends.won key r.1 r.2.2.desk.book).via hashWith) := by
  simp only [aside_sample, aside_then]
  rw [game_eq, translate_eq']
  refine congrArg _ (funext fun key => ?_)
  rw [serve_map, serve_serve_pair]
  simp only [aside, serve_map, Functor.map_map, bind_map_left]
  rfl

theorem translates : Translates := fun p R panel C C' N A ε ok hR hC => by
  rw [game_eq', model_eq, pr_aside, pr_aside]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  show mean (PMF.bind _ _) _ ≤ mean (PMF.bind _ _) _
  rw [mean_bind, mean_bind]
  refine mean_mono _ fun key _ => ?_
  have a := Blur.serve (ν := ν₀ R) (k := touchedL panel C C' N key) (fun x s => Blur.drop _ _) A ({}, 0) _
    (fun r => (Ends.won key r.1 r.2.1.desk.book).via hashWith) fun _ => none
  have b := Blur.serve (ν := ν₀ R) (k := touchedR panel C C' N key) (fun x s => Blur.drop _ _) A ({}, {}) _
    (fun r => (Ends.won key r.1 r.2.2.desk.book).via hashWith) fun _ => none
  refine ((congrArg (mean · ind) a).symm.trans_le ?_).trans_eq (congrArg (mean · ind) b)
  have first : Rel panel C C' N key ((({}, 0) : Left R), fun _ => none) ((({}, {}) : Memo R × State R), fun _ => none) :=
    ⟨rfl, ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, ⟨Held.first ok hC, nofun, nofun, rfl, fun _ _ => by simp, nofun, fun _ _ e => (e rfl).elim, nofun⟩,
      fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, nofun⟩⟩
  have c := (sim (key := key) ok hC hR.slots).run A first
  simp only [Blur.lazy_seq, mean_bind, mean_lawWith_serve]
  have := c (fun r => mean (lazy (ν₀ R) ((Ends.won key r.1 r.2.1.1.desk.book).via hashWith) r.2.2) ind)
    (fun r => mean (lazy (ν₀ R) ((Ends.won key r.1 r.2.1.2.desk.book).via hashWith) r.2.2) ind) (fun _ => mean_le_one _ ind_le_one) ?_
  · simpa using this
  rintro ⟨x, l, U⟩ ⟨_, ⟨M, s⟩, T⟩ ⟨e₀, e₁, tb, -⟩
  dsimp only at e₀ e₁ tb ⊢
  subst e₀ e₁
  have := (calm_hashes (Ends.won key x s.desk.book)).run tb (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ e => by rw [e.1]
  rw [one_mul, add_zero] at this
  simp only [Blur.lazy_ro, mean_map]
  exact this
theorem unforgeable (h₁ : MoulinCores.Unforgeable) (h₂ : MoulinCores.InNumbers) : Unforgeable := unforgeable_of translates h₁ h₂

end MoulinCores.Wire.First.Built
