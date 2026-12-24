import Seed.Statement.SessionSigned
import Seed.Proof.SessionSignedTree
import Seed.Witness.SessionDigestRunKem
/-! # A log that carries posts with their signatures between honest processes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Session Seed.Session.Real

section General
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- The end of a program that draws nothing. -/
def ends (h : (x : Q) → σ → R x × σ) : Prog Q R α → σ → α × σ
  | .ret a, s => (a, s)
  | .draw q k, s => ends h (k q.support_nonempty.some) s
  | .ask x k, s => ends h (k (h x s).1) (h x s).2
/-- A program served by hd under H runs as under the joined host, on states that keep I. -/
theorem law_served (H : (y : Q') → τ → R' y × τ) (hd : (x : Q) → σ → Prog Q' R' (R x × σ)) (I : σ × τ → Prop)
    (h1 : ∀ x s t, Runs H (hd x s) t (ends H (hd x s) t))
    (h2 : ∀ x (u : Subtype I), I ((ends H (hd x u.1.1) u.1.2).1.2, (ends H (hd x u.1.1) u.1.2).2))
    (p : Prog Q R α) (u : Subtype I) :
    lawWith (fun y t => .pure (H y t)) (p.serve hd u.1.1) u.1.2 =
      (lawWith (fun x (u : Subtype I) => .pure ((ends H (hd x u.1.1) u.1.2).1.1, ⟨_, h2 x u⟩)) p u).map
        fun r => ((r.1, r.2.1.1), r.2.1.2) := by
  induction p generalizing u with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw q k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    have hb := lawWith_seq (h := fun y t => PMF.pure (H y t)) (hd x u.1.1) (fun r => (k r.1).serve hd r.2) u.1.2
    rw [h1, PMF.pure_bind] at hb
    show lawWith _ (hd x u.1.1 >>= fun r => (k r.1).serve hd r.2) u.1.2 = _
    rw [hb, lawWith, PMF.pure_bind]
    exact ih _ ⟨_, h2 x u⟩
end General

variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg : Type)
  {Ss SK O Rn : Type} (Sg : Type)
/-- The signed posts that the log has seen, the newest first. -/
abbrev Notes := List ((Pr × Ctx (S := S) (τ w Dg) × Body p (τ w Dg)) × Sg)

variable {w Dg Sg} (proc : F → Pr) (s₀ : Sg) (c₀ : Rn) (d : Notes w Dg Sg)
/-- The context of the last post of π. -/
def ctxAt (π : Pr) : Ctx (S := S) (τ w Dg) := ((d.find? (·.1.1 = π)).map (·.1.2.1)).getD (.sid (w.attempt π))
/-- The process of j posted b under c. -/
def Posted (j : F) (c : Ctx (S := S) (τ w Dg)) (b : Body p (τ w Dg)) : Prop :=
  w.point (proc j) = j ∧ (proc j, c, b) ∈ d.map (·.1)
def sigOf (j : F) (c : Ctx (S := S) (τ w Dg)) (b : Body p (τ w Dg)) : Sg :=
  ((d.find? (·.1 = (proc j, c, b))).map (·.2)).getD s₀
/-- The holder of the key under which j's process signs in the context c. -/
def holderAt (j : F) (c : Ctx (S := S) (τ w Dg)) : Pr ⊕ P :=
  if c matches .sid _ then .inr (p.party (w.attempt (proc j)) j) else .inl (proc j)
def picked (π : Pr) (x : Inbox p (τ w Dg)) : Inbox p (τ w Dg) :=
  fun j => (x j).filter fun y => Posted proc d j (ctxAt d π) y.1
def sigsOf (π : Pr) (x : Inbox p (τ w Dg)) (j : F) : Sg :=
  ((x j).map fun y => sigOf proc s₀ d j (ctxAt d π) y.1).getD s₀

variable [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg]
variable (Y Ss O) in
/-- The log hands on posts and roots with the signatures that it has seen. -/
def relay : (x : KCall w Dg) → Notes w Dg Sg → SAdversary w Dg Y Ss O Rn Sg (x.Reply Y × Notes w Dg Sg)
  | .game (.round π x), d => .ask (.round π (picked proc d π x) (sigsOf proc s₀ d π x) c₀) fun o =>
      .ret (o.1, (o.1.map fun a => ((π, a.1, a.2.1), o.2.getD s₀)).toList ++ d)
  | .game (.fix t), d => .ask (.kem (.game (.hash (.root t)))) fun o =>
      if p.T t.s ≤ #{j ∈ p.committee t.s | Posted proc d j (.sid t.s) (.show (o.getD t.run))} then
        .ask (.fix t fun j => sigOf proc s₀ d j (.sid t.s) (.show (o.getD t.run))) fun _ => .ret ((), d)
      else .ret ((), d)
  | .game (.hash a), d => .ask (.kem (.game (.hash a))) fun o => .ret (o.getD (choice ‹_›), d)
  | .game (.vote r v j h c), d => .ask (.kem (.game (.vote r v j h c))) fun o => .ret (Option.join o, d)
  | .game (.testSeed r u), d => .ask (.kem (.game (.testSeed r u))) fun o => .ret (Option.join o, d)
  | x, d => .ret (answerAt w false (choice inferInstance) {} x, d)

variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (sd : Pr ⊕ P → Ss)
  (w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (z : Draws w Dg Y)
/-- Nobody is corrupt, and the notes hold the log with true signatures. -/
structure Noted (σ : State w' Dg) (d : Notes w Dg Sg) : Prop where
  corrupt : σ.book.corrupt = ∅
  exposed : σ.book.exposed = ∅
  log : σ.log = d.map (·.1)
  signed : ∀ e ∈ d, e.2 = signWith sig sd
    (toSign (keysOf sig sd) e.1.1 (e.1.2.1, e.1.2.2, fun _ => none, fun _ => none)) c₀
  named : ∀ e ∈ d, (∀ ek v, e.1.2.2 = .join ek v → v = .inl e.1.1) ∧ ∀ s, e.1.2.1 = .sid s → s = w.attempt e.1.1
  ctx : ∀ π, ctxAt d π = (viewOf w' z σ π).2.1
  joins : ∀ π j x, (σ.mem π).joins j = some x → x.2 = .inl (proc j)

variable {proc s₀ c₀ d sig sd w' z} {σ : State w' Dg}
  (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c))
  (one : ∀ π, proc (w.point π) = π) (ha : w'.attempt = w.attempt) (hp : w'.point = w.point)
  (h : Noted proc c₀ sig sd w' z σ d)
include ok h in
/-- A noted post verifies under the key that signed it. -/
theorem Noted.verifies {j c b} (e : Posted proc d j c b) : OneName (keysOf sig sd) b ∧ Verifies sig (keysOf sig sd)
    (.inl (holderAt proc j c)) (msg (keysOf sig sd) j c b) (sigOf proc s₀ d j c b) := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨x, hx, e2⟩ := List.mem_map.1 e2
  refine ⟨fun ek v π eb => ?_, ?_⟩
  · have := (h.named x hx).1 ek (.inr v) (by rw [e2]; exact eb)
    cases this
  · unfold sigOf
    generalize e3 : List.find? _ d = o
    rcases o with _ | y
    · exact absurd (List.find?_eq_none.1 e3 x hx) (by simp [e2])
    · have e4 : y.1 = (proc j, c, b) := by simpa using List.find?_some e3
      have := h.signed y (List.mem_of_find?_eq_some e3)
      rw [Option.map_some, Option.getD_some, this, e4]
      simp only [toSign, e1]
      exact ok ..
include one ha hp h in
theorem Noted.signed_iff {s j b} : Signed σ s j b ↔ j ∈ p.committee s ∧ Posted proc d j (.sid s) b := by
  unfold Signed Posted
  rw [h.corrupt, h.log, ha, hp]
  refine and_congr_right fun _ => ⟨?_, fun ⟨a, e⟩ => .inr ⟨_, ?_, a, e⟩⟩
  · rintro (a | ⟨ρ, -, rfl, a⟩)
    · cases a
    · rw [one]; exact ⟨rfl, a⟩
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 e
    have := (h.named x hx).2 s (by rw [e])
    rw [e] at this
    exact this.symm
include ok one ha hp h in
/-- On the noted posts, those that verify are those that count. -/
theorem Noted.verified_eq {π x} (h1 : (σ.mem π).last ≠ none) (h2 : (σ.mem π).last ≠ some .show) (j : F) :
    verified sig (keysOf sig sd) (viewOf w' z σ π) (w'.attempt π) (picked proc d π x) (sigsOf proc s₀ d π x) j =
      (x j).filter fun y => Counts (w := w') (z.to w') σ π j y.1 := by
  unfold verified picked sigsOf
  rcases e : x j with _ | y
  · rfl
  have key : (Posted proc d j (ctxAt d π) y.1 ∧ OneName (keysOf sig sd) y.1 ∧
      ∃ a ∈ signer (viewOf w' z σ π) (w'.attempt π) j, Verifies sig (keysOf sig sd) a
        (msg (keysOf sig sd) j (viewOf w' z σ π).2.1 y.1) (sigOf proc s₀ d j (ctxAt d π) y.1)) ↔
      Counts (w := w') (z.to w') σ π j y.1 := by
    rw [← h.ctx]
    unfold Counts signer
    by_cases hl : (σ.mem π).last = some .join
    · have hc : ctxAt d π = .sid (w'.attempt π) := by rw [h.ctx, viewOf, context, hl]; rfl
      have hv : (viewOf w' z σ π).1 = true := decide_eq_true hl
      rw [if_pos hl, if_pos hv, h.signed_iff one ha hp, hc]
      refine ⟨fun ⟨a, _, b, hb, _⟩ => ⟨by by_contra n; simp [n] at hb, a⟩, fun ⟨n, a⟩ => ?_⟩
      obtain ⟨v1, v2⟩ := h.verifies (s₀ := s₀) ok a
      obtain ⟨u, hu, eu⟩ := List.mem_map.1 a.2
      have := (h.named u hu).2 (w'.attempt π) (by rw [eu])
      rw [eu] at this
      exact ⟨a, v1, _, by rw [if_pos n]; rfl, by rw [this] at v2 ⊢; exact v2⟩
    · have hv : ¬ (viewOf w' z σ π).1 = true := by simpa [viewOf] using hl
      have hc : holderAt proc j (ctxAt d π) = .inl (proc j) := by
        rw [h.ctx, viewOf, context]
        rcases e : (σ.mem π).last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | rfl | exact absurd e h1 | exact absurd e hl | exact absurd e h2
      rw [if_neg hl, if_neg hv, h.exposed, h.log, hp]
      constructor
      · rintro ⟨a, -, b, hb, -⟩
        obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.1 hb
        refine ⟨u, hu, fun ρ eρ => .inr ?_⟩
        obtain rfl : proc j = ρ := Sum.inl.inj ((h.joins π j u hu).symm.trans eρ)
        have a2 := a.2
        rw [h.ctx] at a2
        exact ⟨a.1, a2⟩
      · rintro ⟨u, hu, b⟩
        have eu := h.joins π j u hu
        have a : Posted proc d j (ctxAt d π) y.1 :=
          (b _ eu).elim (fun n => absurd n (notMem_empty _)) fun n => ⟨n.1, by rw [h.ctx]; exact n.2⟩
        obtain ⟨v1, v2⟩ := h.verifies (s₀ := s₀) ok a
        refine ⟨a, v1, _, ?_, hc ▸ v2⟩
        change Option.map _ ((σ.mem π).joins j) = _
        rw [show (σ.mem π).joins j = some u from hu, Option.map_some, eu]
        rfl
  by_cases a : Posted proc d j (ctxAt d π) y.1
  · simp only [Option.filter_some, a, decide_true, if_true, Option.map_some, Option.getD_some, ← key, true_and]
  · have : ¬ Counts (w := w') (z.to w') σ π j y.1 := fun b => a (key.2 b).1
    simp [Option.filter_some, a, this]
include ok one ha hp h in
theorem Noted.out_eq {π x} :
    sOut sig (keysOf sig sd) w' z σ π (picked proc d π x) (sigsOf proc s₀ d π x) = out (w := w') (z.to w') σ π x := by
  unfold sOut out
  by_cases h1 : (σ.mem π).last = none
  · simp only [Session.round, h1]
    rfl
  by_cases h2 : (σ.mem π).last = some .show
  · simp only [Session.round, h2]
  have e : (fun j => (verified sig (keysOf sig sd) (viewOf w' z σ π) (w'.attempt π) (picked proc d π x)
      (sigsOf proc s₀ d π x) j).filter fun y => Parses (w := w') (z.to w') (w'.attempt π) y.1) = fun j =>
      (x j).filter fun y => Counts (w := w') (z.to w') σ π j y.1 ∧ Parses (w := w') (z.to w') (w'.attempt π) y.1 := by
    funext j
    rw [h.verified_eq ok one ha hp h1 h2, Option.filter_filter]
    simp only [Bool.decide_and]
  dsimp only
  rw [e]
  refine if_congr Iff.rfl (congrArg (fun J => Session.round _ (env (w := w') (z.to w') π J) _ _)
    (if_congr Iff.rfl (funext fun j => ?_) rfl)) rfl
  unfold joinList
  beta_reduce
  rcases (x j).filter _ with _ | ⟨b, a⟩
  · rfl
  · cases b <;> rfl
include h in
/-- A round keeps the notes true. -/
theorem Noted.round {π x m y n r} (ha : w'.attempt = w.attempt)
    (e : sOut sig (keysOf sig sd) w' z σ π (picked proc d π x) (sigsOf proc s₀ d π x) = some (m, y)) :
    Noted proc c₀ sig sd w' z
      { σ with mem := Function.update σ.mem π m, log := (π, y.1, y.2.1) :: σ.log, named := n, record := r }
      (((π, y.1, y.2.1), signWith sig sd (toSign (keysOf sig sd) π y) c₀) :: d) := by
  have t := round_tells (Option.ite_none_right_eq_some.1 e).2
  refine ⟨h.corrupt, h.exposed, by rw [h.log]; rfl, fun u hu => ?_, fun u hu => ?_, fun ρ => ?_, fun ρ j u hu => ?_⟩
  · rcases List.mem_cons.1 hu with rfl | hu
    · rfl
    · exact h.signed u hu
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨t.key, fun s a => (t.sid s a).trans (congrFun ha π)⟩
    · exact h.named u hu
  · by_cases a : π = ρ
    · subst a
      simp only [ctxAt, viewOf, List.find?_cons, decide_true, Function.update_self, Option.map_some, Option.getD_some]
      exact t.ctx.trans (context_env rfl)
    · have := h.ctx ρ
      simp only [ctxAt, viewOf, List.find?_cons, a, decide_false, Function.update_of_ne (Ne.symm a)] at this ⊢
      exact this
  · by_cases a : ρ = π
    · subst a
      have hu : m.joins j = some u := by simpa only [Function.update_self] using hu
      rcases ite_eq_or_eq _ _ _ |>.imp t.joins.trans t.joins.trans with tj | tj <;> rw [tj] at hu
      · unfold listIn at hu
        split at hu
        · rename_i ek v _ hx
          obtain ⟨-, hu⟩ := Option.ite_none_right_eq_some.1 hu
          cases hu
          have h1 := (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1
            (Option.filter_eq_some_iff.1 hx).1).1).2
          obtain ⟨u, hu, eu⟩ := List.mem_map.1 (of_decide_eq_true h1).2
          have := (h.named u hu).1 ek v (by rw [eu])
          rwa [eu] at this
        · cases hu
      · exact h.joins _ j u hu
    · exact h.joins ρ j u (by simpa only [Function.update_of_ne a] using hu)
include h in
/-- So does a step that leaves members, log and the sets of corrupt parties and exposed processes alone. -/
theorem Noted.same {σ' : State w' Dg} (h1 : σ'.book.corrupt = σ.book.corrupt) (h2 : σ'.book.exposed = σ.book.exposed)
    (h3 : σ'.log = σ.log) (h4 : σ'.mem = σ.mem) : Noted proc c₀ sig sd w' z σ' d :=
  ⟨h1.trans h.corrupt, h2.trans h.exposed, h3.trans h.log, h.signed, h.named, fun π => by
    rw [h.ctx, viewOf, viewOf, h4], h4 ▸ h.joins⟩
end Seed.Witness.Session
