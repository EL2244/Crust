import Pingo.Game.Honest.Witness
import Pingo.Game.Honest.World

/-! # Pingo, an honest run: a run whose private draws are chosen

`Opts p P` says that some values of the draws of `p`, each in its support, lead to a result with `P`, whatever the calls return. If the
draws of an attempt can keep a property of its secrets, then each value of the set-up begins a run whose secrets all have it. -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold

section Opts
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
def Opts (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw μ k => ∃ b ∈ μ.support, Opts P (k b)
  | .ask _ k => ∀ r, Opts P (k r)
namespace Opts
variable {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
theorem all (p : Prog Q R α) : Opts (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw μ k ih => exact let ⟨b, hb⟩ := μ.support_nonempty; ⟨b, hb, ih b⟩
  | ask _ _ ih => exact ih
theorem bind {f : α → Prog Q R β} (h : Opts P p) (hf : ∀ a, P a → Opts P' (f a)) : Opts P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw μ k ih => exact let ⟨b, hb, h⟩ := h; ⟨b, hb, ih b h⟩
  | ask _ _ ih => exact fun r => ih r (h r)
theorem seq {f : α → Prog Q R β} (hf : ∀ a, Opts P' (f a)) : Opts P' (p >>= f) := (all p).bind fun a _ => hf a
theorem map {f : α → β} (h : Opts P p) (hf : ∀ a, P a → P' (f a)) : Opts P' (f <$> p) := by
  rw [← bind_pure_comp]; exact h.bind hf
theorem maps {f : α → β} (hf : ∀ a, P' (f a)) : Opts P' (f <$> p) := (all p).map fun a _ => hf a
theorem sample {μ : PMF α} {f : α → Prog Q R β} {a} (ha : a ∈ μ.support) (h : Opts P' (f a)) : Opts P' (sample μ >>= f) := ⟨a, ha, h⟩
theorem serve {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, I s → Opts (I ·.2) (h x s)) (hp : Opts P p) {s}
    (e : I s) : Opts (fun r => P r.1 ∧ I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨hp, e⟩
  | draw μ k ih => exact let ⟨b, hb, hp⟩ := hp; ⟨b, hb, ih b hp e⟩
  | ask x k ih => exact (hh x s e).bind fun r e => ih r.1 (hp _) e
theorem fixed (g : (x : Q) → R x) (hp : Opts P p) : ∃ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact ⟨a, (PMF.mem_support_pure_iff ..).2 rfl, hp⟩
  | draw μ k ih =>
    obtain ⟨b, hb, hp⟩ := hp; obtain ⟨a, m, e⟩ := ih b hp
    exact ⟨a, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩, e⟩
  | ask x k ih => exact ih _ (hp _)
theorem obey {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α} (i) (hp : Opts P p) :
    Opts (∀ a ∈ ·, P a) (Rounds.obey i p) := by
  induction p with
  | ret a => rintro _ ⟨⟩; exact hp
  | draw μ k ih => exact let ⟨b, hb, hp⟩ := hp; ⟨b, hb, ih b hp⟩
  | ask x k ih =>
    cases x with
    | inl x => exact fun r => ih r (hp r)
    | inr x => rw [Rounds.obey]; rintro (_ | r); exacts [nofun, ih r (hp r)]
theorem play {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {C} {A : Adversary S α} {g : (x : O) → RO x} {y}
    (hy : Can (fix g) S.setup () y ()) {P} (h : ∀ st, (∀ i, ∀ s ∈ st i, s = y.2.1 i) →
      Opts P ((A (y.1, st)).serve M.answer ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩)) :
    ∃ r ∈ (Common.fixed g (M.play C A)).support, P r := by
  obtain ⟨r, m, p⟩ := (h (fun i => if i ∈ C then some (y.2.1 i) else none) fun i s m => by
    split_ifs at m; exacts [(Option.some.inj m).symm, nomatch m]).fixed g
  exact ⟨r, mem_fixed.2 (can_bind.2 ⟨y, (), hy, mem_fixed.1 m⟩), p⟩
end Opts
end Opts

variable {Γ : Family} {A : Mat} {K : Part → Prop} {G : Secret Γ → Prop}
variable (A K G) in
/-- Under the matrix `A` and on parts with `K`, some value of each draw keeps the property `G` of the secrets. -/
structure Steers : Prop where
  fix : ∃ a ∈ Γ.draws.fix.support, ∀ salt, G { leaf := a.1, salt, held := a.2 }
  commit : ∀ x w a, K x → G a → ∃ y ∈ (Γ.draws.commit A x w a.leaf a.held).support, G { a with nonce := y.1, held := y.2 }
  score : ∀ x c a, G a → ∃ n ∈ (Γ.draws.score x c a.held).support, G { a with held := n.2, score := n.1 }
variable (G) in
def Vault.All (v : Vault Γ) : Prop := ∀ b k, ∀ a ∈ v.att b k, G a
theorem Vault.All.put {v : Vault Γ} (h : Vault.All G v) (b k) {a} (e : G a) : Vault.All G (v.put b k a) := fun b' k' a' m => by
  simp only [Vault.put, update_apply] at m
  split_ifs at m with p
  · rw [update_apply] at m
    split_ifs at m
    exacts [Option.some.inj m ▸ e, h _ _ _ m]
  · exact h _ _ _ m
set_option maxRecDepth 8192 in
theorem Steers.vault (h : Steers A K G) {part} (hK : ∀ T, K (part T)) (L j) (x) (v : Vault Γ) (e : Vault.All G v) :
    Opts (Vault.All G ·.2) (Vault.serve A part L j x v) := by
  rcases x with z | x
  · rw [Vault.serve]; exact .maps fun _ => e
  rw [Vault.serve]
  cases x with
  | leaf pid b k =>
    refine h.fix.elim fun a m => ?_
    rw [Vault.answer]
    refine .seq fun _ => .sample m.1 (.seq fun salt => .maps fun _ => ?_)
    exact e.put _ _ (m.2 salt)
  | cells pid b k w =>
    rw [Vault.answer]
    rcases q : v.att b k with _ | a
    · exact show Vault.All G v from e
    obtain ⟨y, m, p⟩ := h.commit _ w a (hK (L.team b)) (e _ _ _ q)
    exact .sample m (.seq fun _ => e.put _ _ p)
  | score pid b k c =>
    rw [Vault.answer]
    rcases q : v.att b k with _ | a
    · exact e
    obtain ⟨y, m, p⟩ := h.score (part (L.team b)) c a (e _ _ _ q)
    exact .sample m (.seq fun _ => e.put _ _ p)
  | commit pid b =>
    rw [Vault.answer]
    refine .seq fun sd => .maps fun _ => ?_
    exact fun b k => e b k
  | answer =>
    rw [Vault.answer]
    split_ifs
    · refine .seq fun _ => .seq fun _ => .seq fun _ => .seq fun _ => .seq fun _ => .maps fun _ => e
    · refine .seq fun _ => .seq fun _ => .seq fun _ => .seq fun _ => .maps fun _ => e
    · refine .seq fun _ => .seq fun _ => .maps fun _ => e
  | _ => rw [Vault.answer]; exact .maps fun _ => e
variable (G) in
/-- The state has the store of `q`, and its secrets meet `G`. -/
def State.All (q s : State Γ) : Prop := s.pub = q.pub ∧ s.part = q.part ∧ ∀ n, Vault.All G (s.vault n)
theorem Steers.step (h : Steers A K G) {q s : State Γ} (hA : q.pub.key.1.2 = A) (hK : ∀ T, K (q.part T)) (i n x) (e : State.All G q s) :
    Opts (State.All G q ·.2) (s.step i n x) := by
  rw [State.step]
  split
  · exact e
  · rw [e.1, e.2.1, hA]
    refine (Opts.serve (h.vault hK _ _) (.all _) (e.2.2 n)).map fun a p => ⟨rfl, rfl, fun m => ?_⟩
    by_cases q : m = n
    · subst q; simpa only [update_self] using p.2
    · simpa only [update_of_ne q] using e.2.2 m
/-- Each value of the set-up begins a run whose secrets have the property. -/
theorem Steers.run (h : Steers A K G) (g : Table Γ) (J : Job Γ) (C : Finset (Party Γ)) {y} (hy : Can (Honest.fix g) (scheme Γ).setup () y ())
    (hA : ∀ i, (y.2.1 i).pub.key.1.2 = A) (hK : ∀ i T, K ((y.2.1 i).part T)) (e : ∀ i, State.All G (y.2.1 i) (y.2.1 i)) :
    ∃ r ∈ (fixed g (J.run C)).support, r.2.log.pub = y.1 ∧ r.2.shared.tapes = y.2.2.tapes ∧
      r.2.shared.fair = y.2.2.fair ∧ ∀ i, State.All G (y.2.1 i) ((r.1.2 i).getD (r.2.state i)) := by
  have net st (k : ∀ i, ∀ s ∈ st i, s = y.2.1 i) : Opts (fun r => True ∧ ∀ i, ∀ s ∈ r.2 i, State.All G (y.2.1 i) s) (J.network (y.1, st)) := by
    refine Opts.serve (I := fun K' : Kept Γ => ∀ i, ∀ s ∈ K' i, State.All G (y.2.1 i) s) (fun x s p => ?_) (.all _) fun i s m => ?_
    · cases x with
      | step i n x =>
        rw [obeying]
        rcases q : s i with _ | z
        · exact .maps fun _ => p
        refine (Opts.obey i ((h.step (hA i) (hK i) i n x (p _ _ q)).map (P' := (State.All G (y.2.1 i) ·.2)) fun _ k => k)).map fun o k i' u m => ?_
        dsimp only at m
        by_cases c : i' = i
        · subst c
          rw [update_self] at m
          cases o with
          | none => exact Option.some.inj m ▸ p _ _ q
          | some a => exact Option.some.inj m ▸ k a rfl
        · rw [update_of_ne c] at m; exact p _ _ m
      | _ => exact .maps fun _ => p
    · exact k i s m ▸ e i
  obtain ⟨r, m, ⟨-, p⟩, a, b, c, d⟩ := Opts.play (M := static Γ) (C := C) hy fun st k => Opts.serve
    (I := fun c : Config (scheme Γ) => c.log.pub = y.1 ∧ c.shared.tapes = y.2.2.tapes ∧ c.shared.fair = y.2.2.fair ∧ ∀ i, State.All G (y.2.1 i) (c.state i))
    (fun x c p => by
      cases x with
      | oracle z => exact .maps fun _ => p
      | corrupt i => show _ ∧ _; split_ifs <;> exact p
      | ideal who a =>
        rw [Model.answer]
        split_ifs
        · exact ⟨p.1, (answer_keeps ..).1.trans p.2.1, (answer_keeps ..).2.trans p.2.2.1, p.2.2.2⟩
        · exact p
      | step i n x =>
        rw [Model.answer]
        split_ifs
        swap; · exact p
        refine .seq fun _ => (Opts.serve (I := fun z : Ideal Γ => z.tapes = y.2.2.tapes ∧ z.fair = y.2.2.fair) (fun x z k => ?_)
          ((h.step (hA i) (hK i) i n x (p.2.2.2 i)).map (P' := (State.All G (y.2.1 i) ·.2)) fun _ k => k) ⟨p.2.1, p.2.2.1⟩).bind fun u k =>
            ⟨p.1, k.2.1, k.2.2, fun i' => ?_⟩
        · cases x with
          | inl o => exact .maps fun _ => k
          | inr a => exact ⟨(answer_keeps ..).1.trans k.1, (answer_keeps ..).2.trans k.2⟩
        · by_cases c : i' = i
          · subst c; simpa only [update_self] using k.1
          · exact (congrArg _ (@update_of_ne _ _ (_) _ _ c _ _)).mpr (p.2.2.2 i')) (net st k) ⟨rfl, rfl, rfl, e⟩
  refine ⟨r, m, a, b, c, fun i => ?_⟩
  rcases q : r.1.2 i with _ | s
  exacts [d i, p i s q]
end Pingo.Honest
