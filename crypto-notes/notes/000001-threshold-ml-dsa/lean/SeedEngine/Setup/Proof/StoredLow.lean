import SeedEngine.Setup.Proof.StoredTools
import SeedEngine.Setup.Statement.Stored
/-! Moves on links that meet a test, and the lower level on a fixed table. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Stored
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open scoped ENNReal

section Upper
variable {G : Setting} {L L' : Type} {g g' : Fn G L} {s s' : G.State L} {c : G.Call L}

theorem fixed_honest_map (f : L → L') (g : Fn G L') (c : G.Call L) (s : G.State L) :
    fixed g (honest (callMap f c) (stateMap f s)) =
      (fixed (fun y : L × G.Plain => g (f y.1, y.2)) (honest c s)).map fun r => (ansMap f c r.1, stateMap f r.2) := by
  rw [honest_map, fixed_map, fixed_via g (g' := fun y : L × G.Plain => g (f y.1, y.2)) fun y => rfl]

theorem fixed_move {r} (hr : r ∈ (fixed g (honest c s)).support) : ∃ W, Move g s c r.1 r.2 W := by
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨n, k⟩
  · rw [honest_start a b d, fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨x, -, rfl⟩ := hr
    exact ⟨∅, .start m i τ x a b d⟩
  · rw [fixed_eval g n, PMF.mem_support_pure_iff] at hr
    exact ⟨_, hr ▸ k g⟩

theorem fixed_agree (e : ∀ a s' W, Move g s c a s' W → ∀ y ∈ W, g y = g' y) : fixed g (honest c s) = fixed g' (honest c s) := by
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨n, k⟩
  · rw [honest_start a b d]; rfl
  · rw [fixed_eval g n, fixed_eval g' n, eval_congr _ (e _ _ _ (k g))]

/-- A run that has its links. -/
def live : G.Run L → Option (G.Live L)
  | .dealt r | .echoed r | .stored r | .failed r => some r
  | _ => none
variable (K : G.H → G.H → L → Prop)
/-- All links to peers meet the test. -/
def Good (s : G.State L) : Prop := ∀ m r, live (s m) = some r → ∀ l ∈ r.peers, K r.party l (r.links l)
/-- So do the links that the call brings. -/
def Brings (s : G.State L) (c : G.Call L) : Prop :=
  ∀ m links i x, c = .inl (.deal m links) → s m = .named i x → ∀ l ∈ (G.holders x.1).erase i, K i l (links l)
variable {K}

theorem Good.update (h : Good K s) (m) {r : G.Run L} (k : ∀ u, live r = some u → ∀ l ∈ u.peers, K u.party l (u.links l)) :
    Good K (update s m r) := fun n u e => by
  by_cases c : n = m
  · subst c; rw [update_self] at e; exact k u e
  · rw [update_of_ne c] at e; exact h n u e

theorem Move.good {a W} (h : Move g s c a s' W) (k : Good K s) (b : Brings K s c) : Good K s' := by
  cases h with
  | idle | result | read => exact k
  | start | name => exact k.update _ fun _ e => nomatch e
  | deal m links i x r e d => subst d; exact k.update _ fun u h => by cases h; exact b m links i x rfl e
  | echo m got u r e d => subst d; exact k.update _ fun v h => by cases h; exact k m u (by rw [e]; rfl)
  | finish m macs r e => exact k.update _ fun v h => by split_ifs at h <;> cases h <;> exact k m r (by rw [e]; rfl)

theorem Move.asks (ok : G.Ok) {a W} (h : Move g s c a s' W) (f : Fine s) (k : Good K s) (b : Brings K s c) :
    ∀ y ∈ W, ∃ j l, j ∉ G.corrupt ∧ K j l y.1 ∧ y.2.2.1 = s(j, l) := by
  have at' (m) (r : G.Live L) (o : owner' (s m) = some (r.party, r.named.1)) (q : ∀ l ∈ r.peers, K r.party l (r.links l)) (l w)
      (hl : l ∈ r.peers) : ∃ j l', j ∉ G.corrupt ∧ K j l' (r.input l w).1 ∧ (r.input l w).2.2.1 = s(j, l') :=
    ⟨r.party, l, (f m _ _ o).1, q l hl, rfl⟩
  cases h with
  | idle | start | name | result => exact fun _ h => h.elim
  | deal m links i x r e d =>
    subst d
    have q := b m links i x rfl e
    rintro y ⟨U, ⟨d, rfl⟩ | ⟨v, d, d', rfl⟩⟩ <;> refine at' m (derived g ⟨i, x, links, 0⟩) (by rw [e]; rfl) q _ _ (mem_erase.2 ?_)
    · obtain ⟨h1, h2, h3⟩ := (ok x.1 U).2 ⟨i, d.1⟩
      unfold partner
      split_ifs with c
      · exact ⟨fun k => h3 (c.symm.trans k.symm), (ok x.1 U).1 h2⟩
      · exact ⟨fun k => c k.symm, (ok x.1 U).1 h1⟩
    · exact ⟨fun k => d'.2.1 (k.trans d), (ok x.1 U).1 d'.1⟩
  | echo m got u r e d =>
    subst d
    have q := k m u (by rw [e]; rfl)
    rintro y (⟨U, d, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact at' m _ (by rw [e]; rfl) q _ _ (mem_erase.2 ⟨fun k => d.2.1 k.symm, (ok _ U).1 ((ok _ U).2 ⟨_, d.1⟩).1⟩)
    · exact at' m _ (by rw [e]; rfl) q _ _ hl
  | finish m macs r e => rintro y ⟨l, hl, rfl⟩; exact at' m r (by rw [e]; rfl) (k m r (by rw [e]; rfl)) _ _ hl
  | read m l y r e hl => rintro y rfl; exact at' m r (by rw [e]; rfl) (k m r (by rw [e]; rfl)) _ _ hl
end Upper

/-! ## The lower level -/
variable {P : Setting} {B α : Type} {RB : B → Type}

instance Draw.fin : (z : P.Draw) → Fintype (Draw.Ans P z)
  | .inl _ => inferInstanceAs (Fintype (P.S → P.K))
  | .inr z => P.out z.2.2
instance Draw.some : (z : P.Draw) → Nonempty (Draw.Ans P z)
  | .inl _ => inferInstanceAs (Nonempty (P.S → P.K))
  | .inr z => P.out' z.2.2
theorem law_eq : Draw.law P = fun z => unif (Draw.Ans P z) := by
  funext z; rcases z with _ | _ <;> rfl

variable (P) in
/-- A value for each draw of the ideal step. -/
abbrev Draws := (z : P.Draw) → Draw.Ans P z

theorem kept_iff {F : P.Func} {m h k t} : F.kept m = some (h, k, t) ↔
    F.opened m = some (h.party, h.terms) ∧ F.name m = some h.name ∧ F.named h.name = some (k, t) ∧ F.stored m := by
  obtain ⟨i, τ, n⟩ := h
  unfold Func.kept
  rcases F.opened m with _ | ⟨i', τ'⟩
  · simp
  rcases F.name m with _ | n'
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq]
  rcases e : F.named n' with _ | v
  · simp only [Option.bind_none, reduceCtorEq, false_iff]; rintro ⟨-, rfl, h, -⟩; simp [e] at h
  · simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Head.mk.injEq]
    constructor
    · rintro ⟨a, ⟨rfl, rfl, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, e, a⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl, h, a⟩; exact ⟨a, ⟨rfl, rfl, rfl⟩, Option.some.inj (e.symm.trans h)⟩

/-- What a run has stored stays. -/
def Later (F F' : P.Func) : Prop := ∀ m v, F.kept m = some v → F'.kept m = some v

/-- The answer to a look. -/
def seen (u : Draws P) (F : P.Func) : (c : P.Look) → c.Ans
  | .result m => (F.kept m).map fun v => ⟨v.1, fun U =>
      if v.1.party ∈ P.members v.1.terms U then some (if Hidden v.1.terms U then u (.inl v.1.name) U else v.2.1 U) else none⟩
  | .read m l y => (F.kept m).bind fun v => if l ∈ (P.holders v.1.terms).erase v.1.party then
      some (if l ∈ P.corrupt then v.2.2 v.1.party l y else u (.inr (v.1.name, s(v.1.party, l), y))) else none

theorem step_look (u : Draws P) (F : P.Func) (c : P.Look) : fixed u (step (.inl (.look c)) F) = .pure (seen u F c, F) := by
  rcases c with m | ⟨m, l, y⟩ <;> simp only [step, seen] <;> rcases F.kept m with _ | ⟨h, k, t⟩
  all_goals first | rfl | (dsimp only [Option.bind_some]; split_ifs <;> rfl)

theorem step_later (u : Draws P) (c : P.Both) (F : P.Func) : ∀ r ∈ (fixed u (step c F)).support, Later F r.2 := by
  intro r hr
  rcases c with (⟨m, i, τ⟩ | c) | (⟨m, n⟩ | ⟨m, k, t⟩)
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rintro m' ⟨h, k, t⟩ e
    dsimp only
    split_ifs with c
    · rw [kept_iff] at e ⊢
      exact ⟨by dsimp only; rw [update_of_ne fun d => by rw [d, c.1] at e; cases e.1]; exact e.1, e.2⟩
    · exact e
  · rw [step_look, PMF.mem_support_pure_iff] at hr; subst hr; exact fun _ _ e => e
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rintro m' ⟨h, k, t⟩ e
    dsimp only
    split_ifs with c
    · rw [kept_iff] at e ⊢
      exact ⟨e.1, by dsimp only; rw [update_of_ne fun d => by rw [d, c.1] at e; cases e.2.1]; exact e.2.1, e.2.2⟩
    · exact e
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rintro m' ⟨h, k', t'⟩ e
    dsimp only
    split
    · rename_i n _ _
      split_ifs with c
      · rw [kept_iff] at e ⊢
        refine ⟨e.1, e.2.1, ?_, ?_⟩ <;> dsimp only
        · by_cases d : h.name = n
          · rw [d, update_self, ← d, e.2.2.1]; rfl
          · rw [update_of_ne d]; exact e.2.2.1
        · by_cases d : m' = m
          · rw [d, update_self]; trivial
          · rw [update_of_ne d]; exact e.2.2.2
      · exact e
    · exact e

theorem serve_later (u : Draws P) (p : P.Uses α) (F : P.Func) : ∀ r ∈ (fixed u (p.serve step F)).support, Later F r.2 := by
  induction p generalizing F with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact fun _ _ e => e
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b F r hb
  | ask c k ih =>
    intro r hr
    obtain ⟨x, hx, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 (fixed_seq u (step c F) _ ▸ hr)
    exact fun m v e => ih x.1 x.2 r hb m v (step_later u c F x hx m v e)

variable (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB)
/-- The ideal world of the lower level on a fixed table. -/
def low (u : Draws P) (c : B ⊕ P.Look) (s : S.σ × P.Func) : PMF (Two RB Look.Ans c × S.σ × P.Func) :=
  (fixed u ((front opens S c s.1).serve step s.2)).map fun r => (r.1.1, r.1.2, r.2)

theorem low_look (u : Draws P) (c : P.Look) (s : S.σ × P.Func) : low opens S u (.inr c) s = .pure (seen u s.2 c, s) := by
  have : (front opens S (.inr c) s.1).serve step s.2 = step (.inl (.look c)) s.2 >>= fun r => pure ((r.1, s.1), r.2) := rfl
  rw [low, this, fixed_seq, step_look, PMF.pure_bind]
  exact PMF.pure_map _ _
theorem low_later (u : Draws P) (c s) : ∀ r ∈ (low opens S u c s).support, Later s.2 r.2.2 := fun r hr => by
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact serve_later u _ _ x hx
theorem low_message (u u' : Draws P) (c : B) (s : S.σ × P.Func) : low opens S u (.inl c) s = low opens S u' (.inl c) s := by
  have k {β : Type} (p : Prog P.Adv (fun _ => Unit) β) (F : P.Func) :
      fixed u ((p.via fun a => (.ask (.inr a) .ret : P.Uses Unit)).serve step F) =
        fixed u' ((p.via fun a => (.ask (.inr a) .ret : P.Uses Unit)).serve step F) := by
    induction p generalizing F with
    | ret a => rfl
    | draw l f ih => simp only [Prog.via, Prog.serve, fixed, ih]
    | ask a f ih => cases a <;> exact ih _ _
  simp only [low, front]
  rcases opens c with _ | ⟨m, i, τ⟩ <;> exact congrArg _ (k _ _)

end SeedEngine.Setup.Proof.Stored
