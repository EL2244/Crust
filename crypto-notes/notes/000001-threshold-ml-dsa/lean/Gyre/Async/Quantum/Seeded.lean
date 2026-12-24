import Gyre.Async.Quantum.Main
import Gyre.Async.Quantum.Statement.Seeded
import Gyre.Async.Proof.Solvers.Undrawn
import Gyre.Async.Quantum.Proof.Attackers.ApartJoin
/-! # The theorem on quantum adversaries that call the hash on ω in superposition -/
set_option linter.unusedSectionVars false
open Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Seeded
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Game Gyre.Async.Claim Classical
variable {L : Type} [Field L] {α β σ G : Type} {RG : G → Type} {S : Regs} (k : Omega → Game.Rho)
/-- The program with its calls of the hash on ω answered from k. -/
def drop : Prog (Call₂ (V L) ⊕ Omega) Reply α → Prog (Call₂ (V L)) Call₂.Reply α
  | .ret a => .ret a
  | .draw μ f => .draw μ fun b => drop (f b)
  | .ask (.inl x) f => .ask x fun r => drop (f r)
  | .ask (.inr ω) f => drop (f (k ω))
def dropTree : Tree S (Call₂ (V L) ⊕ Omega) Reply α → Tree S (Call₂ (V L)) Call₂.Reply α
  | .ret a => .ret a
  | .draw μ f => .draw μ fun b => dropTree (f b)
  | .ask (.inl x) f => .ask x fun r => dropTree (f r)
  | .ask (.inr ω) f => dropTree (f (k ω))
  | .act m op f => .act m op fun o => dropTree (f o)
  | .layer l f t => .layer l (fun x => drop k (f x)) (dropTree t)
theorem drop_bind (p : Prog (Call₂ (V L) ⊕ Omega) Reply α) (f : α → Prog (Call₂ (V L) ⊕ Omega) Reply β) :
    drop k (p >>= f) = drop k p >>= fun a => drop k (f a) := by
  induction p with
  | ret a => rfl
  | draw μ g ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x g ih => rcases x with x | ω; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem drop_each : ∀ (n : ℕ) (f : Fin n → Prog (Call₂ (V L) ⊕ Omega) Reply α), drop k (each n f) = each n fun i => drop k (f i)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [each, drop_bind, drop_each n]
    rfl
theorem shadow_drop (t : Tree S (Call₂ (V L) ⊕ Omega) Reply α) : ∀ ψ, (dropTree k t).shadow ψ = drop k (t.shadow ψ) := by
  induction t with
  | ret a => exact fun _ => rfl
  | draw μ f ih => exact fun ψ => congrArg (Prog.draw μ) (funext fun b => ih b ψ)
  | ask x f ih => rcases x with x | ω; exacts [fun ψ => congrArg (Prog.ask x) (funext fun r => ih r ψ), ih _]
  | act m op f ih => exact fun ψ => congrArg (Prog.draw _) (funext fun o => ih o _)
  | layer l f t ih =>
    intro ψ
    simp only [dropTree, Tree.shadow, drop_bind, ih, every, bind_map_left, drop_each]
theorem alike_drop {p p' : Prog (Call₂ (V L) ⊕ Omega) Reply α} (h : Alike p p') : Alike (drop k p) (drop k p') := by
  induction h with
  | ret a => exact .ret a
  | ask x _ ih => rcases x with x | ω; exacts [.ask x ih, ih _]
  | map q f _ ih => exact .map q f ih
  | sure b f => exact .sure b fun b => drop k (f b)
  | split q f g => exact .split q f fun c => drop k (g c)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem caps_more {Q : Type} {R : Q → Type} {c : Q → Bool} {ok} {t : Tree S Q R α} :
    ∀ {q d n n'}, t.Caps c ok q d n → n ≤ n' → t.Caps c ok q d n' := by
  induction t with
  | ret a => exact fun _ _ => trivial
  | draw μ f ih => exact fun h l b hb => ih b (h b hb) l
  | ask x f ih => exact fun h l => ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
  | act m op f ih => exact fun h l => ⟨h.1, fun o => ih o (h.2 o) l⟩
  | layer s f t ih => exact fun h l => ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 l⟩
theorem caps_drop {c c' ok ok'} (e : ∀ x, c x = c' (.inl x)) (i : ∀ f, ok' f → ok (drop k f))
    {t : Tree S (Call₂ (V L) ⊕ Omega) Reply α} : ∀ {q d n}, t.Caps c' ok' q d n → (dropTree k t).Caps c ok q d n := by
  induction t with
  | ret a => exact fun _ => trivial
  | draw μ f ih => exact fun h b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with x | ω
    exacts [fun h => ⟨e x ▸ h.1, fun r => e x ▸ ih r (h.2 r)⟩, fun h => caps_more (ih _ (h.2 _)) (Nat.sub_le _ _)]
  | act m op f ih => exact fun h => ⟨h.1, fun o => ih o (h.2 o)⟩
  | layer s f t ih => exact fun h => ⟨fun x => i _ (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem oracle_inl (x : Call₂ (V L)) : Rule.oracle x = Solvers.calls (.inl x) := by
  rcases x with (_ | _ | _ | _) | _ | _ <;> rfl
theorem stream_drop (f : Prog (Call₂ (V L) ⊕ Omega) Reply α) : ∀ l j j' n n', j ≤ j' → n ≤ n' →
    Stems Solvers.calls (Sum.map Rule.stem id) f l j → Law.Plain Solvers.calls f n →
    Stems Rule.oracle Rule.stem (drop k f) (l.filterMap Sum.getLeft?) j' ∧ Law.Plain Rule.oracle (drop k f) n' := by
  induction f with
  | ret a => exact fun _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  | draw => exact fun _ _ _ _ _ _ _ h => h.elim
  | ask x f ih =>
    intro l j j' n n' hj hn h h'
    rcases x with x | ω
    · have m : Rule.stem x ∈ l.filterMap Sum.getLeft? ↔ Sum.map Rule.stem id (.inl x) ∈ l := by simp
      have o := (oracle_inl x).trans h.1
      by_cases e : Sum.map Rule.stem id (.inl x) ∈ l
      · have t r := ih r l j j' _ (n' - 1) hj (by omega) ((if_pos e).mp h.2 r) (h'.2.2 r)
        exact ⟨⟨o, (if_pos (m.2 e)).mpr fun r => (t r).1⟩, o, by have := h'.2.1; omega, fun r => (t r).2⟩
      · have v := (if_neg e).mp h.2
        have t r := ih r _ _ (j' - 1) _ (n' - 1) (by omega) (by omega) (v.2 r) (h'.2.2 r)
        exact ⟨⟨o, (if_neg (mt m.1 e)).mpr ⟨by omega, fun r => (t r).1⟩⟩, o, by have := h'.2.1; omega, fun r => (t r).2⟩
    · by_cases e : Sum.map Rule.stem id (.inr ω : Call₂ (V L) ⊕ Omega) ∈ l
      · exact ih _ l j j' _ n' hj (by omega) ((if_pos e).mp h.2 _) (h'.2.2 _)
      · exact ih _ (.inr ω :: l) (j - 1) j' _ n' (by omega) (by omega) (((if_neg e).mp h.2).2 _) (h'.2.2 _)
variable [Algebra Fq L] [Fintype L]
theorem coins_seeded (𝒜 : Adversary L) (u : Public) : ofCoins (seeded 𝒜 u) = drop u.2.1 (ofCoins (𝒜 (u.1, u.2.2))) := by
  unfold seeded
  generalize 𝒜 (u.1, u.2.2) = z
  induction z with
  | ret a => rfl
  | coin n f ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x f ih => rcases x with x | ω; exacts [congrArg (Prog.ask x) (funext ih), ih _]
/-- The adversary of the game in which the hash on ω is an input. -/
def whole' (A : Foe L) : Ideal.Foe L := ⟨A.S, A.start, fun u => dropTree u.2.1 (A.tree (u.1, u.2.2))⟩
theorem counts_whole {A : Foe L} {j q d h a} (n : Counts A j q d h a) : Ideal.Counts (whole' A) j q d h a :=
  have i (k) (f : Prog _ Reply A.S.V) (v : Stream Solvers.calls (Sum.map Rule.stem id) j f) : Stream Rule.oracle Rule.stem j (drop k f) :=
    stream_drop k f [] 1 1 j j le_rfl le_rfl v.1 v.2
  ⟨⟨n.1.1, fun _ => caps_drop _ oracle_inl (i _) (n.1.2 _)⟩,
    ⟨n.2.1, fun _ => caps_drop _ (fun x => congrArg (!·) (oracle_inl x)) (i _) (n.2.2 _)⟩⟩
theorem enters : Enters L := by
  intro p H Ex S A F hF
  obtain ⟨_, g, ⟨n, st⟩, all, -⟩ := ideal_claims.2.1 p H Ex S (whole' A) F hF
  let host : (x : Call₂ (V L) ⊕ Omega) → Public × g.σ → Prog Bytes (fun _ => Common.Out) (Reply x × Public × g.σ)
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> g.host x s.2
    | .inr ω, s => .ret (s.1.2.1 ω, s)
  have run (u) (z : Prog (Call₂ (V L) ⊕ Omega) Reply Forgery) : ∀ s, z.serve host (u, s) =
      (fun r => (r.1, u, r.2)) <$> (drop u.2.1 z).serve g.host s := by
    induction z with
    | ret a => exact fun _ => rfl
    | draw μ f ih => exact fun s => congrArg (Prog.draw μ) (funext fun b => ih b s)
    | ask x f ih =>
      intro s
      rcases x with x | ω
      · show (_ <$> g.host x s) >>= _ = _ <$> (g.host x s >>= _)
        rw [bind_map_left, _root_.map_bind]
        exact bind_congr fun r => ih r.1 r.2
      · exact ih _ s
  refine ⟨_, ⟨Public × g.σ, (fun y => ((y.1.1, y.1.2.2), y)) <$> g.first, host, fun f s => g.last f s.2⟩, ⟨n, ?_⟩, fun c => ?_, rfl⟩
  · rintro (x | ω) s hx
    · obtain ⟨f, hf, e⟩ := st x s.2 ((oracle_inl x).trans hx)
      exact ⟨f, hf, by simp only [host, e, Functor.map_map]⟩
    · exact ⟨.ret (s.1.2.1 ω), trivial, rfl⟩
  · rw [all]
    simp only [Game.chance, bind_map_left, run, coins_seeded]
variable (L) in
theorem whole : Whole L := ⟨enters, Solvers.lazily L, Solvers.drawsNothing L, standsApart, fun p H Ex A j q d h a passes hp hB hL n =>
  A.joined (Stream Solvers.calls (Sum.map Rule.stem id) j) n (fun _ _ v => v.2) fun B c _ nB plays =>
    ideal_claims.1 p H Ex (whole' B) (seeded c) j q d h a passes hp hB hL (counts_whole nB) fun u => by
      rw [coins_seeded]
      exact (alike_drop _ (plays _)).trans (by rw [show (whole' B).shadow u = _ from shadow_drop _ _ _]; exact .refl _)⟩
end Gyre.Async.Quantum.Seeded
