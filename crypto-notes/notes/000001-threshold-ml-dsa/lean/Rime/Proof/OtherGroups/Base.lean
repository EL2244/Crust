import Rime.Proof.Game.EndBase
import Rime.Proof.Game.Plan
import Rime.Proof.Game.SimBase
import Rime.Proof.OtherGroups.Claims
open Common.Hop
noncomputable section
namespace Rime.Model.OtherGroups
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Caps Rime.Model.End End
open Rime.Model.Sim (bare)
open Shared.Games.Roster.Core.Sim (lawWith_bind lawWith_via)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {β : Type} (g : Table ρ W)

def held (c : Call (signer ρ W)) (b : Model.Low ρ W) : PMF (c.Reply × Model.Low ρ W) := fixed g (Rime.answer c b)
def put (l : List (Description (setting ρ W))) (b : Model.Low ρ W) : Model.Low ρ W := { b with away := l }
def Clean (l : List (Description (setting ρ W))) (b : Model.Low ρ W) : Prop := b.away = [] ∧ (b.description = none → l = [])
variable {l : List (Description (setting ρ W))} {b : Model.Low ρ W}
theorem ite_map {Q α γ : Type} {R : Q → Type} {f : α → γ} {c : Prop} {d : Decidable c} {p q : Prog Q R α} {p' q' : Prog Q R γ}
    (h : f <$> p = p') (h' : f <$> q = q') : @ite _ c d p' q' = f <$> @ite _ c d p q := by
  split_ifs <;> symm <;> assumption
theorem twice {Q α γ δ : Type} {R : Q → Type} (f : α → γ) (f' : γ → δ) (p : Prog Q R α) :
    f' <$> f <$> p = (fun a => f' (f a)) <$> p := Law.bind_assoc ..
theorem later {Q α γ δ : Type} {R : Q → Type} (f : γ → δ) (p : Prog Q R α) (k : α → Prog Q R γ) :
    f <$> (p >>= k) = p >>= fun a => f <$> k a := Law.bind_assoc ..
theorem answer_put (y : Send ρ W) (h : Clean l b) :
    Rime.answer y.call (put l b) = (fun r => (r.1, put l r.2)) <$> Rime.answer y.call b := by
  obtain ⟨seed, vk, ps, aw, ins, sg, lk, lg⟩ := b
  obtain ⟨rfl, h⟩ : aw = [] ∧ (ps = none → l = []) := h
  cases y with
  | name p short =>
    cases ps with
    | none => cases h rfl; simp only [Rime.answer, put, map_pure]; split_ifs <;> rfl
    | some q => simp [Rime.answer, put]
  | start i =>
    cases ps with
    | none => rfl
    | some p => exact ite_map ((twice ..).trans rfl) rfl
  | step m r =>
    show Rime.answer (.step m r) ⟨seed, vk, ps, l, ins, sg, lk, lg⟩ = _
    simp only [Rime.answer]
    generalize ins[m]? = o
    rcases ps with _ | p
    · rfl
    rcases o with _ | ⟨i, _ | a⟩
    · rfl
    · rfl
    · dsimp only; symm; exact (later ..).trans (congrArg _ (funext fun o => (twice ..).trans rfl))
  | recover i r =>
    cases ps with
    | none => rfl
    | some p => exact ite_map ((later ..).trans (congrArg _ (funext fun o => (twice ..).trans rfl))) rfl
  | ack i gid rnd => exact ite_map ((twice ..).trans rfl) rfl
  | request m k y =>
    show Rime.answer (.request m k y) ⟨seed, vk, ps, l, ins, sg, lk, lg⟩ = _
    simp only [Rime.answer]
    split
    · symm; exact (twice ..).trans rfl
    · rfl
theorem answer_clean (y : Send ρ W) (h : Clean l b) : Leaves (Clean l ·.2) (Rime.answer y.call b) := by
  cases y with
  | name p short =>
    simp only [Rime.answer]
    split_ifs
    exacts [⟨h.1, nofun⟩, h]
  | ack j gid rnd =>
    simp only [Rime.answer]
    split_ifs
    exacts [leaves_map _ fun _ => ⟨h.1, h.2⟩, h]
  | _ =>
    simp only [Rime.answer]
    repeat' first
      | exact h
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
      | (refine leaves_map _ fun _ => ?_)
      | split
theorem bound {α : Type} (p : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) : avg (p.bind f) F = avg p fun a => avg (f a) F := avg_bind ..
theorem passed_eq (p : Below ρ W (Ora.Ans (T := signer ρ W)) β) (F : β × Model.Low ρ W → ℝ≥0∞) : ∀ b, Clean l b →
    avg (lawWith (bare (held g)) (passed p) (put l b)) F = avg (lawWith (low g g) p b) fun r => F (r.1, put l r.2) := by
  induction p with
  | ret a => exact fun b _ => (avg_pure _ _).trans (avg_pure (a, b) fun r => F (r.1, put l r.2)).symm
  | draw q k ih => exact fun b h => (bound ..).trans ((congrArg (avg q) (funext fun a => ih a b h)).trans (bound ..).symm)
  | ask c k ih =>
    intro b h
    rcases c with (z | y) | e
    · exact ((congrArg (avg · F) (PMF.pure_bind (g z, put l b) fun r => lawWith (bare (held g)) (passed (k r.1)) r.2)).trans
        (ih _ b h)).trans (congrArg (avg · _) (PMF.pure_bind (g z, b) fun r => lawWith (low g g) (k r.1) r.2)).symm
    · refine (bound (held g y.call (put l b)) (fun r => lawWith (bare (held g)) (passed (k r.1)) r.2) F).trans
        (Eq.trans ?_ (bound (fixed g (Rime.answer y.call b)) (fun r => lawWith (low g g) (k r.1) r.2) _).symm)
      rw [held, answer_put y h, avg_map']
      exact le_antisymm (avg_le_avg fun r hr => (ih r.1 r.2 (fixed_leaves g (answer_clean y h) r hr)).le)
        (avg_le_avg fun r hr => (ih r.1 r.2 (fixed_leaves g (answer_clean y h) r hr)).ge)
    · exact e.elim
theorem own_eq (p : X (signer ρ W) β) (b : Model.Low ρ W) (F : β × Model.Low ρ W → ℝ≥0∞) :
    avg (lawWith (bare (held g)) (own p) b) F = avg (fixed g p) fun a => F (a, b) := by
  rw [own, lawWith_via (bare (held g)) (a := fun z => ask (.ora z)) (g := g) (t := b) (fun z => PMF.bind_pure _), avg_map]; rfl
theorem answer_names (x : Tests) (y : Move ρ W) (s : State ρ W) (u : Desk W) (hv : u.vk = s.vk) (hn : u.named = s.description) :
    Leaves (fun r => r.2.vk = u.vk ∧ r.2.description = u.names y) (answer x y s) := by
  cases y with
  | name p =>
    simp only [answer, Desk.names, hv, hn]
    split_ifs <;> exact ⟨rfl, rfl⟩
  | _ =>
    simp only [answer, Desk.names, hv, hn]
    repeat' first
      | exact ⟨rfl, rfl⟩
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
      | (refine leaves_map _ fun _ => ?_)
      | split
theorem names_none {u : Desk W} {y} (h : u.names y = none) : u.named = none := by
  cases y <;> simp only [Desk.names] at h <;> try exact h
  split_ifs at h with c
  exact h
theorem final_more (k : Counts) (least : Prop) (weak : Bool) (f) (s : State ρ W) (n : Log ρ W) :
    fixed g (final k least weak f { s with log := n ++ s.log }) true ≤ fixed g (final k least weak f s) true := by
  simp only [final, ← avg_true]
  cases s.description with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim_some, avg_bind']
    refine avg_mono fun o => ?_
    cases o with
    | none => exact le_rfl
    | some gr =>
      simp only [Option.elim_some, avg_bind', avg_pure']
      refine avg_mono fun a => ind_le ?_
      rintro ⟨hc, ⟨y, hy, e⟩, w, q⟩
      have sub {z} (h : z ∈ under (G := setting ρ W) s.log gr.gid) : z ∈ under (G := setting ρ W) (n ++ s.log) gr.gid :=
        mem_under.2 (List.mem_append_right _ (mem_under.1 h))
      refine ⟨hc, ⟨y, hy, ?_⟩, Grows.within (s' := { s with log := n ++ s.log }) ⟨List.prefix_refl _, List.suffix_append ..⟩ w, q⟩
      cases weak
      · exact fun ⟨S, c, i, ⟨j, m, a⟩, d⟩ => e ⟨S, c, i, ⟨j, m, sub a⟩, fun j hj ho => (d j hj ho).imp fun _ t => ⟨sub t.1, t.2⟩⟩
      · exact fun j S c h => e j S c (sub h)
end Rime.Model.OtherGroups
