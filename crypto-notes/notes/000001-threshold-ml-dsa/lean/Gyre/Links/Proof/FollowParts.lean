import Gyre.Links.Proof.FollowGive
/-! # Parts: pads of game 4 are those of the ideal game -/
noncomputable section
namespace Gyre.Links
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Engine.State p} {α : Type}
/-- From the state `s` the code can only end with the result `a`, in the same state. -/
def Still (ρ : Reader z (Shadow p π)) (s : Shadow p π) (c : Code p π α) (a : α) : Prop := ∀ b u, ρ.Runs c s b u → b = a ∧ u = s
section
variable {ρ : Reader z (Shadow p π)} {β : Type}
theorem Still.pure (a : α) : Still ρ s (pure a) a := fun _ _ h => h.pure
theorem Still.bind {c : Code p π α} {f : α → Code p π β} {a b} (h : Still ρ s c a) (hf : Still ρ s (f a) b) : Still ρ s (c >>= f) b :=
  fun _ _ r => by obtain ⟨x, v, r1, r2⟩ := r.bind; obtain ⟨rfl, rfl⟩ := h _ _ r1; exact hf _ _ r2
theorem Still.foldlM {Z : Type} {V : Z → Type} {e : (z : Z) → V z} {f : α → β → Code p π α} {f' : α → β → Prog Z V α} (l : List β)
    (h : ∀ a, ∀ b ∈ l, Still ρ s (f a b) (ev e (f' a b))) (a : α) : Still ρ s (l.foldlM f a) (ev e (l.foldlM f' a)) := by
  induction l generalizing a with
  | nil => exact .pure a
  | cons b l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, ev_bind]
    exact (h a b (.head _)).bind (ih (fun a b hb => h a b (.tail _ hb)) _)
theorem Still.mapM {Z : Type} {V : Z → Type} {e : (z : Z) → V z} {f : β → Code p π α} {f' : β → Prog Z V α} (l : List β)
    (h : ∀ b ∈ l, Still ρ s (f b) (ev e (f' b))) : Still ρ s (l.mapM f) (ev e (l.mapM f')) := by
  induction l with
  | nil => simp only [List.mapM_nil]; exact .pure _
  | cons b l ih => simp only [List.mapM_cons, ev_bind]; exact (h b List.mem_cons_self).bind ((ih fun c hc => h c (List.mem_cons_of_mem _ hc)).bind (.pure _))
end
theorem still_ask {x : In p π} {v} (h : Tri g (fun _ => True) (trueRead z ω x) s fun a u => a = v ∧ u = s) : Still (reader g z ω) s (ask x) v :=
  fun b u r => by unfold Reader.Runs ask at r; rw [lawWith_call] at r; exact fixed_support h _ r
theorem still_half {k sid i l} : Still (reader g z ω) s (ask (.half k sid i l))
    (if ∃ y ∈ s.dealer sid i, y.2.1 l = k then gPriv g (.half k sid i l) else gPub g (.half k sid i l)) :=
  still_ask ((Tri.keyed True (.half k sid i l) k sid i l fun _ => none).imp fun _ _ m => m.elim
    (fun ⟨y, a, b, _, c, d⟩ => ⟨d.trans (if_pos ⟨y, a, b⟩).symm, c⟩) fun ⟨a, b, c⟩ => ⟨b.trans (if_neg fun ⟨y, d, e⟩ => a ⟨y, d, e, .inl trivial⟩).symm, c⟩)
variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z ω enc s s' t) (nb : ¬ s.Bad)
include T in
theorem still_part {n x v M a W V} (h : At g ω Γ H E s s' t n x v M a W) (hV : x.script = some V) {A : Finset (Party p)} (hA : A ⊆ V.D) (k y) :
    Still (reader g z ω) s (part x (x.job, M.1) V A k y) (ev (askG g) (Engine.part (a, M.1) W A x.party k y)) := by
  refine Still.foldlM _ (fun b i hi => ?_) _
  obtain ⟨ne, hi⟩ := mem_erase.1 (mem_toList.1 hi)
  obtain ⟨hv, hj, h', hW, r⟩ := h.mirror.script V hV M h.members
  have f := T.good.procs n x h.left
  have me : s.dealer (x.job, M.1) x.party = some (n, x.out, x.own) :=
    shadow_dealer.2 ⟨(n, x), State.dealer_iff.2 ⟨(f.dealt M h.members).1, h.left, rfl, rfl, by rw [h.members]; rfl⟩, rfl⟩
  refine still_half.bind (still_half.bind (.bind (still_ask (v := gPad g ((a, M.1), W, A, k, min i x.party, max i x.party)) ?_) ?_))
  swap
  · simp only [ev_map]; exact .pure _
  have ne' : min i x.party ≠ max i x.party := by rcases le_total i x.party with c | c <;> simp [c, ne, ne.symm]
  unfold trueRead; dsimp only; split
  swap
  · exact (Tri.pairPad T.listed _ _ _ _ _ _ _ fun _ _ _ _ _ => .inl (.inr trivial)).imp fun _ _ m => (m.2 _ _ h.sid hv).symm
  rename_i c
  have ci : i ∈ p.C := by
    rcases le_total i x.party with d | d <;> simp only [d, min_eq_left, max_eq_right, min_eq_right, max_eq_left] at c <;>
      simpa [f.honest] using c
  obtain ⟨-, hd, hh, en⟩ := r i (hA hi); obtain ⟨e, he, ek⟩ := en ci
  obtain ⟨-, hd', hh', -⟩ := r _ hj
  obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 (f.script V hV i (hA hi))
  obtain ⟨-, o, ho, -⟩ := f.dealt M h.members
  have kn := (h.mirror.dealt M h.members o ho).2.2.2.2 i ci
  have h1 : Tri.trHalf g s (x.job, M.1) V x.party i = some (gPriv g (.half (x.out i) (x.job, M.1) x.party i)) := by
    simp [Tri.trHalf, Option.mem_def.1 hh', f.honest, me, Option.filter, kn]
  have h2 : Tri.trHalf g s (x.job, M.1) V i x.party = some (gPub g (.half k' (x.job, M.1) i x.party)) := by
    simp [Tri.trHalf, Option.mem_def.1 hh, ci, Option.mem_def.1 he, ek, hk]
  have K : Shows (fun _ => True) s := T.shows.congr rfl (.refl s) rfl fun _ _ => trivial
  rw [if_pos ⟨_, me, rfl⟩, if_neg fun ⟨y, hy, _⟩ => (T.shows _ _ y hy).1 ci, hk, Option.getD_some]
  refine (Tri.readPad T.listed K True _ _ _ _ _ _ _).imp fun _ _ m => ?_
  rcases le_total i x.party with d | d <;> simp only [d, min_eq_left, max_eq_right, min_eq_right, max_eq_left] at m ne' c ⊢
  · exact (m.2 ne' c _ _ _ _ h.sid hv h2 h1 (add_comm _ _)).symm
  · exact (m.2 ne' c _ _ _ _ h.sid hv h1 h2 rfl).symm
include G inj T nb
theorem step_parts (n A) : Couples g z keys ω enc Γ H E s s' t (.parts n A) := by
  have sv : sieved s (.parts n A) = .parts n A := sieved_eq (by simp) (by simp) (by simp)
  have main {o} (st : Still (reader g z ω) s (drive enc Γ H E (.parts n A) s.state) ({ values := o }, s.state))
      (io : idealOn g ω Γ H E (.parts n A) t = (o, t)) : Couples g z keys ω enc Γ H E s s' t (.parts n A) := by
    unfold Couples mimic
    rw [host_other (by simp [Move.kind])]; unfold driveSim
    rw [lft_get, show ahead (.parts n A) = pure () from rfl, pure_bind, lft_bind, rgt_map, rgt_ideal, PMF.pure_map, io, sv, lft_trueRun]
    refine fun F F' _ hF => ?_
    rw [one_mul, add_zero, mean_pure, mean_bind]
    refine mean_le _ fun r hr => ?_
    obtain rfl : r = (({ values := o }, s.state), s) := Prod.ext (st _ _ hr).1 (st _ _ hr).2
    dsimp only; rw [lft_modify, if_neg (by simp), lft_pure, mean_pure]
    exact hF _ _ (.inr ⟨rfl, T⟩)
  refine at_cases (mv := .parts n A) (H := H) (E := E) G T nb trivial (fun a _ c => main (o := []) (by rw [sv] at a; rw [a]; exact .pure _) ?_) fun x v M a W h eL _ => ?_
  · simp only [Move.proc] at c
    cases hx : s.state.procs[n]? with
    | none =>
      have : t.procs[n]? = none := List.getElem?_eq_none (T.length ▸ List.getElem?_eq_none_iff.1 hx)
      simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, this, ev_pure]
    | some x =>
      obtain ⟨a, W, m⟩ := T.procs n x hx
      rw [hx, Option.bind_some] at c
      simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, m.proc, c, Option.map_none, Option.elim, ev_pure]
  have nd := h.node; have hi := h.ideal; simp only [Move.proc] at hi
  rw [sv] at eL; unfold step at eL
  have sp := fun V hV A hA => still_part (V := V) (A := A) T h hV hA
  have fr := h.mirror.fresh; have sc := fun V hV => h.mirror.script V hV M h.members
  generalize place Γ H E s.state x = c at *
  obtain ⟨c, lk⟩ := c
  obtain ⟨j, job, spr, mem, out, own, frs, ob, ks, pts, scr, hl, sd⟩ := x
  cases hl
  swap
  · refine main (o := []) (by rw [eL]; exact .pure _) ?_
    simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd, if_true, ev_pure]
  cases scr with
  | none =>
    obtain rfl := fr rfl
    refine main (o := []) (by rw [eL]; exact .pure _) ?_
    simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd]; cases c <;> rfl
  | some V =>
    obtain ⟨-, -, h', rfl, -⟩ := sc V rfl
    cases c
    case sum w k =>
      dsimp only at eL
      by_cases d : ∀ i < w.length, ∀ B ∈ A i, B ⊆ V.D ∧ #B = 2 * p.f + 1
      · rw [if_pos d] at eL
        refine main (o := _) ?_ (by
          simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd, Bool.false_eq_true, if_false]
          rw [if_pos d, ev_map])
        rw [eL, map_eq_pure_bind]
        refine (Still.mapM _ fun i hi => ?_).bind (.pure _)
        cases e : A i with
        | none => exact .pure _
        | some B => dsimp only; split; exact sp V rfl B (d i (List.mem_range.1 hi) B e).1 _ _; exact .pure _
      · rw [if_neg d] at eL
        refine main (o := []) (by rw [eL]; exact .pure _) ?_
        simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd, Bool.false_eq_true, if_false]
        rw [if_neg d]; rfl
    all_goals
      refine main (o := []) (by rw [eL]; exact .pure _) ?_
      simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd]; rfl
end Gyre.Links
