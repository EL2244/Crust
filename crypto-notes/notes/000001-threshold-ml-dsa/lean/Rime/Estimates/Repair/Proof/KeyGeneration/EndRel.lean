import Rime.Estimates.Repair.Proof.KeyGeneration.EndRoute
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Still.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
section
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type}
theorem on_le_lost [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (bad : σ → Prop) (stay : ∀ g x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2)
    (lost : ∀ g a s, bad s → fixed g (l a s) true = 0) (Rel : ((z : Z) → V z) → σ → τ → Prop)
    (first : ∀ g F F', (∀ i s t, Rel g s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g x s t F F', Rel g s t → (∀ r s', bad s' → F (r, s') = 0) → (∀ r s' t', Rel g s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g a s t, Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  have zero g (p : Prog Q R α) : ∀ s, bad s → val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost g a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay g x s b r hr)).le).trans (avg_const ..).le) zero_le
  have key g (p : Prog Q R α) : ∀ s t, Rel g s t → val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s ≤
      val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) p t := by
    induction p with
    | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last g a s t r
    | draw q k ih => exact fun s t r => by rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
    | ask x k ih => intro s t r; rw [val_ask, val_ask]; exact step g x s t _ _ r (fun r s' b => zero g _ s' b) fun r s' t' e => ih r s' t' e
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t r => key g (A i) s t r).trans le_self_add
  simpa [lazy_pure] using this
end
variable {G : Setting} {T : Signer G} {α : Type} (C' : PieceSet G) (ld : Party G)
def starImage (d : Dealt.State T) : Vec 6 Fq := image d.A (((d.star.bind id).map (·.2)).getD 0)
def merge (b : Box' T) (d : Dealt.State T) : Box' T := { b with
  piece := d.star, image := b.image.map fun x => (x.1, x.2.1.set ((dealtBy ld).idxOf C') (starImage d), x.2.2)
  shares := d.shares, group := d.group, links := d.links, log := d.log }
structure Frame (b b' : Box' T) : Prop where
  (rho : b'.rho₀ = b.rho₀) (A : b'.A₀ = b.A₀) (seen : b'.seen = b.seen) (piece : b'.piece = b.piece) (image : b'.image = b.image)
  (si : b'.si = b.si) (listed : b'.listed = b.listed) (img : b'.img = b.img) (lost : b'.lost = b.lost) (won : b'.won = b.won)
def Kept (b : Box' T) (d : Dealt.State T) (r r' : α × Box' T) : Prop := r.1 = r'.1 ∧ r.2 = merge C' ld r'.2 d ∧ Frame b r'.2
theorem kept {b : Box' T} {d : Dealt.State T} {a : α} {b' : Box' T} (f : Frame b b') : Kept C' ld b d (a, merge C' ld b' d) (a, b') :=
  ⟨rfl, rfl, f⟩
variable (b : Box' T)
theorem read_twin (x) : Twin given Eq (read ld 13 b x) (read ld 13 b x) := by
  cases x <;> simp only [read, readImage, readHid, Stem.plain, Nat.reduceLeDiff, if_true, true_and] <;> (try split) <;>
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
end Rime.Estimates.Repair.Still.Keygen.Ending
