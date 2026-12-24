import Rime.Estimates.Repair.Proof.KeyGeneration.KemAct
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfSpec
import Rime.Proof.Oracle.Lifted.Base
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Kem
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
theorem like_refl {ρ : Route T V} (p : Act T α) : Like ρ ρ id p p := by simp [Like]
section
variable {ρ ρ' : Route T V} {lv lv' : ℕ} {s : Box' T} (n : Near' C' ρ ρ' lv lv' s) (l : 6 ≤ lv)
  (kem : ∀ m, ρ (.inr (.kem m)) = ρ' (.inr (.kem m))) (enc : ∀ a j, ρ (.inr (.enc a j)) = ρ' (.inr (.enc a j)))
include n kem
theorem like_kemOf (s' : Box' T) (m) : Like ρ ρ' id (kemOf lv s' m) (kemOf lv' s' m) := by
  have a := n.three; have b := three' n
  exact (Like.got _).both fun _ => Like.map (.ite (by omega) (fun _ => .up (by simp [cell, kem])) fun _ => by omega) fun _ => rfl
include l enc
theorem like_high (x : Op T) (px : ¬ Easy x) (nt : x ≠ .tries) : Like ρ ρ' id (act C' ld lv s x) (act C' ld lv' s x) := by
  have a := n.three; have b := three' n
  have l' : 6 ≤ lv' := (n.level 6 (by decide) (by decide)).1 l
  cases x
  case ek => exact (Like.must .rfl).both fun _ => (like_kemOf C' n kem ..).both fun _ => .pure rfl
  case dec => exact (Like.must .rfl).both fun _ => (like_kemOf C' n kem ..).both fun _ => .pure rfl
  case send =>
    refine (like_starOf s.sent _).both fun _ => (like_starOf s.sent _).both fun _ => (like_kemOf C' n kem ..).both fun _ =>
      (Like.must .rfl).both fun _ => ?_
    simp only [a, b, l, l', show 4 ≤ lv by omega, show 4 ≤ lv' by omega, ↓reduceIte]
    exact (Like.up (by simp [cell, enc])).both fun _ => (Like.up (via_draw _)).both fun _ => (Like.up (via_draw _)).both fun _ => .pure rfl
  case take =>
    refine (like_starOf s.sent _).both fun _ => (like_kemOf C' n kem ..).both fun _ => (Like.must .rfl).both fun _ => Like.map ?_ fun _ => rfl
    split
    · exact (Like.got _).both fun _ => .ite (by omega) (fun _ => .up (via_cell n id)) fun _ => by omega
    · exact .up (via_base n _)
  case tries => exact (nt rfl).elim
  all_goals exact (px trivial).elim
theorem high_like (h : Helps C' ρ ρ' lv lv' s s.sent) (x : Op T) (nt : x ≠ .tries) :
    (answer C' ld lv x s).via ρ = (answer C' ld lv' x s).via ρ' := by
  by_cases px : Easy x
  · have m : Near' (T := T) C' call call lv lv s := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, n.three, fun _ _ _ => .rfl⟩
    have e := answer_like C' ld m (act_like ld m (σ := s.sent) ⟨fun _ _ _ _ => like_refl _, fun _ _ _ _ _ _ _ => like_refl _,
      fun _ _ _ _ => like_refl _⟩ x px)
    rw [Kem.via_call, Kem.via_call] at e
    refine Eq.trans ?_ (answer_like C' ld n (act_like ld n h x px))
    rw [← Hop.via_map]; exact congrArg _ e.symm
  · have u := (like_high C' ld n l kem enc x px nt).run
    have r : (refuse C' ld lv s x).via ρ = (refuse C' ld lv' s x).via ρ' := by
      unfold refuse; split_ifs
      · rfl
      · exact via_fmap _ u
    cases x
    case ek => exact r
    case dec => exact r
    case send => exact r
    case take => exact r
    case tries => exact (nt rfl).elim
    all_goals exact (px trivial).elim
end
def withTries (h : (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)) (f : ℕ → Dig → OptionT (Prog Z V) (Option (Fin 64 × Pair))) :
    (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)
  | .tries, s => triesWith ld f s
  | x, s => h x s
theorem withTries_ne (h : (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)) (f) {x : Op T} (n : x ≠ .tries) (s) :
    withTries ld h f x s = h x s := by cases x <;> first | rfl | exact (n rfl).elim
theorem tries_eq (lv : ℕ) (s : Box' T) : answer C' ld lv .tries s = triesWith ld (fun m sid =>
    if 10 ≤ lv then up (sample (pieceLaw G (List.finRange 64))) else
      hidAt C' lv s (.piece sid C') (fun _ => m) 0 >>= fun r => triesOf C' r.1 sid (List.finRange 64) []) s := by
  change refuse C' ld lv s .tries = _
  unfold refuse triesWith
  by_cases c : s.lost ∨ s.won
  · rw [if_pos c, if_pos c]
  rw [if_neg c, if_neg c]
  simp only [act, starOf_eq, must]
  cases s.piece with
  | some _ => rw [if_neg (Option.some_ne_none _)]; rfl
  | none =>
  rw [if_pos rfl]
  cases starAt s ld with
  | none => rfl
  | some m =>
  cases s.seen with
  | none => rfl
  | some x =>
    have hg {β : Type} (a : β) : (got (some a) : Act T β) = pure a := rfl
    simp only [hg, pure_bind]
    have e (k : Option (Fin 64 × Pair) → Act T (Option (Fin 64) × Box' T)) :
        (if 10 ≤ lv then up (sample (pieceLaw G (List.finRange 64))) >>= k else
          hidAt C' lv s (.piece x.2.2.1 C') (fun _ => m) 0 >>= fun r => triesOf C' r.1 x.2.2.1 (List.finRange 64) [] >>= k) =
        (if 10 ≤ lv then up (sample (pieceLaw G (List.finRange 64))) else
          hidAt C' lv s (.piece x.2.2.1 C') (fun _ => m) 0 >>= fun r => triesOf C' r.1 x.2.2.1 (List.finRange 64) []) >>= k := by
      split_ifs <;> simp only [LawfulMonad.bind_assoc]
    rw [e, ← map_eq_pure_bind, OptionT.run_map, Functor.map_map]
    congr 1
    all_goals first | (funext r; cases r <;> rfl) | (split_ifs <;> first | rfl | omega)
theorem tries_ten (s : Box' T) : answer C' ld 10 .tries s = triesWith ld (fun _ _ => up (sample (pieceLaw G (List.finRange 64)))) s := by
  rw [tries_eq]; simp
theorem honest_lead {w : ℕ} (fit : Fit T C' ld w) : Honest ld := fun h => by
  have := List.find?_some fit.lead; simp only [decide_eq_true_eq] at this; exact this (fit.sub h)
theorem on_bad {I Q σ τ : Type} {R : Q → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    {l' : α → τ → Prog Z V Bool} (Rel : σ → τ → Prop) (bad : σ → Prop)
    (stay : ∀ x s, bad s → Leaves (fun r => bad r.2) (h x s)) (zero : ∀ a s, bad s → l a s = pure false)
    (first : ∀ g, Cpl (fixed g f) (fixed g f') fun a b => a.1 = b.1 ∧ Rel a.2 b.2)
    (step : ∀ g x s t, Rel s t → Cpl (fixed g (h x s)) (fixed g (h' x t)) fun a b => bad a.2 ∨ a.1 = b.1 ∧ Rel a.2 b.2)
    (last : ∀ g a s t, Rel s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    have z (p : Prog Q R α) : ∀ s, bad s → val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s = 0 := by
      induction p with
      | ret a => intro s b; rw [val_ret, zero a s b]; exact PMF.pure_apply_of_ne _ _ nofun
      | draw q k ih => intro s b; rw [val_draw]; simp [ih _ s b, avg]
      | ask x k ih =>
        intro s b; rw [val_ask]
        exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (Lifted.leaves_fixed g (stay x s b) r hr)).le).trans (avg_const ..).le) zero_le
    have v (p : Prog Q R α) : ∀ s t, Rel s t → val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s ≤
        val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) p t := by
      induction p with
      | ret a => intro s t e; rw [val_ret, val_ret]; exact last g a s t e
      | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
      | ask x k ih =>
        intro s t e; rw [val_ask, val_ask]
        refine step g x s t e _ _ fun a b c => ?_
        rcases c with c | c
        · rw [z _ _ c]; exact zero_le
        · rw [← c.1]; exact ih _ _ _ c.2
    exact (first g _ _ fun a b c => c.1 ▸ v _ _ _ c.2).trans le_self_add
  simpa [lazy_pure] using this
end Rime.Estimates.Repair.Still.Keygen.Prf
