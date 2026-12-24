import Rime.Estimates.Repair.Model.Game
import Rime.Estimates.Repair.Proof.MoveLidBytes
import Rime.Proof.Game.RareAgree
open Common.Hop Rime.Model.Rarely
noncomputable section
namespace Rime.Estimates.Repair.Plain
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model (Until)
open Rime.Model.Rarely (xor_zero)
variable {G : Setting} {T : Signer G} {α β ι : Type}
def Zero : (z : Ora T) → z.Ans → Prop
  | .h (.pad _), r => ∃ k, k.val = 0 ∧ r k = 0
  | .h (.dealDraw _ (.opening _)), r => r = 0
  | .h (.image ..), r => ∃ k, r.2 k = 0
  | .h (.box ..), r => 0 < G.width ∧ ∀ k, k.val < 32 → r k = 0
  | _, _ => False
def Near (p q : Y T α) : Prop := Until Zero p.run q.run
theorem Near.refl (p : Y T α) : Near p p := Until.refl _
theorem Near.bind {p q : Y T α} {f f' : α → Y T β} (h : Near p q) (h' : ∀ a, Near (f a) (f' a)) : Near (p >>= f) (q >>= f') :=
  Until.bind (p := p.run) (q := q.run) h fun | some a => h' a | none => Until.refl _
theorem near_then {p : Y T α} {f f' : α → Y T β} (h' : ∀ a, Near (f a) (f' a)) : Near (p >>= f) (p >>= f') := (Near.refl p).bind h'
theorem until_on {Z : Type} {V : Z → Type} {bad : (z : Z) → V z → Prop} {P : α → Prop} {p : Prog Z V α} {f f' : α → Prog Z V β}
    (l : Leaves P p) (h : ∀ a, P a → Until bad (f a) (f' a)) : Until bad (p >>= f) (p >>= f') := by
  induction p with
  | ret a => exact h a l
  | draw q k ih => exact .draw q _ _ fun b => ih b (l b)
  | ask z k ih => exact .ask z _ _ fun r _ => ih r (l r)
theorem leaves_mapM (f : ι → Y T α) (l : List ι) : Leaves (fun o => ∀ x ∈ o, x.length = l.length) (l.mapM f).run := by
  induction l with
  | nil => exact fun x e => by cases e; rfl
  | cons i l ih =>
    rw [List.mapM_cons]
    refine leaves_bind (p := (f i).run) (leaves_true _) fun | none, _ => nofun | some a, _ => ?_
    exact leaves_bind (p := (l.mapM f).run) ih fun
      | none, _ => nofun
      | some y, u => fun x e => by cases e; exact congrArg (· + 1) (u y rfl)
theorem near_list {g : ι → Y T α} {l : List ι} {f f' : List α → Y T β} (h : ∀ x, x.length = l.length → Near (f x) (f' x)) :
    Near (l.mapM g >>= f) (l.mapM g >>= f') :=
  until_on (p := (l.mapM g).run) (leaves_mapM g l) fun | some x, u => h x (u x rfl) | none, _ => Until.refl _
theorem near_H {x : Point G} {f f' : x.Ans → Y T β} (h : ∀ a, ¬ Zero (T := T) (.h x) a → Near (f a) (f' a)) :
    Near (H x >>= f) (H x >>= f') := Until.ask (Ora.h x) _ _ h
theorem near_stream {gid q key j ct} {f f' : (Fin G.width → Key) → Y T β}
    (h : ∀ p a, ¬ Zero (T := T) (.h (.pad p)) a → Near (f a) (f' a)) :
    Near (stream gid q key j ct >>= f) (stream gid q key j ct >>= f') :=
  Until.ask (Ora.h (.wrap ..)) _ _ fun p _ => Until.ask (Ora.h (.pad p)) _ _ (h p)
theorem near_test {p : Prop} {f : Unit → Y T β} {q : Y T β} (hp : p) (h : Near (f ()) q) : Near (test p >>= f) q := by
  unfold test; rw [if_pos hp]; exact h
theorem near_mapM {f f' : ι → Y T α} (h : ∀ i, Near (f i) (f' i)) (l : List ι) : Near (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact Near.refl _
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => Near.refl _
theorem near_ite {c : Prop} [Decidable c] {p p' q q' : Y T α} (h : Near p p') (h' : Near q q') :
    Near (if c then p else q) (if c then p' else q') := by split_ifs; exacts [h, h']
theorem hide_ne {p} (y : List Key) {pad : Fin G.width → Key} (h : ¬ Zero (T := T) (.h (.pad p)) pad) : y = [] ∨ hide y pad ≠ y := by
  rcases y with _ | ⟨a, y⟩
  · exact .inl rfl
  refine .inr fun e => h ?_
  have n := congrArg List.length e
  rw [hide, List.length_zipWith, List.length_ofFn, List.length_cons] at n
  have w : 0 < G.width := by omega
  refine ⟨⟨0, w⟩, rfl, funext fun i => Model.Rarely.xor_zero (a := a i) ?_⟩
  have := congrArg (·[0]?) e
  simp only [hide, List.getElem?_zipWith, List.getElem?_ofFn, w, List.getElem?_cons_zero, dite_true, Option.some.injEq] at this
  refine Fin.ext ?_
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (show (a i).val ^^^ (pad ⟨0, w⟩ i).val < 256 from (xor a (pad ⟨0, w⟩) i).2)]
  exact congrArg (fun k : Key => (k i).val) this
theorem box_ne {s m} {l : List Key} (hl : l ≠ []) {o : B (32 * G.width)} (h : ¬ Zero (T := T) (.h (.box s m)) o) :
    xorBytes (flat l) o.bytes ≠ flat l := fun e => h <| by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have n := congrArg List.length e
  simp only [xorBytes, flat, List.flatMap_cons, B.bytes, List.length_zipWith, List.length_ofFn, List.length_append] at n
  refine ⟨by omega, fun k hk => Model.Rarely.xor_zero (a := a ⟨k, hk⟩) ?_⟩
  have := congrArg (·[k.val]?) e
  have u : (flat (a :: l))[k.val]? = some (a ⟨k, hk⟩) := by
    rw [flat, List.flatMap_cons, List.getElem?_append_left (by simpa [B.bytes] using hk), B.bytes, List.getElem?_ofFn, dif_pos hk]
  have v : o.bytes[k.val]? = some (o k) := by rw [B.bytes, List.getElem?_ofFn, dif_pos k.2]
  simp only [xorBytes, List.getElem?_zipWith, u, v, Option.some.injEq] at this
  exact this
theorem common_ne (pos : 1 ≤ G.t) (wide : G.t < G.n) (i j : Party G) : common i j ≠ [] := by
  obtain ⟨C, sub, c⟩ := exists_subset_card_eq (s := (univ : Finset (Party G)) \ {i, j}) (n := G.t - 1) (by
    have := card_le_two (a := i) (b := j)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
  have out (k) (h : k ∈ C) : k ≠ i ∧ k ≠ j := by simpa using sub h
  refine List.ne_nil_of_mem (a := ⟨C, c⟩) ?_
  simp only [common, held, List.mem_filter, decide_eq_true_eq]
  exact ⟨⟨Moves.Lidded.mem_parts _, fun h => (out i h).1 rfl⟩, fun h => (out j h).2 rfl⟩
theorem held_ne (pos : 1 ≤ G.t) (wide : G.t < G.n) (i : Party G) : held i ≠ [] := fun e =>
  common_ne pos wide i i (by rw [common, e]; rfl)
theorem length_mapM {f : ι → Option α} : ∀ {l : List ι} {x}, l.mapM f = some x → x.length = l.length
  | [], _, e => by cases e; rfl
  | i :: l, x, e => by
    rw [List.mapM_cons] at e
    obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, u, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; exact congrArg (· + 1) (length_mapM u)
variable (sound : ∀ x c m rnd s, G.W.identity.sign (G.W.identity.gen x).2 c m rnd = some s → G.W.identity.verify (G.W.identity.gen x).1 c m s)
  (pos : 1 ≤ G.t) (wide : G.t < G.n)
include sound in
theorem sign_eq : sign (T := T) = identitySign := by
  funext seed c m rnd
  refine congrArg (H (.identity seed) >>= ·) (funext fun x => ?_)
  cases e : G.W.identity.sign (G.W.identity.gen x).2 (context c) m.bytes rnd with
  | none => dsimp only; rw [e]; rfl
  | some s => dsimp only; rw [e]; change _ = test _ >>= _; rw [test, if_pos (sound _ _ _ _ _ e)]; rfl
theorem near_two (p seed i a b c d f r) :
    Near (Run.step (T := T) p seed i (.two a b c d f) (.two r)) (step p seed i (.two a b c d f) (.two r)) := by
  rw [Run.step, step]
  iterate 6 refine near_then fun _ => ?_
  refine near_then fun ⟨rho, sid⟩ => near_then fun _ => Near.bind (near_mapM (fun j => ?_) _) fun _ => ?_
  · refine near_then fun m => ?_
    rcases G.W.kem.enc (r j).1.ek m with ⟨enc, key⟩
    exact near_then fun _ => near_then fun y => near_H fun _ n => near_test (hide_ne y n) (Near.refl _)
  · refine near_then fun _ => near_then fun _ => near_ite (Near.refl _) ?_
    exact near_H fun _ n => near_H fun ⟨_, _⟩ n' => near_test ⟨n, fun k z => n' ⟨k, z⟩⟩ (Near.refl _)
include sound pos wide
theorem near_four (p seed i a b c d f g j k l m r) : Near (Run.step (T := T) p seed i (.four a b c d f g j k l m) (.four r))
    (step p seed i (.four a b c d f g j k l m) (.four r)) := by
  rw [Run.step, step, sign_eq sound]
  iterate 7 refine near_then fun _ => ?_
  refine near_list fun x e => near_then fun _ => near_H fun _ n => near_then fun _ => near_then fun _ => near_test ?_ (Near.refl _)
  exact box_ne (fun u => held_ne pos wide i (List.length_eq_zero_iff.1 (by rw [← e, u]; rfl))) n
theorem near_step (p seed i a r) : Near (Run.step (T := T) p seed i a r) (step p seed i a r) := by
  cases a <;> cases r
  case one.one => rw [Run.step, step, sign_eq sound]; exact Near.refl _
  case two.two => exact near_two ..
  case four.four => exact near_four sound pos wide ..
  all_goals exact Near.refl _
omit sound in
theorem near_give (seed gid q) (a : Held G) (ek) : Near (Repair.give (T := T) seed gid q a ek) (give seed gid q a ek) := by
  unfold Repair.give give
  refine near_then fun _ => near_then fun m => ?_
  rcases G.W.kem.enc ek m with ⟨ct, key⟩
  refine near_stream fun _ _ n => near_test ((hide_ne _ n).resolve_left ?_) (Near.refl _)
  exact fun e => common_ne pos wide _ _ (List.map_eq_nil_iff.1 e)
omit sound pos wide in
theorem near_rebox (seed gid q P) {x : List Key} (hx : x ≠ []) : Near (Repair.rebox (T := T) seed gid q P x) (rebox seed gid q P x) :=
  near_then fun _ => near_H fun _ n => near_then fun _ => near_then fun _ => near_test (box_ne hx n) (Near.refl _)
omit pos wide in
theorem away_eq (seed) (x : Away G) : away (T := T) seed x = x.answer seed := by
  cases x
  case run | reopen => rfl
  all_goals rw [away, Away.answer, sign_eq sound]
variable [Caps]
theorem alike (x : Call T) (s : State T) : Until Zero (Repair.answer x s) (answer x s) := by
  cases x with
  | step m r =>
    rw [Repair.answer.eq_def, answer.eq_def]; dsimp only
    rcases s.description with _ | p <;> rcases s.runs[m]? with _ | ⟨i, _ | a⟩ <;> try exact Until.refl _
    exact Until.bind (near_step sound pos wide ..) fun _ => Until.refl _
  | away i x => rw [Repair.answer.eq_def, answer.eq_def]; dsimp only; rw [away_eq sound]; exact Until.refl _
  | give n q ek =>
    rw [Repair.answer.eq_def, answer.eq_def]; dsimp only
    rcases s.signers[n]? with _ | ⟨g, a⟩ <;> rcases s.homes[n]? with _ | h <;> try exact Until.refl _
    dsimp only
    generalize (if Honest q then _ else _ : Option (List (Gift G))) = o
    cases o
    · exact Until.refl _
    · exact Until.bind (near_give pos wide ..) fun _ => Until.refl _
  | take k r q l =>
    rw [Repair.answer.eq_def, answer.eq_def]; dsimp only
    refine Until.bind (?_ : Near _ _) fun _ => Until.refl _
    iterate 8 refine near_then fun _ => ?_
    cases e : found q _ with
    | some x =>
      have : x ≠ [] := fun u => held_ne pos wide q (List.length_eq_zero_iff.1 (by rw [← length_mapM e, u]; rfl))
      exact Until.bind (Until.bind (near_rebox _ _ _ _ this) fun _ => Until.refl _) fun _ => Until.refl _
    | none => exact Near.refl _
  | _ => exact Until.refl _
end Rime.Estimates.Repair.Plain
