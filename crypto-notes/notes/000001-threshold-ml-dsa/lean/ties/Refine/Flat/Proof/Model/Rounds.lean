import Refine.Flat.Proof.Model.Base
/-! # Rounds under a nonce of 16 bits each -/
noncomputable section
namespace Refine.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader Refine.Aggregate
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Tape
open Aggregate.Iop.Fields (K E2 E4 lam)
open Aggregate.Flat (grind tested)

section Trees
variable {A B C : Type}
theorem ret_bind (a : A) (q : A → Prot B) : (ret a).bind q = q a := rfl
theorem send_bind (M : Type) (k : M → Prot A) (q : A → Prot B) : (send M k).bind q = send M fun m => (k m).bind q := rfl
theorem draw_bind (M : Type) [Fintype M] [Nonempty M] (k : M → Prot A) (q : A → Prot B) :
    (draw M k).bind q = draw M fun m => (k m).bind q := rfl
theorem check_bind (b : Prop) [Decidable b] (k : Prot A) (q : A → Prot B) : (check b k).bind q = check b (k.bind q) := by
  unfold check; split <;> rfl
theorem ground_bind (gv : ℕ) (M : Type) [Fintype M] [Nonempty M] (k : M → Prot A) (q : A → Prot B) :
    (ground gv M k).bind q = ground gv M fun m => (k m).bind q := by
  simp only [ground, draw_bind, check_bind]
theorem prot_assoc (q : A → Prot B) (r : B → Prot C) : ∀ p : Prot A, (p.bind q).bind r = p.bind fun a => (q a).bind r
  | .done none => rfl
  | .done (some _) => rfl
  | .send M k => congrArg (send M) (funext fun m => prot_assoc q r (k m))
  | .chal M μ k => congrArg (chal M μ) (funext fun m => prot_assoc q r (k m))
theorem grind_check (gv : ℕ) (b : Prop) [Decidable b] (k : Prot A) : grind gv (check b k) = check b (grind gv k) := by
  unfold check; split <;> rfl
/-- A run of draws under its own nonce, word by word. -/
theorem walk_nonced {M : Type} [Fintype M] [Nonempty M] {gv : ℕ} (hg : gv ≠ 0) (k : M → Prot A) (d : Decode M)
    (hd : 1 + d.w ≤ 102) (ss : List Step) (gs : List ℕ) : walk (ground gv M k) (.draw (Decode.word.pair d) :: ss) (gv :: gs) =
      Ref.grind gv >>= fun _ => pull d >>= fun c => walk (k c) ss gs := by
  rw [walk_ground, ground_eq hg d hd, bind_assoc]
end Trees

/-- What follows a part of the model: rounds, with their steps and grinding values, and then a step. -/
structure Rest (A B : Type) : Type 1 where
  C : Type
  q : A → Prot C
  ss : List Step
  gs : List ℕ
  last : C → Act B

namespace Rest
variable {A B : Type} (c : Rest A B)
def go (a : A) : Act B := walk (c.q a) c.ss c.gs >>= c.last
/-- The part p on the steps ss, where each run of draws takes a nonce of 16 bits, and then the rest. -/
def after (p : Prot A) (ss : List Step) : Act B :=
  walk ((grind 16 p).bind c.q) (tested ss ++ c.ss) (List.replicate (rounds ss) 16 ++ c.gs) >>= c.last
theorem after_ret (a : A) : c.after (ret a) [] = c.go a := rfl
theorem after_send {M : Type} (k : M → Prot A) (d : Decode M) (ss : List Step) :
    c.after (send M k) (.msg d :: ss) = recv d >>= fun m => c.after (k m) ss := by
  unfold after
  rw [← bind_assoc]
  exact congrArg (· >>= c.last) (walk_send _ d _ _)
theorem after_check (b : Prop) [Decidable b] (p : Prot A) (ss : List Step) :
    c.after (check b p) ss = need b >>= fun _ => c.after p ss := by
  unfold after
  rw [grind_check, check_bind, walk_check, bind_assoc]
theorem after_draw {M : Type} [Fintype M] [Nonempty M] (k : M → Prot A) (d : Decode M) (hd : 1 + d.w ≤ 102) (ss : List Step) :
    c.after (draw M k) (.draw d :: ss) = (Ref.grind 16 >>= fun _ => pull d) >>= fun x => c.after (k x) ss := by
  unfold after
  rw [← ground_eq (by norm_num) d hd, ← bind_assoc, Ref.ground]
  refine congrArg (· >>= c.last) ((walk_chal _ _ (Decode.word.pair d) _ 16 _).trans ?_)
  simp only [bind_assoc, pure_bind, check_bind, walk_check]
  rfl
end Rest

variable {g : Cell Srt → Val} {A A' B : Type} {c : Rest A B} {P Q : Tx → Prop} {R : A' → B → Prop} {ss : List Step}

theorem tr_send {M X : Type} {d : Decode M} {a : Soft Tx X} {S : X → M → Prop} {k : X → Soft Tx A'} {k' : M → Prot A}
    (hr : Tr g P Fr S a (recv d)) (h : ∀ x m, S x m → Tr g Fr Q R (k x) (c.after (k' m) ss)) :
    Tr g P Q R (a >>= k) (c.after (send M k') (.msg d :: ss)) := by
  rw [Rest.after_send]; exact hr.bind h
theorem tr_draw {M X : Type} [Fintype M] [Nonempty M] {d : Decode M} {a : Soft Tx X} {S : X → M → Prop} {k : X → Soft Tx A'}
    {k' : M → Prot A} (hd : 1 + d.w ≤ 102) (hr : Tr g Fr Op S a (Ref.grind 16 >>= fun _ => pull d))
    (h : ∀ x m, S x m → Tr g Op Q R (k x) (c.after (k' m) ss)) :
    Tr g Fr Q R (a >>= k) (c.after (draw M k') (.draw d :: ss)) := by
  rw [Rest.after_draw _ _ _ hd]; exact hr.bind h
theorem tr_check {p q : Prop} [Decidable q] {k : Unit → Soft Tx A'} {k' : Prot A} (e : p ↔ q)
    (h : q → Tr g P Q R (k ()) (c.after k' ss)) : Tr g P Q R (Soft.need p >>= k) (c.after (check q k') ss) := by
  rw [Rest.after_check]; exact Tr.need e h
theorem tr_drawOne {k : E4 → Soft Tx A'} {k' : E2 → Prot A} (h : ∀ y, Tr g Op Q R (k (up y)) (c.after (k' y) ss)) :
    Tr g Fr Q R ((tapeOne g).drawE >>= k) (c.after (draw E2 k') (.draw (Decode.elem e2) :: ss)) :=
  tr_draw (by decide) tr_drawE_fresh fun _ y e => e ▸ h y
/-- Points and then the coin of a map, in one run. -/
theorem tr_drawMapped {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 40) {k : (ℕ → E4) → (E4 → E4) → Soft Tx A'}
    {k' : (Fin n → E2) × E2 → Prot A} (h : ∀ y, Tr g Op Q R (k (ups (point y.1)) (upLam y.2)) (c.after (k' y) ss)) :
    Tr g Fr Q R (many (tapeOne g).drawE n >>= fun y => (tapeOne g).drawMap >>= k y)
      (c.after (draw _ k') (.draw ((reads e2 n).pair (Decode.elem e2)) :: ss)) := by
  rw [Rest.after_draw _ _ _ (by rw [w_pair, w_reads, w_elem]; omega), pull_pair]
  simp only [← bind_assoc (Ref.grind 16)]
  simp only [bind_assoc _ _ (fun x => c.after (k' x) ss), pure_bind]
  exact (tr_drawEs_fresh h1).bind fun _ y e => tr_drawMap.bind fun _ z e' => e ▸ e' ▸ h (y, z)

theorem tr_two : Tr g P Fr (fun x y => x 0 = up y.1 ∧ x 1 = up y.2) ((tapeOne g).readEs 2) (recv (two e2)) :=
  tr_readEs _ rfl (by decide) fun _ => ⟨rfl, rfl⟩
theorem tr_three :
    Tr g P Fr (fun x y => x 0 = up y.1 ∧ x 1 = up y.2.1 ∧ x 2 = up y.2.2) ((tapeOne g).readEs 3) (recv (three e2)) :=
  tr_readEs _ rfl (by decide) fun _ => ⟨rfl, rfl, rfl⟩

variable (g c Q R) in
/-- The round form rnd of the listing tracks the form round of the model, whose message d reads. -/
def Forms {M : Type} (d : Decode M) (rnd : E4 → E4 → Soft Tx (E4 × E4)) (round : E2 → E2 → Prot (E2 × E2)) : Prop :=
  ∀ (p cl : E2) (k : E4 × E4 → Soft Tx A') (q : E2 × E2 → Prot A) (ss : List Step),
    (∀ o, Tr g Any Q R (k (up o.1, up o.2)) (c.after (q o) ss)) →
    Tr g Any Q R (rnd (up p) (up cl) >>= k) (c.after ((round p cl).bind q) (.msg d :: .draw (Decode.elem e2) :: ss))

theorem forms_plain : Forms g c Q R (two e2) (fun _ => (tapeOne g).plain) fun _ => plainRound := fun p cl k q ss h => by
  simp only [plain, plainRound, bind_assoc, pure_bind, send_bind, draw_bind, ret_bind]
  refine tr_send tr_two fun x m e => tr_drawOne fun y => ?_
  exact (h _).any.left (by simp only [e.1, e.2, map_add, map_mul])
theorem forms_diff : Forms g c Q R (two e2) (tapeOne g).eqDiff eqRoundDiff := fun p cl k q ss h => by
  simp only [eqDiff, eqRoundDiff, bind_assoc, pure_bind, send_bind, draw_bind, ret_bind]
  refine tr_send tr_two fun x m e => tr_drawOne fun y => ?_
  exact (h _).any.left (by simp only [e.1, e.2, map_add, map_mul])
/-- The cubic round as a round form. -/
def laneRound (cl : E2) : Prot (E2 × E2) := send (E2 × E2 × E2) fun m => draw E2 fun x => ret (laneStep 0 cl m x, x)
theorem forms_cubic : Forms g c Q R (three e2) (fun _ => (tapeOne g).cubic) fun _ => laneRound := fun p cl k q ss h => by
  simp only [cubic, laneRound, bind_assoc, pure_bind, send_bind, draw_bind, ret_bind]
  refine tr_send tr_three fun x m e => tr_drawOne fun y => ?_
  simpa only [e.1, e.2.1, e.2.2, laneStep, map_add, map_mul] using (h (laneStep 0 cl m y, y)).any
theorem sum_point {E F : Type} [Zero E] [AddCommMonoid F] {n : ℕ} (v : Fin n → E) (f : ℕ → E → F) :
    ∑ i ∈ range n, f i (point v i) = ∑ i : Fin n, f i (v i) := by
  rw [Finset.sum_range]
  exact sum_congr rfl fun i _ => by rw [point, dif_pos i.2]
theorem prod_point {E F : Type} [Zero E] [CommMonoid F] {n : ℕ} (v : Fin n → E) (f : ℕ → E → F) :
    ∏ i ∈ range n, f i (point v i) = ∏ i : Fin n, f i (v i) := by
  rw [Finset.prod_range]
  exact prod_congr rfl fun i _ => by rw [point, dif_pos i.2]
theorem forms_eq {d : ℕ} (h1 : 1 ≤ d) : Forms g c Q R (reads e2 d) ((tapeOne g).eqRound d) (Trees.eqRound d) :=
  fun p cl k q ss h => by
    simp only [Tape.eqRound, Trees.eqRound, bind_assoc, pure_bind, send_bind, draw_bind, ret_bind]
    refine tr_send (tr_reads h1) fun x m e => tr_drawOne fun y => ?_
    have e1 := sum_point m fun _ z => up z
    have e2 := sum_point m fun i z => up z * up y ^ (i + 1)
    exact (h _).any.left (by simp only [e, ups, e1, e2, map_add, map_mul, map_sum, map_pow])

/-- The steps of n rounds. -/
abbrev pairs {M : Type} (n : ℕ) (d : Decode M) : List Step := (List.range n).flatMap fun _ => [.msg d, .draw (Decode.elem e2)]

theorem tr_along {M : Type} {d : Decode M} {rnd round} (H : Forms g c Q R d rnd round)
    {k : E4 × (ℕ → E4) → Soft Tx A'} {q : E2 × (ℕ → E2) → Prot A}
    (h : ∀ o, Tr g Any Q R (k (up o.1, ups o.2)) (c.after (q o) ss)) : ∀ (ks : List ℕ) {n : ℕ}, ks.length = n → ∀ st,
    Tr g Any Q R (along rnd ks (up st.1, ups st.2) >>= k) (c.after ((overCoords round ks st).bind q) (pairs n d ++ ss))
  | [], _, rfl, st => by rw [along, pure_bind]; exact h st
  | a :: ks, _, rfl, st => by
    rw [along, overCoords, bind_assoc, prot_assoc, List.length_cons, pairs, flatMap_const_succ]
    exact H (st.2 a) st.1 _ _ _ fun o => (tr_along H h ks rfl (o.1, Function.update st.2 a o.2)).left (by rw [ups_update])

/-! ## The rounds of the zerocheck as round forms -/

theorem bool_plain : ∀ (ks : List ℕ) (st : E2 × (ℕ → E2)),
    boolRounds plainStep ks st = overCoords (fun _ => plainRound) ks st
  | [], _ => rfl
  | a :: ks, st => by
    simp only [boolRounds, overCoords, plainRound, send_bind, draw_bind, ret_bind, bool_plain ks, plainStep]
theorem bool_lane : ∀ (ks : List ℕ) (st : E2 × (ℕ → E2)),
    boolRounds laneStep ks st = overCoords (fun _ => laneRound) ks st
  | [], _ => rfl
  | a :: ks, st => by
    simp only [boolRounds, overCoords, laneRound, send_bind, draw_bind, ret_bind, bool_lane ks, laneStep]
theorem bool_diff (r : ℕ → E2) : ∀ (ks : List ℕ) (st : E2 × (ℕ → E2)), ks.Nodup → (∀ k ∈ ks, st.2 k = r k) →
    boolRounds (eqStep r) ks st = overCoords eqRoundDiff ks st
  | [], _, _, _ => rfl
  | a :: ks, st, hn, h => by
    simp only [boolRounds, overCoords, eqRoundDiff, send_bind, draw_bind, ret_bind, eqStep, h a List.mem_cons_self]
    refine congrArg _ (funext fun m => congrArg _ (funext fun x => bool_diff r ks _ hn.of_cons fun k hk => ?_))
    show Function.update st.2 a x k = _
    have hne : k ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ hk)
    rw [Function.update_of_ne hne, h k (List.mem_cons_of_mem _ hk)]

end Refine.Flat
