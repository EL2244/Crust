import Refine.Freshet.Statement.Prepare.Linked
import Refine.Freshet.Proof.Links.Top
import Refine.Freshet.Proof.Links.Priced
import Refine.Freshet.Proof.Carry.Opened
/-! # The calls of the reductions -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Prog.Calls
variable {α : Type} {o : Call Y → Bool} {g : Group} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {t : Kept Y}

/-- The mark o on the calls of the vault. -/
def lifted {Q : Type} (o : Call Y → Bool) : Q ⊕ Call Y → Bool := Sum.elim (fun _ => false) o
theorem up_calls (p : Below Y α) : (up p).Calls (lifted o) 0 :=
  (via (o := fun _ => false) (o' := lifted o) (k := 0) (fun _ => call_zero rfl _) (Prog.Calls.none p 0)).mono le_rfl
theorem keep_calls {x : Call Y} {w} (h : (o x).toNat ≤ w) : (keep x).Calls (lifted o) w := (Prog.Calls.call _).mono h
/-- The most marks on a draw, on a dealing or its seal, on a seal that was taken, on a tag or test, and on a guess. -/
structure Weights (o : Call Y → Bool) (a b c e : ℕ) : Prop where
  (life : ∀ r, (o (.life r)).toNat ≤ a) (keys : ∀ κ l r, (o (.keys κ l r)).toNat ≤ a) (deal : ∀ κ l s f k m, (o (.send κ l s f)).toNat + (o (.«seal» k m)).toNat ≤ b)
  (sealed : ∀ k m s, o (.sealed k m s) = false) (tag : ∀ u s d, (o (.tag u s d)).toNat ≤ c) (test : ∀ u s d x, (o (.test u s d x)).toNat ≤ c) (guess : ∀ x, (o (.guess x)).toNat ≤ e)
variable {a b c e : ℕ} (W : Weights o a b c e)
include W
theorem Weights.covers (x : Local) (y : Ask) : (covers g κ l R t x y).Calls (lifted o)
    (a * (Move.draws (.ask κ l y)).toNat + b * (Move.deals (.ask κ l y)).toNat + 2 * Y.s.n * c) := by
  have turn (k s j d x) : (turned κ l k s j d x).Calls (lifted o) c := Prog.Calls.ite (keep_calls (W.test ..)).map (Prog.Calls.pure _ _)
  have out (k d) : (tagsOut κ l k d).Calls (lifted o) (Y.s.n * c) := by
    refine (Prog.Calls.each fun _ => ?_).map
    split_ifs; exacts [trivial, trivial, keep_calls (W.tag ..)]
  have tells (v f) (h : ∀ r, Prog.Calls (lifted o) (f r) (Y.s.n * c)) : (Served.says v f).Calls (lifted o) (Y.s.n * c) := by
    unfold Served.says; split; exacts [(h _).map, trivial]
  have two : 2 * Y.s.n * c = Y.s.n * c + Y.s.n * c := by ring
  unfold Links.covers
  split
  · exact (keep_calls (W.life _)).map.mono (by simp [Move.draws, Move.deals])
  · refine Prog.Calls.map ?_
    unfold joinsMasked
    split
    · trivial
    · exact Prog.Calls.ite (Prog.Calls.pure _ _) ((keep_calls (W.keys ..)).bind_le (b := 0) (fun _ => trivial) (by simp [Move.draws, Move.deals]))
  · cases forgedJoin g t _ _ with
    | some _ => trivial
    | none =>
      show Prog.Calls _ (dealsMasked ..) _
      unfold dealsMasked
      split
      · trivial
      refine ⟨le_trans (Nat.le_add_right ..) ((W.deal _ _ _ _ [] []).trans (by simp [Move.deals, Move.draws])), fun w => Prog.Calls.ite (Prog.Calls.pure _ _) ((up_calls _).bind_le (fun u => ?_) (Nat.zero_add _).le)⟩
      split
      · exact (up_calls _).bind_le (fun _ => (keep_calls (Nat.le_sub_of_add_le' ((W.deal ..).trans (by simp [Move.deals, Move.draws])))).map) (Nat.zero_add _).le
      · trivial
  · exact (keep_calls (w := 0) (by rw [W.sealed]; rfl)).bind_le (fun _ => (up_calls _).map) (Nat.zero_le _)
  · exact (up_calls _).bind_le (b := Y.s.n * c) (fun v => by split; exacts [tells _ _ fun _ => (out ..).map, trivial]) (by omega)
  · exact (up_calls _).bind_le (b := Y.s.n * c) (fun v => by split; exacts [tells _ _ fun _ => (out ..).map, trivial]) (by omega)
  · exact (Prog.Calls.each fun _ => turn ..).map.bind_le (fun _ => (up_calls _).bind fun _ => tells _ _ fun _ => (Prog.Calls.each fun _ => Prog.Calls.ite (Prog.Calls.pure _ _) (keep_calls (W.tag ..)).map).map) (by omega)
  · exact (Prog.Calls.each fun _ => turn ..).map.bind_le (fun _ => up_calls _) (by omega)
  · exact (Prog.Calls.each fun _ => Prog.Calls.ite (turn ..).map (Prog.Calls.pure _ _)).map.bind_le (fun _ => up_calls _) (by omega)
  · exact (up_calls _).mono (Nat.zero_le _)
theorem Weights.user {A : Adversary Y} {q n u D S : ℕ} (hc : Counted A q n u) (hs : Started A D S) : (toVault A).Calls (lifted o) (a * D + b * S + 2 * Y.s.n * c * n + e * u) := by
  refine sample_bind fun r => (Prog.Calls.each fun _ => Prog.Calls.sample _ 0).bind_le (fun k => Prog.Calls.map ?_) (by rw [Nat.mul_zero, Nat.zero_add])
  have one := serve_sum (o' := lifted o) (Finset.univ : Finset (Fin 4)) ![Move.draws, Move.deals, Move.isSent, Move.isGuess] ![a, b, 2 * Y.s.n * c, e]
    (h := masked r fun j => (k j).1) (fun y t => ?_) (p := A (r, fun j => (k j).1)) (m := ![D, S, n, u]) (fun i _ => by
      fin_cases i; exacts [(hs _).1, (hs _).2, (hc _).2.1, (hc _).2.2]) .start
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at one
    refine (serve (k := 1) (fun x m => ?_) one _).mono (one_mul _).le
    rcases x with (y | y) | x
    · exact via (k := 0) (fun z => by cases z; exacts [call_zero rfl _, trivial]) (Prog.Calls.none _ 0)
    · exact (Prog.Calls.sample _ _).map
    · exact ((Prog.Calls.call _).mono (one_mul _).ge).map
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  cases y <;> try exact (up_calls _).mono (Nat.zero_le _)
  · rw [masked]
    split
    · exact Prog.Calls.ite (Prog.Calls.pure _ _) (sample_bind fun R => (W.covers ..).bind_le (b := 0) (fun v => Prog.Calls.ite (Prog.Calls.pure _ _) (up_calls _).map) (by simp [Move.isSent]))
    · trivial
  · exact (keep_calls (W.guess _)).map.mono (by simp [Move.isGuess])
omit W
section Tables
variable {p : Dealing.Move Y.G ⊕ Party Y × Bytes → Bool} {wH wM wS : ℕ} (V : Count.Weighs p wH wM wS)
theorem up_left {q : Below Y α} {n} (h : q.Calls p n) : (up q).Calls (Sum.elim p fun _ => false) n :=
  (via (o' := Sum.elim p fun _ => false) (k := 1) (fun _ => (Prog.Calls.call _).mono (one_mul _).ge) h).mono (one_mul _).le
theorem keep_left (x : Call Y) : (keep x).Calls (Sum.elim p fun _ => false) 0 := call_zero rfl _
include V
theorem covers_left (x : Local) (y : Ask) : (covers g κ l R t x y).Calls (Sum.elim p fun _ => false) (Count.each Y wH wM) := by
  have zero {n : ℕ} {β : Type} {f : Fin n → Above Y β} (h : ∀ i, (f i).Calls (Sum.elim p fun _ => false) 0) : (Common.each n f).Calls (Sum.elim p fun _ => false) 0 := Prog.Calls.each h
  have turn (k s j d x) : (turned κ l k s j d x).Calls (Sum.elim p fun _ => false) 0 := Prog.Calls.ite (keep_left _).map (Prog.Calls.pure _ _)
  have out (k d) : (tagsOut κ l k d).Calls (Sum.elim p fun _ => false) 0 := by
    refine (zero fun _ => ?_).map
    split_ifs; exacts [trivial, trivial, keep_left _]
  have tells (v f) (h : ∀ r, Prog.Calls (Sum.elim p fun _ => false) (f r) 0) : (Served.says v f).Calls (Sum.elim p fun _ => false) 0 := by
    unfold Served.says; split; exacts [(h _).map, trivial]
  unfold Links.covers
  split
  · exact (keep_left _).map.mono (Nat.zero_le _)
  · refine Prog.Calls.map ?_
    unfold joinsMasked
    split
    · trivial
    · exact Prog.Calls.ite (Prog.Calls.pure _ _) ((keep_left _).bind_le (b := 0) (fun _ => trivial) (Nat.zero_le _))
  · cases forgedJoin g t _ _ with
    | some _ => trivial
    | none =>
      show Prog.Calls _ (dealsMasked ..) _
      unfold dealsMasked
      split
      · trivial
      refine (keep_left _).bind_le (b := wM + (wM + 0)) (fun w => Prog.Calls.ite (Prog.Calls.pure _ _) ((up_left (V.ask ..)).bind fun u => ?_)) (by unfold Count.each; rw [add_mul _ 2]; omega)
      split
      · exact (up_left (V.ask ..)).bind fun _ => (keep_left _).map
      · trivial
  · exact (keep_left _).bind_le (fun _ => (up_left (V.serves ..)).map) (Nat.zero_add _).le
  · exact (up_left (V.serves ..)).bind_le (b := 0) (fun v => by split; exacts [tells _ _ fun _ => (out ..).map, trivial]) le_rfl
  · exact (up_left (V.serves ..)).bind_le (b := 0) (fun v => by split; exacts [tells _ _ fun _ => (out ..).map, trivial]) le_rfl
  · exact (zero fun _ => turn ..).map.bind_le (fun _ => (up_left (V.serves ..)).bind fun _ => tells _ _ fun _ =>
      (zero fun _ => Prog.Calls.ite (Prog.Calls.pure _ _) (keep_left _).map).map) (Nat.zero_add _).le
  · exact (zero fun _ => turn ..).map.bind_le (fun _ => up_left (V.serves ..)) (Nat.zero_add _).le
  · exact (zero fun _ => Prog.Calls.ite (turn ..).map (Prog.Calls.pure _ _)).map.bind_le (fun _ => up_left (V.serves ..)) (Nat.zero_add _).le
  · exact up_left (V.serves ..)
theorem masked_left {A : Adversary Y} {q n u : ℕ} (hc : Counted A q n u) (r pub) :
    ((A (r, pub)).serve (masked r pub) .start).Calls (Sum.elim p fun _ => false) (2 * wH * q + (Count.each Y wH wM + wS) * n) := by
  have one := serve_sum (o' := Sum.elim p fun _ => false) (Finset.univ : Finset (Fin 2)) ![Move.isPoint, Move.isSent] ![2 * wH, Count.each Y wH wM + wS]
    (h := masked r pub) (fun y t => ?_) (p := A (r, pub)) (m := ![q, n]) (fun i _ => by fin_cases i; exacts [(hc _).1, (hc _).2.1]) .start
  · simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using one
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases y <;> try exact up_left (V.relay ..)
  · rw [masked]
    split
    · exact Prog.Calls.ite (Prog.Calls.pure _ _) (sample_bind fun R => (covers_left V ..).bind_le (b := wS)
        (fun v => Prog.Calls.ite (Prog.Calls.pure _ _) (up_left (V.signed _)).map) (by simp [Move.isSent]))
    · trivial
  · exact (keep_left _).map.mono (Nat.zero_le _)
omit V
theorem user_left {A : Adversary Y} {q n u : ℕ} (hc : Counted A q n u) : (toVault A).Calls (·.isLeft) (hashes Y q n + moves Y n * (Y.G.perMove + 4)) := by
  refine sample_bind fun r => (Prog.Calls.each fun _ => Prog.Calls.sample _ 0).bind_le (fun k => Prog.Calls.map ?_) (by rw [Nat.mul_zero, Nat.zero_add])
  have h1 := masked_left (p := Sum.elim Dealing.Move.isHash fun _ => false) (wH := 1) (wM := 0) (wS := 0) ⟨fun y => by cases h : y.isHash <;> simp [h], fun _ => le_rfl⟩ hc r fun j => (k j).1
  have h2 := masked_left (p := Sum.elim (!Dealing.Move.isHash ·) fun _ => false) (wH := 0) (wM := 1) (wS := 0) ⟨fun y => by cases h : y.isHash <;> simp [h], fun _ => le_rfl⟩ hc r fun j => (k j).1
  refine (serve_sum (Finset.univ : Finset (Fin 2)) ![Sum.elim (Sum.elim Dealing.Move.isHash fun _ => false) fun _ => false,
    Sum.elim (Sum.elim (!Dealing.Move.isHash ·) fun _ => false) fun _ => false] ![1, Y.G.perMove + 4] (fun x m => ?_) (m := ![_, _])
    (fun i _ => by fin_cases i; exacts [h1, h2]) _).mono ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases x with (y | y) | x
    · have := via (o' := fun x : Point Y.G ⊕ Call Y => x.isLeft) (k := 1) (g := fun z => (call (R := Two Point.Ans Call.Reply) (.inl z) : User Y _ _ _))
        (fun _ => Prog.Calls.call _) (Met.host_calls r y m)
      rw [via_via] at this
      refine Prog.Calls.mono (by rw [lower]; convert this using 2; funext z; cases z <;> rfl) (by cases h : y.isHash <;> simp [h])
    · exact (Prog.Calls.sample _ _).map
    · exact (call_zero rfl _).map
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hashes, moves, Count.each]
    nlinarith [Nat.zero_le Y.G.perMove]
end Tables
section Games
variable {Q Q' σ : Type} {V : Q → Type} {V' : Q' → Type}
theorem ideal_calls (o : Q → Bool) (x : Call Y) (u n) : (drawn (R := V) ideal x u).Calls o n := by
  obtain ⟨v, L⟩ := u
  cases x <;> simp only [drawn, vault] <;> first | trivial | exact fun _ => trivial | (split <;> first | trivial | exact fun _ => trivial)
theorem beside_calls {o' : Q ⊕ Q' → Bool} (z : ∀ z, o' (.inl z) = false) {h : (x : Call Y) → σ → Prog (Q ⊕ Q') (Two V V') (x.Reply × σ)}
    (hh : ∀ x s, (h x s).Calls o' (o x).toNat) {B : User Y Q V Unit} {n} (hB : B.Calls (lifted o) n) (s) : (B.serve (beside h) s).Calls o' n :=
  (serve (k := 1) (fun x s => by cases x; exacts [(call_zero (z _) _).map, (hh ..).mono (one_mul _).ge]) hB s).mono (one_mul _).le
theorem beside_left {h : (x : Call Y) → σ → Prog (Q ⊕ Q') (Two V V') (x.Reply × σ)} (hh : ∀ x s, (h x s).Calls (·.isLeft) 0) {B : User Y Q V Unit} {n}
    (hB : B.Calls (·.isLeft) n) (s) : (B.serve (beside h) s).Calls (·.isLeft) n :=
  (serve (k := 1) (fun x s => by cases x; exacts [(Prog.Calls.call _).map, hh ..]) hB s).mono (one_mul _).le
theorem linking_left (b j i ek ct) (x : Call Y) (u) : (linking (R := V) b j i ek ct x u).Calls (·.isLeft) 0 := by
  obtain ⟨u, p⟩ := u
  cases x <;> simp only [linking] <;> try exact (ideal_calls ..).map
  · exact Prog.Calls.ite (ideal_calls ..).map (ideal_calls ..).map
  · exact Prog.Calls.ite ((Prog.Calls.ite (call_zero rfl 0) (Prog.Calls.pure _ _)).bind fun _ => (ideal_calls _ _ _ 0).map) (ideal_calls ..).map
  · exact Prog.Calls.ite (call_zero rfl _).map (ideal_calls ..).map
  · exact Prog.Calls.ite (call_zero rfl _).map (ideal_calls ..).map
  · exact (call_zero rfl 0).bind fun _ => (ideal_calls _ _ _ 0).map
theorem draw_once (B : User Y Q V α) (k : ℕ) (u : Drawing Y) : (B.serve (beside (drawn fun c rest => if c < k then ideal c rest else if c = k then
    call (R := Two V fun _ => Val Y) (.inr rest) else (expand Y · rest) <$> sample (unif _))) u).Calls (·.isRight) (if u.2.length ≤ k then 1 else 0) := by
  induction B using Prog.induction_do generalizing u with
  | hp x => trivial
  | hs β l f ih => exact fun b => ih b u
  | hc x f ih =>
    obtain ⟨v, L⟩ := u
    have more (r v' w) := (ih r (v', L ++ [w])).mono (show _ ≤ if L.length ≤ k then 1 else 0 by simp only [List.length_append, List.length_singleton]; split <;> split <;> omega)
    have last (r v' w) (e : L.length = k) := (ih r (v', L ++ [w])).mono (show _ ≤ 0 by simp [e])
    rw [serve_seq, serve_call]
    rcases x with z | x
    · exact ⟨Nat.zero_le _, fun r => ih r (v, L)⟩
    rcases x.kinds with p | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · rw [beside, drawn_plain p, bind_map_left]
      have := ideal_calls (V := Two V fun _ => Val Y) (fun x : Q ⊕ Bytes => x.isRight) x (v, L) 0
      rw [drawn_plain p] at this
      exact this.of_map.bind_le (fun r => ih r.1 (r.2, L)) (Nat.zero_add _).le
    · simp only [beside, drawn]
      by_cases c : L.length < k
      · rw [if_pos c]; exact fun _ => more ..
      by_cases d : L.length = k
      · rw [if_neg c, if_pos d, if_pos d.le]; exact ⟨le_rfl, fun _ => last _ _ _ d⟩
      · rw [if_neg c, if_neg d]; exact fun _ => more ..
    · simp only [beside, drawn]
      by_cases had : (v.seeds ‹_› ‹_›).isSome
      · rw [if_pos had]; exact ih _ (v, L)
      rw [if_neg had]
      by_cases c : L.length < k
      · rw [if_pos c]; exact fun _ => more ..
      by_cases d : L.length = k
      · rw [if_neg c, if_pos d, if_pos d.le]; exact ⟨le_rfl, fun _ => last _ _ _ d⟩
      · rw [if_neg c, if_neg d]; exact fun _ => more ..
theorem linking_calls {o' : Q ⊕ Tag → Bool} (h : (∀ s i l, o' (.inr (.name s i l)) = false) ∧ (∀ e s d, o' (.inr (.tag s d)) = o (.tag e s d)) ∧
    (∀ e s d x, o' (.inr (.test s d x)) = o (.test e s d x)) ∧ ∀ x, o' (.inr (.guess x)) = o (.guess x)) (b j i ek ct) (x : Call Y) (u) :
    (linking (R := V) b j i ek ct x u).Calls o' (o x).toNat := by
  obtain ⟨u, p⟩ := u
  cases x <;> simp only [linking] <;> try exact (ideal_calls ..).map
  · exact Prog.Calls.ite (ideal_calls ..).map (ideal_calls ..).map
  · exact Prog.Calls.ite ((Prog.Calls.ite (call_zero (h.1 ..) 0) (Prog.Calls.pure _ _)).bind_le (fun _ => (ideal_calls ..).map) (Nat.zero_add _).le) (ideal_calls ..).map
  · exact Prog.Calls.ite ((Prog.Calls.call _).mono (by rw [h.2.1])).map (ideal_calls ..).map
  · exact Prog.Calls.ite ((Prog.Calls.call _).mono (by rw [h.2.2.1])).map (ideal_calls ..).map
  · exact ((Prog.Calls.call _).mono (by rw [h.2.2.2])).bind_le (a := (o (.guess _)).toNat) (fun _ => (ideal_calls _ _ _ 0).map) le_rfl
end Games
omit [Lock] in
theorem linkCalls : LinkCalls := by
  intro _ Y A q n u D S hc hs B N
  refine ⟨fun j i => ?_, fun j i => ?_⟩
  · have lk (b ek ct) : (linked B b j i ek ct).Calls (·.isLeft) N := (beside_left (linking_left b j i ek ct) (user_left hc) _).map
    refine ⟨(beside_left (fun x ⟨v, L⟩ => ?_) (user_left hc) _).map, fun pk => (beside_left (fun x s => Prog.Calls.ite (ideal_calls ..).map ?_) (user_left hc) _).map,
      fun x => (via (k := 1) (o := fun _ => true) (o' := fun x : Point Y.G ⊕ Option Bytes => x.isLeft) (fun _ => Prog.Calls.call _) (Prog.Calls.map ((serve (k := 1) (fun y s => ?_) (lk true x.1 x.2.1) _).mono (one_mul _).le))).mono (one_mul _).le,
      fun b => ?_⟩
    rotate_right
    · have get (c r) : Prog.Calls (fun x : Point Y.G ⊕ Bytes => x.isLeft) (if c < j then ideal c r else if c = j then call (R := Two Point.Ans fun _ : Bytes => Val Y) (.inr r)
          else (expand Y · r) <$> sample (unif Dig)) 0 := by split_ifs; exacts [fun _ => trivial, call_zero rfl _, fun _ => trivial]
      rcases x.kinds with p | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · rw [drawn_plain p, ← drawn_plain p ideal]; exact ideal_calls ..
      · exact (get ..).map
      · exact Prog.Calls.ite (Prog.Calls.pure _ _) (get ..).map
    · obtain ⟨w, f⟩ := s
      cases x <;> simp only [sealing] <;> first | trivial | exact (ideal_calls ..).map | exact Prog.Calls.ite (Prog.Calls.pure _ _) (ideal_calls ..).map |
        exact Prog.Calls.ite (call_zero rfl _).map (ideal_calls ..).map
    · rcases y with z | _ | _ | _ | _ <;> first | trivial | exact (Prog.Calls.call _).map
    · unfold toTags; split
      exacts [fun _ _ => lk true _ _, lk false _ _]
  have tg {o : Call Y → Bool} {o' : Point Y.G ⊕ Tag → Bool} {m} (z : ∀ z, o' (.inl z) = false) (h : (∀ s i l, o' (.inr (.name s i l)) = false) ∧ (∀ e s d, o' (.inr (.tag s d)) = o (.tag e s d)) ∧
      (∀ e s d x, o' (.inr (.test s d x)) = o (.test e s d x)) ∧ ∀ x, o' (.inr (.guess x)) = o (.guess x)) (hB : B.Calls (lifted o) m) (b) : (toTags B b j i).Calls o' m := by
    have this (b ek ct) : (linked B b j i ek ct).Calls o' m := (beside_calls z (linking_calls h b j i ek ct) hB _).map
    unfold toTags; split
    exacts [fun _ _ => this true _ _, this false _ _]
  refine ⟨(draw_once B j _).map.mono (by split <;> omega), fun pk => Prog.Calls.map (beside_calls (o := fun | .«seal» .. => true | _ => false) (fun _ => rfl) (fun x s => ?_)
    ((Weights.user (a := 0) (b := 1) (c := 0) (e := 0) (by constructor <;> intros <;> first | rfl | exact le_rfl) hc hs).mono (by simp)) _),
    fun x => via (k := 0) (fun _ => call_zero rfl _) (Prog.Calls.none _ 0), fun b => ⟨tg (o := fun | .tag .. | .test .. => true | _ => false) (fun _ => rfl)
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩ ((Weights.user (a := 0) (b := 0) (c := 1) (e := 0) (by constructor <;> intros <;> first | rfl | exact le_rfl) hc hs).mono (by simp)) b,
      tg (o := fun | .guess _ => true | _ => false) (fun _ => rfl) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
        ((Weights.user (a := 0) (b := 0) (c := 0) (e := 1) (by constructor <;> intros <;> first | rfl | exact le_rfl) hc hs).mono (by simp)) b⟩⟩
  refine Prog.Calls.ite (ideal_calls ..).map ?_
  obtain ⟨w, f⟩ := s
  cases x <;> simp only [sealing] <;> first | trivial | exact (ideal_calls ..).map | exact Prog.Calls.ite (Prog.Calls.pure _ _) (ideal_calls ..).map | exact Prog.Calls.ite (call_one _).map (ideal_calls ..).map
omit [Lock] in
theorem failedLinks : FailedLinks := by
  intro _ Y E A q n u D S γ ok hc hs hγ
  have L := ok.lengths
  have seen {o : Call Y → Bool} {o' : Point Y.G ⊕ Call Y → Bool} {m} (h : (toVault A).Calls (lifted o) m) (e : ∀ x, o' x = lifted o x) : (toVault A).Calls o' m := funext e ▸ h
  refine (vaulted Y E A q n u ok hc).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (priced Y _ _ _ _ D S u γ ⟨L.1, L.2, L.3, L.4, L.5, L.6, L.7, L.8⟩ hγ
    (seen (o := fun x => Call.draws (Q := Unit) (.inr x)) ((Weights.user (a := 1) (b := 0) (c := 0) (e := 0) ?_ hc hs).mono (by simp)) ?_)
    (seen (o := fun x => Call.sends (Q := Unit) (.inr x)) ((Weights.user (a := 0) (b := 1) (c := 0) (e := 0) ?_ hc hs).mono (by simp)) ?_)
    (seen (o := fun x => Call.guesses (Q := Unit) (.inr x)) ((Weights.user (a := 0) (b := 0) (c := 0) (e := 1) ?_ hc hs).mono (by simp)) ?_)))))
  all_goals first | (constructor <;> intros <;> first | rfl | exact le_rfl) | (rintro (_ | x); rfl; cases x <;> rfl)
omit [Lock] in
theorem secureLinked : SecureLinked := by
  intro _ Y E A m q n u D S γ ok hc hs hγ hm hq hn U1 hU w mem hw εM εS εH εI εG εO εK δ εT C B W hM hS hC hH H0 hI hδ hD
  have g0 : 0 ≤ γ := (Env.pr_nonneg _ _).trans (hγ.1 [])
  have ids : ∑ i, Y.scheme.euf World.rom.env (toForger E A i) ≤ Y.s.n * εI := (Finset.sum_le_sum fun i _ => hI i).trans_eq (by simp)
  have pr : price B W D S u γ ≤ D * (εG + εO + Y.s.n * (εK + δ + 2 * εT)) + D ^ 2 * γ + S * Y.s.n * u * (γ + 1 / 2 ^ 256) := by
    refine add_le_add (add_le_add ((Finset.sum_le_sum fun j hj => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])) le_rfl) le_rfl
    obtain ⟨h1, h2, h3⟩ := hD j (Finset.mem_range.1 hj)
    refine add_le_add (add_le_add h1 h2) ((Finset.sum_le_sum fun i _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    linarith [(h3 i).1, (h3 i).2 true, (h3 i).2 false]
  have met : (((hashes Y q n + moves Y n * (Y.G.perMove + 4) : ℕ) : ℝ) + 1) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 254 := by
    have κ₀ : Fin Y.U := ⟨0, U1⟩
    obtain ⟨hK, hs, -⟩ := Sound.sizes ok κ₀
    have hL : Y.row.L ≤ 1024 := hs.trans (by unfold Spec.Setting.span; split_ifs <;> omega)
    have n128 := ok.size.2
    have hΛ := Sound.lots_le ok κ₀ hL
    have hD : Y.K * (Y.s.f + 1) ≤ 16 * 43 := Nat.mul_le_mul hK (by unfold Spec.Setting.f; omega)
    have hV : Y.K * Y.row.L ≤ 16 * 1024 := Nat.mul_le_mul hK hL
    have hp : Y.G.perMove ≤ 2 ^ 36 := by
      show (Y.s.n + 8) * (Y.lots + 8) * (Y.K * Y.row.L + Y.K * (Y.s.f + 1) + 8) ≤ _
      calc _ ≤ (128 + 8) * (25600 + 8) * (16 * 1024 + 16 * 43 + 8) := by gcongr
        _ ≤ _ := by norm_num
    have hh : hashes Y q n ≤ 2 * q + 822 * n := Nat.add_le_add_left (Nat.mul_le_mul_right n (by omega)) _
    have hm : moves Y n ≤ 162 * n + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right n (by omega)) _
    have m2 : moves Y n * (Y.G.perMove + 4) ≤ (162 * n + 1) * (2 ^ 36 + 4) := Nat.mul_le_mul hm (by omega)
    have x4 : ((hashes Y q n + moves Y n * (Y.G.perMove + 4) + 1 : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast (by omega : hashes Y q n + moves Y n * (Y.G.perMove + 4) + 1 ≤ 2 ^ 129)
    rw [Nat.cast_succ] at x4
    calc _ ≤ (2 ^ 129 : ℝ) ^ 2 / 2 ^ 512 := by gcongr
      _ = _ := by rw [← pow_mul, div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul]
  have e0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (Env.pr_nonneg _ _ : 0 ≤ Y.scheme.euf World.rom.env (toForger E A i))
  refine (secureOpenedAtRows Y E A m q n u ok hc hm hq hn U1 hU w mem hw εM εS hM hC).trans
    ((add_le_add ((failedLinks Y E A q n u D S γ ok hc hs hγ).trans (add_le_add hH le_rfl)) le_rfl).trans ?_)
  have p0 := price_nonneg W B D S u g0
  rw [← ENNReal.ofReal_add H0 (by unfold loss; positivity), ← ENNReal.ofReal_add (by unfold loss; positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold loss
  linarith

end Refine.Freshet.Whole.Links
