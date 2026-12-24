import Pingo.Robust.Proof.Design.Met
import Pingo.Robust.Proof.Design.Rotations
import Pingo.Bound.MainSize
import Pingo.Scores.Proof.Meets
import Pingo.Game.Looped.Tail
import Pingo.Game.Honest.RefusalsWindow
import Common.Ladder.Proof.StockLaw
import Pingo.Witness.Proper
import Pingo.Game.Honest.Witness.Ball
import Common.Tools.Prog
/-! # The game on attempts with turns and audits can be played and won -/
noncomputable section
namespace Pingo.Robust.Witness.Design
open Common Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Honest.Toy (challenge)
open scoped ENNReal

variable (T : Test) {α : Type}
/-- A program that calls the hash and the game. -/
abbrev Caller (α : Type) := Prog (Bytes ⊕ Call T) (Two (fun _ => Out) (Answer T)) α

/-! ## A win -/
theorem pr_one (p : P Prop) (h : ∀ g : Bytes → Out, 1 ≤ fixed (V := fun _ => Out) g p True) : Pr p = 1 := by
  have l := Whole.lift (fun _ : Bytes => Common.unif Out) (pure True) p (pure False) (pure False) 1 0 fun g => by
    rw [fixed_false, add_zero, add_zero, one_mul, add_zero]; exact (PMF.coe_le_one ..).trans (h g)
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, one_mul, add_zero,
    show lazy _ (pure True) _ True = 1 from (pure_true True).trans (ind_pos trivial), ← Ladder.law_eq_lazy] at l
  rw [Pr, le_antisymm (PMF.coe_le_one ..) l]; rfl
/-- Signs the empty message with the response zero and no hint. -/
def zeroSigner : Player T := fun _ => do
  let hash (y : Bytes) : Caller T Out := call (R := Two (fun _ => Out) (Answer T)) (.inl y)
  let k : KeyOnly.Public ← call (R := Two (fun _ => Out) (Answer T)) (.inr (.inl ()))
  let o ← hash ((← digest hash k.pk []) ++ w1Encode 0)
  pure ([], ⟨take 48 o, 0, fun _ => false⟩)
/-- **The game can be won.** In each design and for all exponents, under the key zero, three calls of the hash and one call of the game forge for
certain. -/
theorem wins (a : Turn T) (N : Test.Counts) (κ : T.Known) :
    (zeroSigner T).Calls 3 1 ∧ forgery a N (pure (κ, 0)) (zeroSigner T) = 1 := by
  refine ⟨fun _ => ⟨⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩,
    ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩, pr_one _ fun g => ?_⟩
  have e (u : Rho × Mat) : fixed (V := fun _ => Out) g ((zeroSigner T (T.seen κ)).serve
      (hostAll (signer a κ (T.seen κ) N (pure (u, 0))) ⟨N.a, 64, 0⟩ (u, 0)) ((fun _ => none, 0), [])) =
      .pure (([], ⟨take 48 (g (muOf g (Key.pub (u, 0)).pk [] ++ w1Encode 0)), 0, fun _ => false⟩), (fun _ => none, 0), []) := rfl
  simp only [fixed_bind, fixed_sample, bind_true, mean_pure', e, mean_pure, fixed_accepts (fixed_call g), fixed_pure, pure_true]
  refine le_mean _ fun u _ => (ind_pos ⟨⟨⟨by simp [size, centred], ?_⟩, by simp [Common.weight]⟩, List.not_mem_nil⟩).ge
  exact congrArg (fun w => take 48 (g (_ ++ w1Encode w))) (Pingo.Witness.high_zero u.2 _).symm

/-! ## Runs -/
variable {T} (a : Turn T) (N : Test.Counts) (κ : T.Known) (k : Key)
/-- One call on the attempt 0. -/
def ask (x : Act T) : Caller T (Reply T x) := call (R := Two (fun _ => Out) (Answer T)) (.inr (.inr (0, x)))
/-- The game under the key `k`. -/
abbrev game := hostAll (signer a κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k
/-- The distribution of what a program returns in the game, under a random oracle. -/
def result (p : Caller T α) : PMF α := law (Prod.fst <$> p.serve (game a N κ k) ((fun _ => none, 0), [])) fun _ => none
/-- The state of the game in which the attempt 0 alone has started. -/
abbrev only (z : T.Slot) (out : Set T.Member) (m : ℕ) (l : List Bytes) : Slots T T.Slot × List Bytes :=
  ((update (fun _ => none) 0 (some (z, out)), m), l)
variable {a N κ k}
theorem serve_ask (x : Act T) (f : Reply T x → Caller T α) (s l) : (ask x >>= f).serve (game a N κ k) (s, l) =
    (route a (F := id) N (·.toSeen) (fun A => { team := A }) refuse (act a κ k) 0 x s).serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) l >>= fun r =>
      (f r.1.1).serve (game a N κ k) (r.1.2, r.2) := Law.map_bind ..
theorem serve_start (h : 0 < N.a) (A : T.Team) (f : Unit → Caller T α) :
    (ask (.inl (.start A)) >>= f).serve (game a N κ k) ((fun _ => none, 0), []) = (f ()).serve (game a N κ k) (only { team := A } ∅ 0 []) := by
  rw [serve_ask]; simp only [route, if_pos h]; rfl
theorem serve_allowed {x : Act T} {z out m l} (ok : Allows a z.toSeen out x) (cap : isRelease x → m < N.s) (f : Reply T x → Caller T α) :
    (ask x >>= f).serve (game a N κ k) (only z out m l) = (act a κ k x z).serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) l >>= fun r =>
      (f r.1.1).serve (game a N κ k) (only r.1.2 (mark out x) (m + (isRelease x).toNat) r.2) := by
  rw [serve_ask]; simp only [route, update_self, if_pos (And.intro ok cap), serve_map, update_idem, bind_map_left]; rfl
theorem serve_refused {x : Act T} {z out m l} (no : ¬ Allows a z.toSeen out x) (f : Reply T x → Caller T α) :
    (ask x >>= f).serve (game a N κ k) (only z out m l) = (f (refuse x)).serve (game a N κ k) (only z out m l) := by
  rw [serve_ask]; simp only [route, update_self, if_neg (mt And.left no)]; rfl

/-! ## Audits -/
/-- The call reads the nonce or the score of signer `i`. -/
def Reads (i : T.Member) : Act T → Prop
  | .inl (.draw j _) | .inl (.last j ..) | .inl (.score j _) | .inr (j, _) => j = i
  | _ => False
/-- **An audit is answered, and it uses the signer up.** A member of the crew opens a nonce with the distribution of its draw. The next call
for its image or a second audit is refused (and so is one for a last image or a score, which needs a toss or an image first). -/
theorem audit_answered (h : 0 < N.a) {A : T.Team} {i : T.Member} (hi : i ∈ T.crew A) (tw : T.Twist) {x : Act T} (hx : Reads i x) :
    result a N κ k (do ask (.inl (.start A)); let y ← ask (.inr (i, tw)); let r ← ask x; pure (y, r)) =
      (T.draw κ k A i tw).map fun d => (some d.2, refuse x) := by
  have no : ¬ Allows a ({ team := A } : T.Slot).toSeen (mark ∅ (.inr (i, tw))) x := by
    rcases x with (_ | _ | _ | _ | _ | _) | _ <;> simp_all [Reads, Allows, mark, Test.Seen.Allows]
  rw [result, serve_start h, serve_allowed (x := .inr (i, tw)) ⟨hi, rfl, id⟩ nofun]
  show PMF.bind _ _ = PMF.bind _ _
  congr 1; funext d
  exact congrArg (fun p => law (Prod.fst <$> p) fun _ => none) (serve_refused no fun r => pure (some d.2, r))
/-- **A signer that has shown its image is not audited.** -/
theorem audit_refused (h : 0 < N.a) {A : T.Team} {i : T.Member} (hi : i ∈ T.crew A) (tw tw' : T.Twist) :
    result a N κ k (do ask (.inl (.start A)); let w ← ask (.inl (.draw i tw)); let y ← ask (.inr (i, tw')); pure (w, y)) =
      (T.draw κ k A i tw).map fun d => (some (image k.1.2 d.2), none) := by
  rw [result, serve_start h, serve_allowed (x := .inl (.draw i tw)) ⟨⟨hi, rfl⟩, id⟩ nofun]
  show PMF.bind _ _ = PMF.bind _ _
  congr 1; funext d
  exact congrArg (fun p => law (Prod.fst <$> p) fun _ => none) (serve_refused (x := .inr (i, tw'))
    (by simp [Allows, Test.Slot.opened]) fun r => pure (some (image k.1.2 d.2), r))

/-! ## Releases -/
/-- A result under a fixed table of the hash can occur under the random oracle. -/
theorem mem_law {g : Bytes → Out} (p : P α) {y : α} : ∀ t : Bytes → Option Out, (∀ x o, t x = some o → g x = o) →
    y ∈ (fixed (V := fun _ => Out) g p).support → y ∈ (law p t).support := by
  induction p with
  | ret b => exact fun _ _ => id
  | draw q f ih =>
    intro t ht hy
    obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b t ht hy⟩
  | ask x f ih =>
    intro t ht hy
    unfold law
    split
    · rename_i o e
      exact ih o t ht (ht x o e ▸ hy)
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨g x, PMF.mem_support_uniformOfFintype _, ih _ _ (fun x' o e => ?_) hy⟩
      by_cases c : x' = x
      · rw [c, update_self] at e; exact c ▸ Option.some.inj e
      · exact ht x' o (update_of_ne c _ t ▸ e)
/-- Makes the calls of a list in order. -/
def asks : List (Act T) → Caller T Unit | [] => pure () | x :: L => ask x >>= fun _ => asks L
variable (a) in
/-- Starts an attempt, has all signers show their images with `l` as the last one, lets each score at the guess `c` turned back, and asks for
the release. -/
def releasing (A : T.Team) (e : T.Entries) (tw : T.Member → T.Twist) (l : T.Member) (c : Chal) (π : T.Proof) : Caller T (Option Pair) := do
  let others := ((T.crew A).erase l).toList
  ask (.inl (.start A)); let _ ← ask (.inl (.toss e))
  asks (others.map fun i => .inl (.draw i (tw i))); let _ ← ask (.inl (.last l (tw l) [] 0))
  asks (others.map fun i => .inl (.score i (back (a A i) c))); let _ ← ask (.inl (.score l (back (a A l) c)))
  ask (.inl (.release π))

section Path
variable (a N κ k) in
/-- Under the table with one answer at all inputs, the program can return `y`. -/
def Goes (p : Caller T α) (s : Slots T T.Slot × List Bytes) (y : α) : Prop :=
  ∃ s', (y, s') ∈ (fixed (V := fun _ => Out) (fun _ => Honest.Toy.answer) (p.serve (game a N κ k) s)).support
theorem goes {x : Act T} {z out m l} {f : Reply T x → Caller T α} {y : α} (ok : Allows a z.toSeen out x) (cap : isRelease x → m < N.s) (r z' l')
    (hr : ((r, z'), l') ∈ (fixed (V := fun _ => Out) (fun _ => Honest.Toy.answer) ((act a κ k x z).serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) l)).support)
    (h : Goes a N κ k (f r) (only z' (mark out x) (m + (isRelease x).toNat) l') y) : Goes a N κ k (ask x >>= f) (only z out m l) y :=
  h.imp fun _ h => by rw [serve_allowed ok cap, fixed_bind]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hr, h⟩
theorem drew {β γ : Type} {p : PMF β} {f : β → PMF γ} {b y} (hb : b ∈ p.support) (h : f b = .pure y) : y ∈ (p.bind f).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h ▸ (PMF.mem_support_pure_iff _ _).2 rfl⟩

/-- The values of the signers in a set. -/
def among {β : Type} (S : Set T.Member) (v : T.Member → β) (i : T.Member) : Option β := if i ∈ S then some (v i) else none
theorem update_among {β : Type} (S : Set T.Member) (v : T.Member → β) (i : T.Member) : update (among S v) i (some (v i)) = among (insert i S) v :=
  funext fun j => by by_cases h : j = i <;> simp [among, h]
theorem none_among {β : Type} (v : T.Member → β) : among ∅ v = fun _ => none := funext fun _ => if_neg id
variable (k) (A : T.Team) (e : T.Entries) (ω : T.Toss) (tw : T.Member → T.Twist) (d : T.Member → T.Latent × Pair)
/-- The attempt once the signers in `S` have shown their images. -/
def shownBy (S : Set T.Member) : T.Slot where
  team := A
  tossed := some (e, ω)
  images := among S fun i => image k.1.2 (d i).2
  drawn := among S fun i => (tw i, d i)
variable (a) (n : T.Member → ℤ × Bool) in
/-- The closed attempt once the signers in `R` have scored. -/
def scoredBy (R : Set T.Member) : T.Slot := { shownBy k A e ω tw d (T.crew A) with
  closed := some (some challenge, True)
  scored := among R fun i => back (a A i) challenge
  scores := among R n }
variable {k A e ω tw d} {n : T.Member → ℤ × Bool} {f : Unit → Caller T α} {y : α} {m : ℕ} {log : List Bytes}
theorem opened_eq (S : Set T.Member) (i : T.Member) : (shownBy k A e ω tw d S).opened k.1.2 i (tw i) (d i) = shownBy k A e ω tw d (insert i S) := by
  simp only [shownBy, Test.Slot.opened, update_among S (fun j => image k.1.2 (d j).2), update_among S fun j => (tw j, d j)]
theorem draws (hd : ∀ i ∈ T.crew A, d i ∈ (T.draw κ k A i (tw i)).support) (L : List T.Member) : ∀ S : Set T.Member, L.Nodup →
    (∀ i ∈ L, i ∈ T.crew A ∧ i ∉ S) → Goes a N κ k (f ()) (only (shownBy k A e ω tw d (S ∪ {i | i ∈ L})) ∅ m log) y →
    Goes a N κ k (asks (L.map fun i => .inl (.draw i (tw i))) >>= f) (only (shownBy k A e ω tw d S) ∅ m log) y := by
  induction L with
  | nil => intro S _ _ h; simpa [asks] using h
  | cons i L ih =>
    intro S nd hL h
    obtain ⟨c, s⟩ := hL i List.mem_cons_self
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, asks, LawfulMonad.bind_assoc]
    refine goes (x := .inl (.draw i (tw i))) ⟨⟨c, if_neg s⟩, id⟩ nofun _ _ log (drew (hd i c) rfl) ?_
    rw [opened_eq]
    refine ih _ n2 (fun j hj => ⟨(hL j (List.mem_cons_of_mem _ hj)).1, ?_⟩) (by convert h using 3; ext; simp; tauto)
    rintro (rfl | b); exacts [n1 hj, (hL j (List.mem_cons_of_mem _ hj)).2 b]
theorem served_each {σ β Q : Type} {R : Q → Type} {h : (x : Q) → σ → P (R x × σ)} {g : Bytes → Out} {s : σ} {v : β} : ∀ (j : ℕ) (p : Fin j → Prog Q R β),
    (∀ i, fixed (V := fun _ => Out) g ((p i).serve h s) = .pure (v, s)) →
    fixed (V := fun _ => Out) g ((each j p).serve h s) = .pure (fun _ => v, s)
  | 0, _, _ => congrArg (fun u => PMF.pure (u, s)) (Subsingleton.elim _ _)
  | j + 1, p, hp => by
    rw [each_succ, serve_seq, fixed_bind, hp, PMF.pure_bind, serve_seq, fixed_bind, served_each j _ fun i => hp _, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure (u, s)) (funext fun i => by cases i using Fin.cases <;> rfl)
theorem fixed_answers (mu : Bytes) : ∀ L : List High, fixed (V := fun _ => Out) (fun _ => Honest.Toy.answer)
    (L.mapM fun w => (w, ·) <$> call (R := fun _ => Out) (mu ++ w1Encode w)) = .pure (L.map (·, Honest.Toy.answer))
  | [] => rfl
  | w :: L => by rw [List.mapM_cons, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, fixed_bind, fixed_answers mu L, PMF.pure_bind]; rfl
theorem picks (R : JointTest.Rules) (u : KeyOnly.Public) (x : Pad 10) : (R.pick u x fun _ => challenge).map (fun _ => challenge) = some challenge := by
  have (o : Option (Fin 64)) (h : o ≠ none) : o.map (fun _ => challenge) = some challenge := by cases o; exacts [absurd rfl h, rfl]
  refine this _ ?_
  simp only [JointTest.Rules.pick, Honest.Toy.fit, decide_true, List.filter_true]
  split_ifs
  · simp
  · rw [Ne, List.argmin_eq_none]; simp
theorem closes (h : log.length < N.a) {l} (hl : l ∈ T.crew A) (hd : d l ∈ (T.draw κ k A l (tw l)).support) :
    ((some (image k.1.2 (d l).2), scoredBy a k A e ω tw d n ∅), [] :: log) ∈ (fixed (V := fun _ => Out) (fun _ => Honest.Toy.answer)
      ((act a κ k (.inl (.last l (tw l) [] 0)) (shownBy k A e ω tw d (T.crew A \ {l}))).serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) log)).support := by
  have o : (shownBy k A e ω tw d (T.crew A \ {l})).Others l ((shownBy k A e ω tw d (T.crew A \ {l})).images · ≠ none) = True :=
    eq_true fun j hj jl => by simp [shownBy, among] at hj ⊢; exact ⟨hj, jl⟩
  simp only [act, serve_seq, serve_call, answerAll, if_pos h, fixed_bind, fixed_digest (fixed_call _), fixed_sample, fixed_answers, PMF.pure_bind,
    fixed_pure, PMF.bind_bind, PMF.bind_map]
  refine drew hd ?_
  simp only [comp, PMF.pure_bind, serve_seq, fixed_bind, challenges]
  rw [served_each (v := challenge) _ _ fun i => ?_, PMF.pure_bind, picks, opened_eq,
    Set.insert_sdiff_self_of_mem (by exact hl), o]
  · simp only [scoredBy, none_among]; rfl
  · exact congrArg (fun c => PMF.pure (c, [] :: log)) Honest.Toy.ball
variable (hn : ∀ i ∈ T.crew A, n i ∈ (T.score κ k A i (d i).1 (back (a A i) challenge)).support)
include hn
theorem scores {l} (hl : l ∈ T.crew A) (L : List T.Member) : ∀ R : Set T.Member, L.Nodup → l ∉ R →
    (∀ i ∈ L, i ∈ T.crew A ∧ i ≠ l ∧ i ∉ R) → Goes a N κ k (f ()) (only (scoredBy a k A e ω tw d n (R ∪ {i | i ∈ L})) ∅ m log) y →
    Goes a N κ k (asks (L.map fun i => .inl (.score i (back (a A i) challenge))) >>= f) (only (scoredBy a k A e ω tw d n R) ∅ m log) y := by
  induction L with
  | nil => intro R _ _ _ h; simpa [asks] using h
  | cons i L ih =>
    intro R nd lR hL h
    obtain ⟨c, il, s⟩ := hL i List.mem_cons_self
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, asks, LawfulMonad.bind_assoc]
    refine goes (x := .inl (.score i (back (a A i) challenge))) ⟨by simp [scoredBy, shownBy, among, c], if_neg s, (Proof.turns _).2.1 _ Honest.Toy.fit⟩ nofun none
      (scoredBy a k A e ω tw d n (insert i R)) log ?_ (ih _ n2 (by simp [lR, il.symm]) (fun j hj => ?_) (by convert h using 3; ext; simp; tauto))
    · have no : ¬ (scoredBy a k A e ω tw d n R).Others i ((scoredBy a k A e ω tw d n R).scored · ≠ none) :=
        fun o => o l hl il.symm (if_neg lR)
      have dr : (scoredBy a k A e ω tw d n R).drawn i = some (tw i, d i) := if_pos c
      simp only [act, Test.act, dr, if_neg no]
      refine drew (hn i c) ?_
      simp only [scoredBy, ← update_among]; rfl
    · obtain ⟨b1, b2, b3⟩ := hL j (List.mem_cons_of_mem _ hj)
      refine ⟨b1, b2, ?_⟩
      rintro (rfl | b); exacts [n1 hj, b3 b]
end Path

/-- **A turned release is answered.** Take draws, scores at a challenge that is turned back for each signer, a coin and a toss that can occur and
that pass the test. Then the game can release the sum of the turned nonces plus `c s`, under the random oracle. -/
theorem release_answered (ha : 0 < N.a) (hs : 0 < N.s) {A e ω π} {tw : T.Member → T.Twist} {d : T.Member → T.Latent × Pair}
    {n : T.Member → ℤ × Bool} {E : ℤ × Bool} {l} (hl : l ∈ T.crew A) (hω : ω ∈ (T.toss A).support)
    (hd : ∀ i ∈ T.crew A, d i ∈ (T.draw κ k A i (tw i)).support)
    (hn : ∀ i ∈ T.crew A, n i ∈ (T.score κ k A i (d i).1 (back (a A i) challenge)).support) (hE : E ∈ T.coin.support)
    (pass : T.passes A e ω challenge (E.1 + ∑ i ∈ T.crew A, (n i).1) π) :
    result a N κ k (releasing a A e tw l challenge π) (some (∑ i ∈ T.crew A, turned (a A i) (d i).2 + shifted challenge k.2)) ≠ 0 := by
  suffices h : Goes a N κ k (releasing a A e tw l challenge π) ((fun _ => none, 0), []) (some _) by
    obtain ⟨s, h⟩ := h
    exact mem_law _ _ nofun (fixed_map _ _ _ ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, h, rfl⟩)
  have S : ∅ ∪ {i | i ∈ ((T.crew A).erase l).toList} = (T.crew A : Set T.Member) \ {l} := by ext; simp [and_comm]
  have all : insert l ((T.crew A : Set T.Member) \ {l}) = T.crew A := Set.insert_sdiff_self_of_mem hl
  unfold Goes releasing
  rw [serve_start ha]
  refine goes (x := .inl (.toss e)) ⟨rfl, rfl⟩ nofun (some ω) (shownBy k A e ω tw d ∅) [] (drew hω (by simp only [shownBy, none_among]; rfl)) ?_
  refine draws hd _ _ (nodup_toList _) (fun i hi => ⟨mem_of_mem_erase (mem_toList.1 hi), id⟩) ?_
  rw [S]
  refine goes (x := .inl (.last l (tw l) [] 0)) ⟨⟨hl, if_neg (by simp), nofun, rfl⟩, id⟩ nofun _ _ _ (closes (n := n) (log := []) ha hl (hd l hl)) ?_
  refine scores hn hl _ _ (nodup_toList _) id (fun i hi => ⟨mem_of_mem_erase (mem_toList.1 hi), ne_of_mem_erase (mem_toList.1 hi), id⟩) ?_
  rw [S]
  let z := scoredBy a k A e ω tw d n (T.crew A)
  refine goes (x := .inl (.score l (back (a A l) challenge))) ⟨by simp [scoredBy, shownBy, among, hl], if_neg (by simp), (Proof.turns _).2.1 _ Honest.Toy.fit⟩
    nofun (some (E.1 + ∑ i ∈ T.crew A, (n i).1)) { z with shown := some (E.1 + ∑ i ∈ T.crew A, (n i).1), plain := E.2 } [[]] ?_ ?_
  · have o : (scoredBy a k A e ω tw d n (T.crew A \ {l})).Others l ((scoredBy a k A e ω tw d n (T.crew A \ {l})).scored · ≠ none) :=
      fun j hj jl => by simp [scoredBy, shownBy, among] at hj ⊢; exact ⟨hj, jl⟩
    have dr : (scoredBy a k A e ω tw d n (T.crew A \ {l})).drawn l = some (tw l, d l) := if_pos hl
    simp only [act, Test.act, dr, if_pos o]
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hn l hl, drew hE (congrArg (fun z => PMF.pure (z, [[]])) ?_)⟩
    have s : ∑ j ∈ T.crew A, (among (T.crew A) n j).elim 0 (·.1) = ∑ i ∈ T.crew A, (n i).1 :=
      sum_congr rfl fun j hj => by rw [among, if_pos (by exact hj)]; rfl
    simp only [z, scoredBy, shownBy, update_among _ (fun j => back (a A j) challenge), update_among _ n, all, s]
  · rw [← bind_pure (ask _)]
    refine goes (x := .inl (.release π)) ⟨id, e, ω, challenge, _, rfl, rfl, fun i hi => if_pos hi, rfl, pass⟩ (fun _ => hs) _ _ _
      ((PMF.mem_support_pure_iff _ _).2 rfl) ⟨_, (PMF.mem_support_pure_iff _ _).2 (Prod.ext ?_ rfl)⟩
    exact congrArg (fun u => some (u + _)) (sum_congr rfl fun j hj => by simp [z, scoredBy, shownBy, among] at hj ⊢; simp [hj])

/-- In a design that meets the premises, a value `v` of enough mass under `total` occurs. -/
theorem release_of_meets (ha : 0 < N.a) (hs : 0 < N.s) {good n} (m : T.Meets good n) (g : good κ k) {A e ω π v l}
    (tw : T.Member → T.Twist) (hl : l ∈ T.crew A) (hω : ω ∈ (T.toss A).support) (pass : T.passes A e ω challenge v π)
    (room : .ofReal n.k ^ #(T.crew A) * (1 - (T.total A).map (·.1) v) < 1) : ∃ y : T.Member → Pair,
    result a N κ k (releasing a A e tw l challenge π) (some (∑ i ∈ T.crew A, turned (a A i) (y i) + shifted challenge k.2)) ≠ 0 := by
  let c (i : T.crew A) := back (a A i) challenge
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (T.joint κ k A (tw ·) c).support, x.2.1 = v := by
    by_contra! no
    refine room.not_ge ((le_mean _ fun x hx => (ind_pos (no x hx)).ge).trans ?_)
    let ν : PMF ((T.crew A → Vec 6 Fq) × ℤ × Bool) := (indep fun _ => inside).bind fun w => (T.total A).map (w, ·)
    have le (x : _ × _) : (T.joint κ k A (tw ·) c).map (fun x => (fun i => image k.1.2 (x.1 i), x.2)) x ≤ .ofReal n.k ^ #(T.crew A) * ν x := by
      refine (m.shown κ k g A _ c (fun i => (Proof.turns _).2.1 _ Honest.Toy.fit) x.1 x.2).trans_eq ?_
      rw [mul_assoc, ← indep_apply (fun _ : T.crew A => inside), ← mean_ind_eq ν, mean_bind]
      obtain ⟨w, b⟩ := x
      simp only [mean_map, Prod.mk.injEq, ind_and, mean_mul]
      rw [mean_mul_const, mean_ind_eq, mean_ind_eq]
    refine ((mean_map _ _ fun x => ind (x.2.1 ≠ v)).symm.trans_le (mean_law_le le _)).trans_eq (congrArg _ ?_)
    simp only [ν, mean_bind, mean_map, mean_const]
    rw [← mean_ind_eq, mean_map]
    exact ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm _ _).trans (mean_ind_add_not _ _))
  obtain ⟨u, hu, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  obtain ⟨E, hE, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx
  have one (i : T.crew A) : ∃ x : (T.Latent × Pair) × ℤ × Bool, x.1 ∈ (T.draw κ k A i (tw i)).support ∧
      x.2 ∈ (T.score κ k A i x.1.1 (c i)).support ∧ (u i).2 = x.2.1 := by
    rw [PMF.mem_support_iff, indep_apply] at hu
    obtain ⟨d, hd, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 (prod_ne_zero_iff.1 hu i (mem_univ _))
    obtain ⟨n, hn, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨(d, n), hd, hn, congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h)⟩
  choose x h1 h2 h3 using one
  let x' (i : T.Member) := x (if h : i ∈ T.crew A then ⟨i, h⟩ else ⟨l, hl⟩)
  have e' (i) (h : i ∈ T.crew A) : x' i = x ⟨i, h⟩ := congrArg x (dif_pos h)
  refine ⟨_, release_answered (d := fun i => (x' i).1) (n := fun i => (x' i).2) ha hs hl hω (fun i h => e' i h ▸ h1 ⟨i, h⟩)
    (fun i h => e' i h ▸ h2 ⟨i, h⟩) hE ?_⟩
  rwa [← sum_coe_sort, sum_congr rfl fun (i : T.crew A) _ => show (x' i).2.1 = (u i).2 by rw [e' i i.2, h3]]

theorem first_value : ∀ r ∈ rows, r ∈ Coin.rows ∧ r.active ≤ 17 ∧ r.v0 ≤ 768 ∧ r.v0 < r.v1 ∧ ∃ x ∈ Bound.lines, x.1 = r ∧ x.2.lack3 ≤ 196 := by decide
theorem geometric_ge {v : ℕ} (h : v ≤ 768) : 1 / 10 ^ 4 ≤ (1 - Coin.eps) * Coin.geometric v := by
  have p := Honest.rho_pos
  have q : Coin.rho ^ 256 = 2⁻¹ := by simpa using Honest.rho_pow 1
  have r : Coin.rho ≤ 0.999 := le_of_pow_le_pow_left₀ (n := 256) (by norm_num) (by norm_num) (q.trans_le (by norm_num))
  have s : 2⁻¹ ^ 3 ≤ Coin.rho ^ v := (Honest.rho_pow 3).ge.trans (pow_le_pow_of_le_one p.le (by linarith) h)
  have t := Scores.Proof.eps_mem.2
  rw [Coin.geometric, zpow_natCast]
  calc _ ≤ (1 - 2⁻¹ ^ 42) * ((1 - 0.999) * 2⁻¹ ^ 3 : ℝ) := by norm_num
    _ ≤ _ := by gcongr <;> linarith [show (2⁻¹ : ℝ) ^ 42 ≤ 1 by norm_num]
/-- **The design releases.** On each of the three rows, with no corrupt party, strings that meet the lemma on rotations and a good matrix and deal, take any signer
set, exponents and strings. Then a run of the game releases the sum of the turned nonces plus `c s` with a chance above zero. -/
theorem design_releases (Γ : Family) (h : Handed Γ) (some' : 0 < Γ.row.active) (hr : Γ.row ∈ rows)
    (R : Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ))) {κ k} (g : Scores.Good Γ ∅ h κ k) {N : Test.Counts} (ha : 0 < N.a)
    (hs : 0 < N.s) {j n} (deep : Looped.Deep Γ.row j) (hn : 0 < n) (A : (test Γ ∅ h some' j n).Team) (e tw) {l} (hl : l ∈ A.1.1) : ∃ y : Party Γ → Pair,
    result exponents N κ k (releasing (T := test Γ ∅ h some' j n) exponents A e tw l challenge 0)
      (some (∑ i ∈ A.1.1, turned (A.2 i) (y i) + shifted challenge k.2)) ≠ 0 := by
  obtain ⟨row, a17, v1, v2, x, hx, ex, l196⟩ := first_value _ hr
  obtain ⟨lacks, tails⟩ := Proof.Design.fromRotations Γ ∅ row (Nat.zero_le _) R
  obtain ⟨z1, z2⟩ := Bound.rowLack x hx
  have l196 : (x.2.lack3 : ℝ) ≤ 196 := by exact_mod_cast l196
  rw [ex] at z1 z2
  rw [Glaze.Proof.bits_lit, one_div, ← inv_pow] at z2
  have mt := Proof.Design.met Γ ∅ h some' _ 2 _ j n row (Nat.zero_le _) (z1.trans (le_add_of_nonneg_right (by positivity))) le_rfl (by norm_num)
    (by rw [Scores.rowTail]; positivity) lacks tails R.own deep hn
  have crew : (test Γ ∅ h some' j n).crew A = A.1.1 := sdiff_empty
  rw [← crew] at hl ⊢
  refine release_of_meets (ω := Classical.arbitrary _) (v := Γ.row.v0) ha hs mt.toMeets g tw hl (PMF.mem_support_uniformOfFintype _)
    ⟨by simp, ?_⟩ ?_
  · simp only [inter_empty, sum_empty, add_zero, Int.cast_natCast, Coin.Row.InWindow, ZMod.val_natCast_of_lt (show Γ.row.v0 < 2 ^ 13 by omega)]
    exact ⟨le_rfl, v2⟩
  have lack := lacks A.1 e (fun _ => challenge) fun _ => Honest.Toy.fit
  simp only [lackAt, Able, roof, ground, inter_empty, sum_empty, notMem_empty, false_imp_iff, imp_true_iff, if_true, mean_const] at lack
  have up := (ENNReal.ofReal_le_ofReal (geometric_ge v1)).trans ((Game.Looped.le_upsilonInf _ _ _).trans
    ((((Coin.Proof.lack Γ.row (honest ∅ A.1)).1 0 0).1 Γ.row.v0 (by simp) (by simpa using v2)).trans
      (add_le_add_right ((ENNReal.le_tsum _).trans (lack.trans (ENNReal.ofReal_le_ofReal (q := 1 / 10 ^ 5) (by linarith)))) _)))
  rw [show (test Γ ∅ h some' j n).total A = _ from Scores.Proof.total_eq h some' A.1, Scores.Proof.map_fst_flaggedTotal]
  have low : 1 - Γ.row.upsilon (honest ∅ A.1) Γ.row.v0 ≤ .ofReal (1 - 9 / 10 ^ 5) := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    refine tsub_le_tsub_left ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (le_trans (le_of_eq ?_) up)) _
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have k2 : ENNReal.ofReal (figures Γ.row ((Scores.rowZ Γ.row + 2⁻¹ ^ 118) * Looped.price j n) 2 (Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ))).k ≤
      .ofReal (1 + 1 / 10 ^ 7) := ENNReal.ofReal_le_ofReal (by norm_num [figures, cutFactor, smoothFactor])
  refine (mul_le_mul' ((pow_le_pow_left' k2 _).trans (pow_le_pow_right' (ENNReal.one_le_ofReal.2 (by norm_num))
    (((mt.crews A).2).trans a17))) low).trans_lt ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one]
  norm_num

end Pingo.Robust.Witness.Design
