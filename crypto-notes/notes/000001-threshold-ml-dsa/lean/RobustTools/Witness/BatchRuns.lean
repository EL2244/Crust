import RobustTools.Witness.BatchSmall
import RobustTools.Witness.BatchSteps
import RobustTools.Proof.WordsSpan
/-! # Played batches

The environment plays the coordinator and the corrupt preparer 0, whose streams it names as zero. In the first run both honest preparers
pass both tallies, lock, become ready and take the outputs of the engine. In the second run one of them opens the batch after round 1.
In the third run one of them gets a guess for the string of the other. -/
noncomputable section
namespace RobustTools.Witness.Batch
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting SeedEngine.Witness Extra
open SeedEngine.Witness.Small (Z spotsQ)

variable {S : Type} [Fintype S] [Inhabited S]
abbrev Env' (S : Type) [Fintype S] [Inhabited S] := Prog (more S).Call (Call.Ans (more S))
def asks (a : (more S).Ask) : Env' S (more S).Answer := call (R := Call.Ans (more S)) (.inr a)
def hashes (z : W.Hash ⊕ (more S).Hash) : Env' S (Two (Setting.Hash.Ans W) (fun _ => W.Dg) z) := call (R := Call.Ans (more S)) (.inl z)
/-- The digest in an answer, the name, the reveal, the message at the place and the string of a lock. -/
def digest : (more S).Answer → W.Dg
  | .salt (some a) | .started _ (some a) | .commit (some a) | .round _ (some a) => a
  | _ => default
def named : (more S).Answer → W.Dg | .started a _ => a | _ => default
def shown : (more S).Answer → (more S).tallies.Entry × (more S).Salt | .reveal a => a | _ => (0, default)
def sent : (more S).Answer → Z | .round a _ => a (.prog ()) | _ => 0
def secret : (more S).Answer → S | .locked (some a) => a | _ => default
def zero : W.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
/-- The root and the reveals of a tally, in which holder 0 enters zero. The result is the list. -/
def roots (κ : (more S).commits.Key) (a b : (more S).Answer) : Env' S (Fin 4 → (more S).tallies.Entry × (more S).Salt) := do
  let h : W.Dg ← hashes (.inr (.inl (.commit κ 0 0 default)))
  let ρ : W.Dg ← hashes (.inr (.inl (.root κ ![some h, some (digest a), some (digest b), none])))
  let x ← asks (.root 1 1 ρ)
  let y ← asks (.root 2 1 ρ)
  pure ![(0, default), shown x, shown y, (0, default)]
/-- Salts, the name and Join. The result holds the name and the messages of round 1. -/
def joins : Env' S (W.Dg × (more S).Answer × (more S).Answer) := do
  let _ ← asks (.fix (fun _ => zero) 0)
  let x := ![default, digest (← asks (.draw 1)), digest (← asks (.draw 2)), default]
  let a ← asks (.start 1 x (0 : Z))
  let b ← asks (.start 2 x (0 : Z))
  if named b = named a then do
    let l ← roots (named a, none) a b
    pure (named a, ← asks (.list 1 1 l), ← asks (.list 2 1 l))
  else pure (named a, .refused, .refused)
/-- The reply to round 1 and the last tally, up to its list. The result also holds the reply. -/
def checks (rid : W.Dg) (a b : (more S).Answer) : Env' S (Z × (Fin 4 → (more S).tallies.Entry × (more S).Salt)) := do
  let h : W.Dg ← hashes (.inr (.inr ((rid, true), 0, default)))
  let e : W.Str := (sent a + sent b, ![h, digest a, digest b, default])
  let c ← asks (.reply 1 1 e)
  let d ← asks (.reply 2 1 e)
  let g : W.Dg × W.Coins × W.Tail ← hashes (.inl (.chain 1 rid e))
  pure (e.1, ← roots (rid, some g.1) c d)
/-- The whole batch. -/
def passes : Env' S (Z × (more S).Answer × (more S).Answer) := do
  let (rid, a, b) ← joins
  let (e, l) ← checks rid a b
  let x ← asks (.list 1 1 l)
  let y ← asks (.list 2 1 l)
  let _ ← asks (.ready 1 1 ![default, secret x, secret y, default])
  let _ ← asks (.ready 2 1 ![default, secret x, secret y, default])
  pure (e, ← asks (.result 1 1), ← asks (.result 2 1))
/-- Holder 1 opens after round 1. -/
def opens : Env' S (Z × (more S).Answer) := do
  let (_, a, b) ← joins
  pure (sent a + sent b, ← asks (.open 1 1))
/-- Holder 1 locks and gets a guess for the string of holder 2, which has not locked. The event is that it becomes ready. -/
def guesses : Env' S Prop := do
  let (rid, a, b) ← joins
  let (_, l) ← checks rid a b
  let x ← asks (.list 1 1 l)
  let r ← asks (.ready 1 1 ![default, secret x, default, default])
  pure ((∃ m h, b = .round m (some h)) ∧ r = .done)

/-! ## Sums -/

theorem sum_three {A : Type} [AddCommMonoid A] (φ : Fin 4 → A) : ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), φ j = φ 0 + (φ 1 + φ 2) := by
  rw [sum_insert (by decide), sum_pair (by decide)]
theorem point_zero {R : Type} [CommRing R] (π : Points (Fin 4) R) (a : R) (p : R) : π.point a (Setting.pick (G := W) p 0) 0 = 0 :=
  sum_eq_zero fun U hU => by
    rw [Setting.pick, if_neg fun e => ((@mem_filter _ _ (_) _ _).1 hU).2 (by rw [e]; exact mem_singleton_self _), Pi.zero_apply, zero_mul]
theorem sum_pick (p : Z) : ∑ U, Setting.pick (G := W) p 0 U = p := by simp [Setting.pick]
/-- A run of an honest preparer on the view. -/
def live (x : W.Name) (v : W.View) (a : W.Msg) : W.Live := ⟨⟨prog, x, fun _ _ => (default, false)⟩, (0 : Z), fun _ _ => none, 0, 0, v, a, fun _ => none⟩

theorem message_open {G : Setting} [G.Chosen] (L : G.Live) (t : G.Table) (j y) {p S φ how} (role : L.req.prog.role p = .opened S φ how)
    (free : L.req.prog.bundle p = none) (hj : j ∈ S) (round : L.req.prog.round p = L.view.len + 1) : L.message t j y 0 (.prog p) =
      (G.kind _).pr (L.req.prog.form φ (weights (G.kind _).pts (G.kind _).slot S (some j)) (some j) (L.world t).toHand
        (L.req.prog.before (L.req.prog.round p) (L.req.prog.replies L.view.seen))) +
      ∑ l ∈ S.erase j, signed j l (t.pad (L.view.len + 1 : ℕ) L.view.now s(j, l) (.prog p)) := by
  simp [Live.message, Live.padded, Program.when, Program.owner, Program.senders, Program.cut, padding, Program.term, Program.masked,
    Program.privately, Spot.IsBundle, role, free, hj, round]

theorem sent_sum (t : W.Table) (x rid) : (live x ⟨rid, []⟩ 0).message (t.mix zero) 1 () 0 (.prog ()) +
    (live x ⟨rid, []⟩ 0).message (t.mix zero) 2 () 0 (.prog ()) = t.src rid W.plus := by
  have sh := (Points.shares_point (spotsQ.slots.slot ()) ({0, 1, 2} : Finset (Fin 4)) (Setting.pick (G := W) (t.src rid W.plus) 0)).interpolate
    subset_rfl (by decide)
  rw [sum_three, point_zero, mul_zero, zero_add, sum_pick] at sh
  have p (j : Fin 4) : (t.mix zero).pad (1 : ℕ) rid s(j, 0) = 0 := if_neg fun k => k 0 (by simp) (mem_singleton_self _)
  have m (j : Fin 4) (hj : j ∈ ({0, 1, 2} : Finset (Fin 4))) := message_open (live x ⟨rid, []⟩ 0) (t.mix zero) j () (p := ()) rfl rfl hj rfl
  have f (j : Fin 4) : prog.form ⟨[], [drawn]⟩ (weights spotsQ.points spotsQ.slots.a {0, 1, 2} (some j)) (some j)
      ((live x ⟨rid, []⟩ 0).world (t.mix zero)).toHand (prog.before 1 (prog.replies [])) =
      spotsQ.points.weight (spotsQ.slots.a ()) {0, 1, 2} j * spotsQ.points.point (spotsQ.slots.a ()) (Setting.pick (G := W) (t.src rid W.plus) 0) j := by
    simp only [Program.form, Program.linear, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, wire_eq, zero_add, add_zero]
    rfl
  have e₁ (i : DecidableEq (Fin 4)) (φ : Fin 4 → Z) : ∑ l ∈ @Finset.erase _ i {0, 1, 2} 1, φ l = φ 0 + φ 2 := by
    obtain rfl : i = instDecidableEqFin 4 := Subsingleton.elim _ _
    rw [show ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} by decide, sum_pair (by decide)]
  have e₂ (i : DecidableEq (Fin 4)) (φ : Fin 4 → Z) : ∑ l ∈ @Finset.erase _ i {0, 1, 2} 2, φ l = φ 0 + φ 1 := by
    obtain rfl : i = instDecidableEqFin 4 := Subsingleton.elim _ _
    rw [show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} by decide, sum_pair (by decide)]
  rw [m 1 (by decide), m 2 (by decide)]
  erw [f, f, e₁, e₂, p, p, Sym2.eq_swap (a := (2 : Fin 4))]
  change (_ + _ : Z) + (_ + _) = _
  simp only [signed, Pi.zero_apply, neg_zero, ite_self, zero_add, show (1 : Fin 4) < 2 by decide, show ¬ (2 : Fin 4) < 1 by decide, if_true,
    if_false]
  have key (a b c d : Z) (h : a + b = d) : a + c + (b + -c) = d := by linear_combination h
  exact key _ _ _ _ sh

theorem entry_sum (b : Bool) (k : (more S).Marks) (v : W.View) (V : W.World) (p : Z) (src : V.t = Setting.pick p 0)
    (e : b = true → prog.replies v.seen () = p) (c) (hc : c ∈ (frame (E := more S) profile b prog v).rings) :
    entryOf profile b prog v V (k.mix 0) 1 c + entryOf profile b prog v V (k.mix 0) 2 c = 0 := by
  have w := (Proof.Word.isWord_word ((more S).tallies.slots c) (P := {0, 1, 2}) (σ := {()}) ((k.mix 0).1 (tag b v) c)).1 () (mem_singleton_self _)
  have w₀ : word ((more S).tallies.slots c) {0, 1, 2} {()} ((k.mix 0).1 (tag b v) c) 0 = 0 := sum_eq_zero fun U hU => by
    simp only [wordPiece, Marks.mix, if_neg fun s : ({0} : Finset (Fin 4)) ⊆ U.1 => ((@mem_filter _ _ (_) _ _).1 hU).2 (singleton_subset_iff.1 s)]
    simp
  rw [Slots.decode, sum_three, w₀, mul_zero, zero_add] at w
  simp only [entryOf, if_pos hc]
  cases b with
  | false => simpa using w
  | true =>
    obtain rfl : c = .odd () := mem_singleton.1 hc
    have sh := ((Points.shares_point (spotsQ.slots.slot ()) ({0, 1, 2} : Finset (Fin 4))
      (Setting.pick (G := W) (k.2 v.rid W.plus (.odd ()) (some none)) 0)).mul
      (Points.shares_point (spotsQ.slots.slot ()) ({0, 1, 2} : Finset (Fin 4)) (Setting.pick (G := W) p 0))).interpolate subset_rfl (by decide)
    have sh' := (Points.shares_point (spotsQ.slots.slot ()) ({0, 1, 2} : Finset (Fin 4))
      (Setting.pick (G := W) (k.2 v.rid W.plus (.odd ()) (some none)) 0)).interpolate subset_rfl (by decide)
    rw [sum_three, point_zero, zero_mul, mul_zero, zero_add, sum_pick, sum_pick] at sh
    rw [sum_three, point_zero, mul_zero, zero_add, sum_pick] at sh'
    have bl : (fun U => (k.mix 0).2 v.rid U (.odd ()) (some none)) = Setting.pick (G := W) (k.2 v.rid W.plus (.odd ()) (some none)) 0 :=
      funext fun U => by simp only [Marks.mix, Setting.pick]; split_ifs <;> rfl
    have bj (j : Fin 4) : prog.blinded (.odd ()) (some j) V v.seen ((k.mix 0).2 v.rid · (.odd ())) =
        spotsQ.points.weight (spotsQ.slots.a ()) {0, 1, 2} j *
          (spotsQ.points.point (spotsQ.slots.a ()) (Setting.pick (G := W) (k.2 v.rid W.plus (.odd ()) (some none)) 0) j *
            (((v.seen.step 1).coins (.odd ())).1.1 () * (spotsQ.points.point (spotsQ.slots.a ()) (Setting.pick (G := W) p 0) j - p))) :=
      (Fintype.sum_unique _).trans (congrArg _ ((Fintype.sum_eq_single (some none) fun i hi => by
        erw [tested_eq, if_neg hi, mul_zero]).trans (by erw [tested_eq, if_pos rfl, src, e rfl, bl] <;> rfl)))
    rw [if_pos rfl, if_pos rfl, bj, bj]
    have key (L₁ L₂ b₁ b₂ y₁ y₂ w₁ w₂ a β : Z) (w : L₁ * w₁ + L₂ * w₂ = 0) (sh : L₁ * (b₁ * y₁) + L₂ * (b₂ * y₂) = β * p)
        (sh' : L₁ * b₁ + L₂ * b₂ = β) : L₁ * (b₁ * (a * (y₁ - p))) + L₁ * w₁ + (L₂ * (b₂ * (a * (y₂ - p))) + L₂ * w₂) = 0 := by
      linear_combination w + a * (sh - p * sh')
    exact key _ _ _ _ _ _ _ _ _ _ w sh sh'

end RobustTools.Witness.Batch
