import Graupel.Proof.LastMessage.EndDefs
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.OneMore.Single
open Common.Hop Graupel.Proof.Hops
/-! # Graupel: the simulator with one write, on fresh values and on the true hash -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.OneMore (mend single)
open Common (Game)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Signer.W.Chain.Dither (writes_off writes_at points_injective)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine)

/-! ## Written cells -/
section
variable {T T' : Cover} {y : Fin 16 → Bytes} {o : Fin 16 → Out}
theorem put_at (h : Injective y) (j) : T.put y o (y j) = some (o j) := writes_at (y := y) o h _ (List.mem_finRange j) T
theorem put_off {z} (h : ¬ ∃ j, y j = z) : T.put y o z = T z := writes_off (y := y) o _ (fun j _ e => h ⟨j, e⟩) T
theorem cover_ext (a : ∀ j, T (y j) = T' (y j)) (b : ∀ z, (¬ ∃ j, y j = z) → T z = T' z) : T = T' := funext fun z => by
  by_cases h : ∃ j, y j = z
  · obtain ⟨j, rfl⟩ := h; exact a j
  · exact b z h
theorem erase_at (j) : erase T y (y j) = none := if_pos ⟨j, rfl⟩
theorem erase_off {z} (h : ¬ ∃ j, y j = z) : erase T y z = T z := if_neg h
end
theorem cells_inj {A : Mat} (h : Apart A) (x : Open) (mu w) : Injective (x.cells A mu w) := points_injective h row mu _

/-! ## The first good challenge -/
theorem pick_iff {c : Fin 16 → Challenge} {j} : firstGood c = some j ↔ GoodChallenge (c j) ∧ ∀ i < j, ¬ GoodChallenge (c i) := by
  unfold firstGood
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨a, i, hi, e, b⟩
    rw [List.getElem_finRange] at e
    subst e
    exact ⟨of_decide_eq_true a, fun k hk n => by
      have := b k hk
      rw [List.getElem_finRange] at this
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this n⟩
  · rintro ⟨a, b⟩
    refine ⟨decide_eq_true a, j, by simp, by simp, fun k hk => ?_⟩
    rw [List.getElem_finRange]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact b _ hk
theorem pick_none {c : Fin 16 → Challenge} : firstGood c = none ↔ ∀ i, ¬ GoodChallenge (c i) := by
  unfold firstGood; simp
theorem balls_update (v : Bytes → Out) (u : Fin 16 → Out) (j a) :
    ballsOf v (update u j a) = update (ballsOf v u) j (sampleInBall (v (take 48 a))) := funext fun i => by
  by_cases e : i = j
  · subst e; simp [ballsOf]
  · simp [ballsOf, update_of_ne e]
theorem pick_update {c : Fin 16 → Challenge} {j x} (h : firstGood c = some j) (ok : GoodChallenge x) : firstGood (update c j x) = some j :=
  pick_iff.2 ⟨by rwa [update_self], fun i hi => by rw [update_of_ne hi.ne]; exact (pick_iff.1 h).2 i hi⟩
/-- The values that an attempt shows: u with the pick of o at the pick of u, or else o. -/
def swap (v : Bytes → Out) (o u : Fin 16 → Out) : Fin 16 → Out :=
  match firstGood (ballsOf v o), firstGood (ballsOf v u) with
  | some j, some j' => update u j' (o j)
  | _, _ => o
theorem swap_both {v o u j j'} (h : firstGood (ballsOf v o) = some j) (h' : firstGood (ballsOf v u) = some j') :
    swap v o u = update u j' (o j) ∧ firstGood (ballsOf v (update u j' (o j))) = some j' := by
  refine ⟨by simp only [swap, h, h'], ?_⟩
  rw [balls_update]; exact pick_update h' (pick_ok h)
theorem swap_else {v o u} (h : firstGood (ballsOf v o) = none ∨ firstGood (ballsOf v u) = none) : swap v o u = o := by
  unfold swap
  rcases h with h | h <;> rw [h]
  cases firstGood (ballsOf v o) <;> rfl
theorem swap_swap (v o u) : swap v (swap v o u) (swap v u o) = o := by
  rcases h : firstGood (ballsOf v o) with _ | j
  · rw [swap_else (.inl h), swap_else (.inl h)]
  rcases h' : firstGood (ballsOf v u) with _ | j'
  · rw [swap_else (.inr h'), swap_else (.inl h'), swap_else (.inr h')]
  obtain ⟨a, b⟩ := swap_both h h'
  obtain ⟨a', b'⟩ := swap_both h' h
  rw [a, a', (swap_both b b').1, update_self, update_idem, update_eq_self]
/-- The shown values are uniform. -/
theorem avg_swap (v) (F : (Fin 16 → Out) → ENNReal) : avg values (fun o => avg values fun u => F (swap v o u)) = avg values F := by
  let e := Involutive.toPerm (fun x : (Fin 16 → Out) × (Fin 16 → Out) => (swap v x.1 x.2, swap v x.2 x.1)) fun x =>
    Prod.ext (swap_swap ..) (swap_swap ..)
  let c : ENNReal := (Fintype.card (Fin 16 → Out) : ENNReal)⁻¹
  have law : values = unif (Fin 16 → Out) := (Lock.unif_each ..).symm
  have pair (ψ : (Fin 16 → Out) × (Fin 16 → Out) → ENNReal) :
      avg values (fun a => avg values fun b => ψ (a, b)) = ∑' x, c * (c * ψ x) := by
    simp only [law, avg, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ENNReal.tsum_mul_left, c]
  refine (pair fun x => F (e x).1).trans ((e.tsum_eq fun x => c * (c * F x.1)).trans ((pair fun x => F x.1).symm.trans ?_))
  simp only [avg_const]

/-! ## The game with two tables -/
/-- The reply and the tables after an attempt with the advance coin d, the private values o and the fresh values u. -/
def placed (d : Bool) (s : Covers) (y : Fin 16 → Bytes) (o u : Fin 16 → Out) (r : Vec 6 Fq × Option Held) (j : Option (Fin 16)) :
    Vec 6 Fq × Option Held × Covers :=
  if d then let m := mend s.1 y (r.1, r.2, s.1.put y o) j; (m.1, m.2.1, m.2.2, s.2.put y u)
  else (r.1, r.2, erase s.1 y, s.2.put y o)
def twin (new : Bool) (k : Plain) : Code Inner.Ans Inner.Ans E.Block (Fin 8) Unit Covers :=
  { End.twin C E new k with
    opens := fun x mu b s => if new then do
        let d ← sample (coin most); let o ← sample values; let c ← balls (read call (vis s)) o
        let r ← sample (after k.pk.A k.T o c (outcome E k x b d))
        let u ← sample values; let c' ← balls (read call (vis s)) u
        pure (placed d s (x.cells k.pk.A mu r.1) o u r (firstGood c'))
      else (fun r => (r.1, r.2.1, r.2.2, s.2)) <$> (single C E (reading call s.2) k).opens x mu b s.1 }
def paired (new : Bool) : Game Given InReply Output := .on Inner.dist
  ((fun k => (k.given, k, Tries.start, fun _ => none, fun _ => none)) <$> sample (Graupel.Key.keys C))
  (hosting C (twin C E new) (·.pk)) fun o s => spared E s.1 o s.2
variable (G : (z : Inner) → z.Ans) (k : Plain)
/-- The law of a moment with one content, given the advance coin. -/
def opening (x : Open) (mu : Bytes) (b : E.Block) (s : Covers) (d : Bool) : PMF (Vec 6 Fq × Option Held × Covers) :=
  let v := seen G (vis s)
  values.bind fun o => (after k.pk.A k.T o (ballsOf v o) (outcome E k x b d)).bind fun r => values.map fun u =>
    placed d s (x.cells k.pk.A mu r.1) o u r (firstGood (ballsOf v u))
theorem fixed_twin (x mu b s) : fixed G ((twin C E true k).opens x mu b s) = (coin most).bind (opening E G k x mu b s) := by
  refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun o => ?_))
  refine (yields_balls (yields_vis G _) o _).trans (congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun u => ?_)))
  exact yields_balls (yields_vis G _) u _
def answers (new : Bool) (x : Call Inner (Fin 8)) (s : Board E) : PMF (InReply x × Board E) :=
  fixed G ((twin C E new k).serve C k.pk x s)
/-- What an attempt writes: the first table changes at the attempt's points alone, and so does the second. -/
def Wrote (new : Bool) (s s' : Covers) (y : Fin 16 → Bytes) : Prop :=
  (∀ z, (¬ ∃ j, y j = z) → s'.1 z = s.1 z ∧ s'.2 z = s.2 z) ∧ (new = false → s'.2 = s.2)
theorem mend_off (T y r j) {z} (h : ¬ ∃ j, y j = z) (e : r.2.2 z = T z) : (mend T y r j).2.2 z = T z := by
  unfold mend; split
  · next a _ _ =>
    cases r.2.2 (y a.2.1.pick)
    · exact e
    · exact (update_of_ne (fun n => h ⟨_, n.symm⟩) ..).trans (erase_off h)
  · exact e
theorem mend_fst (T y r j) : (mend T y r j).1 = r.1 ∧ (mend T y r j).2.1.map (·.2.1.v) = r.2.1.map (·.2.1.v) := by
  unfold mend; split
  · next a _ e => cases r.2.2 (y a.2.1.pick); exacts [⟨rfl, rfl⟩, ⟨rfl, by rw [e]; rfl⟩]
  · exact ⟨rfl, rfl⟩
theorem placed_fst (d s y o u r j) : (placed d s y o u r j).1 = r.1 := by
  cases d; exacts [rfl, (mend_fst ..).1]
theorem placed_wrote (d s y o u r j) : Wrote true s (placed d s y o u r j).2.2 y := by
  refine ⟨fun z h => ?_, nofun⟩
  cases d
  · exact ⟨erase_off h, put_off h⟩
  · exact ⟨mend_off _ _ _ _ h (put_off h), put_off h⟩
theorem twin_opens (new x mu b s) : Leaves (fun r => Wrote new s r.2.2 (x.cells k.pk.A mu r.1)) ((twin C E new k).opens x mu b s) := by
  cases new
  · refine Keygen.leaves_fmap ?_
    have base : Leaves (fun r => ∀ z, (¬ ∃ j, x.cells k.pk.A mu r.1 j = z) → r.2.2 z = s.1 z)
        ((sparing C E (reading call s.2) k).opens x mu b s.1) := by
      rw [sparing_opens]
      rintro (_ | _)
      · intro w
        show Leaves _ (unwritten E _ k x mu s.1 w)
        exact leaves_bind (leaves_true _) fun o _ => leaves_bind (leaves_true _) fun _ _ =>
          leaves_bind (leaves_true _) fun _ _ z h => erase_off h
      · exact fun o => leaves_bind (p := balls _ o) (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ z h => put_off h
    refine leaves_bind base fun r h => leaves_bind (leaves_true _) fun u _ => leaves_map _ fun c => ⟨fun z n => ⟨?_, rfl⟩, fun _ => rfl⟩
    rw [(mend_fst ..).1] at n
    exact mend_off _ _ _ _ n (h z n)
  · refine fun d o => leaves_bind (p := balls _ o) (leaves_true _) fun _ _ r u => leaves_bind (p := balls _ u) (leaves_true _) fun c _ => ?_
    show Wrote true s (placed ..).2.2 (x.cells k.pk.A mu (placed ..).1)
    rw [placed_fst]; exact placed_wrote ..
/-- The attempt whose lock answered the call. -/
def gotLock : (x : Call Inner (Fin 8)) → InReply x → Option Name | .use (.lock y), some _ => some y.τ | _, _ => none
theorem update_over {f : Name → Lock.Stage (Vec 5 Fq)} {τ τ'} {a} (n : f τ' = .over → a = .over) (h : f τ = .over) :
    update f τ' a τ = .over := by
  by_cases e : τ = τ'
  · rw [e, update_self]; exact n (e ▸ h)
  · rw [update_of_ne e]; exact h
/-- What an answer does: it keeps the list and the tables, or it opens an attempt. -/
def Moves (new : Bool) (x : Call Inner (Fin 8)) (s : Board E) (r : InReply x × Board E) : Prop :=
  ((∀ τ, s.1.stage τ ≠ .new → r.2.1.stage τ ≠ .new) ∧ (∀ τ, s.1.stage τ = .over → r.2.1.stage τ = .over) ∧
    ∀ τ ∈ gotLock x r.1, ∃ n a z, s.1.stage τ = .ready n a z) ∧ s.1.used.length ≤ r.2.1.used.length ∧
  ((r.2.1.mus = s.1.mus ∧ r.2.2 = s.2 ∧ ∀ y, x = .use (.moment y) → y.m = none ∨ HEq r.1 (none : InReply (.use (.moment y)))) ∨
  ∃ y m w h, x = .use (.moment y) ∧ y.m = some m ∧ HEq r.1 (some (w, Option.map (·.2.1.v) h) : InReply (.use (.moment y))) ∧
    (∃ b, Ready C y s.1 b) ∧ let mu := muOf (seen G (vis s.2)) k.pk m
    r.2.1 = s.1.opened y mu h ∧ Wrote new s.2 r.2.2 (y.cells k.pk.A mu w))
theorem answers_moves (new x s) : ∀ r ∈ (answers C E G k new x s).support, Moves C E G k new x s r := by
  obtain ⟨t, s⟩ := s
  unfold answers
  rcases x with z | x | x | x
  · exact Core.support_fixed G (leaves_map _ fun _ => ⟨⟨fun _ h => h, fun _ h => h, nofun⟩, le_rfl, .inl ⟨rfl, rfl, nofun⟩⟩)
  · rw [serve_more]
    refine Core.support_fixed G (Keygen.leaves_fmap ?_)
    show Leaves _ (fresh C E x _ s)
    unfold fresh; split
    exacts [leaves_map _ fun _ => ⟨⟨fun _ h => h, fun _ h => h, nofun⟩, le_rfl, .inl ⟨rfl, rfl, nofun⟩⟩,
      ⟨⟨fun _ h => h, fun _ h => h, nofun⟩, le_rfl, .inl ⟨rfl, rfl, nofun⟩⟩]
  · by_cases h : ∃ b, Ready C x t b
    swap
    · rw [serve_refused _ _ _ _ (not_exists.1 h)]
      exact Core.support_fixed G (p := pure _) ⟨⟨fun _ h => h, fun _ h => h, nofun⟩, le_rfl,
        .inl ⟨rfl, rfl, fun _ e => by cases e; exact .inr .rfl⟩⟩
    obtain ⟨b, h⟩ := h
    cases m : x.m with
    | none =>
      rw [serve_split _ _ _ _ h m]
      exact Core.support_fixed G (leaves_map _ fun _ => ⟨⟨fun _ => update_ne nofun, fun _ => update_over fun _ => rfl, nofun⟩, Nat.le_succ _,
        .inl ⟨rfl, rfl, fun _ e => by cases e; exact .inl m⟩⟩)
    | some m' =>
      rw [serve_opens _ _ _ _ h m, yields_digest (hash := (twin C E new k).hash s) (yields_vis G _)]
      refine Core.support_fixed G (leaves_bind (twin_opens C E k new x _ b s) ?_)
      exact fun r e => ⟨⟨fun _ => update_ne (staged_ne _), fun _ => update_over fun u => (nomatch h.2.1.symm.trans u), nofun⟩,
        Nat.le_succ _, .inr ⟨x, m', r.1, r.2.1, rfl, m, .rfl, ⟨b, h⟩, rfl, e⟩⟩
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, h⟩ := h
      rw [serve_lock _ _ _ _ h]
      exact Core.support_fixed G (leaves_map _ fun _ => ⟨⟨fun _ => update_ne nofun, fun _ => update_over fun _ => rfl,
        fun _ e => by cases e; exact ⟨n, a, z, h⟩⟩, le_rfl, .inl ⟨rfl, rfl, nofun⟩⟩)
    · rw [serve_locked _ _ _ _ fun n a z e => h ⟨n, a, z, e⟩]
      exact Core.support_fixed G (p := pure _) ⟨⟨fun _ h => h, fun _ h => h, nofun⟩, le_rfl, .inl ⟨rfl, rfl, nofun⟩⟩
end Graupel.Proof.Sign.Once
