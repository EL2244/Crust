import Graupel.Proof.Strong.LowGuard
open Common Common.Hop Graupel.Proof.Hops Graupel.Proof.Up
/-! # Graupel: the layer drop notes no point that the layer guard did not note, so it lets the signature through -/
noncomputable section
namespace Graupel.Proof.Sign.Low
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage
open Graupel.Proof.Games
open Graupel.OneMore (Tally guard drop)
open Common (Layer Nothing)
open Graupel (Key)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Two.Up.Held (Ask Rosters caller calling keeping stored)
open Graupel.Reductions (toHeld toSign)
open Graupel.Proof.Up (below)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {Y α : Type} (R : Rosters S) (C : Caps) (H : ℕ)
  {v : Bytes → Out} {rho : Key} {A : Mat} {pk : PK}

/-! ## Handovers -/
variable (v pk) in
def nextHeld : (x : Two.Up.Held.Call S) → x.Reply → Tally → Tally | .sum x .., r, s => nextSum C v pk x r s | _, _, s => s
def offSum : Two.Up.Held.Call S → Prop | .sum (.ora _) .. => True | .sum .. => False | _ => True
theorem still_held {W : Type} {V : W → Type} {p : Prog (Two.Up.Held.Call S ⊕ W) (Two Two.Up.Held.Call.Reply V) α} {P}
    (h : Does (sideOk (trueHeld v rho A)) (onLeft offSum) P p) (t) :
    Stays (sideOk (trueHeld v rho A)) (sideNote (nextHeld C v pk)) (fun a s => P a ∧ s = t) p t :=
  h.still t (by
    rintro ((_ | ⟨_ | _ | _ | _ | _, _, _⟩ | _) | _) _ c <;> first | rfl | exact c.elim)
theorem bare_still (q d) : Does (sideOk (trueHeld v rho A)) (onLeft offSum) (fun _ => True) (Two.Up.Held.bare R q d) := by
  have str (a b k) : Does (sideOk (trueHeld v rho A)) (onLeft offSum) (fun _ => True) (Offsets.streams
      (m := Two.Up.Held.Under S) (fun z => call (Sum.inr z)) a b k) := .each fun _ => by split_ifs; exacts [.ask trivial, trivial]
  cases q <;> simp only [Two.Up.Held.bare, Offsets.Setting.answer] <;> try trivial
  all_goals
    split
    · refine .ite (fun _ => (str ..).then fun _ => ?_) fun _ => .pure trivial
      first | exact (Does.sample _).then fun _ => .pure trivial | exact .pure trivial
    · exact .pure trivial
theorem stays_ite {Q σ : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {note : (x : Q) → R x → σ → σ} {P : α → σ → Prop}
    {u : Prop} {_ : Decidable u} {a b : Prog Q R α} {s} (yes : Stays ok note P a s) (no : Stays ok note P b s) :
    Stays ok note P (ite u a b) s := by
  split_ifs; exacts [yes, no]
theorem free_held {B : Two.Up.Given S → Prog (Ask S) Ask.Reply Output} {P} (i : Public E)
    (h : ∀ y, Stays (trueAsk v rho A) (nextAsk C v pk) P (B (i, y)) .start) :
    Stays (trueHeld v rho A) (nextHeld C v pk) P ((toHeld R Output).run B i) .start := by
  refine Stays.run (ok := trueAsk v rho A) (note := nextAsk C v pk) (m₀ := .start) (toHeld R Output) (fun m _ n => m = n)
    (fun _ _ _ _ _ _ _ => ⟨h _, rfl⟩) ?_ fun a m s n u j => j ▸ u
  rintro x m s _ rfl
  cases x with
  | add e => exact fun _ _ => ⟨trivial, rfl⟩
  | sum y r n =>
    have go : Stays (sideOk (trueHeld v rho A)) (sideNote (nextHeld C v pk)) (fun a t => trueAsk (S := S) v rho A (.sum y r n) a.1 ∧
        nextAsk (S := S) C v pk (.sum y r n) a.1 m = t) ((·, s) <$> Two.Up.Held.asked (.sum y r (stored s.d r n))) m :=
      fun a u => ⟨by cases y <;> exact u, rfl⟩
    cases y <;> try exact go
    exact stays_ite go ⟨trivial, rfl⟩
  | hand q =>
    refine (still_held C (P := fun _ => True) ?_ m).mono fun _ _ w => ⟨trivial, w.2.symm⟩
    exact .ite (fun _ => .pure trivial) fun _ => .over (bare_still ..) fun _ => trivial
  | list p ρ =>
    refine (still_held C (P := fun _ => True) ?_ m).mono fun _ _ w => ⟨trivial, w.2.symm⟩
    refine .ite (fun _ => (bare_still ..).then ?_) fun _ => .pure trivial
    rintro ⟨_ | ⟨k, _, _⟩, _⟩
    · exact .pure trivial
    refine .over ?_ fun _ => trivial
    cases s.y k
    exacts [.over (.ask (x := Sum.inl (Two.Up.Held.Call.list ρ)) trivial) fun _ => trivial, .pure trivial]

/-! ## Sums -/
/-- The notes n below hold no pick and no lock that the notes m above lack. -/
structure Link (m : Tally) (t : Up.Tries Y) (n : Tally) : Prop where
  (named : Named t) (count : m.count ≤ t.used.length) (picks : ∀ τ z, n.picks τ = some z → m.picks τ = some z)
  (fresh : ∀ τ, t.stage τ = .new → n.picks τ = none) (locked : ∀ τ ∈ n.locked, τ ∈ m.locked)
def noUse : Call Top Batch → Prop | .use _ => False | _ => True
variable (v rho A) in
abbrev Calm (P : α → Prop) (p : Up.Below E α) : Prop := Does (sideOk (trueSign v rho A)) (onLeft noUse) P p
variable (v rho A pk) in
abbrev Runs (P : α → Tally → Prop) (p : Up.Below E α) (n : Tally) : Prop :=
  Stays (sideOk (trueSign v rho A)) (sideNote (next C v pk)) P p n
theorem Calm.runs {P : α → Prop} {p : Up.Below E α} (h : Calm v rho A P p) (n) :
    Runs C v rho A pk (fun a s => P a ∧ s = n) p n :=
  h.still n (by rintro ((_ | _ | _) | _) _ c <;> first | rfl | exact c.elim)
variable (v pk) in
/-- A moment below changes the notes at its own name alone, and by the value that it shows. -/
def Shown (y : Up.Moment) (n : Tally) (w : Vec 6 Fq) (n' : Tally) : Prop :=
  n' = n ∨ ∃ m, y.m = some m ∧ n'.picks = update n.picks y.τ (pickPoint v pk y m w) ∧ n'.locked = n.locked
def Shut (τ : Name) (n n' : Tally) : Prop := n'.picks = n.picks ∧ ∀ τ' ∈ n'.locked, τ' = τ ∨ τ' ∈ n.locked
variable (v rho A) in
def trueSum : (x : Sums.Call) → x.Reply E → Prop | .ora z, o => trueTop v rho A z o | _, _ => True
theorem Link.moment {m n n' : Tally} {t t' : Up.Tries Y} (j : Link m t n) {y : Up.Moment} {w a u}
    (new : t.stage y.τ = .new) (lt : t.used.length < C.tries) (shown : Shown v pk y n w n') (e : t'.stage = update t.stage y.τ a)
    (old : a ≠ .new) (own : ∀ k, a = .picked k ∨ a = .told k → k.x.τ = y.τ) (e' : t'.used = u :: t.used) :
    Link (nextSum (E := E) C v pk (.moment y) (some w) m) t' n' := by
  have other {τ} (h : t'.stage τ = .new) : τ ≠ y.τ ∧ t.stage τ = .new := by
    rw [e] at h
    by_cases c : τ = y.τ
    · rw [c, update_self] at h; exact (old h).elim
    · exact ⟨c, (update_of_ne c ..).symm.trans h⟩
  have len : t'.used.length = t.used.length + 1 := by rw [e']; rfl
  simp only [nextSum, if_pos (j.count.trans_lt lt)]
  obtain rfl | ⟨b, c, p, l⟩ := shown
  · cases y.m with
    | none => exact ⟨j.named.put e own, j.count.trans (by omega), j.picks, fun τ h => j.fresh τ (other h).2, j.locked⟩
    | some b =>
      refine ⟨j.named.put e own, by have := j.count; show m.count + 1 ≤ _; omega, fun τ z h => ?_, fun τ h => j.fresh τ (other h).2,
        j.locked⟩
      exact (update_of_ne (by rintro rfl; cases h.symm.trans (j.fresh _ new)) ..).trans (j.picks τ z h)
  · rw [c]
    refine ⟨j.named.put e own, by have := j.count; show m.count + 1 ≤ _; omega, fun τ z h => ?_, fun τ h => ?_, l ▸ j.locked⟩
    · rw [p] at h
      by_cases c : τ = y.τ
      · rw [c, update_self] at h; exact c ▸ (update_self ..).trans h
      · rw [update_of_ne c] at h; exact (update_of_ne c ..).trans (j.picks τ z h)
    · rw [p, update_of_ne (other h).1]; exact j.fresh τ (other h).2
theorem Link.turn {m n : Tally} {t : Up.Tries Y} (j : Link m t n) {τ a} (old : a ≠ .new)
    (own : ∀ k, a = .picked k ∨ a = .told k → k.x.τ = τ) : Link m { t with stage := update t.stage τ a } n :=
  ⟨j.named.put rfl own, j.count, j.picks, fun τ' h => j.fresh τ' (by
    by_cases c : τ' = τ
    · subst c; exact (old ((update_self τ' a t.stage).symm.trans h)).elim
    · exact (update_of_ne c ..).symm.trans h), j.locked⟩
theorem runs_serve (k : Up.Code (Two (Reply E) Nothing) E Y) (S : Up.Setup E) (T) (x : Sums.Call)
    {m n : Tally} {t : Up.Tries Y} (j : Link m t n) (up : ∀ z, Calm v rho A (trueTop v rho A z) (k.up z))
    (piece : ∀ y, Calm v rho A (fun _ => True) (k.piece y)) (told : ∀ h, Calm v rho A (fun _ => True) (k.told h))
    (shown : ∀ y b, Runs C v rho A pk (fun r => Shown v pk y n r.1) (k.shown y b) n)
    (closed : ∀ h l', Runs C v rho A pk (fun _ => Shut h.x.τ n) (k.closed h l') n) :
    Runs C v rho A pk (fun r n' => trueSum v rho A x r.1 ∧ Link (nextSum C v pk x r.1 m) r.2 n') (k.serve C S T x t) n := by
  have any (z) : Calm v rho A (fun _ => True) (k.up z) := (up z).mono fun _ _ => trivial
  have hash (y) : Calm v rho A (fun _ => True) (Up.hashing k.up y) := any (.inl (.inl (.inl (.h y))))
  cases x with
  | ora z => exact .bind (((up z).runs C n).mono fun _ _ u => ⟨u.1, u.2 ▸ j⟩)
  | more y =>
    simp only [Up.Code.serve]; split_ifs
    · refine (Calm.runs C (P := fun r => Link m r.2 n) ?_ n).mono fun _ _ u => ⟨trivial, u.2 ▸ u.1⟩
      exact (piece y).then fun _ => (any (.inl (.inr (.tau _)))).then fun _ => .over (.each fun _ =>
        (any (.inl (.inr (.name _ _)))).then fun y => any (.inl (.inr (.gen y)))) fun _ =>
          ⟨j.named, j.count, j.picks, j.fresh, j.locked⟩
    · exact ⟨trivial, j⟩
  | moment y =>
    simp only [Up.Code.serve]; split
    · next b _ new =>
      split_ifs with c
      swap; · exact ⟨trivial, j⟩
      refine .bind ((shown y b).mono fun r n' s => ?_)
      split
      · exact ⟨trivial, j.moment C new c.2.1 s rfl nofun (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) rfl⟩
      · refine (Calm.runs C (P := fun a => Link (nextSum C v pk (.moment y) a.1 m) a.2 n') ?_ n').mono fun _ _ u => ⟨trivial, u.2 ▸ u.1⟩
        refine Does.then ((hash _).then fun _ => (hash _).then fun _ => trivial) fun _ => Does.then (Does.then (.each fun _ => hash _)
          fun _ => .over (.each fun _ => .over (hash _) fun _ => trivial) fun _ => trivial) fun o =>
            j.moment C new c.2.1 s rfl ?_ ?_ rfl
        · cases o <;> exact nofun
        · cases o
          · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
          · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩); rfl
    · exact ⟨trivial, j⟩
  | tell τ =>
    simp only [Up.Code.serve]; split
    · next h e => exact .bind (((told h).runs C n).mono fun _ _ u => ⟨trivial, u.2 ▸ j.turn nofun
        (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩); exact j.named _ _ (.inl e))⟩)
    · exact ⟨trivial, j⟩
  | close τ l' =>
    simp only [Up.Code.serve]; split
    · next h e =>
      refine .bind ((closed h l').mono fun _ n' s => ⟨trivial, ?_⟩)
      have i := j.turn (τ := τ) (a := .over) nofun (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩))
      exact ⟨i.named, i.count, s.1 ▸ i.picks, s.1 ▸ i.fresh, fun τ' u => (s.2 τ' u).elim
        (fun c => c ▸ j.named _ _ (Up.Stage.live_iff.1 e) ▸ List.mem_cons_self) fun c => List.mem_cons_of_mem _ (j.locked τ' c)⟩
    · exact ⟨trivial, j⟩
theorem runs_calling (S : Two.Up.Setup E) (T off) (n : Tally) : let k := calling S T off
    (∀ y b, Runs C v rho A pk (fun r => Shown v pk y n r.1) (k.shown y b) n) ∧ (∀ h, Calm v rho A (fun _ => True) (k.told h)) ∧
    ∀ h l', Runs C v rho A pk (fun _ => Shut h.x.τ n) (k.closed h l') n := by
  have ora (z : Top) : Calm (E := E) v rho A (fun _ => True) (below (.ora z)) := .ask trivial
  refine ⟨fun y b => ?_, fun h => .over (.sample _) fun _ => trivial, fun h l' => ?_⟩
  all_goals simp only [calling]; split_ifs
  · rintro u (_ | r) -
    · exact .inl rfl
    show Shown v pk y n r.1 (next C v pk (V := Top.Ans E) (γ := Batch) (ρ := Common.Dig) (.use (.moment _)) (some r) n)
    simp only [next]
    split_ifs
    swap; · exact .inl rfl
    cases e : y.m
    exacts [.inl rfl, .inr ⟨_, e, rfl, rfl⟩]
  · exact .inl rfl
  · refine .bind ((Calm.runs C (P := fun _ => True) (p := Up.multipliers (fun z => below (.ora z)) h.x.τ h.name l')
      (.each fun _ => ora _) n).mono ?_)
    rintro _ _ ⟨-, rfl⟩ sd u r -
    refine (Calm.runs C (P := fun _ => True) ((Does.sample _).then fun _ => Does.then (.each fun _ => ?_) fun _ => .pure trivial) _).mono ?_
    · split_ifs; exacts [trivial, ora _]
    · rintro _ _ ⟨-, rfl⟩
      cases r
      exacts [⟨rfl, fun _ => .inr⟩, ⟨rfl, fun _ => List.mem_cons.1⟩]
  · exact ⟨rfl, fun _ => .inr⟩
theorem free_sign {B : Public E → Prog (Two.Up.Held.Call S) Two.Up.Held.Call.Reply Output} (i : Public E)
    (h : Stays (trueHeld v rho A) (nextHeld C v pk) (Free v pk) (B i) .start) :
    Stays (trueSign v rho A) (next C v pk) (Free v pk) ((toSign R C H Output).run B i) .start := by
  refine Stays.run (ok := trueHeld v rho A) (note := nextHeld C v pk) (m₀ := .start) (toSign R C H Output)
    (fun m s n => Link m s.2.t n) (fun _ _ _ _ _ _ => ⟨h, by rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩), le_rfl, nofun, fun _ _ => rfl, nofun⟩)
    (fun x m s n j => .bind ?_) fun o m s n u j f hf => ⟨fun ⟨τ, l, p⟩ => (u f hf).1 ⟨τ, j.locked τ l, j.picks τ _ p⟩, (u f hf).2⟩
  cases x with
  | add e => refine ⟨trivial, ?_⟩; show Link m (Two.Up.Held.State.add R s.2 e).2.t n; unfold Two.Up.Held.State.add; split_ifs <;> exact j
  | sum y r off =>
    have k (r' f) := runs_calling C (v := v) (rho := rho) (A := A) (pk := pk) (R.at r') (Held.added s.1 s.2.e) f n
    refine .bind ((runs_serve C (keeping (fun r f => calling (R.at r) (Held.added s.1 s.2.e) f) r off) _ _ y j
      (fun z => .call (x := Sum.inl (Call.ora z)) trivial) (fun x => .over (.ask (x := Sum.inl (Call.more x)) trivial) fun _ => trivial)
      (fun h => (k h.y.2.1 h.y.2.2).2.1 ⟨h.x, h.α, h.name, h.c, h.y.1⟩) (fun x b => .bind ((k r off).1 x b))
      fun h l' => (k h.y.2.1 h.y.2.2).2.2 ⟨h.x, h.α, h.name, h.c, h.y.1⟩ l').mono fun a _ u => ⟨?_, u.2⟩)
    cases y <;> exact u.1
  | list ρ =>
    refine (Calm.runs C (P := fun r : _ × Two.Up.Held.State S _ => r.2.t = s.2.t) ?_ n).mono ?_
    · exact .ite (fun _ => .over (.sample _) fun _ => rfl) fun _ => .pure rfl
    exact fun _ _ u => ⟨trivial, u.2 ▸ u.1 ▸ j⟩
/-- If no locked attempt picked the point of the output, the layer drop changes nothing. -/
theorem drop_free (E : Two.Sign.Engine) (B : Given → Prog (Call Inner (Fin 8)) InReply Output)
    (free : ∀ v (i : Given), Stays (trueInner v) (next C v ⟨i.1, i.2.1, high i.2.2⟩) (Free v ⟨i.1, i.2.1, high i.2.2⟩) (B i) .start) :
    (Two.Sign.Blind.tried C E .real).chance B ≤ (Two.Sign.Blind.tried C E .real).chance ((drop C).run B) := by
  rw [Two.Sign.Blind.tried, chance_on, chance_on]
  generalize hB : (drop C).run B = B''
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, fixed_map, Core.avg_map, Core.avg_map]
  refine avg_le_avg fun k _ => ?_
  let last (o : Output) (s : Holder × Tries E.Block × Cover) : Prog Inner Inner.Ans Bool :=
    (· && @decide True (propDecidable _)) <$> (code C E.toEngine .real s.1).forges s.1.pk o (blank s.2)
  refine (fixed_hosting g C (code C E.toEngine .real) (·.pk) last k _ (B k.given)).trans_le
    (le_of_le_of_eq ?_ (fixed_hosting g C (code C E.toEngine .real) (·.pk) last k _ (B'' k.given)).symm)
  subst hB
  exact drop_val C (v := fun y => g (.inl (.h y))) (fun y s => ((Yields.call g (.inl (.h y))).map _).fixed) rfl (free _ _) _ _
end Graupel.Proof.Sign.Low
open Graupel.Proof.Sign.Low in
attribute [local irreducible] Graupel.LastMessage.Stays Common.Layer.run in
theorem Graupel.Marked.dropped : Graupel.Marked.Dropped := fun C H E S R B => drop_free C E _ fun v i =>
  free_inner C i (free_core C i fun a b c => free_sign R C H _ (free_held R C _ fun y =>
    free_guard C (i := (⟨i.1, i.2.2, a, b, c⟩, y)) rfl B))
