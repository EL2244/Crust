import Graupel.Flat.Proof.Costs.Steps
import Graupel.Flat.Proof.Order.All
import Graupel.Flat.Tamper.Proof.Plan
/-! # Flat Graupel after a choice and a change: each request that toSteps sends is allowed by the record -/
noncomputable section
namespace Graupel.Flat.Tamper.Orderly
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Whole (sided costs_call costs_map costs_add costs_serve costs_via)
open Graupel.Tamper (Change Named mm mb bm)
open Graupel.Flat.Order (Scene Inv Asking)
open Keygen (fill)
variable {E : Evaluator} {F F' : Primitives E} {T N : ℕ} {C : Finset Party} {α β : Type}

/-! ## The log under other primitives -/
variable (F') in
def carryEvent : Event (scheme F T N) → Event (scheme F' T N)
  | .step i r x o n => .step i r x o n
  | .corrupt i => .corrupt i
variable (F') in
def carry (w : Log (scheme F T N)) : Log (scheme F' T N) := ⟨w.pub, w.events.map (carryEvent F')⟩
variable {w : Log (scheme F T N)}
theorem carry_step {i r x o n} : .step i r x o n ∈ (carry F' w).events ↔ .step i r x o n ∈ w.events :=
  ⟨fun m => by
    obtain ⟨_ | _, m, e⟩ := List.mem_map.1 m <;> cases e
    exact m, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩
theorem carry_corrupt {i} : (carry F' w).Corrupt i ↔ w.Corrupt i :=
  ⟨fun m => by
    obtain ⟨_ | _, m, e⟩ := List.mem_map.1 m <;> cases e
    exact m, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩
theorem carry_started {i r c} : (carry F' w).Started i r c ↔ w.Started i r c :=
  exists_congr fun _ => exists_congr fun _ => carry_step
theorem carry_blocks : blocks F' T N _ (carry F' w) = blocks F T N _ w := by
  rw [blocks, blocks, carry, List.map_map]
  refine congrArg _ (List.map_congr_left ?_)
  rintro (⟨_, _, (_ | _ | _ | _ | _ | _) | _, _, _⟩ | _) - <;> rfl
theorem carry_allows {i r x} : (model F' T N).allows (carry F' w) i r x ↔ (model F T N).allows w i r x := by
  have : prepared F' T N _ (carry F' w) = prepared F T N _ w := Set.ext fun _ =>
    exists₂_congr fun _ _ => exists₃_congr fun _ _ _ => and_congr_left' carry_step
  refine and_congr (Iff.of_eq (congrArg (· ≤ _) (carry_blocks (w := w.add (.step i r x Output.refused []))))) ?_
  rw [this]
  rfl
theorem unmap {V : Scene E} {P : β → Record E → Prop} {f : α → β} {p : Asking E α} {s} (h : V.Wp P (f <$> p) s) :
    V.Wp (fun a => P (f a)) p s := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨h.1, fun r u => ih r (h.2 r u)⟩
    · exact x.elim

/-! ## After the change -/
variable (F T N C) (g : (z : Top) → z.Ans) (h : Digest) (t : Table)
def scene : Scene E := ⟨handled F h, T, N, C, g, t⟩
abbrev Held := Board F T N × (Party → ℕ → ℕ)
def Tidy (u : Held F T N) (s : Record E) : Prop := Inv (scene F T N C g h t) (carry _ u.1.1) u.1.2 u.2 s
theorem host_tidy (x : Move (scheme F T N)) (u : Held F T N) (s : Record E) (j : Tidy F T N C g h t u s) :
    (scene F T N C g h t).Wp (fun r s => Tidy F T N C g h t r.2 s) ((Flat.toSteps F T N C).host x u) s := by
  obtain ⟨⟨w, st⟩, num⟩ := u
  rcases x with z | ⟨i, r, c⟩ | i | ⟨_, x⟩
  · exact Scene.Wp.map (Scene.Wp.op (x := .ora z) (P := fun _ s' => s' = s) trivial fun _ _ => rfl) fun _ _ e => e ▸ j
  · have := Inv.host (V := scene F T N C g h t) (.step i r c) ((carry _ w, st), num) s j
    have e : (Flat.toSteps (handled F h) T N C).host (.step i r c) ((carry _ w, st), num) =
        (fun y => (y.1, (carry _ y.2.1.1, y.2.1.2), y.2.2)) <$> (Flat.toSteps F T N C).host (.step i r c) ((w, st), num) := by
      simp only [Flat.toSteps, hosting]
      have same : ¬ (carry (handled F h) w).Corrupt i ∧ (model _ T N).allows (carry (handled F h) w) i r c ∧
          (c.isLeft → ∀ t, ¬ (carry (handled F h) w).Started i r t) ↔ _ := and_congr carry_corrupt.not
        (and_congr carry_allows (imp_congr_right fun _ => forall_congr' fun _ => carry_started.not))
      by_cases v : ¬ w.Corrupt i ∧ (model F T N).allows w i r c ∧ (c.isLeft → ∀ t, ¬ w.Started i r t)
      swap; · exact (if_neg (mt same.1 v)).trans (Eq.symm (congrArg (_ <$> ·) (if_neg v)))
      refine (if_pos (same.2 v)).trans (Eq.symm ((congrArg (_ <$> ·) (if_pos v)).trans ?_))
      rw [carry_blocks]
      exact (mm ..).trans rfl
    exact unmap (e ▸ this :)
  · exact j
  · exact x.elim
/-- The acts, with no request for the hash of a sharing. -/
def sparing (p : Secrets) (n : ℕ) : Acts (Two (Op.Reply (E := E)) Nothing) E :=
  { Acts.asked F C p n with hash := fun | .sharing .. => pure 0 | x => op (.hash x) }
def fee (x : Op E) : ℕ := (names x).toNat
theorem host_free (x u) : Count.Weighs (sided fee 0) ((Flat.toSteps F T N C).host x u) 0 := by
  have rated p n : Count.Rated (sparing F C p n) (sided fee 0) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    constructor <;> intros <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | skip
    rename_i x
    cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
  have same (p n s r x) : step (Acts.asked F C p n) s r x = step (sparing F C p n) s r x := rfl
  have := Count.hosting F T N (u := sided fee 0) (d := 0) (k := 0) (ora := fun z => op (.ora z)) (go := fun w run s x g =>
    let i := s.secrets.id; let n := if x matches .start _ then blocks F T N .own w else g i run
    (·, update g i (update (g i) run n)) <$> step (.asked F C s.secrets n) s run x) (fun _ => costs_call _ le_rfl)
    (fun _ _ _ _ _ => costs_map (same .. ▸ (rated ..).step (by simp [Count.Rate.Covers]) ..)) x u
  rw [ite_self] at this
  exact this
/-- A program with no private oracle, as a program on the calls below. -/
def below {Q : Type} {R : Q → Type} : (y : Q ⊕ Empty) → Prog Q R (Two R Nothing y) | .inl x => call x | .inr e => e.elim
theorem aside_eq {Q : Type} {R : Q → Type} (ν : (e : Empty) → PMF (Nothing e)) (p : Prog (Q ⊕ Empty) (Two R Nothing) α) :
    aside ν p = p.via below := by
  unfold aside
  generalize (fun _ => none : (e : Empty) → Option (Nothing e)) = m
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg _ (funext ih)
    · exact x.elim
/-- The rest of a run of the layer for a dealt key. -/
def rest (q : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) (u : Held F T N) : Prog (Op E) Op.Reply Signer.Output :=
  (q.serve (Flat.toSteps F T N C).host u >>= fun r => (Flat.toSteps F T N C).last r.1 r.2).via below
theorem rest_obeys (q u) (j : Tidy F T N C g h t u .start) :
    Follows (handled F h) T N C g t (rest F T N C q u) .start ∧ Law.Calls names (rest F T N C q u) 0 := by
  refine ⟨?_, ?_⟩
  · exact (congrArg (Follows (handled F h) T N C g t · .start) (aside_eq (fun e => e.elim) _)).mp
      (Scene.Wp.follows (V := scene F T N C g h t) (P := fun _ _ => True) _
        ((Scene.Wp.serve (host_tidy F T N C g h t) _ j).bind fun _ _ _ => trivial))
  · refine (costs_via (w := sided fee 0) (w' := fee) ?_ (costs_add (m := 0)
      (costs_serve (w := fun _ => 0) (host_free F T N C) (Count.free q) u) fun _ => ?_)).calls fun _ => le_rfl
    · rintro (x | x)
      exacts [costs_call _ le_rfl, x.elim]
    · trivial

/-! ## The three stages -/
variable (G : Drawing)
def tail (p : Prog (Keygen.Call G F T N) (Keygen.Reply G F T N) (Forgery types)) (s : (toSteps G F T N C).σ) :=
  (p.serve (toSteps G F T N C).host s >>= fun r => (toSteps G F T N C).last r.1 r.2).via below
theorem tail_live (p) (u : Held F T N) : Graupel.Tamper.erase (IdealKeygen.erase (tail F T N C G p (none, some true, u))) =
    rest F T N C (Graupel.Tamper.erase (IdealKeygen.erase p)) u := by
  have strip {γ : Type} (p : Asking E γ) : Graupel.Tamper.erase (IdealKeygen.erase (((p.via (Graupel.Tamper.widen (D' := Change))).via
      (IdealKeygen.widen (D := G.X) (ρ' := Bodies))).via below)) = p.via below := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext ih)
    | ask x k ih =>
      rcases x with x | x
      · exact congrArg _ (funext ih)
      · exact x.elim
  induction p generalizing u with
  | ret a => exact congrArg Prog.ret (if_pos rfl)
  | draw q k ih => exact congrArg _ (funext fun b => ih b u)
  | ask y k ih =>
    rcases y with (x | d) | c
    · have split {γ δ : Type} (p : Prog _ _ γ) (f : γ → Prog _ _ δ) : Graupel.Tamper.erase (IdealKeygen.erase (Prog.via
          (below (R := IdealKeygen.Drawn (Named (Op.Reply (E := E)) Change) G.X Bodies)) (p >>= f))) =
          Graupel.Tamper.erase (IdealKeygen.erase (p.via below)) >>= fun a =>
            Graupel.Tamper.erase (IdealKeygen.erase ((f a).via below)) :=
        (congrArg _ ((congrArg _ (Hop.via_bind ..)).trans (Hop.via_bind ..))).trans (Hop.via_bind ..)
      have host : (toSteps G F T N C).host (.inl (.inl x)) (none, some true, u) = (fun r => (r.1, none, some true, r.2)) <$>
          (((Flat.toSteps F T N C).host x u).via Graupel.Tamper.widen).via IdealKeygen.widen :=
        (congrArg (_ <$> ·) (Hop.via_map ..)).trans (mm ..)
      refine (congrArg (fun p => Graupel.Tamper.erase (IdealKeygen.erase (Prog.via below p))) ((Law.bind_assoc ..).trans
        ((congrArg (· >>= _) host).trans (bm ..)))).trans ((split ..).trans ?_)
      refine (congrArg₂ (· >>= ·) (strip _) (funext fun r : x.Reply × Held F T N => ih r.1 r.2)).trans (Eq.symm ?_)
      exact (congrArg (Prog.via below) (Law.bind_assoc ..)).trans (Hop.via_bind ..)
    · exact ih () u
    · exact ih none u
/-- No step has run. -/
def Unused (u : Held F T N) : Prop := u.1.1.pub = t ∧ u.1.1.events = C.toList.map (Event.corrupt (S := scheme F T N)) ∧ ∀ i,
  (u.1.2 i).secrets.id = i ∧ (u.1.2 i).secrets.T = T ∧ (u.1.2 i).run = (fun _ => .idle) ∧ (u.1.2 i).batch = fun _ => none
theorem tail_changes (p) (u : Held F T N) (j : Unused F T N C t u) :
    Changes F T N C g t (IdealKeygen.erase (tail F T N C G p (none, none, u))) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask y k ih =>
    rcases y with ((z | _ | _ | ⟨_, x⟩) | d) | c
    · exact ⟨rfl, fun r _ => ih r⟩
    · exact ih _
    · exact ih _
    · exact x.elim
    · obtain ⟨rfl, events, fresh⟩ := j
      refine ⟨rfl, fun W e => ?_⟩
      obtain rfl : W = _ := e
      have := rest_obeys F T N C g (d.handle.getD (F.hash (.sharing (changed d u.1.1.pub
        (g (.inr (place d F.name u.1.1.pub)))).toPublished T N))) (changed d u.1.1.pub (g (.inr (place d F.name u.1.1.pub))))
        (Graupel.Tamper.erase (IdealKeygen.erase (k ()))) (board F T N C d 0 (g (.inr (place d F.name u.1.1.pub))) u.1, u.2) ?_
      · rw [← tail_live] at this
        exact this
      have run i r : State.run ((board F T N C d 0 (g (.inr (place d F.name u.1.1.pub))) u.1).2 i) r = .idle :=
        congrFun (fresh i).2.2.1 r
      refine ⟨fun i => ⟨(fresh i).1, (fresh i).2.1, rfl, rfl⟩, fun i v => carry_corrupt.2 ?_, fun i r _ => run i r, Nat.zero_le _,
        nofun, fun i r => ?_, fun i rid => ?_, fun i r _ _ v => ?_, fun i r _ _ v => ?_⟩
      · exact (congrArg (Event.corrupt i ∈ ·) events).mpr (List.mem_map_of_mem (Finset.mem_toList.2 v))
      · rw [run]; trivial
      · exact (congrArg (Order.TieBatch _ _ i rid) (congrFun (fresh i).2.2.2 rid)).mpr fun _ => rfl
      · rw [run] at v; exact v.elim
      · rw [run] at v; exact v.elim
    · exact ih none
theorem tail_chooses (p) (u : Held F T N) (j : Unused F T N C t u) : Chooses G F T N C g t (tail F T N C G p (some (), none, u)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask y k ih =>
    rcases y with ((z | _ | _ | ⟨_, x⟩) | d) | c
    · exact ⟨rfl, fun r _ => ih r⟩
    · exact ih _
    · exact ih _
    · exact x.elim
    · exact ih ()
    · exact fun b => tail_changes F T N C g (fill b t) G (k (some b)) (({ u.1.1 with pub := fill b u.1.1.pub }, u.1.2), u.2)
        ⟨congrArg (fill b) j.1, j.2⟩
end Orderly
theorem ordered_holds : Ordered := fun G _ F T N C A _ _ _ g i => by
  rw [show (toSteps G F T N C).run A i = _ from Orderly.aside_eq ..]
  exact fun K => Orderly.tail_chooses F T N C g i.1 G _ _ ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
end Graupel.Flat.Tamper
