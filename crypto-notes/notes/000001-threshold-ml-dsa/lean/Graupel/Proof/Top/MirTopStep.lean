import Graupel.Proof.Top.MirBatchAll
import Graupel.Proof.Top.MirSignAll
import Graupel.Proof.Top.MirTopRel
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel: each move of the adversary keeps the relation -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α : Type}
open Graupel.Proof.Up (beside avg_under host_on)

/-! ## The log -/
section
variable (v : Log (scheme F T N)) (i : Party) (r : ℕ) (x : Command types ⊕ Input) (o o' : Output) (n n' : List (Note types))
theorem blocks_add : blocks F T N (v.add (.step i r x o n)) = blocks F T N (v.add (.step i r x o' n')) := by
  rcases x with (_ | _ | _ | _ | (_ | _)) | _ <;> rfl
theorem started_add (j run t) : (v.add (.step i r x o n)).Started j run t → (v.add (.step i r x o' n')).Started j run t := by
  rintro ⟨a, b, m⟩
  rcases List.mem_cons.1 m with e | m
  · cases e; exact ⟨_, _, List.mem_cons_self ..⟩
  · exact ⟨a, b, List.mem_cons_of_mem _ m⟩
theorem attempts_add : attempts F T N (v.add (.step i r x o n)) = attempts F T N (v.add (.step i r x o' n')) :=
  Set.ext fun _ => ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, started_add v i r x o o' n n' _ _ _ e, f⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, started_add v i r x o' o n' n _ _ _ e, f⟩⟩
theorem blocks_le : blocks F T N v ≤ blocks F T N (v.add (.step i r x o n)) := Nat.le_add_left ..
variable {x}
theorem blocks_input {p y} (e : input p x = some y) : blocks F T N v + y.size ≤ blocks F T N (v.add (.step i r x o n)) := by
  by_cases c : y.size = 0
  · rw [c]; exact blocks_le ..
  cases y <;> first | exact (c rfl).elim | skip
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.other.inl => cases e; exact (Nat.add_comm ..).le
  case inl.sign.inr => simp only [input] at e; split_ifs at e; cases e
  all_goals first | cases e | (cases x <;> cases e)
theorem input_sign {p S rid I msg} (e : input p x = some (.sign S rid I msg)) :
    x = .inl (.sign ⟨⟨p.table.pk, committee p.T p.N⟩, S, msg, .inr (rid, I)⟩) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.sign.inr => simp only [input] at e; split_ifs at e with h; cases e; rw [h]
  all_goals first | cases e | (cases x <;> cases e)
end
/-! ## Step W1 alone opens commitments -/
theorem leaves_bind {β : Type} {P : β → Prop} {p : Code E α} {k : α → Code E β} (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_map {β : Type} {P : β → Prop} {p : Code E α} {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := leaves_bind h
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Code E α) := h
theorem step_opens (s : State E) (r : ℕ) (x : Input) : Leaves (fun y => ∀ v o k, y.1 = .openers v o k →
    ∃ t view b kept rid I msg, x = .sign t.signers rid I msg ∧ s.batch rid = some (.ready t view b kept)) (step s r x) := by
  unfold step
  dsimp only
  split
  case h_5 =>
    split
    · split_ifs with u
      · exact leaves_bind fun _ => leaves_bind fun _ => leaves_bind fun _ _ _ _ _ => ⟨_, _, _, _, _, _, _, by rw [u.1], ‹_›⟩
      · exact nofun
    · exact nofun
  all_goals repeat' first
    | (refine leaves_pure ?_; intro _ _ _ h; cases h; done)
    | (refine leaves_map fun _ => ?_; intro _ _ _ h; cases h; done)
    | refine leaves_bind fun _ => ?_
    | split
namespace Ground
theorem Sim.leaves {G : Ground F T N C} {β p l w} {a : Code E α} {b : Mixed (E := E) T N C β} {P} {Q : α → Prop} (q : Leaves Q a)
    (h : G.Sim p a b l w P) : G.Sim p a b l w fun x l' y w' => P x l' y w' ∧ Q x := fun X Y d e => by
  have (a : Code E α) (q : Leaves Q a) : ∀ l, Hop.val (G.left p) X a l ≤ Hop.val (G.left p) (fun x l' => if Q x then X x l' else 0) a l := by
    induction a with
    | ret x => intro l; rw [val_ret, val_ret, if_pos (show Q x from q)]
    | draw _ k ih => intro l; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b (q b) l
    | ask x k ih => intro l; rw [val_ask, val_ask]; exact avg_le_avg fun r _ => ih _ (q _) _
  refine (this a q l).trans (h _ Y (fun x l' u => by rw [d x l' u, ite_self]) fun x l' y w' u => ?_)
  split_ifs with m
  exacts [e _ _ _ _ ⟨u, m⟩, zero_le]
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l l' : Seen E} {H : Holding F T N} {w w' : Under E T N C}

/-- Each step of a party keeps the relation. -/
theorem keeps (G : Ground F T N C) (s : State E) (r : ℕ) (x : Input) : G.Keeps s r x := by
  cases h : s.run r <;> cases x
  case idle.start => exact G.keeps_start h _
  case coinCommitted.coinCommitments => exact G.keeps_commitments h _
  case coinOpened.coinOpeners => exact G.keeps_coin h _
  case bound.bodies => exact G.keeps_bodies h _
  case idle.sign => exact G.keeps_sign h _ _ _ _
  case opened.openers => exact G.keeps_opened h _
  case told.values => exact G.keeps_told h _
  all_goals
    intro i g l w _ _ all m _
    have h' : s.bare.run r = (s.run r).bare := rfl
    rw [h] at h'
    simp only [step, thin, h, h', Run.bare]
    exact .pure (.refuse all m)
theorem Rel.after (h : G.Rel c l H w) {i : Party} {r : ℕ} {x : Command types ⊕ Input} {x' : Input} (hi : i ∉ C)
    (ok : (model F T N).allows c.log i r x) (once : x.isLeft → ∀ t, ¬ c.log.Started i r t) (size : blocks F T N c.log + x'.size ≤ blocks F T N (c.log.add (.step i r x Output.refused [])))
    (sign : ∀ S rid I msg, x' = .sign S rid I msg → x = .inl (.sign ⟨⟨G.table.pk, committee T N⟩, S, msg, .inr (rid, I)⟩))
    (sub : l ⊆ l') {y : Output × State E} {y' : Output × State E × Numbers} (out : y'.1 = y.1) (bare : y'.2.1 = y.2.bare)
    (all : G.Global l' w') (me : G.Member l' w' i y.2 y'.2.2 ∨ Outside N i y.2) (frame : Frame w w' i)
    (next : w'.mem.next ≤ w.mem.next + x'.size) (logs : G.Logs w w' i x' y.1 l')
    (opens : ∀ v o k, y.1 = .openers v o k → ∃ q, x = .inl (.sign q) ∧ i ∈ q.signers) :
    G.Rel ⟨c.log.add (.step i r x y.1 (notes y.1)), update c.state i y.2, ()⟩ l'
      ⟨H.log.add (.step i r x y'.1 (notes y'.1)), update H.state i y'.2.1, update H.numbers i y'.2.2⟩ w' := by
  refine ⟨by rw [h.log, out], h.pub, fun j => Iff.trans ?_ (h.corrupt j), fun j a b o n m => ?_, ?_, fun j a b o n v m u => ?_,
    (congrArg _ (attempts_add ..)).trans_le ok.2, ?_, all, fun j hj => ?_, fun e m => ?_⟩
  · exact ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩
  · rcases List.mem_cons.1 m with e | m
    · cases e; rfl
    · exact h.noted _ _ _ _ _ m
  · rintro j a t t' ⟨o, n, m⟩ ⟨o', n', m'⟩
    rcases List.mem_cons.1 m with e | z <;> rcases List.mem_cons.1 m' with e' | z'
    · cases e; cases e'; rfl
    · cases e; exact (once rfl _ ⟨_, _, z'⟩).elim
    · cases e'; exact (once rfl _ ⟨_, _, z⟩).elim
    · exact h.once _ _ _ _ ⟨_, _, z⟩ ⟨_, _, z'⟩
  · rcases List.mem_cons.1 m with e | m
    · cases e
      cases z : y.1 <;> rw [z] at u <;> first | exact opens _ _ _ z | cases u
    · exact h.released _ _ _ _ _ _ m u
  · exact next.trans (((Nat.add_le_add_right h.next _).trans size).trans_eq (blocks_add ..))
  · by_cases e : j = i
    · subst e
      have a : update c.state j y.2 j = y.2 := update_self ..
      exact ⟨(update_self ..).trans (bare.trans (congrArg State.bare a.symm)),
        me.imp (congrArg₂ (G.Member l' w' j) a (update_self j y'.2.2 H.numbers)).mpr (congrArg (Outside N j) a).mpr⟩
    · have a : update c.state i y.2 j = c.state j := update_of_ne e ..
      exact ⟨(update_of_ne e ..).trans ((h.members j hj).1.trans (congrArg State.bare a.symm)),
        (h.members j hj).2.imp (fun m => (congrArg₂ (G.Member l' w' j) a (update_of_ne e y'.2.2 H.numbers)).mpr
          (m.frame sub fun n u => frame n j u e)) (congrArg (Outside N j) a).mpr⟩
  · rcases logs e m with m | ⟨a, t, msg, o, k, b, d, f, u, v⟩
    · obtain ⟨t, msg, run, o, k, a, b, d, f⟩ := h.logged e m
      exact ⟨t, msg, run, o, k, List.mem_cons_of_mem _ a, b, d.mono sub, f⟩
    · refine ⟨t, msg, r, o, k, List.mem_cons.2 (.inl ?_), f, u, v⟩
      rw [a, sign _ _ _ _ b, d]; rfl
/-- A step that refuses changes the log alone. -/
theorem Rel.refused (h : G.Rel c l H w) {i : Party} {r : ℕ} {x : Command types ⊕ Input} (hi : i ∉ C)
    (ok : (model F T N).allows c.log i r x) (once : x.isLeft → ∀ t, ¬ c.log.Started i r t) :
    G.Rel ⟨c.log.add (.step i r x Output.refused []), update c.state i (c.state i), ()⟩ l
      ⟨H.log.add (.step i r x Output.refused []), update H.state i (State.bare (c.state i)), update H.numbers i (H.numbers i)⟩ w :=
  h.after (x' := .coinOpeners fun _ => none) (y := (.refused, c.state i)) (y' := (.refused, State.bare (c.state i), H.numbers i))
    hi ok once (blocks_le ..) nofun (List.Subset.refl _) rfl rfl h.global (h.members i hi).2 (fun _ _ _ _ => .refl ..)
    (Nat.le_add_right ..) (.same rfl) nofun
theorem _root_.Graupel.Mirror.Outside.refuses {i : Party} {s : State E} (h : Outside N i s) (g r x) :
    step s r x = pure (.refused, s) ∧ thin (T := T) (N := N) (C := C) F s.bare g r x = pure (.refused, s.bare, g) := by
  obtain ⟨a, b, d, e, f⟩ := h
  have e' : s.bare.run r = .idle := by show (s.run r).bare = _; rw [e]; rfl
  have f' (rid) : s.bare.batch rid = none := by show (s.batch rid).map _ = _; rw [f]; rfl
  have no (t : Task) : ¬ (s.secrets.id ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < s.secrets.N) :=
    fun u => by have := u.2.2 _ u.1; rw [b, d] at this; omega
  cases x <;> simp only [step, thin, e, e', f, f', and_self]
  exact ⟨if_neg (no _), if_neg (no _)⟩

/-! ## The hosts at the tables -/
theorem left_listing (p : Secrets) :
    (fun x t => fixed G.cells (listing F C (fun z => call (Sum.inl z)) freshly p x t)) = G.left p := by
  funext x t
  cases x with
  | oracle z => rfl
  | hash x => rfl
  | prf j x =>
    refine (fixed_map ..).trans (congrArg (PMF.map _) ?_)
    unfold keyed key
    split_ifs
    · rfl
    · cases x
      exacts [rfl, rfl, PMF.bind_pure _]
theorem below_ora (z) (Φ) (s : G.low.beneath.σ) : avg (G.low.beneath.host (.ora z) s) Φ = Φ (G.below z, s) := by
  obtain ⟨⟨T', mem⟩, ⟨⟨κ, st, inputs⟩, lots, drawn⟩, read⟩ := s
  refine (avg_under ..).trans ((val_map ..).trans ((val_map ..).trans ((val_call G.low.above (Sum.inl (.ora z)) ..).trans ?_)))
  refine (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
  exact (Low.val_seal (G := G.low) (.ora z) _).trans (avg_pure ..)
theorem val_relay (z : Oracle) (Y) (s) : Hop.val (Up.beside G.side G.low.beneath.host) Y (relay T N C z) s = Y (G.ora z) s := by
  have top (z Y) : Hop.val (Up.beside G.side G.low.beneath.host) Y (call (Sum.inl (Wide.Call.ora z))) s = Y (G.below z) s :=
    (val_call (Up.beside G.side G.low.beneath.host) (Sum.inl (Wide.Call.ora z)) ..).trans (below_ora ..)
  cases z
  case coinCommit tid i o => exact (val_map ..).trans (top (.inr (.coin tid i, o)) _)
  case wCommit rid a i o => exact (val_map ..).trans (top (.inr (.w rid a i, o)) _)
  case gate => exact (val_call (Up.beside G.side G.low.beneath.host) (Sum.inr _) ..).trans (avg_pure ..)
  all_goals exact top ..
theorem val_thin {p : Secrets} {r : (y : Call E ⊕ Below (E := E) T N C) → Lower (E := E) T N C (Two Call.Ans Wide.Call.Reply y)}
    (h : ∀ y Y s, Hop.val (Up.beside G.side G.low.beneath.host) Y (r y) s = avg (G.mixed p y s) fun u => Y u.1 u.2)
    (b : Mixed (E := E) T N C α) (Y) : ∀ s, Hop.val (Up.beside G.side G.low.beneath.host) Y (b.via r) s = Hop.val (G.mixed p) Y b s := by
  induction b with
  | ret a => exact fun s => (val_pure ..).trans (val_pure _ Y a s).symm
  | draw q k ih => exact fun s => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask y k ih =>
    exact fun s => (val_bind ..).trans ((h ..).trans ((congrArg _ (funext fun u => ih _ _)).trans (val_ask ..).symm))

/-- A move keeps the relation, unless two listed inputs collide. -/
theorem move_le (d : G.Sound) (h : G.Rel c l H w) (x : Move (scheme F T N)) (Φ Φ')
    (dead : ∀ r c' l', ¬ Apart F l' → Φ (r, c', l') = 0)
    (next : ∀ r c' l' H' w', G.Rel c' l' H' w' → Φ (r, c', l') ≤ Φ' (r, H', G.low.up w')) :
    avg (G.leftGame.host x (c, l)) Φ ≤ avg (G.rightGame.host x (H, G.low.up w)) Φ' := by
  refine (congrArg (avg · Φ) (host_on ..)).trans_le (le_of_le_of_eq ?_ (avg_under ..).symm)
  cases x with
  | oracle z =>
    refine ((avg_pure ..).trans_le (next _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
    exact (val_map _ _ (relay T N C z) (·, H) _).trans (val_relay ..)
  | corrupt i =>
    refine ((avg_pure ..).trans_le (next _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
    exact val_pure _ _ (none, H) _
  | ideal _ x => exact x.elim
  | step i r x =>
    show avg (fixed _ (if _ then _ else _)) _ ≤ Hop.val _ _ (if _ then _ else _) _
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i r x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i r t)
    swap
    · refine (congrArg (fun q => avg (fixed G.cells q) Φ) (if_neg ok)).trans_le (le_of_le_of_eq ?_
        (congrArg (Hop.val _ _ · _) (if_neg (h.log ▸ ok))).symm)
      refine ((avg_pure ..).trans_le (next _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
      exact val_pure _ _ (none, H) _
    refine (congrArg (fun q => avg (fixed G.cells q) Φ) (if_pos ok)).trans_le (le_of_le_of_eq ?_
      (congrArg (Hop.val _ _ · _) (if_pos (h.log ▸ ok))).symm)
    have hi : i ∉ C := fun m => ok.1 ((h.corrupt i).2 m)
    obtain ⟨bare, m⟩ := h.members i hi
    refine (congrArg (avg · Φ) (fixed_map ..)).trans_le ((Hyb.avg_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm))
    rw [bare, show input (State.bare (c.state i)).secrets x = input (State.secrets (c.state i)) x from rfl]
    cases e : input (State.secrets (c.state i)) x with
    | none =>
      refine ((avg_pure ..).trans_le ?_).trans_eq (val_pure ..).symm
      exact next _ _ _ _ _ (h.refused hi ok.2.1 ok.2.2)
    | some y =>
      rcases m with m | m
      swap
      · have k := m.refuses (F := F) (T := T) (C := C) (H.numbers i) r y
        simp only [Option.elim]
        rw [k.1, k.2]
        refine ((avg_pure ..).trans_le ?_).trans_eq (val_pure ..).symm
        exact next _ _ _ _ _ (h.refused hi ok.2.1 ok.2.2)
      have size := blocks_input c.log i r .refused [] e
      have k := Sim.leaves (step_opens ..) (G.keeps (c.state i) r y i _ l w d hi h.global m
        (((Nat.add_le_add_right h.next _).trans size).trans ok.2.1.1)).grown
      refine (congrArg (avg · _) (Up.fixed_serve ..)).trans_le (le_of_le_of_eq ?_ (val_thin (p := G.secrets i) ?_ ..).symm)
      · rw [left_listing, m.secrets]
        refine k (fun (a : Output × State E) l' => Φ (some (a.1, notes a.1),
          ⟨c.log.add (.step i r x a.1 (notes a.1)), update c.state i a.2, ()⟩, l')) _ (fun _ _ u => dead _ _ _ u) fun a l' b w' ⟨u, op⟩ => ?_
        have := next (some (a.1, notes a.1)) _ _ _ _ (h.after hi ok.2.1 ok.2.2 size (fun _ _ _ _ z => by
          subst z; rw [input_sign e, m.secrets]; rfl) u.2.1 u.1.out u.1.bare u.1.global (.inl u.1.member) u.1.frame u.1.next u.1.logs
          fun _ _ _ z => by
            obtain ⟨t, _, _, _, rid, _, _, rfl, q⟩ := op _ _ _ z
            exact ⟨_, input_sign e, (m.batches rid _ q).1.2.1⟩)
        rwa [← u.1.out] at this ⊢
      · rintro ((z | z | ⟨j, z⟩) | z) Y s
        · exact (val_relay ..).trans (avg_pure (G.ora z, s) fun u => Y u.1 u.2).symm
        · exact (val_pure ..).trans (avg_pure (F.hash z, s) fun u => Y u.1 u.2).symm
        · refine Eq.trans ?_ (avg_pure (G.ans (G.secrets i) (.prf j z), s) fun u => Y u.1 u.2).symm
          show Hop.val _ _ (keyed F C _ (State.bare (c.state i)).secrets j z) _ = Y (if _ then _ else _) _
          unfold keyed State.bare
          rw [m.secrets]
          split_ifs
          exacts [val_pure .., (val_call (Up.beside G.side G.low.beneath.host) (Sum.inr _) ..).trans (avg_pure ..)]
        · exact val_call (Up.beside G.side G.low.beneath.host) (Sum.inl z) ..
/-- A state in which two listed inputs collide stays lost. -/
theorem move_dead (u : ¬ Apart F l) (x : Move (scheme F T N)) (Φ) (dead : ∀ r c' l', ¬ Apart F l' → Φ (r, c', l') = 0) :
    avg (G.leftGame.host x (c, l)) Φ = 0 := by
  refine (congrArg (avg · Φ) (host_on ..)).trans ?_
  cases x with
  | oracle z => exact (avg_pure ..).trans (dead _ _ _ u)
  | corrupt i => exact (avg_pure ..).trans (dead _ _ _ u)
  | ideal _ x => exact x.elim
  | step i r x =>
    show avg (fixed _ (if _ then _ else _)) _ = _
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i r x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i r t)
    swap
    · exact (congrArg (fun q => avg (fixed G.cells q) Φ) (if_neg ok)).trans ((avg_pure ..).trans (dead _ _ _ u))
    refine (congrArg (fun q => avg (fixed G.cells q) Φ) (if_pos ok)).trans ?_
    refine (congrArg (avg · Φ) (fixed_map ..)).trans ((Hyb.avg_map ..).trans ?_)
    cases input (State.secrets (c.state i)) x with
    | none => exact (avg_pure ..).trans (dead _ _ _ u)
    | some y =>
      refine (congrArg (avg · _) (Up.fixed_serve ..)).trans ?_
      rw [left_listing]
      exact val_dead (X := fun (a : Output × State E) l' => Φ (some (a.1, notes a.1),
        ⟨c.log.add (.step i r x a.1 (notes a.1)), update c.state i a.2, ()⟩, l')) (fun _ _ v => dead _ _ _ v) _ u
end Ground
end Graupel.Mirror
