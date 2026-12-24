import Graupel.Adaptive.Keys.Witness.Controls
import Graupel.Moves.Witness.Spec
import Graupel.Witness.Resharing.CountsAfter
/-! # The game across resharing at fixed answers of the oracles -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_all sure_skip sure_pure sure_call sure_serve_bind sure_leaves)
open Graupel.Adaptive.After.Control (passes Keyed serve_then)
open Graupel.Reshare.AfterKeygen (dealing machines title)
open Graupel.Reshare.Control (Acts Rings Matched Opened shares)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α β : Type} {g : (z : Query kem.CT) → z.Ans}
attribute [local irreducible] rings Tamper.Short

/-! ## The key store -/
theorem stores : Stores := fun E L kem F prf ek i x g => by
  rcases x with z | x | x
  iterate 2 rfl
  show ((store F i x g).via _).via _ = pure _
  rw [via_via]
  cases x with
  | draw me => by_cases h : me.val < 128 <;> simp only [store, Ring.answer, h, if_true, if_false] <;> rfl
  | send r me => by_cases h : me.val < 128 <;> simp only [store, Ring.answer, h, if_true, if_false] <;> rfl
  | link r me k => simp only [store, Ring.answer]; cases g.sent r k <;> rfl
  | tag ref | test ref => cases ref <;> rfl
  | keep r rid handle share N =>
    have e : each 128 (fun j : Party => (if j = i then pure 0 else call (Need.prf (.made r (newNo j)) (g.made r (newNo j))
        (.stored rid (min i j) (max i j))) : Prog (Need L kem.CT) Need.Ans Key).via fun x => (meets ek g.dk x).via (fixing prf)) =
        pure fun j => if j = i then 0 else prf (g.made r (newNo j)) (.stored rid (min i j) (max i j)) := by
      refine Eq.trans (congrArg _ (funext fun j => ?_)) (each_pure _); split_ifs <;> rfl
    simp only [store, via_bind, via_each]
    erw [e]
    refine congrArg (fun held => Prog.ret ((), ({ g with held } : Ring kem))) (funext fun j => ?_)
    by_cases h : j = i
    · subst h
      rw [update_self, if_pos rfl, record]
      refine congrArg (fun f => prf g.hk (.coinKey handle (F.hash (.inr (.record share f))))) (funext fun k => ?_)
      split_ifs <;> rfl
    · rw [update_of_ne h, if_neg h, if_neg h]
  | _ => rfl
variable (g) in
def prfOf (k : Key) (x : PrfIn kem.CT) : x.Ans := g (.inr (k, x))
variable (g) in
def oraOf (z : Oracles) : z.Ans := g (.inl z)
variable (F g) in
/-- The functions of the static game that g fixes. -/
abbrev under : Prims E L kem.CT := keyed F (prfOf g)
theorem sure_code {p : Reshare.Steps E L kem.CT α} {ek i ρ P} (h : Acts (under F g) (oraOf g) ek i p ρ P) :
    Sure g (p.serve (answers F ek i) ρ) P := by
  refine (Adaptive.Control.sure_via (g := g) (g' := oraOf g) (r := fixing (prfOf g)) (by rintro (_ | _) _ _ _ <;> rfl)).1 ?_
  rw [via_serve, show (fun x s => (answers F ek i x s).via (fixing (prfOf g))) = _ from funext₂ (stores E L kem F _ ek i)]
  exact h

/-! ## Single moves -/
variable (F) in
abbrev Conf := Config (scheme F)
variable (g) in
def Plays (p : Player F α) (w : Conf F) (P : α × Conf F → Prop) : Prop := Sure g (p.serve (model F).answer w) P
theorem Plays.bind {p : Player F α} {f : α → Player F β} {w P P'} (h : Plays g p w P)
    (h' : ∀ r, P r → Plays g (f r.1) r.2 P') : Plays g (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
theorem Plays.map {p : Player F α} {f : α → β} {w} {P : β × Conf F → Prop} (h : Plays g p w fun r => P (f r.1, r.2)) :
    Plays g (f <$> p) w P := h.bind fun _ u => u
theorem plays_asks {w : Conf F} {p : Prog (Query kem.CT) Query.Ans α} {P : α → Prop} (h : Sure g p P) :
    Plays g (asks F p) w fun r => P r.1 ∧ r.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
variable (F g) in
/-- The step of machine s from the state m ends in a reply and a state that meet Q. -/
def Does (ek : Seat L → kem.EK) (s : Seat L) (run : ℕ) (m : Machine E L kem) (x : Input' L kem)
    (Q : (Output ⊕ Reply kem.CT) × Machine E L kem → Prop) : Prop :=
  Acts (under F g) (oraOf g) ek s.2 ((knowing F ek m.1).step run x) m.2 fun y => Q (y.1.1, y.1.2, y.2)
/-- The state of the game after a step of i with the reply o and the new state m. -/
def stepped (w : Conf F) (i : Seat L) (run : ℕ) (x : Input' L kem) (o : Output ⊕ Reply kem.CT) (m : Machine E L kem) : Conf F :=
  ⟨w.log.add (.step i run x o (notes (w.state i).1.1.table.pk o)),
    @update _ _ (fun a b => propDecidable (a = b)) w.state i (m, (w.state i).1 :: (w.state i).2), (w.shared.1, w.shared.2 ∪ told x)⟩
theorem stepped_same {w : Conf F} {i run x o m} : (stepped w i run x o m).state i = (m, (w.state i).1 :: (w.state i).2) := dif_pos rfl
theorem stepped_ne {w : Conf F} {i j run x o m} (h : j ≠ i) : (stepped w i run x o m).state j = w.state j := dif_neg h
theorem answer_step {w : Conf F} {i run x Q} (ok : Steps F w.log i run x) (h : Does F g w.shared.1 i run (w.state i).1 x Q) :
    Sure g ((model F).answer (.step i run x) w) fun r => ∃ o m, Q (o, m) ∧
      r = (some (o, notes (w.state i).1.1.table.pk o), stepped w i run x o m) := by
  have aside {γ : Type} {p : Prog (Query kem.CT) Query.Ans γ} {z P} (u : Sure g p fun a => P (a, z)) :
      Sure g ((onOracles p).serve ((scheme F).link w.log.Corrupt i) z) P := by
    induction p with
    | ret a => exact u
    | draw q k ih => exact fun b m => ih b (u b m)
    | ask z k ih => exact ih _ u
  erw [Model.answer.eq_2, if_pos ok]
  exact sure_skip fun _ => sure_bind.2 (aside (sure_map.2 (Sure.mono (sure_code h) fun y u => ⟨_, _, u, rfl⟩)))
theorem answer_fall (w : Conf F) (i) : (model F).answer (.corrupt i) w =
    pure (if w.log.Corrupt i then (none, w) else (some (w.state i), { w with log := w.log.add (.corrupt i) })) := by
  erw [Model.answer.eq_3]
  by_cases c : w.log.Corrupt i
  · rw [if_pos c, if_neg fun u => u.2 c]
  · rw [if_neg c, if_pos ⟨trivial, c⟩]
theorem plays_fall {w : Conf F} {i P} {k : Option (History E L kem) → Player F α} (a : w.log.Corrupt i → Plays g (k none) w P)
    (b : ¬ w.log.Corrupt i → Plays g (k (some (w.state i))) { w with log := w.log.add (.corrupt i) } P) : Plays g (fall F i >>= k) w P := by
  refine sure_bind.2 ((congrArg (Sure g · _) (answer_fall w i)).mpr ?_)
  split_ifs with c
  exacts [a c, b c]

/-! ## Logs, read in the static game -/
section
variable (F' : Prims E L kem.CT)
def downEvent : Threshold.Event (scheme F) → Threshold.Event (Reshare.scheme F')
  | .step i run x o n => .step i run x o n
  | .corrupt i => .corrupt i
def downLog (w : Log (scheme F)) : Log (Reshare.scheme F') := ⟨w.pub, w.events.map (downEvent F')⟩
variable {F'} {w : Log (scheme F)}
theorem mem_down {e} : downEvent F' e ∈ (downLog F' w).events ↔ e ∈ w.events :=
  List.mem_map_of_injective (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl)
theorem step_down {i run x o n} : .step i run x o n ∈ (downLog F' w).events ↔ .step i run x o n ∈ w.events := mem_down (e := .step ..)
theorem corrupt_down {i} : (downLog F' w).Corrupt i ↔ w.Corrupt i := mem_down (e := .corrupt i)
theorem started_down {i run c} : (downLog F' w).Started i run c ↔ w.Started i run c := exists₂_congr fun _ _ => step_down
theorem noted_down {i run c} : (downLog F' w).Noted i run c ↔ w.Noted i run c :=
  exists₃_congr fun _ _ _ => and_congr_left fun _ => step_down
theorem allows_down {i run x} : (Reshare.model F').allows (downLog F' w) i run x ↔ (model F).allows w i run x := by
  have b (w : Log (scheme F)) : Reshare.blocks (downLog F' w) = blocks w ∧ Reshare.requests (downLog F' w) = requests w := by
    rw [Reshare.blocks, blocks, Reshare.requests, requests, downLog, List.map_map, List.map_map]
    constructor <;> refine congrArg _ (List.map_congr_left fun e _ => ?_) <;>
      rcases e with ⟨_, _, (_ | _ | _ | _ | (_ | _) | _) | _, _, _⟩ | _ <;> rfl
  have a (w : Log (scheme F)) : Reshare.attempts (downLog F' w) = attempts w := by
    simp only [Reshare.attempts, attempts, started_down]
  exact and_congr (by rw [← (b _).1]; rfl) (and_congr (by rw [← a]; rfl) (by rw [← (b _).2]; rfl))
end
/-- The number of steps in the log. -/
def count (w : Log (scheme F)) : ℕ := w.events.countP (· matches .step ..)
theorem count_down (F') (w : Log (scheme F)) : (Reshare.Control.taken (downLog F' w)).length = count w := by
  rw [Reshare.Control.taken, ← List.countP_eq_length_filter, downLog, List.countP_map]
  exact congrArg (List.countP · _) (funext fun e => by cases e <;> rfl)
theorem allows_few {w : Log (scheme F)} (h : count w < 2 ^ 30) (i run x) : (model F).allows w i run x :=
  (allows_down (F' := F)).1 (Reshare.Control.allows_any ((count_down F w).trans_lt h) ..)
theorem started_add {w : Log (scheme F)} {i j run run' y c o m} (h : (w.add (.step j run y o m)).Started i run' c) :
    w.Started i run' c ∨ i = j ∧ run' = run ∧ y = .inl c := by
  obtain ⟨o', m', e⟩ := h
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨o', m', e⟩
theorem started_fall {w : Log (scheme F)} {i j run c} : (w.add (.corrupt j)).Started i run c ↔ w.Started i run c := by
  simp [Log.Started, Log.add]
theorem corrupt_add {w : Log (scheme F)} {i j run y o m} : (w.add (.step j run y o m)).Corrupt i ↔ w.Corrupt i := by
  simp [Log.Corrupt, Log.add]
theorem corrupt_fall {w : Log (scheme F)} {i j} : (w.add (.corrupt j)).Corrupt i ↔ i = j ∨ w.Corrupt i := by
  simp [Log.Corrupt, Log.add]
/-- The commands that machines were given, by machine and run. -/
abbrev Orders (L : Line) (kem : Kem) := Seat L → ℕ → Command (types L kem.EK) → Prop
/-- The log has the public values y and n steps at most, the machines of D have fallen, each run was started as cmd allows,
the list of keys is that of y, and the adversary runs the fallen machines outside C. -/
structure Stand (y : Given L kem) (C D : Finset (Seat L)) (n : ℕ) (cmd : Orders L kem) (w : Conf F) (z : Taken E L kem) : Prop where
  (pub : w.log.pub = y) (short : count w.log ≤ n) (corrupt : ∀ i, w.log.Corrupt i ↔ i ∈ D)
  (started : ∀ i run c, w.log.Started i run c → cmd i run c) (keys : w.shared.1 = y.2) (side : ∀ s ∉ C, (z s).isSome ↔ s ∈ D)
variable {y : Given L kem} {C D : Finset (Seat L)} {n : ℕ} {cmd : Orders L kem} {w : Conf F} {z : Taken E L kem}
theorem Stand.more {n' cmd'} (h : Stand y C D n cmd w z) (l : n ≤ n') (u : ∀ i run c, cmd i run c → cmd' i run c) :
    Stand y C D n' cmd' w z := ⟨h.pub, h.short.trans l, h.corrupt, fun _ _ _ s => u _ _ _ (h.started _ _ _ s), h.keys, h.side⟩
theorem Stand.now (h : Stand y C D n cmd w z) {s} (c : s ∉ C) (d : s ∉ D) : now z w s = (w.state s).1 := by
  rw [Control.now, Option.not_isSome_iff_eq_none.1 ((h.side s c).not.2 d)]; rfl
/-- Events and earlier states stay. -/
def Grows (w w' : Conf F) : Prop := w.log.events ⊆ w'.log.events ∧ ∀ s, (w.state s).2 ⊆ (w'.state s).2
theorem Grows.refl : Grows w w := ⟨fun _ => id, fun _ _ => id⟩
theorem Grows.trans {w' w''} (h : Grows w w') (h' : Grows w' w'') : Grows w w'' :=
  ⟨fun _ m => h'.1 (h.1 m), fun s _ m => h'.2 s (h.2 s m)⟩
theorem plays_takes (l : List (Seat L)) (h : Stand y C D n cmd w z) : Plays g (takes F l z) w fun r =>
    Stand y C (D ∪ l.toFinset) n cmd r.2 r.1 ∧ (∀ s, now r.1 r.2 s = now z w s) ∧ Grows w r.2 := by
  induction l generalizing w z D with
  | nil => exact ⟨by simpa using h, fun _ => rfl, .refl⟩
  | cons s l ih =>
    have e : D ∪ (s :: l).toFinset = insert s D ∪ l.toFinset := by ext; simp
    rw [e]
    refine plays_fall (fun c => ?_) fun c => ?_
    · refine Sure.mono (ih (w := w) (z := update z s ((z s).or none)) ?_) fun r u => ⟨u.1, fun i => (u.2.1 i).trans (by simp), u.2.2⟩
      simpa [insert_eq_of_mem ((h.corrupt s).1 c)] using h
    · refine Sure.mono (ih (w := { w with log := w.log.add (.corrupt s) }) (z := update z s ((z s).or (some (w.state s).1)))
        ⟨h.pub, h.short, fun i => by rw [corrupt_fall, mem_insert, h.corrupt], fun i r c u => h.started i r c (started_fall.1 u), h.keys,
          fun i m => ?_⟩) fun r u => ⟨u.1, fun i => (u.2.1 i).trans ?_, fun _ m => u.2.2.1 (.tail _ m), u.2.2.2⟩
      · by_cases e : i = s
        · subst e; simp
        · rw [update_of_ne e, h.side i m, mem_insert, or_iff_right e]
      · unfold now
        by_cases e : i = s
        · subst e; rw [update_self]; cases z i <;> rfl
        · rw [update_of_ne e]

/-! ## Programs of the static game -/
variable (F' : Prims E L kem.CT) in
/-- The state of the static game beside w. -/
def down (w : Conf F) : Reshare.Control.Conf F' :=
  ⟨downLog F' w.log, fun s => (knowing F w.shared.1 (w.state s).1.1, (w.state s).1.2, w.shared.1), ()⟩
/-- Each machine knows its place. -/
def Seated (w : Conf F) : Prop := ∀ s, (w.state s).1.1.seat = s
/-- A step keeps the place, the table and the hashes of the committees. -/
theorem step_keeps (c : Core E L) (r) (x : Input' L kem) :
    Leaves (fun y => y.2.seat = c.seat ∧ y.2.table = c.table ∧ y.2.names = c.names) (c.step r x) := by
  let P (y : Reply kem.CT × Core E L) := y.2.seat = c.seat ∧ y.2.table = c.table ∧ y.2.names = c.names
  unfold Core.step
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · cases c.held; exacts [⟨rfl, rfl, rfl⟩, Hop.leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩]
  · rename_i q _
    split_ifs; swap; · exact ⟨rfl, rfl, rfl⟩
    cases c.role q; · exact ⟨rfl, rfl, rfl⟩
    refine Proof.Text.leaves_then (P := P) ?_ fun _ => id
    unfold greet
    iterate 4 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    exact ⟨rfl, rfl, rfl⟩
  · refine Proof.Text.leaves_then (P := P) ?_ fun _ => id
    unfold advance
    dsimp only
    split
    all_goals repeat' first
      | split_ifs | with_reducible refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
      | with_reducible refine Hop.leaves_map _ fun _ => ?_ | exact ⟨rfl, rfl, rfl⟩
theorem plays_lifted {p : Reshare.Control.Player (under F g) α} {P} (seat : Seated w)
    (h : Reshare.Control.Plays (oraOf g) p (down (under F g) w) P) :
    Plays g (lifted F p) w fun r => P (r.1, down (under F g) r.2) := by
  induction p generalizing w with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b seat (h b m)
  | ask x k ih =>
    have h := sure_bind.1 h
    rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · exact ih _ seat h
    · refine sure_bind.2 ?_
      rw [Model.answer] at h
      have same : (¬ (down (under F g) w).log.Corrupt i ∧ (Reshare.model (under F g)).allows (down (under F g) w).log i run x ∧
          (x.isLeft → ∀ t, ¬ (down (under F g) w).log.Started i run t)) ↔ Steps F w.log i run x :=
        and_congr corrupt_down.not (and_congr allows_down (imp_congr_right fun _ => forall_congr' fun _ => started_down.not))
      by_cases ok : Steps F w.log i run x
      swap
      · rw [if_neg (mt same.1 ok)] at h
        erw [Model.answer.eq_2, if_neg ok]
        exact ih _ seat h
      rw [if_pos (same.2 ok)] at h
      let Q (y : (Output ⊕ Reply kem.CT) × Machine E L kem) := let n := notes (L := L) (EK := kem.EK) (w.state i).1.1.table.pk y.1
        Reshare.Control.Plays (oraOf g) (k (some (y.1, n))) ⟨(down (under F g) w).log.add (.step i run x y.1 n),
          @update _ _ (fun a b => propDecidable (a = b)) (down (under F g) w).state i (y.2.1, y.2.2, w.shared.1), ()⟩ P
      have u : Acts (under F g) (oraOf g) w.shared.1 (w.state i).1.1.seat.2 ((knowing F w.shared.1 (w.state i).1.1).step run x)
          (w.state i).1.2 fun y => Q (y.1.1, y.1.2, y.2) := by
        have u := sure_map.1 ((Adaptive.Control.sure_aside fun _ => rfl).1
          (sure_bind.1 (sure_bind.1 h () ((PMF.mem_support_pure_iff _ _).2 rfl))))
        exact u
      rw [seat i] at u
      refine (answer_step (Q := fun y => Q y ∧ y.2.1.seat = i ∧ knowing F w.shared.1 y.2.1 = y.2.1) ok
        (Sure.mono (Sure.and u (sure_leaves (Proof.Text.leaves_serve (step_keeps _ run x) _ _))) fun y v =>
          ⟨v.1, v.2.1.trans (seat i), congrArg (fun names => ({ y.1.2 with names } : Core E L)) v.2.2.2.symm⟩)).mono ?_
      rintro _ ⟨o, m, ⟨v, a, b⟩, rfl⟩
      refine ih _ (fun s => ?_) ((congrArg (fun st => Reshare.Control.Plays _ _ (Config.mk _ st ()) P) (funext fun s => ?_)).mpr v)
      all_goals by_cases e : s = i
      · subst e; erw [stepped_same]; exact a
      · erw [stepped_ne e]; exact seat s
      · subst e; erw [stepped_same]; exact (congrArg (·, _) b).trans (Eq.symm (dif_pos rfl))
      · erw [stepped_ne e]; exact Eq.symm (dif_neg e)
    · rw [Model.answer, if_neg fun c => c.1] at h
      exact ih _ seat h
    · exact x.elim
end Graupel.Reshare.Moves.Control
