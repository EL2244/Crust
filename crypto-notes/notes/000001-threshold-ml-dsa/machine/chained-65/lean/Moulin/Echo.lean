import Moulin.Sound
import Moulin.Hits
import Moulin.JStepLen
import Moulin.JBytes
import Oracle.Octets
import Prog.Math.Pack
import Oracle.Valid
import Model.PF.Prod
/-! For controls: a program that stores and reports what it is told, and plays against it in the game on sound shares. No theorem uses it. -/
namespace Threshold.Moulin.Unsound
open Skel Skel.Dist Lang Orc Classical
open E2E (Y Mat)

def whole (a : Nat) : Slice := ⟨a, .lit 0, .len a⟩
def nothing (a : Nat) : Slice := ⟨a, .lit 0, .lit 0⟩
/-- first and step reply with input and message, so that a message is a stored share; close stores the message and replies with the input;
the other entries store their coins and reply nothing. -/
def echo (e : Entry) : Lang.Proc := ⟨⟨"echo", 0, [], .replicate 6 ⟨"a", .u8, .pub, none, false⟩, []⟩,
  if e = .first ∨ e = .step then .reply (whole 2) (whole 3) else if e = .close then .seq (.commit (nothing 3) (nothing 3) 1) (.reply (whole 2) (nothing 4))
  else .seq (.commit (nothing 5) (nothing 5) 1) (.reply (nothing 1) (nothing 1)), .lit 0⟩
theorem echo_marks (O : Oracle) (e : Entry) (a b c d x z : Bytes) : marks O (echo e) [a, b, c, d, x, z] =
    if e = .first ∨ e = .step then [.reply c d] else if e = .close then [.commit (d, b), .reply c []] else [.commit (z, b), .reply [] []] := by
  rw [marks_of_fits _ _ _ rfl]
  unfold echo
  dsimp only
  repeat' split
  all_goals simp [den, exec, region, shown, Lang.value, check, whole, nothing, Expr.eval, keepMarks, Ev.isLeak, St.arr, St.read, St.write, St.change, splice, slice, Head.frame, OptionT.run, Bind.bind, OptionT.bind, OptionT.mk, StateT.bind, Pure.pure, OptionT.pure, StateT.pure, StateT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- A list of moves as an adversary; Make and Claim for the parties l of committee d. -/
def play {C : Type} : List C → Prog C Ans Unit
  | [] => .ret ()
  | c :: l => .ask c fun _ => play l
def keys (d : Num) (l : List Nat) : List (Cmd XQ) := l.flatMap fun j => [.make (d, j), .claim (d, j) (.replicate 1184 0)]
/-- The chance of the end fin. With lost it is the chance in Sure; down counts a set flag as no loss. -/
noncomputable def odds (code : Entry → Lang.Proc) (W : Num → Com) (fin : World Store × List (Past Store) → Orc Bool) (l : List (Cmd XQ)) : Rat :=
  ((((play l).via (stepL (codeMachine code) W) (start _, [])).bind fun s => fin s.2).run (lazy (MM.univ Y)) []).Pr (·.1)
noncomputable def down (code : Entry → Lang.Proc) (W : Num → Com) (s : World Store × List (Past Store)) : Orc Bool :=
  if s.1.flag then .ret false else lost W (codeMachine code) s

theorem play_budget {C : Type} (c : C → Nat) : ∀ (l : List C) (n : Nat), (play l).Budget c n ↔ (l.map c).sum ≤ n
  | [], _ => ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | x :: l, n => by
    simp only [play, Prog.Budget, play_budget c l, List.map_cons, List.sum_cons]
    exact ⟨fun h => by have := h.2 (.seen []); omega, fun h => ⟨by omega, fun _ => by omega⟩⟩
theorem keys_cost (c : Cmd XQ → Nat) (a b : Nat) (h1 : ∀ p, c (.make p) = a) (h2 : ∀ p x, c (.claim p x) = b) (d : Num) :
    ∀ l : List Nat, ((keys d l).map c).sum = (a + b) * l.length
  | [] => rfl
  | j :: l => by
    have := keys_cost c a b h1 h2 d l
    simp only [keys, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2,
      List.length_cons, Nat.mul_succ] at this ⊢
    omega

variable {O : Oracle} {W : Num → Com} {fin : World Store × List (Past Store) → Orc Bool} {v : Rat}
  {ek : Id → Option Bytes} {sc : Id → Bytes} {fs : List (Id × Bytes × Bytes)} {ps : List (Proc Store)} {past : List (Past Store)} {l : List (Cmd XQ)}
/-- From this state on, the moves l reach the end with chance v. -/
def Odds (O : Oracle) (W : Num → Com) (fin : World Store × List (Past Store) → Orc Bool) (v : Rat) (ek : Id → Option Bytes) (sc : Id → Bytes)
    (fs : List (Id × Bytes × Bytes)) (ps : List (Proc Store)) (past : List (Past Store)) (l : List (Cmd XQ)) : Prop :=
  (under O (((play l).via (stepL (codeMachine echo) W) (⟨ek, sc, fs, ps, [], false⟩, past)).bind fun s => fin s.2)).E ind = v
theorem clean {t : Events} (a : Ev.fault ∉ noLeak t) (b : orderly (noLeak t)) : (false || t.any (·.isFault) || ¬ orderly t) = false := by
  have : t.any (·.isFault) = false := List.any_eq_false.2 fun e m h => by
    cases e <;> first | exact fault_noLeak a m | cases h
  rw [this, decide_eq_false (not_not_intro (orderly_noLeak b))]; rfl
theorem seen_facts (t : Events) : replies (t.map (see (codeMachine echo))) = (replies t).map (fun o => (o.1, [])) ∧
    stored (t.map (see (codeMachine echo))) = (stored t).map (·.1) := by
  refine ⟨?_, by rw [stored, stored, ← List.getLast?_map, List.filterMap_map, List.map_filterMap]; congr; funext e; cases e <;> rfl⟩
  rw [replies, replies, List.filterMap_map, List.map_filterMap]; congr; funext e; cases e <;> rfl
theorem step_on {c : Cmd XQ} {a s} (g : Gives O (stepL (codeMachine echo) W (⟨ek, sc, fs, ps, [], false⟩, past) c) (a, s))
    (h : (under O (((play l).via (stepL (codeMachine echo) W) s).bind fun s => fin s.2)).E ind = v) : Odds O W fin v ek sc fs ps past (c :: l) := by
  rw [Odds, play, Prog.via, bind_assoc', under_bind, gives_under g]; exact h
attribute [local irreducible] Lang.Proc.events trace
theorem keys_on {d : Num} : ∀ (js : List Nat) (ek sc), (∀ ek' sc', (∀ j, j ∈ js ∨ (ek (d, j)).isSome → (ek' (d, j)).isSome) → Odds O W fin v ek' sc' [] [] [] l) →
    Odds O W fin v ek sc [] [] [] (keys d js ++ l)
  | [], ek, sc, h => h ek sc fun _ m => m.elim nofun id
  | j :: js, ek, sc, h => by
    have up : ∀ (g : Id → Option Bytes) b x, x = (d, j) ∨ (g x).isSome → (E2E.upd g (d, j) (some b) x).isSome := fun g b x h => by
      unfold E2E.upd; split; rfl; exact h.resolve_left ‹_›
    have claim : ∀ e s, (∀ i, (ek (d, i)).isSome → (e (d, i)).isSome) → (Honest W (d, j) → (e (d, j)).isSome) →
        Odds O W fin v e s [] [] [] (.claim (d, j) (.replicate 1184 0) :: (keys d js ++ l)) := fun e s a b => by
      by_cases c : ¬ Honest W (d, j) ∧ e (d, j) = none ∧ (List.replicate 1184 (0 : Fin 256)).length = 1184
      · refine step_on (by simp only [stepL, step, if_pos c]; rfl) (keys_on js _ s fun e' s' k => h e' s' fun i m => k i ?_)
        rcases m with m | m
        · exact (List.mem_cons.1 m).elim (fun z => .inr (up _ _ _ (.inl (z ▸ rfl)))) .inl
        · exact .inr (up _ _ _ (.inr (a i m)))
      · refine step_on (by simp only [stepL, step, if_neg c]; rfl) (keys_on js _ s fun e' s' k => h e' s' fun i m => k i ?_)
        rcases m with m | m
        · refine (List.mem_cons.1 m).elim (fun z => .inr ?_) .inl
          subst z
          cases x : e (d, i) with
          | some _ => rfl
          | none => exact x ▸ b (not_not.1 fun n => c ⟨n, x, List.length_replicate⟩)
        · exact .inr (a i m)
    show Odds O W fin v ek sc [] [] [] (.make (d, j) :: .claim (d, j) (.replicate 1184 0) :: (keys d js ++ l))
    by_cases c : Honest W (d, j) ∧ ek (d, j) = none
    · rw [Odds, play, Prog.via, bind_assoc', under_bind]
      simp only [stepL, step, if_pos c, Prog.map, Prog.bind]
      rw [under_coin, E_congr_supp (g := fun _ => v), E_const, iid_mass (mass_unif (E2E.PF.univ_ne (α := Y) (h := ⟨fun _ => 0⟩))), Rat.one_mul]
      intro ys _
      have g := events_gives O (echo .make) [[], [], [], [], [], ys.flatMap E2E.bytesOf]
      have e : noLeak _ = _ := echo_marks O .make [] [] [] [] [] (ys.flatMap E2E.bytesOf)
      refine (gives_under ((Gives.map g _).map _) _).trans ?_
      dsimp only
      rw [clean (by rw [e]; simp) (by rw [e]; simp [orderly])]
      exact claim _ _ (fun i m => up _ _ _ (.inr m)) fun _ => up _ _ _ (.inl rfl)
    · refine step_on (by simp only [stepL, step, if_neg c]; rfl) (claim ek sc (fun _ m => m) fun x => ?_)
      cases e : ek (d, j) with
      | some _ => rfl
      | none => exact absurd ⟨x, e⟩ c
theorem start_on {p e d} {inp coins : Octets} (he : e ∈ [Entry.keygen, .batch, .join]) (hp : Honest W p) (hk : (ek p).isSome)
    (hx : World.input W (⟨ek, sc, fs, ps, [], false⟩ : World Store) p e d inp.nat |>.isSome)
    (h : ∀ m, Odds O W fin v ek sc fs (ps ++ [⟨p, ⟨e, d, inp.nat, m, coins.nat⟩, [], [], (coins.nat, [])⟩]) past l) :
    Odds O W fin v ek sc fs ps past (.start p e d 0 0 inp coins :: l) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hx
  have g := events_gives O (echo e) [[], [], inp.nat, k ++ x.1, sc p ++ x.2, coins.nat]
  have m : noLeak _ = _ := echo_marks O e [] [] inp.nat (k ++ x.1) (sc p ++ x.2) coins.nat
  rw [if_neg (by rintro (rfl | rfl) <;> simp at he), if_neg (by rintro rfl; simp at he)] at m
  refine step_on (by simp only [stepL, step, hk, hx, if_pos hp, World.run]; exact (Gives.map g _).map _) ?_
  dsimp only
  rw [clean (by rw [m]; simp) (by rw [m]; simp [orderly]), ← replies_noLeak, ← stored_noLeak, m, if_neg (by simp [replies])]
  exact h _
theorem write_on {j P e} {inp msg : Octets} (he : e = .first ∨ e = .step) (hp : ps[j]? = some P)
    (h : ∀ t, replies t = [(inp.nat, [])] → stored t = none → let c : Call := ⟨e, 0, inp.nat, msg.nat, []⟩
      let F := if msg.nat = [] then [] else [(P.who, inp.nat.take 6636, msg.nat)]
      Odds O W fin v ek sc (F ++ fs) (ps.set j { P with calls := P.calls ++ [c], said := if inp.nat = [] then P.said else P.calls ++ [c] }) (⟨P, t, F⟩ :: past) l) :
    Odds O W fin v ek sc fs ps past (.call j e inp msg :: l) := by
  have g := events_gives O (echo e) [P.store.1, P.store.2, inp.nat, msg.nat, [], []]
  have m : noLeak _ = _ := echo_marks O e P.store.1 P.store.2 inp.nat msg.nat [] []
  rw [if_pos he] at m
  have s := seen_facts (trace O (echo e) [P.store.1, P.store.2, inp.nat, msg.nat, [], []])
  rw [← replies_noLeak, ← stored_noLeak, m] at s
  refine step_on (by
    simp only [stepL, step, hp, World.run]
    rw [if_pos (by rcases he with rfl | rfl <;> simp)]; exact (Gives.map g _).map _) ?_
  dsimp only
  rw [clean (by rw [m]; simp) (by rw [m]; simp [orderly]), ← replies_noLeak, ← stored_noLeak, m]
  have := h _ s.1 s.2
  generalize List.map _ (trace ..) = t at this ⊢
  clear h s g m
  by_cases a : inp.nat = [] <;> by_cases b : msg.nat = [] <;> rcases he with rfl | rfl <;>
    simpa [Odds, replies, stored, a, b, hp] using this
theorem close_on {j P} {inp msg : Octets} (hp : ps[j]? = some P)
    (h : ∀ t, replies t = [(inp.nat, [])] → stored t = some msg.nat → let c : Call := ⟨.close, 0, inp.nat, msg.nat, []⟩
      Odds O W fin v ek sc fs (ps.set j { P with calls := P.calls ++ [c], said := if inp.nat = [] then P.said else P.calls ++ [c], store := (msg.nat, P.store.2) })
        (⟨P, t, []⟩ :: past) l) :
    Odds O W fin v ek sc fs ps past (.call j .close inp msg :: l) := by
  have g := events_gives O (echo .close) [P.store.1, P.store.2, inp.nat, msg.nat, [], []]
  have m : noLeak _ = [.commit (msg.nat, P.store.2), .reply inp.nat []] := echo_marks O .close P.store.1 P.store.2 inp.nat msg.nat [] []
  have s := seen_facts (trace O (echo .close) [P.store.1, P.store.2, inp.nat, msg.nat, [], []])
  rw [← replies_noLeak, ← stored_noLeak, m] at s
  refine step_on (by simp only [stepL, step, hp, World.run]; rw [if_pos (by simp)]; exact (Gives.map g _).map _) ?_
  dsimp only
  rw [clean (by rw [m]; simp) (by rw [m]; simp [orderly]), ← replies_noLeak, ← stored_noLeak, m]
  have := h _ s.1 s.2
  generalize List.map _ (trace ..) = t at this ⊢
  clear h s g m
  by_cases a : inp.nat = [] <;> simpa [Odds, replies, stored, a, hp] using this
/-- No session is broken where no party has two processes on equal coins. -/
theorem good (hW : ∀ d, (W d).Fit) {w : World Store} (s : ∀ P ∈ w.procs, P.said <+: P.calls)
    (u : ∀ P ∈ w.procs, ∀ P' ∈ w.procs, P'.who = P.who → P.task.coins = P'.task.coins → P.calls = P'.calls) : ¬ w.NoGood W :=
  fun h => by
    obtain ⟨d, L, q, z⟩ := hits W w hW s h
    obtain ⟨i, m, y⟩ : ∃ i ∈ L, Honest W (d, i) := byContradiction fun n => by
      have := q.2.1.length_le_of_subset (l₂ := (W d).bad) fun i m => byContradiction fun z => n ⟨i, m, q.2.2 i m, z⟩
      have := q.1; have := (hW d).2.1; have := (hW d).2.2.2.2; omega
    obtain ⟨P, p, P', p', e, e', c, d⟩ := z i m y
    exact d (u P p P' p' (e'.trans e.symm) c)
attribute [local irreducible] Fips.matA Fips.expandA
theorem mats : ∀ fs : List (Id × Bytes × Bytes), ∃ L : List Mat, L.length = fs.length ∧ Gives O (fs.mapM fun z => Fips.matA ((keyIn z).take 32)) L
  | [] => ⟨[], rfl, rfl⟩
  | z :: fs => by
    obtain ⟨L, a, b⟩ := mats fs
    obtain ⟨M, g⟩ : ∃ M, Gives O (Fips.matA ((keyIn z).take 32)) M := by unfold Fips.matA; exact ⟨_, (gives_expandA O _).map _⟩
    refine ⟨M :: L, congrArg (· + 1) a, ?_⟩
    rw [List.mapM_cons]
    exact Gives.bind g (b.bind rfl)
/-- **The end**, for all lists of processes, clones among them: the flag is down, no session is broken, and the state is sound (b false) or not (b true),
for all matrices. -/
theorem end_on {b : Bool} (n : ¬ World.NoGood W (⟨ek, sc, fs, ps, [], false⟩ : World Store))
    (h : ∀ L : List Mat, L.length = fs.length → (Sound (codeMachine echo) W ⟨ek, sc, fs, ps, [], false⟩ (fs.zip L) past ↔ b = false))
    (f : fin = down echo W ∨ fin = lost W (codeMachine echo)) : Odds O W fin (ind b) ek sc fs ps past [] := by
  obtain ⟨L, a, g⟩ := mats (O := O) fs
  have e : decide (¬ World.NoGood W (⟨ek, sc, fs, ps, [], false⟩ : World Store) ∧
      ¬ Sound (codeMachine echo) W ⟨ek, sc, fs, ps, [], false⟩ (fs.zip L) past) = b := by rw [h L a]; cases b <;> simp [n]
  have k : Gives O (lost W (codeMachine echo) (⟨ek, sc, fs, ps, [], false⟩, past)) b := by rw [lost, if_neg (by simp), ← e]; exact g.map _
  rw [Odds, play, Prog.via, Prog.bind]
  rcases f with rfl | rfl
  · rw [down, if_neg (by simp), gives_under k]
  · rw [gives_under k]
theorem mapM_all {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨r, e'⟩ := Option.isSome_iff_exists.1 (mapM_all (l := l) fun x m => h x (by simp [m]))
    simp [List.mapM_cons, e, e']
/-- After the keys of committee d, the moves l end with the flag down and a loss (b true), or with no loss at all (b false). -/
def Ends (W : Num → Com) (d : Num) (l : List (Cmd XQ)) (b : Bool) : Prop :=
  odds echo W (down echo W) (keys d (List.range (W d).N) ++ l) = ind b ∧ odds echo W (lost W (codeMachine echo)) (keys d (List.range (W d).N) ++ l) = ind b
theorem ends_of {d : Num} {b : Bool} (h : ∀ O fin ek sc r, fin = down echo W ∨ fin = lost W (codeMachine echo) → (∀ j, j < (W d).N → (ek (d, j)).isSome) →
    (List.range (W d).N).mapM (fun i => ek (d, i)) = some r → Odds O W fin (ind b) ek sc [] [] [] l) : Ends W d l b := by
  have k : ∀ fin, fin = down echo W ∨ fin = lost W (codeMachine echo) → odds echo W fin (keys d (List.range (W d).N) ++ l) = ind b := fun fin f =>
    (lazy_eq_of_under E2E.PF.univ_ne _ (.ret b) [] ind ind fun O _ => by
      rw [under_ret]
      refine keys_on _ _ _ fun ek sc a => ?_
      obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (mapM_all (f := fun i => ek (d, i)) fun i m => a i (.inl m))
      exact h O fin ek sc r f (fun j m => a j (.inl (List.mem_range.2 m))) e).trans (by simp only [Prog.run, E_pure])
  exact ⟨k _ (.inl rfl), k _ (.inr rfl)⟩
end Threshold.Moulin.Unsound

/-- info: 'Threshold.Moulin.Unsound.ends_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.ends_of
/-- info: 'Threshold.Moulin.Unsound.end_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.end_on
