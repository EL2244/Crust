import Moulin.Stmt
import Moulin.Hits
import Moulin.JStepLen
import Oracle.Octets
import Lang.LogicRules
import Lang.ArraysMore
import Model.PF.Prod
/-! Small programs for controls, and plays that begin with keys for one committee. No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Skel.Dist Lang Orc Classical
open E2E (Y bytesOf)

/-- Six strings of any length, and an array as long as the secret part of a stored share among 128 parties. -/
def head : Lang.Head := ⟨"toy", 0, [⟨"x", .u8, .pub⟩], .replicate 6 ⟨"a", .u8, .any, none, false⟩, [⟨"b", .u8, .sec, some 25280, false⟩]⟩
def whole (a : Nat) : Slice := ⟨a, .lit 0, .len a⟩
def void : Slice := ⟨0, .lit 0, .lit 0⟩
/-- Make keeps its coins as the secret; f gives the other entries. -/
def toy (f : Entry → Stmt) (e : Entry) : Lang.Proc := ⟨head, if e = .make then .reply void (whole 5) else f e, .lit 0⟩
/-- Stored shares under the name in the input: the coins, zeros, or a stream from secret and name. -/
def fromCoins : Stmt := .reply (whole 2) (whole 5)
def fromZeros : Stmt := .reply (whole 2) (whole 6)
def fromSecret : Stmt := .seq (.xof .shake256 (whole 6) [whole 4, whole 2]) (.reply (whole 2) (whole 6))
/-- The message becomes the public store, and the input is the reply. -/
def report : Stmt := .seq (.commit (whole 0) (whole 3) 1) (.reply (whole 2) void)
/-- An empty reply after the private input or the byte v is revealed, and the input as the reply after a refusal is revealed. -/
def spill : Stmt := .seq (.reveals (whole 4) (whole 4)) (.reply void void)
def says (v : Nat) : Stmt := .seq (.reveal 0 (.lit v)) (.reply void void)
def echo : Stmt := .seq (.reveal 0 (.lit 0)) (.reply (whole 2) void)

variable {O : Oracle} {W : Num → Com} {a b c d x y : Bytes}
theorem reg_whole {vs as} (j : Nat) : Reg vs as (whole j) ⟨j, 0, (as.getD j #[]).size⟩ (as.getD j #[]) :=
  ⟨rfl, rfl, by simp [Val, whole, Expr.eval, St.of, St.arr], by simp, by simp [slice]⟩
theorem reg_void {vs as} : Reg vs as void ⟨0, 0, 0⟩ #[] := ⟨rfl, rfl, rfl, by simp, by simp [slice]⟩
theorem marks_toy {s : Stmt} {l : Events} (h : wp O s [0] [a.toArray, b.toArray, c.toArray, d.toArray, x.toArray, y.toArray, zeros 25280] []
    (fun _ _ t => t = l) (· = l)) : marks O ⟨head, s, .lit 0⟩ [a, b, c, d, x, y] = l :=
  Proc.Gives.marks (P := (· = l)) rfl h
attribute [local irreducible] zeros
theorem marks_make : marks O ⟨head, .reply void (whole 5), .lit 0⟩ [a, b, c, d, x, y] = [.reply [] y] :=
  marks_toy (wp_reply reg_void (reg_whole 5) rfl)
theorem marks_coins : marks O ⟨head, fromCoins, .lit 0⟩ [a, b, c, d, x, y] = [.reply c y] :=
  marks_toy (wp_reply (reg_whole 2) (reg_whole 5) rfl)
theorem marks_zeros : marks O ⟨head, fromZeros, .lit 0⟩ [a, b, c, d, x, y] = [.reply c (.replicate 25280 0)] :=
  marks_toy (wp_reply (reg_whole 2) (reg_whole 6) (by unfold zeros; rw [← Array.toList_replicate]; rfl))
theorem marks_secret : marks O ⟨head, fromSecret, .lit 0⟩ [a, b, c, d, x, y] = [.reply c (stream O .shake256 (x ++ c) 25280)] := by
  have z : (zeros 25280).size = 25280 := by unfold zeros; exact Array.size_replicate
  refine marks_toy (wp_seq (wp_xof (.cons (reg_whole 4) (.cons (reg_whole 2) .nil)) (reg_whole 6) rfl fun u h1 _ h2 => wp_reply (reg_whole 2) (reg_whole 6) ?_))
  have h1 : u.size = 25280 := h1.trans z
  have h2 : u.toList = stream O .shake256 (x ++ c) (zeros 25280).size := h2
  rw [z] at h2
  show [Ev.reply c (splice (zeros 25280) 0 u).toList] = _
  rw [splice_all z h1, h2]
theorem marks_report (h : a.length = d.length) : marks O ⟨head, report, .lit 0⟩ [a, b, c, d, x, y] = [.commit (d, b), .reply c []] :=
  marks_toy (wp_seq (wp_commit (reg_whole 0) (reg_whole 3) h rfl (splice_all (n := d.length) h rfl) rfl (wp_reply (reg_whole 2) reg_void rfl)))
theorem marks_spill : marks O ⟨head, spill, .lit 0⟩ [a, b, c, d, x, y] = [.reveal x, .reply [] []] :=
  marks_toy (wp_seq (wp_reveals (reg_whole 4) (reg_whole 4) rfl rfl (wp_reply reg_void reg_void rfl)))
theorem marks_says (v : Nat) : marks O ⟨head, says v, .lit 0⟩ [a, b, c, d, x, y] = [.reveal [v], .reply [] []] :=
  marks_toy (wp_seq (wp_reveal rfl (wp_reply reg_void reg_void rfl)))
theorem marks_echo : marks O ⟨head, echo, .lit 0⟩ [a, b, c, d, x, y] = [.reveal [0], .reply c []] :=
  marks_toy (wp_seq (wp_reveal rfl (wp_reply (reg_whole 2) reg_void rfl)))

def octets (b : Bytes) : Octets := b.map (Fin.ofNat 256)
theorem octets_nat {b : Bytes} (h : ∀ x ∈ b, x < 256) : (octets b).nat = b := by
  rw [octets, Octets.nat, List.map_map]
  exact (List.map_congr_left fun x m => Nat.mod_eq_of_lt (h x m)).trans (List.map_id _)
/-- What is seen of a call, without its leakage. -/
def bare (t : List (Ev Bytes)) : List (Ev Bytes) := t.filter fun e => !e.isLeak
theorem bare_see {m : Machine XQ Store} (t : Events) : bare (t.map (see m)) = (noLeak t).map (see m) := by
  rw [bare, List.filter_map, noLeak]; congr 2; funext e; cases e <;> rfl
theorem pick_bare {γ : Type} (f : Ev Bytes → Option γ) (h : ∀ v, v.isLeak = true → f v = none) (t : List (Ev Bytes)) :
    (bare t).filterMap f = t.filterMap f := by
  rw [bare, List.filterMap_filter]; congr; funext e
  cases k : e.isLeak <;> simp [h, k]
theorem replies_bare (t : List (Ev Bytes)) : replies t = replies (bare t) :=
  (pick_bare _ (fun v h => by cases v <;> first | rfl | cases h) t).symm
theorem stored_bare (t : List (Ev Bytes)) : stored t = stored (bare t) :=
  congrArg List.getLast? (pick_bare _ (fun v h => by cases v <;> first | rfl | cases h) t).symm
theorem flag_down {t l : Events} (e : noLeak t = l) (a : Ev.fault ∉ l) (b : orderly l) : (false || t.any (·.isFault) || ¬ orderly t) = false := by
  subst e
  have : t.any (·.isFault) = false := List.any_eq_false.2 fun e m h => by
    cases e <;> first | exact fault_noLeak a m | cases h
  rw [this, decide_eq_false (not_not_intro (orderly_noLeak b))]; rfl
/-- A call with known marks. -/
theorem run_marks {code : Entry → Lang.Proc} {w : World Store} {P : Proc Store} {k : Call} {priv put} {l : Events}
    (e : marks O (code k.e) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins] = l) (h1 : Ev.fault ∉ l) (h2 : orderly l) (f : w.flag = false) :
    ∃ t z, bare t = l.map (see (codeMachine code)) ∧ Gives O (w.run (codeMachine code) P k priv put) (.seen t, { w with
      procs := put ((stored l).getD P.store) ((replies l).any (·.1 ≠ []))
      files := ((replies l).filter (·.2 ≠ [])).map (fun o => (P.who, o.1.take 6636, o.2)) ++ w.files
      begun := z, flag := false }) := by
  refine ⟨_, ?_, (bare_see _).trans (congrArg _ e), ?_⟩
  rotate_left
  · have g := events_gives O (code k.e) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins]
    rw [← flag_down e h1 h2, ← e, marks, stored_noLeak, replies_noLeak, ← f]
    exact g.map _
/-- No session is broken if processes on equal coins have taken equal calls. -/
theorem unbroken {w : World Store} (hW : ∀ d, (W d).Fit) (s : ∀ P ∈ w.procs, P.said <+: P.calls)
    (u : ∀ P ∈ w.procs, ∀ P' ∈ w.procs, P.task.coins = P'.task.coins → P.calls = P'.calls) : ¬ w.NoGood W := fun h => by
  obtain ⟨d, L, q, z⟩ := hits W w hW s h
  obtain ⟨i, m, y⟩ : ∃ i ∈ L, Honest W (d, i) := byContradiction fun n => by
    have := q.2.1.length_le_of_subset (l₂ := (W d).bad) fun i m => byContradiction fun z => n ⟨i, m, q.2.2 i m, z⟩
    have := q.1; have := (hW d).2.1; have := (hW d).2.2.2.2; omega
  obtain ⟨P, p, P', p', -, -, c, d⟩ := z i m y
  exact d (u P p P' p' c)

variable {α τ : Type}
/-- Make and Claim for the parties l of committee d, then k. -/
def keys (d : Num) (k : Prog (Cmd XQ) Ans α) : List Nat → Prog (Cmd XQ) Ans α
  | [] => k
  | j :: l => .ask (.make (d, j)) fun _ => .ask (.claim (d, j) (.replicate 1184 0)) fun _ => keys d k l
/-- Nothing has run but Make and Claim. -/
def New (w : World Store) : Prop := w.flag = false ∧ w.procs = [] ∧ w.files = []
theorem upd_set (g : Id → Option Bytes) (p : Id) (b : Bytes) (x : Id) (h : x = p ∨ (g x).isSome) : (E2E.upd g p (some b) x).isSome := by
  unfold E2E.upd; split; rfl; exact h.resolve_left ‹_›
theorem keys_under {f : Entry → Stmt} {ι : World Store → τ} {st : τ → Cmd XQ → Orc (Ans × τ)} {d : Num} {k : Prog (Cmd XQ) Ans α} {fin : α × τ → Orc Bool} {v : Rat}
    (h1 : ∀ w p, st (ι w) (.make p) = (step (codeMachine (toy f)) W w (.make p)).map fun r => (r.1, ι r.2))
    (h2 : ∀ w p x, st (ι w) (.claim p x) = (step (codeMachine (toy f)) W w (.claim p x)).map fun r => (r.1, ι r.2)) :
    ∀ (l : List Nat) (w : World Store), New w → (∀ w', New w' → (∀ j, j ∈ l ∨ (w.ek (d, j)).isSome → (w'.ek (d, j)).isSome) →
      (under O ((k.via st (ι w')).bind fin)).E ind = v) → (under O (((keys d k l).via st (ι w)).bind fin)).E ind = v
  | [], w, n, h => h w n fun _ m => m.elim nofun id
  | j :: l, w, n, h => by
    have claim : ∀ u : World Store, New u → (∀ i, (w.ek (d, i)).isSome → (u.ek (d, i)).isSome) → (Honest W (d, j) → (u.ek (d, j)).isSome) →
        (under O (((Prog.ask (.claim (d, j) (.replicate 1184 0)) fun _ => keys d k l).via st (ι u)).bind fin)).E ind = v := by
      intro u fu a b
      simp only [Prog.via, h2, step, Prog.map, Prog.bind]
      refine keys_under h1 h2 l _ (by split <;> exact fu) fun w' fw c => h w' fw fun i m => c i ?_
      rcases m with m | m
      · rcases List.mem_cons.1 m with rfl | m
        · refine .inr ?_
          split
          · exact upd_set _ _ _ _ (.inl rfl)
          · next n =>
            cases e : u.ek (d, i) with
            | some _ => rfl
            | none => exact e ▸ b (not_not.1 fun x => n ⟨x, e, List.length_replicate⟩)
        · exact .inl m
      · refine .inr ?_
        split
        · exact upd_set _ _ _ _ (.inr (a i m))
        · exact a i m
    rw [keys, Prog.via, bind_assoc', under_bind, h1, under_map]
    simp only [step]
    split
    · rw [under_coin, E_congr_supp (g := fun _ => v), E_const, iid_mass (mass_unif (E2E.PF.univ_ne (α := Y) (h := ⟨fun _ => 0⟩))), Rat.one_mul]
      intro ys _
      have g : Gives O ((codeMachine (toy f)).exec .make ((codeMachine (toy f)).blank 0 0) ⟨[], [], [], ys.flatMap bytesOf⟩) _ := events_gives O (toy f .make) _
      rw [gives_under (g.map _)]
      refine claim _ ⟨n.1 ▸ flag_down (l := [.reply [] _]) marks_make (by simp) (by simp [orderly]), n.2⟩ (fun i m => upd_set _ _ _ _ (.inr m))
        fun _ => upd_set _ _ _ _ (.inl rfl)
    · next z =>
      rw [under_ret]
      refine claim w n (fun _ m => m) fun x => ?_
      cases e : w.ek (d, j) with
      | some _ => rfl
      | none => exact absurd ⟨x, e⟩ z
theorem all_some {β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨r, e'⟩ := all_some (l := l) fun x m => h x (by simp [m])
    exact ⟨b :: r, by simp [List.mapM_cons, e, e']⟩
theorem map_same {β : Type} : ∀ T : Orc (α × β), T = T.map fun r => (r.1, id r.2)
  | .ret _ => rfl
  | .ask q k => congrArg (Prog.ask q) (funext fun a => map_same (k a))
  | .coin d k => congrArg (Prog.coin d) (funext fun a => map_same (k a))
/-- All parties of committee d have keys. -/
def Keyed (W : Num → Com) (d : Num) (w : World Store) : Prop := (∃ r, w.comDescr W d = some r) ∧ ∀ j, j < (W d).N → ∃ ek, w.ek (d, j) = some ek
/-- If the rest of a play ends in v under each oracle, the whole play ends in v with chance 1. -/
theorem keys_chance {f : Entry → Stmt} {ι : World Store → τ} {st : τ → Cmd XQ → Orc (Ans × τ)} {d : Num} {k : Prog (Cmd XQ) Ans α} {fin : α × τ → Orc Bool} {v : Bool}
    (h1 : ∀ w p, st (ι w) (.make p) = (step (codeMachine (toy f)) W w (.make p)).map fun r => (r.1, ι r.2))
    (h2 : ∀ w p x, st (ι w) (.claim p x) = (step (codeMachine (toy f)) W w (.claim p x)).map fun r => (r.1, ι r.2))
    (h : ∀ O w, New w → Keyed W d w → Gives O ((k.via st (ι w)).bind fin) v) :
    ((((keys d k (List.range (W d).N)).via st (ι (start _))).bind fin).run (lazy (MM.univ Y)) []).Pr (·.1) = ind v :=
  (lazy_eq_of_under E2E.PF.univ_ne _ (.ret v) [] ind ind fun O _ => by
    rw [under_ret]
    refine keys_under h1 h2 _ _ ⟨rfl, rfl, rfl⟩ fun w n z => gives_under (h O w n ⟨?_, fun j m => ?_⟩) _
    · obtain ⟨r, e⟩ := all_some (f := fun i => w.ek (d, i)) fun i m => z i (.inl m)
      exact ⟨_, by rw [World.comDescr, e]; rfl⟩
    · exact Option.isSome_iff_exists.1 (z j (.inl (List.mem_range.2 m)))).trans (by simp only [Prog.run, E_pure])
theorem keys_budget {c : Cmd XQ → Nat} {d} {k : Prog (Cmd XQ) Ans α} {a b n} (h1 : ∀ p, c (.make p) = a) (h2 : ∀ p x, c (.claim p x) = b)
    (h : k.Budget c n) : ∀ l : List Nat, (keys d k l).Budget c ((a + b) * l.length + n)
  | [] => by simpa [keys] using h
  | j :: l => by
    have e : (a + b) * (l.length + 1) + n - a - b = (a + b) * l.length + n := by rw [Nat.mul_succ]; omega
    simp only [keys, Prog.Budget, h1, h2, List.length_cons, e]
    exact ⟨by rw [Nat.mul_succ]; omega, fun _ => ⟨by rw [Nat.mul_succ]; omega, fun _ => keys_budget h1 h2 h l⟩⟩
/-- The start of a key generation. -/
theorem start_gives {f : Entry → Stmt} {w : World Store} {p : Id} (hp : Honest W p) (k : Keyed W p.1 w) (fl : w.flag = false) (n : Nat) (inp coins : Octets)
    {s : Bytes} (hs : s ≠ []) (e : ∀ a b d, marks O ⟨head, f .keygen, .lit 0⟩ [a, b, inp.nat, d, w.secret p, coins.nat] = [.reply inp.nat s]) :
    ∃ t w' m, Gives O (step (codeMachine (toy f)) W w (.start p .keygen 0 n 0 inp coins)) (t, w') ∧ Keyed W p.1 w' ∧ w'.flag = false ∧ w'.secret = w.secret ∧
      w'.procs = w.procs ++ [⟨p, ⟨.keygen, 0, inp.nat, m, coins.nat⟩, [], [], (.replicate n 0, [])⟩] ∧ w'.files = (p, inp.nat.take 6636, s) :: w.files := by
  obtain ⟨r, e1⟩ := k.1; obtain ⟨ek, e2⟩ := k.2 p.2 hp.1
  have e2 : w.ek p = some ek := e2
  simp only [step, World.input, e1, e2, Option.map_some, if_pos hp, List.append_nil]
  obtain ⟨t, z, -, g⟩ := run_marks (O := O) (code := toy f) (w := w) (P := ⟨p, ⟨.keygen, 0, inp.nat, ek ++ p.2 :: r, coins.nat⟩, [], [], (codeMachine (toy f)).blank n 0⟩)
    (k := ⟨.keygen, 0, inp.nat, ek ++ p.2 :: r, coins.nat⟩) (priv := w.secret p)
    (put := fun s _ => w.procs ++ [⟨p, ⟨.keygen, 0, inp.nat, ek ++ p.2 :: r, coins.nat⟩, [], [], s⟩]) (e _ _ _) (by simp) (by simp [orderly]) fl
  exact ⟨_, _, _, g, k, rfl, rfl, rfl, by simp [replies, hs]⟩
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.keys_chance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.keys_chance
