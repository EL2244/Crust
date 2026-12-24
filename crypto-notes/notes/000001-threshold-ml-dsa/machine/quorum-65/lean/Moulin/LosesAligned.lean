import Moulin.Toy
import Moulin.Parted
import Moulin.JBytes
/-! Controls: a program whose last replies lie off the polynomials of degree f loses the games Aligned, Locked and Parted with chance 1 and with no
fault, and replies on such polynomials do not lose. No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Skel.Dist Lang Orc E2E MM Fields Classical

/-- The message, the public store, or nothing as the reply. -/
def told : Stmt := .reply (whole 3) void
def stock : Stmt := .reply (whole 0) void
def mute : Stmt := .reply void void
/-- Key generation keeps its coins, a batch opens and answers round 1, and s takes the later calls. -/
def lastly (s : Stmt) : Entry → Lang.Proc :=
  toy fun e => if e = .keygen then fromCoins else if e = .batch then says 0 else if e = .first then echo else s
/-- A batch of committee d: task, nonces and the length of the public store. -/
structure Meet where
  d : Num
  (task ns : Octets)
  a : Nat
variable {α β : Type} {O : Oracle} {W : Num → Com} (M : Meet)
/-- Each party of l writes a share, starts the batch and answers round 1; n processes exist. -/
def gather (k : Prog (Cmd XQ) Threshold.Ans α) : Nat → List Nat → Prog (Cmd XQ) Threshold.Ans α
  | _, [] => k
  | n, i :: l => .ask (.start (M.d, i) .keygen 0 0 0 M.task [0]) fun _ => .ask (.start (M.d, i) .batch 0 M.a 0 M.task [1]) fun _ =>
    .ask (.call (n + 1) .first M.ns []) fun _ => gather k (n + 2) l
/-- The processes of the batch, each with its party. -/
def slots : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | n, i :: l => (n + 1, i) :: slots (n + 2) l
/-- Blocks of SHAKE256 at the points. -/
def peer (k : List Y → Prog (Cmd XQ) Threshold.Ans α) : List Bytes → Prog (Cmd XQ) Threshold.Ans α
  | [] => k []
  | u :: l => .ask (.xof (.shake256, u, 0)) fun | .y y => peer (fun ys => k (y :: ys)) l | _ => Prog.fail
/-- Keys, the batch at the parties L, blocks at the points, and one last call f for each process of the batch. -/
def rally (W : Num → Com) (L : List Nat) (pts : List Bytes) (f : List Y → Nat × Nat → α) : Prog (Cmd XQ) Threshold.Ans (List α) :=
  keys M.d (gather M (peer (fun ys => .ret ((slots 0 L).map (f ys))) pts) 0 L) (List.range (W M.d).N)
def Meet.run : Run := (true, M.d, M.d, M.task.nat)
def Meet.first : Call := ⟨.first, 0, M.ns.nat, [], []⟩
/-- P is the process of party i in the batch, after round 1. -/
def Meet.Has (i : Nat) (P : Proc Store) : Prop := P.who = (M.d, i) ∧ P.run = M.run ∧ P.said = [M.first] ∧ P.store = (.replicate M.a 0, [])
/-- The flag is down, all parties have keys, and processes on equal coins have taken equal calls. -/
def Meet.Even (W : Num → Com) (w : World Store) : Prop := w.flag = false ∧ Keyed W M.d w ∧
  ∀ P ∈ w.procs, P.task.coins = [0] ∧ P.said = [] ∧ P.calls = [] ∨ P.task.coins = [1] ∧ P.said = [M.first] ∧ P.calls = [M.first]
/-- l lists the processes of the batch at the parties L, each with its value of g. -/
def Meet.Lists (L : List Nat) (g : Nat × Nat → β) (l : List (Proc Store × β)) : Prop :=
  (∀ y ∈ l, ∃ x, x.2 ∈ L ∧ M.Has x.2 y.1 ∧ y.2 = g x) ∧ ∀ i ∈ L, ∃ y ∈ l, ∃ h, M.Has i y.1 ∧ y.2 = g (h, i)

variable {M} {a b c d x y : Bytes}
theorem marks_told : marks O ⟨head, told, .lit 0⟩ [a, b, c, d, x, y] = [.reply d []] := marks_toy (wp_reply (reg_whole 3) reg_void rfl)
theorem marks_stock : marks O ⟨head, stock, .lit 0⟩ [a, b, c, d, x, y] = [.reply a []] := marks_toy (wp_reply (reg_whole 0) reg_void rfl)
theorem marks_mute : marks O ⟨head, mute, .lit 0⟩ [a, b, c, d, x, y] = [.reply [] []] := marks_toy (wp_reply reg_void reg_void rfl)
theorem marks_skip : marks O ⟨head, .skip, .lit 0⟩ [a, b, c, d, x, y] = [] := marks_toy (wp_skip rfl)
theorem slots_facts : ∀ n l, (slots n l).map (·.2) = l ∧ (∀ x ∈ slots n l, n < x.1) ∧ ((slots n l).map (·.1)).Nodup
  | _, [] => ⟨rfl, nofun, .nil⟩
  | n, i :: l => by
    obtain ⟨p, q, r⟩ := slots_facts (n + 2) l
    refine ⟨congrArg (i :: ·) p, fun x m => (List.mem_cons.1 m).elim (fun e => by rw [e]; exact Nat.lt_succ_self n) fun m => by have := q x m; omega,
      List.nodup_cons.2 ⟨fun m => ?_, r⟩⟩
    obtain ⟨x, m, e⟩ := List.mem_map.1 m
    have := q x m; dsimp only at e; omega
theorem gather_gives {s : Stmt} (hn : M.ns.nat ≠ []) : ∀ (l : List Nat) (n : Nat) (w : World Store), M.Even W w → w.procs.length = n →
    (∀ i ∈ l, Honest W (M.d, i)) → ∃ w', M.Even W w' ∧ w.procs <+: w'.procs ∧ (∀ x ∈ slots n l, ∃ P, w'.procs[x.1]? = some P ∧ M.Has x.2 P) ∧
      ∀ (k : Prog (Cmd XQ) Threshold.Ans α) v, Gives O (k.via (step (codeMachine (lastly s)) W) w') v →
        Gives O ((gather M k n l).via (step (codeMachine (lastly s)) W) w) v
  | [], _, w, e, _, _ => ⟨w, e, List.prefix_refl _, nofun, fun _ _ g => g⟩
  | i :: l, n, w, ⟨f0, k0, e0⟩, ln, h => by
    have hp := h i List.mem_cons_self
    let f : Entry → Stmt := fun e => if e = .keygen then fromCoins else if e = .batch then says 0 else if e = .first then echo else s
    obtain ⟨t1, w1, m1, g1, k1, a1, -, b1, c1⟩ := start_gives (O := O) (f := f) (p := (M.d, i)) hp k0 f0 0 M.task [0] (s := [0]) (by simp) fun _ _ _ => marks_coins
    obtain ⟨ek, e1⟩ : ∃ ek, w1.ek (M.d, i) = some ek := k1.2 i hp.1
    obtain ⟨u, i1⟩ : ∃ u, w1.input W (M.d, i) .batch 0 M.task.nat = some (u, [0]) := ⟨_, by
      simp only [World.input, c1]
      rw [List.filter_cons_of_pos (by rw [List.take_take]; exact decide_eq_true rfl), List.find?_cons_of_pos (by exact decide_eq_true rfl)]; rfl⟩
    generalize ec : (⟨.batch, 0, M.task.nat, ek ++ u, [1]⟩ : Call) = c
    obtain ⟨t2, z2, -, g2⟩ := run_marks (O := O) (code := toy f) (w := w1) (P := ⟨(M.d, i), c, [], [], (.replicate M.a 0, [])⟩) (k := c)
      (priv := w1.secret (M.d, i) ++ [0]) (put := fun s _ => w1.procs ++ [⟨(M.d, i), c, [], [], s⟩]) (by subst ec; exact marks_says 0) (by simp) (by simp [orderly]) a1
    generalize e2 : World.mk w1.ek w1.secret _ _ z2 false = w2 at g2
    have g2 : Gives O (step (codeMachine (toy f)) W w1 (.start (M.d, i) .batch 0 M.a 0 M.task [1])) (.seen t2, w2) := by
      simp only [step, e1, i1, if_pos hp]; subst ec; exact g2
    generalize eP : Proc.mk (M.d, i) c [] [] ((List.replicate M.a 0, []) : Store) = P at e2
    have b2 : w2.procs = w1.procs ++ [P] := by subst e2 eP; rfl
    have l1 : w1.procs.length = n + 1 := by rw [b1, List.length_append, ln]; rfl
    have p2 : w2.procs[n + 1]? = some P := by rw [b2, List.getElem?_append_right (by omega), l1, Nat.sub_self]; rfl
    obtain ⟨t3, z3, -, g3⟩ := run_marks (O := O) (code := toy f) (w := w2) (P := P) (k := M.first) (priv := [])
      (put := fun s a => w2.procs.set (n + 1) { P with calls := P.calls ++ [M.first], said := if a then P.calls ++ [M.first] else P.said, store := s })
      marks_echo (by simp) (by simp [orderly]) (by subst e2; rfl)
    generalize e3 : World.mk w2.ek w2.secret _ _ z3 false = w3 at g3
    have g3 : Gives O (step (codeMachine (toy f)) W w2 (.call (n + 1) .first M.ns [])) (.seen t3, w3) := by
      have cc : ∀ a, Call.Counts ⟨.first, 0, M.ns.nat, Octets.nat [], []⟩ a := fun _ => nofun
      simp only [step, p2, cc, if_true]; rw [if_pos (by simp)]; exact g3
    have b3 : w3.procs = w1.procs ++ [{ P with calls := [M.first], said := [M.first] }] := by
      subst e3 eP
      simp [b2, ← l1, replies, stored, Meet.first, hn]
    obtain ⟨w', E, pre, S, G⟩ := gather_gives (s := s) hn l (n + 2) w3 ⟨by subst e3; rfl, by subst e3 e2; exact k1, fun Q m => by
      rw [b3, b1] at m
      simp only [List.mem_append, List.mem_singleton] at m
      rcases m with (m | rfl) | rfl
      · exact e0 Q m
      · exact .inl ⟨rfl, rfl, rfl⟩
      · subst eP ec; exact .inr ⟨rfl, rfl, rfl⟩⟩ (by rw [b3, List.length_append, l1]; rfl) fun j m => h j (List.mem_cons_of_mem _ m)
    refine ⟨w', E, (show w.procs <+: w3.procs by rw [b3, b1, List.append_assoc]; exact List.prefix_append ..).trans pre, fun x m => ?_,
      fun k v g => g1.bind (g2.bind (g3.bind (G k v g)))⟩
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨r, e⟩ := pre
      refine ⟨{ P with calls := [M.first], said := [M.first] }, ?_, by subst eP ec; exact ⟨rfl, rfl, rfl, rfl⟩⟩
      rw [← e, b3, List.append_assoc, List.getElem?_append_right (by omega), l1, Nat.sub_self]; rfl
    · exact S x m
theorem peer_gives {m : Machine XQ Store} {w : World Store} {v} : ∀ (l : List Bytes) (k : List Y → Prog (Cmd XQ) Threshold.Ans α),
    Gives O ((k (l.map fun u => O (.shake256, u, 0))).via (step m W) w) v → Gives O ((peer k l).via (step m W) w) v
  | [], _, g => g
  | u :: l, k, g => by simp only [peer, Prog.via, step, Prog.bind, Gives]; exact peer_gives l _ g
/-- The play up to the last calls: flag down, no session broken, and the processes in their places. -/
theorem rally_chance {s : Stmt} {L pts} {f : List Y → Nat × Nat → α} {fin : List α × World Store → Orc Bool} {v : Bool} (hW : ∀ d, (W d).Fit)
    (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i))
    (h : ∀ O w, w.flag = false → ¬ w.NoGood W → (∀ x ∈ slots 0 L, ∃ P, w.procs[x.1]? = some P ∧ M.Has x.2 P) →
      Gives O (fin ((slots 0 L).map (f (pts.map fun u => O (.shake256, u, 0))), w)) v) :
    ((((rally M W L pts f).via (step (codeMachine (lastly s)) W) (start _)).bind fin).run (lazy (MM.univ Y)) []).Pr (·.1) = ind v :=
  keys_chance (ι := id) (fun _ _ => map_same _) (fun _ _ _ => map_same _) fun O w n k => by
    obtain ⟨w', E, -, S, G⟩ := gather_gives (O := O) (α := List α) (s := s) hn L 0 w ⟨n.1, k, by rw [n.2.1]; nofun⟩ (by rw [n.2.1]; rfl) hL
    refine (G _ (_, w') (peer_gives pts (fun ys => .ret ((slots 0 L).map (f ys))) rfl)).bind (h O w' E.1 (unbroken hW (fun P m => ?_) fun P m P' m' e => ?_) S)
    · rcases E.2.2 P m with z | z <;> rw [z.2.1, z.2.2] <;> exact List.prefix_refl _
    · rcases E.2.2 P m with z | z <;> rcases E.2.2 P' m' with z' | z' <;> first | (rw [z.2.2, z'.2.2]; done) | (rw [z.1, z'.1] at e; cases e)
theorem last_call {s : Stmt} {e : Entry} (he : e = .phase ∨ e = .free) {P : Proc Store} {i} (hP : M.Has i P) {l : Events}
    (h : marks O ⟨head, s, .lit 0⟩ [.replicate M.a 0, [], c, d, [], []] = l) (n : Ev.fault ∉ l) :
    ∃ t, Gives O ((codeMachine (lastly s)).exec e P.store ⟨c, d, [], []⟩) t ∧ (if t.any (·.isFault) then [] else replies t) = replies l := by
  refine ⟨_, events_gives O (lastly s e) _, ?_⟩
  have z : noLeak (trace O (lastly s e) [P.store.1, P.store.2, c, d, [], []]) = l := by rw [hP.2.2.2]; rcases he with rfl | rfl <;> exact h
  generalize trace O _ _ = t at z
  subst z
  rw [replies_noLeak, if_neg]
  rw [List.any_eq_true]
  rintro ⟨x, m, y⟩
  cases x <;> first | exact fault_noLeak n m | cases y
theorem lists_cons {L g} {l : List (Proc Store × β)} {x : Nat × Nat} {P} (h : M.Lists L g l) (hP : M.Has x.2 P) : M.Lists (x.2 :: L) g ((P, g x) :: l) :=
  ⟨fun y m => (List.mem_cons.1 m).elim (fun e => e ▸ ⟨x, List.mem_cons_self, hP, rfl⟩) fun m =>
    let ⟨z, a, b⟩ := h.1 y m; ⟨z, List.mem_cons_of_mem _ a, b⟩, fun i m => (List.mem_cons.1 m).elim
      (fun e => e ▸ ⟨_, List.mem_cons_self, x.1, hP, rfl⟩) fun m => let ⟨y, a, b⟩ := h.2 i m; ⟨y, List.mem_cons_of_mem _ a, b⟩⟩
theorem answers_gives {s : Stmt} {w : World Store} {inp : Octets} {msg : Nat → Octets} {E : Nat → Events}
    (h : ∀ i, marks O ⟨head, s, .lit 0⟩ [.replicate M.a 0, [], inp.nat, (msg i).nat, [], []] = E i ∧ Ev.fault ∉ E i) :
    ∀ xs : List (Nat × Nat), (∀ x ∈ xs, ∃ P, w.procs[x.1]? = some P ∧ M.Has x.2 P) →
    ∃ l, Gives O (answers (codeMachine (lastly s)) w (xs.map fun x => (x.1, inp, msg x.2))) l ∧ M.Lists (xs.map (·.2)) (fun x => (inp.nat, replies (E x.2))) l
  | [], _ => ⟨[], rfl, nofun, nofun⟩
  | x :: xs, S => by
    obtain ⟨P, p, hP⟩ := S x List.mem_cons_self
    obtain ⟨l, g, k⟩ := answers_gives h xs fun y m => S y (List.mem_cons_of_mem _ m)
    obtain ⟨t, gt, e⟩ := last_call (.inl rfl) hP (h x.2).1 (h x.2).2
    refine ⟨_, ?_, lists_cons k hP⟩
    simp only [List.map_cons, answers, p]
    rw [← e]
    exact gt.bind (g.map _)
theorem tries_gives {s : Stmt} {e : Entry} (he : e = .phase ∨ e = .free) {w : World Store} {inp : Octets} {msg : Nat → Octets} {E : Nat → Events} {pts j key}
    (h : ∀ i, marks O ⟨head, s, .lit 0⟩ [.replicate M.a 0, [], inp.nat, (msg i).nat, [], []] = E i ∧ Ev.fault ∉ E i) :
    ∀ xs : List (Nat × Nat), (∀ x ∈ xs, ∃ P, w.procs[x.1]? = some P ∧ M.Has x.2 P) →
    ∃ l, Gives O (tries (codeMachine (lastly s)) w e pts (xs.map fun x => (x.1, inp, msg x.2, j, key))) l ∧ M.Lists (xs.map (·.2))
      (fun x => (((x.1, inp, msg x.2, j, key) : Try), replies (E x.2), flatY ((pts j key).map fun u => O (.shake256, u, 0)))) l
  | [], _ => ⟨[], rfl, nofun, nofun⟩
  | x :: xs, S => by
    obtain ⟨P, p, hP⟩ := S x List.mem_cons_self
    obtain ⟨l, g, k⟩ := tries_gives he (pts := pts) (j := j) (key := key) h xs fun y m => S y (List.mem_cons_of_mem _ m)
    obtain ⟨t, gt, e⟩ := last_call he hP (h x.2).1 (h x.2).2
    refine ⟨_, ?_, lists_cons k hP⟩
    simp only [List.map_cons, tries, p]
    rw [← e]
    exact gt.bind ((gives_mapM (g := fun u => O (.shake256, u, 0)) _ fun _ _ => by exact rfl).bind (g.map _))
theorem has_in {i P} (h : M.Has i P) : P.In W P.who M.run (M.ns.nat.take (64 * (places W M.run).length)) := ⟨rfl, h.2.1, M.first, by rw [h.2.2.1]; rfl, rfl⟩
theorem slots_take {L : List Nat} (h : L.length ≤ 128) (f : Nat × Nat → α) : ((slots 0 L).map f).take 128 = (slots 0 L).map f :=
  List.take_of_length_le (by rw [List.length_map, ← List.length_map (·.2), (slots_facts 0 L).1]; exact h)
theorem in_good {L : List Nat} (hL : ∀ i ∈ L, Honest W (M.d, i)) (h : ∀ i ∈ L, i ∈ holders M.task.nat) : L.map (Fin.ofNat 256) ⊆ good W M.run :=
  List.map_subset _ fun i m => List.mem_filter.2 ⟨h i m, decide_eq_true (hL i m)⟩
theorem gather_budget {c : Cmd XQ → Nat} {k : Prog (Cmd XQ) Threshold.Ans α} {x y z n} (h1 : ∀ p, c (.start p .keygen 0 0 0 M.task [0]) = x)
    (h2 : ∀ p, c (.start p .batch 0 M.a 0 M.task [1]) = y) (h3 : ∀ j, c (.call j .first M.ns []) = z) (h : k.Budget c n) :
    ∀ (l : List Nat) j, (gather M k j l).Budget c ((x + y + z) * l.length + n)
  | [], _ => by simpa [gather] using h
  | i :: l, j => by
    have e : (x + y + z) * (l.length + 1) + n - x - y - z = (x + y + z) * l.length + n := by rw [Nat.mul_succ]; omega
    simp only [gather, Prog.Budget, h1, h2, h3, List.length_cons, e]
    exact ⟨by rw [Nat.mul_succ]; omega, fun _ => ⟨by rw [Nat.mul_succ]; omega, fun _ => ⟨by rw [Nat.mul_succ]; omega, fun _ => gather_budget h1 h2 h3 h l _⟩⟩⟩
theorem peer_budget {c : Cmd XQ → Nat} {x} (h : ∀ p, c (.xof p) = x) : ∀ (l : List Bytes) (f : List Y → α), (peer (fun ys => .ret (f ys)) l).Budget c (x * l.length)
  | [], _ => trivial
  | u :: l, f => by
    simp only [peer, Prog.Budget, h, List.length_cons, Nat.mul_succ, Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left .., fun y => by
      cases y with
      | y y => exact peer_budget h l fun ys => f (y :: ys)
      | seen _ => exact fun _ s => (nomatch s.choose_spec.1)⟩
theorem rally_budget {L pts} {f : List Y → Nat × Nat → α} : let A := rally M W L pts f; let N := (W M.d).N
    A.Budget Cmd.isXof pts.length ∧ A.Budget Cmd.isCall (2 * N + 3 * L.length) ∧ A.Budget Cmd.isMake N ∧ A.Budget Cmd.isKeyRun L.length ∧
      A.Budget Cmd.isKeygen L.length := by
  have k := fun (c : Cmd XQ → Nat) a b x y z u h1 h2 h3 h4 h5 h6 => keys_budget (c := c) (d := M.d) (a := a) (b := b) h1 h2
    (gather_budget (M := M) (x := x) (y := y) (z := z) h3 h4 h5 (peer_budget (x := u) h6 pts fun ys => (slots 0 L).map (f ys)) L 0) (List.range (W M.d).N)
  simp only [List.length_range] at k
  refine ⟨(k _ 0 0 0 0 0 1 ?_ ?_ ?_ ?_ ?_ ?_).mono (by omega), (k _ 1 1 1 1 1 0 ?_ ?_ ?_ ?_ ?_ ?_).mono (by omega),
    (k _ 1 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_).mono (by omega), (k _ 0 0 1 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_).mono (by omega),
    (k _ 0 0 1 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_).mono (by omega)⟩ <;> intros <;> rfl
/-- The parties L hold the batch, and their values v lie on a polynomial of degree f. -/
def Meet.Lined {F : Type} [Lean.Grind.Field F] (M : Meet) (W : Num → Com) (pt : Place → F) (L : List Nat) (v : Place → F) : Prop :=
  (∀ i ∈ L, i ∈ holders M.task.nat) ∧ Cons pt (W M.d).f (L.map (Fin.ofNat 256)) v
theorem lined_of {F : Type} [Lean.Grind.Field F] {pt : Place → F} {L v u x} (hL : ∀ i ∈ L, Honest W (M.d, i)) (h : Fit pt (W M.d).f (good W M.run) u x)
    (e : ∀ i ∈ L, i ∈ holders M.task.nat ∧ v (Fin.ofNat 256 i) = u (Fin.ofNat 256 i)) : M.Lined W pt L v :=
  ⟨fun i m => (e i m).1, (h.subset (in_good hL fun i m => (e i m).1)).cons.congr fun _ m => let ⟨i, a, b⟩ := List.mem_map.1 m; b ▸ (e i a).2⟩
/-- **One value 1 beside f + 1 values 0 is off degree f**, and f + 2 values always lie on degree f + 1. -/
theorem spike_off {p : Nat} [FermatPrime p] (hp : 256 < p) {f i : Nat} {l : List Nat} (n : (i :: l).Nodup) (s : ∀ j ∈ i :: l, j < 128) :
    (f + 1 ≤ l.length → ¬ Cons (placePt (p := p)) f ((i :: l).map (Fin.ofNat 256)) fun j => if j = Fin.ofNat 256 i then 1 else 0) ∧
    (l.length ≤ f + 1 → ∀ v, Cons (placePt (p := p)) (f + 1) ((i :: l).map (Fin.ofNat 256)) v) := by
  have inj : ∀ a ∈ i :: l, ∀ b ∈ i :: l, Fin.ofNat 256 a = Fin.ofNat 256 b → a = b := fun a x b y e => by
    have := congrArg Fin.val e; have := s a x; have := s b y; simp only [Fin.val_ofNat] at *; omega
  have d : Distinct (placePt (p := p)) ((i :: l).map (Fin.ofNat 256)) := placePt_distinct hp
    (List.pairwise_map.2 (n.imp_of_mem fun x y ne e => ne (inj _ x _ y e))) (.inl fun _ m => by
      obtain ⟨a, x, rfl⟩ := List.mem_map.1 m
      have := s a x; simp only [Fin.val_ofNat]; omega)
  refine ⟨fun h ⟨g, g1, g2⟩ => ?_, fun h v => ⟨_, (interp_isPoly d.nodup v).mono (by simp; omega), fun j m => (interp_pt d v m).symm⟩⟩
  have z := g1.eq_zero_of_pts (S := l.map (Fin.ofNat 256)) (List.nodup_cons.1 d).2 (by simpa using h) (fun j m => by
    obtain ⟨a, x, rfl⟩ := List.mem_map.1 m
    rw [← g2 _ (List.mem_cons_of_mem _ m)]
    exact if_neg fun e => (List.nodup_cons.1 n).1 (inj a (List.mem_cons_of_mem _ x) i List.mem_cons_self e ▸ x))
    (placePt (Fin.ofNat 256 i))
  rw [← g2 _ List.mem_cons_self] at z
  exact Lean.Grind.Field.zero_ne_one (z.symm.trans (if_pos rfl))

variable {L : List Nat} {g : World Store → List (List (Bytes × Bytes)) → Prop} {inp : Octets} {p s : Nat}
/-- The flag is down and each last call has replied. -/
def Spoken (w : World Store) (l : List (List (Bytes × Bytes))) : Prop := w.flag = false ∧ ∀ r ∈ l, r ≠ []
theorem spoken {w : World Store} {f : Nat × Nat → β} {l : List (Proc Store × β)} {r : β → List (Bytes × Bytes)} (a : w.flag = false) (h : M.Lists L f l)
    (n : ∀ x, r (f x) ≠ []) : Spoken w (l.map fun y => r y.2) := ⟨a, fun _ m => by
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
  obtain ⟨x, -, -, e⟩ := h.1 y my
  rw [e]; exact n x⟩

/-- The chance of astray and of g on the last world and the last replies. -/
noncomputable def astrayWith (g : World Store → List (List (Bytes × Bytes)) → Prop) (code : Entry → Lang.Proc) (W : Num → Com)
    (A : Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets))) : Rat :=
  (((A.via (step (codeMachine code) W) (start _)).bind fun s => (answers (codeMachine code) s.2 (s.1.take 128)).map fun l =>
    decide (g s.2 (l.map (·.2.2)) ∧ astray W s.2 (s.1.take 128) l)).run (lazy (MM.univ Y)) []).Pr (·.1)
/-- Two values and the room for tags. -/
def Meet.pair (M : Meet) (a b : Place → FP) (i : Nat) : Bytes :=
  encP [a (Fin.ofNat 256 i), b (Fin.ofNat 256 i)] ++ .replicate (32 * ((holders M.task.nat).length - 1)) 0
def askPair (M : Meet) (W : Num → Com) (L : List Nat) (inp : Octets) (a b : Place → FP) :=
  rally M W L [] fun _ x => (x.1, inp, octets (M.pair a b x.2))
variable {u v : Place → FP}
theorem pair_lt (i : Nat) : ∀ x ∈ M.pair u v i, x < 256 := by
  unfold Meet.pair
  have := encP_lt [u (Fin.ofNat 256 i), v (Fin.ofNat 256 i)]
  generalize encP _ = z at this
  exact fun x m => (List.mem_append.1 m).elim (this x) fun m => by rw [List.eq_of_mem_replicate m]; decide
theorem astray_chance {st : Stmt} {E : Nat → Events} {o : Bool} {msg : Nat → Bytes} (hb : ∀ i, ∀ x ∈ msg i, x < 256) (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i))
    (hl : L.length ≤ 128) (h : ∀ O i, marks O ⟨head, st, .lit 0⟩ [.replicate M.a 0, [], inp.nat, msg i, [], []] = E i ∧ Ev.fault ∉ E i)
    (H : ∀ w l, w.flag = false → M.Lists L (fun x => (inp.nat, replies (E x.2))) l → (g w (l.map (·.2.2)) ∧ ((∃ y ∈ l, y.2.2 = []) ∨
      ∃ r ns p, ¬ Aligns W l r ns p 1 ∨ ¬ Aligns W l r ns p 2) ↔ o = true)) :
    astrayWith g (lastly st) W (rally M W L [] fun _ x => (x.1, inp, octets (msg x.2))) = ind o :=
  rally_chance hW hn hL fun O w f b S => by
    obtain ⟨l, gl, k⟩ := answers_gives (O := O) (msg := fun i => octets (msg i)) (fun i => by rw [octets_nat (hb i)]; exact h O i) _ S
    rw [(slots_facts 0 L).1] at k
    have n := (slots_facts 0 L).2.2
    dsimp only
    rw [slots_take hl]
    refine gl.bind (Bool.eq_iff_iff.2 ?_)
    rw [← H w l f k, decide_eq_true_iff, astray, List.map_map]
    simp only [f, b, Function.comp_def, n, Bool.false_eq_true, false_or, not_false_eq_true, true_and]
theorem pair_ne {i} : M.pair u v i ≠ [] := fun z => by
  have := congrArg List.length z
  rw [Meet.pair, List.length_append, length_encP] at this
  simp [lenP] at this
theorem aligns_lined {l} (hL : ∀ i ∈ L, Honest W (M.d, i)) (hi : inp.nat.take 2 = [p, s])
    (k : M.Lists L (fun x => (inp.nat, [(M.pair u v x.2, [])])) l) (h : Aligns W l M.run (M.ns.nat.take (64 * (places W M.run).length)) p s) :
    M.Lined W ptP L u ∧ (s = 1 → M.Lined W ptP L v) := by
  obtain ⟨n, fam, x, a, b⟩ := h
  have key : ∀ i ∈ L, i ∈ holders M.task.nat ∧ u (Fin.ofNat 256 i) = fam 0 (Fin.ofNat 256 i) ∧ (s = 1 → v (Fin.ofNat 256 i) = fam 1 (Fin.ofNat 256 i)) := fun i m => by
    obtain ⟨y, my, _, hy, e⟩ := k.2 i m
    obtain ⟨c, z, rest, d⟩ := b y my (has_in hy) (by rw [e]; exact hi) (M.pair u v i, []) (by rw [e]; exact List.mem_cons_self) pair_ne
    rw [hy.1] at c d
    refine ⟨c, ?_⟩
    dsimp only [Meet.pair] at d
    split at d
    · have t := congrArg List.length d.1
      rw [List.length_append, List.length_append, length_encP, length_encP, d.2, List.length_replicate, tab, List.length_map, List.length_range] at t
      obtain rfl : n = 2 := by simp only [lenP, List.length_cons, List.length_nil, Meet.run] at t; omega
      have t := (encP_pre (a := [_, _]) (b := [fam 0 (Fin.ofNat 256 i), fam 1 (Fin.ofNat 256 i)]) (by rfl) d.1).1
      exact ⟨(List.cons.inj t).1, fun _ => (List.cons.inj (List.cons.inj t).2).1⟩
    · next c => exact ⟨(List.cons.inj (encP_pre (a := [_, _]) (b := [_, _]) (by rfl) d).1).1, (absurd · c)⟩
  exact ⟨lined_of hL (a 0) fun i m => ⟨(key i m).1, (key i m).2.1⟩, fun e => lined_of hL (a 1) fun i m => ⟨(key i m).1, (key i m).2.2 e⟩⟩
theorem aligns_of {l} (hH : ∀ i ∈ L, i ∈ holders M.task.nat) (k : M.Lists L (fun x => (inp.nat, [(M.pair u v x.2, [])])) l)
    (a : Cons ptP (W M.d).f (good W M.run) u) (b : Cons ptP (W M.d).f (good W M.run) v) (r ns p s) : Aligns W l r ns p s := by
  by_cases c : r = M.run
  · subst c
    obtain ⟨x, a⟩ := a.fit; obtain ⟨x', b⟩ := b.fit
    refine ⟨2, fun t => if t = 0 then u else v, fun t => if t = 0 then x else x', fun t => by dsimp only; split; exact a; exact b, fun y m _ _ z mz _ => ?_⟩
    obtain ⟨i, mi, hy, e⟩ := k.1 y m
    rw [e, List.mem_singleton] at mz
    rw [mz, hy.1]
    refine ⟨hH _ mi, v (Fin.ofNat 256 i.2), .replicate (32 * ((holders M.task.nat).length - 1)) 0, ?_⟩
    dsimp only
    split
    · exact ⟨rfl, List.length_replicate⟩
    · rfl
  · exact ⟨0, fun _ _ => 0, fun _ => 0, fun _ => Fit.const .., fun y m i => let ⟨_, _, hy, _⟩ := k.1 y m; absurd (i.2.1.symm.trans hy.2.1) c⟩
/-- **Replies off the polynomials lose**: at step 1 in either value, at step 2 in the first, or from a party that holds nothing; also with the
flag down and all calls answered (g). -/
theorem astray_loses (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128) (hg : ∀ w l, Spoken w l → g w l)
    (hi : inp.nat.take 2 = [p, s]) (hs : s = 1 ∨ s = 2) (h : ¬ M.Lined W ptP L u ∨ s = 1 ∧ ¬ M.Lined W ptP L v) :
    astrayWith g (lastly told) W (askPair M W L inp u v) = 1 := by
  refine (astray_chance (o := true) pair_lt hW hn hL hl (fun _ _ => ⟨marks_told, by simp⟩) fun w l f k => iff_of_true ?_ rfl).trans ind_true
  have n : ¬ Aligns W l M.run _ p s := fun a => have z := aligns_lined hL hi k a; h.elim (· z.1) fun y => y.2 (z.2 y.1)
  refine ⟨hg _ _ (spoken (r := (·.2)) f k fun _ => List.cons_ne_nil _ _), .inr ⟨_, _, _, hs.imp (fun e => e ▸ n) fun e => e ▸ n⟩⟩
/-- **Replies on the polynomials do not lose**: the same program on values that fit, and on all values the twin that answers with its store of zeros. -/
theorem aligned_holds (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128)
    (hH : ∀ i ∈ L, i ∈ holders M.task.nat) :
    (Cons ptP (W M.d).f (good W M.run) u → Cons ptP (W M.d).f (good W M.run) v → astrayWith (fun _ _ => True) (lastly told) W (askPair M W L inp u v) = 0) ∧
    (M.a = 9 + 32 * ((holders M.task.nat).length - 1) → astrayWith (fun _ _ => True) (lastly stock) W (askPair M W L inp u v) = 0) := by
  have key : ∀ {u' v' : Place → FP} {l}, Cons ptP (W M.d).f (good W M.run) u' → Cons ptP (W M.d).f (good W M.run) v' →
      M.Lists L (fun x => (inp.nat, [(M.pair u' v' x.2, [])])) l →
      (True ∧ ((∃ y ∈ l, y.2.2 = []) ∨ ∃ r ns p, ¬ Aligns W l r ns p 1 ∨ ¬ Aligns W l r ns p 2) ↔ false = true) := fun a b k =>
    iff_of_false (fun z => z.2.elim (fun ⟨y, m, e⟩ => let ⟨_, _, _, t⟩ := k.1 y m; by rw [t] at e; cases e)
      fun ⟨r, ns, p, z⟩ => z.elim (· (aligns_of hH k a b ..)) (· (aligns_of hH k a b ..))) nofun
  refine ⟨fun a b => ?_, fun e => ?_⟩
  · exact (astray_chance pair_lt hW hn hL hl (fun _ _ => ⟨marks_told, by simp⟩) fun w l _ k => key a b k).trans ind_false
  · have z : ∀ i, List.replicate M.a 0 = M.pair (fun _ => 0) (fun _ => 0) i := fun i => by
      rw [e, Meet.pair, ← List.replicate_append_replicate]; rfl
    exact (astray_chance (E := fun i => [.reply (M.pair (fun _ => 0) (fun _ => 0) i) []]) pair_lt hW hn hL hl (fun _ i => ⟨z i ▸ marks_stock, by simp⟩)
      fun w l _ k => key (Fit.const ..).cons (Fit.const ..).cons k).trans ind_false
/-- A last call with no reply loses, with the flag down. -/
theorem unanswered_loses (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128) (ne : L ≠ []) :
    astrayWith (fun w _ => w.flag = false) (lastly .skip) W (askPair M W L inp u v) = 1 := by
  obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil L ne
  exact (astray_chance (o := true) pair_lt hW hn hL hl (fun _ _ => ⟨marks_skip, by simp⟩) fun w l f k => iff_of_true
    ⟨f, .inl (let ⟨y, a, _, _, e⟩ := k.2 i m; ⟨y, a, by rw [e]; rfl⟩)⟩ rfl).trans ind_true

theorem xor_twice : ∀ (t k r : Bytes), t.length ≤ k.length → ∃ z, List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) t k ++ r) k = t ++ z
  | [], k, r, _ => ⟨_, rfl⟩
  | a :: t, b :: k, r, h => by
    obtain ⟨z, e⟩ := xor_twice t k r (Nat.le_of_succ_le_succ h)
    exact ⟨z, by simp only [List.zipWith_cons_cons, List.cons_append, e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
theorem xor_octets {t k : Bytes} (a : ∀ x ∈ t, x < 256) (b : ∀ x ∈ k, x < 256) : ∀ x ∈ List.zipWith (· ^^^ ·) t k, x < 256 := fun x m => by
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem m
  rw [List.getElem_zipWith]
  exact Nat.xor_lt_two_pow (n := 8) (a _ (List.getElem_mem _)) (b _ (List.getElem_mem _))
theorem flat_octets (ys : List Y) : ∀ x ∈ flatY ys, x < 256 := fun x m => by
  obtain ⟨y, -, m⟩ := List.mem_flatMap.1 m
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
  exact (y j).isLt
theorem zero_octets (n : Nat) : ∀ x ∈ List.replicate n 0, x < 256 := fun x m => by rw [List.eq_of_mem_replicate m]; decide
theorem both_octets {t k : Bytes} (a : ∀ x ∈ t, x < 256) (b : ∀ x ∈ k, x < 256) : ∀ x ∈ t ++ k, x < 256 := fun x m => (List.mem_append.1 m).elim (a x) (b x)
abbrev Tried := List (Proc Store × Try × List (Bytes × Bytes) × Bytes)
/-- The chance of g and of a loss, where the last calls go to e, read the points pts and are judged by bad. -/
noncomputable def triedWith (e : Entry) (pts : Nat → List FP → List Bytes) (bad : List Try → Tried → Prop) (g : World Store → List (List (Bytes × Bytes)) → Prop)
    (code : Entry → Lang.Proc) (W : Num → Com) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) : Rat :=
  (((A.via (step (codeMachine code) W) (start _)).bind fun s => (tries (codeMachine code) s.2 e pts (s.1.take 128)).map fun l =>
    decide (g s.2 (l.map (·.2.2.1)) ∧ (s.2.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ s.2.NoGood W ∧ bad (s.1.take 128) l))).run (lazy (MM.univ Y)) []).Pr (·.1)
variable {j : Nat} {key : List FP}
theorem tried_chance {e pts} {bad : List Try → Tried → Prop} {st : Stmt} {msg : Bytes → Nat → Bytes} {E : Bytes → Nat → Events} {o : Bool}
    (he : e = .phase ∨ e = .free) (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128)
    (hb : ∀ ys i, ∀ x ∈ msg (flatY ys) i, x < 256) (h : ∀ O k i, marks O ⟨head, st, .lit 0⟩ [.replicate M.a 0, [], inp.nat, msg k i, [], []] = E k i ∧ Ev.fault ∉ E k i)
    (H : ∀ w k t l, w.flag = false → k.length = 64 * (pts j key).length → (t.map (·.1)).Nodup →
      M.Lists L (fun x => (((x.1, inp, octets (msg k x.2), j, key) : Try), replies (E k x.2), k)) l →
      (g w (l.map (·.2.2.1)) ∧ ((∃ y ∈ l, y.2.2.1 = []) ∨ bad t l) ↔ o = true)) :
    triedWith e pts bad g (lastly st) W (rally M W L (pts j key) fun ys x => (x.1, inp, octets (msg (flatY ys) x.2), j, key)) = ind o :=
  rally_chance hW hn hL fun O w f b S => by
    generalize ey : ((pts j key).map fun u => O (.shake256, u, 0)) = ys
    obtain ⟨l, gl, k⟩ := tries_gives (O := O) he (pts := pts) (j := j) (key := key) (msg := fun i => octets (msg (flatY ys) i))
      (fun i => by rw [octets_nat (hb ys i)]; exact h O _ i) _ S
    rw [(slots_facts 0 L).1, ey] at k
    dsimp only
    rw [slots_take hl]
    refine gl.bind (Bool.eq_iff_iff.2 ?_)
    rw [← H w _ ((slots 0 L).map fun x => (x.1, inp, octets (msg (flatY ys) x.2), j, key)) l f (by rw [length_flatY, ← ey, List.length_map]) 
      (by rw [List.map_map]; exact (slots_facts 0 L).2.2) k, decide_eq_true_iff]
    simp only [f, b, Bool.false_eq_true, false_or, not_false_eq_true, true_and]

/-- The chance of g and of a loss in the game of Locked. -/
noncomputable def lockedWith g code (W : Num → Com) :=
  triedWith .free (fun g x => tab 61 (encRespPt g x)) (fun _ l => ∃ r ns p g, ¬ EncResps W l r ns p g) g code W
/-- The share z of a response under the stream k. -/
def shut (z : Nat → Place → Fq) (k : Bytes) (i : Nat) : Bytes := List.zipWith (· ^^^ ·) (encRespText (tab 1280 (z · (Fin.ofNat 256 i)))) k
def askShut (M : Meet) (W : Num → Com) (L : List Nat) (inp : Octets) (j : Nat) (key : List FP) (z : Nat → Place → Fq) :=
  rally M W L (tab 61 (encRespPt j key)) fun ys x => ((x.1, inp, octets (shut z (flatY ys) x.2), j, key) : Try)
variable {z : Nat → Place → Fq}
theorem text_eq (l : List Fq) : encRespText l = .replicate 64 0 ++ encQ l := rfl
theorem tab_length {γ : Type} (n : Nat) (f : Nat → γ) : (tab n f).length = n := by rw [tab, List.length_map, List.length_range]
theorem text_length (f : Nat → Fq) : (encRespText (tab 1280 f)).length = 64 * 61 := by
  rw [text_eq, List.length_append, length_encQ, tab_length, List.length_replicate]
theorem shut_lt (ys : List Y) (i : Nat) : ∀ x ∈ shut z (flatY ys) i, x < 256 :=
  xor_octets (by rw [text_eq]; exact both_octets (zero_octets _) (encQ_lt _)) (flat_octets ys)
attribute [local irreducible] encRespText tab
/-- **Shares of a response off the polynomials lose**, at each of the places, or from a party that holds nothing. -/
theorem locked_loses (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128) (hg : ∀ w l, Spoken w l → g w l)
    (hi : inp.nat = [p, j, 1] ++ encP key) {t : Nat} (ht : t < 1280) (h : ¬ M.Lined W ptQ L (z t)) :
    lockedWith g (lastly told) W (askShut M W L inp j key z) = 1 := by
  refine (tried_chance (o := true) (.inr rfl) hW hn hL hl shut_lt (fun _ _ _ => ⟨marks_told, by simp⟩) fun w k _ l f lk _ q => iff_of_true
    ⟨hg _ _ (spoken (r := (·.2.1)) f q fun _ => List.cons_ne_nil _ _), .inr ⟨M.run, M.ns.nat.take (64 * (places W M.run).length), p, j,
      fun ⟨fam, x, a, b⟩ => h (lined_of hL (a t) fun i m => ?_)⟩⟩ rfl).trans ind_true
  obtain ⟨y, my, _, hy, e⟩ := q.2 i m
  rw [tab_length] at lk
  obtain ⟨c, d⟩ := b y my (has_in hy) (by rw [e]) (by rw [e]; exact hi) (shut z k i, []) (by rw [e]; exact List.mem_cons_self) fun n => by
    have := congrArg List.length n
    rw [shut, List.length_zipWith, text_length, lk] at this
    cases this
  rw [hy.1] at c d
  rw [e] at d
  obtain ⟨r, e1⟩ := xor_twice (encRespText (tab 1280 (z · (Fin.ofNat 256 i)))) k [] (by rw [text_length, lk])
  obtain ⟨r', e2⟩ := xor_twice (encRespText (tab 1280 (fam · (Fin.ofNat 256 i)))) k [] (by rw [text_length, lk])
  have d : List.zipWith (· ^^^ ·) _ k = List.zipWith (· ^^^ ·) _ k := d
  rw [d, e2] at e1
  have e3 := (List.append_inj e1 (by rw [text_length, text_length])).1
  rw [text_eq, text_eq, List.append_cancel_left_eq] at e3
  have e4 := encQ_inj' e3
  unfold tab at e4
  exact ⟨c, (List.map_inj_left.1 e4 t (List.mem_range.2 ht)).symm⟩
/-- **Shares on the polynomials do not lose**, nor does the twin that refuses, on all values. -/
theorem locked_holds (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128) :
    ((∀ i ∈ L, i ∈ holders M.task.nat) → (∀ t, Cons ptQ (W M.d).f (good W M.run) (z t)) →
      lockedWith (fun _ _ => True) (lastly told) W (askShut M W L inp j key z) = 0) ∧
    lockedWith (fun _ _ => True) (lastly mute) W (askShut M W L inp j key z) = 0 := by
  refine ⟨fun hH a => (tried_chance (o := false) (.inr rfl) hW hn hL hl shut_lt (fun _ _ _ => ⟨marks_told, by simp⟩) fun w k _ l _ _ _ q => iff_of_false
      (fun n => n.2.elim (fun ⟨y, m, e⟩ => let ⟨_, _, _, t⟩ := q.1 y m; by rw [t] at e; cases e) fun ⟨r, ns, p, g, n⟩ => n ?_) nofun).trans ind_false,
    (tried_chance (o := false) (.inr rfl) hW hn hL hl shut_lt (fun _ _ _ => ⟨marks_mute, by simp⟩) fun w k _ l _ _ _ q => iff_of_false
      (fun n => n.2.elim (fun ⟨y, m, e⟩ => let ⟨_, _, _, t⟩ := q.1 y m; by rw [t] at e; cases e) fun ⟨r, ns, p, g, n⟩ =>
        n ⟨fun _ _ => 0, fun _ => 0, fun _ => Fit.const .., fun y m _ _ _ x mx ne => ?_⟩) nofun).trans ind_false⟩
  · by_cases c : r = M.run
    · subst c
      refine ⟨z, fun t => choose (a t).fit, fun t => choose_spec (a t).fit, fun y m _ _ _ x mx _ => ?_⟩
      obtain ⟨i, mi, hy, e⟩ := q.1 y m
      rw [e] at mx ⊢
      rw [List.mem_singleton.1 mx, hy.1]
      exact ⟨hH _ mi, rfl⟩
    · exact ⟨fun _ _ => 0, fun _ => 0, fun _ => Fit.const .., fun y m i => let ⟨_, _, hy, _⟩ := q.1 y m; absurd (i.2.1.symm.trans hy.2.1) c⟩
  · obtain ⟨i, -, -, e⟩ := q.1 y m
    rw [e] at mx
    exact absurd (congrArg Prod.fst (List.mem_singleton.1 mx)) ne

/-- The chance of g and of a loss in the game of Parted. -/
noncomputable def partedWith g code (W : Num → Com) := triedWith .phase (fun j x => [partPt j x 0, partPt j x 1])
  (fun t l => (t.map (·.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2) g code W
/-- Part j, with the first value v, under the stream k and at its place among zeros, in a reply of the least length that Parts judges. -/
def Meet.part (M : Meet) (W : Num → Com) (inp : Octets) (j : Nat) (v : Place → FP) (k : Bytes) (i : Nat) : Bytes :=
  let a := lenP (1 + 10 * (3 * (holders M.task.nat).length - 3 * (W M.d).f - 2))
  .replicate (j * (a + 64) - 64) 0 ++ (List.zipWith (· ^^^ ·) (.replicate 64 0 ++ encP [v (Fin.ofNat 256 i), 0]) k ++
    .replicate ((j + 1) * (a + 192) + 3840 * wholes inp.nat - (j * (a + 64) + 73)) 0)
def askPart (M : Meet) (W : Num → Com) (L : List Nat) (inp : Octets) (j : Nat) (key : List FP) (v : Place → FP) :=
  rally M W L [partPt j key 0, partPt j key 1] fun ys x => ((x.1, inp, octets (M.part W inp j v (flatY ys) x.2), j, key) : Try)
theorem part_lt (ys : List Y) (i : Nat) : ∀ x ∈ M.part W inp j v (flatY ys) i, x < 256 :=
  both_octets (zero_octets _) (both_octets (xor_octets (both_octets (zero_octets _) (encP_lt _)) (flat_octets ys)) (zero_octets _))
attribute [local irreducible] encP
theorem part_opens {k : Bytes} (lk : k.length = 64 * 2) (i : Nat) : let a := lenP (1 + 10 * (3 * (holders M.task.nat).length - 3 * (W M.d).f - 2))
    let t := List.zipWith (· ^^^ ·) ((M.part W inp j v k i).drop (j * (a + 64) - 64)) k
    (j + 1) * (a + 192) + 3840 * wholes inp.nat ≤ (M.part W inp j v k i).length + 64 ∧ t.take 64 = .replicate 64 0 ∧
      (t.drop 64).take 9 = encP [v (Fin.ofNat 256 i), 0] := by
  intro a t
  have l9 : (encP [v (Fin.ofNat 256 i), 0]).length = 9 := by rw [length_encP]; simp [lenP]
  obtain ⟨r, e⟩ := xor_twice (.replicate 64 0 ++ encP [v (Fin.ofNat 256 i), 0]) k (.replicate ((j + 1) * (a + 192) + 3840 * wholes inp.nat - (j * (a + 64) + 73)) 0)
    (by rw [List.length_append, l9, lk, List.length_replicate]; decide)
  have e : t = _ := (congrArg (List.zipWith (· ^^^ ·) · k) (List.drop_left' List.length_replicate)).trans e
  rw [e, List.append_assoc, List.take_left' List.length_replicate, List.drop_left' List.length_replicate, List.take_left' l9]
  refine ⟨?_, rfl, rfl⟩
  simp only [Meet.part, List.length_append, List.length_replicate, List.length_zipWith, l9, lk, a]
  omega
/-- **A part whose first values are off the polynomial loses**, at places 1 and 2, or from a party that holds nothing. -/
theorem parted_loses (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128) (hg : ∀ w l, Spoken w l → g w l)
    (hi : inp.nat.take 2 = [p, 2]) (hj : j = 1 ∨ j = 2) (hk : key.length = 10) (h : ¬ M.Lined W ptP L v) :
    partedWith g (lastly told) W (askPart M W L inp j key v) = 1 := by
  refine (tried_chance (pts := fun j x => [partPt j x 0, partPt j x 1]) (o := true) (.inl rfl) hW hn hL hl part_lt (fun _ _ _ => ⟨marks_told, by simp⟩)
    fun w k _ l f lk nd q => iff_of_true ?_ rfl).trans ind_true
  have n : ¬ Parts W l M.run (M.ns.nat.take (64 * (places W M.run).length)) p j := fun ⟨fam, x, a, b⟩ => h (lined_of hL a fun i m => by
    obtain ⟨y, my, _, hy, e⟩ := q.2 i m
    have o := part_opens (M := M) (W := W) (inp := inp) (j := j) (v := v) lk i
    have d := b y my (has_in hy) (by rw [e]) (by rw [e]; exact hk) (by rw [e]; exact hi) (M.part W inp j v k i, []) (by rw [e]; exact List.mem_cons_self)
    rw [e, hy.1] at d
    obtain ⟨c, _, d⟩ := d o.1 o.2.1
    exact ⟨c, (List.cons.inj (encP_inj' (by rfl) (o.2.2.symm.trans d))).1⟩)
  exact ⟨hg _ _ (spoken (r := (·.2.1)) f q fun _ => List.cons_ne_nil _ _), .inr ⟨nd, _, _, _, hj.imp (fun e => e ▸ n) fun e => e ▸ n⟩⟩
/-- **Parts on the polynomial do not lose**, nor does the twin that refuses, on all values. -/
theorem parted_holds (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128) :
    ((∀ i ∈ L, i ∈ holders M.task.nat) → Cons ptP (W M.d).f (good W M.run) v →
      partedWith (fun _ _ => True) (lastly told) W (askPart M W L inp j key v) = 0) ∧
    partedWith (fun _ _ => True) (lastly mute) W (askPart M W L inp j key v) = 0 := by
  refine ⟨fun hH a => (tried_chance (pts := fun j x => [partPt j x 0, partPt j x 1]) (o := false) (.inl rfl) hW hn hL hl part_lt
      (fun _ _ _ => ⟨marks_told, by simp⟩) fun w k _ l _ lk _ q => ?_).trans ind_false,
    (tried_chance (pts := fun j x => [partPt j x 0, partPt j x 1]) (o := false) (.inl rfl) hW hn hL hl part_lt
      (fun _ _ _ => ⟨marks_mute, by simp⟩) fun w k _ l _ _ _ q => ?_).trans ind_false⟩
  all_goals
    suffices a : ∀ r ns p j, Parts W l r ns p j from iff_of_false (fun n => n.2.elim
      (fun ⟨y, m, e⟩ => let ⟨_, _, _, t⟩ := q.1 y m; by rw [t] at e; cases e) fun ⟨_, _, _, _, n⟩ => n.elim (· (a ..)) (· (a ..))) nofun
    intro r ns p j'
  · by_cases c : r = M.run
    · subst c
      obtain ⟨x, a⟩ := a.fit
      refine ⟨v, x, a, fun y m _ ej _ _ x mx => ?_⟩
      obtain ⟨i, mi, hy, e⟩ := q.1 y m
      rw [e] at mx ej ⊢
      obtain rfl : j = j' := ej
      rw [List.mem_singleton.1 mx, hy.1]
      exact fun _ _ => ⟨hH _ mi, 0, (part_opens lk i.2).2.2⟩
    · exact ⟨fun _ => 0, 0, Fit.const .., fun y m i => let ⟨_, _, hy, _⟩ := q.1 y m; absurd (i.2.1.symm.trans hy.2.1) c⟩
  · refine ⟨fun _ => 0, 0, Fit.const .., fun y m _ _ _ _ x mx ln => ?_⟩
    obtain ⟨i, -, -, e⟩ := q.1 y m
    rw [e] at mx
    rw [List.mem_singleton.1 mx, Nat.succ_mul] at ln
    simp only [List.length_nil] at ln
    omega
/-- A last call of free or phase with no reply loses both games, with the flag down. -/
theorem unanswered_tries (hW : ∀ d, (W d).Fit) (hn : M.ns.nat ≠ []) (hL : ∀ i ∈ L, Honest W (M.d, i)) (hl : L.length ≤ 128) (ne : L ≠ []) :
    lockedWith (fun w _ => w.flag = false) (lastly .skip) W (askShut M W L inp j key z) = 1 ∧
    partedWith (fun w _ => w.flag = false) (lastly .skip) W (askPart M W L inp j key v) = 1 := by
  obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil L ne
  exact ⟨(tried_chance (o := true) (.inr rfl) hW hn hL hl shut_lt (fun _ _ _ => ⟨marks_skip, by simp⟩) fun w _ _ l f _ _ k => iff_of_true
    ⟨f, .inl (let ⟨y, a, _, _, e⟩ := k.2 i m; ⟨y, a, by rw [e]; rfl⟩)⟩ rfl).trans ind_true,
    (tried_chance (pts := fun j x => [partPt j x 0, partPt j x 1]) (o := true) (.inl rfl) hW hn hL hl part_lt (fun _ _ _ => ⟨marks_skip, by simp⟩)
      fun w _ _ l f _ _ k => iff_of_true ⟨f, .inl (let ⟨y, a, _, _, e⟩ := k.2 i m; ⟨y, a, by rw [e]; rfl⟩)⟩ rfl).trans ind_true⟩
/-- A set flag counts as astray, and a last call that faults counts as one with no reply. -/
theorem flag_astray {σ : Type} {w : World σ} (f : w.flag = true) (o l) : astray W w o l := .inl f
theorem fault_unanswered {σ : Type} {m : Machine XQ σ} {w : World σ} {h : Nat} {P} (hp : w.procs[h]? = some P) {t : List (Ev σ)}
    (e : ∀ e s i, m.exec e s i = .ret (.reply a [] :: t)) (ht : t = [] ∨ t = [.fault]) (x y : Octets) (en : Entry) : let r := if t = [] then [(a, [])] else []
    answers m w [(h, x, y)] = .ret [(P, x.nat, r)] ∧ tries m w en (fun _ _ => []) [(h, x, y, j, key)] = .ret [(P, (h, x, y, j, key), r, [])] := by
  rcases ht with rfl | rfl <;> simp only [answers, tries, hp, e] <;> exact ⟨by simp [Prog.bind, Prog.map, replies, Ev.isFault],
    by simp [Prog.bind, Prog.map, replies, Ev.isFault, flatY]; rfl⟩

section
variable {code : Entry → Lang.Proc} (hW : ∀ d, (W d).Fit) {γ : Rat} (hγ : Spread γ) {q n k r c : Nat} (hq : 61 ≤ q ∧ q ≤ 2 ^ 252)
  (hn : 2 * (W M.d).N + 3 * L.length ≤ n ∧ n ≤ 2 ^ 59) (hk : (W M.d).N ≤ k) (hr : L.length ≤ r) (hc : L.length ≤ c)
include hW hγ hq hn hk hr hc
/-- **The statements cover these plays**, at all counts from theirs up to the caps; so they fail for the programs above wherever their bounds are below 1. -/
theorem aligned_covers {red} (h : Aligned code red) : let A := askPair M W L inp u v
    astrayWith (fun _ _ => True) code W A ≤ 21 / 20 * (advKem k r (red W A n k r c) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
      Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r c) (2 ^ 9 * n) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := rally_budget (W := W) (M := M) (L := L) (pts := []) (f := fun _ x => (x.1, inp, octets (M.pair u v x.2)))
  simp only [astrayWith, true_and]
  exact h W _ q n k r c γ hW hγ hq.2 hn.2 (b1.mono (Nat.zero_le _)) (b2.mono hn.1) (b3.mono hk) (b4.mono hr) (b5.mono hc)
theorem locked_covers {red} (h : Locked code red) : let A := askShut M W L inp j key z
    lockedWith (fun _ _ => True) code W A ≤ 21 / 20 * (advKem k r (red W A n k r c) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
      Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r c) (2 ^ 9 * n) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := rally_budget (W := W) (M := M) (L := L) (pts := tab 61 (encRespPt j key))
    (f := fun ys x => ((x.1, inp, octets (shut z (flatY ys) x.2), j, key) : Try))
  rw [tab_length] at b1
  simp only [lockedWith, triedWith, true_and]
  exact h W _ q n k r c γ hW hγ hq.2 hn.2 (b1.mono hq.1) (b2.mono hn.1) (b3.mono hk) (b4.mono hr) (b5.mono hc)
theorem parted_covers {red} (h : Parted code red) : let A := askPart M W L inp j key v; let all := q + 2 ^ 33 * (n + 129)
    partedWith (fun _ _ => True) code W A ≤ 21 / 20 * (advKem k r (red W A n k r c) + delta γ all (n + 128) (k * r) + (all : Rat) ^ 2 / 2 ^ 512) ∧
      Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r c) (2 ^ 9 * n) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := rally_budget (W := W) (M := M) (L := L) (pts := [partPt j key 0, partPt j key 1])
    (f := fun ys x => ((x.1, inp, octets (M.part W inp j v (flatY ys) x.2), j, key) : Try))
  simp only [partedWith, triedWith, true_and]
  exact h W _ q n k r c γ hW hγ hq.2 hn.2 (b1.mono (Nat.le_trans (by decide : 2 ≤ 61) hq.1)) (b2.mono hn.1) (b3.mono hk) (b4.mono hr) (b5.mono hc)
end
/-- At 17 of 25 with eight corrupt parties: ten of the 25 holders answer with one value 1 beside nine values 0 (spike_off), and the twin with its
store of zeros does not lose. -/
theorem rally_large : let W : Num → Com := fun _ => ⟨17, 8, 25, 17, List.range 8⟩
    let M : Meet := ⟨0, octets (.replicate 64 0 ++ [1, 1, 25, 25] ++ List.range 25), .replicate 1600 1, 777⟩
    let L := List.range' 8 10; let key : List FP := .replicate 10 0
    (∀ i ∈ L, i ∈ holders M.task.nat) ∧
    astrayWith Spoken (lastly told) W (askPair M W L [0, 1] (fun _ => 0) fun j => if j = 8 then 1 else 0) = 1 ∧
    astrayWith Spoken (lastly told) W (askPair M W L [0, 2] (fun j => if j = 8 then 1 else 0) fun _ => 0) = 1 ∧
    lockedWith Spoken (lastly told) W (askShut M W L (octets ([0, 0, 1] ++ encP key)) 0 key fun t j => if t = 1279 ∧ j = 8 then 1 else 0) = 1 ∧
    partedWith Spoken (lastly told) W (askPart M W L [0, 2, 0] 2 key fun j => if j = 8 then 1 else 0) = 1 ∧
    astrayWith (fun _ _ => True) (lastly stock) W (askPair M W L [0, 2] (fun j => if j = 8 then 1 else 0) fun _ => 0) = 0 := by
  intro W M L key
  have hW : ∀ d, (W d).Fit := fun _ => by unfold Com.Fit; decide
  have hL : ∀ i ∈ L, Honest W (M.d, i) := by unfold Honest; decide
  have hn : M.ns.nat ≠ [] := by decide +kernel
  have a := fun h : M.Lined W ptP L fun j => if j = 8 then 1 else 0 =>
    (spike_off (f := 8) (i := 8) (l := List.range' 9 9) (by decide) (by decide) (by decide)).1 (by decide) h.2
  have b := fun h : M.Lined W ptQ L fun j => if j = 8 then 1 else 0 =>
    (spike_off (f := 8) (i := 8) (l := List.range' 9 9) (by decide) (by decide) (by decide)).1 (by decide) h.2
  have hH : ∀ i ∈ L, i ∈ holders M.task.nat := by decide +kernel
  exact ⟨hH, astray_loses hW hn hL (by decide) (fun _ _ => id) rfl (.inl rfl) (.inr ⟨rfl, a⟩),
    astray_loses hW hn hL (by decide) (fun _ _ => id) rfl (.inr rfl) (.inl a),
    locked_loses (t := 1279) hW hn hL (by decide) (fun _ _ => id) (octets_nat (both_octets (by decide) (encP_lt _))) (by decide) (by simpa only [true_and] using b),
    parted_loses hW hn hL (by decide) (fun _ _ => id) rfl (.inr rfl) rfl a, (aligned_holds hW hn hL (by decide) hH).2 (by decide +kernel)⟩
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.astray_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.astray_loses
/-- info: 'Threshold.Moulin.Toy.aligned_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.aligned_holds
/-- info: 'Threshold.Moulin.Toy.unanswered_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.unanswered_loses
/-- info: 'Threshold.Moulin.Toy.locked_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.locked_loses
/-- info: 'Threshold.Moulin.Toy.locked_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.locked_holds
/-- info: 'Threshold.Moulin.Toy.parted_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.parted_loses
/-- info: 'Threshold.Moulin.Toy.parted_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.parted_holds
/-- info: 'Threshold.Moulin.Toy.unanswered_tries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.unanswered_tries
/-- info: 'Threshold.Moulin.Toy.spike_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.spike_off
/-- info: 'Threshold.Moulin.Toy.rally_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.rally_budget
/-- info: 'Threshold.Moulin.Toy.aligned_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.aligned_covers
/-- info: 'Threshold.Moulin.Toy.locked_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.locked_covers
/-- info: 'Threshold.Moulin.Toy.parted_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.parted_covers
/-- info: 'Threshold.Moulin.Toy.rally_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.rally_large
/-- info: 'Threshold.Moulin.Toy.flag_astray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.flag_astray
/-- info: 'Threshold.Moulin.Toy.fault_unanswered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.fault_unanswered
