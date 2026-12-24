import MoulinMajority.Sealed.Adaptive.Keys.Witness.Acting
import MoulinMajority.Sealed.Adaptive.Keys.Same.Proof
import MoulinMajority.Sealed.Keys.Witness.AmongRounds
import MoulinMajority.Sealed.Keys.Witness.Zero
/-! # A step of a key run, read on the static side

The static table answers a call under the key 0 with the value under the key that the pair holds. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (eval_mapM)
open MoulinMajority.Sealed.Keys.Seen (wishes inner)
variable {G : Setup} {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Programs whose calls meet a test -/
def Asks (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks P (k b)
  | .ask x k => P x ∧ ∀ y, Asks P (k y)
namespace Asks
variable {P : Q → Prop} {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (h : Asks P p) (h' : ∀ a, Asks P (f a)) : Asks P (p >>= f) := by
  show Asks P (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem one {x : Q} (h : P x) : Asks P (.ask x .ret : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem via {P' : Q' → Prop} {r : (x : Q) → Prog Q' R' (R x)} (h : Asks P p) (h' : ∀ x, P x → Asks P' (r x)) : Asks P' (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (h' x h.1).bind fun y => ih y (h.2 y)
theorem any (p : Prog Q R α) : Asks (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem mapM {f : α → Prog Q R β} (h : ∀ a, Asks P (f a)) (l : List α) : Asks P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem eval {g g' : (x : Q) → R x} (h : Asks P p) (e : ∀ x, P x → g x = g' x) : eval g p = eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => rw [eval_ask, eval_ask, e x h.1]; exact ih _ (h.2 _)
theorem serve {o : (x : Q') → R' x} {g : (x : Q) → R x} {r : (x : Q) → σ → Prog Q' R' (R x × σ)} {s} (h : Asks P p) (e : ∀ x, P x → Hop.eval o (r x s) = (g x, s)) :
    Hop.eval o (p.serve r s) = (Hop.eval g p, s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => exact (eval_bind ..).trans (by rw [e x h.1]; exact ih _ (h.2 _))
end Asks

/-! ## The answers to a machine -/
variable (o : Tables G) (W : Gear G) (i : Party G)
def realAt (b : Purse G) : (z : Oracle G ⊕ Kem G) → Two (Oracle.Ans G) Kem.Ans z
  | .inl z => o z
  | .inr (.encaps j m) => (encaps W (b.pk j) m).1
  | .inr (.secret j c) => if j = i then decaps W b.seed c else (b.made.lookup (j, c)).getD 0
def keyAt (s : Store G) (j : Party G) (h : Option (Handle G)) : Dig := eval (realAt o W i s.2) (keyOf W i s.1.1 j h)
def answers (s : Store G) (x : Wish G) : x.Ans := eval (realAt o W i s.2) (x.real W i s.1.1 s.1.2)
def Reads : Oracle G ⊕ Kem G → Prop | .inr (.encaps ..) => False | _ => True
variable {o W i}
theorem reads_serve {p : Real G α} (h : Asks Reads p) (b : Purse G) : eval o (p.serve (Purse.use W i) b) = (eval (realAt o W i b) p, b) :=
  h.serve fun x u => by rcases x with x | _ | _; exacts [rfl, u.elim, rfl]
theorem reads_key (spare j h) : Asks Reads (keyOf W i spare j h) := by
  cases h
  exacts [trivial, ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩]
theorem reads_wish (spare hedge) {x : Wish G} (h : ∀ u t j, x ≠ .send u t j) : Asks Reads (x.real W i spare hedge) := by
  cases x with
  | old κ x => exact Asks.bind (.mapM (fun j => Asks.bind (reads_key _ _ _) fun _ => by trivial) _) fun _ => (Asks.any _).via fun _ _ => .one trivial
  | cts => exact .one trivial
  | send => exact (h _ _ _ rfl).elim
  | flow j h rid out => exact (reads_key ..).bind fun _ => ⟨trivial, fun _ => by cases out <;> exact .one trivial⟩
  | wide => exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
theorem answers_old (s : Store G) (κ x) : answers o W i s (.old κ x) =
    eval (fun z => o (.inl z)) (x.real i (fun j => (((peers i x).map fun j => (j, keyAt o W i s j (κ j))).lookup j).getD 0) s.1.2) := by
  unfold answers Wish.real
  rw [eval_bind, eval_mapM, eval_via]
  simp only [eval_map]; rfl
theorem look_key (f : Party G → Dig) {l : List (Party G)} {j} (m : j ∈ l) : ((l.map fun j => (j, f j)).lookup j).getD 0 = f j := by
  induction l with
  | nil => cases m
  | cons k l ih =>
    by_cases u : j = k
    · subst u; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne u]; exact ih ((List.mem_cons.1 m).resolve_left u)

/-! ## The static table -/
abbrev Old (G : Setup) : MoulinMajority.Setup := G.static ∅
/-- The pair whose key a call reads. -/
def pairIn : MoulinMajority.Sealed.Keyed (Old G) → Party G × Party G | .run _ p => p | .echo a b .. | .mark _ a b _ => pairOf a b
def oldTable (o : Tables G) (K : Party G × Party G → Dig) : MoulinMajority.Sealed.Keys.Seen.Tables (Old G)
  | .inl (.inr (.keyed _ u)) => downPoint (.keyed (K (pairIn u)) u) (o (.inl (.inr (.keyed (K (pairIn u)) u.up))))
  | .inl z => downOracle z (o (.inl (upOracle z)))
  | .inr (.cts c) => o (.inr (.cts c))
  | .inr (.half ..) | .inr (.coins ..) => 0
  | .inr (.wide _) => fun _ => OnBytes.Witness.tbWide
theorem old_wide (K x) : MoulinMajority.Sealed.Keys.wideOf (oldTable o K (.inr (.wide x))) = 0 := MoulinMajority.Sealed.Keys.wideOf_zero
/-- The calls of a key run under the names κ. Wide integers are read only if w holds. -/
def Uses (w : Prop) (κ : MoulinMajority.Sealed.Keys.Ring (Old G)) : MoulinMajority.Sealed.Keys.Wish (Old G) → Prop
  | .old _ (.ora _) | .old _ (.hash _) | .cts _ => True
  | .old κ' (.tag ..) | .old κ' (.check ..) | .old κ' (.close ..) | .old κ' (.due ..) => κ' = κ
  | .flow j h .. => h = κ j
  | .wide .. => w
  | _ => False
theorem swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
variable {K : Party G × Party G → Dig} {s : Store G} {κ : MoulinMajority.Sealed.Keys.Ring (Old G)} {w : Prop}
theorem marks_at (hK : ∀ j, keyAt o W i s j (upRing κ j) = K (pairOf i j)) (l : MoulinMajority.Sealed.Label) (v) (S : List (Party G)) (out : Bool) :
    let keys j := ((S.map fun j => (j, keyAt o W i s j (upRing κ j))).lookup j).getD 0
    eval (fun z => o (.inl z)) (S.mapM fun j => at' (.keyed (keys j) (.mark l.up (if out then i else j) (if out then j else i) v))) =
      eval (inner (oldTable o K)) (S.mapM fun j => MoulinMajority.Sealed.at' (G := Old G) (.keyed 0 (.mark l (if out then i else j) (if out then j else i) v))) := by
  intro keys
  rw [eval_mapM, eval_mapM]
  refine List.map_congr_left fun j m => ?_
  have : keys j = K (pairOf (if out then i else j) (if out then j else i)) := (look_key _ m).trans ((hK j).trans (by cases out; exacts [congrArg K (swap ..), rfl]))
  rw [this]; rfl
theorem agree (hK : ∀ j, keyAt o W i s j (upRing κ j) = K (pairOf i j)) (hw : w → ∀ y, wideOf (o (.inr (.wide y))) = 0) (x) (h : Uses w κ x) :
    downWish x (answers o W i s x.up) = wishes (oldTable o K) i x := by
  rcases x with ⟨κ', x⟩ | c | _ | ⟨j, e, rid, out⟩ | ⟨u, th⟩
  · refine (congrArg (downWant x) (answers_old s (upRing κ') x.up)).trans ?_
    cases x with
    | ora | hash => rfl
    | tag j v e =>
      obtain rfl : κ' = κ := h
      show o (.inl (.inr (.keyed (((([j].map fun j => (j, keyAt o W i s j (upRing κ' j)))).lookup j).getD 0) _))) = _
      rw [look_key _ (List.mem_singleton_self j), hK]; rfl
    | check j v e y =>
      obtain rfl : κ' = κ := h
      show decide (y = (o (.inl (.inr (.keyed (((([j].map fun j => (j, keyAt o W i s j (upRing κ' j)))).lookup j).getD 0) (.echo j i v e)))) : MoulinMajority.Sessions.Mac)) = _
      rw [look_key _ (List.mem_singleton_self j), hK, swap]; rfl
    | close l v S last m =>
      obtain rfl : κ' = κ := h
      have a := marks_at hK l v (others S i) true
      have b := marks_at hK l v (others S i) false
      simp only [if_true, Bool.false_eq_true, if_false] at a b
      simp only [downWant, MoulinMajority.Sealed.Want.up, wishes, Want.real, MoulinMajority.Sealed.Want.real, peers, eval_bind, Pi.zero_apply]
      erw [a, b]
      cases last <;> simp only [if_true, Bool.false_eq_true, if_false, eval_bind, eval_pure, eval_mapM] <;> rfl
    | due v S y =>
      obtain rfl : κ' = κ := h
      have b := marks_at hK .view v (others S i) false
      simp only [Bool.false_eq_true, if_false] at b
      simp only [downWant, MoulinMajority.Sealed.Want.up, wishes, Want.real, MoulinMajority.Sealed.Want.real, peers, eval_map, Pi.zero_apply]
      erw [b]; rfl
    | _ => exact h.elim
  · rfl
  · exact h.elim
  · obtain rfl : e = κ j := h
    have : answers o W i s (.flow j (upRing κ j) rid out) = (let rk : Dig := o (.inl (.inr (.keyed (keyAt o W i s j (upRing κ j)) (.run rid (pairOf i j)))))
        if out then o (.inl (.inr (.streams rk i j))) else o (.inl (.inr (.streams rk j i))) : PairStreams) := by
      unfold answers Wish.real; rw [eval_bind]; cases out <;> rfl
    refine (congrArg (fun (y : PairStreams) (u : MoulinMajority.Use) => y u.up) this).trans ?_
    rw [hK]; cases out <;> rfl
  · exact (hw h _).trans (old_wide ..).symm

/-! ## The calls of the steps -/
section
variable {D : MoulinMajority.Sealed.Wire (Old G)} (a : MoulinMajority.Sealed.Keys.Seat (Old G))
theorem uses_needs (u v x) : Asks (Uses w a.ring) (a.needs i u v x) := by cases x <;> exact ⟨by trivial, fun _ => trivial⟩
theorem uses_reply (hw : MoulinMajority.Sealed.commits a.proc.memory → w) (r handed tags sum list) : Asks (Uses w a.ring) (a.reply i D r handed tags sum list) := by
  unfold MoulinMajority.Sealed.Keys.Seat.reply MoulinMajority.Sealed.Keys.Seat.drop
  have rest (th y) : Asks (Uses w a.ring) (((MoulinMajority.Sealed.Keys.replied i a.proc.t a.proc.memory a.share a.proc.rid y r handed tags).via (a.needs i a.proc.th th))) :=
    (Asks.any _).via fun x _ => uses_needs a _ _ x
  have due (S) : Asks (Uses w a.ring) (sum.elim (pure false) fun y => MoulinMajority.Sealed.Keys.old a.ring (MoulinMajority.Sealed.want (.due a.proc.th S y))) := by
    cases sum; exacts [trivial, ⟨rfl, fun _ => trivial⟩]
  have one {x} (h : Uses w a.ring (.old a.ring x)) : Asks (Uses w a.ring) (MoulinMajority.Sealed.Keys.old a.ring (MoulinMajority.Sealed.want x)) := ⟨h, fun _ => trivial⟩
  have wide (u th) (h : MoulinMajority.Sealed.commits a.proc.memory) : Asks (Uses w a.ring) (MoulinMajority.Sealed.Keys.wish (.wide u th)) := ⟨hw h, fun _ => trivial⟩
  dsimp only
  repeat' first | trivial | exact one trivial | exact one rfl | exact due _ | exact rest .. | exact wide _ _ (And.right ‹_›) | refine Asks.bind ?_ fun _ => ?_ | split
/-- The names after the reply to round 1. -/
def ringAfter (i : Party G) (cts : Party G → Ct) : MoulinMajority.Sealed.Keys.Ring (Old G) := fun j => if j ∈ MoulinMajority.Sealed.Keys.mates i a.proc.t then
  some (if i < j then (a.proc.t, a.sent j, cts j) else (a.proc.t, cts j, a.sent j)) else a.ring j
theorem uses_greet (u cts list) : Asks (Uses w (ringAfter a i cts)) (a.greet i u cts list) := by
  unfold MoulinMajority.Sealed.Keys.Seat.greet MoulinMajority.Sealed.Keys.Seat.drop
  refine Asks.bind ⟨trivial, fun _ => trivial⟩ fun _ => ?_
  split_ifs
  · trivial
  refine Asks.bind ⟨trivial, fun _ => trivial⟩ fun rid => Asks.bind ⟨trivial, fun _ => trivial⟩ fun th => Asks.bind ?_ fun _ => trivial
  exact (Asks.any _).via fun x _ => uses_needs (i := i) (w := w) ⟨{ a.proc with rid := rid, first := th, th := th }, ringAfter a i cts, a.share, a.sent⟩ th th x
end

/-! ## One input for a process -/
theorem give_at {d : Desk G} {p : ℕ} {a b : MoulinMajority.Sealed.Keys.Seat (Old G)} {x y z} (hK : ∀ j, keyAt o W i s j (upRing κ j) = K (pairOf i j))
    (hw : w → ∀ y, wideOf (o (.inr (.wide y))) = 0) (ar : d.armed = []) (ha : d.procs p = some a.up) (u : Asks (Uses w κ) (a.take i (W.down ∅) [] x))
    (e : eval (wishes (oldTable o K) i) (a.take i (W.down ∅) [] x) = some (y, b, z)) (hd : b.proc.depth ≠ 0) :
    stepAt W o (s, d) i (.inr (.give p x.up)) = ({ word := y.up, mark := some (b.proc.t.up, b.proc.rid, a.proc.age), stored := z.map (·.1.up) }, s, { d with
      records := d.records ++ (z.map upRecord).toList, procs := update d.procs p (some (MoulinMajority.Sealed.Keys.Seat.up { b with proc.age := a.proc.age + 1 })) }) := by
  have c := seat_take i a (gear_matches W) [] x
  have r : Asks Reads ((a.up.take W i [] x.up).via (Wish.real W i s.1.1 s.1.2)) := by
    rw [show a.up.take W i [] x.up = _ from c.out, carried, Hop.via_map]
    refine Asks.bind (Asks.via (P := fun x => ∀ u t j, x ≠ .send u t j) (u.via fun x v => ⟨?_, fun _ => trivial⟩) fun _ => reads_wish _ _) fun _ => trivial
    cases x <;> first | exact v.elim | exact nofun
  have t : eval (answers o W i s) (a.up.take W i [] x.up) = some (y.up, b.up, z.map upRecord) := by
    rw [show eval (answers o W i s) (a.up.take W i [] x.up) = _ from c.eval _, u.eval (agree hK hw), e]; rfl
  have hd' : b.up.proc.depth ≠ 0 := (up_depth b.proc).trans_ne hd
  simp only [stepAt, running, Desk.step, ha, ar, eval_map, Hop.via_bind]
  erw [Prog.serve_bind, eval_bind, reads_serve r, eval_via, t]
  simp only [if_neg hd']
  cases z <;> rfl
end MoulinMajority.Adaptive.Sealed.Keys.Witness
