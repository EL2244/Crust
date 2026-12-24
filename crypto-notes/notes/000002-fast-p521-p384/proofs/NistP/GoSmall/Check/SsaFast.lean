import NistP.GoSmall.Check.SsaRun
import Isa.Kernel.Eval
import NistP.Kernel.Ours
import Isa.Kernel.Fast
/-! # The same steps, shorter for the kernel (not trusted) -/
namespace NistP.GoSmall.Trace.Ssa
open Isa.Sym Isa.Kernel

def goStep (P : Linked) (s : S) : Option S := match step P s with | .go t => some t | _ => none

structure Ctx where
  blocks : Trie (List I)
  defers : List (V × List V)
  after : After
  stack : List (Nat × Frame)

abbrev K := List I → Trie V → Ctx → Mem → Option S
def mk (c : List I) (g : Trie V) (x : Ctx) (m : Mem) : S := ⟨⟨c, x.blocks, g, x.defers, x.after⟩, x.stack, m⟩
def cold (P : Linked) (k : K) (c : List I) (g : Trie V) (x : Ctx) (m : Mem) : Option S :=
  match step P (mk c g x m) with
  | .go ⟨⟨c, b, g, d, a⟩, st, m⟩ => k c g ⟨b, d, a, st⟩ m
  | _ => none

def moved (g : Trie V) : List (Nat × O) → Trie V → Trie V
  | [], h => h
  | (r, o) :: l, h => moved g l (h.set r (o.val g))
def hop (k : K) (b : Nat) (l : List (Nat × O)) (g : Trie V) (x : Ctx) (m : Mem) : Option S :=
  match x.blocks.get b with
  | some c => k c (moved g l g) x m
  | none => k [] (moved g l g) x m
def onNat (k : V → Option S) (no : Unit → Option S) (i j : Nat) : Op → Option S
  | .add => bif Nat.blt (Nat.add i j) 9223372036854775808 then k (.int (.ofNat (Nat.add i j))) else none
  | .mul => bif Nat.blt (Nat.mul i j) 9223372036854775808 then k (.int (.ofNat (Nat.mul i j))) else none
  | .sub => bif Nat.ble j i && Nat.blt (Nat.sub i j) 9223372036854775808 then k (.int (.ofNat (Nat.sub i j))) else no ()
  | .lt => k (.bool (Nat.blt i j)) | .gt => k (.bool (Nat.blt j i)) | .le => k (.bool (Nat.ble i j)) | .ge => k (.bool (Nat.ble j i))
  | .eq => k (.bool (Nat.beq i j))
  | _ => no ()
def asNat (k : Nat → Option S) (no : Unit → Option S) : V → Option S
  | .int (.ofNat i) => k i
  | _ => no ()
def copied (P : Linked) (m : Mem) (k : V → Option S) : V → Option S
  | .int i => k (.int i)
  | v => bif v.movable P.views m then k v else none

def hot (P : Linked) (k : K) (i : I) (c : List I) (g : Trie V) (x : Ctx) (m : Mem) : Option S :=
  match i with
  | .field r p j => match p.val g with
    | .ref l q => k c (g.set r (.ref l (q ++ [j]))) x m
    | .own l q => k c (g.set r (.own l (q ++ [j]))) x m
    | _ => none
  | .load r p => match p.val g with
    | .own y q => match (g.get y).bind (·.at q) with
      | some v => copied P m (fun v => k c (g.set r v) x m) v
      | none => none
    | .ref l q => match fetch l q m with
      | .ok (v, t) => copied P t (fun v => k c (g.set r v) x t) v
      | .error _ => none
    | _ => cold P k (i :: c) g x m
  | .store p v => match p.val g with
    | .own y [] => match g.get y with
      | some _ => bif (v.val g).free then k c (g.set y (v.val g)) x m else none
      | none => none
    | _ => cold P k (i :: c) g x m
  | .bin r o _ a b => asNat (fun u => asNat (fun w => onNat (fun v => k c (g.set r v) x m) (fun _ => cold P k (i :: c) g x m) u w o)
      (fun _ => cold P k (i :: c) g x m) (b.val g)) (fun _ => cold P k (i :: c) g x m) (a.val g)
  | .index r p a _ _ => match p.val g with
    | .cells u o n _ => asNat (fun j => bif Nat.blt j n then k c (g.set r (.cell u (o + j * u) (o + n * u))) x m else none) (fun _ => none) (a.val g)
    | _ => cold P k (i :: c) g x m
  | .jump b l => hop k b l g x m
  | .branch a b l b' l' => match a.val g with
    | .bool true => hop k b l g x m
    | .bool false => hop k b' l' g x m
    | _ => none
  | .var r z false => k c (g.set r z) x m
  | _ => cold P k (i :: c) g x m

/-! The kernel remembers what a closed term gives.  So an instruction is turned once into a function in which registers are paths. -/
structure Box (α : Type) where
  val : α
noncomputable section
def getter : Nat → Nat → Box (Trie V → Option V)
  | 0, k => ⟨fun t => t.getR k⟩
  | f + 1, k => bif Nat.beq k 1 then ⟨fun t => match t with | .nil => none | .node v _ _ => v⟩ else
    match getter f (Nat.shiftRight k 1) with
    | ⟨h⟩ => bif Nat.beq (Nat.land k 1) 0 then ⟨fun t => match t with | .nil => none | .node _ l _ => h l⟩ else ⟨fun t => match t with | .nil => none | .node _ _ r => h r⟩
def setter : Nat → Nat → Box (Option V → Trie V → Trie V)
  | 0, k => ⟨fun x t => t.setR x k⟩
  | f + 1, k => bif Nat.beq k 1 then ⟨fun x t => match t with | .nil => .node x .nil .nil | .node _ l r => .node x l r⟩ else
    match setter f (Nat.shiftRight k 1) with
    | ⟨h⟩ => bif Nat.beq (Nat.land k 1) 0 then ⟨fun x t => match t with | .nil => Trie.pathR x k k | .node v l r => .node v (h x l) r⟩
      else ⟨fun x t => match t with | .nil => Trie.pathR x k k | .node v l r => .node v l (h x r)⟩
def get1 (n : Nat) := getter (Nat.succ n) (Nat.succ n)
def set1 (n : Nat) := setter (Nat.succ n) (Nat.succ n)
def operand : O → Box (Trie V → V)
  | .c v => ⟨fun _ => v⟩
  | .r n => match get1 n with | ⟨h⟩ => ⟨fun g => match h g with | some v => v | none => .unknown⟩
def movers : List (Nat × O) → Box (Trie V → Trie V → Trie V)
  | [] => ⟨fun _ h => h⟩
  | (r, o) :: l => match set1 r, operand o, movers l with | ⟨s⟩, ⟨v⟩, ⟨n⟩ => ⟨fun g h => n g (s (some (v g)) h)⟩
def hop1 (k : K) (b : Nat) (g : Trie V) (x : Ctx) (m : Mem) : Option S := match x.blocks.get b with | some c => k c g x m | none => k [] g x m
def via (k : V → Mem → Option S) : Except String (V × Mem) → Option S
  | .ok (v, t) => k v t
  | .error _ => none
def next (k : K) : Next → Option S
  | .go ⟨⟨c, b, g, d, a⟩, st, m⟩ => k c g ⟨b, d, a, st⟩ m
  | _ => none
def natOp (o : Op) : Box ((V → Option S) → (Unit → Option S) → Nat → Nat → Option S) := match o with
  | .add => ⟨fun k no i j => onNat k no i j .add⟩ | .sub => ⟨fun k no i j => onNat k no i j .sub⟩ | .mul => ⟨fun k no i j => onNat k no i j .mul⟩
  | .lt => ⟨fun k _ i j => k (.bool (Nat.blt i j))⟩ | .gt => ⟨fun k _ i j => k (.bool (Nat.blt j i))⟩ | .le => ⟨fun k _ i j => k (.bool (Nat.ble i j))⟩
  | .ge => ⟨fun k _ i j => k (.bool (Nat.ble j i))⟩ | .eq => ⟨fun k _ i j => k (.bool (Nat.beq i j))⟩
  | _ => ⟨fun _ no _ _ => no ()⟩

def compile (P : Linked) (i : I) : Box (K → K) := match i with
  | .field r p j => match set1 r, operand p with
    | ⟨s⟩, ⟨p⟩ => ⟨fun k c g x m => match p g with
      | .ref l q => k c (s (some (.ref l (q ++ [j]))) g) x m
      | .own l q => k c (s (some (.own l (q ++ [j]))) g) x m
      | _ => none⟩
  | .load r p => match set1 r, operand p with
    | ⟨s⟩, ⟨p⟩ => ⟨fun k c g x m => match p g with
      | .own y q => match ((get1 y).val g).bind (·.at q) with
        | some v => copied P m (fun v => k c (s (some v) g) x m) v
        | none => none
      | .ref l q => via (fun v t => copied P t (fun v => k c (s (some v) g) x t) v) (fetch l q m)
      | v => via (fun v t => k c (s (some v) g) x t) (load P.views g v m)⟩
  | .store p v => match operand p, operand v with
    | ⟨p⟩, ⟨v⟩ => ⟨fun k c g x m => match p g with
      | .own y [] => match (get1 y).val g with
        | some _ => bif (v g).free then k c ((set1 y).val (some (v g)) g) x m else none
        | none => none
      | u => match store g u (v g) m with | .ok (g, t) => k c g x t | .error _ => none⟩
  | .bin r o w a b' => match set1 r, operand a, operand b', natOp o with
    | ⟨s⟩, ⟨a⟩, ⟨b⟩, ⟨f⟩ => ⟨fun k c g x m =>
      let no (_ : Unit) := via (fun v t => k c (s (some v) g) x t) (operate o w (b'.shown g) (a g) (b g) m)
      asNat (fun u => asNat (fun w => f (fun v => k c (s (some v) g) x m) no u w) no (b g)) no (a g)⟩
  | .index r p a e n => match set1 r, operand p, operand a with
    | ⟨s⟩, ⟨p⟩, ⟨a⟩ => ⟨fun k c g x m => asNat (fun j => match p g with
      | .cells u o n _ => bif Nat.blt j n then k c (s (some (.cell u (o + j * u) (o + n * u))) g) x m else none
      | v => via (fun v t => k c (s (some v) g) x t) (index g j e n v m)) (fun _ => none) (a g)⟩
  | .part r a j => match set1 r, operand a with
    | ⟨s⟩, ⟨a⟩ => ⟨fun k c g x m => match (match a g with | v@(.cons ..) => v.nth j | v => v.part j) with | some v => k c (s (some v) g) x m | none => none⟩
  | .jump b l => match movers l with | ⟨l⟩ => ⟨fun k _ g x m => hop1 k b (l g g) x m⟩
  | .branch a b l b' l' => match operand a, movers l, movers l' with
    | ⟨a⟩, ⟨l⟩, ⟨l'⟩ => ⟨fun k _ g x m => match a g with
      | .bool true => hop1 k b (l g g) x m
      | .bool false => hop1 k b' (l' g g) x m
      | _ => none⟩
  | .var r z false => match set1 r with | ⟨s⟩ => ⟨fun k c g x m => k c (s (some z) g) x m⟩
  | .call r f args => ⟨fun k c g x m => next k ((mk (.call r f args :: c) g x m).call P c r (f.val g) (args.map (·.val g)) (args.map (·.shown g)))⟩
  | i => ⟨fun k c g x m => cold P k (i :: c) g x m⟩

def fast (P : Linked) : Nat → K
  | 0 => fun c g x m => some (mk c g x m)
  | n + 1 => fun c g x m => match c with
    | [] => none
    | i :: c => (compile P i).val (fast P n) c g x m
def fastS (P : Linked) (n : Nat) : S → Option S
  | ⟨⟨c, b, g, d, a⟩, st, m⟩ => fast P n c g ⟨b, d, a, st⟩ m
end

theorem getter_eq : ∀ f k t, (getter f k).val t = t.getR k
  | 0, _, _ => rfl
  | f + 1, k, t => by
    rw [getter, Trie.getR_eq]
    cases t <;> simp only [Trie.getC] <;> cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> first | rfl | exact (getter_eq f _ _).trans (by rw [Trie.getR_eq]; rfl)
theorem setter_eq : ∀ f k x t, (setter f k).val x t = t.setR x k
  | 0, _, _, _ => rfl
  | f + 1, k, x, t => by
    rw [setter, Trie.setR_eq]
    cases t with
    | nil =>
      cases c : Nat.beq k 1
      · cases Nat.beq (Nat.land k 1) 0 <;> simp only [Trie.setC, Trie.pathR_eq] <;> rfl
      · cases Nat.eq_of_beq_eq_true c; rfl
    | node => simp only [Trie.setC]; cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> first | rfl | (simp only [cond_true, cond_false, setter_eq f, Trie.setR_eq])
theorem get1_eq (n) : get1 n = ⟨fun g => g.get n⟩ := congrArg Box.mk (funext (getter_eq n.succ n.succ))
theorem set1_eq (n) : set1 n = ⟨fun x g => g.setR x (Nat.succ n)⟩ := congrArg Box.mk (funext fun x => funext (setter_eq n.succ n.succ x))
theorem operand_eq (o) : operand o = ⟨o.val⟩ := by
  cases o; rw [operand, get1_eq]; exact congrArg Box.mk (funext fun g => by simp only [O.val]; cases g.get _ <;> rfl); rfl
theorem movers_eq : ∀ l, movers l = ⟨fun g h => moved g l h⟩
  | [] => rfl
  | (_, _) :: l => by rw [movers, set1_eq, operand_eq, movers_eq l]; rfl
theorem natOp_eq (o) : natOp o = ⟨fun k no i j => onNat k no i j o⟩ := by cases o <;> rfl

theorem moved_eq (g) : ∀ l h, moved g l h = l.foldl (fun h (m : Nat × O) => h.set m.1 (m.2.val g)) h
  | [], _ => rfl
  | _ :: l, _ => moved_eq g l _
theorem hop_eq {k b l g x m c} : hop k b l g x m = (fun s : S => k s.now.code s.now.regs x m) ((mk c g x m).jump b l m) := by
  unfold hop; simp only [S.jump, mk, moved_eq]; cases x.blocks.get b <;> rfl

theorem cold_put {P k c i g x m r} {a : M V} (e : step P (mk (i :: c) g x m) = (mk (i :: c) g x m).put c r a) :
    cold P k (i :: c) g x m = match a m with | .ok (v, t) => k c (g.set r v) x t | .error _ => none := by
  rw [cold, e, S.put, S.run]; show _ = match a (mk (i :: c) g x m).mem with | .ok (v, t) => _ | .error _ => _
  cases a (mk (i :: c) g x m).mem <;> rfl
theorem copied_eq {P m k v} : copied P m k v = bif v.movable P.views m then k v else none := by
  cases v <;> first | rfl | simp [copied, V.movable, V.small, V.wiped, V.secret]
theorem int_eq (n : Nat) (m : Mem) : int (.ofNat n) m = bif Nat.blt n 9223372036854775808 then .ok (.int (.ofNat n), m) else .error "range" := by
  unfold int
  by_cases h : n < 9223372036854775808
  · rw [if_pos (by simp only [Int.ofNat_eq_natCast]; omega), Nat.blt_eq.mpr h]; rfl
  · rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega), show Nat.blt n 9223372036854775808 = false from Bool.eq_false_iff.2 fun e => h (Nat.blt_eq.mp e)]; rfl
theorem onNat_eq {k : V → Option S} {no i j o m} (h : no () = match o.onInt (.ofNat i) (.ofNat j) m with | .ok (v, _) => k v | .error _ => none) :
    onNat k no i j o = no () := by
  have b (p : Prop) [Decidable p] (c : Bool) (e : p ↔ c = true) : decide p = c := by cases c <;> simp_all
  cases o <;> try rfl
  case add => rw [h, Op.onInt, show Int.ofNat i + Int.ofNat j = .ofNat (Nat.add i j) from rfl, int_eq, onNat]; generalize Nat.blt _ _ = z; cases z <;> rfl
  case mul => rw [h, Op.onInt, show Int.ofNat i * Int.ofNat j = .ofNat (Nat.mul i j) from rfl, int_eq, onNat]; generalize Nat.blt _ _ = z; cases z <;> rfl
  case sub =>
    rw [onNat]
    cases c : Nat.ble j i && Nat.blt (Nat.sub i j) 9223372036854775808
    · rfl
    · rw [Bool.and_eq_true, Nat.ble_eq] at c
      rw [h, Op.onInt, show Int.ofNat i - Int.ofNat j = .ofNat (Nat.sub i j) from (Int.ofNat_sub c.1).symm, int_eq, c.2]; rfl
  case eq => rw [h]; exact congrArg (k <| .bool ·) (b _ _ (by simp [Int.ofNat_inj])).symm
  all_goals rw [h]; exact congrArg (k <| .bool ·) (b _ _ (by simp)).symm
theorem onInt_mem {o : Op} {a b m v t} (e : o.onInt a b m = .ok (v, t)) : t = m := by
  have i {x v t} (e : int x m = .ok (v, t)) : t = m := by unfold int at e; split at e <;> cases e; rfl
  cases o <;> simp only [Op.onInt] at e <;> (repeat' split at e) <;> first | exact i e | (cases e; rfl) | cases e

theorem hot_eq {P k i c g x m} : hot P k i c g x m = cold P k (i :: c) g x m := by
  cases i <;> try rfl
  case field r p j => rw [cold_put rfl, hot]; show _ = match (match p.val g with | .ref l q => _ | .own x q => _ | _ => _ : M V) m with | .ok (v, t) => _ | .error _ => _; cases p.val g <;> rfl
  case load r p =>
    rw [hot]; split
    · rename_i y q e
      rw [cold_put rfl]; show _ = match load P.views g (p.val g) m with | .ok (v, t) => _ | .error _ => _
      rw [e, load]
      · cases (g.get y).bind (·.at q) with
        | none => rfl
        | some v => simp only [copied_eq, bind, StateT.bind, some', pure, StateT.pure, Except.pure, Except.bind, need, get, getThe, MonadStateOf.get, StateT.get]; cases v.movable P.views m <;> rfl
      all_goals nofun
    · rename_i l q e
      rw [cold_put rfl]; show _ = match load P.views g (p.val g) m with | .ok (v, t) => _ | .error _ => _
      rw [e, load]
      · simp only [bind, StateT.bind, Except.bind]
        rcases fetch l q m with _ | ⟨v, t⟩
        · rfl
        · simp only [copied_eq, need, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure]; cases v.movable P.views t <;> rfl
      all_goals nofun
    · rfl
  case store p v =>
    rw [hot]; split
    · rename_i y e
      rw [cold, show step P (mk (.store p v :: c) g x m) = (mk (.store p v :: c) g x m).run (store g (p.val g) (v.val g)) _ from rfl, e, store]
      simp only [S.run, bind, StateT.bind, Except.bind, need, mk]
      cases (v.val g).free <;> cases g.get y <;> rfl
    · rfl
  case bin r o w a b =>
    rw [hot]
    unfold asNat; split
    · split
      · rename_i u ea _ w' eb
        refine onNat_eq (m := m) ?_
        rw [cold_put rfl]; show (match operate o w (b.shown g) (a.val g) (b.val g) m with | .ok (v, t) => _ | .error _ => _) = _
        rw [ea, eb, operate]
        rcases e : o.onInt (.ofNat u) (.ofNat w') m with _ | ⟨v, t⟩
        · rfl
        · cases onInt_mem e; rfl
      · rfl
    · rfl
  case index r p a e n =>
    rw [hot]; split
    · rename_i u o k' _ ep
      rw [cold_put rfl]; show _ = match (nat (a.val g) >>= fun j => index g j e n (p.val g)) m with | .ok (v, t) => _ | .error _ => _
      rw [ep]
      rcases a.val g with ⟨j | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try rfl
      show cond _ _ _ = match within (j < k') _ m with | .ok (v, t) => _ | .error _ => _
      by_cases h : j < k'
      · rw [Nat.blt_eq.mpr h, decide_eq_true h]; rfl
      · rw [show Nat.blt j k' = false from Bool.eq_false_iff.2 fun e => h (Nat.blt_eq.mp e), decide_eq_false h]; rfl
    · rfl
  case jump b l => exact hop_eq
  case branch a b l b' l' =>
    rw [hot, cold, show step P (mk (.branch a b l b' l' :: c) g x m) = (match a.val g with | .bool true => _ | .bool false => _ | .dat h => _ | _ => _) from rfl]
    rcases a.val g with _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact hop_eq | rfl
  case var r z b => cases b <;> rfl

theorem compile_eq {P k i c g x m} : (compile P i).val k c g x m = cold P k (i :: c) g x m := by
  have put {i r} {a : M V} (e : step P (mk (i :: c) g x m) = (mk (i :: c) g x m).put c r a) :
      via (fun v t => k c (g.set r v) x t) (a m) = cold P k (i :: c) g x m := by rw [cold_put e]; rcases a m with _ | ⟨_, _⟩ <;> rfl
  cases i <;> try rfl
  all_goals simp only [compile, set1_eq, get1_eq, operand_eq, movers_eq, natOp_eq]
  case field | jump | branch => rw [← hot_eq]; rfl
  case var r z b => cases b; rw [← hot_eq]; simp only [set1_eq]; rfl; rfl
  case load r p =>
    split
    · rename_i e; rw [← hot_eq, hot, e]; rfl
    · rename_i l q e; rw [← hot_eq, hot, e]; dsimp only; rcases fetch l q m with _ | ⟨_, _⟩ <;> rfl
    · exact put rfl
  case store p v =>
    split
    · rename_i e; rw [← hot_eq, hot, e]; rfl
    · rw [cold, show step P (mk (.store p v :: c) g x m) = (mk (.store p v :: c) g x m).run (store g (p.val g) (v.val g)) _ from rfl, S.run]
      simp only [show (mk (.store p v :: c) g x m).mem = m from rfl]
      rcases store g (p.val g) (v.val g) m with _ | ⟨_, _⟩ <;> rfl
  case bin r o w a b =>
    rw [← hot_eq, hot, ← put (i := .bin r o w a b) rfl]; rfl
  case index r p a e n =>
    have h := hot_eq (P := P) (k := k) (i := .index r p a e n) (c := c) (g := g) (x := x) (m := m)
    have u := put (i := .index r p a e n) (a := nat (a.val g) >>= fun j => index g j e n (p.val g)) rfl
    rw [hot] at h
    revert h u
    rcases a.val g with ⟨j | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact fun _ u => u
    cases p.val g <;> first | exact fun _ u => u | exact fun h _ => h
  case part r a j =>
    rw [← put (i := .part r a j) rfl]
    show _ = via _ (some' (match a.val g with | v@(.cons ..) => v.nth j | v => v.part j) "part" m)
    generalize (match a.val g with | v@(.cons ..) => v.nth j | v => v.part j) = z
    cases z <;> rfl

theorem fast_eq {P} : ∀ {n c g x m}, fast P n c g x m = iter (goStep P) n (mk c g x m)
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, i :: c, g, x, m => by
    show (compile P i).val (fast P n) c g x m = _
    rw [compile_eq, cold, iter, goStep]
    cases step P (mk (i :: c) g x m) <;> first | rfl | exact fast_eq
theorem fastS_eq {P n s} : fastS P n s = iter (goStep P) n s := fast_eq

open Lean Meta Elab in
/-- `copy g of f`: g is the kernel's copy of f, named below this module, and g_eq says so. -/
elab "copy " g:ident " of " f:ident : command => Command.liftTermElabM do
  let f := mkConst (← realizeGlobalConstNoOverloadWithInfo f)
  let (k, h) ← forKernel' f
  let name := (← getCurrNamespace) ++ g.getId
  addDecl <| .defnDecl { name, levelParams := [], type := ← inferType f, value := k, hints := .abbrev, safety := .safe }
  modifyEnv (addNoncomputable · name)
  addDecl <| .thmDecl { name := name.appendAfter "_eq", levelParams := [], type := ← mkEq (mkConst name) f, value := h }

set_option maxHeartbeats 0
set_option Elab.async false
set_option kernel.close true
copy fastK of fastS
copy stepK of step
theorem fastS_closed {P n s} : fastK P n s = iter (goStep P) n s := by rw [fastK_eq, fastS_eq]

end NistP.GoSmall.Trace.Ssa
