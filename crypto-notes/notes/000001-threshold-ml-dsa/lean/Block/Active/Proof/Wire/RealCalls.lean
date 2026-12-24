import Block.Active.Proof.Wire.RealPrims
/-! # How many primitives the channel code calls -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {Γ : Suite G} {F : Face G} {α β : Type}

theorem calls_mapM {Q : Type} {R : Q → Type} {o : Q → Bool} {f : α → Prog Q R β} {a : ℕ} (hf : ∀ x, (f x).Calls o a) (l : List α) :
    (l.mapM f).Calls o (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (hf x).bind_le (fun _ => ih.bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl) (by simp [Nat.succ_mul, Nat.add_comm])
theorem calls_dite {Q : Type} {R : Q → Type} {o : Q → Bool} {P : Prop} [Decidable P] {p p' : Prog Q R α} {m : ℕ}
    (h : P → p.Calls o m) (h' : p'.Calls o m) : (if P then p else p').Calls o m := by split; exacts [h ‹_›, h']
/-- The mark on the calls of the channel code. -/
def onPrim (o : Prim Γ → Bool) : Op F ⊕ Prim Γ → Bool := Sum.elim (fun _ => false) o
/-- A mark that weighs at most `a` on tests, `b` on calls of `G`, `c` on steps of tosses, and nothing else. -/
def Weighs (o : Prim Γ → Bool) (a b c : ℕ) : Prop :=
  ∀ x, (o x).toNat ≤ a * (isTest x).toNat + b * (isHash x).toNat + c * (isStep x).toNat
variable {o : Prim Γ → Bool} {a b c : ℕ} (h : Weighs o a b c)
theorem calls_op (x : Op F) (m : ℕ) : (op (Γ := Γ) x).Calls (onPrim o) m := ⟨Nat.zero_le _, fun _ => trivial⟩
include h
theorem calls_prim (x : Prim Γ) {m : ℕ} (hm : a * (isTest x).toNat + b * (isHash x).toNat + c * (isStep x).toNat ≤ m) :
    (prim (F := F) x).Calls (onPrim o) m := ⟨(h x).trans hm, fun _ => trivial⟩
theorem calls_test (e j i d x t) : (prim (F := F) (.test e j i d x t)).Calls (onPrim o) a :=
  calls_prim h _ (by simp [isTest, isHash, isStep])
theorem calls_step {x : Tosses.Call Γ.plan} (hx : isHash (.toss x) = false) : (prim (F := F) (.toss x)).Calls (onPrim o) c :=
  calls_prim h _ (by rcases x with _ | _ | _ | _ <;> first | (cases hx; done) | simp [isTest, isHash, isStep])
theorem calls_free {x : Prim Γ} (h1 : isTest x = false) (h2 : isHash x = false) (h3 : isStep x = false) :
    (prim (F := F) x).Calls (onPrim o) 0 := calls_prim h _ (by simp [h1, h2, h3])
theorem calls_tested (i e) {d : Digest G} (hd : #(d.1.old ∪ d.1.new) ≤ 256) (x tags) :
    (tested (F := F) (Γ := Γ) i e d x tags).Calls (onPrim o) (256 * a) := by
  unfold tested
  refine Prog.Calls.map (Prog.Calls.mono (calls_mapM (a := a) (fun j => ?_) _) ?_)
  · exact calls_test h ..
  rw [length_sort]
  refine Nat.mul_le_mul_right _ ((card_le_card ((erase_subset ..).trans ?_)).trans hd)
  cases e <;> simp [Echo.senders]
theorem calls_hear (i) {d : Digest G} (hd : #(d.1.old ∪ d.1.new) ≤ 256) (r sum tags e) :
    (hear (F := F) (Γ := Γ) i d r sum tags e).Calls (onPrim o) (256 * a + c) := by
  cases e with
  | none => trivial
  | some e =>
    refine (calls_tested h i e hd _ _).bind fun ok => .ite (.ite ?_ ?_) trivial
    · refine (calls_step h rfl).bind_le (b := 0) (fun v => ?_) le_rfl
      cases v with
      | none => trivial
      | some v => exact .ite ((calls_free h rfl rfl rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((calls_free h rfl rfl rfl).bind_le (b := 0) (fun _ => trivial) (Nat.zero_le _)) trivial
theorem calls_emit (i) (d : Digest G) (m : Said G) : (emit (F := F) (Γ := Γ) i d m).Calls (onPrim o) c := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (onPrim o) 0) : Prog.Calls (onPrim o)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (a := 0) (fun j => by exact calls_free h rfl rfl rfl) _) hk le_rfl
  have last {k : List Dealt → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (onPrim o) 0) : Prog.Calls (onPrim o)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (a := 0) (fun j => by exact calls_free h rfl rfl rfl) _) hk le_rfl
  refine .ite ((calls_step h rfl).map.bind_le (b := 0) (fun x => ?_) le_rfl) (Prog.Calls.mono ?_ (Nat.zero_le _))
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
omit h in
def isMessage : Move F Γ → Bool := (· matches .begin .. | .reply .. | .pass ..)
omit h in
def isG : Move F Γ → Bool := (· matches .G _)
set_option maxRecDepth 4000 in
theorem calls_wire (L : Limits) (W₀) (x : Move F Γ) (w : Desk G) :
    (wire L W₀ x w).Calls (onPrim o) ((256 * a + 4 * c) * (isMessage x).toNat + b * (isG x).toNat) := by
  cases x with
  | base x => exact (calls_op ..).map
  | G x => exact (calls_prim h _ (by simp [isTest, isHash, isStep, isG])).map
  | key n i j k => exact (calls_prim h _ (by simp [isTest, isHash, isStep])).map
  | start j t =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ 0) (b := 0) (fun l => ?_) (Nat.zero_le _)
    beta_reduce
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((calls_op ..).bind_le (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ 0) (b := 4 * c) (fun l => ?_) (by simp [isMessage, isG])
    beta_reduce
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (calls_mapM (a := c) (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (calls_step h rfl).map trivial
  | reply k r held sum tags =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ 0) (b := 256 * a + c + c) (fun l => ?_) (by simp [isMessage, isG]; omega)
    beta_reduce
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine calls_dite (fun h2 => (calls_hear h _ h2.2 ..).bind fun y => ?_) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (calls_op _ 0).bind_le (b := c) (fun m => ?_) (by simp)
    cases m with
    | none => trivial
    | some m => exact (calls_emit h ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k v tags =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ 0) (b := 256 * a) (fun l => ?_) (by simp [isMessage, isG])
    beta_reduce
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact calls_dite (fun h1 => (calls_tested h _ _ h1 ..).bind_le (b := 0) (fun _ => .ite (calls_op ..).map trivial) le_rfl) trivial
theorem calls_wired (L : Limits) {A : Attacker F Γ α} {n q : ℕ} (hA : Bounded A n q) (x) :
    (wired L A x).Calls (onPrim o) ((256 * a + 4 * c) * n + b * q) := by
  have := Prog.Calls.serve_sum (o' := onPrim o) (univ : Finset Bool) (fun i => if i then isMessage else isG)
    (fun i => if i then 256 * a + 4 * c else b) (h := wire L x.2.W) (fun y s => by simpa using calls_wire h L _ y s)
    (p := A x) (m := fun i => if i then n else q) (fun i _ => by
      cases i
      · exact (hA.hashes x).of_le fun y => by cases y <;> exact id
      · exact (hA.messages x).of_le fun y => by cases y <;> exact id)
    ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩
  exact Prog.Calls.map (by simpa using this)
end MoulinBlock.EngineWire
