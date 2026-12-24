import Block.Active.Proof.Wire.Join
import Block.Active.Proof.Apart.Calls
import Block.Active.Proof.Orderly
/-! # The guard, the pads and the compiler keep the order of moves -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Join
open MoulinUnaided.EngineWire
open Common Common.Channels MoulinBlock.Engine MoulinBlock.Active Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type} (b : F.Q → Mark) (ok : ℕ → F.W → Prop) {D : Set ℕ}

/-- The marks on real messages, in the channel code and in the network. -/
def wireMark : Move F Γ ⊕ Small Γ → Mark
  | .inl (.base x) => b x | .inl (.reply c ..) => .reply c | .inl (.pass c v _) => if ok c v then .other else .bad | _ => .other
def opMark : Op F ⊕ Prim Γ → Mark
  | .inl (.base x) => b x | .inl (.step c ..) => .reply c | .inl (.pass c v) => if ok c v then .other else .bad | _ => .other
def netOrder : MoulinBlock.Engine.Move F → Mark
  | .base x => b x | .reply c .. => .reply c | .pass c v => if ok c v then .other else .bad | _ => .other
variable {b ok}
theorem zero_of {Q γ : Type} {R : Q → Type} {o : Q → Bool} {x : Bool} {p : Prog Q R γ} (h : p.Calls o x.toNat) (e : x = false) : p.Calls o 0 := by
  subst e; exact h

theorem orderly_guarded (Φ : Wider Γ) {A : Apart.Cutter F Γ α} (hA : ∀ x, Orderly (Sum.elim (wireMark b ok) fun _ => .other) (A x) D) (x) :
    Orderly (wireMark b ok) (Apart.guarded Φ A x) D := by
  refine .map (.serve (κ := Sum.elim (wireMark b ok) fun _ => .other) (fun y w => ?_) (.aside _ (.map (.serve (fun y w => ?_) (hA x) _))) _)
  · refine zero_of ((Apart.calls_guard _ y w).mono (one_mul _).le) ?_
    rcases y with y | y
    exacts [off_same rfl, rfl]
  · rcases y with y | p
    · refine Prog.Calls.map ((Prog.Calls.via (k := 1) (fun z => ?_) (zero_of (Apart.calls_padding Φ
        (o := off (wireMark b ok) (wireMark b ok y)) (fun _ _ _ _ _ _ => rfl) y w.1) (off_same rfl))).mono le_rfl)
      rcases z with z | z
      · exact ⟨(one_mul _).ge, fun _ => trivial⟩
      · exact only_ask (.inr rfl) fun _ => trivial
    · exact only_ask (.inr rfl) fun _ => trivial

section
variable {m : Mark}
theorem only_prim (x : Prim Γ) : (prim x : Code F Γ _).Calls (off (opMark b ok) m) 0 := only_ask (.inr rfl) fun _ => trivial
theorem only_op (x : Op F) (h : opMark (Γ := Γ) b ok (.inl x) = m ∨ opMark (Γ := Γ) b ok (.inl x) = .other) :
    (op x : Code F Γ _).Calls (off (opMark b ok) m) 0 := only_ask h fun _ => trivial
theorem only_tested (i e d x tags) : (tested i e d x tags : Code F Γ _).Calls (off (opMark b ok) m) 0 := by
  unfold tested
  exact Prog.Calls.map (calls_mapM (fun j => by exact only_prim _) _)
theorem only_hear (i d r sum tags e) : (hear i d r sum tags e : Code F Γ _).Calls (off (opMark b ok) m) 0 := by
  cases e with
  | none => trivial
  | some e =>
    refine (only_tested i e d _ _).bind_le (b := 0) (fun _ => .ite (.ite ?_ ?_) trivial) le_rfl
    · refine (only_prim _).bind_le (b := 0) (fun v => ?_) le_rfl
      cases v with
      | none => trivial
      | some v => exact .ite ((only_prim _).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((only_prim _).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
theorem only_emit (i) (d : Digest G) (s : Said G) : (emit i d s : Code F Γ _).Calls (off (opMark b ok) m) 0 := by
  obtain ⟨body, _ | e, dealing⟩ := s
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (off (opMark b ok) m) 0) : Prog.Calls (off (opMark b ok) m)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact only_prim _) _) hk le_rfl
  have last {k : List Dealt → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (off (opMark b ok) m) 0) : Prog.Calls (off (opMark b ok) m)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact only_prim _) _) hk le_rfl
  refine .ite ((only_prim _).map.bind_le (b := 0) (fun x => ?_) le_rfl) ?_
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
end
theorem only_wire (L W₀) (x : Move F Γ) (w : Desk G) : (wire L W₀ x w).Calls (off (opMark b ok) (wireMark b ok (.inl x))) 0 := by
  have look {γ : Type} {m} {f : _ → Code F Γ γ} (h : ∀ l, (f l).Calls (off (opMark b ok) m) 0) : (op .look >>= f).Calls (off (opMark b ok) m) 0 :=
    Prog.Calls.bind_le (p := op .look) (only_op _ (.inr rfl)) h le_rfl
  cases x with
  | base x => exact (only_op _ (.inl rfl)).map
  | G x => exact (only_prim _).map
  | key n i j k => exact (only_prim _).map
  | start j t =>
    refine look fun l => ?_
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((only_op _ (.inr rfl)).bind_le (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine look fun l => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (calls_mapM (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (only_prim _).map trivial
  | reply k r held sum tags =>
    refine look fun l => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((only_hear ..).bind_le (b := 0) (fun y => ?_) le_rfl) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (only_op _ (.inl rfl)).bind_le (b := 0) (fun m => ?_) le_rfl
    cases m with
    | none => trivial
    | some m => exact (only_emit ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k v tags =>
    refine look fun l => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((only_tested ..).bind_le (b := 0) (fun _ => .ite (only_op _ (.inl rfl)).map trivial) le_rfl) trivial
theorem only_move {m} (x : MoulinBlock.Engine.Move F) (h : netOrder b ok x = m ∨ netOrder b ok x = .other) :
    (move x).Calls (off (netOrder b ok) m) 0 := only_ask h fun _ => trivial
theorem only_compiling (L : Limits) (S) (x : Op F ⊕ Prim Γ) (z) : (compiling L S x z).Calls (off (netOrder b ok) (opMark b ok x)) 0 := by
  rcases x with x | x <;> refine Prog.Calls.map ?_
  · cases x with
    | base x => exact (only_move _ (.inl rfl)).map
    | look => exact (only_move _ (.inl rfl)).map
    | pass c v => exact (only_move _ (.inl rfl)).map
    | start j t W => exact (only_move .look (.inr rfl)).bind_le (b := 0) (fun _ => (only_move _ (.inr rfl)).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl
    | step c r held v y =>
      refine (only_move _ (.inl rfl)).bind_le (b := 0) (fun m => (only_move .look (.inr rfl)).bind_le (b := 0) (fun l => ?_) le_rfl) le_rfl
      generalize l[c]? = y
      rcases y with _ | ⟨i, d, e⟩ <;> trivial
  · cases x with
    | tag => exact .ite trivial (Prog.Calls.sample _ _).map
    | test => trivial
    | encrypt => exact .ite trivial (Prog.Calls.sample _ _).map
    | receive => trivial
    | key => trivial
    | toss x =>
      refine Prog.Calls.map ?_
      cases x with
      | reveal s i d =>
        obtain ⟨s, e⟩ := s
        rw [tossing]
        split
        · exact (only_move _ (.inr rfl)).bind_le (b := 0) (fun _ => (only_move .look (.inr rfl)).bind_le (b := 0)
            (fun _ _ _ _ => trivial) le_rfl) le_rfl
        · exact Prog.Calls.sample _ _
      | _ => exact Prog.Calls.sample _ _
theorem orderly_compileParts (L : Limits) {A : Asker F Γ α} (hA : ∀ x, Orderly (wireMark b ok) (A x) D) (x) :
    Orderly (netOrder b ok) (compileParts L A x) D := by
  let κ : MoulinBlock.Engine.Move F ⊕ Parts.Call Γ.tables → Mark := Sum.elim (netOrder b ok) fun _ => .other
  have base {γ : Type} {p : Net F γ} {m} (h : p.Calls (off (netOrder b ok) m) 0) : (toBase (Γ := Γ) p).Calls (off κ m) 0 := by
    unfold toBase; exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono le_rfl
  have tabs {γ : Type} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ) (m) :
      (toTables (R := MoulinBlock.Engine.Move.Reply (F := F)) p).Calls (off κ m) 0 := by
    unfold toTables
    exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact only_ask (.inr rfl) fun _ => trivial) (Prog.Calls.none p 0)).mono le_rfl
  refine .map (.serve (κ := κ) (fun y T => ?_) (.map (.serve (κ := Sum.elim (opMark b ok) fun _ => .other) (fun y z => ?_)
    (.map (.serve (fun y w => ?_) (hA _) _)) _)) _)
  · rcases y with y | y
    exacts [only_ask (.inl rfl) fun _ => trivial, fun _ => trivial]
  · rcases y with (y | y) | y
    · exact base (only_compiling L x.2 (.inl y) z)
    · cases y with
      | toss y =>
        refine Prog.Calls.map ?_
        rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact tabs _ _
        rw [tossingParts]
        split
        · exact (base (only_move _ (.inr rfl))).bind_le (b := 0) (fun _ => (base (only_move .look (.inr rfl))).bind_le
            (b := 0) (fun _ _ _ => tabs _ _) le_rfl) le_rfl
        · exact tabs _ _
      | _ => exact base (only_compiling L x.2 (.inr _) z)
    · exact only_ask (.inr rfl) fun _ => trivial
  · rcases y with y | y
    · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (only_wire L _ y w)).mono le_rfl
    · exact only_ask (.inr rfl) fun _ => trivial
end MoulinBlock.EngineWire.Join
