import MoulinUnaided.Proof.EngineWire.WholeHost
/-! # Only a pass leads to a pass -/
noncomputable section
namespace Graupel.Keygen.Program.Passes
open Common Moulin.Engine Classical Function MoulinUnaided.EngineWire
open MoulinUnaided.Joined (serve_calls)
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type}

/-- Calls of the later game are marked by b, and passes by t: among steps, among moves on real messages and in the network. -/
def mark (b : F.Q → Bool) (t : Bool) : Op F ⊕ Prim Γ → Bool | .inl (.base x) => b x | .inl (.pass ..) => t | _ => false
def wire' (b : F.Q → Bool) (t : Bool) : MoulinUnaided.EngineWire.Move F Γ → Bool | .base x => b x | .pass .. => t | _ => false
def netMark (b : F.Q → Bool) (t : Bool) : Moulin.Engine.Move F → Bool | .base x => b x | .pass .. => t | _ => false
variable {b : F.Q → Bool} {t : Bool}
theorem calls_op (x : Op F) {n} (h : (mark (Γ := Γ) b t (.inl x)).toNat ≤ n) : (op x : Code F Γ _).Calls (mark b t) n := ⟨h, fun _ => trivial⟩
theorem calls_prim (x : Prim Γ) {n} (h : (mark (F := F) b t (.inr x)).toNat ≤ n) : (prim x : Code F Γ _).Calls (mark b t) n :=
  ⟨h, fun _ => trivial⟩
theorem calls_tested (i e d x tags) : (tested i e d x tags : Code F Γ _).Calls (mark b t) 0 := by
  unfold tested
  exact Prog.Calls.map (Join.calls_mapM (fun j => by exact calls_prim _ le_rfl) _)
theorem calls_hear (i d r sum tags e) : (hear i d r sum tags e : Code F Γ _).Calls (mark b t) 0 := by
  cases e with
  | none => trivial
  | some e =>
    refine (calls_tested i e d _ _).bind_le (b := 0) (fun ok => .ite (.ite ?_ ?_) trivial) le_rfl
    · refine (calls_prim _ le_rfl).bind_le (b := 0) (fun v => ?_) le_rfl
      cases v with
      | none => trivial
      | some v => exact .ite ((calls_prim _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((calls_prim _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
theorem calls_emit (i) (d : Digest G) (m : Said G) : (emit i d m : Code F Γ _).Calls (mark b t) 0 := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (mark b t) 0) : Prog.Calls (mark b t)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (Join.calls_mapM (fun j => by exact calls_prim _ le_rfl) _) hk le_rfl
  have last {k : List Moulin.Engine.Dealt → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (mark b t) 0) : Prog.Calls (mark b t)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (Join.calls_mapM (fun j => by exact calls_prim _ le_rfl) _) hk le_rfl
  refine .ite ((calls_prim _ le_rfl).map.bind_le (b := 0) (fun x => ?_) le_rfl) ?_
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
set_option maxRecDepth 4000 in
theorem calls_wire (L W₀) (x : Move F Γ) (w : Desk G) : (wire L W₀ x w).Calls (mark b t) (wire' b t x).toNat := by
  cases x with
  | base x => exact (calls_op _ le_rfl).map
  | G x => exact (calls_prim _ le_rfl).map
  | key n i j k => exact (calls_prim _ le_rfl).map
  | start j t =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ le_rfl) (b := 0) (fun l => ?_) le_rfl
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((calls_op _ le_rfl).bind_le (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ le_rfl) (b := 0) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (Join.calls_mapM (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (calls_prim _ le_rfl).map trivial
  | reply k r held sum tags =>
    refine Prog.Calls.bind_le (p := op .look) (a := 0) (calls_op _ le_rfl) (b := 0) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((calls_hear ..).bind_le (b := 0) (fun y => ?_) le_rfl) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (calls_op _ le_rfl).bind_le (b := 0) (fun m => ?_) le_rfl
    cases m with
    | none => trivial
    | some m => exact (calls_emit ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k v tags =>
    refine Prog.Calls.bind_le (p := op .look) (a := 0) (calls_op _ le_rfl) (b := t.toNat) (fun l => ?_) (Nat.zero_add _).le
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((calls_tested ..).bind_le (b := t.toNat) (fun _ => .ite (calls_op _ le_rfl).map trivial) (Nat.zero_add _).le) trivial
theorem calls_move (x : Moulin.Engine.Move F) {n} (h : (netMark b t x).toNat ≤ n) : (move x).Calls (netMark b t) n := ⟨h, fun _ => trivial⟩
set_option maxRecDepth 4000 in
theorem calls_compiling (L : Limits) (S) (x : Op F ⊕ Prim Γ) (z) : (compiling L S x z).Calls (netMark b t) (mark b t x).toNat := by
  rcases x with x | x <;> refine Prog.Calls.map ?_
  · cases x with
    | base x => exact (calls_move _ le_rfl).map
    | look => exact (calls_move _ le_rfl).map
    | pass c v => exact (calls_move _ le_rfl).map
    | start j t W => exact (calls_move .look le_rfl).bind_le (b := 0) (fun _ => (calls_move _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl
    | step c r held v y =>
      refine (calls_move _ le_rfl).bind_le (b := 0) (fun m => (calls_move .look le_rfl).bind_le (b := 0) (fun l => ?_) le_rfl) le_rfl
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
        · exact (calls_move _ le_rfl).bind_le (b := 0) (fun _ => (calls_move .look le_rfl).bind_le (b := 0)
            (fun _ _ _ _ => trivial) le_rfl) le_rfl
        · exact Prog.Calls.sample _ _
      | _ => exact Prog.Calls.sample _ _
/-- The compiler by parts, from any start of the desk. -/
theorem calls_parts (L : Limits) (S W D z) {p : Prog (MoulinUnaided.EngineWire.Move F Γ ⊕ Small Γ) (Asking F Γ) α} {n : ℕ}
    (hp : Law.Calls (Sum.elim (wire' b t) fun _ => false) p n) :
    Law.Calls (netMark b t) (parted (Prod.fst <$> (Prod.fst <$> p.serve (wiring L W) D).serve (compilingParts L S) z)) n := by
  have base {γ : Type} {p : Net F γ} {m} (h : p.Calls (netMark b t) m) :
      (toBase (Γ := Γ) p).Calls (Sum.elim (netMark b t) fun _ => false) m := by
    unfold toBase; exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have tabs {γ : Type} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ) (m) :
      (toTables (R := Moulin.Engine.Move.Reply (F := F)) p).Calls (Sum.elim (netMark b t) fun _ => false) m := by
    unfold toTables
    exact (Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0)).mono (Nat.zero_le _)
  refine Law.calls_map.2 (serve_calls (c := Sum.elim (netMark b t) fun _ => false) (fun y T => ?_) (Law.calls_map.2
    (serve_calls (c := Sum.elim (mark b t) fun _ => false) (fun y z => Prog.Calls.law ?_) (Law.calls_map.2
      (serve_calls (fun y w => Prog.Calls.law ?_) hp _)) _)) _)
  · rcases y with y | y
    exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial]
  · have away (y : Op F ⊕ Prim Γ) := base (calls_compiling (b := b) (t := t) L S y z)
    rcases y with (y | y) | y
    · exact away (.inl y)
    · cases y with
      | toss y =>
        refine Prog.Calls.map ?_
        rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact tabs _ _
        rw [tossingParts]
        split
        · exact (base (calls_move _ le_rfl)).bind_le (b := 0) (fun _ => (base (calls_move .look le_rfl)).bind_le
            (b := 0) (fun _ _ _ => tabs _ _) le_rfl) le_rfl
        · exact tabs _ _
      | _ => exact away (.inr _)
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rcases y with y | y
    · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (calls_wire L W y w)).mono (one_mul _).le
    · exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Program.Passes
