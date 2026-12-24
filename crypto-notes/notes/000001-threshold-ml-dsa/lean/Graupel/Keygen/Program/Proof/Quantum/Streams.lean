import Graupel.Keygen.Program.Proof.Quantum.Relays
import MoulinUnaided.Proof.EngineWire.RealCalls
/-! # How many streams the network reads for one move -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program.QuantumWire
open Classical Finset Common MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face Rules Crs Dealt)
variable {G : Setup} {F : Face G} {Γ : Suite G}

theorem serve_pair {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {a : Q' → Bool} (c c' : Q → Bool) {k k' m m' : ℕ}
    {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, (g x s).Calls a (k * (c x).toNat + k' * (c' x).toNat)) {p : Prog Q R α}
    (u : p.Calls c m) (u' : p.Calls c' m') (s) : (p.serve g s).Calls a (k * m + k' * m') := by
  induction p generalizing m m' s with
  | ret b => trivial
  | draw q f ih => exact fun b => ih b (u b) (u' b) s
  | ask x f ih =>
    refine (hg x s).bind_le (fun r => ih r.1 (u.2 r.1) (u'.2 r.1) r.2) ?_
    rw [add_add_add_comm, ← mul_add, ← mul_add, Nat.add_sub_cancel' u.1, Nat.add_sub_cancel' u'.1]
theorem calls_sorted {Q β : Type} {R : Q → Type} {o : Q → Bool} {f : Moulin.Engine.Party G → Prog Q R β} {a : ℕ}
    (hf : ∀ x, (f x).Calls o a) (s : Finset (Moulin.Engine.Party G)) : ((s.sort (· ≤ ·)).mapM f).Calls o (G.n * a) :=
  (calls_mapM hf _).mono (Nat.mul_le_mul_right _ (by rw [length_sort]; exact (card_le_univ s).trans_eq (Fintype.card_fin _)))
/-- The primitives that read one stream, and the one that reads a stream for each sender. -/
def single : Prim Γ → Bool | .tag .. | .test .. | .encrypt .. => true | _ => false
def many : Prim Γ → Bool | .receive .. => true | _ => false
section
variable {o : Prim Γ → Bool} {a b : ℕ} (h : ∀ x, (o x).toNat ≤ a * (single x).toNat + b * (many x).toNat)
include h
theorem lines_prim (x : Prim Γ) {m} (hm : a * (single x).toNat + b * (many x).toNat = m := by simp [single, many]) :
    (prim (F := F) x).Calls (onPrim o) m := ⟨hm ▸ h x, fun _ => trivial⟩
theorem lines_tested (i e d x tags) : (MoulinUnaided.EngineWire.tested (F := F) (Γ := Γ) i e d x tags).Calls (onPrim o) (G.n * a) := by
  unfold MoulinUnaided.EngineWire.tested
  exact Prog.Calls.map (calls_sorted (fun j => by exact lines_prim h _) _)
theorem lines_hear (i d r sum tags e) : (hear (F := F) (Γ := Γ) i d r sum tags e).Calls (onPrim o) (G.n * a + b) := by
  cases e with
  | none => trivial
  | some e =>
    refine (lines_tested h i e d _ _).bind fun ok => .ite (.ite ?_ ?_) trivial
    · refine (lines_prim h _ (m := 0)).bind_le (b := b) (fun v => ?_) (Nat.zero_add _).le
      cases v with
      | none => trivial
      | some v => exact .ite ((lines_prim h _ (m := b)).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((lines_prim h _ (m := b)).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
theorem lines_emit (i) (d : Moulin.Engine.Digest G) (m : Said G) : (emit (F := F) (Γ := Γ) i d m).Calls (onPrim o) (G.n * a + G.n * a) := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → MoulinUnaided.EngineWire.Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (onPrim o) (G.n * a)) :
      Prog.Calls (onPrim o) ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) (G.n * a + G.n * a) :=
    Prog.Calls.bind (calls_sorted (fun j => by exact lines_prim h _) _) hk
  have last {k : List Dealt → MoulinUnaided.EngineWire.Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (onPrim o) 0) : Prog.Calls (onPrim o)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) (G.n * a) :=
    Prog.Calls.bind_le (calls_sorted (fun j => by exact lines_prim h _) _) hk le_rfl
  refine .ite ((lines_prim h _ (m := 0)).map.bind_le (fun x => ?_) (Nat.zero_add _).le) ?_
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
theorem lines_wire (L : Limits) (W₀) (x : Move F Γ) (w : Desk G) :
    (wire L W₀ x w).Calls (onPrim o) ((3 * G.n * a + b) * (wireMark (fun _ => false) true (.inl x)).toNat) := by
  cases x with
  | base x => exact (calls_op ..).map
  | G x => exact (lines_prim h _ (m := 0)).map
  | key n i j k => exact (lines_prim h _ (m := 0)).map
  | start j t =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ 0) (b := 0) (fun l => ?_) (Nat.zero_le _)
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((calls_op ..).bind_le (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ 0) (b := 0) (fun l => ?_) (Nat.zero_le _)
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (calls_mapM (a := 0) (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (lines_prim h _ (m := 0)).map trivial
  | reply k r held sum tags =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ 0) (b := G.n * a + b + (G.n * a + G.n * a)) (fun l => ?_)
      (by simp [wireMark]; ring_nf; rfl)
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((lines_hear h ..).bind fun y => ?_) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (calls_op _ 0).bind_le (fun m => ?_) (Nat.zero_add _).le
    cases m with
    | none => trivial
    | some m => exact (lines_emit h ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k v tags =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ 0) (b := G.n * a) (fun l => ?_) (by simp [wireMark]; nlinarith)
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((lines_tested h ..).bind_le (b := 0) (fun _ => .ite (calls_op ..).map trivial) le_rfl) trivial
theorem lines_wiring (L : Limits) (W) (x : Move F Γ ⊕ Small Γ) (w) :
    (wiring L W x w).Calls (onBelow (onPrim o)) ((3 * G.n * a + b) * (wireMark (fun _ => false) true x).toNat) := by
  rcases x with x | x
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (lines_wire h L W x w)).mono (one_mul _).le
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
end
theorem calls_stream (k : Named Γ) (i j x) : (stream k i j x).Calls (fun _ => true) 1 := .ite trivial ⟨le_rfl, fun _ => trivial⟩
theorem calls_primitives (x : Prim Γ) (z) :
    (MoulinUnaided.EngineWire.primitives x z).Calls (fun _ => true) (1 * (single x).toNat + G.n * (many x).toNat) := by
  cases x with
  | receive => exact Prog.Calls.map ((calls_sorted (fun j => (calls_stream ..).map) _).mono (by simp [single, many]))
  | toss => exact (Prog.Calls.sample _ _).map
  | key => trivial
  | _ => exact (calls_stream ..).map
variable (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G)
theorem streams_ground (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z) : (ground ρ s x z).Calls Sum.isRight
    (1 * (onBelow (onPrim single) x).toNat + G.n * (onBelow (onPrim many) x).toNat) := by
  rcases x with (x | x) | x
  · exact Prog.Calls.map ((Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0)).mono (Nat.zero_le _))
  · have away : ((MoulinUnaided.EngineWire.primitives x z.2.1).via fun y =>
        (.ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 : Lines F Γ _)).Calls Sum.isRight
        (1 * (single x).toNat + G.n * (many x).toNat) :=
      (Prog.Calls.via (k := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (calls_primitives x _)).mono (one_mul _).le
    cases x with
    | toss x => exact Prog.Calls.map ((Prog.Calls.serve (k := 0) (fun _ _ => by exact fun _ => trivial) (Prog.Calls.none _ 0) _).mono (Nat.zero_le _))
    | _ => exact away.map
  · exact fun _ => trivial
theorem pads_padding (x : Move F Γ ⊕ Small Γ) (b) :
    (paddingParts Φ x b).Calls Sum.isRight (G.n * (wireMark (fun _ => false) true x).toNat) := by
  have ps (x : Move F Γ) (m) : (pass x).Calls Sum.isRight m := ⟨Nat.zero_le _, fun _ => trivial⟩
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine (Prog.Calls.via (k := 1) (o := Sum.isRight) (fun z => by rcases z with z | z <;> exact ⟨le_rfl, fun _ => trivial⟩) ?_).mono (one_mul _).le
  cases x with
  | reply c r held sum tags =>
    simp only [padding]
    split
    · refine .ite (Prog.Calls.bind_le (a := G.n * 1) ?_ (fun z => (ps _ 0).map) le_rfl) (ps _ _).map
      refine Prog.Calls.map (calls_sorted (fun j => Prog.Calls.map ?_) _)
      split_ifs
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · exact (ps _ _).map
  | _ => exact (ps _ _).map
/-- A reply or a pass reads at most five streams for each party, and another move reads none. -/
theorem streams_lines (x : Move F Γ ⊕ Small Γ) (w) :
    (lines Φ ρ L s x w).Calls Sum.isRight (5 * G.n * (wireMark (fun _ => false) true x).toNat) := by
  refine Prog.Calls.map ((serve_pair (k := 4 * G.n) (k' := 1) _ Sum.isRight (fun y z => ?_)
    (calls_paddingParts Φ (o := wireMark (fun _ => false) true) (fun _ _ _ _ _ _ => rfl) x _) (pads_padding Φ x _) _).mono (by ring_nf; rfl))
  rcases y with y | y
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  exact Prog.Calls.map ((serve_pair _ _ (streams_ground ρ s) (lines_wiring (a := 1) (b := 0) (fun _ => by simp) L _ y _)
    (lines_wiring (a := 0) (b := 1) (fun _ => by simp) L _ y _) _).mono (by simp; ring_nf; rfl))
end Graupel.Keygen.Program.QuantumWire
