import Graupel.Keygen.Links.Proof.CommitteesOwn
/-! # The calls of both games of all rounds, by the kind of move -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Finset Function Common Common.Threshold Whole MoulinUnaided MoulinUnaided.EngineWire
open Program (rest rules wireMark)
open Graupel.Proof.Whole (costs_map costs_then costs_ite costs_serve)

section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {w w' : Q → ℕ} {p : Prog Q R α} {a b : ℕ}
  {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
theorem paths_of_calls {c : Q → Bool} (u : p.Calls c a) (k) : EngineWire.Costs (fun x => k * (c x).toNat) p (k * a) := by
  induction p generalizing a with
  | ret => trivial
  | draw l f ih => exact fun b => ih b (u b)
  | ask x f ih => exact ⟨Nat.mul_le_mul_left _ u.1, fun r => (ih r (u.2 r)).mono (Nat.mul_sub ..).le⟩
theorem paths_add (u : EngineWire.Costs w p a) (v : EngineWire.Costs w' p b) : EngineWire.Costs (fun x => w x + w' x) p (a + b) := by
  induction p generalizing a b with
  | ret => trivial
  | draw l f ih => exact fun b => ih b (u b) (v b)
  | ask x f ih => exact ⟨add_le_add u.1 v.1, fun r => (ih r (u.2 r) (v.2 r)).mono (by have := u.1; have := v.1; dsimp only; omega)⟩
theorem paths_le (u : EngineWire.Costs w p a) (l : ∀ x, w' x ≤ w x) : EngineWire.Costs w' p a := by
  induction p generalizing a with
  | ret => trivial
  | draw l f ih => exact fun b => ih b (u b)
  | ask x f ih => exact ⟨(l x).trans u.1, fun r => (ih r (u.2 r)).mono (Nat.sub_le_sub_left (l x) _)⟩
theorem paths_serve {c : Q' → ℕ} (hh : ∀ x s, EngineWire.Costs c (h x s) (w x)) (u : EngineWire.Costs w p a) (s) :
    EngineWire.Costs c (p.serve h s) a := by
  induction p generalizing a s with
  | ret => trivial
  | draw l f ih => exact fun b => ih b (u b) s
  | ask x f ih => exact (hh x s).bind (fun r => ih r.1 (u.2 r.1) r.2) (by have := u.1; omega)
theorem paths_via {c : Q' → ℕ} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, EngineWire.Costs c (g x) (w x)) (u : EngineWire.Costs w p a) :
    EngineWire.Costs c (p.via g) a := by
  induction p generalizing a with
  | ret => trivial
  | draw l f ih => exact fun b => ih b (u b)
  | ask x f ih => exact (hg x).bind (fun r => ih r (u.2 r)) (by have := u.1; omega)
theorem paths_calls {o : Q' → Bool} {I : σ → Prop} (hh : ∀ x s, I s → (h x s).Calls o (w x) ∧ Leaves (fun r => I r.2) (h x s))
    (u : EngineWire.Costs w p a) {s} (i : I s) : (p.serve h s).Calls o a := by
  induction p generalizing a s with
  | ret => trivial
  | draw l f ih => exact fun b => ih b (u b) i
  | ask x f ih =>
    exact (WireKeys.calls_then (hh x s i).1 (hh x s i).2 fun r j => ih r.1 (u.2 r.1) j).mono (by have := u.1; omega)
end
/-- A message makes n marked calls at most, and a call of an oracle or of G makes a, if the weights cover the mark. -/
theorem calls_move {Λ : Tools} {T N C loads} {E : Evaluator} {F : Primitives E} {a b d e k n o} (h : ∀ z, (o z).toNat ≤ reads a b d e z)
    (f : (paid a b d e).Fits k n) (l : 8960 * a ≤ n) (x s) :
    ((wire Λ T N C loads F).answer x s).Calls o (if Links.isMessage (.inl x) then n else a) := by
  refine (full_answer x s).calls (Graupel.Proof.Whole.Costs.calls (costs_map (costs_serve weighs_below ?_ _)) h)
  rcases x with x | z | x | ⟨i, o⟩
  · refine costs_ite (fun _ => costs_then (weighs_oracles (fun _ => le_rfl) (weighs_move a x _)) ?_) trivial
    cases x <;> first | exact le_rfl | exact l
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_ite (fun _ => trivial) (costs_map (((paid a b d e).rated ..).step f o))

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {L : Limits} {n : ℕ} {X : Type} {RX : X → Type} {a p l k : ℕ} {e : X → ℕ} {A : Player J loads F Q RX}
/-- The weights a for a call of an oracle or of G in the later rounds, p for another move there, l for a message in rounds 0 to 22, and
e for further calls. -/
def charge (a p l : ℕ) (e : X → ℕ) : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X → ℕ
  | .inl (.inl (.base (.inl (.pub _)))) => a
  | .inl (.inl (.base (.inl (.within _ x)))) => if Links.isMessage (.inl x) then p else a
  | .inl y => l * (Sum.elim EngineWire.isMessage (fun _ => false) y).toNat
  | .inr z => e z
theorem charged {qH q₂ M m y} (h₁ : (A y).Calls (Sum.elim (wireMark (among' isOracle ∘ .inl) false) fun _ => false) qH)
    (h₂ : (A y).Calls (Sum.elim (wireMark (among' isHash ∘ .inl) false) fun _ => false) q₂)
    (h₃ : (A y).Calls (Sum.elim (wireMark (among' Links.isMessage ∘ .inl) true) fun _ => false) M)
    (h₄ : (A y).Calls (Sum.elim (Sum.elim EngineWire.isMessage fun _ => false) fun _ => false) m) (a p l) :
    EngineWire.Costs (charge a p l fun _ => 0) (A y) (a * qH + a * q₂ + p * M + l * m) := by
  refine paths_le (paths_add (paths_add (paths_add (paths_of_calls h₁ a) (paths_of_calls h₂ a)) (paths_of_calls h₃ p)) (paths_of_calls h₄ l)) ?_
  rintro ((x | x) | x)
  · cases x with
    | base x =>
      rcases x with (((z | z) | z) | _ | ⟨s, x⟩) | x
      · exact show a ≤ a * 1 + _ + _ + _ by omega
      · exact show a ≤ a * 1 + _ + _ + _ by omega
      · exact show a ≤ _ + a * 1 + _ + _ by omega
      · exact Nat.zero_le _
      · show ite _ _ _ ≤ a * (isOracle (.inl x)).toNat + a * (isHash (.inl x)).toNat + p * (Links.isMessage (.inl x)).toNat + _
        unfold Links.isMessage
        cases isOracle (.inl x) <;> cases isHash (.inl x) <;> simp [add_assoc]
      · exact Nat.zero_le _
    | _ => exact Nat.le_add_left ..
  · exact Nat.zero_le _
  · exact Nat.zero_le _
theorem charged_further {c : X → Bool} {y} (h : (A y).Calls (Sum.elim (fun _ => false) c) k) :
    EngineWire.Costs (charge 0 0 0 fun z => (c z).toNat) (A y) k :=
  (paths_le (paths_of_calls h 1) fun x => by unfold charge; split <;> simp).mono (one_mul k).le
theorem charged_kept {y} (h : EngineWire.Costs (charge a p l e) (A y) k) : EngineWire.Costs (charge a p l e) (kept A y) k := by
  refine kept_eq A y ▸ (paths_serve (fun x w => ?_) h _).map
  rcases x with x | z
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine paths_via (w := fun x => charge a p l e (.inl x)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) ?_
  unfold keeping
  repeat' first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | split
variable {o : (Own.Later J loads F Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R) → Bool}
/-- A move makes no more marked calls than its weight, if this holds for the public oracles, the later rounds, the streams of the engine
and further calls. -/
structure Charges (o : (Own.Later J loads F Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R) → Bool) (a p l : ℕ) (e : X → ℕ) : Prop where
  pub : ∀ z, (o (.inl (.inl z))).toNat ≤ a
  late : ∀ x u, ((wire J.late T N C loads F).answer x u).Calls (fun z => o (.inl z)) (if Links.isMessage (.inl x) then p else a)
  lines : ∀ ρ L s y w, (Named.lines (F := J.face loads F Q) J.wider ρ L s y w).Calls
    (Sum.elim (fun _ => false) fun r => o (.inr (.inr r))) (l * (Sum.elim EngineWire.isMessage (fun _ => false) y).toNat)
  further : ∀ z, (o (.inr (.inl z))).toNat ≤ e z
  tags : (∀ i x, o (.inr (.inr (i, .inl x))) = false) ∨ 256 ≤ l
theorem Charges.host (h : Charges o a p l e) (s y t) :
    (Named.host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) y t).Calls o (charge a p l e y) := by
  have other (y hy) := calls_other (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) (y := y)
    (fun _ _ _ => both_ways (P := (Prog.Calls _ · 0)) (fun _ => .map (.map (.ite trivial trivial))) trivial) hy t (h.lines ..)
  rcases y with (y | y) | z
  · cases y with
    | base x =>
      rw [host_base]; split_ifs with u
      swap; · trivial
      refine .map ((Prog.Calls.via (k := 1) (o := fun z => o (.inl z)) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le)
      rcases x with (z | _ | ⟨a, x⟩) | x
      · exact ⟨h.pub z, fun _ => trivial⟩
      · trivial
      · refine .map ?_
        dsimp only; split; exacts [.ite (h.late ..).map trivial, trivial]
      · exact nomatch u
    | _ => exact other _ nofun
  · exact other _ nofun
  · exact ⟨h.further z, fun _ => trivial⟩
attribute [local irreducible] Named.host Program.held Program.unlisted constants
theorem Charges.own (h : Charges o a p l e) (s y) (t : Own.State J loads F Q) (i : Fit t.1.1.2.2.1.runs) :
    (Own.host (RX := RX) J loads F Q L n s y t).Calls o (charge a p l e y) := by
  have base (x u) := h.host (RX := RX) (L := L) (n := n) s x u
  unfold Own.host; split
  · rename_i w k p
    have tag {c} (l : ∀ i x, (o (.inr (.inr (i, .inl x)))).toNat ≤ c) (k i j d) : (Own.expected (RX := RX) J loads F Q k i j d).Calls o c :=
      .ite trivial ⟨l .., fun _ => trivial⟩
    split
    swap; · trivial
    split
    swap; · trivial
    rename_i a ha _ _ _ hk
    refine both_ways (P := (Prog.Calls o · _)) (fun u => ?_) trivial
    rcases h.tags with v | v
    · exact (WireKeys.calls_mapM (fun _ => (tag (c := 0) (by simp [v]) ..).map) _).bind_le (b := 0) (fun _ => trivial) (by simp)
    · refine (WireKeys.calls_mapM (fun _ => (tag (fun _ _ => Bool.toNat_le _) ..).map) _).bind_le (b := 0) (fun _ => trivial)
        (le_trans ?_ (v.trans (mul_one l).ge))
      have := i a (List.mem_of_getElem? ha) (Option.isSome_of_isSome_bind (Option.isSome_of_eq_some hk))
      rw [u.2.1] at this
      rw [length_sort, mul_one]; exact card_erase_le.trans this
  · trivial
  · split; exacts [(base ..).map, trivial]
  · exact (base ..).map
attribute [local irreducible] Program.Fixed.start in
theorem Charges.opened (h : Charges o a p l e) (hA : ∀ y, EngineWire.Costs (charge a p l e) (A y) k) :
    (Cut.opened J.wider (rules T N C R n) L (Own.Later J loads F Q) (kept A)).Calls o (k + Q * (a * 4)) :=
  opened_eq (kept A) ▸ (Apart.constants_free _).bind_le (fun s => WireKeys.calls_then ((charged_kept (hA _)).serve (h.host s) _)
    (Hop.leaves_serve _ (Inv := fun t : _ × (Own.Later J loads F Q).σ => t.2.1.2.length ≤ Q) (leaves_host _ _ _ _ _ few_sessions) _ _ (Nat.zero_le _))
    fun _ i => (calls_closing h.pub ..).map.mono (Nat.mul_le_mul_right _ i)) (Nat.zero_add _).le
theorem Charges.game (h : Charges o a p l e) (hA : ∀ y, EngineWire.Costs (charge a p l e) (A y) k) : (ownGame L n A).Calls o (k + Q * (a * 4)) :=
  have start (s) : Fit (Program.Fixed.start (Γ := J.engine) L s).2.2.1.runs ∧ [].length ≤ Q := ⟨nofun, Nat.zero_le _⟩
  (Apart.constants_free _).bind_le (fun s => WireKeys.calls_then
    (paths_calls (fun x t i => ⟨h.own s x t i.1, leaves_own s x t i⟩) (hA _) (start s))
    (Hop.leaves_serve _ (leaves_own s) _ _ (start s)) fun _ i => (calls_closing h.pub ..).map.mono (Nat.mul_le_mul_right _ i.2)) (Nat.zero_add _).le
end Graupel.Keygen.Links.Counts
