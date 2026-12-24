import QuantumRewinding.ForwardingChain
import QuantumRewinding.ClassicalProver
/-! The prover of the forwarding chain: one query at each level. -/
open Finset
noncomputable section
namespace QuantumRewinding.Fwd
open Classical Sig
variable {s : Shape} {Nm : Type} [Fintype Nm] (F : Rules s Nm)

/-- What the prover holds: a statement, the first message, and for each list of positions a word. -/
structure Input (s : Shape) where
  x : s.Stmt
  m : s.Str
  enc : (Fin s.t → s.Pos) → s.Word
namespace Rules
variable (I : Input s)
/-- The word holds a body of the leaf that passes Check. -/
def Opens : Prop := ∀ ps, F.opens (I.x, F.hdg I.m, ps) (F.dec (I.enc ps))
abbrev Val (s : Shape) (Nm : Type) [Fintype Nm] := (s.sig Nm Unit).Val
def ty (j : ℕ) : Option Bool := if j = 0 then none else some (decide (j ≠ 1))
def wd (a : ℕ → Val s Nm) : s.Word := I.enc (a 0).2.2.2
def dgt (a : ℕ → Val s Nm) (j : ℕ) : s.Dg := if j = 0 then F.hdg I.m else F.hdg (F.put (wd I a))
/-- The last point of level j over the content R, with the symbol y; the nonce is the level. -/
def top (a : ℕ → Val s Nm) (j : ℕ) (R : (s.sig Nm Unit).Cont) (y : s.K) : (s.sig Nm Unit).Pt :=
  trunc ((ty j, fun _ => .inr (F.hnm R)), 0, fun i => some (if i = 0 then (.inl (F.dgt I a j), 0, cl s.d j)
    else (.inl (F.hdg default), y, cl s.d j))) (rounds (ty j) - 1)
def mkRec (a : ℕ → Val s Nm) (j : ℕ) (R : (s.sig Nm Unit).Cont) : Rec s Nm :=
  (F.top I a j R ((a j).1 ⬝ᵥ wd I a), (((a j).1, (a j).2.2.2), none),
    fun _ => (default, R.elim (fun x => some ((x, default), none, 0, 0)) fun R => (R 0).bind fun ρ => F.next (ty j) ρ (a j).2.2.1))
def ct (a : ℕ → Val s Nm) : ℕ → (s.sig Nm Unit).Cont
  | 0 => .inl I.x
  | j + 1 => .inr fun _ => some (F.mkRec I a j (ct a j))
def rc (a : ℕ → Val s Nm) (j : ℕ) : Rec s Nm := F.mkRec I a j (F.ct I a j)
theorem rounds_ty (j : ℕ) : rounds (ty j) = if j = 0 then 1 else 2 := by unfold ty rounds; split_ifs <;> simp_all
theorem first (a : ℕ → Val s Nm) (j : ℕ) : trunc (F.rc I a j).1 0 = ((ty j, fun _ => .inr (F.hnm (F.ct I a j))), 0,
    fun i => if i = 0 then some (.inl (F.dgt I a j), 0, cl s.d j) else none) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  by_cases c : i = 0 <;> simp [rc, mkRec, top, trunc, c]
theorem dgt_loc {a a' : ℕ → Val s Nm} {j : ℕ} (e : j ≠ 0 → a 0 = a' 0) : F.dgt I a j = F.dgt I a' j := by
  unfold dgt; split_ifs with c
  exacts [rfl, by rw [wd, wd, e c]]
theorem ct_loc {a a' : ℕ → Val s Nm} : ∀ j, (∀ i < j, a i = a' i) → F.ct I a j = F.ct I a' j
  | 0, _ => rfl
  | j + 1, e => by
    simp only [ct, mkRec, top, wd, ct_loc j fun i hi => e i (by omega), e j (by omega), e 0 (by omega),
      F.dgt_loc I (j := j) fun _ => e 0 (by omega)]
/-- Query j asks the first point of level j. -/
def strategy : Strategy (s.sig Nm Unit).Pt (Val s Nm) where
  n := s.d + 1
  v0 := default
  addr j a := trunc (F.rc I a j).1 0
  loc j a a' e := by rw [first, first, F.ct_loc I j e, F.dgt_loc I fun c => e 0 (by omega)]
def path (a : Fin (s.d + 1) → Val s Nm) : Path s Nm :=
  let a' := (F.strategy I).ans a
  ⟨Fin.last _, F.rc I a', F.ct I a', F.slice (ty (s.d + 1)) (wd I a')⟩
variable {F I}
theorem dg0_rc (a : ℕ → Val s Nm) (j : ℕ) : (last (trunc (F.rc I a j).1 0)).1 = .inl (F.dgt I a j) := by
  rw [first]; rfl
theorem last1 (a : ℕ → Val s Nm) {j : ℕ} (c : j ≠ 0) :
    last (trunc (F.rc I a j).1 1) = (.inl (F.hdg default), (a j).1 ⬝ᵥ wd I a, cl s.d j) := by
  simp [rc, mkRec, top, trunc, last, cl, rounds_ty, c]
theorem form_rc (a : ℕ → Val s Nm) (j : ℕ) {T : s.Claim} (e : ((F.rc I a j).2.2 ()).2 = some T) :
    F.form (F.rc I a j) ∧ claim (F.rc I a j) = T ∧ dg0 (F.rc I a j) = F.dgt I a j := by
  have c : claim (F.rc I a j) = T := by rw [claim, e]; rfl
  have g : dg0 (F.rc I a j) = F.dgt I a j := by rw [dg0, dg0_rc]; rfl
  refine ⟨⟨⟨Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)), fun i (hi : i < rounds (ty j)) => ?_⟩, by rw [g, dg0_rc],
    by rw [c, e], fun n => ?_⟩, c, g⟩
  · simp only [rc, mkRec, top, trunc]; split_ifs <;> rfl
  · have : (cl 2 i : ℕ) ≤ rounds (ty j) - 1 := (min_le_left _ _).trans (by omega)
    simp [rc, mkRec, top, trunc, this]
  · rw [last1 a fun z => n (by subst z; rfl)]
/-- The claim of every node is true of the word. -/
theorem claim_rc (a : ℕ → Val s Nm) : ∀ j, ∃ T, ((F.rc I a (j + 1)).2.2 ()).2 = some T ∧
    T.1 = (I.x, F.hdg I.m, (a 0).2.2.2) ∧ (∀ g ∈ T.2.1, F.hdg (F.put (wd I a)) = g) ∧ T.2.2.1 ⬝ᵥ wd I a = T.2.2.2
  | 0 => by
    obtain ⟨f, c, g⟩ := form_rc (F := F) (I := I) a 0 rfl
    refine ⟨_, next_low f rfl (a 1).2.2.1, ?_, by simp, by simp⟩
    rw [c, g]; rfl
  | j + 1 => by
    obtain ⟨T, e, e1, e2, e3⟩ := claim_rc a j
    obtain ⟨f, c, g⟩ := form_rc a (j + 1) e
    refine ⟨_, (congrArg (F.next · (F.rc I a (j + 1)) (a (j + 2)).2.2.1) (show ty (j + 2) = some true by simp [ty])).trans
      (next_high f (by simp [rc, mkRec, top, trunc, ty]) (fun g' u => (e2 g' (c ▸ u)).symm.trans g.symm) _), (congrArg (·.1) c).trans e1, fun g' u => g.symm.trans (Option.some.inj u), ?_⟩
    show ((a (j + 1)).1 + _ • (claim (F.rc I a (j + 1))).2.2.1) ⬝ᵥ _ = sym (F.rc I a (j + 1)) + _ * (claim (F.rc I a (j + 1))).2.2.2
    rw [add_dotProduct, smul_dotProduct, c, e3, sym, last1 a (by omega)]; rfl
/-- The path of the prover is accepted whenever the register holds the oracle's answers and the word opens at the positions of the first answer (or chk is false and d ≠ 0). -/
theorem verify_path (b : (Fin (s.d + 1) → Val s Nm) × ((s.sig Nm Unit).Pt → Val s Nm))
    (o : F.opens (I.x, F.hdg I.m, (b.1 0).2.2.2) (F.dec (I.enc (b.1 0).2.2.2)) ∨ ¬ F.chk ∧ s.d ≠ 0)
    (hb : ∀ i < s.d + 1, (F.strategy I).ans b.1 i = b.2 ((F.strategy I).addr i ((F.strategy I).ans b.1))) :
    (F.core (F.path I)).verify b := by
  set a := (F.strategy I).ans b.1
  refine ⟨⟨fun n => n rfl, fun j _ => ⟨by simp [path, rc, mkRec, top, trunc, ty], _, 0, rfl, rfl, rfl⟩⟩, fun _ _ => rfl,
    fun j (hj : j ≤ s.d) => ?_, ?_, fun j (hj : j ≤ s.d) j' (hj' : j' ≤ s.d) e => ?_⟩
  · have e : (List.map (fun i => b.2 (trunc (F.rc I a j).1 i)) (List.range (rounds (ty j)))).headD default = a j := by
      rw [hb j (by omega), rounds_ty]; split_ifs <;> rfl
    refine ⟨mem_univ _, by cases j <;> simp [path, rc, mkRec, top, trunc, ty, ct], fun i _ => by simp [RoundNodeSpec.ok], ?_, ?_⟩
    · exact congrArg (fun v : Val s Nm => (((v.1, v.2.2.2), none) : s.Nv)) e.symm
    · exact congrArg (fun v : Val s Nm => ((default, (F.ct I a j).elim (fun x => some ((x, default), none, 0, 0))
        fun R => (R 0).bind fun ρ => F.next (ty j) ρ v.2.2.1) : s.Nv)) e.symm
  · suffices k : ∀ n, s.d = n → (F.core (F.path I)).Check (F.rc I a n) (F.slice (ty (n + 1)) (wd I a)) from k _ rfl
    rintro (_ | j) e
    · obtain ⟨f, c, g⟩ := form_rc (F := F) (I := I) a 0 rfl
      refine check_leaf f rfl ?_
      rw [c, g]; exact o.resolve_right fun k => k.2 e
    · obtain ⟨T, e, e1, e2, e3⟩ := claim_rc (F := F) (I := I) a j
      obtain ⟨f, c, g⟩ := form_rc a (j + 1) e
      rw [show ty (j + 1 + 1) = some true by simp [ty]]
      refine check_node f (by simp [rc, mkRec, top, trunc, ty]) g.symm (c ▸ ⟨fun k => ?_, e2, e3⟩) ?_
      · rw [e1]; exact o.resolve_right fun n => n.1 k
      · rw [sym, last1 a (by omega)]; rfl
  · have e : trunc (F.rc I a j).1 0 = trunc (F.rc I a j').1 0 := e
    rw [first, first] at e
    have := congrArg (fun z : (s.sig Nm Unit).Pt => (z.2.2 0).map fun x => x.2.2.1) e
    simpa [cl, hj, hj'] using this
variable (F I) (ev : (Fin (s.d + 1) → Val s Nm) → Prop)
/-- The system that reads the prover's path, and the prover as an adversary. -/
abbrev honest : Data := F.model (F.path I) ev
def prover : (F.honest I ev).Adv :=
  (F.honest I ev).follow (F.strategy I) (F.honest I ev).fA
def proverFlags : Flags (F.prover I ev) 0 (s.d + 1) :=
  (F.honest I ev).followFlags (F.strategy I) (F.honest I ev).fA
variable {F I ev}
theorem prover_answers {b : (F.honest I ev).Bs} (ne : (F.prover I ev).φ b ≠ 0) (i : ℕ) (hi : i < s.d + 1) :
    (F.strategy I).ans b.1 i = b.2 ((F.strategy I).addr i ((F.strategy I).ans b.1)) :=
  (F.honest I ev).follow_answers (F.strategy I) (F.honest I ev).fA ne hi
variable (e : ∀ a, ev a)
include e
theorem accepted (o : F.Opens I ∨ ¬ F.chk ∧ s.d ≠ 0) : (F.honest I ev).accept (F.prover I ev) = 1 :=
  Data.accept_one fun b ne => ⟨verify_path b (o.imp (· _) id) (prover_answers ne), e _⟩
/-- If the word opens the positions in S only, the prover is accepted when the leaf's challenge falls in S. -/
theorem accepted_on (S : Finset (Fin s.t → s.Pos)) (o : ∀ ps ∈ S, F.opens (I.x, F.hdg I.m, ps) (F.dec (I.enc ps))) :
    (S.card : ℝ) / Fintype.card s.Pos ^ s.t ≤ (F.honest I ev).accept (F.prover I ev) := by
  let T : Finset (Val s Nm) := univ ×ˢ univ ×ˢ univ ×ˢ S
  refine le_trans (le_of_eq ?_) (Data.accept_ge (M := F.honest I ev) ((F.strategy I).addr 0 fun _ => default) T fun b ne c => ⟨verify_path b (.inl (o _ ?_)) (prover_answers ne), e _⟩)
  · have : (Fintype.card s.K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Fintype.card_congr (show (F.honest I ev).Val ≃ Val s Nm from Equiv.refl _)]
    show _ = (T.card : ℝ) / _
    simp only [T, card_product, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast; field_simp
  · have a : b.1 0 = b.2 _ := (prover_answers ne 0 s.d.succ_pos).trans
      (congrArg b.2 ((F.strategy I).loc 0 _ (fun _ => default) fun _ h => absurd h (Nat.not_lt_zero _)))
    rw [a]; exact (mem_product.1 (mem_product.1 (mem_product.1 c).2).2).2
end Rules
end QuantumRewinding.Fwd
