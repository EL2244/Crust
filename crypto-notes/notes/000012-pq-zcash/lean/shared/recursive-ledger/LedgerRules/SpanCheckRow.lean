import LedgerRules.SpanRowTable
import LedgerRules.RowGate
/-! checkRow joins the ends: the node runs checkRow at the record of its height, then the row's gate on closing strings. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
variable {I : Inst} {P : Par} {Hs : Hist} {ch : List (Blk W4 × List (Mt W4))}
/-- Ck reads (statement, slot) of seals and tops, Cy reads (pack, slot) of recursive seals -/
def nodeX (o : LedgerRules.Ops W4) (Hs : Hist) (B : Branch W4) (L : Lim) (Lb : LaneB W4) (Ck : Ask → Bool) (Cy : Pack W4 × LedgerRules.Bytes → Bool) (s : St W4 (Hs.S W4) × Lb.S) (hd : (W4 × W4) × W4) (lb x : LedgerRules.Bytes) :=
  (checkRow Hs B o L Lb (fun _ _ _ => true) s hd lb x).toOption.filter fun r => (askedTop o B.par s.1 r.2.1 x).all Ck && (r.2.1.zip (evs B.par x)).all Cy
theorem nodeX_ok {o B L Lb Ck Cy s hd lb x r} (c : B.cc = false) : nodeX o Hs B L Lb Ck Cy s hd lb x = some r ↔
    nodeTop o B.par Hs L Lb Ck s hd lb x = .ok r ∧ B.takes r.2.1 = true ∧ ∀ q ∈ r.2.1.zip (evs B.par x), Cy q = true := by
  have e : ∀ {ε α} {x : Except ε α} {y}, x.toOption = some y ↔ x = .ok y := fun {_ _ x _} => by cases x <;> simp [Except.toOption]
  have p : B.port o (fun _ _ _ => true) x = fun _ _ => true := by rw [Branch.port, c]; rfl
  rw [nodeX, Option.filter_eq_some_iff, e, checkRow_ok, p, Bool.and_eq_true, all_eq_true, all_eq_true]
  exact ⟨fun ⟨⟨a, c⟩, d, e⟩ => have ⟨a, b⟩ := (withLane_ok ..).1 a; ⟨(withLane_ok ..).2 ⟨checkTop_ok.2 ⟨a, d⟩, b⟩, c, e⟩,
    fun ⟨a, c, e⟩ => have ⟨a, b⟩ := (withLane_ok ..).1 a; have ⟨a, d⟩ := checkTop_ok.1 a; ⟨⟨(withLane_ok ..).2 ⟨a, b⟩, c⟩, d, e⟩⟩
variable (I P Hs) in
/-- Br t = the record of the block on a chain of length t; A as in AccS; Q = all stamps with their heights -/
inductive AccX (sch : Sched) (Br : ℕ → Branch W4) (L : ℕ → Lim) (Lb : LaneB W4) (Ck : ℕ → Ask → Bool) (Cy : ℕ → Pack W4 × LedgerRules.Bytes → Bool) :
    List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → List (ℕ × Ask) → List (ℕ × Pack W4 × LedgerRules.Bytes) → Prop
  | nil : AccX sch Br L Lb Ck Cy [] [] (genesis I.o P Hs, Lb.init) [] []
  | cons {ls ch s A Q hd lb x b s'} : AccX sch Br L Lb Ck Cy ls ch s A Q → nodeX I.o (Hs.re (sch s.1.n).2) (Br s.1.n) (L s.1.n) Lb (Ck s.1.n) (Cy s.1.n) s hd lb x = some (s', b) →
      AccX sch Br L Lb Ck Cy (lb :: ls) (b :: ch) s' ((askedTop I.o (Br s.1.n).par s.1 b.1 x).map (s.1.n, ·) ++ A) ((b.1.zip (evs (Br s.1.n).par x)).map (s.1.n, ·) ++ Q)
variable {F : Fam I.o P Hs} {Br : ℕ → Branch W4} (br : ∀ t, (Br t).par = F.at' t ∧ (Br t).cc = false)
include br
theorem AccX.split {L Lb Ck Cy ls s A Q} (h : AccX I P Hs F.sch Br L Lb Ck Cy ls ch s A Q) : AccS I P Hs F.sch L Lb Ck ls ch s A ∧
    (∀ q ∈ Q, Cy q.1 q.2 = true ∧ ∃ l r, l :: r <:+ ch ∧ q.1 = r.length ∧ q.2.1 ∈ l.1) ∧ ∀ l r, l :: r <:+ ch → (Br r.length).takes l.1 = true ∧ ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ Q := by
  induction h with
  | nil => exact ⟨.nil, nofun, fun _ _ u => nomatch eq_nil_of_suffix_nil u⟩
  | @cons _ ch s _ _ hd lb x b s' _ a ih =>
    obtain ⟨a, t, c⟩ := (nodeX_ok (br _).2).1 a; have n := ih.1.node.2.1.n
    refine ⟨by rw [(br _).1] at a ⊢; exact .cons ih.1 a, forall_mem_append.2 ⟨forall_mem_map.2 fun q m => ⟨c q m, b, ch, suffix_refl _, n, (of_mem_zip m).1⟩, fun q m => (ih.2.1 q m).imp_right fun ⟨l, r, u, v⟩ => ⟨l, r, u.trans (suffix_cons ..), v⟩⟩,
      fun l r u => (suffix_cons_iff.1 u).elim (fun e => ?_) fun u => (ih.2.2 l r u).imp_right fun z p m => (z p m).imp fun _ => mem_append_right _⟩
    cases e; refine ⟨n ▸ t, fun p m => ?_⟩
    obtain ⟨e, v, -⟩ := (check_evs ((checkBlock_ok ..).1 (checkTop_ok.1 ((withLane_ok ..).1 a).1).1).1).2 p m
    exact ⟨e, mem_append_left _ (n ▸ mem_map_of_mem v)⟩
/-- and back: a chain of AccS within the rows' counts is a chain of this node -/
theorem AccS.toX {L Lb Ck ls s A} (h : AccS I P Hs F.sch L Lb Ck ls ch s A) (k : ∀ l r, l :: r <:+ ch → (Br r.length).takes l.1 = true) : ∃ Q, AccX I P Hs F.sch Br L Lb Ck (fun _ _ => true) ls ch s A Q := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons z a ih =>
    obtain ⟨_, w⟩ := ih fun l r u => k l r (u.trans (suffix_cons ..))
    have := AccX.cons w ((nodeX_ok (br _).2).2 ⟨by rw [(br _).1]; exact a, z.node.2.1.n ▸ k _ _ (suffix_refl _), fun _ _ => rfl⟩)
    rw [(br _).1] at this; exact ⟨_, this⟩
omit br
namespace Cfg
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {ex : TowerProofs.Rows.D → Ex} {m : PS W4} {cap : ℕ}
theorem br_rows (k : tabOk b l = true) (e : ∀ t, (brAt b l ex t).cc = false) (t) : (brAt b l ex t).par = (fam (tab_el k) QuadByteHash.p12).at' t ∧ (brAt b l ex t).cc = false := ⟨(next_el (tab_el k) t).2.2.1.symm, e t⟩
/-- under rowsOk with au ≠ e, recSig, the node under checkRow over the rows' records brAt accepts only AccS chains, those of span_all, span_mixS, span_device (any Ck; there Ck = gateTop on the row's closer) -/
theorem chk_rows {au cbLn body} (o : rowsOk b l ex m cap au cbLn body = true) (e : au ≠ .e ∧ au ≠ .recSig) {L Lb Ck Cy ls ch s A Q} : let h := tab_el (rows_tab o).1; let cs := cfg b l
    AccX (I0 h) (cs 0).P (H0 cs) (schC cs) (brAt b l ex) L Lb Ck Cy ls ch s A Q → AccS (I0 h) (cs 0).P (H0 cs) (schC cs) L Lb Ck ls ch s A :=
  fun a => (AccX.split (I := I0 (tab_el (rows_tab o).1)) (F := fam (tab_el (rows_tab o).1) QuadByteHash.p12) (br_rows (rows_tab o).1 fun t => by
    obtain ⟨-, -, z, y, -⟩ := rows_at o t; simp only [Branch.ok, Bool.and_eq_true, y] at z; simpa [e] using z.1.1.2) a).1
#print axioms chk_rows
#print axioms AccS.toX
end Cfg
end CompiledCircuits
