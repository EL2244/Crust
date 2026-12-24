import LedgerRules.SpanNodeSchedule
/-! Signatures by height: a spend is authorised under the verifier of its own block's row. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
section
variable {o : LedgerRules.Ops W4} {P : Par} {Hs : Hist} {F : Fam o P Hs} {ch : List (Blk W4 × List (Mt W4))} {D D2 : List (Call W4)} {S : ℕ → W4 × W4 → Prop}
variable (o P ch) in
/-- a block holds a body with txid m, and Q holds of the length of the chain below it -/
def AtTx (m : W4) (Q : ℕ → Prop) : Prop := ∃ l r, l :: r <:+ ch ∧ (∃ y ∈ l.1.flatten, y.1.m o P = m) ∧ Q r.length
variable (o P ch D S) in
def SgT (x : W4 × W4) : Prop := ∃ m lo hi, (DomainTagNumber.msg, [m, (val o).n2 lo hi]) ∈ D ∧ x.2 = msgOf (val o) P m lo hi ∧ AtTx o P ch m (S · x)
theorem wit_imp {A B} (i : ∀ x, A x → B x) (w : WitClean F A ch D D2) : WitClean F B ch D D2 := w.imp fun _ ⟨c, Z, e, H, L⟩ =>
  ⟨c, Z, e, { H with body := fun z m => ⟨{ (H.body z m).1 with s := fun k l => ((H.body z m).1.s k l).imp_right (.imp_right (i _)) }, (H.body z m).2⟩ }, L⟩
theorem wit_theft {J x Lg} (w : WitS F (SgT o P ch D S) D ch) (hn : x.2.pk = x.1.pk o P ∧ x.calls (F.N 0).sc J ⊆ D) (lg : ∀ p ∈ Lg, Ran o P D p) (l : x.2.cm o ∈ leafs o ch)
    {b} (mb : b ∈ bodies (ch.map (·.1))) {g} (mg : g ∈ b.pairs) (e : x.hit o P Hs J g = true) : LedgerRules.Safe.Signed o P (fun y => AtTx o P ch (b.m o P) (S · y)) Lg x x.2.v b := by
  obtain ⟨c, Z, eb, H, _⟩ := w
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
  obtain ⟨h, an⟩ := H.body z mz
  obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) mg
  obtain ⟨s, _, n⟩ := Fam.hit c h hn.1 hn.2 ma e
  obtain ⟨_, _, u, mu, _, _, v, f, _⟩ := H.birth c h an s
  obtain ⟨_, a1, a2⟩ := mem_flatten.1 l
  obtain ⟨_, u', mu', _, f', v', _⟩ := H.leaf_made c (fun _ t => hn.2 (mem_append_left _ (mem_append_left _ t))) a1 a2
  cases H.psi c mu mu' (f.trans ((congrArg Note.psi n :).trans f'.symm))
  have h' : F.B (fun y => AtTx o P ch (z.b.m o P) (S · y)) D z := { h with
    s := fun k l => by
      obtain ⟨a, b, m, lo, hi, p, q, r⟩ := h.s k l
      refine ⟨a, b, ?_⟩
      simp only [SWit.msg, msgOf, LedgerRules.ChainCircuits.u, c.ok.on, (F.ok z.t).on] at q
      have := (c.nc.args (b (.tail _ (.tail _ (.head _)))) p q).2
      exact (show m = z.b.m o P from (cons.inj this).1.symm) ▸ r }
  exact v' ▸ v ▸ Fam.theft c h' hn.1 hn.2 lg ma e
variable (o P Hs ch) in
/-- a clause of Hon.Safe, with the verifier V t of the block that holds the txid (one block: Words.replay) -/
def Own (h : Hon W4) (V : ℕ → W4 × W4 → Prop) (J : ℕ) : Prop := ∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true →
  ∃ lo hi, let m := msgOf (val o) P (b.m o P) lo hi; AtTx o P ch (b.m o P) fun t => Met x.2 fun k => V t (k, m) ∧
    ((∃ r ∈ h.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∨ ∀ r ∈ h.runs, r.1.2 = k → r.2.2.tau = none → r.2.2.msg o P ≠ m)
theorem own_of {a J V} {h : Hon W4} (ok : h.Ok a F) (k : h.calls a F J ⊆ D) (w : WitClean F (SgT o P ch D fun t => SgQ o a 1 (V t) D) ch D D2) : Own o P Hs ch h V J := fun x m l b mb g mg e => by
  obtain ⟨_, w⟩ := w; have c : Cx o P D := w.1
  have n := append_subset.1 fun _ q => k (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  obtain ⟨lo, hi, ⟨y, r, a1, a2, s⟩, u⟩ := wit_theft (Lg := h.runs.map (·.2)) w ⟨(ok.1 x m).1, n.1⟩ (forall_mem_map.2 fun r m => by
    obtain ⟨_, _, _, _, s, e⟩ := ok.2 r m
    have := c.ran (N := F.N r.1.1) (cx c r.1.1) s fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨r, m, e ▸ q⟩))
    rwa [e] at this) l mb mg e
  exact ⟨lo, hi, y, r, a1, a2, (s _ n.2 (ok.1 x m).2).imp fun _ v => ⟨v, Classical.or_iff_not_imp_left.2 fun n r mr q t e => n ⟨r, mr, q, u _ (mem_map_of_mem mr) t e⟩⟩⟩
theorem safe_own {a J V} {h : Hon W4} (ok : h.Ok a F) (k : h.calls a F J ⊆ D) (hJ : P.x ch.length < J) (w : WitClean F (SgT o P ch D fun t => SgQ o a 1 (V t) D) ch D D2) :
    let Ver := fun y => ∃ t < ch.length, V t y; WitClean F (SgT o P ch D fun t => SgQ o a 1 (V t) D) ch D D2 ∧ h.Safe o P Hs a Ver J ch ∧ Own o P Hs ch h V J :=
  have w' : WitClean F (SgQ o a 1 (fun y => ∃ t < ch.length, V t y) D) ch D D2 := wit_imp (fun _ ⟨_, _, _, _, _, _, r, e, _, s⟩ p a b => (s p a b).imp fun _ v => ⟨r.length, e.length_le, v⟩) w
  ⟨w, Hon.safe ok (Hon.words ok k hJ w'), own_of ok k w⟩
/-! If no txid repeats, AtTx names the spending block (pin), so Own speaks of that block's verifier. -/
theorem bc (l : Blk W4 × List (Mt W4)) (r) : bodies ((l :: r).map (·.1)) = bodies (r.map (·.1)) ++ l.1.flatten.map (·.1) := by simp [bodies]
theorem inb {l r y} (s : l :: r <:+ ch) (m : y ∈ l.1.flatten) : y.1 ∈ bodies (ch.map (·.1)) := by
  have : l ∈ ch := s.subset (.head _)
  simp only [bodies, mem_flatMap, mem_reverse, mem_map]; exact ⟨l.1, ⟨l, this, rfl⟩, y, m, rfl⟩
theorem pin {Q} (nd : ((bodies (ch.map (·.1))).map (·.m o P)).Nodup) {l r y} (s : l :: r <:+ ch) (m : y ∈ l.1.flatten) (a : AtTx o P ch (y.1.m o P) Q) : Q r.length := by
  obtain ⟨l', r', s', ⟨y', m', e⟩, q⟩ := a
  induction ch with
  | nil => exact nomatch eq_nil_of_suffix_nil s
  | cons c t ih =>
    rw [bc, map_append, nodup_append] at nd
    obtain u | u := suffix_cons_iff.1 s <;> obtain v | v := suffix_cons_iff.1 s'
    · cases u; cases v; exact q
    · cases u; exact absurd e (nd.2.2 _ (mem_map_of_mem (inb v m')) _ (mem_map_of_mem (mem_map_of_mem m)))
    · cases v; exact absurd e.symm (nd.2.2 _ (mem_map_of_mem (inb u m)) _ (mem_map_of_mem (mem_map_of_mem m')))
    · exact ih nd.1 u v
end
variable {I : Inst} {P : Par} {Hs : Hist} {ch : List (Blk W4 × List (Mt W4))} {F : Fam I.o P Hs} {s : St W4 (Hs.S W4)}
/-- a mined body names the branch of its height -/
theorem NodeS.branch {c} (h : NodeS F c ch s) : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, y.1.branch = (F.at' r.length).branch := by
  induction h with
  | nil => exact fun _ _ u => nomatch eq_nil_of_suffix_nil u
  | @cons ch s b ms s' h a _ ih =>
    intro l r u; obtain u | u := suffix_cons_iff.1 u; swap; exact ih l r u
    cases u; obtain ⟨z, c⟩ : ∃ z, ChainS I.o P Hs F.sch (mb I.o (b, ms) :: ch.map (mb I.o)) z := ⟨_, (NodeO.cons h.toO a).split.1⟩
    cases c with | cons c u => exact fun y m => by have := (c.body F.sch_ok u y m).branch; rwa [length_map] at this
theorem NodeS.coverT {X : List (Ub W4)} {a} (h : NodeS F (fun t => HasTop I fun _ y => Ans I.o X (fun _ => {}) t (decW y)) ch s) : ∃ B ⊆ liftS F ch, B.length ≤ (P.lgE + 4) * cellsN ch ∧
    ∀ C C2 (S : ℕ → _), B ⊆ C → stmtC (o := I.o) F.at' (fun _ => {}) ch ⊆ C → let D := C ++ X.flatMap (cl1 a F); NC I.o.H (zero I.o) D →
      (∀ t v, .inl (t, .inr v) ∈ X → True1 I.o (F.at' t) (upH Hs (F.h t)) (F.Au t) (S t) v) → Cover2 F (SgT I.o P ch D S) ch D (C2 ++ X.flatMap (cl2 F)) := by
  obtain ⟨B, b1, b2, b3⟩ := h.led
  refine ⟨B, b1, b2, fun C C2 S x z nc tr l r e y my g mg => (lift_two (Sg := S r.length) (e := Ans I.o X (fun _ => {}) r.length) ⟨nc, I.num, F.ok _⟩ ?_
    (b3 _ (fun _ q => mem_append_left _ (x q)) l r e y my) mg fun _ q => mem_append_left _ (z (stmtC_sub e (mem_append_left _ ?_)))).imp fun w k => ⟨⟨k.1.1, ?_⟩, k.2⟩⟩
  · rintro z ⟨_ | v, m, k⟩; cases k.1
    exact ⟨v, k.2.1, tr _ _ m, k.2.2, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_left _ q⟩), fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)⟩
  · have ⟨p, mp, mq⟩ := mem_flatten.1 my; exact mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨g, mem_flatMap.2 ⟨y, mq, mg⟩, q⟩⟩⟩
  · rintro u v rfl rfl
    refine ⟨u.m, v.lo, v.hi, k.2.1 (.tail _ (.tail _ (.head _))), rfl, l, r, e, ⟨y, my, ?_⟩, k.1.2 _ _ rfl rfl⟩
    obtain ⟨j, -, mg⟩ := mem_flatMap.1 mg
    simp only [(F.ok _).on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false, reduceCtorEq, false_or, Fact.s.injEq] at mg
    rw [mg]; rfl
#print axioms own_of
#print axioms NodeS.coverT
end CompiledCircuits
