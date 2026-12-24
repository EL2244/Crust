import Aggregate.Counted.Proof.Layer
/-! # The three steps are the forger of the game -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Aggregate.Forgers
open Classical Common Cost Form Function
variable {Γ : Scheme} [Inhabited Γ.Sig] {F : Form Γ (noDigest Γ.Sig)} [Unique F.Salt] {U : ℕ} {Y : Type}
  (said : Y → F.Sub × F.proof.Pf) (u : Fin U)

/-! ## Programs -/
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p.bind f).via h = (p.via h).bind fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg _ (funext ih)).trans (Law.bind_assoc _ _ _).symm
theorem inside_each (g : Closed α) : ∀ n, (inside (each n fun _ => g) : Prog Q R (Fin n → α)) = each n fun _ => inside g
  | 0 => rfl
  | n + 1 => (via_bind _ g _).trans (congrArg (Prog.bind _) (funext fun _ =>
      (via_bind _ _ _).trans (congrArg (Prog.bind · _) (inside_each g n))))
theorem of_eq {p p' : Prog Q R α} (h : p = p') : Alike p p' := h ▸ Alike.refl p
theorem unif_unique (S : Type) [Fintype S] [Nonempty S] [Unique S] : unif S = PMF.pure default := by
  ext x; simp [Subsingleton.elim x default]
theorem draw_unique {S : Type} [Fintype S] [Nonempty S] [Unique S] (k : S → Prog Q R α) : Alike (.draw (unif S) k) (k default) :=
  unif_unique S ▸ Alike.sure default k
end

/-! ## The log -/
theorem oracle_cell {Q : Type} {R : Q → Type} (c : F.proof.In) (T : Log F) :
    (F.proof.oracle c T : Prog Q R _) = cell c T := by
  unfold ProofSystem.oracle cell keeps
  dsimp only
  cases T c <;> rfl
theorem cell_served {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : F.proof.In)
    (T : Log F) (k : F.proof.Out × Log F → Prog Q R β) (v : σ) :
    ((cell c T : Prog Q R _).bind k).serve H v = (cell c T : Prog Q' R' _).bind fun r => (k r).serve H v := by
  unfold cell
  cases T c <;> rfl
theorem check_served {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (H : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog F.proof.In (fun _ => F.proof.Out) α) (k : α × Log F → Prog Q R β) (v : σ) : ∀ T : Log F,
    ((p.serve F.proof.oracle T : Prog Q R _).bind k).serve H v = (p.serve cell T : Prog Q' R' _).bind fun r => (k r).serve H v := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l f ih => exact fun T => congrArg _ (funext fun b => ih b T)
  | ask x f ih =>
    intro T
    change (Prog.bind (Prog.bind (F.proof.oracle x T) _) _).serve H v = Prog.bind (Prog.bind (cell x T) _) _
    rw [oracle_cell, Law.bind_assoc, Law.bind_assoc, cell_served]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-! ## The target -/
theorem elim_map {α β γ : Type} (o : Option α) (g : α → β) (d : γ) (f : β → γ) : o.elim d (fun y => f (g y)) = (o.map g).elim d f := by
  cases o <;> rfl
theorem fold_some {α : Type} (f : α → Option α) (a : α) : ∀ l : List α,
    l.foldl (fun a e => a.elim (f e) some) (some a) = some a
  | [] => rfl
  | _ :: l => fold_some f a l
theorem pick_eq (pk : Γ.PK) (signed : Bytes → Prop) : ∀ l : List (Γ.PK × Bytes),
    pick pk signed l = l.find? fun e => decide (e.1 = pk ∧ ¬ signed e.2)
  | [] => rfl
  | e :: l => by
    by_cases h : e.1 = pk ∧ ¬ signed e.2
    · rw [List.find?_cons_of_pos (by simpa using h)]
      exact (congrArg (List.foldl _ · l) (if_pos h)).trans (fold_some _ e l)
    · rw [List.find?_cons_of_neg (by simpa using h), ← pick_eq pk signed l]
      exact congrArg (List.foldl _ · l) (if_neg h)
theorem find_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (by simp), find_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem find_product {α β : Type} (a : α) (p : α × β → Bool) (hp : ∀ y, p y → y.1 = a) (m : List β) : ∀ l : List α, a ∈ l →
    ((l ×ˢ m).find? p).map Prod.snd = m.find? fun e => p (a, e)
  | i :: l, hl => by
    rw [List.product_cons, List.find?_append, List.find?_map]
    by_cases e : i = a
    · subst e
      cases h : m.find? fun e => p (i, e) with
      | some x => rw [show m.find? (p ∘ Prod.mk i) = some x from h]; rfl
      | none =>
        rw [show m.find? (p ∘ Prod.mk i) = none from h, Option.map_none, Option.none_or, Option.map_eq_none_iff, List.find?_eq_none]
        rintro ⟨j, x⟩ hx hy
        obtain rfl : j = i := hp _ hy
        exact List.find?_eq_none.1 h x (List.pair_mem_product.1 hx).2 hy
    · rw [show m.find? (p ∘ Prod.mk i) = none from List.find?_eq_none.2 fun x _ hx => e (hp (i, x) hx), Option.map_none,
        Option.none_or]
      exact find_product a p hp m l ((List.mem_cons.1 hl).resolve_left (Ne.symm e))
theorem target_eq (r : F.Run U) (pk : Fin U → Γ.PK) : (r.target (fun _ => ()) (· = u) pk).map Prod.snd =
    if r.accepted ∧ u ∉ r.view.corrupt then pick (pk u) (fun m => (u, m) ∈ r.view.signed) (F.asserts r.sub) else none := by
  rw [Run.target, find_product u _ (fun y hy => (@of_decide_eq_true _ (_) hy).1) _ _ (List.mem_finRange u), pick_eq]
  split_ifs with h
  · exact find_congr fun e he => by simp [Run.Forges, h.1, h.2, he]
  · exact List.find?_eq_none.2 fun e _ he => h ⟨(@of_decide_eq_true _ (_) he).2.1.1, (@of_decide_eq_true _ (_) he).2.1.2.2.2.1⟩

/-! ## The run -/
variable (keys : Fin U → Γ.PK × Γ.SK)
/-- The honest parties of the forger. -/
def parties : (c : F.Call U) → F.View U → Low Γ (c.Answer × F.View U) := Form.host (fun i => (keys i).2)
  (fun i m => if i = u then call (Sum.inr m) else inside (Γ.sign (keys i).2 m)) fun _ => sample (unif F.Salt)
/-- What the three steps keep of the record. -/
def kept (v : F.View U) (T : Log F) : State F U := (keys, fun m => (u, m) ∈ v.signed, u ∈ v.corrupt, T)
def verdict (z : (F.Sub × F.proof.Pf) × Log F) : Prog (F.Call U) Call.Answer (F.Sub × Prop × F.proof.Wit) :=
  ((F.proof.verify (F.stmt (fun _ => ()) default z.1.1) z.1.2).serve F.proof.oracle z.2).bind fun r =>
    .ret (z.1.1, r.1, F.proof.extract r.2 (F.stmt (fun _ => ()) default z.1.1) z.1.2)
def output (z : (F.Sub × Prop × F.proof.Wit) × F.View U) : Bytes × Γ.Sig :=
  let r : F.Run U := ⟨z.1.1, z.1.2.1 ∧ F.admitted (fun _ => ()) z.2.lists z.1.1, z.1.2.2, z.2⟩
  (r.target (fun _ => ()) (· = u) (pub keys)).elim default fun y => (y.2.2, decoded () (fun _ => ()) r.sub r.wit y.2)
def wire : (x : Move F U) → Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out) (Reply F U x)
  | .inl x => call (Move.called (.inl x)) | .inr (.inl u) => call (Move.called (.inr (.inl u)))
  | .inr (.inr c) => call (Move.called (.inr (.inr c)))

theorem ends (y : Y) (v : F.View U) (hv : v.lists = []) (T : Log F) :
    ((verdict (said y, T)).serve (parties u keys) v).bind (fun z => .ret (output u keys z)) = last said u y (kept u keys v T) := by
  rw [verdict, check_served, Law.bind_assoc, last, check, Law.map_eq, Law.map_eq, Law.serve_bind, Law.bind_assoc]
  refine congrArg _ (funext fun r => congrArg Prog.ret ?_)
  have e := target_eq u (⟨(said y).1, r.1 ∧ F.admitted (fun _ => ()) v.lists (said y).1,
    F.proof.extract r.2 (stated said y) (said y).2, v⟩ : F.Run U) (pub keys)
  refine .trans ?_ (congrArg (forged said y · r.2) (e.trans (by rw [hv]; exact congrArg (@ite _ _ · _ _) (Subsingleton.elim _ _))))
  exact elim_map _ Prod.snd _ fun e => (e.2, F.unpack e.1 e.2 (F.digest (said y).1 (F.proof.extract r.2 (stated said y) (said y).2) e))

theorem runs (p : Prog (Move F U) (Reply F U) Y) : ∀ (v : F.View U) (T : Log F), v.lists = [] →
    ((((said <$> p.via wire).serve (keeps fun _ => unif F.proof.Out) T).bind verdict).serve (parties u keys) v).bind
      (fun z => .ret (output u keys z)) = (p.serve (host u) (kept u keys v T)).bind fun r => last said u r.1 r.2 := by
  induction p with
  | ret y => exact fun v T hv => ends said u keys y v hv T
  | draw l k ih => exact fun v T hv => congrArg _ (funext fun b => ih b v T hv)
  | ask x k ih =>
    intro v T hv
    rcases x with ⟨i, m⟩ | i | c
    · change Prog.bind (Prog.bind (Prog.bind (ite _ _ _) _) _) _ = Prog.bind (Prog.bind (ite _ _ _) _) _
      by_cases e : i = u
      · subst e
        rw [if_pos rfl, if_pos rfl]
        refine congrArg (Prog.ask _) (funext fun r => (ih r ⟨(i, m) :: v.signed, v.corrupt, v.lists⟩ T hv).trans ?_)
        refine congrArg (fun s => ((k r).serve (host i) s).bind fun r => last said i r.1 r.2) ?_
        refine Prod.ext rfl (Prod.ext (funext fun m' => ?_) rfl)
        by_cases h : m' = m <;> simp [kept, h]
      · rw [if_neg e, if_neg e, Law.map_eq, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
        refine congrArg _ (funext fun r => (ih r ⟨(i, m) :: v.signed, v.corrupt, v.lists⟩ T hv).trans ?_)
        refine congrArg (fun s => ((k r).serve (host u) s).bind fun r => last said u r.1 r.2) ?_
        refine Prod.ext rfl (Prod.ext (funext fun m' => ?_) rfl)
        simp [kept, Ne.symm e]
    · refine (ih (keys i).2 ⟨v.signed, i :: v.corrupt, v.lists⟩ T hv).trans ?_
      refine congrArg (fun s => ((k (keys i).2).serve (host u) s).bind fun r => last said u r.1 r.2) ?_
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      simp [kept, or_comm, eq_comm]
    · change ((Prog.bind (Prog.bind (F.proof.oracle c T) fun r : F.proof.Out × Log F =>
          (said <$> (k r.1).via wire).serve (keeps fun _ => unif F.proof.Out) r.2) verdict).serve _ v).bind _ =
        Prog.bind (Prog.bind (Prog.bind (cell c T) _) _) _
      rw [oracle_cell, Law.bind_assoc, cell_served, Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r.1 v r.2 hv)

theorem alike (B : Player F U Y) (pk : Γ.PK) :
    Alike (forger (rival said B).machine (fun _ => ()) (· = u) u pk) (layered said u B pk) := by
  change Alike (Prog.bind (inside _) _) (Prog.bind (_ <$> each U _) _)
  rw [inside_each, Law.map_bind]
  refine Alike.bind_right _ fun made => ?_
  refine .trans (Alike.sure (((), fun _ => ()) : Unit × (Unit → Unit)) _) ?_
  refine .trans (draw_unique (S := F.Salt) _) ?_
  have e := runs said u (update made u (pk, (made u).2)) (B fun i => (update made u (pk, (made u).2) i).1) ⟨[], [], []⟩
    (fun _ => none) rfl
  rw [show kept u (update made u (pk, (made u).2)) (⟨[], [], []⟩ : F.View U) (fun _ => none) =
    (update made u (pk, (made u).2), fun _ => False, False, fun _ => none) by simp [kept]] at e
  refine of_eq (.trans ?_ e)
  exact Law.bind_assoc _ _ _

theorem same (B : Player F U Y) :
    Γ.euf .closed (layered said u B) = Γ.euf .closed (forger (rival said B).machine (fun _ => ()) (· = u) u) := by
  unfold SigScheme.euf Env.Pr Env.law
  refine congrArg (fun l : PMF Prop => (l True).toReal) (congrArg _ (funext fun s => congrArg _ (Alike.lawWith_eq ?_ _ s)))
  exact Alike.bind_right _ fun k => ((alike said u B k.1).symm.serve_left _ _).bind_left _
end Aggregate.Forgers
