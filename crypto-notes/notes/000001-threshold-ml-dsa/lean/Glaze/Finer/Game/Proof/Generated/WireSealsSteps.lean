import Glaze.Finer.Game.Proof.Generated.WireSealsPlan
import Glaze.Finer.Game.Proof.Generated.WireServiceTools
import Glaze.Finer.Game.Proof.Generated.PlantAgreesDefs
-- A copy of `Glaze.Game.Proof.Generated.WireSealsSteps` for cells of 11 bits and more signers.
/-! # The steps of key generation, written out -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} (test : Pair → Prop) (i : Party Γ.ρ) (run : ℕ)

def notes : Said₅ Γ → List (Note (types₅ Γ)) | .loaded x => [.key x.k.pk] | _ => []
abbrev Stepped (Γ : Setting) (test : Pair → Prop) := (Said₅ Γ × List (Note (types₅ Γ))) × (scheme₅ Γ test).State
/-- The result of a step. -/
def ended (s : (scheme₅ Γ test).State) (y : Said₅ Γ) (r : Option (Run Γ.ρ)) (c : Secrets Γ.ρ × Loaded Γ) : Stepped Γ test :=
  ((y, notes y), update s.1 run (r, c.1), c.2)
/-- The run ends. -/
def halted (s : (scheme₅ Γ test).State) : Stepped Γ test := ended test run s .quiet none ((s.1 run).2, s.2)
/-- A step of party `i`. -/
def step₅ (x : Command (types₅ Γ) ⊕ In₅ Γ) (s : (scheme₅ Γ test).State) : Calls₅ Γ (Stepped Γ test) := (scheme₅ Γ test).step i run x () s
theorem step₅_eq (x s) : (scheme₅ Γ test).step i run x () s = step₅ test i run x s := rfl
theorem step₅_def (x s) : step₅ test i run x s = (fun r => ended test run s r.1.1 r.1.2 r.2) <$>
    (control₅ True i x (s.1 run).1).serve (operate₅ test i run) ((s.1 run).2, s.2) := by
  refine congrArg (· <$> _) (funext fun r => ?_)
  rcases r with ⟨⟨y, r⟩, c⟩; cases y <;> rfl
/-- Steps 3 to 8 up to the signature, on the view `t` that ends with `es`: what is signed, and the new public state. -/
def middleCode (own : Body Γ.ρ) (t : Trail Γ.ρ) (es : Entries Γ.ρ) : Code₅ Γ (Option (Item Γ.ρ × Run Γ.ρ)) :=
  let v := t.step 1; let stop := pure none
  let post (b : Body Γ.ρ) : Code₅ Γ (Option (Item Γ.ρ × Run Γ.ρ)) := pure (some (.inl (t, b), { trail := t, own := b }))
  match t.length + 1 with
  | 3 => do (← op₅ (.digests v)).elim stop fun d => post { digests := d }
  | 4 => if ∀ U : PieceSet Γ.ρ, i ∉ U.1 → ∀ l ∉ U.1, (es l).digests U = own.digests U then do post { bytes := ← op₅ (.coin v) } else stop
  | 5 => do
    let d ← each _ fun l => op₅ (.ora (.coin l (es l).bytes))
    if ∀ l, d l = (v l).digest then let (salt, _, A) ← expand t; post { digest := ← op₅ (.commit t salt A) } else stop
  | 6 => post {}
  | 7 => do let (x, s) ← op₅ (.open t); post { part := x, bytes := s }
  | 8 => do
    let d ← each _ fun l => op₅ (.ora (.commit l (t.take 4) (es l).part (es l).bytes))
    if True → ∀ l, d l = (t.step 5 l).digest then
      let (salt, a) ← expand t; let y := ∑ l, trim Γ.ρ (es l).part
      let x : Ident Γ.ρ := ⟨v, salt, (a, y.2 - image a.2 (centredPair y.1)), y.1⟩
      if ← op₅ (.test x) then pure (some (.inr x, { trail := t, own := {}, ident := some x })) else stop
    else stop
  | _ => stop
def middle (own : Body Γ.ρ) (t : Trail Γ.ρ) (es : Entries Γ.ρ) (c : Secrets Γ.ρ × Loaded Γ) :
    Calls₅ Γ (Option (Item Γ.ρ × Run Γ.ρ) × Secrets Γ.ρ × Loaded Γ) := (middleCode i own t es).serve (operate₅ test i run) c
/-- The signature at the end of a step. -/
def closing (s : (scheme₅ Γ test).State) (o : Option (Item Γ.ρ × Run Γ.ρ) × Secrets Γ.ρ × Loaded Γ) : Calls₅ Γ (Stepped Γ test) :=
  o.1.elim (pure (ended test run s .quiet none o.2)) fun a => (fun _ => ended test run s (.signed a.1) (some a.2) o.2) <$> ask₅ (.sign a.1)
/-- The seeds go out. -/
def sends (v : Entries Γ.ρ) (x : PieceSet Γ.ρ → B32) : Calls₅ Γ (PieceSet Γ.ρ × Party Γ.ρ → Unit) :=
  across fun (U, l) => if Deals i U ∧ l ∉ U.1 then ask₅ (.send v U l (x U)) else pure ()
def checks (a : Party Γ.ρ → Item Γ.ρ) : Calls₅ Γ (Party Γ.ρ → Prop) := each _ fun l => ask₅ (.check l (a l))

theorem serve_each_still {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α}
    {g : Fin n → Prog Q' R' α} {s : σ} (e : ∀ k, (f k).serve h s = (·, s) <$> g k) : (each n f).serve h s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, ih fun k => e k.succ, bind_map_left, map_bind, serve_pure, map_pure]
theorem serve_checks (a : Party Γ.ρ → Item Γ.ρ) (c) :
    (each _ fun l => op₅ (.check l (a l))).serve (operate₅ test i run) c = (·, c) <$> checks a :=
  serve_each_still fun _ => serve_call ..

theorem step_keygen (c a s) : step₅ test i run (.inl (.keygen c a)) s = (do
    let x ← sample (Common.unif B32); let d ← ora₅ (.coin i x); let b : Body Γ.ρ := { digest := d, tag := a.2 }
    closing test run s (some (.inl ([], b), { trail := [], own := b }), { coin := x }, s.2)) := by
  simp [step₅_def, control₅, post, op₅, operate₅, closing]
theorem step_seal (tag s) : step₅ test i run (.inr (.seal tag)) s = ((s.1 run).1.filter (·.dealt)).elim (pure (halted test run s)) fun r =>
    closing test run s (some (.inl (r.trail, { tag }), { trail := r.trail, own := { tag } }), (s.1 run).2, s.2) := by
  rw [step₅_def, halted]; generalize s.1 run = y; simp only [control₅]
  cases (y.1.filter (·.dealt)) <;> simp [post, op₅, operate₅, closing]
theorem step_last (s) : step₅ test i run (.inr .last) s = ((s.1 run).1.bind (·.ident)).elim (pure (halted test run s)) fun x =>
    (fun ok => if ∀ l, ok l then ended test run s (.loaded x) none ((s.1 run).2, update s.2 x (some (((x.k, {},
      { key := shift (s.1 run).2.key (centredPair x.u), pair := (s.1 run).2.pair }), fun _ => none), 0, fun _ => none))) else halted test run s) <$>
      checks fun _ => .inr x := by
  rw [step₅_def, halted]; generalize s.1 run = y; simp only [control₅]
  cases (y.1.bind (·.ident)) with
  | none => rfl
  | some x =>
    simp only [Option.elim_some, serve_seq, serve_checks, bind_map_left, map_bind, map_eq_pure_bind, bind_assoc, pure_bind]
    refine bind_congr fun ok => ?_
    split_ifs <;> simp [op₅, operate₅]
/-- A step under a key. -/
def inSession (x : Ident Γ.ρ) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) (s : (scheme₅ Γ test).State) : Calls₅ Γ (Stepped Γ test) :=
  (s.2 x).elim (pure (ended test run s .quiet (s.1 run).1 ((s.1 run).2, s.2))) fun z =>
    (fun r => ended test run s (.inner r.1.1) (s.1 run).1 ((s.1 run).2, update s.2 x (some r.2))) <$> ((scheme₃ Γ).step i run y () z).via fun
      | .inl y => call (R := Two (Hashes₅ Γ) Ask₅.Ans) (.inl (.inl y)) | .inr y => ask₅ (.coins x y)
theorem step_session (x y s) : step₅ test i run (.inr (.session x y)) s = inSession test i run x (.inr y) s := by
  rw [step₅_def, inSession]
  simp only [control₅, op₅, serve_map, serve_call, operate₅]
  cases s.2 x with
  | none => rfl
  | some z => simp only [Option.elim_some, Functor.map_map]; rfl
theorem step_sign (q s) : step₅ test i run (.inl (.sign q)) s = inSession test i run q.aux.1 (.inl (.sign (plainRequest q))) s := by
  rw [step₅_def, inSession]
  simp only [control₅, op₅, serve_map, serve_call, operate₅]
  cases s.2 q.aux.1 with
  | none => rfl
  | some z => simp only [Option.elim_some, Functor.map_map]; rfl
theorem step_other (t s) (h : ¬ t matches .keygen .. | .sign _) :
    step₅ test i run (.inl t) s = pure (ended test run s .quiet (s.1 run).1 ((s.1 run).2, s.2)) := by
  rw [step₅_def]; cases t <;> first | rfl | simp at h
theorem step_next (es s) : step₅ test i run (.inr (.next es)) s = (s.1 run).1.elim (pure (halted test run s)) fun r => (do
    let ok ← checks fun l => .inl (r.trail, es l)
    if (∀ l, ok l) ∧ es i = r.own ∧ ¬ r.dealt then
      if r.trail = [] then do
        let _ ← sends i es (← sample (Common.unif _))
        pure (ended test run s .quiet (some { r with trail := [es], dealt := true }) ((s.1 run).2, s.2))
      else middle test i run r.own (r.trail ++ [es]) es ((s.1 run).2, s.2) >>= closing test run s
    else pure (halted test run s)) := by
  rw [step₅_def, halted]; generalize s.1 run = y; simp only [control₅]
  cases y.1 with
  | none => rfl
  | some r =>
    simp only [Option.elim_some, advance, serve_seq, serve_checks, bind_map_left, map_bind]
    refine bind_congr fun ok => ?_
    by_cases h : (∀ l, ok l) ∧ es i = r.own ∧ ¬ r.dealt
    · rw [if_neg (not_not.2 h), if_pos h]
      by_cases e : r.trail = []
      · rcases r with ⟨t, own, id, dl⟩; cases e; simp [op₅, operate₅, sends, Trail.step]; rfl
      · rw [if_neg e, middle]
        have l : (r.trail ++ [es]).length ≠ 1 := by simpa using e
        generalize r.trail ++ [es] = t at l ⊢
        have fin (o : Option (Item Γ.ρ × Run Γ.ρ) × Secrets Γ.ρ × Loaded Γ) : closing test run s o = (fun r => ended test run s r.1.1 r.1.2 r.2) <$>
            (o.1.elim (pure (.quiet, none)) fun a => op₅ (.sign a.1) >>= fun _ => pure (Said₅.signed a.1, some a.2)).serve (operate₅ test i run) o.2 := by
          rcases o with ⟨_ | a, c⟩ <;> simp [op₅, operate₅, closing]
        simp only [funext fin, ← map_bind]
        refine congrArg _ (Eq.trans (congrArg (Prog.serve _ · _) ?_) (serve_seq _ _ (fun o : Option (Item Γ.ρ × Run Γ.ρ) =>
          o.elim (pure (.quiet, none)) fun a => op₅ (.sign a.1) >>= fun _ => pure (Said₅.signed a.1, some a.2)) _))
        unfold middleCode
        generalize t.length = m at l
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
        · rfl
        · exact absurd rfl l
        · simp only [bind_assoc]; exact bind_congr fun o => by cases o <;> rfl
        · dsimp only; split_ifs <;> simp [post]
        · simp only [bind_assoc]; exact bind_congr fun o => by split_ifs <;> simp [post]
        · rfl
        · simp [post]
        · simp only [bind_assoc]; refine bind_congr fun o => ?_
          split_ifs
          · simp only [bind_assoc]; exact bind_congr fun _ => bind_congr fun _ => by split_ifs <;> rfl
          · rfl
        · rfl
    · rw [if_pos h, if_neg h]; rfl

/-! ## What the middle part calls and returns -/
/-- Oracles, the seeds in step 3 and the masks in step 5, on the view `t`. -/
def Middling (t : Trail Γ.ρ) : Hash₅ Γ ⊕ Ask₅ Γ → Prop
  | .inl _ => True
  | .inr (.read v U) => t.length = 2 ∧ v = t.step 1 ∧ i ∉ U.1
  | .inr (.mask v l) => t.length = 4 ∧ v = t.step 1 ∧ l ≠ i
  | _ => False
theorem only_across {Q ι α : Type} {R : Q → Type} [Fintype ι] {P : Q → Prop} {f : ι → Prog Q R α} (h : ∀ x, Only P (f x)) : Only P (across f) :=
  Only.map (Only.each fun _ => h _)
theorem only_serve {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, P x → Only P' (h x s)) {p : Prog Q R α} (hp : Only P p) (s : σ) : Only P' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Only.bind (hh x s hp.1) fun r => ih r.1 (hp.2 _) r.2
/-- The operations of the middle part. -/
def MiddleOp (t : Trail Γ.ρ) : Op₅ Γ → Prop
  | .ora _ | .coin _ | .open _ | .test _ => True
  | .digests v => t.length = 2 ∧ v = t.step 1
  | .commit t' .. => t.length = 4 ∧ t' = t
  | _ => False
theorem middleCode_only (own t es) : Only (MiddleOp t) (middleCode i own t es) := by
  have ex : Only (MiddleOp t) (expand t) := Only.bind (Only.call trivial) fun _ => Only.bind (Only.call trivial) fun _ => trivial
  unfold middleCode; dsimp only; split
  · exact Only.bind (Only.call ⟨by omega, rfl⟩) fun o => by cases o <;> trivial
  · exact Only.ite (Only.bind (Only.call trivial) fun _ => trivial) trivial
  · exact Only.bind (Only.each fun _ => Only.call trivial) fun _ =>
      Only.ite (Only.bind ex fun _ => Only.bind (Only.call ⟨by omega, rfl⟩) fun _ => trivial) trivial
  · trivial
  · exact Only.bind (Only.call trivial) fun _ => trivial
  · exact Only.bind (Only.each fun _ => Only.call trivial) fun _ =>
      Only.ite (Only.bind ex fun _ => Only.bind (Only.call trivial) fun _ => Only.ite trivial trivial) trivial
  · trivial
theorem middle_only (own t es c) : Only (Middling i t) (middle test i run own t es c) := by
  have o (z : Ora₅ Γ.ρ) : Only (Middling i t) (ora₅ z) := Only.call trivial
  refine only_serve (fun x s h => ?_) (middleCode_only i own t es) c
  cases x <;> first | exact h.elim | trivial | skip
  · exact Only.map (o _)
  · refine Only.bind (only_across fun U => ?_) fun _ => Only.ite (Only.map (only_across fun U => ?_)) trivial
    · split_ifs with e; exacts [trivial, Only.call ⟨h.1, h.2, e⟩]
    · rename_i a; cases a U; exacts [trivial, o _]
  · obtain ⟨h, rfl⟩ := h
    refine Only.bind (only_across fun U => ?_) fun _ => Only.bind (only_across fun G => Only.ite trivial (Only.bind (o _) fun _ => Only.map (o _))) fun _ =>
      Only.bind (Only.each fun _ => o _) fun _ => Only.bind (fun _ => trivial) fun _ => Only.bind (Only.each fun l => ?_) fun _ =>
      Only.bind (fun _ => trivial) fun _ => Only.map (o _)
    · cases s.1.seeds U; exacts [trivial, o _]
    · split_ifs with e; exacts [Only.call ⟨h, rfl, ne_of_mem_erase e⟩, trivial]
/-- The new public state has the view `t`, and the party signs its message or the identifier. -/
def Posted (t : Trail Γ.ρ) (a : Item Γ.ρ × Run Γ.ρ) : Prop := a.2.trail = t ∧ a.2.dealt = false ∧
  (a.1 = .inl (t, a.2.own) ∧ a.2.ident = none ∧ 2 ≤ t.length ∨ ∃ x, a.1 = .inr x ∧ a.2.ident = some x ∧ t.length = 7)
theorem middle_leaves (own t es c) : Leaves (fun r => (∀ a ∈ r.1, Posted t a) ∧ r.2.2 = c.2) (middle test i run own t es c) := by
  refine lv_and (lv_serve (P := fun o => ∀ a ∈ o, Posted t a) ?_ _ _) ?_
  · have stop : Leaves (fun o => ∀ a ∈ o, Posted t a) (pure none : Code₅ Γ _) := fun _ h => by cases h
    have post (b : Body Γ.ρ) (l : 2 ≤ t.length) : Leaves (fun o => ∀ a ∈ o, Posted t a)
      (pure (some (.inl (t, b), { trail := t, own := b })) : Code₅ Γ _) := fun _ h => by cases h; exact ⟨rfl, rfl, .inl ⟨rfl, rfl, l⟩⟩
    unfold middleCode; dsimp only; split
    · exact lv_seq _ fun o => by cases o; exacts [stop, post _ (by omega)]
    · exact lv_ite (fun _ => lv_seq _ fun _ => post _ (by omega)) fun _ => stop
    · exact lv_seq _ fun _ => lv_ite (fun _ => lv_seq _ fun _ => lv_seq _ fun _ => post _ (by omega)) fun _ => stop
    · exact post _ (by omega)
    · exact lv_seq _ fun _ => post _ (by omega)
    · exact lv_seq _ fun _ => lv_ite (fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_ite
        (fun _ _ h => by cases h; exact ⟨rfl, rfl, .inr ⟨_, rfl, rfl, by omega⟩⟩) fun _ => stop) fun _ => stop
    · exact stop
  · refine (Only.serve_eq (P := MiddleOp t) (I := fun s : Secrets Γ.ρ × Loaded Γ => s.2 = c.2) (fun x s h e => ⟨rfl, ?_⟩) (middleCode_only i own t es) rfl).2
    cases x <;> first | exact h.elim | exact e | skip
    · exact lv_map (lv_all _ fun _ => e)
    · exact lv_seq _ fun _ => lv_ite (fun _ => lv_map (lv_all _ fun _ => e)) fun _ => e
    · exact lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_map (lv_all _ fun _ => e)
/-- Step 3, written out. -/
theorem middle_two (own t es c) (h : t.length = 2) : middle test i run own t es c = (do
    let seeds ← across fun U : PieceSet Γ.ρ => if i ∈ U.1 then pure none else ask₅ (.read (t.step 1) U)
    if ∀ U, i ∉ U.1 → seeds U ≠ none then
      (fun d => (some (.inl (t, { digests := d }), { trail := t, own := { digests := d } }), { c.1 with seeds }, c.2)) <$>
        across fun U => (seeds U).elim (pure 0) fun x => ora₅ (.digest (t.step 1) U x)
    else pure (none, c)) := by
  simp only [middle, middleCode, h, op₅, serve_seq, serve_call, operate₅, bind_assoc]
  refine bind_congr fun seeds => ?_
  split_ifs <;> simp
/-- A step under a key calls oracles and the coins of this key, if the key is loaded. -/
theorem inSession_only (x y s) : Only (fun | .inl (.inl _) => True | .inr (.coins x' _) => x' = x ∧ s.2 x ≠ none | _ => False) (inSession test i run x y s) := by
  unfold inSession
  rcases e : s.2 x with _ | z
  · trivial
  · refine Only.map ?_
    generalize (scheme₃ Γ).step i run y () z = p
    induction p with
    | ret a => trivial
    | draw l k ih => exact ih
    | ask q k ih => exact Only.bind (by cases q; exacts [Only.call trivial, Only.call ⟨rfl, by simp⟩]) ih
theorem inSession_leaves (x y s) : Leaves (fun r => r.2.1 = s.1 ∧ (∀ x', r.2.2 x' = none ↔ s.2 x' = none) ∧ r.1.2 = [] ∧ (r.1.1 = .quiet ∨ ∃ o, r.1.1 = .inner o))
    (inSession test i run x y s) := by
  unfold inSession
  rcases e : s.2 x with _ | z
  · exact ⟨update_eq_self .., fun _ => .rfl, rfl, .inl rfl⟩
  · refine lv_map (lv_all _ fun r => ⟨update_eq_self .., fun x' => ?_, rfl, .inr ⟨_, rfl⟩⟩)
    by_cases h : x' = x
    · subst h; simp [ended, e]
    · simp [ended, update_of_ne h]

end Glaze.Game.Generated.Seal
