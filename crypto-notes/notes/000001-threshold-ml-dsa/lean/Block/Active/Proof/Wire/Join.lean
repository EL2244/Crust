import Block.Active.Proof.Wire.Whole
import Block.Joined.Proof.Game.Counts
import Common.Tools.Calls
/-! # The calls of the channel code and of the compiler -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Join
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Function
open MoulinUnaided.Joined (serve_calls via_calls Cnt)
open Block.Joined (cnt_advance cnt_settle)
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type}

section
theorem calls_mapM {Q : Type} {R : Q → Type} {o : Q → Bool} {f : α → Prog Q R β} (h : ∀ a, (f a).Calls o 0) (l : List α) :
    (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind_le (fun _ => ih.bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
/-- Marks calls of the later game by `b`, and steps, passes and openings by `t`. -/
def mark (b : F.Q → Bool) (t : Bool) : Op F ⊕ Prim Γ → Bool
  | .inl (.base x) => b x | .inl (.step ..) | .inl (.pass ..) | .inr (.toss (.reveal ..)) => t | _ => false
def weight (b : F.Q → Bool) (t : Bool) : Move F Γ → ℕ
  | .base x => (b x).toNat | .reply .. => 2 * t.toNat | .pass .. => t.toNat | _ => 0
variable {b : F.Q → Bool} {t : Bool}
theorem calls_op (x : Op F) {n} (h : (mark (Γ := Γ) b t (.inl x)).toNat ≤ n) : (op x : Code F Γ _).Calls (mark b t) n := ⟨h, fun _ => trivial⟩
theorem calls_prim (x : Prim Γ) {n} (h : (mark (F := F) b t (.inr x)).toNat ≤ n) : (prim x : Code F Γ _).Calls (mark b t) n :=
  ⟨h, fun _ => trivial⟩
theorem calls_tested (i e d x tags) : (tested i e d x tags : Code F Γ _).Calls (mark b t) 0 := by
  unfold tested
  exact Prog.Calls.map (calls_mapM (fun j => by exact calls_prim _ le_rfl) _)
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
theorem calls_emit (i) (d : Digest G) (m : Said G) : (emit i d m : Code F Γ _).Calls (mark b t) t.toNat := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (mark b t) 0) : Prog.Calls (mark b t)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact calls_prim _ le_rfl) _) hk le_rfl
  have last {k : List MoulinBlock.Engine.Dealt → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (mark b t) 0) : Prog.Calls (mark b t)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact calls_prim _ le_rfl) _) hk le_rfl
  refine .ite ((calls_prim _ (n := t.toNat) le_rfl).map.bind_le (b := 0) (fun x => ?_) le_rfl) (Prog.Calls.mono ?_ (Nat.zero_le _))
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
set_option maxRecDepth 4000 in
theorem calls_wire (L W₀) (x : Move F Γ) (w : Desk G) : (wire L W₀ x w).Calls (mark b t) (weight b t x) := by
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
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (calls_mapM (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (calls_prim _ le_rfl).map trivial
  | reply k r held sum tags =>
    refine Prog.Calls.bind_le (p := op .look) (a := 0) (calls_op _ le_rfl) (b := 2 * t.toNat) (fun l => ?_) (Nat.zero_add _).le
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((calls_hear ..).bind_le (b := 2 * t.toNat) (fun y => ?_) (Nat.zero_add _).le) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (calls_op _ (n := t.toNat) le_rfl).bind_le (b := t.toNat) (fun m => ?_) (two_mul _).ge
    cases m with
    | none => trivial
    | some m => exact (calls_emit ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k v tags =>
    refine Prog.Calls.bind_le (p := op .look) (a := 0) (calls_op _ le_rfl) (b := t.toNat) (fun l => ?_) (Nat.zero_add _).le
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((calls_tested ..).bind_le (b := t.toNat) (fun _ => .ite (calls_op _ le_rfl).map trivial) (Nat.zero_add _).le) trivial
/-- The same marks on the moves of the network. -/
def netMark (b : F.Q → Bool) (t : Bool) : MoulinBlock.Engine.Move F → Bool
  | .base x => b x | .reply .. | .coin .. | .pass .. => t | _ => false
theorem calls_move (x : MoulinBlock.Engine.Move F) {n} (h : (netMark b t x).toNat ≤ n) : (move x).Calls (netMark b t) n := ⟨h, fun _ => trivial⟩
set_option maxRecDepth 4000 in
theorem calls_compiling (L : Limits) (S) (x : Op F ⊕ Prim Γ) (z) : (compiling L S x z).Calls (netMark b t) (1 * (mark b t x).toNat) := by
  rw [one_mul]
  rcases x with x | x <;> refine Prog.Calls.map ?_
  · cases x with
    | base x => exact (calls_move _ le_rfl).map
    | look => exact (calls_move _ le_rfl).map
    | pass c v => exact (calls_move _ le_rfl).map
    | start j t W => exact (calls_move .look le_rfl).bind_le (b := 0) (fun _ => (calls_move _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl
    | step c r held v y =>
      refine (calls_move _ (n := t.toNat) le_rfl).bind_le (b := 0) (fun m => (calls_move .look le_rfl).bind_le (b := 0) (fun l => ?_) le_rfl) le_rfl
      beta_reduce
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
        · exact (calls_move _ (n := t.toNat) le_rfl).bind_le (b := 0) (fun _ => (calls_move .look le_rfl).bind_le (b := 0)
            (fun _ _ _ _ => trivial) le_rfl) le_rfl
        · exact Prog.Calls.sample _ _
      | _ => exact Prog.Calls.sample _ _
theorem serve_weight {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {k n : ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls c' (h x s) (k * (c x).toNat))
    {p : Prog Q R β} (hp : Law.Calls c p n) (s : σ) : Law.Calls c' (p.serve h s) (k * n) := by
  induction p generalizing n s with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih => exact Hop.calls_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by rw [← mul_add, Nat.add_sub_cancel' hp.1])
theorem calls_compile (L : Limits) {A : Attacker F Γ α} {o : Move F Γ → Bool} {k n : ℕ} (ho : ∀ x, weight b t x ≤ k * (o x).toNat)
    (hA : ∀ i, Law.Calls o (A i) n) (x) : Law.Calls (netMark b t) (compile L A x) (k * n) := by
  rw [← one_mul (k * n)]
  exact Law.calls_map.2 (serve_weight (fun y z => (calls_compiling L x.2 y z).law) (Law.calls_map.2
    (serve_weight (fun y w => ((calls_wire L _ y w).mono (ho y)).law) (hA _) _)) _)
end
section
variable {g r v : Bool}
theorem law_or {Q : Type} {R : Q → Type} {o o₁ o₂ : Q → Bool} (h : ∀ x, o x → o₁ x ∨ o₂ x) {p : Prog Q R α} {a b : ℕ}
    (h₁ : Law.Calls o₁ p a) (h₂ : Law.Calls o₂ p b) : Law.Calls o p (a + b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x m => ih x (h₁ x m) (h₂ x m)
  | ask x k ih =>
    have e₁ := h₁.1; have e₂ := h₂.1
    have e : (o x).toNat ≤ (o₁ x).toNat + (o₂ x).toNat := by have := h x; cases _ : o x <;> cases _ : o₁ x <;> cases _ : o₂ x <;> simp_all
    exact ⟨by omega, fun y => Law.calls_mono (ih y (h₁.2 y) (h₂.2 y)) (by omega)⟩
theorem serve_both {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c c' : Q → Bool} {o : Q' → Bool} {k k' m m' : ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o (k * (c x).toNat + k' * (c' x).toNat)) {p : Prog Q R α}
    (hp : p.Calls c m) (hp' : p.Calls c' m') (s : σ) : (p.serve h s).Calls o (k * m + k' * m') := by
  simpa using Prog.Calls.serve_sum (o' := o) (Finset.univ : Finset Bool) (fun b => if b then c else c') (fun b => if b then k else k')
    (h := h) (by simpa using hh) (p := p) (m := fun b => if b then m else m') (fun b _ => by cases b <;> simpa) s
/-- Marks calls of `G` for a whole value, honest reads of a toss and openings. -/
def tossMark (g r v : Bool) : Op F ⊕ Prim Γ → Bool
  | .inr (.toss (.G (.toss ..))) | .inr (.toss (.G (.crs _))) => g | .inr (.toss (.read ..)) => r | .inr (.toss (.reveal ..)) => v | _ => false
def tossWeight (g r v : Bool) : Move F Γ → ℕ | .G (.toss ..) | .G (.crs _) => g.toNat | .reply .. => r.toNat + v.toNat | _ => 0
theorem toss_op (x : Op F) : (op x : Code F Γ _).Calls (tossMark g r v) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem toss_prim (x : Prim Γ) {n} (h : (tossMark (F := F) g r v (.inr x)).toNat ≤ n) : (prim x : Code F Γ _).Calls (tossMark g r v) n :=
  ⟨h, fun _ => trivial⟩
theorem toss_tested (i e d x tags) : (tested i e d x tags : Code F Γ _).Calls (tossMark g r v) 0 := by
  unfold tested
  exact Prog.Calls.map (calls_mapM (fun j => by exact toss_prim _ le_rfl) _)
theorem toss_hear (i d c sum tags e) : (hear i d c sum tags e : Code F Γ _).Calls (tossMark g r v) r.toNat := by
  cases e with
  | none => trivial
  | some e =>
    refine (toss_tested i e d _ _).bind_le (b := r.toNat) (fun ok => .ite (.ite ?_ (.mono ?_ (Nat.zero_le _))) trivial) (Nat.zero_add _).le
    · refine (toss_prim _ (n := r.toNat) le_rfl).bind_le (b := 0) (fun y => ?_) le_rfl
      cases y with
      | none => trivial
      | some y => exact .ite ((toss_prim _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((toss_prim _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
theorem toss_emit (i) (d : Digest G) (m : Said G) : (emit i d m : Code F Γ _).Calls (tossMark g r v) v.toNat := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (tossMark g r v) 0) : Prog.Calls (tossMark g r v)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact toss_prim _ le_rfl) _) hk le_rfl
  have last {k : List MoulinBlock.Engine.Dealt → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (tossMark g r v) 0) : Prog.Calls (tossMark g r v)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact toss_prim _ le_rfl) _) hk le_rfl
  refine .ite ((toss_prim _ (n := v.toNat) le_rfl).map.bind_le (b := 0) (fun x => ?_) le_rfl) (Prog.Calls.mono ?_ (Nat.zero_le _))
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
theorem toss_wire (L W₀) (x : Move F Γ) (w : Desk G) : (wire L W₀ x w).Calls (tossMark g r v) (tossWeight g r v x) := by
  cases x with
  | base x => exact (toss_op _).map
  | G x => cases x <;> exact (toss_prim _ le_rfl).map
  | key n i j k => exact (toss_prim _ le_rfl).map
  | start j t =>
    refine Prog.Calls.bind_le (p := op .look) (toss_op _) (b := 0) (fun l => ?_) le_rfl
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((toss_op _).bind_le (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine Prog.Calls.bind_le (p := op .look) (toss_op _) (b := 0) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (calls_mapM (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (toss_prim _ le_rfl).map trivial
  | reply k c held sum tags =>
    refine Prog.Calls.bind_le (p := op .look) (toss_op _) (b := r.toNat + v.toNat) (fun l => ?_) (Nat.zero_add _).le
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((toss_hear ..).bind (b := v.toNat) fun y => ?_) trivial
    rcases y with _ | ⟨u, y⟩
    · trivial
    refine (toss_op _).bind_le (b := v.toNat) (fun m => ?_) (Nat.zero_add _).le
    cases m with
    | none => trivial
    | some m => exact (toss_emit ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k u tags =>
    refine Prog.Calls.bind_le (p := op .look) (toss_op _) (b := 0) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((toss_tested ..).bind_le (b := 0) (fun _ => .ite (toss_op _).map trivial) le_rfl) trivial
theorem toss_wired (L : Limits) {A : Asker F Γ α} {o : Move F Γ ⊕ Small Γ → Bool} {n} (ho : ∀ x, tossWeight g r v x ≤ (o (.inl x)).toNat)
    (hA : ∀ i, (A i).Calls o n) (x) : (wiredParts L A x).Calls (Sum.elim (tossMark g r v) fun _ => false) n := by
  refine ((Prog.Calls.serve (k := 1) (fun y w => ?_) (hA x) _).mono (one_mul n).le).map
  rcases y with y | y
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (toss_wire L _ y w)).mono
      (Nat.mul_le_mul_left _ (ho y))
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
def wholeCall {S : Parts.Shape} : Parts.Call S → Bool | .whole _ => true | _ => false
section
variable {P : Tosses.Plan} (σ : Parts.Split P.V) (σ' : Parts.Split P.U)
theorem whole_writing (s j k c u u' z) : (Tosses.writing σ σ' s j k c u u' z).Calls wholeCall 0 :=
  fun _ _ => Prog.Calls.ite ⟨le_rfl, fun _ => Prog.Calls.map (.ite ⟨le_rfl, fun _ => trivial⟩ trivial)⟩ trivial
theorem whole_steps (real x z) : (Tosses.steps σ σ' real x z).Calls wholeCall
    (match x with | .G (.toss ..) | .G (.crs _) => 1 | .read .. => 2 | _ => 0) := by
  have reads (s m) : (Tosses.reading σ σ' s m).Calls wholeCall 2 :=
    ⟨one_le_two, fun _ => Prog.Calls.map (.ite ⟨le_rfl, fun _ => trivial⟩ trivial)⟩
  rcases x with (_ | _ | _) | _ | _ | _
  · exact fun _ => trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact fun _ => trivial
  · simp only [Tosses.steps]; split
    exacts [trivial, .sample_bind fun _ => .sample_bind fun _ => whole_writing _ _ _ _ _ _ _ _ _, trivial]
  · refine .sample_bind fun y => ?_
    split
    exacts [trivial, .ite trivial (reads _ _).map, (reads _ _).map]
end
variable (L : Limits) (S : Crs (naming L G).N)
theorem whole_compiling (y : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z) : (compilingParts L S y z).Calls (· matches .inr (.whole _))
    (1 * (Sum.elim (tossMark true false false) (fun _ => false) y).toNat + 2 * (Sum.elim (tossMark false true false) (fun _ => false) y).toNat) := by
  have base {γ : Type} (p : Net F γ) (m) : (toBase (Γ := Γ) p).Calls (· matches .inr (.whole _)) m := by
    unfold toBase; exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)).mono (Nat.zero_le _)
  have tabs {γ : Type} {p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ} {m} (h : p.Calls wholeCall m) :
      (toTables (R := MoulinBlock.Engine.Move.Reply (F := F)) p).Calls (· matches .inr (.whole _)) m := by
    unfold toTables; exact (Prog.Calls.via (k := 1) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) h).mono (one_mul _).le
  rcases y with (y | y) | y
  · exact base _ _
  · cases y with
    | toss y =>
      refine Prog.Calls.map ?_
      rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _
      · cases y <;> exact tabs (whole_steps _ _ false _ _)
      all_goals try exact tabs (whole_steps _ _ _ _ _)
      rw [tossingParts]
      split
      · exact (base _ 0).bind fun _ => (base _ 0).bind (b := 0) fun _ => .sample_bind fun _ => .sample_bind fun _ => tabs (whole_writing _ _ _ _ _ _ _ _ _)
      · exact tabs (whole_steps _ _ _ _ _)
    | _ => exact base _ _
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem coin_compiling (y : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z) : (compilingParts L S y z).Calls (· matches .inl (.coin ..))
    (1 * (Sum.elim (tossMark false false true) (fun _ => false) y).toNat) := by
  have base {γ : Type} {p : Net F γ} {m} (h : p.Calls (· matches .coin ..) m) : (toBase (Γ := Γ) p).Calls (· matches .inl (.coin ..)) m := by
    unfold toBase; exact (Prog.Calls.via (k := 1) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) h).mono (one_mul _).le
  have tabs {γ : Type} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ) (m) :
      (toTables (R := MoulinBlock.Engine.Move.Reply (F := F)) p).Calls (· matches .inl (.coin ..)) m := by
    unfold toTables; exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)).mono (Nat.zero_le _)
  have quiet (y : Prim Γ) (h : mark (F := F) (fun _ => false) true (.inr y) = false) : (compiling L S (.inr y : Op F ⊕ Prim Γ) z).Calls
      (· matches .coin ..) 0 := (((calls_compiling (b := fun _ => false) (t := true) L S (.inr y) z).of_le fun x => by
    cases x <;> first | exact id | exact nofun).mono (by rw [h]; rfl))
  rcases y with (y | y) | y
  · refine base (Prog.Calls.map ?_)
    cases y with
    | step c x held u y =>
      refine ⟨le_rfl, fun m => ⟨le_rfl, fun l => ?_⟩⟩
      show Prog.Calls _ (match l[c]? with | some (i, d, e) => _ | _ => _) _
      split <;> trivial
    | start => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => exact ⟨le_rfl, fun _ => trivial⟩
  · cases y with
    | toss y =>
      refine Prog.Calls.map ?_
      rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact tabs _ _
      rw [tossingParts]
      split
      · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ => tabs _ _⟩⟩
      · exact tabs _ _
    | _ => exact base (quiet _ rfl)
  · exact ⟨le_rfl, fun _ => trivial⟩
end
theorem keys_inl {O H X Y κ : Type} {RO : O → Type} [Fintype κ] [Nonempty κ] (f : κ → X → Y) (p : Prog O RO β) (T : H → Option κ) :
    (p.via fun y => .ask (.inl y) .ret).serve (underKeys f) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem cnt_real {e : Top F → Bool} (he : ∀ v x, e (.enter v x) = false) (ρ : Rules G) (s : Crs G) (w i a v) :
    Cnt e ((real (F := F) ρ s).pass w i a v) 0 := by
  simp only [real]
  cases w.entry ρ s a
  exacts [trivial, .call (by rw [he]; rfl)]
variable (L : Limits) (ρ : Rules G) (s : Crs G)
theorem cnt_parties {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) (x : Op F) (z) :
    Cnt e (parties ρ s x z) (mark (Γ := Γ) (fun _ => true) false (.inl x)).toNat := by
  cases x with
  | base x => exact Cnt.map _ (.ite (.map _ (.call (Bool.toNat_le _))) trivial)
  | look => trivial
  | start j t W =>
    refine Cnt.map _ (.ite ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) trivial)
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  | step c r held v y =>
    show Cnt e _ 0
    simp only [parties]
    split
    · split
      exacts [.map _ (cnt_settle hd _ _ _ _ _), trivial]
    · trivial
  | pass c v =>
    show Cnt e _ 0
    simp only [parties]
    split
    exacts [.ite (.map _ (cnt_real he ρ s _ _ _ _)) trivial, trivial]
theorem calls_wiring {b : F.Q → Bool} {t : Bool} (W) (x : Move F Γ ⊕ Small Γ) (w) :
    (wiring L W x w).Calls (Sum.elim (mark b t) fun _ => false) (x.elim (weight b t) 0) := by
  rcases x with x | x
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (calls_wire L W x w)).mono (one_mul _).le
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_compileParts {b : F.Q → Bool} {t : Bool} {A : Asker F Γ α} {o : Move F Γ ⊕ Small Γ → Bool} {k n : ℕ}
    (ho : ∀ x, weight b t x ≤ k * (o (.inl x)).toNat) (hA : ∀ i, Law.Calls o (A i) n) (x) :
    Law.Calls (netMark b t) (compileParts L A x) (k * n) := by
  have base {γ : Type} {p : Net F γ} {m} (h : p.Calls (netMark b t) m) :
      (toBase (Γ := Γ) p).Calls (Sum.elim (netMark b t) fun _ => false) m :=
    by unfold toBase; exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have tabs {γ : Type} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ) (m) :
      (toTables (R := Engine.Move.Reply (F := F)) p).Calls (Sum.elim (netMark b t) fun _ => false) m :=
    by unfold toTables; exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0)).mono (Nat.zero_le _)
  refine Law.calls_map.2 (serve_calls (c := Sum.elim (netMark b t) fun _ => false) (fun y T => ?_) (Law.calls_map.2
    (serve_calls (c := Sum.elim (mark b t) fun _ => false) (fun y z => Prog.Calls.law ?_) (Law.calls_map.2
      (serve_weight (fun y w => ((calls_wiring L _ y w).mono ?_).law) (hA _) _)) _)) _)
  · rcases y with y | y
    exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial]
  · have away (y : Op F ⊕ Prim Γ) := base ((calls_compiling (b := b) (t := t) L x.2 y z).mono (one_mul _).le)
    rcases y with (y | y) | y
    · exact away (.inl y)
    · cases y with
      | toss y =>
        refine Prog.Calls.map ?_
        rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact tabs _ _
        rw [tossingParts]
        split
        · exact (base (calls_move _ (n := t.toNat) le_rfl)).bind_le (b := 0) (fun _ => (base (calls_move .look le_rfl)).bind_le
            (b := 0) (fun _ _ _ => tabs _ _) le_rfl) le_rfl
        · exact tabs _ _
      | _ => exact away (.inr _)
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rcases y with y | y
    exacts [ho y, Nat.zero_le _]
/-- Half of the names have no trapdoor. -/
theorem half_names (T : ℕ) : ((Finset.univ : Finset (Fin (T * (128 * 2)))) \ Finset.univ.filter fun x : Fin (T * (128 * 2)) =>
    x.modNat.modNat = 1).card ≤ T * 128 := by
  refine (Finset.card_le_card (t := (Finset.univ : Finset (Fin T × Fin 128)).image fun x =>
    finProdFinEquiv (x.1, finProdFinEquiv (x.2, (0 : Fin 2)))) fun y hy => ?_).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨⟨a, z⟩, rfl⟩ := (finProdFinEquiv (m := T) (n := 128 * 2)).surjective y
  obtain ⟨⟨k, b⟩, rfl⟩ := (finProdFinEquiv (m := 128) (n := 2)).surjective z
  have e1 : (finProdFinEquiv (a, finProdFinEquiv (k, b))).modNat = finProdFinEquiv (k, b) :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, finProdFinEquiv (k, b)))
  have e2 : (finProdFinEquiv (k, b)).modNat = b := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, b))
  rw [Finset.mem_sdiff, Finset.mem_filter, e1, e2] at hy
  have hb : b = 0 := by have := hy.2; fin_cases b <;> simp_all
  exact Finset.mem_image.2 ⟨(a, k), Finset.mem_univ _, by rw [hb]⟩
set_option exponentiation.threshold 600 in
theorem guesses_le {G : Setup} {Γ : Suite G} {m q : ℕ} (hT : Fintype.card Γ.Tag = 2 ^ 256) (hm : m ≤ 2 ^ 72) (hq : q ≤ 2 ^ 190) :
    guesses Γ m q ≤ 1 / 2 ^ 129 := by
  have m' : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hm
  have q' : (q : ℝ) ≤ 2 ^ 190 := by exact_mod_cast hq
  rw [guesses, hT]
  refine le_trans (b := 256 * 2 ^ 72 / ((2 ^ 256 : ℕ) : ℝ) + 6 * (2 ^ 190 + 520 * 2 ^ 72 : ℝ) ^ 2 / 2 ^ 512) (by gcongr) (by norm_num)
end MoulinBlock.EngineWire.Join
