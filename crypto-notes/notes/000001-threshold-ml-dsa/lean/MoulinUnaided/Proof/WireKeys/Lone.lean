import MoulinUnaided.Proof.WireKeys.Started
import MoulinUnaided.Proof.Controls.WireTop
/-! # A key generation with one honest party reads no key of an honest pair -/
noncomputable section
namespace MoulinUnaided.Controls.Wire
open Classical Function Common Common.Channels Common.Threshold Suite Many Finset WireKeys
open Moulin.IdealSigner (Oracle)
variable {f : Functions} {α β : Type} {n : ℕ}

def Close (a : rounds.At) : Prop := a.2 = {0, 1} ∧ rounds.watchers a.1 = {0, 1}
def Near : (suite f).Proof → Prop | .none => True | .commitments a .. | .openings a .. | .passed a .. => Close a
/-- Only party 0 takes steps, in the key generation of parties 0 and 1. -/
def Tame : Move (Real (protocol caps) (suite f)) → Prop
  | .step i _ (.inl c) => i = 0 ∧ c = .keygen (com 0) (.keygen 0)
  | .step i _ (.inr x) => i = 0 ∧ Near x.2
  | _ => True
def Keying (m : Machine) : Prop := ∀ n ρ, m.runs n = some ρ → ∃ sid L, ρ = .keying sid gen L
def Fine : ((Oracle ⊕ Ask) ⊕ Act rounds Val Moulin.F) → Prop | .inr (.send a _) | .inr (.commit a _) => Close a | _ => True
abbrev Alone (p : Machine.Result) : Prop := Twin Fine (fun _ _ => True) (fun r r' => r = r' ∧ Keying r.2) p p
theorem Keying.set {m : Machine} (K : Keying m) (ρ : Option Run) (h : ∀ x, ρ = some x → ∃ sid L, x = .keying sid gen L) : Keying (m.set n ρ) :=
  fun k x e => by
    by_cases c : k = n
    · subst c; exact h x (by simpa [Machine.set] using e)
    · exact K k x ((update_of_ne c ..).symm.trans e)
theorem alone_keying {m : Machine} (K : Keying m) (sid L) : Alone (m.keying 0 n sid gen L) := by
  have next := K.set (n := n) (Run.keying sid gen L) fun _ e => ⟨_, _, (Option.some.inj e).symm⟩
  have q {m : Machine} (K : Keying m) : Alone m.quiet := .ret ⟨rfl, K⟩
  have a {y} (l : Fine (.inr y)) {k : y.Ans → Machine.Result} (h : ∀ r, Alone (k r)) : Alone (act y >>= k) := by
    refine .ask _ l fun r _ => ?_; exact h r
  have o {z} {k : z.Answer → Machine.Result} (h : ∀ r, Alone (k r)) : Alone (ora z >>= k) := by
    refine .ask _ trivial fun r _ => ?_; exact h r
  have i {c : Prop} [Decidable c] {p p'} (d : Alone p) (d' : Alone p') : Alone (if c then p else p') := by split_ifs; exacts [d, d']
  have c {L} : Close (Place.at ⟨sid, gen, none, L⟩) := ⟨rfl, rfl⟩
  unfold Machine.keying; dsimp only
  split
  · exact a (by exact c) fun _ => q next
  · exact a (by exact c) fun _ => q next
  · exact a (by exact c) fun _ => q next
  · exact a (y := .release _) trivial fun _ => i (q next) (q K)
  · exact a (y := .passes _) trivial fun _ => i (o fun _ => o fun _ => a (by exact c) fun _ => .ret ⟨rfl, next⟩) (q K)
  · exact o fun _ => o fun _ => a (by exact c) fun _ => q next
  · exact a (y := .passes _) trivial fun _ => i (o fun _ => i (.ret ⟨rfl, K.set none nofun⟩) (q K)) (q K)
  · exact q K
theorem alone_step {m : Machine} (K : Keying m) (x) (h : ∀ c, x = .inl c → c = .keygen (com 0) (.keygen 0)) : Alone (m.step 0 n x) := by
  cases x with
  | inl c =>
    cases h c rfl
    refine .ask _ trivial fun r _ => ?_
    cases r
    · exact .ret ⟨rfl, K⟩
    · rename_i v; exact alone_keying (m := { m with got := update m.got 0 (update (m.got 0) false v) }) K 0 []
  | inr y =>
    simp only [Machine.step]
    cases e : m.runs n with
    | none => exact .ret ⟨rfl, K⟩
    | some ρ => obtain ⟨_, _, rfl⟩ := K _ _ e; exact alone_keying K ..
def Spoken (e : (suite f).Proof) : Act rounds Val Moulin.F → Prop
  | .send a _ | .commit a _ | .release a | .passes a => Close a
  | .follow _ => True
theorem acts_close {ok e} (ne : Near (f := f) e) {p : Machine.Result} (h : Alone p) (t) (ht : ∀ y ∈ t, Spoken e y) :
    Leaves (fun r => Keying r.1.2 ∧ ∀ y ∈ r.2, Spoken e y) (p.serve ((protocol caps).inStep (suite f) (RO' := OpenedAns (τ := τ) Oracle.Answer (suite f)) oraL ok e) t) := by
  suffices ∀ p p' : Machine.Result, Twin Fine (fun _ _ => True) (fun r r' => r = r' ∧ Keying r.2) p p' → ∀ t, (∀ y ∈ t, Spoken e y) → Leaves (fun r => Keying r.1.2 ∧
    ∀ y ∈ r.2, Spoken e y) (Prog.serve ((protocol caps).inStep (suite f) (RO' := OpenedAns (τ := τ) Oracle.Answer (suite f)) oraL ok e) p t) from this _ _ h t ht
  intro p p' h
  induction h with
  | ret h => exact fun t ht => ⟨h.2, ht⟩
  | draw d _ ih => exact fun t ht c => ih c t ht
  | ask x l _ ih =>
    intro t ht
    have more {y} (c : Spoken e y) : ∀ z ∈ t ++ [y], Spoken e z := fun z m => (List.mem_append.1 m).elim (ht z) fun m => List.mem_singleton.1 m ▸ c
    rcases x with (x | x) | x
    · exact fun r => ih r trivial t ht
    · exact fun r => ih r trivial t ht
    · refine ih _ trivial _ ?_
      cases x <;> simp only [Suite.answer]
      case release => split_ifs with c; exacts [more (by cases e <;> cases c.2.1; exact ne), ht]
      case passes => split_ifs with c; exacts [more (by cases e <;> cases c.2 <;> exact ne), ht]
      all_goals exact more l
/-- A stream with a peer other than party 1. -/
def far : (suite f).Prim → Bool | .stream j _ => decide (j ≠ 1) | _ => false
theorem peers_near (x : ℕ → (suite f).Input) (g : ℕ → (suite f).Stream → β) :
    ((((({0, 1} : Finset ℕ)).erase 0).sort (· ≤ ·)).mapM fun j => g j <$> Suite.stream j (x j)).Calls far 0 := by
  rw [show ({0, 1} : Finset ℕ) = {0, 0 + 1} from rfl, sort_erase]; exact ⟨le_rfl, fun _ => trivial⟩
theorem hear_near {l e} (ne : Near (f := f) e) : (hear 0 l e).Calls far 0 := by
  have t {lab a h tags} (c : Close a) : (tagged (Γ := suite f) 0 lab (a, h) tags).Calls far 0 := by
    unfold tagged; rw [show (a, h).1.2 = _ from c.1]; exact (peers_near ..).map
  cases e <;> simp only [hear]
  · trivial
  · split; exacts [.ite trivial (.bind (t ne) fun _ => .pure _ 0), trivial]
  · split
    · refine .ite trivial (.bind_le (b := 0) (t ne) (fun _ => .bind_le (calls_mapM (k := 0) (fun _ => ?_) _) (fun _ => .pure _ 0) (by simp)) le_rfl)
      exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  · exact .ite trivial (t ne).map
theorem emit_near {l e y} (c : Spoken (f := f) e y) : (emit 0 n e l y).Calls far 0 := by
  have z {M : Type} [AddCommGroup M] {read : (suite f).Stream → M} {lab v} : (zeroShare (Γ := suite f) 0 read lab v {0, 1}).Calls far 0 := (peers_near ..).map
  have t {lab v} : (tagsTo (Γ := suite f) 0 lab v {0, 1}).Calls far 0 := peers_near ..
  cases y <;> simp only [emit]
  · rw [c.1]; exact .ite z.map trivial
  · rw [c.1]; exact .ite (.bind_le z (b := 0) (fun _ _ => by exact ⟨le_rfl, fun _ => (t.bind fun _ => .pure _ 0 :)⟩) le_rfl) trivial
  · split; exacts [by rw [c.1]; exact t.map, trivial]
  · have w := c.2; dsimp only at w; rw [w]; exact .ite t.map trivial
  · trivial
theorem emitAll_near {e} (L : List (Act rounds Val Moulin.F)) (h : ∀ y ∈ L, Spoken (f := f) e y) (l) : (emitAll (emit 0 n e) L l).Calls far 0 := by
  induction L generalizing l with
  | nil => trivial
  | cons y L ih => exact .bind (emit_near (h y List.mem_cons_self)) fun _ => .bind (ih (fun z m => h z (List.mem_cons_of_mem _ m)) _) fun _ => .pure _ 0
def farther : Opened (τ := τ) Oracle (suite f) ⊕ Ask ⊕ (suite f).Prim → Bool | .inl (.inr _) => true | .inr (.inr y) => far y | _ => false
theorem open_lone {win} {A : Adversary (Real (protocol caps) (suite f)) α} (hA : ∀ w, (A w).Calls (¬ Tame ·) 0) :
    (openGame (model caps) {1, 3} win A).Calls Sum.isRight 0 := by
  have code {β : Type} {p : (suite f).Code β} (h : p.Calls far 0) : ((protocol caps).code (suite f) (RO' := OpenedAns (τ := τ) Oracle.Answer (suite f)) p).Calls farther 0 :=
    Prog.Calls.via (o := far) (k := 1) (fun y => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h
  have move (x : Move (Real (protocol caps) (suite f))) (g : Config (OpenS (protocol caps) (suite f))) (t : Tame x) (I : g.log.Corrupt 1 ∧ Keying (g.state 0).1) :
      ((carry x).serve (wired (model caps)).answer g).Calls Sum.isRight 0 ∧
      Leaves (fun r => r.2.log.Corrupt 1 ∧ Keying (r.2.state 0).1) ((carry x).serve (wired (model caps)).answer g) := by
    rcases x with x | ⟨i, k, x⟩ | i | ⟨c, x⟩
    · exact ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => I⟩
    · have : i = 0 ∧ Near (x.elim (fun _ => .none) (·.2)) ∧ ∀ c, x.map id (·.1) = .inl c → c = .keygen (com 0) (.keygen 0) := by
        cases x; exacts [⟨t.1, trivial, fun _ e => Sum.inl.inj e ▸ t.2⟩, ⟨t.1, t.2, nofun⟩]
      obtain ⟨rfl, ne, cmd⟩ := this
      have acts (ok) := acts_close (ok := ok) ne (alone_step (n := k) I.2 _ cmd) [] nofun
      have inner (ok e t) : (((g.state 0).1.step 0 k (x.map id (·.1))).serve ((protocol caps).inStep (suite f) (RO' := OpenedAns (τ := τ) Oracle.Answer (suite f)) oraL ok e) t).Calls farther 0 :=
        Prog.Calls.serve (o := fun _ => false) (k := 0) (fun y _ => by
          rcases y with (y | y) | y; exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial]) (.none _ 0) t
      rw [carry_step (τ := τ), Model.answer]
      split_ifs
      swap; · exact ⟨trivial, I⟩
      refine ⟨.sample_bind fun c => Prog.Calls.bind_le (Prog.Calls.serve (o := farther) (k := 1) (m := 0) (fun y z => ?_) (.bind (code (hear_near ne)) fun r =>
        calls_then (b := 0) (inner _ _ _) (acts _) fun y hy => .bind (code (emitAll_near _ hy.2 _)) fun _ => .pure _ 0) _) (fun _ => .pure _ 0) le_rfl,
        fun c => (WireKeys.leaves_serve (P := fun r : _ × Machine × (suite f).Local => Keying r.2.1) ((Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun r _ => (acts _).bind fun y hy =>
          (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun _ _ => by exact hy.1) _ _).bind fun r h => ⟨List.mem_cons_of_mem _ I.1, by simpa using h⟩⟩
      rcases y with (y | y) | y | y
      exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, (calls_ideal _ _ (.inl y) z).1, by
        by_cases e : ∃ x, y = .stream 1 x
        · obtain ⟨x, rfl⟩ := e
          show Prog.Calls _ (_ <$> Suite.serve _ _ _ _ _) _
          simp only [Suite.serve, if_pos I.1]; split_ifs <;> trivial
        · refine (calls_ideal _ _ (.inr y) z).1.mono ?_
          cases y
          · rename_i j x; have : j ≠ 1 := fun c => e ⟨x, c ▸ rfl⟩; simp [reads, farther, far, this]
          all_goals exact le_rfl]
    · exact ⟨trivial, I⟩
    · rw [carry_ideal (τ := τ), Model.answer]
      split_ifs with h
      exacts [⟨((calls_ideal _ _ x _).2 h).map, Leaves.map _ (Leaves.of_forall (fun _ => I) _)⟩, ⟨trivial, I⟩]
  have run (p : Prog (Move (Real (protocol caps) (suite f))) Move.Reply α) (c : p.Calls (¬ Tame ·) 0) (g) (I : g.log.Corrupt 1 ∧ Keying (g.state 0).1) :
      (p.serve (fun x g => (carry x).serve (wired (ora := oraL) (src := openSrc) (model caps)).answer g) g).Calls Sum.isRight 0 := by
    induction p generalizing g with
    | ret => trivial
    | draw d k ih => exact fun b => ih b (c b) g I
    | ask x k ih =>
      have t : Tame x := by simpa using c.1
      exact calls_then (b := 0) (move x g t I).1 (move x g t I).2 fun r I => ih _ (by simpa [t] using c.2 r.1) _ I
  refine Prog.Calls.bind_le (a := 0) (b := 0) (fun s => ?_) (fun _ => calls_oraL (τ := τ) _) le_rfl
  show Prog.Calls _ (Prog.serve _ _ _) _
  rw [serve_via]
  exact run _ (hA _) _ ⟨by simp [Log.Corrupt], nofun⟩
end MoulinUnaided.Controls.Wire
