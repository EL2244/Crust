import Model.SKC.Walk
import Model.AX.Game
/-! New tags and stored shares come from the party that acts. -/
namespace E2E.AS.Wk
open MM Classical Skel E2E E2E.RO E2E.SK
open E2E.SR (step_alone_inv)
open E2E.SKC (Eq2 pk_unseal pk_phase pk_check pk_free pk_hear)
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {s₀ s t : RWorld K} {h : Nat} {P : RProc K} {rid : Y} {A : Party → Prop}

def New (A : Party → Prop) (s t : RWorld K) : Prop :=
  (∀ hd rid i n th, .tagged hd rid i n th ∈ t.log → .tagged hd rid i n th ∈ s.log ∨
    ∃ P ∈ t.procs, P.hd = hd ∧ P.rid = some rid ∧ P.th = th ∧ (P.dead = false ∧ A P.p) ∧ (P.cs ≠ none ∨ P.t.dead P.i = false)) ∧
  ∀ p, ∀ d ∈ t.disk p, d ∈ s.disk p ∨ A p ∧ ∃ hd rid i n, .tagged hd rid i n d.name ∈ t.log ∧ .wrote hd p d.key ∈ t.log
abbrev NW (A : Party → Prop) (s : RWorld K) (T : RP K) : Prop := All (fun r => New A s r.2) T
theorem kept (e : Eq2 s t) : New A s t := ⟨fun _ _ _ _ _ m => .inl (e.2 _ _ _ _ _ m), fun _ _ m => .inl (e.1 ▸ m)⟩
theorem nw_ite {c : Prop} [Decidable c] {a b : RP K} (ha : NW A s a) (hb : NW A s b) : NW A s (if c then a else b) := by split <;> assumption
theorem nw_map {α : Type} (X : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, New A s (f x).2) : NW A s (X.map f) := All.bind' _ hf
theorem nw_emit (lt : h < s.procs.length) (a : P.rid = some rid) (b : P.dead = false ∧ A P.p) (c : P.cs ≠ none ∨ P.t.dead P.i = false)
    (hl : ∀ hd rid i n th, .tagged hd rid i n th ∈ s.log → .tagged hd rid i n th ∈ s₀.log)
    (hd : ∀ p, ∀ d ∈ s.disk p, d ∈ s₀.disk p ∨ (p = P.p ∧ d.name = P.th ∧ .wrote P.hd p d.key ∈ s.log)) (m hs) : NW A s₀ (emit U s h P rid m hs) :=
  All.bind' _ fun _ => nw_map _ fun r => ⟨fun _ _ _ _ _ q => (List.mem_cons.1 q).elim
    (fun e => by cases e; exact .inr ⟨_, List.mem_of_getElem? (List.getElem?_set_self lt), rfl, a, rfl, b, c⟩) fun e => .inl (hl _ _ _ _ _ e),
    fun p d q => (hd p d q).imp_right fun ⟨e1, e2, e3⟩ => ⟨e1 ▸ b.2, P.hd, rid, P.i, P.round + 1, e2 ▸ List.mem_cons_self, List.mem_cons_of_mem _ e3⟩⟩
section
variable (e : Eq2 s₀ s)
include e
theorem nw_put (Q : RProc K) : New A s₀ (s.put h Q) := kept (t := s.put h Q) e
theorem nw_refuse (j) : NW A s₀ (rrefuse s h P j) := nw_put e _
theorem nw_onOk {v} {k : (Id → Vec) → RP K} (hk : ∀ v, NW A s₀ (k v)) : NW A s₀ (ronOk s h P v k) := by
  unfold ronOk; split
  · exact nw_refuse e _
  · exact nw_refuse e _
  · exact hk _
theorem nw_receive {x sum rc} {k : Common → Y → RP K} (hk : ∀ c th, NW A s₀ (k c th)) : NW A s₀ (receive U s h P x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => nw_ite (nw_refuse e _) (All.bind' _ fun _ => hk _ _)
theorem nw_echo {th nm sent len x} {k : (Id → Vec) → RP K} (hk : ∀ v, NW A s₀ (k v)) : NW A s₀ (echoIn U s h P th nm sent len x k) :=
  All.bind' _ fun _ => nw_ite (nw_refuse e _) (nw_onOk e hk)
theorem nw_spread {th nm sent x} {k : (Id → Vec) → RP K} (hk : ∀ v, NW A s₀ (k v)) : NW A s₀ (spreadIn U s h P th nm sent x k) :=
  All.bind' _ fun _ => nw_ite (nw_refuse e _) (nw_onOk e hk)
theorem nw_last (x sum rc) : NW A s₀ (rlast U s h P x sum rc) := by
  refine nw_receive e fun _ _ => nw_echo e fun _ => ?_
  split
  · exact kept e
  · exact All.fail _
theorem nw_begin (cs k ms I M) : NW A s₀ (rbegin U E s h P rid cs k ms I M) :=
  nw_ite (kept e) (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => 
    nw_map _ fun _ => kept ⟨e.1, fun _ _ _ _ _ m => e.2 _ _ _ _ _ (by dsimp only at m; simpa using m)⟩)
theorem nw_hello (p hd name per seed) : NW A s₀ (rhello U s p hd name per seed) :=
  All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => nw_map _ fun _ => kept e
variable (lt : h < s.procs.length) (a : P.rid = some rid) (b : P.dead = false ∧ A P.p)
include lt a b
theorem nw_send (c : P.cs ≠ none ∨ P.t.dead P.i = false) (m hs) : NW A s₀ (emit U s h P rid m hs) :=
  nw_emit lt a b c e.2 (fun _ _ q => .inl (e.1 ▸ q)) m hs
theorem nw_write (c : P.cs ≠ none) (k d) : NW A s₀ (rwrite U s h P rid k d) := by
  refine All.bind' _ fun _ => nw_emit (by exact lt) (by exact a) (by exact b) (.inl (by exact c)) (fun _ _ _ _ _ q => ?_) (fun p d q => ?_) _ _
  · rcases List.mem_cons.1 q with g | g
    · cases g
    · exact e.2 _ _ _ _ _ g
  · dsimp only at q ⊢; unfold upd at q; split at q
    · rename_i g; subst g
      exact (List.mem_cons.1 q).elim (fun g => .inr (by rw [g]; exact ⟨rfl, rfl, List.mem_cons_self⟩)) fun g => .inl (e.1 ▸ g)
    · exact .inl (e.1 ▸ q)
theorem nw_passed (c : P.cs ≠ none) (cs first) : NW A s₀ (rpassed U cap E s h P rid cs first) := by
  unfold rpassed; split
  · exact nw_ite (All.fail _) (nw_send (by exact e) (by exact lt) (by exact a) (by exact b) (.inl (by exact c)) _ _)
  · exact nw_ite (All.fail _) (All.bind' _ fun _ => nw_send (by exact e) (by exact lt) (by exact a) (by exact b) (.inl (by exact c)) _ _)
  · split
    · exact nw_write e lt a b c _ _
    · exact All.fail _
theorem nw_keygen (cs x sum rc) : NW A s₀ (rkeygen U E s h P rid cs x sum rc) :=
  have go : ∀ cs' th v m, NW A s₀ (emit U s h { P with cs := some cs', th := th, sent := v } rid m []) := fun _ _ _ _ =>
    nw_send e lt (by exact a) (by exact b) (.inl (Option.some_ne_none _)) _ _
  nw_ite (nw_last e _ _ _) (nw_receive e fun _ _ => nw_ite (nw_ite (nw_refuse e _) (All.bind' _ fun _ => go ..))
    (nw_ite (nw_echo e fun _ => All.bind' _ fun _ => All.bind' _ fun _ => go ..)
      (nw_ite (nw_spread e fun _ => All.bind' _ fun _ => go ..)
        (nw_echo e fun _ => nw_ite (nw_refuse e _) (nw_write e lt (by exact a) (by exact b) (Option.some_ne_none _) _ _)))))
theorem nw_batch (cs x sum rc) : NW A s₀ (rbatch U s h P rid cs x sum rc) :=
  nw_ite (kept e) (nw_receive e fun _ _ => nw_ite (nw_spread e fun _ => All.bind' _ fun _ =>
    nw_send e lt (by exact a) (by exact b) (.inl (Option.some_ne_none _)) _ _) (nw_echo e fun _ => nw_put e _))
attribute [local irreducible] Par.step in
theorem nw_run (x sum rc) : NW A s₀ (rrun U cap E s h P rid x sum rc) := by
  refine nw_ite (kept e) (nw_receive e fun _ _ => nw_ite (nw_refuse e _) (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_))
  dsimp only
  split
  · rename_i m q
    refine All.bind' _ fun _ => nw_send e lt (by exact a) (by exact b) (.inr ?_) _ _
    obtain ⟨J, _, td, _, _, em⟩ := step_alone_inv _ _ _ (fun g => by rw [q] at g; cases g) fun j g => by rw [q] at g; cases g
    dsimp only; rw [em]; unfold Par.emit; dsimp only; split <;> exact td
  · exact nw_passed e lt (by exact a) (by exact b) (Option.some_ne_none _) _ _
  · exact nw_put e _
  · exact nw_put e _
end

attribute [local irreducible] Par.step in
theorem nw_step (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) (hA : ∀ p, AX.partySlot s q = some p → A p) : NW A s (rstep U cap E np named s q) := by
  have e := Eq2.refl s
  cases q with
  | first h ns cts rc =>
    simp only [rstep]; split
    · refine nw_ite (kept e) (All.bind' _ fun u => ?_)
      split
      · exact nw_refuse e _
      · refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
        dsimp only; split
        · exact kept e
        · exact All.fail _
    · exact (kept e)
  | hash x => exact nw_map _ fun _ => (kept e)
  | ro c => exact nw_map _ fun _ => (kept e)
  | ek p => exact nw_map _ fun _ => (kept e)
  | setEk p a => simp only [rstep]; split <;> exact kept e
  | okRun p a => exact kept e
  | approve p a => exact nw_ite (kept e) (kept ⟨rfl, fun _ _ _ _ _ m => (List.mem_cons.1 m).resolve_left nofun⟩)
  | withdraw p a => exact kept e
  | task p hd name per seed =>
    refine nw_ite (kept e) (nw_ite (All.fail _) (nw_ite (nw_hello e _ _ _ _ _) ?_))
    split
    · exact nw_hello (by exact e) _ _ _ _ _
    · exact (kept e)
  | drop h => simp only [rstep]; split; exact nw_put e _; exact (kept e)
  | copy h => simp only [rstep]; split; exact nw_ite (All.fail _) (kept e); exact (kept e)
  | handed h t =>
    simp only [rstep]; split
    · exact nw_ite (kept e) (nw_ite (kept e) (All.bind' _ fun _ => nw_refuse e _))
    · exact (kept e)
  | fin h =>
    simp only [rstep]; split
    · split
      · exact nw_ite (kept e) (All.bind' _ fun _ => nw_map _ fun _ =>
          kept ⟨rfl, fun _ _ _ _ _ m => (List.mem_cons.1 m).resolve_left nofun⟩)
      · exact (kept e)
    · exact (kept e)
  | reply h x sum rc =>
    simp only [rstep]; split
    · rename_i P hP
      have lt := (List.getElem?_eq_some_iff.1 hP).1
      have g := hA P.p (by simp only [AX.partySlot, hP]; rfl)
      split
      · rename_i a b _; exact nw_run e lt b ⟨a, g⟩ _ _ _
      · rename_i a b _
        split
        · exact nw_keygen e lt b ⟨a, g⟩ _ _ _ _
        · exact nw_batch e lt b ⟨a, g⟩ _ _ _ _
        · exact nw_last e _ _ _
      · exact (kept e)
    · exact (kept e)
  | request h ms I M =>
    simp only [rstep]; split
    · split
      · exact nw_begin e _ _ _ _ _
      · exact (kept e)
    · exact (kept e)
  | «unseal» h t tags => exact pk_unseal (p := New A s) np named (kept e) _ _
  | phase h t x sum lk => exact pk_phase (p := New A s) np named (kept e) (nw_put e) _ _ _ _
  | check h t j ys => exact pk_check (p := New A s) np named (kept e) _ _ _
  | free h t j b x => exact pk_free (p := New A s) np named (kept e) (nw_put e) _ _ _ _
  | hear a nm x => exact pk_hear (p := New A s) np named (kept e) _ _ _

end E2E.AS.Wk
