import Model.SK.Rid
import Model.SR.LocalB
import Model.SR.LocalC
namespace E2E.SKC
open MM Classical Skel E2E E2E.RO E2E.SK E2E.SR
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {s₀ s t : RWorld K} {h : Nat} {P : RProc K} {rid : Y}

def New (s t : RWorld K) : Prop :=
  (∀ hd rid i n th, .tagged hd rid i n th ∈ t.log → .tagged hd rid i n th ∈ s.log ∨
    ∃ P ∈ t.procs, P.hd = hd ∧ P.rid = some rid ∧ P.th = th ∧ P.dead = false ∧ (P.cs ≠ none ∨ P.t.dead P.i = false)) ∧
  ∀ p, ∀ d ∈ t.disk p, d ∈ s.disk p ∨ ∃ hd rid i n, .tagged hd rid i n d.name ∈ t.log ∧ .wrote hd p d.key ∈ t.log
abbrev NW (s : RWorld K) (T : RP K) : Prop := All (fun r => New s r.2) T
def Eq2 (s t : RWorld K) : Prop := t.disk = s.disk ∧ ∀ hd rid i n th, .tagged hd rid i n th ∈ t.log → .tagged hd rid i n th ∈ s.log
theorem Eq2.new (e : Eq2 s t) : New s t := ⟨fun _ _ _ _ _ m => .inl (e.2 _ _ _ _ _ m), fun _ _ m => .inl (e.1 ▸ m)⟩
theorem Eq2.refl (s : RWorld K) : Eq2 s s := ⟨rfl, fun _ _ _ _ _ m => m⟩
theorem nw_ite {c : Prop} [Decidable c] {a b : RP K} (ha : NW s a) (hb : NW s b) : NW s (if c then a else b) := by split <;> assumption
theorem nw_map {α : Type} (X : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, New s (f x).2) : NW s (X.map f) := All.bind' _ hf
theorem nw_emit (lt : h < s.procs.length) (a : P.rid = some rid) (b : P.dead = false) (c : P.cs ≠ none ∨ P.t.dead P.i = false)
    (hl : ∀ hd rid i n th, .tagged hd rid i n th ∈ s.log → .tagged hd rid i n th ∈ s₀.log)
    (hd : ∀ p, ∀ d ∈ s.disk p, d ∈ s₀.disk p ∨ (d.name = P.th ∧ .wrote P.hd p d.key ∈ s.log)) (m hs) : NW s₀ (emit U s h P rid m hs) :=
  All.bind' _ fun _ => nw_map _ fun r => ⟨fun _ _ _ _ _ q => (List.mem_cons.1 q).elim
    (fun e => by cases e; exact .inr ⟨_, List.mem_of_getElem? (List.getElem?_set_self lt), rfl, a, rfl, b, c⟩) fun e => .inl (hl _ _ _ _ _ e),
    fun p d q => (hd p d q).imp_right fun e => ⟨P.hd, rid, P.i, P.round + 1, e.1 ▸ List.mem_cons_self, List.mem_cons_of_mem _ e.2⟩⟩
section
variable (e : Eq2 s₀ s)
include e
theorem nw_put (Q : RProc K) : New s₀ (s.put h Q) := Eq2.new (t := s.put h Q) e
theorem nw_refuse (j) : NW s₀ (rrefuse s h P j) := nw_put e _
theorem nw_onOk {v} {k : (Id → Vec) → RP K} (hk : ∀ v, NW s₀ (k v)) : NW s₀ (ronOk s h P v k) := by
  unfold ronOk; split
  · exact nw_refuse e _
  · exact nw_refuse e _
  · exact hk _
theorem nw_receive {x sum rc} {k : Common → Y → RP K} (hk : ∀ c th, NW s₀ (k c th)) : NW s₀ (receive U s h P x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => nw_ite (nw_refuse e _) (All.bind' _ fun _ => hk _ _)
theorem nw_echo {th nm sent len x} {k : (Id → Vec) → RP K} (hk : ∀ v, NW s₀ (k v)) : NW s₀ (echoIn U s h P th nm sent len x k) :=
  All.bind' _ fun _ => nw_ite (nw_refuse e _) (nw_onOk e hk)
theorem nw_spread {th nm sent x} {k : (Id → Vec) → RP K} (hk : ∀ v, NW s₀ (k v)) : NW s₀ (spreadIn U s h P th nm sent x k) :=
  All.bind' _ fun _ => nw_ite (nw_refuse e _) (nw_onOk e hk)
theorem nw_last (x sum rc) : NW s₀ (rlast U s h P x sum rc) := by
  refine nw_receive e fun _ _ => nw_echo e fun _ => ?_
  split
  · exact Eq2.new e
  · exact All.fail _
theorem nw_begin (cs k nm I M) : NW s₀ (rbegin U E s h P rid cs k nm I M) :=
  All.bind' _ fun _ => nw_ite e.new (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ =>
    nw_map _ fun _ => Eq2.new ⟨e.1, fun _ _ _ _ _ m => e.2 _ _ _ _ _ (by dsimp only at m; split at m <;> simpa using m)⟩)
theorem nw_online (cs k nm t φ x sum) : NW s₀ (ronline U E s h P cs k nm t φ x sum) := by
  unfold ronline
  refine nw_ite e.new (All.bind' _ fun _ => nw_ite (nw_put e _) (nw_ite (All.bind' _ fun _ => nw_ite (nw_refuse e _)
    (nw_echo e fun _ => All.bind' _ fun o => ?_)) (nw_echo e fun _ => nw_map _ fun _ => nw_put e _)))
  cases o with
  | none => exact nw_put e _
  | some L => exact All.bind' _ fun _ => nw_map _ fun _ => nw_put e _
theorem nw_free (t φ j x) : NW s₀ (rfree s h P t φ j x) := nw_ite (nw_put e _) (nw_ite e.new (nw_ite (nw_put e _) (nw_refuse e _)))
theorem nw_hello (p hd name per seed) : NW s₀ (rhello U s p hd name per seed) :=
  All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => nw_map _ fun _ => Eq2.new e
variable (lt : h < s.procs.length) (a : P.rid = some rid) (b : P.dead = false)
include lt a b
theorem nw_send (c : P.cs ≠ none ∨ P.t.dead P.i = false) (m hs) : NW s₀ (emit U s h P rid m hs) :=
  nw_emit lt a b c e.2 (fun _ _ q => .inl (e.1 ▸ q)) m hs
theorem nw_write (c : P.cs ≠ none) (k d) : NW s₀ (rwrite U s h P rid k d) := by
  refine All.bind' _ fun _ => nw_emit (by exact lt) (by exact a) (by exact b) (.inl (by exact c)) (fun _ _ _ _ _ q => ?_) (fun p d q => ?_) _ _
  · rcases List.mem_cons.1 q with g | g
    · cases g
    · exact e.2 _ _ _ _ _ g
  · dsimp only at q ⊢; unfold upd at q; split at q
    · rename_i g; subst g
      exact (List.mem_cons.1 q).elim (fun g => .inr (by rw [g]; exact ⟨rfl, List.mem_cons_self⟩)) fun g => .inl (e.1 ▸ g)
    · exact .inl (e.1 ▸ q)
theorem nw_passed (c : P.cs ≠ none) (cs first) : NW s₀ (rpassed U cap E s h P rid cs first) := by
  unfold rpassed; split
  · exact nw_ite (All.fail _) (nw_send (by exact e) (by exact lt) (by exact a) (by exact b) (.inl (by exact c)) _ _)
  · exact nw_ite (All.fail _) (All.bind' _ fun _ => nw_send (by exact e) (by exact lt) (by exact a) (by exact b) (.inl (by exact c)) _ _)
  · split
    · exact nw_write e lt a b c _ _
    · exact All.fail _
theorem nw_keygen (cs x sum rc) : NW s₀ (rkeygen U E s h P rid cs x sum rc) :=
  have go : ∀ cs' th v m, NW s₀ (emit U s h { P with cs := some cs', th := th, sent := v } rid m []) := fun _ _ _ _ =>
    nw_send e lt (by exact a) (by exact b) (.inl (Option.some_ne_none _)) _ _
  nw_ite (nw_last e _ _ _) (nw_receive e fun _ _ => nw_ite (nw_ite (nw_refuse e _) (All.bind' _ fun _ => go ..))
    (nw_ite (nw_echo e fun _ => All.bind' _ fun _ => All.bind' _ fun _ => go ..)
      (nw_ite (nw_spread e fun _ => All.bind' _ fun _ => go ..)
        (nw_echo e fun _ => nw_ite (nw_refuse e _) (nw_write e lt (by exact a) (by exact b) (Option.some_ne_none _) _ _)))))
theorem nw_batch (cs x sum rc) : NW s₀ (rbatch U s h P rid cs x sum rc) :=
  nw_ite e.new (nw_receive e fun _ _ => nw_ite (nw_spread e fun _ => All.bind' _ fun _ =>
    nw_send e lt (by exact a) (by exact b) (.inl (Option.some_ne_none _)) _ _) (nw_echo e fun _ => nw_put e _))
attribute [local irreducible] Par.step in
theorem nw_run (x sum rc) : NW s₀ (rrun U cap E s h P rid x sum rc) := by
  refine nw_ite e.new (nw_receive e fun _ _ => nw_ite (nw_refuse e _) (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_))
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
theorem nw_step (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) : NW s (rstep U cap E np named s q) := by
  have e := Eq2.refl s
  cases q with
  | first h ns cts rc =>
    simp only [rstep]; split
    · refine nw_ite e.new (All.bind' _ fun u => ?_)
      split
      · exact nw_refuse e _
      · refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
        dsimp only; split
        · exact Eq2.new e
        · exact All.fail _
    · exact e.new
  | hash x => exact nw_map _ fun _ => e.new
  | ro c => exact nw_map _ fun _ => e.new
  | ek p => exact nw_map _ fun _ => e.new
  | setEk p a => simp only [rstep]; split <;> exact Eq2.new e
  | okRun p a => exact Eq2.new e
  | approve p a => exact nw_ite e.new (Eq2.new ⟨rfl, fun _ _ _ _ _ m => (List.mem_cons.1 m).resolve_left nofun⟩)
  | withdraw p a => exact Eq2.new e
  | task p hd name per seed =>
    refine nw_ite e.new (nw_ite (All.fail _) (nw_ite (nw_hello e _ _ _ _ _) ?_))
    split
    · exact nw_hello (by exact e) _ _ _ _ _
    · exact e.new
  | drop h => simp only [rstep]; split; exact nw_put e _; exact e.new
  | copy h => simp only [rstep]; split; exact nw_ite (All.fail _) (Eq2.new e); exact e.new
  | handed h t =>
    simp only [rstep]; split
    · exact nw_ite e.new (nw_ite e.new (All.bind' _ fun _ => nw_refuse e _))
    · exact e.new
  | fin h =>
    simp only [rstep]; split
    · split
      · exact nw_ite e.new (All.bind' _ fun _ => nw_map _ fun _ =>
          Eq2.new ⟨rfl, fun _ _ _ _ _ m => (List.mem_cons.1 m).resolve_left nofun⟩)
      · exact e.new
    · exact e.new
  | reply h x sum rc =>
    simp only [rstep]; split
    · rename_i P hP
      have lt := (List.getElem?_eq_some_iff.1 hP).1
      split
      · rename_i a b _; exact nw_run e lt b a _ _ _
      · rename_i a b _
        split
        · exact nw_keygen e lt b a _ _ _ _
        · exact nw_batch e lt b a _ _ _ _
        · exact nw_last e _ _ _
      · exact e.new
    · exact e.new
  | request h I M =>
    simp only [rstep]; split
    · split
      · exact nw_begin e _ _ _ _ _
      · exact e.new
    · exact e.new
  | phase h t x sum =>
    simp only [rstep]; split
    · split
      · exact nw_ite e.new (nw_online e _ _ _ _ _ _ _)
      · exact e.new
    · exact e.new
  | free h t j x =>
    simp only [rstep]; split
    · exact nw_ite e.new (nw_free e _ _ _ _)
    · exact e.new

end E2E.SKC
