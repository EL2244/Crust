import LedgerRules.SignatureLaneRows
import LedgerRules.SafeEndStatement
/-! The recursive back end under the final statement: derivations of the chain's stamps give Backed and AllTrue; breaks are on BLAKE3 inputs; any t gives SgQ. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
/-- authority from hidden steps: max(1, t) places of any policy listed in D under this au have a row that passed on the message -/
theorem Signed.sgq {sg d alg D r y w} (c : Safe.Cx o P D) (rl : r < 2 ^ 64) (h : Signed o P Hs sg d alg D r y w) : SgQ o d alg (fun p => sg p.1 p.2) D (w.au, w.msg (val o) P y) :=
  let ⟨_, _, _, a, b, e⟩ := h; ((true_quorum c rl a b (cons_subset.2 e)).2 _ _ rfl rfl :)
def units (t : Nat) (us : List (Step W)) : List (Ub W) := (lifts us).map .inr ++ us.flatMap fun | .v x w => [.inl (t, .inr (.v x, .v [] w))] | .s y w => [.inl (t, .inr (.s y, .s w))] | _ => []
variable {F : Fam o P Hs} {t : Nat} {us : List (Step W)}
theorem unlift_up {Q} : ∀ (ls : List (LWit W U Bool)) b, unlift o (upP P Q) b ls = unlift o P b ls
  | [], _ => rfl
  | l :: r, _ => by simp only [unlift, unlift_up r]; rfl
theorem Held.backed {H A X f} (s : units t us ⊆ X) (n : ∀ i l, f ≠ .d i l) (h : Held o (F.at' t) H A us f) : Backed F X t f := by
  have u := fun y m z q => s (a := z) (mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩))
  cases f with
  | v x => obtain ⟨b, w, ls, m, l, e, -⟩ := h; exact ⟨_, _, u _ m _ (.head _), .head _, .inr ⟨x, b, ls, rfl, rfl, unlift_up ls _ ▸ e, fun _ q => s (mem_append_left _ (mem_map_of_mem (l q)))⟩⟩
  | s y => obtain ⟨w, m, -⟩ := h; exact ⟨_, _, u _ m _ (.head _), .head _, .inl rfl⟩
  | d => exact (n _ _ rfl).elim
theorem allTrue {Ver} (k : valid o (F.at' t) (upH Hs (F.h t)) (F.Au t) us) (v : ∀ y w, .s y w ∈ us → ∀ p ∈ SIn.ports (val o) (F.at' t) (F.Au t) (y, w), Ver p) : AllTrue F Ver (units t us) := by
  intro t' e m
  obtain ⟨s, q, m⟩ := mem_flatMap.1 ((mem_append.1 m).resolve_left (by simp))
  obtain ⟨_, r⟩ := leaf_ok k s q
  cases s <;> cases m <;> try contradiction
  all_goals obtain ⟨l, r⟩ := Option.isSome_iff_exists.1 r; refine forall_mem_singleton.2 ⟨l, r, ?_⟩; cases (Option.ite_none_right_eq_some.1 r).2
  · simp
  · rw [(F.ok t).on]; exact v _ _ q
def Tc (l : Cs W) : Prop := ∀ a ∈ l, a.1 < 64 ∨ a.1 = tsn ∨ a.1 = tls
@[simp] theorem Tc_nil : Tc ([] : Cs W) := nofun
@[simp] theorem Tc_cons {a : Safe.Call W} {l} : Tc (a :: l) ↔ (a.1 < 64 ∨ a.1 = tsn ∨ a.1 = tls) ∧ Tc l := forall_mem_cons
@[simp] theorem Tc_app {l m : Cs W} : Tc (l ++ m) ↔ Tc l ∧ Tc m := forall_mem_append
@[simp] theorem Tc_flat {l : List β} {f : β → Cs W} : Tc (l.flatMap f) ↔ ∀ x ∈ l, Tc (f x) := forall_mem_flatMap
@[simp] theorem Tc_map {l : List β} {f : β → Safe.Call W} : Tc (l.map f) ↔ ∀ x ∈ l, (f x).1 < 64 ∨ (f x).1 = tsn ∨ (f x).1 = tls := forall_mem_map
@[simp] theorem level_tc {p q l j} : Tc (level o p q l j).2.2 := by fun_induction level o p q l j <;> simp_all +zetaDelta
@[simp] theorem tree_tc {p q n l j} : Tc (tree o p q n l j).2 := by fun_induction tree o p q n l j <;> simp_all +zetaDelta
@[simp] theorem chain_tc {x l} : Tc (chain o x l).2 := by fun_induction chain o x l <;> simp_all +zetaDelta
@[simp] theorem ups_tc {x l} : Tc (ups o x l).2 := by fun_induction ups o x l <;> simp_all +zetaDelta; unfold tg; split <;> simp
@[simp] theorem copies_tc {n f l u} : Tc (copies o n f l u).2.2 := by fun_induction copies o n f l u <;> simp_all +zetaDelta
@[simp] theorem canon_tc {c l} : Tc (canon o c l).2 := by unfold canon; split <;> simp [full, list]
theorem step_tc (s : Step W) : Tc (s.calls o) := by
  cases s <;> simp +decide [Step.calls, dvC, dsC, anC, Wit.calls, Kid.calls, Kid.val, Wit.top, Wit.B, Wit.cp, walkC, full, apply_ite Prod.snd, apply_ite Tc]
theorem fact_vs {b : Body W} {a f} (m : f ∈ b.facts o P a) (i l) : f ≠ .d i l := by
  rintro rfl; simp only [Body.facts, mem_flatMap, mem_append] at m; obtain ⟨_, -, m | m⟩ := m <;> split at m <;> simp at m
variable (o P) in
/-- the node's own calls for a stamp -/
def stC (c : Nat) (ls : List (List W)) (a : W) (p : Pack W) : Cs W := (DomainTagNumber.it, [(parts o c ls).1, a]) :: (parts o c ls).2 ++ (els o P p).flatMap (·.2)
theorem st_tc {c ls a p} : Tc (stC o P c ls a p) := by
  simp only [stC, parts, els, unit, full, cons_append, Tc_cons, Tc_app, Tc_flat, Tc_map, forall_mem_map, tree_tc, canon_tc, and_true, implies_true, true_and]
  exact ⟨by decide, fun _ _ f m => by cases f; exact .inl (by decide : DomainTagNumber.DV < 64); exact .inl (by decide : DomainTagNumber.DS < 64); exact (fact_vs m _ _ rfl).elim⟩
end
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4)} {B : Cs W4} (hB : Tg B) {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
theorem b3 {z U B us f Q} (h : OrBad (U := U) (opsQuadK net chid pk Kp).H z B us f Q) (hB : Tc B) (hf : ∀ u ∈ us, Tc (f u)) : OrBreak ByteBridge.hash (b3in net chid) (opsQuadK net chid pk Kp).H z B us f Q :=
  h.enc (fun a => a.1 < 64 ∨ a.1 = 1031 ∨ a.1 = 1034) (fun a d => opsQuad_other _ _ _ _ (by omega) a.2)
    (fun _ _ x y e => have := input_inj (by omega) (by omega) (congrArg (·.flatMap w4.enc) e); Prod.ext this.2.2.2.1 this.2.2.2.2) hB hf
include tr hB ho
/-- The final theorem for the recursive back end. Q lists the stamps (height, pack, evidence); each has one anchor and a derivation (d q).1 of the root over parts (d q).2; X holds their units (AllTrue: allTrue).
    BLAKE3 breaks on a stamp's calls and two of its steps, or whole_node's conclusion. -/
theorem whole_R (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s) {c β} {Q : List (Nat × Pack W4 × β)} (d : Nat × Pack W4 × β → List (Step W4) × List (List W4) × W4)
    (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ Q) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J)
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch) →
    (∀ q ∈ Q, let t := q.1; let e := d q; valid o (F.at' t) (upH ((v 0).h P) (F.h t)) (F.Au t) e.1 ∧ units t e.1 ⊆ X ∧ (∀ y ∈ q.2.1, y.2.2 = e.2.2) ∧
      o.H DomainTagNumber.it [(parts o c e.2.1).1, e.2.2] ∈ e.1.map (·.root o) ∧ (els o (F.at' t) q.2.1).map (·.1) ⊆ e.2.1.flatten) →
    (∃ q ∈ Q, let e := d q; OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (stC o (F.at' q.1) c e.2.1 e.2.2 q.2.1) e.1 (·.calls o) False) ∨
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch)) := fun f g => Classical.or_iff_not_imp_left.2 fun n => whole_node k tr hB ho h fun nc => ⟨f nc, fun l r e y m z q =>
  let ⟨p, u, m⟩ := mem_flatten.1 m; let ⟨_, u⟩ := cv l r e p u; let ⟨g1, g2, g3, g4, g5⟩ := g _ u
  ((b3 (sound ((famQ net chid pk Kp a k).ok _) (opsQuad_num _ _ _ _) g1 g3 g4 g5) st_tc fun s _ => step_tc s).resolve_right (fun b => n ⟨_, u, .inr b⟩) z
    (mem_flatMap.2 ⟨y, m, q⟩)).backed g2 (fact_vs q)⟩
end LedgerRules.RecursiveRows
#print axioms LedgerRules.RecursiveRows.whole_R
#print axioms LedgerRules.RecursiveRows.allTrue
#print axioms LedgerRules.RecursiveRows.Signed.sgq
