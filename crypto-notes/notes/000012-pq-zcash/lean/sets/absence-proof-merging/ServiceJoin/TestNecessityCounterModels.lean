import ServiceJoin.ServedInstance
/-! Counter-models: with one test struck, true premises give a fact that binds a real service run to a false un (Bad). World: the note of k is spent in file 0, nothing else. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Jn
open Safe CachedHistory
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {cv : Bool} {D : List (Safe.Call W)} {files : Nat → List W} {k k' L : W}
local notation "nf" k:max w:max => finOf (val o) P cv k w
local notation "hc" => CachedHistory.hc
variable (o P cv D files) in
def Bad : Ft W → Prop | .lf u => ¬ TrU o P cv D files u | .im x t L u => x < t ∧ (∃ i, Ch o D (Gp o files) x.toNat i t.toNat L) ∧ ¬ TrU o P cv D files u
theorem Bad.not {f} (b : Bad o P cv D files f) : ¬ Tru o P cv D files f := by
  cases f; exact b; exact fun t => let ⟨_, ⟨_, c⟩, n⟩ := b; n (t.1 (c.chn (.emp (Nat.le_refl _))))
local notation "TT" => Tru o P cv D files
local notation "BB" => Bad o P cv D files
theorem nil {l t : U} (h : t.toNat ≤ l.toNat) : Span o P cv files k l.toNat t.toNat := fun _ _ _ => by omega
variable (s : finOf (val o) P cv k 0 ∈ files 0)
include s
theorem no {t : U} (h : 0 < t.toNat) : ¬ TrU o P cv D files (un 0 t k) := fun z => (z 0 (Nat.le_refl _) h).1 s
/-- ap without lo' <= te -/
theorem cm_gap : TT (.lf (un 0 0 k)) ∧ TT (.lf (un 1 1 k)) ∧ BB (.lf (un 0 1 k)) := ⟨nil (of_decide_eq_true rfl), nil (of_decide_eq_true rfl), no s (of_decide_eq_true rfl)⟩
/-- ap without one key -/
theorem cm_key (g : Gp o files (nf k' 0) 0) : TT (.lf (un 0 0 k)) ∧ TT (.lf (un 0 1 k')) ∧ BB (.lf (un 0 1 k)) :=
  ⟨nil (of_decide_eq_true rfl), fun w _ b => by cases (show w = 0 from Nat.lt_one_iff.1 b); exact g, no s (of_decide_eq_true rfl)⟩
/-- a step that hashes another word (another key, another index), from a fresh start -/
theorem cm_word {g} (q : Gp o files g 0) (m : dj L g ∈ D) : TT (.im 0 0 L (un 0 0 k)) ∧ BB (.im 0 1 (hc o (dj L g)) (un 0 1 k)) :=
  ⟨⟨fun _ => nil (of_decide_eq_true rfl), fun _ => nil (of_decide_eq_true rfl)⟩, of_decide_eq_true rfl, ⟨_, .up .bot q m⟩, no s (of_decide_eq_true rfl)⟩
/-- a step that moves t and hashes nothing (L is free at a fresh start) -/
theorem cm_skip {g} (q : Gp o files g 0) (m : dj L g ∈ D) : TT (.im 0 0 (hc o (dj L g)) (un 0 0 k)) ∧ BB (.im 0 1 (hc o (dj L g)) (un 0 1 k)) :=
  ⟨⟨fun _ => nil (of_decide_eq_true rfl), fun _ => nil (of_decide_eq_true rfl)⟩, (cm_word s q m).2⟩
/-- fo keeping A.lo across a gap (A.t < B.lo), or without one key: both facts and the merged segment are true, the bound fact is false -/
theorem cm_fo {g a} (q : Gp o files g 0) (m : dj L g ∈ D) : let y := hc o (dj L g); (Ft.im 0 0 a (sg 0 1 y)).cs o ⊆ D →
    let A : Rg W := ⟨0, 0, 0, k, a⟩; let B : Rg W := ⟨1, 0, 1, k, y⟩; TT A.f ∧ TT B.f ∧ TT (.lf (sg 0 1 (A.fo o B).L)) ∧ ({ A.fo o B with lo := A.lo }).f = .im 0 1 (A.fo o B).L (un 0 1 k) ∧ BB (.lf (un 0 1 k)) := fun c =>
  ⟨⟨fun _ => nil (of_decide_eq_true rfl), fun _ => nil (of_decide_eq_true rfl)⟩, ⟨fun _ => nil (of_decide_eq_true rfl), fun _ => nil (of_decide_eq_true rfl)⟩, Chn.mg (l := 0) (t := 1) (of_decide_eq_true rfl) c (.emp (of_decide_eq_true rfl)) (.dn (.emp (of_decide_eq_true rfl)) q m), rfl, no s (of_decide_eq_true rfl)⟩
theorem cm_fok {a} (q : Gp o files (nf k' 0) 0) (m : dj L (nf k' 0) ∈ D) : let A := adv o P cv ⟨0, 0, 0, k', L⟩ 1; let B : Rg W := ⟨1, 1, 1, k, a⟩; (Ft.im 0 1 A.L (sg 1 1 a)).cs o ⊆ D →
    TT A.f ∧ TT B.f ∧ A.x ≤ A.t ∧ TT (.lf (sg 0 1 (A.fo o B).L)) ∧ (A.fo o B).f = .im 0 1 (A.fo o B).L (un 0 1 k) ∧ BB (.lf (un 0 1 k)) := fun c =>
  ⟨⟨fun _ w _ b => by cases (show w = 0 from Nat.lt_one_iff.1 b); exact q, fun _ => nil (of_decide_eq_true rfl)⟩, ⟨fun _ => nil (of_decide_eq_true rfl), fun _ => nil (of_decide_eq_true rfl)⟩, (of_decide_eq_true rfl : (0 : U) ≤ 0 + 1),
    Chn.mg (l := 0) (t := 1) (m := 1) (l' := 1) (of_decide_eq_true rfl) c (.dn (.emp (of_decide_eq_true rfl)) q m) (.emp (of_decide_eq_true rfl)), rfl, no s (of_decide_eq_true rfl)⟩
omit s
variable (o D) in
/-- The rules of Join and Derive, each with one test dropped. -/
inductive Dropped : Nat → List (Ft W) → Ft W → Prop
  | appendGap {l m l' t k} : Dropped 0 [.lf (un l m k), .lf (un l' t k)] (.lf (un l t k))
  | appendKey {l m l' t k k'} : l' ≤ m → Dropped 1 [.lf (un l m k), .lf (un l' t k')] (.lf (un l t k))
  | loadOrder {x t k L} : Dropped 2 [] (.im x t L (un t t k))
  | loadEmpty {x l t k L} : x ≤ t → Dropped 3 [] (.im x t L (un l t k))
  | stepWord {x l t k L g} : dj L g ∈ D → Dropped 4 [.im x t L (un l t k)] (.im x (t + 1) (hc o (dj L g)) (un l (t + 1) k))
  | stepHash {x l t k L} : Dropped 5 [.im x t L (un l t k)] (.im x (t + 1) L (un l (t + 1) k))
  | foldGap {x l t k L x' l' t' L'} : x ≤ t → (Ft.im x t L (sg x' t' L')).cs o ⊆ D →
      Dropped 6 [.im x t L (un l t k), .im x' t' L' (un l' t' k)] (.im x t' (hc o (pp o (sg x t L) (sg x' t' L'))) (un l t' k))
  | foldKey {x l t k L x' l' t' k' L'} : x ≤ t → (Ft.im x t L (sg x' t' L')).cs o ⊆ D →
      Dropped 7 [.im x t L (un l t k'), .im x' t' L' (un l' t' k)] (.im x t' (hc o (pp o (sg x t L) (sg x' t' L'))) (un (if t < l' then l' else l) t' k))
/-- On free terms, where nothing collides, each of them leads from true facts to a false one. -/
theorem dropped_false : let o := free; let k := Term.seed 0; let files := fun w => if w = 0 then [finOf (val o) P true k 0] else []
    ∀ i < 8, ∃ D l f, Dropped o D i l f ∧ (∀ g ∈ l, Tru o P true D files g) ∧ ¬ Tru o P true D files f := by
  intro o k files
  have s : finOf (val o) P true k 0 ∈ files 0 := .head _
  have en := (ended_ok termOrder).2
  let g := finOf (val o) P true (.seed 1) 0
  have q : Gp o files g 0 := ⟨fun m => (by have e := List.mem_singleton.1 m; injection e with _ e; injection e with e; injection e; omega), (en _).1 nofun, (en _).2 nofun⟩
  let y := hc o (dj k g); let D := dj k g :: ((Ft.im 0 0 k (sg 0 1 y)).cs o ++ (Ft.im 0 1 y (sg 1 1 k)).cs o)
  have m : dj k g ∈ D := .head _
  have c1 : (Ft.im 0 0 k (sg 0 1 y)).cs o ⊆ D := fun _ z => .tail _ (List.mem_append_left _ z)
  have c2 : (Ft.im 0 1 y (sg 1 1 k)).cs o ⊆ D := fun _ z => .tail _ (List.mem_append_right _ z)
  have two : ∀ {a b}, Tru o P true D files a → Tru o P true D files b → ∀ g ∈ [a, b], Tru o P true D files g := fun a b => List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 b⟩
  intro i l
  refine ⟨D, ?_⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  · exact have z := cm_gap s; ⟨_, _, .appendGap, two z.1 z.2.1, z.2.2.not⟩
  · exact have z := cm_key s q; ⟨_, _, .appendKey (UInt64.le_refl _), two z.1 z.2.1, z.2.2.not⟩
  · exact ⟨_, _, .loadOrder (x := 1) (t := 0) (k := k) (L := k), nofun, fun t => (t.2 rfl 0 (Nat.le_refl _) (by decide)).1 s⟩
  · exact ⟨_, _, .loadEmpty (x := 1) (l := 0) (t := 1) (k := k) (L := k) (UInt64.le_refl _), nofun, fun t => no s (by decide) (t.1 (.emp (Nat.le_refl _)))⟩
  · exact have z := cm_word s q m; ⟨_, _, .stepWord m, List.forall_mem_singleton.2 z.1, z.2.not⟩
  · exact have z := cm_skip s q m; ⟨_, _, .stepHash, List.forall_mem_singleton.2 z.1, z.2.not⟩
  · exact have z := cm_fo s q m c1; ⟨_, _, .foldGap (UInt64.le_refl _) c1, two z.1 z.2.1, fun t => z.2.2.2.2 (t.1 z.2.2.1)⟩
  · have z := cm_fok (k' := Term.seed 1) (L := k) (a := k) s q m c2
    exact ⟨_, _, .foldKey (x := 0) (l := 0) (t := 1) (k := k) (k' := .seed 1) (l' := 1) (by decide) c2, two z.1 z.2.1, fun t => z.2.2.2.2.2 (t.1 (z.2.2.2.1 :))⟩
end LedgerRules.ChainCircuits.Jn
#print axioms LedgerRules.ChainCircuits.Jn.dropped_false
