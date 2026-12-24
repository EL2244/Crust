import LargeTables.Proof.Many.Quiet

/-! # The moves that read the memory of a run alone -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable (M : Fin k → Mat) (key : KeyOnly.Key) (l : F.Homes k × F.setting.Func) (u : Right F k)
def homeL (r : Fin k) : F.Home := { l.1.home r with salts := l.1.salts }
def homeR (r : Fin k) : F.Home := { u.1.1.home r with salts := u.1.1.salts }
def goL (r : Fin k) (x : F.Turn F.setting.Adv) : PU F k ((x.Reply ℕ (Adv.Ans _) × F.Home) × F.setting.Func) :=
  (within C C' N F.runPorts ν (update M i key.1.2 r) r x (homeL l r)).serve (codeL C C' X i) l.2
def goR (r : Fin k) (x : F.Turn F.setting.Adv) : PU F k (((x.Reply ℕ (Adv.Ans _) × F.Home) × F.setting.Func) × F.Home × F.setting.Func) :=
  ((runR C C' N ν i M r x (homeR u r)).serve (shadow C C' X (Ours i u.1.1)) u.1.2).serve (outer C C' N X ν key) u.2
def Plain : F.Turn F.setting.Adv → Prop | .draw _ | .start .. => False | _ => True
theorem hostL_plain (r x) (hx : Plain x) : hostL C C' N X ν i (update M i key.1.2) (.inr (r, x)) l =
    (fun o => (o.1.1, setHome l.1 r o.1.2, o.2)) <$> goL C C' N X ν i M key l r x := by
  cases x <;> first | exact hx.elim | (simp only [hostL, Homes.move, serve_map, Functor.map_map]; rfl)
theorem hostR_plain (r x) (hx : Plain x) : hostR C C' N X ν i M key (.inr (r, x)) u =
    (fun o => (o.1.1.1, (setHome u.1.1 r o.1.1.2, o.1.2), o.2)) <$> goR C C' N X ν i M key u r x := by
  cases x <;> first | exact hx.elim | (simp only [hostR, relay, Homes.move, serve_map, Functor.map_map]; rfl)
/-- A move of the chosen run, but for a start, is handed on. -/
theorem goR_own (x) (hx : Plain x) (hl : x.Local) : goR C C' N X ν i M key u i x =
    (fun o => (((o.1, homeR u i), u.1.2), o.2)) <$> up (Over.left C C' N X ν false key x u.2) := by
  rw [goR, runR, if_pos ⟨rfl, hl⟩, serve_map, serve_call, serve_map]
  cases x <;> first | exact hx.elim | exact hl.elim | (simp only [Frame.shadow, serve_map, Functor.map_map]; exact congrArg _ (handed_eq ..))
theorem goR_other {r} (x) (hx : ¬ (r = i ∧ x.Local)) : goR C C' N X ν i M key u r x =
    ((tag r (turn C C' N F.innerPorts none (M r) (fun _ => masks) (fourthList · (M r)) ν x (homeR u r))).serve
      (shadow C C' X (Ours i u.1.1)) u.1.2).serve (outer C C' N X ν key) u.2 := by
  rw [goR, runR, if_neg hx, within]
variable {X i l u}
theorem Rel.homeR_eq (R : Rel X i l u) {r} (hr : r ≠ i) : homeR u r = homeL l r := by rw [homeR, homeL, R.homes r hr, R.salts]
theorem left_eq (x) (s : F.Home × F.setting.Func) : Over.left C C' N X ν false key x s = (fun r => (r.1.1, r.1.2, r.2)) <$>
    served (turn C C' N F.runPorts none key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s.1) (engineL C C' X) onWire s.2 := rfl

/-- A move whose code y calls no engine. -/
theorem quiet (R : Rel X i l u) (r) (x : F.Turn F.setting.Adv) (hx : Plain x) (hl : x.Local) (y : Mat → F.Home → Bare F (x.Reply ℕ (Adv.Ans _) × F.Home))
    (e₁ : ∀ A h, turn C C' N F.runPorts none A (fun _ => masks) (fourthList · A) ν x h = emb (y A h))
    (e₂ : ∀ A h, turn C C' N F.innerPorts none A (fun _ => masks) (fourthList · A) ν x h = emb (y A h))
    (m : ∀ A h, Leaves (Mild (fun _ => False) h) (y A h)) :
    Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, x)) l) (hostR C C' N X ν i M key (.inr (r, x)) u) := by
  rw [hostL_plain _ _ _ _ _ _ _ _ _ _ _ hx, hostR_plain _ _ _ _ _ _ _ _ _ _ _ hx, goL, within, e₁, left_emb, Functor.map_map]
  by_cases hr : r = i
  · subst hr
    rw [goR_own _ _ _ _ _ _ _ _ _ _ hx hl, left_eq, e₁, up, via_map, ← up, one_emb, update_self, R.home]
    simp only [Functor.map_map]
    exact Below.leaves (leaves_via _ (m _ _)) fun a ha => ⟨rfl, rel_own R ha.1 (fun j g e => (ha.2 j g e).imp_right False.elim) _ rfl⟩
  · rw [goR_other _ _ _ _ _ _ _ _ _ _ fun h => hr h.1, e₂, right_emb _ _ _ _ _ _ _ hr, update_of_ne hr, R.homeR_eq hr]
    simp only [Functor.map_map]
    exact Below.leaves (leaves_via _ (m _ _)) fun a ha => ⟨rfl, rel_other R hr ha.1 fun j g e => (ha.2 j g e).imp_right False.elim⟩

theorem Inv.unique {s : F.Homes k} {f} (I : Inv X s f) {r r' g} (a : Owned s f r g) (b : Owned s f r' g) : r = r' := by
  obtain ⟨rid, B, y, h₁, h₂, h₃, h₄⟩ := a
  obtain ⟨rid', B', y', h₁', h₂', h₃', h₄'⟩ := b
  obtain ⟨-, -, -, -, -, -, n⟩ := I.record rid B h₁
  cases (n g h₄).2 rid' B' h₁' h₄'
  cases h₁.symm.trans h₁'
  cases h₂.symm.trans h₂'
  exact Option.some.inj (h₃.symm.trans h₃')
theorem Inv.owned {s : F.Homes k} {f} (I : Inv X s f) {r j n g} (a : Runs s f r j n) (b : f.passed j n = some g) : Owned s f r g := by
  obtain ⟨rid, B, y, h₁, h₂, h₃, h₄⟩ := a
  obtain ⟨rid', B', e₁, e₂, e₃⟩ := I.passed j n g b
  cases h₁.symm.trans e₁
  cases h₂.symm.trans e₂
  exact ⟨rid, B, y, h₂, h₃, h₄, e₃⟩
/-- The result of a run. -/
def resultOf (f : F.setting.Func) (j : p.Party) (n : ℕ) : Option (F.Dg × F.setting.Outs) := (f.passed j n).map fun g => (g, f.outs j g)
theorem result_part (R : Rel X i l u) {j n} (a : Runs l.1 l.2 i j n) : resultOf u.2.2 j n = resultOf l.2 j n := by
  rw [resultOf, resultOf, R.part.passed, if_pos a]
  refine Option.map_congr fun g hg => ?_
  rw [Func.outs, Func.outs, R.part.made, if_pos (R.inv.owned a hg)]
theorem result_copy (R : Rel X i l u) {r j n} (hr : r ≠ i) (a : Runs l.1 l.2 r j n) : resultOf u.1.2 j n = resultOf l.2 j n := by
  rw [resultOf, resultOf, R.copy.passed]
  refine Option.map_congr fun g hg => ?_
  rw [Func.outs, Func.outs, (R.copy.made g).2 fun o => hr (R.inv.unique (R.inv.owned a hg) o)]
theorem collect (R : Rel X i l u) (r j n) :
    Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, .collect j n)) l) (hostR C C' N X ν i M key (.inr (r, .collect j n)) u) := by
  rcases ho : (l.1.home r).runs j n with _ | o
  · have e (A h) (hh : h.runs j n = none) {Q A'} (E : Ports F Q A' F.setting.Adv ℕ (Adv.Ans _)) :
        turn C C' N E none A (fun _ => masks) (fourthList · A) ν (.collect j n) h = pure (none, h) := by rw [collect_eq, hh]; rfl
    rw [hostL_plain _ _ _ _ _ _ _ _ _ _ (.collect j n) trivial, hostR_plain _ _ _ _ _ _ _ _ _ _ (.collect j n) trivial, goL, within, e _ (homeL l r) ho]
    by_cases hr : r = i
    · subst hr
      rw [goR_own _ _ _ _ _ _ _ _ _ (.collect j n) trivial trivial, left_eq, show u.2.1 = homeL l r from R.home, e _ (homeL l r) ho]
      exact Below.pure (rel_own R ⟨rfl, fun _ _ e => e⟩ (fun _ _ e => .inl e) _ rfl)
    · rw [goR_other _ _ _ _ _ _ _ _ _ _ fun h => hr h.1, R.homeR_eq hr, e _ (homeL l r) ho]
      exact Below.pure (rel_other R hr ⟨rfl, fun _ _ e => e⟩ fun _ _ e => .inl e)
  · have a : Runs l.1 l.2 r j n := R.inv.runs r j n (by rw [ho]; nofun)
    have ho' : (homeL l r).runs j n = some o := ho
    have m := after_mild C N (homeL l r) j n o (resultOf l.2 j n)
    have kp (b) (hb : Mild (fun g => ∃ a ∈ resultOf l.2 j n, g = a.1) (homeL l r) (γ := Option F.Sent) b) : Keeps (Owned l.1 l.2 r) (l.1.home r) b.2 :=
      fun j' g e => (hb.2 j' g e).imp_right fun ⟨x, hx, e⟩ => by
        obtain ⟨g', hg, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact e ▸ R.inv.owned a hg
    have L : goL C C' N X ν i M key l r (.collect j n) = (·, l.2) <$> (after C N (homeL l r) j n o (resultOf l.2 j n)).via (via' i r) := by
      rw [goL, within, collect_eq, ho', Option.elim, tag_bind, serve_seq]
      exact left_emb ..
    rw [hostL_plain _ _ _ _ _ _ _ _ _ _ (.collect j n) trivial, hostR_plain _ _ _ _ _ _ _ _ _ _ (.collect j n) trivial, L, Functor.map_map]
    by_cases hr : r = i
    · subst hr
      have e : up (k := k) (Over.left C C' N X ν false key (.collect j n) u.2) =
          (fun b => (b.1, b.2, u.2.2)) <$> (after C N (homeL l r) j n o (resultOf l.2 j n)).via (via' r r) := by
        rw [left_eq, show u.2.1 = homeL l r from R.home, up, via_map, ← up, collect_eq, ← result_part R a, ho']
        exact (congrArg _ (one_emb ..)).trans (Functor.map_map ..)
      rw [goR_own _ _ _ _ _ _ _ _ _ (.collect j n) trivial trivial, e]
      simp only [Functor.map_map]
      exact Below.leaves (leaves_via _ m) fun b hb => ⟨rfl, rel_own R hb.1 (kp b hb) _ rfl⟩
    · have e : goR C C' N X ν i M key u r (.collect j n) = (fun b => ((b, u.1.2), u.2)) <$> (after C N (homeL l r) j n o (resultOf l.2 j n)).via (via' i r) := by
        rw [goR_other _ _ _ _ _ _ _ _ _ _ fun h => hr h.1, R.homeR_eq hr, collect_eq, ho', Option.elim, tag_bind, serve_seq, serve_seq, ← result_copy R hr a]
        exact right_emb _ _ _ _ _ _ _ hr ..
      rw [e, Functor.map_map]
      exact Below.leaves (leaves_via _ m) fun b hb => ⟨rfl, rel_other R hr hb.1 (kp b hb)⟩

end LargeTables.Run.Many
