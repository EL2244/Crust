import LedgerRules.CoalitionPlays
import LedgerRules.ShowCoalition
/-! Matched views with objects of the coalition: equal leak of the design gives one S; an entry is matched once the coalition's part of it is (Hos). -/
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Priv.PassiveNames LedgerRules.Criterion
variable {lt lt' : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial}
theorem actv_tape : ∀ {l : List Ev}, actv g l = true → ∀ e ∈ l, e.tape = 0
  | e :: l, h, x, m => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    rcases List.mem_cons.1 m with rfl | m
    · cases x <;> first | rfl | exact beq_iff_eq.1 a
    · exact actv_tape b x m
theorem Fol.got {w : World (cD lt P two Kc)} (f : Fol accts roles g w) : w.got = [] ∧ (CoreLeakView.run g w.ev.reverse).t.got = [] := by
  refine got_nil0 f.sim.p rfl fun a b c m => ?_
  have p := f.pas; replace m := List.mem_reverse.1 m; generalize w.ev = l at p m
  induction l with
  | nil => cases m
  | cons e l ih => obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 p; rcases List.mem_cons.1 m with rfl | m; cases x; exact ih y m
theorem anc_ht {w : World (cD lt P two Kc)} {s τ a y} (k : SimK w s τ) (e : anc w a = some y) : y.1 = CoreLeakView.ht s a := by
  obtain ⟨n, p, q⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 q
  obtain ⟨u, o, _⟩ := k.node a n p; rw [CoreLeakView.ht, u, o.len.2.2]; rfl
theorem all2_zip {R : α × β → γ → Prop} : ∀ {l : List α} {e : List β} {v}, All2 R (l.zip e) v → All2 (fun x (u : α × γ) => R x u.2 ∧ u.1 = x.1) (l.zip e) (l.zip v)
  | [], _, _, _ => .nil | _ :: _, [], _, h => by cases h; exact .nil
  | _ :: _, _ :: _, _, h => by cases h with | cons p q => exact .cons ⟨p, rfl⟩ (all2_zip q)
/-- resolved events beside the view entries, newest first -/
def zv (g : CoreLeakView.Dial) (w : World (cD lt P two Kc)) : List (LEv × Doc Term) := (CoreLeakView.run g w.ev.reverse).t.out.zip w.view
def Ent (accts : List Acct) (roles : List LedgerRules.Role) (S : Term → Term → Prop) (w : World (cD lt P two Kc)) (w' : World (cD lt' P two Kc)) (x y : LEv × Doc Term) : Prop :=
  (seen (.chain :: roles) x.1 = seen (.chain :: roles) y.1 ∧ (seen (.chain :: roles) x.1 = true → (flat x.1).map tg = (flat y.1).map tg)) ∧
  ∀ Q : Term → Term → Prop, (∀ a b, C2 S a b → Q a b) → Hos accts roles Q w w' x.1 x.2 y.1 y.2 → DP Q x.2 y.2
theorem tgs_eq {c : Cx} {l m} (k : All2 (Cov c) l m) : (∀ x ∈ l, leaf x) → (∀ x ∈ m, leaf x) → l.map tg = m.map tg := by
  induction k with
  | nil => exact fun _ _ => rfl
  | @cons x y _ _ p _ ih =>
    intro a b
    have f : ∀ {x}, leaf x → flat x = [x] := fun {x} h => by cases x <;> first | rfl | cases h
    rw [List.map_cons, List.map_cons, ih (fun _ m => a _ (.tail _ m)) fun _ m => b _ (.tail _ m),
      tg_eq (c := c) (z := x) (z' := y) (by rw [f (a _ (.head _)), f (b _ (.head _))]; exact .cons p .nil)]
theorem pasA {w : World (cD lt P two Kc)} {w' : World (cD lt' P two Kc)} (D : DialOk g P) (a : Fol accts roles g w) (b : Fol accts roles g w')
    (hk : w.hkeys = w'.hkeys ∧ ∀ k ∈ w.hkeys, Gnd k) (H : HK g roles w.ev.reverse w'.ev.reverse) :
    ∃ S, BiU S ∧ ∀ l l' (u : World (cD l P two Kc)) (u' : World (cD l' P two Kc)), Fol accts roles g u → Fol accts roles g u' →
      u.ev = w.ev → u'.ev = w'.ev → Same u w → Same u' w' → w.ev.map hbit = w'.ev.map hbit →
      u.nodes.length = u'.nodes.length ∧ All2 (Ent accts roles S u u') (zv g u) (zv g u') := by
  obtain ⟨⟨_, r⟩, p, ag, v, _⟩ := id a; obtain ⟨⟨_, r'⟩, p', ag', v', _⟩ := id b
  obtain ⟨X, W⟩ := wk_ofU D.ok D.lay.1 v.p (run_inv r) (actv_tape p); obtain ⟨Y, W'⟩ := wk_ofU D.ok D.lay.1 v'.p (run_inv r') (actv_tape p')
  obtain ⟨R, π, π0, k⟩ := H
  have k := k X Y _ _ (kx D.ok D.lay.2.1 W v ⟨rfl, rfl, rfl, rfl, rfl⟩) (kx D.ok D.lay.2.1 W' v' ⟨rfl, rfl, rfl, rfl, rfl⟩) (W.sk.2.2.2.2.2.1.trans W'.sk.2.2.2.2.2.1.symm)
  have gk : ∀ i, X.hk i = Y.hk i ∧ Gnd (X.hk i) := fun i => by
    rw [W.sk.2.2.2.2.2.2, W'.sk.2.2.2.2.2.2, hkW, hkW, ← hk.1, List.getD_eq_getElem?_getD]
    refine ⟨rfl, ?_⟩
    cases e : w.hkeys[i - 1]? with | none => exact .adv 0 | some x => exact hk.2 x (List.mem_of_getElem? e)
  have z : ∀ {t} {l : List Term}, .coin (3 * t) 0 ∈ l → ∃ x : Nat × Nat, .coin x.1 x.2 ∈ l ∧ x.1 % 3 = 0 := fun m => ⟨(_, _), m, Nat.mul_mod_right ..⟩
  obtain ⟨_, _, hy, al⟩ := lk_privacy k (fun i => (gk i).1 ▸ rel_cl (cl_mono nofun (gk i).2)) (fun i => (gk i).1 ▸ rel_cl (cl_mono nofun (gk i).2))
    (fun r => z (W.z r).choose_spec) (fun r => z (W'.z r).choose_spec) (by rw [a.got.2, b.got.2]; exact .nil)
  have rx : ∀ (τ : List Nat) (v t : Nat), τ[v]? = some t → rxK τ v = t := fun τ v t e => by simp [rxK, List.getD_eq_getElem?_getD, e]
  have al := all2_rev al; simp only [zs, List.reverse_reverse] at al
  refine ⟨_, biu_rel (simK hy), fun l l' u u' x x' e e' m m' hb => ?_⟩
  obtain ⟨n, ht⟩ := ht_eq2 k (.head _) ag ag' hb
  have gt := x.got.1.trans a.got.1.symm; have gt' := x'.got.1.trans b.got.1.symm
  replace x := x.sim; replace x' := x'.sim; unfold zv; rw [e] at x ⊢; rw [e'] at x' ⊢
  refine ⟨x.k.len.2.2.symm.trans (n.trans x'.k.len.2.2), all2_three al (all2_zip x.view) (all2_zip x'.view) ?_⟩
  rintro _ _ ⟨_, _⟩ ⟨_, _⟩ _ t ⟨i, rfl⟩ ⟨j, rfl⟩
  exact ⟨⟨Bool.eq_iff_iff.2 ⟨fun s => (t.1 s).1, t.2.1⟩, fun s => tgs_eq (t.1 s).2 (fun _ => leaf_flat) fun _ => leaf_flat⟩, fun Q hQ ho =>
    show_dpA D.ok hy (stdK k) k.D.has (br_same D.lay.2.2 (br_of D.ok D.lay.1 v.p W rfl rfl (rx _)) m gt)
      (br_same D.lay.2.2 (br_of D.ok D.lay.1 v'.p W' rfl rfl (rx _)) m' gt') (fun _ _ e => hQ _ _ (.base e)) ⟨rfl, rfl, rfl⟩ rfl rfl ht
      (fun a y y' e e' => by rw [anc_ht x.k e, anc_ht x'.k e', ht]) i j ho t.1 t.2.1 t.2.2⟩
#print axioms pasA
end LedgerRules.Priv.DeliverySim.PostAnswers
