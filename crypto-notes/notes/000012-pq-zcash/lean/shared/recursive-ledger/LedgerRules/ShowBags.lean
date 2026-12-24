import LedgerRules.SimulationInterface
import LedgerRules.LeakToRecursiveViews
import LedgerRules.DocumentViewEquivalence
/-! Show + Cov => DP: bags, and what the other parts owe (Br: one world; XM: matched items). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Criterion
def nos : Doc α → Bool | .cons a b => nos a && nos b | .set _ => false | _ => true
@[simp] theorem nos_list : ∀ {l : List (Doc α)}, nos (.list l) = l.all nos
  | [] => rfl | _ :: l => by simp [Doc.list, nos, nos_list (l := l)]
section
variable {Q R : Term → Term → Prop}
theorem dp_of_dr (k : ∀ a b, R a b → Q a b) {a b} (h : DR R a b) : nos a = true → DP Q a b := by
  induction h with
  | w p => exact fun _ => .w (k _ _ p) | n => exact fun _ => .n _ | nil => exact fun _ => .nil
  | cons _ _ p q => intro n; simp only [nos, Bool.and_eq_true] at n; exact .cons (p n.1) (q n.2)
  | set => nofun
theorem dp_list {l m : List (Doc Term)} (h : All2 (DP Q) l m) : DP Q (.list l) (.list m) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem dp_num : ∀ {d : Doc Term}, nos d = true → d.words = [] → DP Q d d
  | .n _, _, _ => .n _ | .nil, _, _ => .nil | .w _, _, h => by simp [Doc.words] at h
  | .cons _ _, n, h => by simp only [nos, Bool.and_eq_true, Doc.words, List.append_eq_nil_iff] at n h; exact .cons (dp_num n.1 h.1) (dp_num n.2 h.2)
theorem all2_perm {T : α → β → Prop} {l l'} (p : l.Perm l') : ∀ {m}, All2 T l m → ∃ m', All2 T l' m' ∧ m.Perm m' := by
  induction p with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons _ _ ih => intro _ h; cases h with | cons a b => obtain ⟨_, u, v⟩ := ih b; exact ⟨_, .cons a u, v.cons _⟩
  | swap => intro _ h; cases h with | cons a b => cases b with | cons b c => exact ⟨_, .cons b (.cons a c), .swap ..⟩
  | trans _ _ p q => intro _ h; obtain ⟨_, u, v⟩ := p h; obtain ⟨_, x, y⟩ := q u; exact ⟨_, x, v.trans y⟩
theorem all2_three {T : α → β → Prop} {U : α → γ → Prop} {V : β → δ → Prop} {Z : γ → δ → Prop} {l m} (h : All2 T l m) :
    ∀ {a b}, All2 U l a → All2 V m b → (∀ x y u v, u ∈ a → T x y → U x u → V y v → Z u v) → All2 Z a b := by
  induction h with
  | nil => intro _ _ p q _; cases p; cases q; exact .nil
  | cons t _ ih => intro _ _ p q k; cases p with | cons p p' => cases q with | cons q q' => exact .cons (k _ _ _ _ (.head _) t p q) (ih p' q' fun x y u v m => k x y u v (.tail _ m))
theorem all2_mapd {f : γ → Doc Term} {g : δ → Doc Term} {a b} (h : All2 (fun u v => DP Q (f u) (g v)) a b) : All2 (DP Q) (a.map f) (b.map g) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
/-- names matched one to one, each name carried by an object of its world -/
theorem dp_bag {T : α → β → Prop} {U : α → γ → Prop} {V : β → δ → Prop} {f : γ → Doc Term} {g : δ → Doc Term} {l m a b}
    (h : ∃ k, k.Perm m ∧ All2 T l k) (p : ∃ k, All2 U l k ∧ k.Perm a) (q : ∃ k, All2 V m k ∧ k.Perm b)
    (z : ∀ x y u v, u ∈ a → T x y → U x u → V y v → DP Q (f u) (g v)) : DP Q (.bag (a.map f)) (.bag (b.map g)) := by
  obtain ⟨k, h1, h2⟩ := h; obtain ⟨a0, p1, p2⟩ := p; obtain ⟨b0, q1, q2⟩ := q
  obtain ⟨b1, r1, r2⟩ := all2_perm h1.symm q1
  obtain ⟨b2, s1, s2⟩ := all2_perm p2 (all2_three (Z := fun u v => DP Q (f u) (g v)) h2 p1 r1 fun x y u v m => z x y u v (p2.mem_iff.1 m))
  exact .set (dp_list (all2_mapd s1)) (((s2.symm.trans r2.symm).trans q2).map g)
end
theorem nos_note (n : Note Term) : nos (dNote n) = true := rfl
theorem nos_body (b : Body Term) : nos (dBody b) = true := by simp [dBody, dHd, dl, dn, Doc.ws, nos]
theorem nos_sreq (q : SReq Term) : nos (dSReq q) = true := by
  simp [dSReq, dHd, dCell, dAct, dRow, dPath, dLink, nos_note, dl, dn, db, Doc.ws, nos]
theorem nos_plan (p : Plan Term) : nos (dPlan p) = true := by
  simp [dPlan, dDraft, nos_sreq, dHd, dAct, dRow, dPath, dLink, dHX, nos_note, dl, dn, db, Doc.ws, nos]
theorem nos_job (lt) (st : List (Stp Term)) : nos (dl (jobD lt) st) = true := by
  simp only [dl, nos_list, List.all_map, List.all_eq_true, Function.comp]
  intro x _; unfold jobD; split
  · simp [dJob, dFact, dVW, dPos, dRow, dPath, dLink, dl, dn, db, Doc.ws, Doc.tup, nos]
  · rfl
theorem rel_cl {ι} {f g : ι → Term} {b x y} (h : Criterion.Cl (Rel f g) b x y) : Rel f g x y := by
  induction h with
  | base p => exact p | num k => exact rel_num k | adv i => exact ⟨.adv i, rfl, rfl⟩
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons _ _ p q => obtain ⟨u, u1, u2⟩ := p; obtain ⟨v, v1, v2⟩ := q; exact ⟨.cons u v, by simp [Rc.ev, *], by simp [Rc.ev, *]⟩
  | h t _ p => obtain ⟨u, u1, u2⟩ := p; exact ⟨.h t u, by simp [Rc.ev, *], by simp [Rc.ev, *]⟩
/-- S := RK is a matching -/
theorem biu_rel {ι} {f g : ι → Term} (E : SE f g) : BiU (Rel f g) := fun a b a' b' p q => by
  obtain ⟨x, rfl, rfl⟩ := rel_cl p; obtain ⟨y, rfl, rfl⟩ := rel_cl q; exact E x y

variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat}
/-- the closed plan x, named q, is run q.me of the world c.X -/
structure BrP (c : Cx) (q : AllowedLeakage.Plan) (x : PlanRec (cD lt P two Kc)) : Prop where
  run : c.X.run q.me ∧ c.X.hf q.me = true ∧ c.X.own q.me = x.p ∧ c.X.rs q.me = some q.me ∧ q.f = q.me
  laid : Laid P lt c.X q.me x.plan.dr.x1 (0 - x.plan.q.hd.vbal) (x.plan.q.hd.coin == 0) x.plan
  solo : Solo P lt c.X q.me x.plan
  nw : x.plan.nw = true ∧ cu0 lt x.plan = (x.plan.q.hd.coin != 0)
  hd : let h := x.plan.q.hd; h.vbal = ofInt q.pub ∧ h.coin = q.ext.coin ∧ h.till = .ofNat q.ext.till ∧ h.branch = P.branch ∧ h.lane = n2 0 0 ∧
    h.memo = (List.range q.len).map (.coin (6 * q.memo + 1))
  dr : let d := x.plan.dr; d.hd = { x.plan.q.hd with As := [], memo := [] } ∧ d.acts = [] ∧ d.ck = n2 0 0 ∧ d.au = x.plan.au ∧ d.rc = none ∧
    d.chg = c.X.pkw (c.X.pl q.me).chg ∧ d.w = uu (c.X.pl q.me).cap ∧ d.cap = uu (c.X.kc q.me)
  wire : q.ord.length = c.X.n q.me ∧ ∀ t, t < c.X.n q.me → q.acts[q.ord.getD t 0]? = some (c.orig q.me t)
structure Br (c : Cx) (w : World (cD lt P two Kc)) (s : CoreLeakView.S) (τ : List Nat) : Prop where
  nm : ∀ n m, NM w s n m → c.X.sc n ∧ c.X.kn n = m
  cl : ∀ r x, DeliverySim.Cl w r x → BrP c (s.t.plan r).q x
  rx : ∀ v t, τ[v]? = some t → c.rx v = t
/-- the items beside two matched events that C sees -/
def XM (c : Cx) (s s' : CoreLeakView.S) (z z' : LEv) : CoreLeakView.Ex → CoreLeakView.Ex → Prop
  | .nil, .nil => True | .why k, .why k' => k = k'
  | .ask a b d e f, .ask a' b' d' e' f' => a = a' ∧ b = b' ∧ d = d' ∧ e = e' ∧ f = f'
  | .host p, .host p' => c.ac p p' ∧ ∀ a a', z = .pak a → z' = .pak a' → c.al.ky 3 a a'
  | .opened k r, .opened k' r' => let q := (s.t.plan r).q; let q' := (s'.t.plan r').q
      k = k' ∧ q.pub = q'.pub ∧ q.ext.coin = q'.ext.coin ∧ (k = .plan → c.pf q.me q'.me ∧ (c.X.tf q.me = false → c.ac (c.X.own q.me) (c.Y.own q'.me)) ∧
        ∀ t, c.X.sp q.me t → (c.X.acc q.me t).2 = (c.Y.acc q'.me t).2)
  | _, _ => False
end LedgerRules.Priv.DeliverySim
