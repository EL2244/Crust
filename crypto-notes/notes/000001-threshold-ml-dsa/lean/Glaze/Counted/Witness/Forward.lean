import Glaze.Counted.Proof.Rules
import Glaze.Counted.Statement.Controls
/-! # Steps that pass -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {κ : Count} {x : Party Γ.ρ} {S : Finset (Party Γ.ρ)} {B : Order Γ} {id : Sid} {z z' : Pools Γ} {g g' : Config (counted Γ κ)}

/-- Pools keep their sets, entries and tosses, and none is made but `N`. -/
def Grows (N : Sid → Prop) (z z' : Pools Γ) : Prop := ∀ id, (z id = none → z' id = none ∨ N id) ∧
  ∀ p, z id = some p → ∃ p', z' id = some p' ∧ p'.set = p.set ∧ (∀ l, p.entries l ≠ none → p'.entries l ≠ none) ∧ (p.tossed ≠ none → p'.tossed ≠ none)
theorem Grows.refl {N} (z : Pools Γ) : Grows N z z := fun _ => ⟨.inl, fun p h => ⟨p, h, rfl, fun _ h => h, fun h => h⟩⟩
theorem Grows.trans {N z''} (a : Grows N z z') (b : Grows N z' z'') : Grows N z z'' := fun id => ⟨fun h => ((a id).1 h).elim (b id).1 .inr, fun p h =>
  have ⟨p', h', s, e, t⟩ := (a id).2 p h; have ⟨q, h'', s', e', t'⟩ := (b id).2 p' h'; ⟨q, h'', s'.trans s, fun l c => e' l (e l c), fun c => t' (t c)⟩⟩
theorem served_tossed {Q : Type} {R : Q → Type} {t d c} {y : Ask Γ} {p p' : Pool Γ} {r} (h : Reach (r, p') (p.serve (M := Prog Q R) sample t d c y)) (e : p.tossed ≠ none) : p'.tossed ≠ none := by
  obtain ⟨τ, e⟩ := Option.ne_none_iff_exists'.1 e
  have same {r r' : y.Ans} (u : Reach (r, p') (pure (r', p) : Prog Q R _)) : p'.tossed ≠ none := by obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 u); exact ne_none e
  rcases c with _ | i <;> cases y <;> simp only [Pool.serve, e, Option.elim] at h <;> try exact same h
  case none.name => obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 h); split_ifs <;> simp [e]
  case none.spin | some.spin =>
    split_ifs at h
    · obtain ⟨a, -, ⟨⟩⟩ := reach_map.1 h; simp
    · exact same h
  case some.join => have := reach_pure.1 h; split_ifs at this <;> cases this <;> simp [e]
  case some.enter => obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 h); split_ifs <;> simp [e]
  case some.share =>
    split_ifs at h
    · obtain ⟨a, -, ⟨⟩⟩ := reach_map.1 h; simp
    · exact same h
  case some.prove id y v =>
    by_cases w : y.who = i ∧ i ∈ p.set ∧ y.n < p.order.size
    swap; · rw [if_neg w] at h; exact same h
    rw [if_pos w] at h
    obtain ⟨a, -, h⟩ := reach_bind.1 h
    obtain ⟨b, -, h⟩ := reach_bind.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 h)
    simp
theorem check_grows {c} {y : Ask Γ} {r} (h : Reach (r, z') (check c y z)) : Grows (fun id => ∃ S B, y = .join id S B) z z' := by
  obtain ⟨-, -, rfl⟩ | ⟨p, p', e, rfl, u⟩ := reach_check h
  · exact .refl _
  intro id
  by_cases n : id = y.pool
  swap; · rw [update_of_ne n]; exact ⟨.inl, (Grows.refl (N := fun _ => True) z id).2⟩
  subst n
  refine ⟨fun a => .inr ?_, fun q a => ?_⟩
  · cases y <;> first | exact ⟨_, _, rfl⟩ | cases a.symm.trans e
  · obtain rfl : p = q := by rcases poolFor_some e with w | w <;> simp_all
    exact ⟨p', update_self .., (served u).keep.1, fun l => ((served u).entries l).1, served_tossed u⟩
/-- What a run keeps of the one honest member: the key, the approval, and the pools of the check. -/
structure Ran (x : Party Γ.ρ) (N : Sid → Prop) (g g' : Config (counted Γ κ)) : Prop where
  later : Good g' ∧ Later g g'
  grows : Grows N g.shared g'.shared
  bound : ∀ id b, Bound g id b x → Bound g' id b x
  key : (g'.state x).1.1 = (g.state x).1.1
  others : ∀ j, j ≠ x → g'.state j = g.state j
theorem Ran.trans {N g''} (a : Ran x N g g') (b : Ran x N g' g'') : Ran x N g g'' :=
  ⟨⟨b.later.1, a.later.2.trans b.later.2⟩, a.grows.trans b.grows, fun _ _ c => b.bound _ _ (a.bound _ _ c), b.key.trans a.key, fun j n => (b.others j n).trans (a.others j n)⟩
theorem Ran.mono {N N'} (a : Ran x N g g') (h : ∀ id, N id → N' id) : Ran x N' g g' := ⟨a.later, fun id => ⟨fun c => ((a.grows id).1 c).imp_right (h id), (a.grows id).2⟩, a.bound, a.key, a.others⟩
theorem Ran.honest {N} (a : Ran x N g g') (h : ¬ g.log.Corrupt x) : ¬ g'.log.Corrupt x := a.later.2.1 ▸ h
theorem via_move {y} (u : Via (model Γ κ).answer (move y) g () g') : ∃ r, Reach (r, g') ((model Γ κ).answer y g) := have ⟨r, v, _⟩ := via_map.1 u; ⟨r, via_call.1 v⟩
theorem ran_ideal {c y} (h : Good g) (hc : ∀ i ∈ c, g.log.Corrupt i) (u : Via (model Γ κ).answer (move (.ideal c y)) g () g') :
    Ran x (fun id => ∃ S B, y = .join id S B) g g' ∧ g'.state = g.state ∧ ∃ r, Reach (r, g'.shared) (check c y g.shared) := by
  obtain ⟨r, u⟩ := via_move u
  have := answer_good h u
  rw [Model.answer, if_pos hc] at u
  obtain ⟨⟨_, z⟩, v, ⟨⟩⟩ := reach_map.1 u
  exact ⟨⟨this, check_grows v, fun _ _ c => c, rfl, fun _ _ => rfl⟩, rfl, _, v⟩
/-- The calls of a step that is no join make no pool. -/
theorem link_grows {α : Type} {p : Calls Γ α} {a} (u : Via (link x) p z a z') : Grows (fun _ => True) z z' :=
  ((calm_all p).via (E := Grows fun _ => True) .refl .trans (fun y s r t _ w => by
    rcases y with y | y
    · obtain ⟨_, -, ⟨⟩⟩ := reach_map.1 w; exact .refl _
    · exact fun id => ⟨fun _ => .inr trivial, (check_grows w id).2⟩) u).2
theorem step_key {run y s r s'} (u : Via (link x) (step κ x run y s) z (r, s') z') : s'.1.1 = s.1.1 := by
  have go {y'} {f : (Said Γ × Ledger Γ) × Vault Γ × Mark → Said Γ × State Γ} (hf : ∀ a, (f a).2.1.1 = s.1.1) (v : Via (link x) (f <$> below x run y' s) z (r, s') z') : s'.1.1 = s.1.1 := by
    obtain ⟨a, -, e⟩ := via_map.1 v; have := hf a; rwa [e] at this
  have same {a : Said Γ × State Γ} (ha : a.2.1.1 = s.1.1) (v : Via (link x) (pure a) z (r, s') z') : s'.1.1 = s.1.1 := by rwa [(via_pure.1 v).1] at ha
  rcases y with c | (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact go (fun _ => rfl) u | exact same rfl u | skip
  all_goals
    simp only [step] at u
    repeat' first | exact go (fun _ => rfl) u | exact same rfl u | split at u
theorem ran_step {y} (h : Good g) (hx : ¬ g.log.Corrupt x) (fresh : y.isLeft → ∀ t, ¬ g.log.Started x 0 t) (u : Via (model Γ κ).answer (move (.step x 0 y)) g () g') :
    Ran x (fun _ => True) g g' ∧ ∃ r, Via (link x) (step κ x 0 y (g.state x)) g.shared (r, g'.state x) g'.shared ∧ ∀ id b, Binds y r id b → Bound g' id b x := by
  obtain ⟨r, u⟩ := via_move u
  have := answer_good h u
  obtain ⟨-, -, c | ⟨c, t, d⟩⟩ | ⟨-, r, s, z, v, -, rfl⟩ := reach_step u
  exacts [(hx c).elim, (fresh c t d).elim, ⟨⟨this, link_grows v, fun _ _ ⟨run, e, sd, m⟩ => ⟨run, e, sd, List.mem_cons_of_mem _ m⟩, by simpa using step_key v, fun _ n => update_of_ne n ..⟩, r, by simpa using v,
    fun _ _ ⟨e, sd, a, b⟩ => ⟨0, e, sd, a ▸ b ▸ List.mem_cons_self⟩⟩]

/-! ## The parts of the runs -/
/-- The public state and the tally of `x`. -/
abbrev ledger (g : Config (counted Γ κ)) (x : Party Γ.ρ) : Ledger Γ := (g.state x).1.2.1
abbrev tally (g : Config (counted Γ κ)) (x : Party Γ.ρ) : Tally Γ := (g.state x).2
theorem run_approving {C k d K} (hx : x ∉ C) (u : Via (model Γ κ).answer (approving x S k) (first κ C k d K) () g) :
    Ran x (fun _ => True) (first κ C k d K) g ∧ (ledger g x).approved 0 ≠ none ∧ (ledger g x).pools = (fun _ => none) ∧ tally g x = {} ∧ g.shared = fun _ => none := by
  obtain ⟨a, r, v, -⟩ := ran_step first_good (mt first_corrupt.1 hx) (fun _ t ⟨_, _, m⟩ => by simp [first] at m) u
  obtain ⟨_, _, _, _, w, e⟩ := via_go v
  obtain ⟨f, t⟩ := via_pure.1 w
  rw [if_pos (by rfl)] at f
  cases f
  obtain ⟨-, e⟩ := Prod.mk.inj e
  exact ⟨a, by rw [ledger, ← e]; simp, by rw [ledger, ← e]; rfl, by rw [tally, ← e]; rfl, (Prod.mk.inj t).2.symm⟩
theorem op_joins {k v r} (new : z id = none) (ad : Admits κ S B) (mem : x ∈ S) (h : Via (link x) (operate k x (.join id S B) v) z r z') :
    r.1 = true ∧ Grows (· = id) z z' ∧ ∃ q, z' id = some q ∧ q.set = S ∧ q.entries x ≠ none := by
  obtain ⟨ok, z₁, u, h⟩ := via_bind.1 h
  have a := check_grows (via_ask' u)
  obtain ⟨e, -⟩ | ⟨p, p', e, rfl, w⟩ := reach_check (via_ask' u) <;> simp only [poolFor, new, Option.none_or, if_pos (And.intro ad.2.1 ad.2.2.2.1)] at e
  · cases e
  cases e
  have := reach_pure.1 w
  rw [if_pos ⟨rfl, rfl, mem, notMem_empty _, rfl⟩] at this
  cases this
  obtain ⟨d, _, w', h⟩ := via_bind.1 h
  cases via_sample w'
  obtain ⟨_, z₂, w', h⟩ := via_bind.1 h
  obtain ⟨rfl, rfl⟩ := via_pure.1 h
  have b := check_grows (via_ask' w')
  refine ⟨rfl, Grows.trans (fun id' => ⟨fun c => ((a id').1 c).imp_right (by rintro ⟨_, _, ⟨⟩⟩; rfl), (a id').2⟩) fun id' => ⟨fun c => ((b id').1 c).imp_right nofun, (b id').2⟩, ?_⟩
  obtain ⟨e, -⟩ | ⟨p, p', e, rfl, w''⟩ := reach_check (via_ask' w') <;> simp only [poolFor, Ask.pool, update_self] at e <;> cases e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 w'')
  exact ⟨_, update_self .., by split_ifs <;> rfl, by rw [if_pos ⟨mem, rfl⟩]; simp⟩
theorem via_seq {α : Type} {p : Moves Γ κ Unit} {q : Moves Γ κ α} {a} (u : Via (model Γ κ).answer (do p; q) g a g') : ∃ t, Via (model Γ κ).answer p g () t ∧ Via (model Γ κ).answer q t a g' :=
  have ⟨_, t, v⟩ := via_bind.1 u; ⟨t, v⟩
theorem run_join (h : Good g) (hx : ¬ g.log.Corrupt x) (ad : Admits κ S B) (mem : x ∈ S) (new : g.shared id = none) (nb : (ledger g x).pools id = none) (u : Via (model Γ κ).answer (send x (.join id S B)) g () g') :
    Ran x (· = id) g g' ∧ if κ.Room ((tally g x).marks S) then ledger g' x = { ledger g x with pools := update (ledger g x).pools id (some { set := S, order := B }) } ∧
      tally g' x = (if κ.early then (tally g x).mark id S else tally g x) ∧ ∃ q, g'.shared id = some q ∧ q.set = S ∧ q.entries x ≠ none else g'.state x = g.state x ∧ g'.shared = g.shared := by
  obtain ⟨a, r, v, -⟩ := ran_step h hx (fun c => by cases c) u
  simp only [step] at v
  by_cases c : κ.Room ((tally g x).marks S)
  · rw [if_pos ⟨ad.1, ad.2.2.2.2.1, ad.2.2.2.2.2.1, c⟩] at v
    obtain ⟨_, _, _, _, w, e⟩ := via_go v
    rw [control, if_pos ⟨nb, mem, ad.2.2.1⟩] at w
    obtain ⟨ok, u₁, o, w⟩ := via_bind.1 w
    obtain ⟨_, o, -⟩ := does_op o
    obtain ⟨t, grow, q⟩ := op_joins new ad mem o
    cases t
    obtain ⟨f, t⟩ := via_pure.1 w
    cases f; cases t
    obtain ⟨-, e⟩ := Prod.mk.inj e
    exact ⟨⟨a.later, grow, a.bound, a.key, a.others⟩, by rw [if_pos c]; exact ⟨by rw [ledger, ← e], by rw [tally, ← e]; simp, q⟩⟩
  · rw [if_neg fun d => c d.2.2.2] at v
    obtain ⟨e, t⟩ := via_pure.1 v
    exact ⟨⟨a.later, t ▸ .refl _, a.bound, a.key, a.others⟩, by rw [if_neg c]; exact ⟨(Prod.mk.inj e).2.symm, t.symm⟩⟩
theorem run_enters {l : List (Party Γ.ρ)} (h : Good g) (bad : ∀ j ∈ l, g.log.Corrupt j) (u : Via (model Γ κ).answer (l.forM fun j => move (.ideal (some j) (.enter id fun _ => none))) g () g') :
    Ran x (fun _ => False) g g' ∧ g'.state = g.state ∧ ∀ q, g.shared id = some q → ∃ q', g'.shared id = some q' ∧ ∀ j ∈ l, j ∈ q.set → q'.entries j ≠ none := by
  induction l generalizing g with
  | nil => cases (via_pure.1 u).2; exact ⟨⟨⟨h, .refl _⟩, .refl _, fun _ _ c => c, rfl, fun _ _ => rfl⟩, rfl, fun q a => ⟨q, a, nofun⟩⟩
  | cons j l ih =>
    obtain ⟨t, v, u⟩ := via_seq u
    obtain ⟨a, s, _, w⟩ := ran_ideal (x := x) h (fun _ e => Option.mem_some_iff.1 e ▸ bad j List.mem_cons_self) v
    obtain ⟨b, s', all⟩ := ih a.later.1 (fun i m => a.later.2.1 ▸ bad i (List.mem_cons_of_mem _ m)) u
    refine ⟨(a.mono nofun).trans b, s'.trans s, fun q c => ?_⟩
    obtain ⟨e, -⟩ | ⟨p, p', e, f, w⟩ := reach_check w <;> cases c.symm.trans e
    obtain ⟨-, w⟩ := Prod.mk.inj (reach_pure.1 w)
    have f : t.shared id = some p' := (congrFun f id).trans (update_self ..)
    obtain ⟨q', d, all⟩ := all p' f
    obtain ⟨q'', d', -, more, -⟩ := (b.grows id).2 p' f
    cases d.symm.trans d'
    refine ⟨q', d, fun i m mem => (List.mem_cons.1 m).elim (fun e => e ▸ more j ?_) fun m => all i m (w ▸ by split_ifs <;> exact mem)⟩
    subst w
    split_ifs with n
    exacts [by simp, fun e' => n ⟨e ▸ mem, e'⟩]
theorem run_tossing (h : Good g) (bad : ∀ j, g.log.Corrupt j ↔ j ∈ S.erase x) (ad : Admits κ S B) (mem : x ∈ S) (new : g.shared id = none) (nb : (ledger g x).pools id = none)
    (u : Via (model Γ κ).answer (tossing x S B id) g () g') : Ran x (· = id) g g' ∧ if κ.Room ((tally g x).marks S) then
      (∃ t, ledger g' x = { ledger g x with pools := update (ledger g x).pools id (some { set := S, order := B, tag := some t }) }) ∧
      tally g' x = (if κ.early then (tally g x).mark id S else tally g x) ∧ ∃ q, g'.shared id = some q ∧ q.set = S ∧ q.tossed ≠ none else ledger g' x = ledger g x ∧ tally g' x = tally g x := by
  have hx : ¬ g.log.Corrupt x := mt (bad x).1 (notMem_erase x S)
  obtain ⟨g₁, u₁, u⟩ := via_seq u
  obtain ⟨g₂, u₂, u⟩ := via_seq u
  obtain ⟨g₃, u₃, u⟩ := via_seq u
  obtain ⟨a₁, r₁⟩ := run_join h hx ad mem new nb u₁
  obtain ⟨a₂, s₂, r₂⟩ := run_enters (x := x) a₁.later.1 (fun j m => a₁.later.2.1 ▸ (bad j).2 (mem_toList.1 m)) u₂
  obtain ⟨a₃, s₃, _, r₃⟩ := ran_ideal (x := x) a₂.later.1 (fun _ c => by cases c) u₃
  have a := a₁.trans ((a₂.mono nofun).trans (a₃.mono nofun))
  obtain ⟨a₄, r, v, -⟩ := ran_step a.later.1 (a.honest hx) (fun c => by cases c) u
  obtain ⟨_, _, _, _, w, e⟩ := via_go v
  obtain ⟨-, e⟩ := Prod.mk.inj e
  rw [control, s₃, s₂] at w
  rw [s₃, s₂] at e
  by_cases c : κ.Room ((tally g x).marks S)
  · rw [if_pos c] at r₁ ⊢
    obtain ⟨l₁, t₁, q, q₁, q₂, q₃⟩ := r₁
    obtain ⟨q', q₄, all⟩ := r₂ q q₁
    obtain ⟨q'', q₅, s', more, -⟩ := (a₂.grows id).2 q q₁
    cases q₄.symm.trans q₅
    have tossed : ∃ p, g₃.shared id = some p ∧ p.set = S ∧ p.tossed ≠ none := by
      obtain ⟨e, -⟩ | ⟨p, p', e, f, w⟩ := reach_check r₃ <;> cases q₄.symm.trans e
      refine ⟨p', (congrFun f id).trans (update_self ..), (served w).keep.1.trans (s'.trans q₂), ?_⟩
      by_cases n : q'.tossed = none
      · simp only [Pool.serve] at w
        rw [if_pos ⟨n, fun l m => (eq_or_ne l x).elim (fun e => e ▸ more x q₃) fun ne => all l (mem_toList.2 (mem_erase.2 ⟨ne, q₂ ▸ s' ▸ m⟩)) (s' ▸ m)⟩] at w
        obtain ⟨_, -, ⟨⟩⟩ := reach_map.1 w; simp
      · exact served_tossed w n
    obtain ⟨p, p₁, p₂, p₃⟩ := tossed
    rw [show (g₁.state x).1.2.1 = _ from l₁] at w
    simp only [update_self] at w
    obtain ⟨t, u₁, o, w⟩ := via_bind.1 w
    obtain ⟨_, o, -⟩ := does_op o
    obtain ⟨t', o', ⟨⟩⟩ := via_map.1 o
    obtain ⟨e', -⟩ | ⟨_, p', e', f, o''⟩ := reach_check (via_ask' o') <;> cases p₁.symm.trans e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reach_pure.1 o'')
    obtain ⟨τ, p₄⟩ := Option.ne_none_iff_exists'.1 p₃
    obtain ⟨f', t⟩ := via_pure.1 w
    rw [if_pos (by simp [p₄])] at f'
    cases f'
    have same : g'.shared = g₃.shared := ((congrArg Prod.snd t).symm.trans f).trans (by rw [Ask.pool, ← p₁, update_eq_self])
    exact ⟨a.trans ⟨a₄.later, same ▸ .refl _, a₄.bound, a₄.key, a₄.others⟩, ⟨τ.tag, by rw [ledger, ← e]; simp [p₄]⟩, by rw [tally, ← e]; exact t₁, p, same ▸ p₁, p₂, p₃⟩
  rw [if_neg c] at r₁ ⊢
  rw [r₁.1] at w e
  simp only [show (g.state x).1.2.1.pools id = none from nb] at w
  obtain ⟨f, t⟩ := via_pure.1 w
  cases f
  exact ⟨a.trans ⟨a₄.later, (show g₃.shared = g'.shared from congrArg Prod.snd t) ▸ .refl _, a₄.bound, a₄.key, a₄.others⟩, by rw [ledger, ← e], by rw [tally, ← e]⟩
theorem ran_binding {b} (h : Good g) (hx : ¬ g.log.Corrupt x) (u : Via (model Γ κ).answer (binding x id b) g () g') : Ran x (fun _ => True) g g' ∧ ((ledger g x).pools id = none → ledger g' x = ledger g x) := by
  obtain ⟨g₁, u₁, u⟩ := via_seq u
  obtain ⟨a₁, _, v₁, -⟩ := ran_step h hx (fun c => by cases c) u₁
  obtain ⟨a₂, _, v₂, -⟩ := ran_step a₁.later.1 (a₁.honest hx) (fun c => by cases c) u
  refine ⟨a₁.trans a₂, fun n => ?_⟩
  obtain ⟨_, _, _, _, w, e⟩ := via_go v₁
  simp only [control, show (g.state x).1.2.1.pools id = none from n] at w
  cases (via_pure.1 w).1
  have l₁ : ledger g₁ x = ledger g x := by rw [ledger, ← (Prod.mk.inj e).2]
  simp only [step, show (g₁.state x).1.2.1.pools id = none from (congrFun (congrArg Ledger.pools l₁) id).trans n] at v₂
  rw [ledger, ← (Prod.mk.inj (via_pure.1 v₂).1).2]; exact l₁
theorem run_binding {b p} (h : Good g) (hx : ¬ g.log.Corrupt x) (hp : (ledger g x).pools id = some p) (tag : p.tag ≠ none) (lt : b < p.order.blocks) (st : p.stage b = .fresh) (ok : (ledger g x).approved 0 ≠ none)
    (room : id ∈ (tally g x).flags ∨ ¬ κ.early ∧ κ.Room ((tally g x).marks p.set)) (u : Via (model Γ κ).answer (binding x id b) g () g') :
    Bound g' id b x ∧ (ledger g' x).approved = (ledger g x).approved ∧ tally g' x = (if id ∈ (tally g x).flags then tally g x else (tally g x).mark id p.set) ∧ ∃ v, (ledger g' x).pools = update (ledger g x).pools id
      (some (spent { p with stage := update p.stage b (.bound v) } fun b' y => κ.drops ∧ b' ≠ b ∧ b' % κ.lanes = b % κ.lanes ∧ Pending y)) := by
  obtain ⟨g₁, u₁, u⟩ := via_seq u
  obtain ⟨a₁, _, v₁, -⟩ := ran_step h hx (fun c => by cases c) u₁
  obtain ⟨-, _, v₂, bnd⟩ := ran_step a₁.later.1 (a₁.honest hx) (fun c => by cases c) u
  obtain ⟨_, _, _, _, w, e⟩ := via_go v₁
  simp only [control, show (g.state x).1.2.1.pools id = some p from hp] at w
  rw [if_pos ⟨tag, lt, st⟩] at w
  obtain ⟨_, _, -, w⟩ := via_bind.1 w
  cases (via_pure.1 w).1
  have l₁ : ledger g₁ x = (ledger g x).staged id p b .committed := by rw [ledger, ← (Prod.mk.inj e).2]
  have t₁ : tally g₁ x = tally g x := by rw [tally, ← (Prod.mk.inj e).2]
  have p₁ : (g₁.state x).1.2.1.pools id = some { p with stage := update p.stage b .committed } := (congrFun (congrArg Ledger.pools l₁) id).trans (update_self ..)
  have ok₁ : (g₁.state x).1.2.1.approved 0 ≠ none := (congrArg Ledger.approved l₁).symm ▸ ok
  simp only [step, p₁] at v₂
  rw [if_pos ⟨ok₁, update_self ..⟩, if_pos (show _ ∈ (tally g₁ x).flags ∨ _ ∧ κ.Room ((tally g₁ x).marks _) from t₁ ▸ room)] at v₂
  obtain ⟨_, _, _, _, w, e⟩ := via_go v₂
  obtain ⟨⟨sd, v, rfl, rfl⟩, -⟩ := does_reveal p₁ ok₁ (update_self ..) w
  obtain ⟨y, f⟩ := Prod.mk.inj e
  refine ⟨bnd id b ⟨0, sd, rfl, y.symm⟩, by rw [ledger, ← f]; exact (congrArg Ledger.approved l₁ :), by rw [tally, ← f, ← t₁], v, ?_⟩
  rw [ledger, ← f]
  refine (spend_some (l := Ledger.staged ..) (update_self ..) _).trans ?_
  simp only [Ledger.staged, update_idem, show (g₁.state x).1.2.1 = _ from l₁]

end Glaze.Game.Joined.Counted
