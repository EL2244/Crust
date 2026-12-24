import Seed.Proof.PhaseKemBad
import Seed.Proof.PhaseKemJam
import Common.Tools.Calls
/-! # The claims with a real KEM, from those of Seed.Statement.Phase -/
namespace Seed.Phase.Host
open Classical Finset
variable {F : Type} [Field F] {τ : Types} {g : Host F τ} {σ : Scene F τ} {j : F} {x : Inbox F τ}
theorem step_some {m y} (h : g.out σ j x = some (m, y)) : let σ' := g.step σ (.round j x)
    σ'.corrupt = σ.corrupt ∧ σ'.wiped = σ.wiped ∧ σ'.exposed = σ.exposed ∧ σ'.mem = Function.update σ.mem j m ∧
    σ'.log = (y.map fun y => (j, y.1, y.2.1)).toList ++ σ.log ∧ (∀ n s, σ'.board n s = if n = nameOf g.plan (σ.mem j) ∧
      (σ.mem j).last = some s then σ.board n s <|> some fun i => (g.heard σ j x s i).map (·.1) else σ.board n s) ∧
    (σ'.late ↔ σ.late ∨ ¬ g.Timely σ j x ∨ g.Jammed σ j x) ∧ σ'.fixed = σ.fixed ∧
    (σ'.secret = if m.went ∧ σ.secret = none then
      some (if τ.f < #(m.out ∪ σ.exposed) then none else some (g.family σ m 0)) else σ.secret) ∧
    ∀ n, σ'.final n = if n = nameOf g.plan (σ.mem j) ∧ (σ.mem j).last = some .reveal then σ.final n <|>
      some (signed (g.filtered σ x)) else σ.final n := by
  intro σ'
  simp only [σ', step, h, and_true, implies_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
end Seed.Phase.Host
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f)
def toState (σ : Scene F w.τ) : (fixedGame kem x w).State :=
  { corrupt := σ.corrupt, wiped := σ.wiped, exposed := σ.exposed, mem := σ.mem, log := σ.log, board := σ.board
    final := σ.final, late := σ.late, fixed := σ.fixed, secret := σ.secret }
def oraclesOf (z : (fixedGame kem x w).Draws) : Oracles w.toCore := ((z.values, z.blind), z.stream, z.weigh)

variable {kem x} {z : (fixedGame kem x w).Draws} {σ : Scene F w.τ} {j : F} {y : Inbox F w.τ} {N B : ℕ} {η γ : ℝ}
local notation "W₀" => RW kem (x, oraclesOf kem x z)
local notation "g₀" => host w (Prod.fst x) (addressed kem x) (oraclesOf kem x z)
theorem fil_eq : Game.filtered (toState kem x σ) y = fil σ y := by
  have : Game.Counts (toState kem x σ) = Counts σ := funext₃ fun _ _ _ => funext fun _ =>
    propext (and_congr_right fun _ => (true_and _).symm.to_iff)
  rw [Game.filtered, this]
  rfl
theorem heard_eq : Game.heard (toState kem x σ) j y = hear σ j y := by rw [Game.heard, fil_eq]; rfl
theorem tables_eq : Core.tables z (toState kem x σ).shift = (W₀).tab := by
  simp only [Core.tables, toState, Pi.zero_apply, map_zero, add_zero, neg_zero, Prod.mk_zero_zero, ite_self, sub_zero]
  exact congrArg (fun t => (⟨_, _, t, _, _, _⟩ : Tables F w.τ)) (funext₃ fun r i s =>
    (congrArg (z.values r i s + ·) (ite_self (0 : I → F))).trans (add_zero _))
theorem out_eq (h : ¬ Refused kem (x, oraclesOf kem x z) σ (.act (.round j y))) :
    Game.out z (toState kem x σ) j y = (W₀).out σ j y := by
  unfold Game.out World.out
  rw [fil_eq, tables_eq]
  by_cases a : Allowed σ j
  swap
  · rw [if_neg a]; exact if_neg fun b => a ⟨b.1, b.2.1, b.2.2.1⟩
  rw [if_pos a]
  refine if_pos ⟨a.1, a.2.1, a.2.2, fun b => h ?_⟩
  unfold Game.Fail at b
  rw [heard_eq] at b
  obtain ⟨b1, b2, b3, i, b4, b5, b6⟩ := b
  refine ⟨a, ⟨b1, b2, b3⟩, i, b4, fun c => b6 (.inl c), ?_⟩
  rw [rn_join b1]
  exact ⟨b5, fun c => b6 (.inr c)⟩
attribute [local irreducible] catchUp in
theorem jammed_eq : Game.Jammed (toState kem x σ) j y ↔ (g₀).Jammed σ j y := by
  refine Iff.trans ?_ (jam_iff (W := W₀)).symm
  have e : catchUp (fixedGame kem x w).plan (σ.mem j) (fil σ y) = catchUp (pl w) (σ.mem j) (fil σ y) :=
    catchUp_on (q := pl w) (κ := addressed kem x)
  unfold Game.Jammed
  dsimp only
  rw [heard_eq, fil_eq, show (toState kem x σ).mem j = σ.mem j from rfl]
  refine and_congr_right fun c => ?_
  rw [rn_reveal c, ← e]
  exact ⟨fun ⟨i, l, s, a, s', b, d', d, g⟩ => ⟨i, l, s, s', a, b, d', d, not_or.1 g⟩,
    fun ⟨i, l, s, s', a, b, d', d, g⟩ => ⟨i, l, s, a, s', b, d', d, not_or.2 g⟩⟩
theorem round_eq (h : ¬ Refused kem (x, oraclesOf kem x z) σ (.act (.round j y))) :
    Game.reply z (toState kem x σ) true (.round j y) = ((W₀).serve σ (.act (.round j y))).1 ∧
      Game.step z (toState kem x σ) true (.round j y) = toState kem x ((W₀).serve σ (.act (.round j y))).2 := by
  have e := out_eq h
  have ho := host_out (W := W₀) (σ := σ) (j := j) (x := y)
  rcases e' : (W₀).out σ j y with _ | ⟨m, o⟩ <;> rw [e'] at e ho
  · have b : Game.before z (toState kem x σ) true j y = toState kem x σ := by rw [Game.before, e]
    refine ⟨(congrArg (fun s => (Game.out z s j y).map Prod.snd) b).trans ?_, ?_⟩
    · exact (congrArg (Option.map Prod.snd) e).trans (congrArg (Option.map Prod.snd) ho).symm
    · change Game.record z (Game.before z _ true j y) j y = toState kem x (Host.step _ σ (.round j y))
      rw [b, Game.record, e, Host.step_none ho]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := Host.step_some ho
  change (((W₀).serve σ (.act (.round j y))).2).corrupt = _ at h1
  have b : Game.before z (toState kem x σ) true j y =
      { toState kem x σ with secret := ((W₀).serve σ (.act (.round j y))).2.secret } := by
    rw [Game.before, e, show ((W₀).serve σ (.act (.round j y))).2.secret = _ from h9]
    dsimp only
    by_cases c : m.went ∧ σ.secret = none
    · rw [if_pos c, if_pos (show m.went ∧ (toState kem x σ).secret = none from c), Game.goOn]
      by_cases d : f < #(m.out ∪ σ.exposed)
      · rw [if_pos d, if_pos (show f < #(m.out ∪ (toState kem x σ).exposed) from d)]
      · rw [if_neg d, if_neg (show ¬ f < #(m.out ∪ (toState kem x σ).exposed) from d), if_pos rfl,
          show Game.family (toState kem x σ) m = (host w (W₀).x.1 ((W₀).kem (.act (.round j y))) (W₀).z).family σ m from
            congrArg₂ (Seed.through (F := F) (M := V → F)) (Finset.ext fun i => by simp only [mem_filter]; rfl) rfl]
    · rw [if_neg c, if_neg (show ¬ (m.went ∧ (toState kem x σ).secret = none) from c)]
      rfl
  have e2 : ∀ s, Game.out z { toState kem x σ with secret := s } j y = some (m, o) := fun _ => e
  refine ⟨(congrArg (fun s => (Game.out z s j y).map Prod.snd) b).trans ?_, ?_⟩
  · exact (congrArg (Option.map Prod.snd) (e2 _)).trans (congrArg (Option.map Prod.snd) ho).symm
  change Game.record z (Game.before z _ true j y) j y = _
  rw [b, Game.record, e2]
  have t : Game.Timely (toState kem x σ) j y ↔ (g₀).Timely σ j y := by
    unfold Game.Timely
    rw [heard_eq, fil_eq]
    rfl
  simp only [toState, Core.State.mk.injEq, and_true]
  refine ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, funext₂ fun n s => ?_, funext fun n => ?_, Bool.eq_iff_iff.2 ?_,
    h8.symm⟩
  · refine Eq.trans ?_ (h6 n s).symm
    by_cases c : n = nameOf (pl w) (σ.mem j) ∧ (σ.mem j).last = some s
    · exact ((if_pos c).trans (congrArg (fun t : Step → F → Option (Got F w.τ) => σ.board n s <|>
        some fun i => (t s i).map (·.1)) heard_eq)).trans (if_pos c).symm
    · exact (if_neg c).trans (if_neg c).symm
  · refine Eq.trans ?_ (h10 n).symm
    by_cases c : n = nameOf (pl w) (σ.mem j) ∧ (σ.mem j).last = some .reveal
    · exact ((if_pos c).trans (congrArg (fun t : Inbox F w.τ => σ.final n <|> some (Host.signed t)) fil_eq)).trans
        (if_pos c).symm
    · exact (if_neg c).trans (if_neg c).symm
  · refine Iff.trans ?_ h7.symm
    simp only [Bool.or_eq_true, or_assoc]
    exact or_congr_right (or_congr (decide_eq_true_iff.trans (not_congr t)) (decide_eq_true_iff.trans jammed_eq))

/-- Until a call is refused, the two games answer alike. -/
theorem lower_val (E : α → Scene F w.τ → Prop) (E' : α → (fixedGame kem x w).State → Prop)
    (hE : ∀ a σ, E a σ → E' a (toState kem x σ)) (𝒜 : KAdversary w.toCore Sd Cn α) (xs : List (KCall w.toCore))
    (l : List (fixedGame kem x w).Call) (hl : l.foldr (fun c s => Game.step z s true c) (fixedGame kem x w).init =
      toState kem x ((W₀).after xs)) :
    Tree.val (W₀).ans (fun a ys => if E a ((W₀).after ys) ∧ ¬ Bad kem (x, oraclesOf kem x z) ys then 1 else 0) 𝒜 xs ≤
      Tree.val (fun l c => Game.reply z (l.foldr (fun c s => Game.step z s true c) (fixedGame kem x w).init) true c)
        (fun a l => if E' a (l.foldr (fun c s => Game.step z s true c) (fixedGame kem x w).init) then 1 else 0)
        (lower kem x 𝒜) l := by
  induction 𝒜 generalizing xs l with
  | ret a =>
    change (if _ then _ else _) ≤ if _ then _ else _
    split_ifs with c1 c2
    · rfl
    · exact absurd (hl ▸ hE _ _ c1.1) c2
    all_goals exact zero_le
  | draw q t ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs l hl
  | ask u t ih =>
    by_cases hr : Refused kem (x, oraclesOf kem x z) ((W₀).after xs) u
    · have : ∀ (p : KAdversary w.toCore Sd Cn α) ys, u :: xs <:+ ys → Tree.val (W₀).ans (fun a ys =>
          if E a ((W₀).after ys) ∧ ¬ Bad kem (x, oraclesOf kem x z) ys then 1 else 0) p ys = 0 := fun p => by
        induction p with
        | ret a => exact fun ys h => if_neg fun c => c.2 ⟨u, xs, h, hr⟩
        | draw q t ih => intro ys h; simp only [Tree.val, ih _ ys h, mul_zero, tsum_zero]
        | ask v t ih => exact fun ys h => ih _ _ (h.trans (List.suffix_cons _ _))
      exact (this _ _ List.suffix_rfl).trans_le zero_le
    have one : ∀ (c : (fixedGame kem x w).Call) (v : c.Reply → u.Reply Sd Cn),
        v (Game.reply z (toState kem x ((W₀).after xs)) true c) = (W₀).ans xs u →
        Game.step z (toState kem x ((W₀).after xs)) true c = toState kem x ((W₀).after (u :: xs)) →
        Tree.val (W₀).ans (fun a ys => if E a ((W₀).after ys) ∧ ¬ Bad kem (x, oraclesOf kem x z) ys then 1 else 0)
          (t ((W₀).ans xs u)) (u :: xs) ≤ Tree.val (fun l c => Game.reply z (l.foldr (fun c s => Game.step z s true c)
            (fixedGame kem x w).init) true c) (fun a l => if E' a (l.foldr (fun c s => Game.step z s true c)
            (fixedGame kem x w).init) then 1 else 0) (lower kem x (t (v (Game.reply z (l.foldr (fun c s =>
              Game.step z s true c) (fixedGame kem x w).init) true c)))) (c :: l) := fun c v h1 h2 => by
      rw [hl, h1]
      exact ih _ _ _ (by rw [List.foldr_cons, hl, h2])
    generalize hσ : (W₀).after xs = σ at hr
    have e : ∀ u, (W₀).after (u :: xs) = ((W₀).serve σ u).2 ∧ (W₀).ans xs u = ((W₀).serve σ u).1 :=
      fun u => hσ ▸ ⟨rfl, rfl⟩
    rw [hσ, (e u).1, (e u).2] at one
    change Tree.val _ _ (t ((W₀).ans xs u)) (u :: xs) ≤ _
    rw [(e u).2]
    rcases u with (j | j | ⟨j, y⟩ | r) | (⟨r, i, s⟩ | a | a | ⟨n, i⟩ | _) | ⟨r, b, i, j, κ⟩ | ⟨r, b, i, d⟩
    · refine one (.corrupt j) id rfl ?_
      change _ = toState kem x (Host.step _ σ (.corrupt j))
      rw [Game.step, Host.step, apply_ite (toState kem x), apply_ite (toState kem x)]
      exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl)
    · exact one (.erase j) id rfl rfl
    · exact one (.round j y) id (round_eq hr).1 (round_eq hr).2
    · refine one (.fix r) id rfl ?_
      change _ = toState kem x (Host.step _ σ (.fix r))
      rw [Game.step, Host.step, apply_ite (toState kem x)]
      exact if_congr Iff.rfl rfl rfl
    · refine one (.coins r i s) (·.getD 0) ?_ rfl
      rw [Game.reply, tables_eq]
      split_ifs with c
      · rfl
      · exact absurd ⟨not_not.1 (not_or.1 c).1, (not_or.1 c).2⟩ hr
    · exact ih _ (_ :: xs) l (by rw [(e _).1, hl, hσ]; rfl)
    · exact ih _ (_ :: xs) l (by rw [(e _).1, hl, hσ]; rfl)
    · refine one (.coins (n, fun _ => none) i (x.1 n i)) (·.map fun _ => x.1 n i) ?_ rfl
      change _ = if (W₀).Read σ n i then some (x.1 n i) else none
      rw [Game.reply]
      by_cases c : (W₀).Read σ n i
      · rw [if_pos c, if_pos (.inr c)]; rfl
      · rw [if_neg c, if_neg fun d => d.elim (· rfl) c]; rfl
    · exact one .secret id rfl rfl
    · refine one (.hashStream r b i j κ) (·.getD 0) ?_ rfl
      rw [Game.reply, tables_eq, if_pos (by_contra fun c => ?_)]
      · rfl
      simp only [Game.Open, not_or, not_not] at c
      refine hr ⟨c.2.2.1, c.2.1, c.2.2.2, ?_⟩
      have := c.1
      rw [Core.shared, c.2.2.1] at this
      exact Option.some.inj this
    · exact one (.hashWeigh r b i d) id rfl rfl

theorem play_map {β : Type} {u : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} (real : Bool)
    (𝒜 : u.Adversary α) (t : α → β) (E : β → u.Draws → u.State → Prop) :
    Game.play real (t <$> 𝒜) E = Game.play real 𝒜 fun a => E (t a) := by
  unfold Game.play
  rw [Tree.chance_any, Tree.chance_any, Tree.prob, Tree.prob]
  simp only [Tree.val_map]
theorem play_not {u : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} (real : Bool)
    (𝒜 : u.Adversary α) (E : α → u.Draws → u.State → Prop) :
    Game.play real 𝒜 (fun a z σ => ¬ E a z σ) = 1 - Game.play real 𝒜 E := by
  unfold Game.play
  rw [Tree.chance_any, Tree.chance_any, Tree.toReal_not]
variable (kem x) in
def drawsEquiv : (fixedGame kem x w).Draws ≃ Oracles w.toCore × (V → Bool) × (V → F) :=
  ⟨fun z => (oraclesOf kem x z, z.flip, z.fresh), fun a => ⟨a.1.1.1, a.1.1.2, a.1.2.1, a.1.2.2, a.2.1, a.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩
theorem kPlay_bad (𝒜 : KAdversary w.toCore Sd Cn α) (E : α → Host F w.τ → Scene F w.τ → Prop)
    (E' : ∀ x, α → (fixedGame kem x w).State → Prop)
    (hE : ∀ x z a σ, E a (host w x.1 (addressed kem x) z) σ → E' x a (toState kem x σ)) :
    kPlay kem 𝒜 E ≤ Tree.mean _ (fun x => (fixedGame kem x w).play true (lower kem x 𝒜) fun a _ σ => E' x a σ) +
      (Tree.prob (krep kem) 𝒜 fun _ => Bad kem).toReal := by
  rw [kPlay_eq]
  refine (Tree.toReal_mono' _ _ fun _ y xs h => (_root_.em (Bad kem y xs)).symm.imp_left (And.intro h)).trans
    ((Tree.toReal_or' _ _ _ _).trans (add_le_add ?_ le_rfl))
  let _ : Fintype (Oracles w.toCore) := .ofFinite _
  have : Nonempty (Oracles w.toCore) := ⟨((0, 0), 0, fun _ _ _ _ => choice ‹_›)⟩
  rw [Tree.prob_toReal, Tree.mean_inst _ (instFintypeProd _ _), Tree.mean_prod]
  refine Tree.mean_mono fun x => ?_
  have := Tree.prob_comp (drawsEquiv kem x) (fun z => krep kem (x, z)) 𝒜 fun a z xs =>
    E a (host w x.1 (addressed kem x) z) ((RW kem (x, z)).after xs) ∧ ¬ Bad kem (x, z) xs
  rw [← Tree.prob_toReal (fun z => krep kem (x, z)), ← this, Game.play, Tree.chance_any]
  refine ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (ENNReal.div_le_div_right (sum_le_sum fun z _ => ?_) _)
  exact (Tree.val_congr _ (fun _ _ => by congr) _ _).trans_le
    (lower_val (z := z) (fun a σ => E a (host w x.1 (addressed kem x) (oraclesOf kem x z)) σ) (E' x) (hE x _) 𝒜 [] []
        rfl)
theorem kPlay_le (hw : w.Ok N B η) (hγ : Spread kem γ) (𝒜 : KAdversary w.toCore Sd Cn α) (q n : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls roundCall n) (E : α → Host F w.τ → Scene F w.τ → Prop)
    (E' : ∀ x, α → (fixedGame kem x w).State → Prop)
    (hE : ∀ x z a σ, E a (host w x.1 (addressed kem x) z) σ → E' x a (toState kem x σ)) :
    kPlay kem 𝒜 E ≤ Tree.mean _ (fun x => (fixedGame kem x w).play true (lower kem x 𝒜) fun a _ σ => E' x a σ) +
      added kem N q n γ 𝒜 := (kPlay_bad 𝒜 E E' hE).trans (add_le_add le_rfl (bad_le hw hγ 𝒜 q n hq hn))
theorem lower_calls {𝒜 : KAdversary w.toCore Sd Cn α} {o : KCall w.toCore → Bool} {o' : (fixedGame kem x w).Call → Bool} {n : ℕ}
    (h : 𝒜.Calls o n) (h1 : ∀ j y, o' (.round j y) → o (.act (.round j y)))
    (h2 : ∀ r b i d, o' (.hashWeigh r b i d) → o (.hashWeigh r b i d))
    (h3 : ∀ c, o' c → (∃ j y, c = .round j y) ∨ ∃ r b i d, c = .hashWeigh r b i d) : (lower kem x 𝒜).Calls o' n := by
  have no : ∀ c m, (∀ j y, c ≠ .round j y) → (∀ r b i d, c ≠ .hashWeigh r b i d) → (ask kem x c).Calls o' m :=
    fun c m a b => .call_zero (Bool.eq_false_iff.2 fun e => (h3 c e).elim (fun ⟨_, _, e⟩ => a _ _ e)
      fun ⟨_, _, _, _, e⟩ => b _ _ _ _ e) m
  have yes : ∀ c u, (o' c → o u) → (ask kem x c).Calls o' (1 * (o u).toNat) := fun c u a =>
    (Prog.Calls.call c).mono (by cases e : o' c; simp; simp [a e])
  refine one_mul n ▸ Prog.Calls.via (k := 1) (fun u => ?_) h
  rcases u with (j | j | ⟨j, y⟩ | r) | (⟨r, i, s⟩ | a | a | ⟨n, i⟩ | _) | ⟨r, b, i, j, κ⟩ | ⟨r, b, i, d⟩ <;>
    first | trivial | exact yes _ _ (h1 _ _) | exact yes _ _ (h2 _ _ _ _) | exact no _ _ nofun nofun

theorem mapM_calls {β : Type} (t : Ct → K → β) (l : List Ct) :
    (l.mapM fun a => t a <$> (call a : Prog Ct (fun _ => K) K)).Calls (fun _ => true) l.length := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact .bind_le (Prog.Calls.call_one a).map (fun _ => .bind_le ih (fun _ => .pure _ 0) le_rfl) (by simp [add_comm])
theorem toCca_calls (hN : #w.base.committee ≤ N) {𝒜 : KAdversary w.toCore Sd Cn α} {n : ℕ} (hn : 𝒜.Calls roundCall n) (c ek y) :
    (toCca kem c 𝒜 ek y).Calls (fun _ => true) (N * n) := by
  refine .sample_bind fun d => .bind_le (b := 0) (Prog.Calls.serve (k := N) (fun u st => Prog.Calls.map
    ((mapM_calls (fun t κ => (t, κ)) _).mono ((List.length_filter_le _ _).trans ?_))) hn _) (fun _ => trivial) le_rfl
  rcases u with (_ | _ | _ | _) | _ | _ | _ <;> try exact Nat.zero_le _
  exact (List.length_filterMap_le _ _).trans ((length_toList _).trans_le (hN.trans_eq (mul_one _).symm))

variable (kem w) in
/-- The claims with a real KEM follow from those of the phase on every game. -/
theorem kclaim_of (hC : ∀ u : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f, u.Claim) : KClaim kem w := by
  intro N B η γ hw hγ α 𝒜 q n l hq hn hl
  have ok : ∀ x, (fixedGame kem x w).Ok N B η := fun x => ⟨hw.sizes, hw.check, hw.streamed, hw.layout, hw.slots,
      hw.sound,
    hw.finds, hw.solve, hw.cover, hw.tail⟩
  have c1 : ∀ x {o}, (∀ c, o c → ∃ r b i d, c = .hashWeigh r b i d) → (lower kem x 𝒜).Calls o l := fun x o h =>
    lower_calls hl (fun _ _ a => by obtain ⟨_, _, _, _, e⟩ := h _ a; cases e) (fun _ _ _ _ _ => rfl) fun c a => .inr
        (h c a)
  have c2 : ∀ x {o}, (∀ c, o c → ∃ j y, c = .round j y) → (lower kem x 𝒜).Calls o n := fun x o h =>
    lower_calls hn (fun _ _ _ => rfl) (fun _ _ _ _ a => by obtain ⟨_, _, e⟩ := h _ a; cases e) fun c a => .inl (h c a)
  have le := kPlay_le hw hγ 𝒜 q n hq hn
  refine ⟨toCca_calls hw.sizes.2.1 hn, (le _ (fun x _ σ => Game.TwoUses σ ∨ Game.Framed σ ∨ Game.Misblamed σ ∨
      Game.RanOut σ ∨ Game.Apart σ)
    fun _ _ _ _ => id).trans ?_, jammed_le hw.sizes.2.1 𝒜 q n hq hn,
        (le _ (fun x _ σ => Game.FalseSquares σ ∨ Game.FalseRoot σ) fun _ _ _ _ => id).trans ?_,
    fun D => ?_⟩
  · rw [Tree.mean_congr fun x => (play_map true _ (fun _ => ()) _).symm.trans ((hC _ N B η (ok x)).1 _),
        Tree.mean_const,
      zero_add]
  · exact add_le_add ((Tree.mean_mono fun x => (play_map true _ (fun _ => ()) _).symm.trans_le
      ((hC _ N B η (ok x)).2.1 _ l n
      (c1 x fun c a => by cases c <;> first | exact ⟨_, _, _, _, rfl⟩ | cases a).map
      (c2 x fun c a => by cases c <;> first | exact ⟨_, _, rfl⟩ | cases a).map)).trans_eq (Tree.mean_const _)) le_rfl
  have a1 : kPlay kem 𝒜 (fun a _ _ => D a) ≤ ideal kem true 𝒜 D + _ := le _ (fun _ a _ => D a) fun _ _ _ _ => id
  have a2 := le (fun a _ _ => ¬ D a) (fun _ a _ => ¬ D a) fun _ _ _ _ => id
  rw [kPlay_eq, Tree.toReal_not, ← kPlay_eq kem 𝒜 fun a _ _ => D a, Tree.mean_congr fun x => play_not true _ _,
    Tree.mean_sub, Tree.mean_const] at a2
  have a3 : |ideal kem true 𝒜 D - ideal kem false 𝒜 D| ≤ Game.split N B η l n :=
    (Tree.mean_abs_le fun x => by
      have := (hC _ N B η (ok x)).2.2 ((fun a => Decidable.decide (D a)) <$> lower kem x 𝒜) l n
        (c1 x fun c a => by cases c <;> first | exact ⟨_, _, _, _, rfl⟩ | cases a).map
        (c2 x fun c a => by cases c <;> first | exact ⟨_, _, rfl⟩ | cases a).map
      simpa only [play_map, decide_eq_true_eq] using this).trans_eq (Tree.mean_const _)
  have a4 : |kPlay kem 𝒜 (fun a _ _ => D a) - ideal kem true 𝒜 D| ≤ added kem N q n γ 𝒜 :=
    abs_le.2 ⟨by change _ ≤ 1 - ideal kem true 𝒜 D + _ at a2; linarith, by linarith⟩
  exact ⟨a4, (abs_sub_le _ _ _).trans (by linarith)⟩
end Seed.Phase.Real
