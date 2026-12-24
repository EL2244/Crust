import Glaze.Game.Quantum.At228.Proof.Honest.WholeSteps
import Glaze.Game.Quantum.At228.Statement.Complete
/-! # The honest run over the argument: the blocks -/
namespace Glaze.Game.At228.Run
export Glaze.Game.Run (Bench Both Cpl Host Plan Ready Whole boarded_round claimed cpl_each₄ cpl_run direct first mid mid_check mid_hash mid_prove mid_share mid_twist move_inner only_adapt only_all only_call only_via sent step stepAt stepBy step_cpl step_early step_proved step_wide sweep wide wide_pure wrap wrap_plain)
end Glaze.Game.At228.Run
namespace Glaze.Game.At228.Run.Cpl
export Glaze.Game.Run.Cpl (map_left map_right)
end Glaze.Game.At228.Run.Cpl
noncomputable section
namespace Glaze.Game.At228.Run
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {G : Table₄ Γ} {bad : Party Γ.ρ → Prop} {J : Job Γ} {os os' : Openings Γ}

/-- The pools of all parties, what they keep for the argument, and the coins. -/
abbrev Deep (Γ : Setting) := (Party Γ.ρ → Rounds Γ) × (Party Γ.ρ → Own) × Ideal Γ
variable (G bad) in
def deep (os : Openings Γ) (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Option Four) (i : Party Γ.ρ) : Host Γ (Deep Γ) :=
  wide (mid (wide (low₃ G bad os i) i) i pair sent) i
def parted (W : Whole (scheme₃ Γ)) (o : Openings Γ) : Both Γ (Deep Γ) :=
  (fun i => (W.1 i).1.1, fun i => (W.1 i).1.2, fun i => ((W.1 i).2, o i), W.2)
/-- The state of member `i` within the states of all, where an old opening may be kept. -/
def Near (i : Party Γ.ρ) (Y : Party Γ.ρ → Own) (u : Own × Ideal Γ) (u' : (Party Γ.ρ → Own) × Ideal Γ) : Prop :=
  u.1.1 = (u'.1 i).1 ∧ (u.1.2 = none ∨ u.1.2 = (u'.1 i).2) ∧ u.2 = u'.2 ∧ ∀ j, j ≠ i → u'.1 j = Y j
theorem mid_cpl {i pair sent Y} (ok : os = os' ∨ sent = fun _ => none) (y u u') (h : u.1 = u'.1 ∧ Near i Y u.2 u'.2) :
    Cpl (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Near i Y r.2.2 r'.2.2) (mid (low₃ G bad os i) i pair sent y u)
      (mid (wide (low₃ G bad os' i) i) i pair sent y u') := by
  obtain ⟨R, u⟩ := u; obtain ⟨_, u'⟩ := u'; obtain ⟨rfl, h⟩ := h
  refine Coupled.map ((cpl_run (ok := fun y => os = os' ∨ ∀ r c, y ≠ .inr (.verify r c)) (Rel := Near i Y) ?_ _ ?_ h).imp
    fun _ _ e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩)
  · rintro y ⟨⟨_, o⟩, _⟩ ⟨Y', z⟩ ok ⟨rfl, old, ⟨⟩, rest⟩
    exact Cpl.map_right ((low₃_cpl ok old).imp fun r r' e => ⟨e.1, by simpa using e.2.1, by simpa using e.2.2.1, e.2.2.2,
      fun j ne => (update_of_ne ne ..).trans (rest j ne)⟩)
  · rw [← via_self (adapt ..)]
    rcases ok with ok | rfl
    exacts [only_via (only_all _) fun _ _ => only_call (.inl ok), only_via (only_adapt ..) fun _ h => only_call (.inr h)]
theorem mid_proved {i pair sent id n ct c o x u u'}
    (h : (true, u') ∈ (mid (low₃ G bad os i) i pair sent (.inr (.prove id n ct c o x)) u).support) : u'.2.1.2 ≠ none := by
  obtain ⟨R, ⟨kp, o⟩, z⟩ := u
  cases hp : R id with
  | none =>
    simp only [mid, under, adapt, Ask.pool, hp, lawWith_pure, PMF.pure_map] at h
    cases (PMF.mem_support_pure_iff ..).1 h
  | some p =>
    rw [mid_prove hp, low₃_prove, PMF.map_comp] at h
    obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
    cases a <;> cases e
    nofun
/-- A round of steps over the check. -/
theorem round_deep {x x'} {W : Whole (scheme₃ Γ)} {o} {pair : Party Γ.ρ → Party Γ.ρ → B32} {sent : Party Γ.ρ → Party Γ.ρ → Option Four}
    {F : Party Γ.ρ → Said Γ → Said₂ Γ} (hx : ∀ id o, x ≠ .inr (.pool7 id o))
    (e : ∀ i, step₂ i 0 x (W.1 i).1 = (fun r => (F i r.1, r.2)) <$> inner i 0 (sent i) x' (W.1 i).1)
    (hp : ∀ i ∈ J.S, (W.1 i).1.1.2.2.pair = pair i) (ok : os = os' ∨ sent = fun _ _ => none) :
    Cpl (fun r r' => ∃ o', r'.2 = parted r.2 o' ∧ ∀ i, (r.1 i).map (·.1) = (r'.1 i).map (F i) ∧
        ((r.1 i).bind (·.2) = none ∨ (r.1 i).bind (·.2) = o' i) ∧
        ∀ id b k v y, x' = .inr (.prove id b k v) → r'.1 i = some y → y ≠ .refused → (r.1 i).bind (·.2) ≠ none)
      (each _ (stepBy (move₃ G bad os x) J.S) W) (sweep (fun i => deep G bad os' (pair i) (sent i) i) J.S x' (parted W o)) := by
  refine (cpl_each₄ _ _ (fun k u w => (∃ o, w = parted u o) ∧ ∀ j : Party Γ.ρ, k ≤ j → u.1 j = W.1 j)
    (fun i y y' w => y.map (·.1) = y'.map (F i) ∧ (y.bind (·.2) = none ∨ y.bind (·.2) = (w.2.2.1 i).2) ∧
      ∀ id b k v a, x' = .inr (.prove id b k v) → y' = some a → a ≠ .refused → y.bind (·.2) ≠ none)
    (fun i w w' => ∀ j, j ≠ i → w'.2.2.1 j = w.2.2.1 j) ?_ (fun i j _ _ _ _ ne fr h => fr j ne.symm ▸ h) ⟨⟨o, rfl⟩, fun _ _ => rfl⟩).imp
    fun r r' ⟨h, ⟨o, e⟩, _⟩ => ⟨o, e, fun i => by simpa only [e, parted] using h i⟩
  rintro i u _ ⟨⟨o, rfl⟩, old⟩
  unfold stepBy stepAt
  split_ifs with hi
  swap
  · exact Coupled.pure ⟨⟨rfl, .inl rfl, nofun⟩, ⟨⟨o, rfl⟩, fun j hj => old j (by omega)⟩, fun _ _ => rfl⟩
  rw [move₃, move_inner (.inl ⟨rfl, trivial⟩) (F := fun r => F i r.1) hx (old i le_rfl ▸ e i)]
  erw [step_wide]
  rw [show (u.1 i).1.1.2.2.pair = _ from old i le_rfl ▸ hp i hi, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine Coupled.map (((step_cpl (mid_cpl (Y := fun j => ((u.1 j).2, o j)) (ok.imp_right (congrFun · i))) x' _
    ⟨rfl, rfl, .inl rfl, rfl, fun _ _ => rfl⟩).left (P := fun r => ∀ id b k v, x' = .inr (.prove id b k v) → r.1 ≠ .refused → r.2.2.2.1.2 ≠ none)
      ?_).imp ?_)
  · rintro r hr id b k v rfl ne
    obtain ⟨_, _, _, _, _, h⟩ := (step_proved r hr).resolve_left ne
    exact mid_proved h
  rintro ⟨y, s, R, ⟨kp, a⟩, z⟩ ⟨_, _, _, Y, _⟩ ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, new, ⟨⟩, rest⟩, shown⟩
  refine ⟨⟨rfl, new, fun _ _ _ _ _ e h => Option.some.inj h ▸ shown _ _ _ _ e⟩, ⟨⟨fun j => (Y j).2, ?_⟩, fun j hj => ?_⟩, rest⟩
  · refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl)) <;> by_cases c : j = i <;>
      simp [parted, c]
    exact (rest j c).trans (Prod.ext rfl (congrArg (·.2) (rest j c)).symm)
  · exact (update_of_ne (fun e => by subst e; omega) ..).trans (old j (by omega))

theorem made_values {g : (z : Ora₃ Γ) → z.Ans} {id i B e m} (h : m ∈ (fixed g (commitPool id i B e)).support) : m.values = e := by
  obtain ⟨_, -, h⟩ := (mem_support_fixed_bind _).1 h
  obtain ⟨_, -, h⟩ := (mem_support_fixed_bind _).1 h
  obtain ⟨_, -, h⟩ := (mem_support_fixed_bind _).1 h
  rw [(PMF.mem_support_pure_iff ..).1 h]
/-- The first try of each work passes. -/
def Works (g : (z : Ora₃ Γ) → z.Ans) : Prop := ∀ t q v n, (g (.finish t q v n)).1 = 0 ∧ (g (.finish t q v n)).2.Nonempty
theorem Works.shows {g : (z : Ora₃ Γ) → z.Ans} (h : Works g) {m : Made} {id i s r a o} (ha : a ∈ (fixed g (m.prove id i s r)).support)
    (e : o ∈ a) : ¬ Bare o := by
  obtain ⟨k, tries⟩ : ∃ k, 2 ^ 20 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  have first (t q v n) : fixed g (work t q v (k + 1) n) = .pure (n, (g (.finish t q v n)).2) :=
    congrArg (fixed g) (if_pos (h ..).1)
  unfold Made.prove at ha
  dsimp only at ha
  split_ifs at ha
  swap; · cases (PMF.mem_support_pure_iff ..).1 ha; cases e
  cases c : m.block _ <;> rw [c] at ha
  · cases (PMF.mem_support_pure_iff ..).1 ha; cases e
  obtain ⟨π, hπ, ha⟩ := (mem_support_fixed_bind _).1 ha
  cases (PMF.mem_support_pure_iff ..).1 ha; cases e
  unfold Sealed.prove at hπ
  rw [tries] at hπ
  obtain ⟨n, -, hπ⟩ := (PMF.mem_support_bind_iff ..).1 hπ
  obtain ⟨y, hy, hπ⟩ := (mem_support_fixed_bind (p := work ..) _).1 hπ
  rw [first] at hy
  cases (PMF.mem_support_pure_iff ..).1 hy; cases (PMF.mem_support_pure_iff ..).1 hπ
  obtain ⟨p, hp⟩ := (h ..).2
  exact fun blank => nomatch (if_pos hp).symm.trans (blank p)
variable (G J) in
/-- The member committed to its entries and shares, with one `κ`. -/
def Keeps (P : Plan Γ) (i : Party Γ.ρ) (root : Dig) (coins : ℕ → Coin) (kp : Kept) : Prop := kp.1 J.id = J.B ∧ ∃ e m, kp.2 J.id = some m ∧
  m ∈ (fixed G.three (commitPool J.id i J.B e)).support ∧ m.tree.top = root ∧
  ∀ n < J.B * Γ.ρ.K, e n = ((P.e i n).1, (coins n).1, (coins n).2.1) ∧ (e n).1.κ = (e 0).1.κ
variable {P : Plan Γ} {p : Party Γ.ρ → Round Γ}
/-- The members and the argument, as a host for the acts of blocks. -/
def bench (complete : Complete) (row : Γ.ρ ∈ rows) (tame : Γ.R.Tame) (sup : ∀ y, G y ∈ (laws₃ y).support) (ok : Ready G.two J P p) :
    Bench G.two.low J P (under (upper G bad J.S) (boarded (step := step₂))) (Deep Γ) where
  A := fun i => deep G bad (fun _ => none) (fun l => P.K (min i l) (max i l)) (fun _ => none) i
  I w := ∀ i ∈ J.S, w.1 i J.id = some (p i) ∧ Keeps G J P i (p i).own.1 (p i).coins (w.2.1 i).1
  Proved w x := ∃ o ∈ (w.2.1 x.2.1).2, (¬ Bare o → fixed G.three (o.check (claimed G.two J p x).1 J.B (claimed G.two J p x).2) = pure True) ∧
    (Works G.three → ¬ Bare o)
  View s w := ∃ o, w = parted s.2.2 o ∧ ∀ i, (s.2.1.1 i = none ∨ s.2.1.1 i = o i) ∧ ∀ a ∈ s.2.1.1 i, Bare a → s.2.1.2
  Heard s x y := ∀ b k os, x = .prove J.id b k os → ∀ i ∈ J.S, ∀ ct k' o, y i = some (.proved ct k' o) →
    s.1 i = some ((ct, k', o), ((p i).coins (number b k)).link (p i).lam) ∧ s.2.1.1 i ≠ none
  Bad s := s.2.1.2 ∧ ¬ Works G.three
  stays x s f r hr := by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨lawWith_inv (Inv := fun s => s.1.2) (fun x s f r hr => ?_) _ f.1 a ha, f.2⟩
    rw [upper, under, marked, lawWith_map, PMF.map_comp] at hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact .inl f
  serves i hi w hw := ⟨fun y => wide_pure (mid_hash _ y), fun n hn => ⟨_, wide_pure (mid_twist (hw i hi).1 n), (ok.twist i hi n hn).symm⟩,
    fun n hn => ok.share i hi n hn ▸ wide_pure (mid_share (hw i hi).1 n)⟩
  prove i hi w hw n hn ct c o r fit := by
    obtain ⟨held, -, e, m, hm, made, top, leaf⟩ := hw i hi
    intro pass y hy
    rw [deep, wide, mid_prove held, wide, low₃_prove, hm, Option.elim_some, PMF.map_comp, PMF.map_comp, PMF.map_comp] at hy
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have same : (e n).Proves ⟨n, ct, c, G.two.G (.tossOut (p i).seed i n), (p i).lam, o, ((p i).coins n).link (p i).lam⟩ r ↔ pass := by
      simp [(leaf n hn).1, Leaf.Proves, Coin.link, pass, ok.twist i hi n hn, ok.share i hi n hn]
    have tw := sup (.inr (.inl (.inr (.tossOut (p i).seed i n))))
    simp only [laws₃, Ora₂.law] at tw
    have yes (h : pass) := complete Γ G.three J.id i J.B e ⟨n, ct, c, _, _, o, _⟩ r row (fun z => sup (.inr (.inr z)))
      (tame _ tw) fit.2.2 hn (leaf n hn).2 (same.2 h) m made a ha
    refine ⟨?_, fun j hj => ?_, fun x ne h => by simpa only [Function.comp, update_of_ne ne] using h, fun h => ?_⟩
    · by_cases h : pass
      · obtain ⟨_, e, -⟩ := yes h
        exact (Option.isSome_of_mem e).trans (decide_eq_true h).symm
      · rw [Made.prove, dif_neg fun x => h (same.1 (made_values made ▸ x.2.1))] at ha
        rw [(PMF.mem_support_pure_iff ..).1 ha]
        exact (decide_eq_false h).symm
    · by_cases c : j = i
      · subst c; simpa using hw j hj
      · simpa [c] using hw j hj
    · obtain ⟨o', e, checks⟩ := yes h
      rw [top] at checks
      exact ⟨o', by simpa using e, fun shown => checks (not_forall.1 shown), fun w => w.shows ha e⟩
  oracle y := by
    rintro ⟨m, ⟨os, f⟩, W⟩ _ ⟨o, -, h⟩
    have e (y) : upper G bad J.S (.oracle y) ((os, f), W) = .pure (G.two y, (os, f), W) := by
      have := opened_oracle (G := G) (h := direct G bad ((scheme₃ Γ).step · 0) J.S) (fun _ _ => rfl) y (os, W)
      rw [upper, under, marked, lawWith_map, PMF.map_comp]
      refine ((PMF.map_comp _ _ fun r => (r.1, (r.2.1, f ∨ ∃ i, ∃ o ∈ r.2.1 i, Bare o), r.2.2)).symm.trans (congrArg _ this)).trans
        ((PMF.pure_map ..).trans ?_)
      rw [or_iff_left_of_imp fun ⟨i, o, m, b⟩ => (h i).2 o m b]; rfl
    rcases y with y | y <;> simp only [under, boarded, lawWith_map, lawWith_call, e, PMF.pure_map] <;> rfl
  round x hx := by
    rintro ⟨m, os, W⟩ _ ⟨o, rfl, -⟩ hw held
    rw [boarded_round, upper_round, direct_round₃ _ _ _ _ _ _ fun _ _ e => by cases x <;> cases e; exact hx, PMF.map_comp]
    refine Cpl.map_left ((round_deep (pair := fun i l => P.K (min i l) (max i l)) (F := fun i => wrap (W.1 i).1 x) (step_early hx m).1
      (fun i => (step_early hx m).2 i _) (fun i hi => (held ⟨i, hi⟩).pair) (.inr rfl)).imp fun r r' ⟨o', e, h⟩ => ?_)
    have plain (i) : ((r.1 i).map (·.1)).map (·.plain) = r'.1 i := by
      rw [(h i).1]; simp only [Option.map_map, Function.comp_def, wrap_plain, Option.map_id']
    refine ⟨funext plain, ⟨o', e, fun i => ⟨(h i).2.1, fun a m b => .inr ⟨i, a, m, b⟩⟩⟩, ?_⟩
    rintro b k os rfl i hi ct k' o said
    have held : (W.1 i).1.2 J.id = some (p i) := (hw i hi).1
    replace said := (plain i).symm.trans said
    refine ⟨(congrArg (·.bind (·.reply)) (h i).1).trans ?_, (h i).2.2 _ _ _ _ _ rfl said nofun⟩
    simp only [said, Option.map_some, wrap, held, reduceCtorEq, if_false]
    rfl
  answer b hb n ct c os y := by
    rintro ⟨m, ⟨os', f⟩, W⟩ _ ⟨o, rfl, old⟩ hw heard all
    refine (Classical.em _).imp_right fun calm => ⟨fun i => deep G bad os' (fun l => P.K (min i l) (max i l)) (received i (W.1 i).1 J.id b m) i,
      fun i hi => ⟨fun y => wide_pure (mid_hash _ y), fun j hj => wide_pure ?_⟩, ?_⟩
    · have mem := mem_of_mem_erase hj
      obtain ⟨seed, lam, line⟩ := ok.same i hi j mem
      obtain ⟨said, -, a, ha, checks, shows⟩ := all j mem
      have ha : os' j = some a := ((old j).1.resolve_left (heard b n os rfl j mem _ _ _ said).2).trans ha
      rw [mid_check (hw i hi).1 (h := ok.received hb hi hj (hw i hi).1 (all i hi).2.1 fun j hj =>
        (heard b n os rfl j (mem_of_mem_erase hj) _ _ _ (all j (mem_of_mem_erase hj)).1).1), seed, lam, line,
        wide_pure (a := true) (z := W.2) ?_, PMF.pure_map]
      · rfl
      rw [low₃_verify, ha, Option.elim_some, (hw i hi).2.1]
      exact (congrArg _ (checks fun bare => calm ⟨(old j).2 a ha bare, (shows · bare)⟩)).trans ((PMF.pure_map ..).trans (by rw [decide_true]; rfl))
    · rw [boarded_round, upper_round, direct_round₃ _ _ _ _ _ _ (fun _ _ e => by cases e), PMF.map_comp]
      refine Cpl.map_left ((round_deep (x' := .inr (.answer J.id b)) (F := fun _ => .inner) (fun _ _ e => by cases e)
        (fun i => by simp only [step₂, outer, In.outer, via_map, via_call]) (fun i hi => (all i hi).2.1.1.pair) (.inl rfl)).imp
        fun r r' ⟨o', e, h⟩ => ⟨funext fun i => ?_, o', e, fun i => ⟨(h i).2.1, fun a m b => .inr ⟨i, a, m, b⟩⟩⟩)
      refine ((congrArg (·.map (·.plain)) (h i).1).trans ?_ : _ = r'.1 i)
      cases r'.1 i <;> rfl

end Glaze.Game.At228.Run
