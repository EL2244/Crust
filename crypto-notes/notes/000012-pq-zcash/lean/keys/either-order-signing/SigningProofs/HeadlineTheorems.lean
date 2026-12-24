import SigningProofs.AuthFromSeeds
import SigningProofs.AuthGameWrapper
import SigningProofs.SlotAuthority
import RerandomisableKeys.SignerTrialBound
import SigningProofs.PointMassSpread
/-! The two headline theorems, classical ROM, on witnesses, from seeds, in the mean over the matrix: one for the many-message class, one for the one-message class. -/
namespace EitherOrderSigning
open LedgerRules LedgerRules.Safe DecisionTreeGames Classical Function
theorem avg_sqrt {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (h : ∀ a, 0 ≤ f a) : avg (fun a => √(f a)) ≤ √(avg f) :=
  Real.le_sqrt_of_sq_le ((ManyMessageSet.avg_sq _).trans_eq (by simp only [Real.sq_sqrt (h _)]))
theorem fork_nonneg {Sg : Sig} {α} (R) (B : Prog Sg α) : ∀ τ sn, (∀ u, 0 ≤ sn u) → 0 ≤ B.fork R τ sn := by
  have s : ∀ (B : Prog Sg α) x τ sn, (∀ u, 0 ≤ sn u) → ∀ u, 0 ≤ snap R B x τ sn u := fun B x τ sn l u => by
    unfold snap; split; exact (map_zero (B.lin τ)).symm.trans_le (ex_mono (fun _ => ind_nonneg _) B τ); exact l u
  induction B with
  | ask x k ih => exact fun τ sn l => look_nonneg fun _ _ => ih _ _ _ (s _ _ _ _ l)
  | coin k ih => exact fun τ sn l => avg_nonneg fun _ => avg_nonneg fun _ => ih _ _ _ _ l
  | out => exact fun τ sn l => look_nonneg fun _ _ => s _ _ _ _ l _
  | stop => exact fun _ _ _ => le_rfl
/-- an adversary for each matrix a and list x of exports -/
def Fam {Ω : Type} (Sg : Ω → Sig) (Λ : Ω → Lay) {n} (φ : ∀ a (x : Fin n → (Sg a).Y × (Λ a).Pb), Front (Sg a) (Λ a) fun i => (x i).1) :=
  ∀ a x, AdvW (φ a x)
section
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {Sg : Ω → Sig} {Λ : Ω → Lay} [∀ a, Fintype (Sg a).Mu] [∀ a, Fintype (Sg a).Wp] [∀ a, Nonempty (Sg a).Wc]
  {n : ℕ} (lc : ℕ) {φ : ∀ a (x : Fin n → (Sg a).Y × (Λ a).Pb), Front (Sg a) (Λ a) fun i => (x i).1} (A : Fam Sg Λ φ)
/-- mean over the matrix of the chance of AUTH's win (true) or of a collision (false) -/
noncomputable def mean (b : Bool) : ℝ := avg fun a => gameW lc (φ a) (A a) b
/-- the adversary of the trial game with true coins made from A -/
noncomputable def toT' (a : Ω) := toT fun x => wrapD lc (A a x) [] [] fun _ => none
/-- successes of the explicit reductions, in the mean over the matrix and their coins -/
noncomputable def advST (q : ℕ) : ℝ := avg fun a => avg fun ω => avg fun ω' => gameST (solver (toT' lc A a ω) q ω')
noncomputable def advLWE (q : ℕ) (k : Fin n) (d : Bool) : ℝ := |avg fun a => avg fun ω => advKey (test (toT' lc A a ω) q k d)|
noncomputable def advSIS {ι : Type} [Fintype ι] (q : ℕ) (e : ∀ a, Fin3 (Sg a) ((Sg a).Wc × (Sg a).X) → ι → ℝ) (b : ℝ) : ℝ :=
  avg fun a => avg fun ω : (_ × _) × _ => (solver (toT' lc A a ω.1.1) q ω.1.2 ω.2).fork (Ker (e a) b ω.2) (fun _ => none) 0
theorem st_sis {ι : Type} [Fintype ι] {Q qt q z : ℕ} (b : ∀ a x, (A a x).Le Q qt q []) (e) {β : ℝ} (β0 : 0 < β) (par : ∀ a, (Sg a).C → (Sg a).Ct)
    (c : ∀ a, Fintype.card (Sg a).Ct = z ∧ (∀ w w', (Sg a).wp w = (Sg a).wp w' → (Sg a).rep w = (Sg a).rep w') ∧
      (∀ c w h, (Sg a).sib c w = some h → par a h = c) ∧ ∀ t0 (u : Fin3 _ _), ST t0 u.1 u.2.1 u.2.2 → ∑ i : ι, e a u i ^ 2 ≤ β ^ 2) :
    let M := Q + 1 + lc * qt + 2; advST lc A q ≤ 17 * M / z + √(17 * M * advSIS lc A q e (1.458 * β)) := by
  intro M
  refine (avg_mono fun a => (avg_prod fun ω : _ × _ => gameST (solver (toT' lc A a ω.1) q ω.2)).symm.trans_le
    (st_fork _ (c a).2.2.1 (c a).2.1 _ β0 (c a).2.2.2 _ (M := M) (Nat.succ_pos _) fun ω => (tbound _ n _ _ q _ ((dbound _ _ n _ _ q _ fun x =>
      (wbound _ _ n lc _ (A a)).2 _ _ _ x (b a x)).1 ω.1)).1 ω.2)).trans ?_
  rw [avg_add, advSIS, mul_avg]
  exact add_le_add (avg_le fun a => by rw [(c a).1]) (avg_sqrt _ fun a => mul_nonneg (by positivity) (avg_nonneg fun _ =>
    fork_nonneg _ _ _ _ fun _ => le_rfl))
/-- e may be exp 1, and 2 if no seed is opened -/
def Ee (q : ℕ) (e : ℝ) : Prop := 0 < e ∧ 1 ≤ e * (1 - 1 / (q + 2)) ^ (q + 1)
theorem Ee_ok (q) : Ee q (Real.exp 1) ∧ Ee 0 2 := ⟨⟨Real.exp_pos 1, mark_const q⟩, by norm_num [Ee]⟩
theorem top {Q qt q ρ h : ℕ} {ee : ℝ} (he : Ee q ee) (b : ∀ a x, (A a x).Le Q qt q []) {γ p ms mz eST eKey : ℝ}
    (c : ∀ a, (Sg a).γ = γ ∧ Fintype.card (Sg a).Rj = ρ ∧ (Λ a).h = h ∧ (Λ a).ms = ms ∧ (Λ a).mz = mz) (hp : avg (fun a => (Sg a).p) ≤ p)
    (st : advST lc A q ≤ eST)
    (ky : ∀ k d, advLWE lc A q k d ≤ eKey) : let R := lc * qt; let Q := Q + 1
    mean lc A true ≤ mean lc A false + ((Q + n) * n * ms + 2 * (n + h * R) * (Q + n + h * R) * mz) +
      γ ^ R * (ee * (q + 2) * (eST + (1 + ρ) * R * (Q + R + 1) * p) + 2 * ee * n * eKey) := by
  intro R Q'
  have w := fun a => wbound (Sg a) (Λ a) n lc (φ a) (A a)
  have d := avg_mono fun a => dbound' (Sg a) (Λ a) n Q' R q _ fun x => (w a).2 _ _ _ x (b a x)
  have w := avg_mono fun a => (w a).1
  simp only [c, ← mul_avg, avg_add, avg_sub, avg_const, avg_sum] at d w
  have g0 : 0 ≤ γ ^ R := pow_nonneg (zero_le_one.trans ((c (Classical.arbitrary _)).1 ▸ Sig.γ1 _)) _
  have s := (Finset.sum_le_card_nsmul Finset.univ _ (2 * eKey) fun k _ =>
    (sub_le_sub (abs_le.1 (ky k false)).2 (abs_le.1 (ky k true)).1).trans_eq (by ring)).trans_eq (show _ = n * (2 * eKey) by simp)
  have e := he.1
  have a := mul_le_mul_of_nonneg_left (d.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add st
    (mul_le_mul_of_nonneg_left hp (by positivity))) (mul_le_mul_of_nonneg_left s (by positivity))) g0)) (show 0 ≤ ee * (q + 2) by positivity)
  have p0 : 0 ≤ p := (avg_nonneg fun a => (Sg a).p0).trans hp
  have s0 : 0 ≤ eST := (avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => (val_bd ..).1).trans st
  have k0 : 0 ≤ n * eKey := by rcases n with _ | n; simp; exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (ky 0 true))
  rw [add_assoc]; refine w.trans (add_le_add_right (sub_le_iff_le_add'.1 ?_) _)
  generalize avg (Ω := Ω) _ - _ = u at a ⊢
  rcases le_total u 0 with z | z
  · exact z.trans (by rw [mul_assoc (2 * _)]; positivity)
  · exact (le_mul_of_one_le_left z he.2).trans ((le_of_eq (by field_simp)).trans (a.trans_eq (by field_simp)))
end
variable {W : Type} [DecidableEq W] [Fintype W] {Sg : Sig} [Fintype Sg.Mu] [Nonempty Sg.Mu] [Nonempty Sg.Wc] {n : ℕ} [NeZero n] (κ : HashEnv W Sg n) (G : Cls W)
  (Sd : Type) [Fintype Sd] [Nonempty Sd]
@[reducible] noncomputable def HashEnv.at (x : Fin n → Sg.Y × Sg.Mu) : Env W := HashEnv.env { κ with kap0 := fun i => (x i).2 } fun i => (x i).1
/-- counts fit 64 bits. A longer output does not win, so that the event Col holds nothing but collisions (given injective encodings). -/
def Run.Short {E : Env W} (x : Run E) : Prop := x.c _ ≤ 2 ^ 64 ∧ ∀ a ∈ x.accts, a.th < 2 ^ 64
def FreeLink.RunEither.Short {E : Env W} (x : FreeLink.RunEither E) : Prop := x.c _ ≤ 2 ^ 64 ∧ ∀ a ∈ x.accts, a.th < 2 ^ 64 ∧ a.sp < 2 ^ 64
/-- frontFixed's Col is a collision or a preimage of 0 among the run's calls -/
theorem Run.col {E : Env W} {x : Run E} (num : NumInj E.o) (enc : ∀ h h', E.enc h = E.enc h' → h = h') (C : 0 < G.C ∧ 0 < G.T)
    (h : ¬ (NK (x.kcalls _ G) ∧ (x.Short → x.Clean _ G []))) : ¬ (NK (x.kcalls _ G) ∧ NC E.o.H (z E) (x.calls _ G ++ [])) :=
  fun c => h ⟨c.1, fun s => ⟨num, enc, C, s, c.2, c.1⟩⟩
/-- and so is the first clause of frontJ's -/
theorem FreeLink.RunEither.col {E : Env W} {x : FreeLink.RunEither E} {K} (on' : G.off = none' ∧ G.M = false) (num : NumInj E.o)
    (enc : ∀ h h', E.enc h = E.enc h' → h = h') (C : 0 < G.C ∧ 0 < G.T) (h : ¬ (x.Short → FreeLink.Clean1 _ G x [] K)) :
    ¬ (NK (x.kcalls _ G ++ K) ∧ NC E.o.H (z E) (x.calls _ G [] ++ [])) :=
  fun c => h fun s kt => ⟨on', num, enc, C, s, c.2, c.1, fun j l _ => kt j l⟩
/-- K || rnd reads (bd, salt), rho'' reads mu, masks read k -/
noncomputable def frontFixed (on' : G.off = none') (x : Fin n → Sg.Y × Sg.Mu) : Front Sg (lay Sd Sg.Mu (W × Sg.Mu) Sg.Mu (Fin (κ.lc + 1))) fun i => (x i).1 :=
  let run h op (o : List (Acct W) × Head W × (ℕ → Ev (κ.at x))) ch : Run (κ.at x) := ⟨h, shutOf (fun i => (x i).1) op, o.1, o.2.1, o.2.2, ch⟩
  { Rq := Pz (κ.at x), Out := _, key y := y.i, go y := y.called _ G, mu y := y.mu _ G, kl y := κ.kl y.pid y.bd (y.r _ G)
    nm y k := .c (y.bd, κ.sa (y.sr _ G) y.a) (y.mu _ G) (.ofNat _ k)
    leaf y k := ⟨nofun, nofun, fun u => by cases u <;> exact nofun⟩
    stop y := κ.stop (x y.i).1 (κ.kl y.pid y.bd (y.r _ G))
    Win h op o ch := (run h op o ch).Accept _ G ∧ ¬ (run h op o ch).Good _ G ∧ (run h op o ch).Short
    Col h op o ch := ¬ (NK ((run h op o ch).kcalls _ G) ∧ ((run h op o ch).Short → (run h op o ch).Clean _ G []))
    clash h op o ch y m y' m' k k' _ _ _ e := (Classical.em _).symm.imp_right fun cl => by
      have s : ∀ y ∈ h, y.kcalls _ G ⊆ (run h op o ch).kcalls _ G := fun y m _ z => List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, z⟩)
      have a := s y m; have a' := s y' m'
      simp only [Pz.kcalls, List.cons_subset] at a a'
      injection e with e1 e2; injection e1 with e1 e3
      injection cl.1 _ a.2.2.2.1 _ a'.2.2.2.1 e3 with e4 e5
      rw [Pz.r, Pz.r, e1, e2, e4, e5, (mu_inj on' cl.1 a.2.1 a'.2.1 e2).2.1]
    pick h op o := let u := run h op o fun _ _ => none; let p := firstRow (u.c _) G.T u.shut 0 (Pick G u)
      (p.2.2, (o.2.2 p.1).mu _ G p.2.1, ((o.2.2 p.1).r p.2.1).1, fun c => Run.cand _ G (run h op o fun _ _ => some c) p.1 p.2.1 p.2.2)
    red h op o ch _ _ _ _ e w := (Classical.em _).symm.imp_right fun cl => by
      cases e
      have cl := cl.2 w.2.2
      obtain ⟨p1, p2, p3, p4, p5⟩ := firstRow_spec (d := 0) (p := Pick G (run h op o fun _ _ => none)) (fun _ a => ⟨a.1, a.2.1, a.2.2.1⟩) (byContradiction fun e => w.2.1 (good_of_calls on' cl
        (fun j l => ((S_iff on').1 (w.1 j l)).2.1) fun j l m lm i mi z => byContradiction fun nc => e ⟨(j, m, i), l, lm, mi, z, nc⟩))
      obtain ⟨_, b1, c, b2, b3, b4⟩ := (called_or_win on' cl w.1 p1 p2 p3 p4).resolve_left p5
      have p3 := of_decide_eq_true (List.mem_filter.1 p3).2
      simp only [Run.cand, b2] at b3 b4
      exact ⟨p3.1, b1, c, b2, b3, b4 p3.2⟩ }
/-- a row that opens a shut key never called at its mu (a bounded search, no query) -/
def FreeLink.PickEither {E : Env W} (u : FreeLink.RunEither E) (p : ℕ × ℕ × E.I) : Prop := p.1 < u.c _ ∧ p.2.1 < G.T ∧ p.2.2 ∈ u.shut ∧
  ((u.l p.1).row p.2.1).ak _ G = ak _ G p.2.2 ∧ ¬ ∃ y ∈ u.hist, y.y.i = p.2.2 ∧ y.called _ G [] ∧ y.mu _ G = u.mu _ G p.1 p.2.1
def FreeLink.RowPress.sr {E : Env W} (p : FreeLink.RowPress E) : E.Z := E.sr p.y.theta p.y.pid (E.kap0 p.y.i) (z E) (p.y.hd.As.getD p.j (z E)) p.y.n
open FreeLink in
/-- the coins read (bd, salt, nu, mu), the stream reads k; A picks nu -/
noncomputable def frontChosen (Nu : Type) [Fintype Nu] (kt : List W → W) (x : Fin n → Sg.Y × Sg.Mu) :
    Front Sg (lay Sd Sg.Mu (W × Sg.Mu × Nu × Sg.Mu) (Fin (κ.lc + 1)) Empty) fun i => (x i).1 :=
  let run (h : List (RowPress (κ.at x) × Nu)) op (o : List (FreeLink.Acc W) × Head W × (ℕ → W) × (ℕ → Lw (κ.at x)) × (ℕ → Rw (κ.at x))) ch : RunEither (κ.at x) :=
    ⟨h.map (·.1), shutOf (fun i => (x i).1) op, o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2, ch, kt⟩
  { Rq := _, Out := _, key y := y.1.y.i, go y := y.1.called _ G [], mu y := y.1.mu _ G
    kl y := κ.kl y.1.y.pid y.1.y.bd (κ.r y.1.y.pid y.1.sr y.1.y.a)
    nm y k := .b (y.1.y.bd, κ.sa y.1.sr y.1.y.a, y.2, y.1.mu _ G) (.ofNat _ k)
    leaf y k := ⟨nofun, nofun, fun u => by rcases u with _ | _ | _ | _ | ⟨_, _, ⟨⟩⟩ <;> exact nofun⟩
    stop y := κ.stop (x y.1.y.i).1 (κ.kl y.1.y.pid y.1.y.bd (κ.r y.1.y.pid y.1.sr y.1.y.a))
    Win h op o ch := (run h op o ch).Accept _ G [] ∧ ¬ (run h op o ch).Good _ G []
    Col h op o ch := ¬ (run h op o ch).Clean _ G [] [] (h.map fun y => .sa y.1.sr y.1.y.a)
    clash h op o ch y m y' m' k k' _ _ _ e := (Classical.em _).symm.imp_right fun cl => by
      have s := fun y (m : y ∈ h) => List.mem_append_left (h.map fun y => .sa y.1.sr y.1.y.a) (show _ ∈ (run h op o ch).kcalls _ G from
        List.mem_append_right _ (List.mem_flatMap.2 ⟨y.1, List.mem_map_of_mem m, .tail _ (.head _)⟩))
      injection e with e; simp only [Prod.mk.injEq] at e
      injection cl.nk _ (List.mem_append_right _ (List.mem_map_of_mem m)) _ (List.mem_append_right _ (List.mem_map_of_mem m')) e.2.1 with e4 e5
      rw [e.1, e.2.2.2, e4, e5, (mu_inj cl.on.1 cl.nk (s y m) (s y' m') e.2.2.2).2.1]
    pick h op o := let u := run h op o fun _ _ => none; let p := firstRow (u.c _) G.T u.shut 0 (PickEither G u)
      (p.2.2, u.mu _ G p.1 p.2.1, ((u.r p.1).r p.2.1).1, fun c => ((u.r p.1).r p.2.1).2 - Sg.cX c (((u.l p.1).row p.2.1).x - Sg.low (x p.2.2).1))
    red h op o ch _ _ _ _ e w := (Classical.em _).symm.imp_right fun cl => by
      cases e
      obtain ⟨l, lm, mi, p4, p5⟩ := firstRow_spec (d := 0) (p := PickEither G (run h op o fun _ _ => none)) (fun _ a => ⟨a.1, a.2.1, a.2.2.1⟩) (byContradiction fun e => w.2 fun j l =>
        have g := cok cl w.1 l
        ⟨g.word, g.own.2.1, g.own.1, g.k.2.1, g.k.2.2, fun _ ma z => metEither cl w.1 l ma z fun i _ b m lm k mk z =>
          byContradiction fun nc => e ⟨(i, m, k), b.trans_lt l, lm, mk, z, nc⟩⟩)
      have g := cok cl w.1 l
      have r := g.r0 _ lm
      simp only [RW, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at r
      obtain ⟨⟨c, ec, q⟩, v⟩ := r
      obtain ⟨_, rg, p, _⟩ := g.row _ lm
      have p3 := of_decide_eq_true (List.mem_filter.1 mi).2
      exact ⟨p3.1, fun y my a b d => p5 ⟨y.1, List.mem_map_of_mem my, a, b, d⟩, c, ec,
        Sg.extract q ((g.vk _ lm).1 ▸ (opens cl w.1 l lm mi p4).2 ▸ rg), fun s hs => Sg.g3 _ _ _ _ _ p3.2 v p hs⟩ }
open FreeLink in
/-- The authority object: A outputs a body and, for each slot, a cell storing C(f0_j, f_j); Col holds a collision of C -/
noncomputable def frontJ (on' : G.off = none') (Nu : Type) [Fintype Nu] (C : W × W → W) (x : Fin n → Sg.Y × Sg.Mu) :
    Front Sg (lay Sd Sg.Mu (W × Sg.Mu × Nu × Sg.Mu) (Fin (κ.lc + 1)) Empty) fun i => (x i).1 :=
  let φ := frontChosen κ G Sd Nu (fun _ => z (κ.at x)) x
  let run (h : List (RowPress (κ.at x) × Nu)) op (o : List (FreeLink.Acc W) × Head W × (ℕ → Slot1 (κ.at x))) ch : RunEither (κ.at x) :=
    ⟨h.map (·.1), shutOf (fun i => (x i).1) op, o.1, o.2.1, fun _ => z (κ.at x), fun j => (o.2.2 j).l,
      fun j => let s := o.2.2 j; ⟨(List.range G.T).map s.kdR, s.tR, s.r⟩, ch, fun _ => z (κ.at x)⟩
  let nat (y : RunEither (κ.at x)) j := (hs (κ.at x) (y.itC _ [] j), y.b.f (κ.at x) G j)
  { φ with
    Out := _
    Win h op o ch := let y := run h op o ch; (∀ j < y.c _, (o.2.2 j).ok _ G [] ch C (C (nat y j))) ∧ ¬ y.Good _ G [] ∧ y.Short
    Col h op o ch := let y := run h op o ch; let K := h.map fun y => .sa y.1.sr y.1.y.a
      ¬ ((y.Short → Clean1 _ G y [] K) ∧ NK (y.kcalls _ G ++ K) ∧ ∀ j < y.c _, C (nat y j) = C ((o.2.2 j).cin _ []) → nat y j = (o.2.2 j).cin _ [])
    clash h op o ch y m y' m' k k' _ _ _ e := (Classical.em _).symm.imp_right fun ⟨_, nk, _⟩ => by
      have s := fun y (m : y ∈ h) => List.mem_append_left (h.map fun y => .sa y.1.sr y.1.y.a) (show _ ∈ (run h op o ch).kcalls _ G from
        List.mem_append_right _ (List.mem_flatMap.2 ⟨y.1, List.mem_map_of_mem m, .tail _ (.head _)⟩))
      injection e with e; simp only [Prod.mk.injEq] at e
      injection nk _ (List.mem_append_right _ (List.mem_map_of_mem m)) _ (List.mem_append_right _ (List.mem_map_of_mem m')) e.2.1 with e4 e5
      simp only [φ, frontChosen]; rw [e.1, e.2.2.2, e4, e5, (mu_inj on' nk (s y m) (s y' m') e.2.2.2).2.1]
    pick h op o := let y := run h op o fun _ _ => none; φ.pick h op (y.accts, y.b, y.kw, y.l, y.r)
    red h op o ch i m w v e a := (Classical.em _).symm.imp_right fun ⟨cl, _, inj⟩ =>
      have ⟨acc, kt⟩ := joinS W _ G (run h op o ch) o.2.2 C fun j l => ⟨a.1 j l, inj j l⟩
      (φ.red h op _ ch i m w v e ⟨acc, a.2.1⟩).resolve_left fun c => c (cl a.2.2 kt) }
open ManyMessageSet in
/-- The authority object on the many-message class. a: the matrix (A, b0). AUTH is bounded by the collision term, the seed terms, and γ ^ R times the sum of a challenge-guess term, a point-mass term and the SIS and LWE terms. R counts trials, and γ >= 1 is the simulator's loss per trial (the field γ of Impl). -/
theorem auth_many_bound {Ω K ι ι' Z I Kl Nu : Type} [Fintype Ω] [Nonempty Ω] {d} [NeZero d] [CommRing K] [Algebra ℝ K] {N : NegacyclicNorm.Neg d K} [Fintype ι] [Fintype ι']
    [AddCommGroup Z] [Fintype I] [Fintype Nu] {p : Ω → Par N ι ι'} [∀ a, Fintype (p a).Y] [∀ a, Fintype (p a).W1] [∀ a, Nonempty (p a).W1]
    {P : Kl → Pub Z I} (J : ∀ a, Impl (p a) P) [∀ a, Fintype (J a).Mu] [∀ a, Nonempty (J a).Mu] (κ : ∀ a, HashEnv W (J a).sig n) (on' C)
    (A : Fam (fun a => (J a).sig) (fun _ => lay ..) fun a => frontJ (κ a) G Sd on' Nu C)
    {lc Q qt q z : ℕ} (b : ∀ a x, (A a x).Le Q qt q []) {ee γ m β eSIS eLWE : ℝ} (he : Ee q ee) (β0 : 0 < β)
    (c : ∀ a, (J a).γ = γ ∧ Fintype.card (J a).Mu = z ∧ (p a).T0 ^ 2 + ((p a).B + (p a).T0 * (p a).Rx) ^ 2 ≤ β ^ 2)
    (hm : avg (fun a => (J a).m) ≤ m)
    (si : advSIS lc A q (fun a => (J a).emb) (1.458 * β) ≤ eSIS)
    (ky : ∀ k d, advLWE lc A q k d ≤ eLWE) : let R := lc * qt; let Q := Q + 1; let M := Q + R + 2
    mean lc A true ≤ mean lc A false +
      ((Q + n) * n / Fintype.card Sd + 2 * (n + 3 * R) * (Q + n + 3 * R) / z) +
      γ ^ R * (ee * (q + 2) * (17 * M / 2 ^ Fintype.card I + √(17 * M * eSIS) + 2 * R * (Q + R + 1) * m) + 2 * ee * n * eLWE) := by
  intro R Q' M
  have s := st_sis lc A b (z := 2 ^ Fintype.card I) _ β0 (fun a h => (J a).par h.1) fun a =>
    ⟨by simp, fun _ _ e => congrArg (p a).gam e, (J a).facts (c a).2.2⟩
  have := top lc A he b (ρ := 1) (h := 3) (ms := 1 / Fintype.card Sd) (fun a => ⟨(c a).1, rfl, rfl, rfl, congrArg (fun z : ℕ => 1 / (z : ℝ)) (c a).2.1⟩) hm
    (s.trans (add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left si (by positivity))) _)) ky
  simpa only [Nat.cast_pow, Nat.cast_one, one_add_one_eq_two, mul_one_div, Nat.cast_ofNat] using this
open OneMessageSigner in
/-- any pattern Rj; p < 2^-3071 in the mean over A -/
theorem auth_one_bound {Rj T Mu : Type} [Fintype Rj] [Fintype T] [Nonempty T] [Fintype Mu] [Nonempty Mu] (cap : Rj) (xz xl) (sib : T → Option OneMessageSigner.Ch)
    (κ : ∀ a, HashEnv W (sig a cap xz xl sib Mu) n) (on' : G.off = none')
    (A : Fam (fun a => sig a cap xz xl sib Mu) (fun _ => lay ..) fun a => frontFixed (κ a) G Sd on') {lc Q qt q : ℕ}
    (b : ∀ a x, (A a x).Le Q qt q []) {ee eST eLWE : ℝ} (he : Ee q ee) (st : advST lc A q ≤ eST)
    (ky : ∀ k d, advLWE lc A q k d ≤ eLWE) : let R := lc * qt; let Q := Q + 1
    mean lc A true ≤ mean lc A false +
      ((Q + n) * n / Fintype.card Sd + 2 * (n + 3 * R) * (Q + n + 3 * R) / Fintype.card Mu) +
      (ee * (q + 2) * (eST + (1 + Fintype.card Rj) * R * (Q + R + 1) * (2 / (2 ^ 12) ^ 256)) + 2 * ee * n * eLWE) := by
  have k : ∀ x y : ℝ, 0 < y → x ^ 2 ≤ 2 / (y ^ 2) ^ 256 → x ≤ 2 / y ^ 256 := fun x y y0 h => (abs_le_of_sq_le_sq' (h.trans (by
    rw [div_pow, pow_right_comm]; gcongr; norm_num)) (by positivity)).2
  have hp : avg OneMessageSigner.mass ≤ 2 / (2 ^ 12) ^ 256 := k _ _ (by norm_num) ((ManyMessageSet.avg_sq _).trans (by rw [← pow_mul 2 12 2]; exact g2.le))
  generalize (2 : ℝ) / (2 ^ 12) ^ 256 = p at *
  have := top lc A he b (γ := 1) (h := 3) (ρ := Fintype.card Rj) (ms := 1 / Fintype.card Sd) (mz := 1 / Fintype.card Mu) (p := p)
    (fun a => ⟨rfl, rfl, rfl, rfl, rfl⟩) ((avg_mono (g := OneMessageSigner.mass) fun a => le_of_eq (by dsimp only)).trans hp) st ky
  simpa only [one_pow, one_mul, mul_one_div, Nat.cast_ofNat] using this
end EitherOrderSigning
#print axioms EitherOrderSigning.Run.col
#print axioms EitherOrderSigning.FreeLink.RunEither.col
#print axioms EitherOrderSigning.auth_many_bound
#print axioms EitherOrderSigning.auth_one_bound
#print axioms EitherOrderSigning.top
#print axioms EitherOrderSigning.frontFixed
#print axioms EitherOrderSigning.frontChosen
#print axioms EitherOrderSigning.frontJ
