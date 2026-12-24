import LedgerRules.SingleDevice
import LedgerRules.ConsentLimits
import LedgerRules.DefaultMemoEnds
import LedgerRules.LaneDeviceAddresses
import LedgerRules.LiveMake
/-! The one device: signatures leave under pay or move only; the lane's ends; one act, one set of inputs. -/
namespace LedgerRules.ChainCircuits.SingleDevice
open List Safe TransparentLane _root_.Lane
variable {net : Prim} {o : Ops W4} {P : ChainCircuits.Par} {T' : Table W4} {KL} {c : Cf W4 Bytes} {occ} {seed : Nat}
variable (net) in
/-- section x with pool value v is what L means; outputs not named lie at addresses of view w -/
def Meant (w : TransparentLane.View) (L : LMeans) (x : Sec Bytes) (v : Int) : Prop := x.vin = L.vin ∧ (x.exp ≠ 0 ∧ x.exp ≤ L.exp) ∧ ((x.memo = if L.memo = [] then 0 else memoW net.H L.memo) ∧ x.outs.length ≤ L.named.length + if w.keys = [] then 0 else 2) ∧
  ∃ kept named, kept ++ named ~ x.outs ∧ (∀ q ∈ kept, w.own net q = true) ∧ named ~ L.named ∧ ∃ s : Int, 0 ≤ s ∧ s ≤ L.tip ∧ L.vin + v = vO kept + vO L.named + s
variable (net o c seed) in
/-- the card's text is z; section and signatures: each is the card's key on the message of (l.x, m, v) under the leaf meant -/
def Laned (b : Branch W4) (k : Card W4) (en : W4) (L : LMeans) (l : Lq) (m : W4) (v : Int) (sg : List ((Nat × Nat) × Bytes)) : Prop :=
  ∃ z ∈ l.text net o seed b k en, let u := sgnOf net o seed k z l.rnd; Meant net u.v L l.x v ∧ ∀ e ∈ sg,
    (e.1.1 = u.pk ∧ ∃ a ∈ u.v.leaves, e.1.2 = lw net a ∧ (a.th, a.abs) ∈ L.leaf) ∧ ∃ g, laneMsg c l.y l.x m v e.1.2 = some g ∧ e.2 = sigOf net u g
theorem run_ok {b k en v m m' cl s} {l : Lq} {L : LMeans} (h : l.run net o T' c seed b k en v m cl = some s) (u : L.ok (s.1, l.mm) = true) (e : ∀ t ∈ m, t = m') :
    Laned net o c seed b k en L l m' v s.2 := by
  obtain ⟨z, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨h, g⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨⟨a1, ⟨a2, a3, _⟩, _, a4, a5, kp, a6, _, a7⟩, t⟩ := devLane_signs h
  simp only [LMeans.ok, Bool.and_eq_true, beq_iff_eq, isPerm_iff, decide_eq_true_eq] at u g
  obtain ⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩ := u
  have p := filter_append_perm kp l.x.outs
  refine ⟨z, a, ⟨a1 ▸ u1, ⟨a3, a2 ▸ u4⟩, ⟨u5 ▸ g.1.2, u2.length_eq ▸ g.2⟩, _, _, p, fun q m => a6 q (mem_filter.1 m).2, a7 ▸ u2, _, a5.1, u3, ?_⟩, fun y m => ⟨u6 ▸ (t y m).1, let ⟨_, r, w⟩ := (t y m).2; e _ r ▸ w⟩⟩
  have i : vO (l.x.outs.filter kp) + vO (l.x.outs.filter (!kp ·)) = vO l.x.outs := by rw [← show vO _ = vO _ from (p.map Out.v).sum_nat]; simp [vO]
  have j : vO s.1.named = vO L.named := (u2.map Out.v).sum_nat
  rw [a7] at j; omega
/-- All signatures: a consented whole press (the pool's end: Table.press, consents), with its section meant; or a meant section alone -/
theorem release_sigs {act br a ps ls} (h : release net o T' KL c occ seed act br a = some (.sigs ps ls)) : ∃ b ∈ T'.at? br,
    (∃ M L g k en ys q l r, act = .pay M L g ∧ a = .press k en ys q l ∧ br = q.hd.branch ∧ pool net o T' c occ seed k en ys q l = some r ∧ consents { M with lane := q.hd.lane } r.2 = true ∧
      ps = r.1.2.1 ∧ (∀ w ∈ g, w ∈ names o q.hd.coin (q.acts true)) ∧
      (L = none ∧ l = none ∧ ls = [] ∨ ∃ L' ∈ L, ∃ l' ∈ l, Laned net o c seed b k en L' l' (q.hd.m o b.par) (toInt q.hd.vbal) ls)) ∨
    ∃ L g k en l, act = .move (k.avk o b.d (acctSeed net seed)) L g ∧ a = .lane k en l ∧ ps = [] ∧ (k.ok o b.par b.d (acctSeed net seed) en = true ∧ DefaultFormat.lim o b.par T'.tab k = true) ∧ (∀ w ∈ g, w ∈ names o (l.x.head c).2 []) ∧
      Laned net o c seed b k en L l (l.x.head c).1 0 ls := by
  simp only [release, device, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s, _⟩, ⟨⟨b, ⟨hb, -⟩, h⟩, y⟩, ⟨⟩⟩ := h
  replace y := (Bool.and_eq_true_iff.1 y).1
  refine ⟨b, hb, ?_⟩
  cases a <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, DevicePress.gd, Ans.sigs.injEq, beq_iff_eq, Option.filter_eq_some_iff, Bool.and_eq_true] at h
  · next k en ys q l =>
    obtain ⟨_, e, r, p, t, g, rfl, rfl, rfl⟩ := h
    rcases act with ⟨M, L, w⟩ | ⟨a, L, w⟩ | _ <;> simp only [yes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at y
    rotate_left; omega; omega
    refine .inl ⟨M, L, w, k, en, ys, q, l, r, rfl, rfl, e, p, y.1.2, rfl, fun _ m => by cases m; simpa [Screen.names] using y.1.1.2, ?_⟩
    have tx : ∀ t ∈ r.1.2.2, t = q.hd.m o b.par := fun t m => by
      obtain ⟨b', hb', p⟩ := Option.bind_eq_some_iff.1 p; cases (e ▸ hb).symm.trans hb'
      obtain ⟨B, mb, _, p, _⟩ := DevicePress.pressK_F (Option.filter_eq_some_iff.1 p).1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, lm, _⟩ := pressF_inv (Table.dev_on B mb) p
      rw [(lm t m).2.2.2]; simp only [Hd.m, u, uN, b.on, Table.dev_on B mb]
    cases l
    · cases g; cases L; exact .inl ⟨rfl, rfl, rfl⟩; cases y.2
    · obtain ⟨_, g', ⟨⟩⟩ := Option.map_eq_some_iff.1 g; obtain ⟨_, j, rfl⟩ := Option.map_eq_some_iff.1 g'
      cases L; cases y.2; exact .inr ⟨_, rfl, _, rfl, by simpa using run_ok j y.2 tx⟩
  · next k en l =>
    obtain ⟨t, g, rfl, rfl, rfl⟩ := h
    rcases act with ⟨M, L, w⟩ | ⟨a, L, w⟩ | _ <;> simp only [yes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at y
    omega; swap; omega
    obtain rfl : _ = a := by simpa [banner] using y.2
    exact .inr ⟨L, w, k, en, l, rfl, rfl, rfl, g.2, fun _ m => by cases m; simpa [Screen.names] using y.1.1.2, run_ok g.1 y.1.2 fun _ m => by cases m; rfl⟩
/-- other replies leave under see only, on the kind and words meant -/
theorem release_see {n hd br a y} (h : release net o T' KL c occ seed (.see n hd) br a = some y) : ∃ s, device net o T' KL c occ seed br a = some (s, y) ∧ s.kind = n ∧ s.head = hd ∧ ∀ p l, y ≠ .sigs p l := by
  have g := fun p l (e : y = .sigs p l) => release_sigs (e ▸ h)
  simp only [release, Option.map_eq_some_iff, Option.filter_eq_some_iff, yes, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨s, _⟩, ⟨h, y, -⟩, rfl⟩ := h
  exact ⟨s, h, y.1.2, y.2, fun p l e => by obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, _⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩⟩ := g p l e⟩
/-- with no name to compare, single accounts only -/
theorem release_named {act br a y} (h : release net o T' KL c occ seed act br a = some y) (g : (∃ M L, act = .pay M L none) ∨ ∃ u L, act = .move u L none) :
    ∃ s, device net o T' KL c occ seed br a = some (s, y) ∧ ∀ u l t n, .pg (.acct u l t n) ∈ s.pages → n ≤ 1 := by
  simp only [release, Option.map_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true] at h
  obtain ⟨⟨s, _⟩, ⟨h, z, -⟩, rfl⟩ := h
  refine ⟨s, h, fun _ _ _ _ m => ?_⟩
  obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := g <;> simp only [yes, Bool.and_eq_true] at z <;> exact of_decide_eq_true (all_eq_true.1 z.1.1.2 _ m)
/-- one release with signatures -/
structure OutRelease where
  (seed : Nat) (act : Act) (br : U) (a : Ask) (ps : List (W4 × W4)) (ls : List ((Nat × Nat) × Bytes))
variable (o P c) in
/-- the section shown, the word signed on, the pool's value: read off the ask -/
def Ask.scr : Ask → Option (Safe.Scr Bytes)
  | .press _ _ _ q (some l) => some ((l.y, false, l.x), q.hd.m o P, toInt q.hd.vbal) | .lane _ _ l => some ((l.y, false, l.x), (l.x.head c).1, 0) | _ => none
variable (o P c) in
def OutRelease.calls (ρ : OutRelease) : List (Cl Nat) := (ρ.a.scr o P c).toList.flatMap fun s => (hMu c.P (s.eff c)).toList.flatMap fun mu => ρ.ls.map fun e => (tMsg, [mu, e.1.2])
def Act.src : Act → Option (W4 × LMeans) | .pay M (some L) _ => some (M.src, L) | .move a L _ => some (a, L) | _ => none
theorem pay_src {k en ys q l r M b} (hb : T'.at? q.hd.branch = some b) (p : pool net o T' c occ seed k en ys q l = some r) (u : consents M r.2 = true) : k.avk o b.d (acctSeed net seed) = M.src := by
  obtain ⟨b', hb', p⟩ := Option.bind_eq_some_iff.1 p; cases hb.symm.trans hb'
  obtain ⟨_, _, _, _, _, _, e⟩ := DevicePress.pressK_iff.1 (Option.filter_eq_some_iff.1 p).1
  exact beq_iff_eq.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 u).2 (banner o b.d _ k) (by rw [e]; exact .head _))
/-- Lane end. An input leaves by tx f under a leaf of its policy (LaneSafe.auth, own). Every released lane signature is its card's on a message g;
    if g is f's, then f is the section of that release, on this txid, and is what the act means for the card's account. -/
theorem lane_end {B Sh ls ch st} (on : ∀ k, P.off k = false) (h : LaneSafe o P c (c.lim B) Sh ls ch st) {Lg : List OutRelease}
    (lg : ∀ ρ ∈ Lg, release net o T' KL c occ ρ.seed ρ.act ρ.br ρ.a = some (.sigs ρ.ps ρ.ls) ∧ (∀ s ∈ ρ.a.scr o P c, s ∈ Sh) ∧ ρ.calls o P c ⊆ B)
    {y x e} (my : y ∈ lblks o P ls ch) (mx : x ∈ (TransparentLane.reads (c.lim B)).secs y) (fe : Fil (c.lim B).P e) (ie : e.id ∈ (TransparentLane.reads (c.lim B)).ids x.1) :
    ∃ n mu f q, LeftBy c (c.lim B) (lblks o P ls ch) e.id x.2.1 n mu f q ∧
      ((q.tris.any fun u => !c.P.isLock u.alg) = true ∧
        ∀ pol rho t, polRoot (c.lim B).P pol = some rho → (c.lim B).P.h tO [rho, t] = some e.w → ∃ e' l lam msg, leafHash (c.lim B).P l = some lam ∧
          (c.lim B).P.h tMsg [mu, lam] = some msg ∧ _root_.Lane.Via (c.lim B).P pol n msg e' q l) ∧
      ∀ ρ ∈ Lg, ∀ u ∈ ρ.ls, ∃ s ∈ ρ.a.scr o P c, ∃ m ∈ ρ.act.src, ∃ b ∈ T'.at? ρ.br, ∃ k ∈ ρ.a.card, ∃ l ∈ ρ.a.lq, ∃ z ∈ l.text net o ρ.seed b k.1 k.2, ∃ g, k.1.avk o b.d (acctSeed net ρ.seed) = m.1 ∧
        let w := sgnOf net o ρ.seed k.1 z l.rnd; (u.1.1 = w.pk ∧ ∃ a ∈ w.v.leaves, u.1.2 = lw net a ∧ (a.th, a.abs) ∈ m.2.leaf) ∧ u.2 = sigOf net w g ∧ laneMsg c s.1.1 s.1.2.2 s.2.1 s.2.2 u.1.2 = some g ∧ Meant net w.v m.2 s.1.2.2 s.2.2 ∧
        ∀ lam, (c.lim B).P.h tMsg [mu, lam] = some g → s.2.1 = x.2.1 ∧ s.eff c = f.eff := by
  obtain ⟨n, mu, f, q, a, b, z⟩ := h.auth y my x mx e fe ie
  refine ⟨n, mu, f, q, a, z, fun ⟨sd, act, br, ask, ps, ls⟩ m u mu' => ?_⟩
  obtain ⟨r, v, w⟩ := lg _ m
  replace w := fun s ms t mt => w (mem_flatMap.2 ⟨s, Option.mem_toList.2 ms, mem_flatMap.2 ⟨t, Option.mem_toList.2 mt, mem_map_of_mem mu'⟩⟩)
  clear m; dsimp only at *
  obtain ⟨B', hb, ⟨M, _, _, k, en, _, q, _, _, ⟨⟩, ⟨⟩, ⟨⟩, p, cs, _, _, ⟨_, _, ⟨⟩⟩ | ⟨L, ⟨⟩, l, ⟨⟩, t, tx, me, sg⟩⟩ | ⟨L, _, k, en, l, ⟨⟩, ⟨⟩, _, _, _, t, tx, me, sg⟩⟩ := release_sigs r
  · cases mu'
  · obtain ⟨i, g, j, s⟩ := sg u mu'
    rw [show q.hd.m o B'.par = q.hd.m o P by simp only [Hd.m, ChainCircuits.u, uN, B'.on, on]] at j
    exact ⟨_, rfl, _, rfl, B', hb, _, rfl, _, rfl, t, tx, g, (pay_src hb p cs :), i, s, j, me, fun lam e => b lam g e _ (v _ rfl) (gives_of j (w _ rfl))⟩
  · obtain ⟨i, g, j, s⟩ := sg u mu'
    exact ⟨_, rfl, _, rfl, B', hb, _, rfl, _, rfl, t, tx, g, rfl, i, s, j, me, fun lam e => b lam g e _ (v _ rfl) (gives_of j (w _ rfl))⟩
/-- Joined end (also where no lane key signs). The section mined beside the body is the one shown and meant, or there is none;
    notes in + vin = notes out + change before the fee + kept + named + surplus. -/
theorem join_end {B Sh ls ch st M L g br k en ys q l ps sg} (h : LaneSafe o P c (c.lim B) Sh ls ch st) (up : ∀ b ∈ T'.rows, ∃ Q, b.par = upP P Q)
    (r : release net o T' KL c occ seed (.pay M L g) br (.press k en ys q l) = some (.sigs ps sg))
    (sh : ∀ s ∈ (Ask.press k en ys q l).scr o P c, s ∈ Sh ∧ (s.1.2.2.dig c).isSome) {b} (mb : b ∈ Safe.bodies (ch.map (·.1))) (hd : q.hd = b.toHd) :
    toInt b.vbal = M.out ∧ sumV (q.acts true) = sumV (q.acts false) + sumV (q.chg o P).toList + M.out ∧
    ∃ y ∈ lblks o P ls ch, ∃ x', (⟨b.m o P, b.lane, b.coin, toInt b.vbal, b.fee.toNat⟩, x') ∈ y.2.1.zip ((TransparentLane.reads (c.lim B)).read y.1).1 ∧
      (L = none ∧ x' = none ∧ M.out = 0 ∨ ∃ L' ∈ L, ∃ a ∈ x', ∃ R ∈ T'.at? br, ∃ z ∈ l.bind (·.text net o seed R k en), Meant net (view net o z (k.view o (acctSeed net seed))) L' a.2.2 M.out) := by
  obtain ⟨R, hb, ⟨_, _, _, _, _, _, _, _, r, ⟨⟩, ⟨⟩, _, p, cs, _, _, la⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩⟩ := release_sigs r
  obtain ⟨_, R', _, _, p, w, _⟩ := Table.press_inv p
  obtain ⟨_, _, Z, mz, pe, _, nt, _⟩ := DevicePress.pressK_whole Table.dev_on p w
  obtain ⟨Y, a, _, pf, _, _, ep⟩ := DevicePress.pressK_iff.1 p
  have fe := (DevicePress.whole_shape (Table.dev_on Y (mem_of_find?_eq_some a)) pf w).1
  have kk := fun y q => all_eq_true.1 (Bool.and_eq_true_iff.1 cs).2 y (ep ▸ mem_append_right _ q)
  have v : toInt q.hd.vbal = M.out := (DevicePress.tail_solo fe).symm.trans (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (kk _ (mem_append_right _ (.head _)))).1)
  have vb : toInt b.vbal = M.out := by rw [← v, hd]
  obtain ⟨Z, mz', rfl⟩ := mem_map.1 mz; obtain ⟨Q, eQ⟩ := up Z mz'
  have pn := (pressL_inv _ _ _ _ _ (Z.on _) (DefaultFormat.press_inv pe).1).1
  simp only [Branch.row, eQ] at pn nt
  obtain ⟨_, y, my, x', mx, sm, ti⟩ := h.screen _ _ _ _ _ _ _ _ _ _ pn (Bool.or_eq_true_iff.2 (.inl fe)) (fun a m => by cases l <;> cases m; exact sh _ rfl) b mb hd
  refine ⟨vb, by have : q.net o P = _ := nt; rw [SReq.net] at this; omega, y, my, x', mx, ?_⟩
  obtain ⟨e, rfl, _⟩ | ⟨L', mL, l, ⟨⟩, z, tx, me, _⟩ := la <;> cases x'
  · exact .inl ⟨e, rfl, vb ▸ ti⟩
  · cases sm
  · cases sm
  · obtain ⟨s1, s2, s3, _, s4⟩ := sm
    exact .inr ⟨L', mL, _, rfl, R, hb, z, tx, by unfold Meant at me ⊢; rw [← s1, ← s2, ← s3, ← s4, ← v]; exact me⟩
theorem one_in {α β} {f : α → List β} {p : β → Bool} : ∀ {l : List α}, ((l.flatMap f).filter p).length ≤ 1 → ∀ a ∈ l, ∀ b ∈ l, (∃ g ∈ f a, p g) → (∃ g ∈ f b, p g) → a = b
  | x :: l, h, a, ma, b, mb, u, v => by
    rw [flatMap_cons, filter_append, length_append] at h
    have k : ∀ {a}, (∃ g ∈ f a, p g) → 0 < ((f a).filter p).length ∧ (a ∈ l → 0 < ((l.flatMap f).filter p).length) := fun ⟨_, m, q⟩ =>
      ⟨length_pos_of_mem (mem_filter.2 ⟨m, q⟩), fun z => length_pos_of_mem (mem_filter.2 ⟨mem_flatMap.2 ⟨_, z, m⟩, q⟩)⟩
    rcases mem_cons.1 ma with rfl | na <;> rcases mem_cons.1 mb with rfl | nb
    · rfl
    · have := (k u).1; have := (k v).2 nb; omega
    · have := (k v).1; have := (k u).2 na; omega
    · exact one_in (by omega) a na b nb u v
def inC {W : Type} [DecidableEq W] (o : Ops W) (i : Nat) (u : List (Note W)) : List (Safe.Call W) := (inA o i u).map (DomainTagNumber.inp, ·) ++ u.flatMap (Safe.noteC o)
/-- a shared name is a shared first lane id or a shared note -/
theorem name_in {W : Type} [DecidableEq W] {o : Ops W} {D i j u v w} (k : Cx o P D) (d : inC o i u ⊆ D) (d' : inC o j v ⊆ D) (r : i < 2 ^ 256 ∧ j < 2 ^ 256)
    (a : w ∈ names o i u) (b : w ∈ names o j v) : i ≠ 0 ∧ i = j ∨ ∃ n ∈ u, n ∈ v := by
  obtain ⟨x, a, e'⟩ := mem_map.1 a; obtain ⟨y, b, e⟩ := mem_map.1 b
  cases (Prod.mk.inj (k.nc.inj _ (d' (mem_append_left _ (mem_map_of_mem b))) _ (d (mem_append_left _ (mem_map_of_mem a))) (e.trans e'.symm))).2
  clear e e'
  simp only [inA, mem_append, mem_map, mem_ite_nil_left, mem_singleton] at a b
  obtain ⟨z, rfl⟩ | ⟨n, m, rfl⟩ := a <;> obtain ⟨_, e⟩ | ⟨n', m', e⟩ := b
  · exact .inl ⟨z, k.num _ _ r.1 r.2 (cons.inj e).1⟩
  · cases (cons.inj e).2
  · cases (cons.inj e).2
  · exact .inr ⟨n, m, k.note (fun _ q => d' (mem_append_right _ (mem_flatMap.2 ⟨_, m', q⟩))) (fun _ q => d (mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩))) (cons.inj (cons.inj e).2).1 ▸ m'⟩
/-- AGAIN. Two runs that list one name are mined as one body (the notes spent being listed ones). -/
theorem again_once {W : Type} [DecidableEq W] {o : Ops W} {Hs D Sg J ch Hn Lg} (k : Cx o P D) (w : Words o P Hs Sg J ch Hn Lg) (fr : Safe.Fresh ch) {p p' b b' n} (m : p ∈ Lg) (m' : p' ∈ Lg)
    (d : inC o p.2.hd.coin (p.2.acts true) ⊆ D) (d' : inC o p'.2.hd.coin (p'.2.acts true) ⊆ D) (e : n ∈ names o p.2.hd.coin (p.2.acts true)) (e' : n ∈ names o p'.2.hd.coin (p'.2.acts true))
    (mb : b ∈ Safe.bodies (ch.map (·.1))) (mb' : b' ∈ Safe.bodies (ch.map (·.1))) (t : p.2.hd.m o P = b.m o P) (t' : p'.2.hd.m o P = b'.m o P)
    (s : ∀ y ∈ p.2.acts true, y ∈ p'.2.acts true → ∃ x ∈ Hn, x.2 = y) (r : b.coin < 2 ^ 256 ∧ b'.coin < 2 ^ 256) : b = b' := by
  rw [(w.tile b mb p m t).1.hd] at d e; rw [(w.tile b' mb' p' m' t').1.hd] at d' e'
  obtain ⟨s, q⟩ | ⟨y, i, i'⟩ := name_in k d d' r e e'
  · exact Pairwise.forall_of_forall_of_flip (R := fun y z : Body W => y.coin ≠ 0 → y.coin = z.coin → y = z) (fun _ _ _ _ => rfl)
      (fr.1.imp fun h a b => (h a b).elim) (fr.1.imp fun {y z} h (a : z.coin ≠ 0) (b : z.coin = y.coin) => (h (b ▸ a) b.symm).elim) mb mb' s q
  · obtain ⟨x, mx, rfl⟩ := s y i i'
    exact one_in (w.respend x mx) b mb b' mb' ((w.listed b mb p m t _ i).2 x mx rfl) ((w.listed b' mb' p' m' t' _ i').2 x mx rfl)
end LedgerRules.ChainCircuits.SingleDevice
#print axioms LedgerRules.ChainCircuits.SingleDevice.release_sigs
#print axioms LedgerRules.ChainCircuits.SingleDevice.release_see
#print axioms LedgerRules.ChainCircuits.SingleDevice.lane_end
#print axioms LedgerRules.ChainCircuits.SingleDevice.join_end
#print axioms LedgerRules.ChainCircuits.SingleDevice.again_once
