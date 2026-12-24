import LedgerRules.SigningDeviceActs
import LedgerRules.ScreenEnd
/-! The one device, beside device_end (which gives Screened, LaneSafe and the clean lists): cards and lane texts are the enrolled ones, own lane coins, retries of moves, the joined sum. -/
namespace LedgerRules.ChainCircuits.SingleDevice
open List Safe TransparentLane _root_.Lane DevicePress Dev
variable {net : Prim} {o : Ops W4} {P : ChainCircuits.Par} {T' : Table W4} {KL} {c : Cf W4 Bytes} {occ} {seed : Nat}
theorem alg_lt {br b} (h : T'.at? br = some b) : b.alg < 256 := by
  obtain ⟨f, k⟩ := Option.filter_eq_some_iff.1 h; have m := mem_of_find?_eq_some f
  simp only [Table.ok, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at k
  have := k.2.1.1.1.1 b m b m; omega
theorem small_of {k : Card W4} (h : algOf k < 256) : Small k := by unfold algOf at h; unfold Small; split at h <;> omega
/-- every answer on a card: its tag passed, and its kind of leaf is the row's -/
theorem dev_ok {br a y k} (h : device net o T' KL c occ seed br a = some y) (m : k ∈ a.card) : ∃ b ∈ T'.at? br, k.2 = k.1.tag o b.d (acctSeed net seed) ∧ algOf k.1 = b.alg ∧
    y.1.pages.head? = some (banner o b.d (acctSeed net seed) k.1) := by
  obtain ⟨b, h0, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨hb, g⟩ := Option.filter_eq_some_iff.1 h0; clear h0
  have ok : ∀ {k : Card W4} {en}, k.ok o b.par b.d (acctSeed net seed) en = true → en = k.tag o b.d (acctSeed net seed) := fun h => by simpa [Card.ok, b.on] using h
  refine ⟨b, hb, and_left_comm.1 ⟨by cases a <;> cases m <;> exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 g).1, ?_⟩⟩
  cases a <;> cases m <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, DevicePress.gd, beq_iff_eq,
    Option.filter_eq_some_iff, Bool.and_eq_true, Table.shw, Table.shwM, showK, DefaultFormat.shwM, PS.shwM, hb, Option.pure_def, Option.some.injEq, exists_eq_left'] at h
  · obtain ⟨_, e, r, p, _, -, rfl⟩ := h
    obtain ⟨b', hb', p⟩ := Option.bind_eq_some_iff.1 p; cases (e ▸ hb).symm.trans hb'
    obtain ⟨B, mb, _, u, _⟩ := DevicePress.pressK_F (Option.filter_eq_some_iff.1 p).1
    obtain ⟨_, _, _, _, _, _, v⟩ := DevicePress.pressK_iff.1 (Option.filter_eq_some_iff.1 p).1
    exact ⟨(pressF_inv (Table.dev_on B mb) u).1, congrArg head? v⟩
  · obtain ⟨_, g, rfl⟩ := h; exact ⟨ok g.2.1, rfl⟩
  · obtain ⟨_, ⟨_, g, rfl⟩, rfl⟩ := h; obtain ⟨_, _, _, _, _, g, _⟩ := DefaultFormat.shw_spec g; exact ⟨ok g, rfl⟩
  · obtain ⟨_, ⟨_, g, -⟩, rfl⟩ := h; exact ⟨ok g.1.1.1, rfl⟩
  · obtain ⟨_, g, rfl⟩ := h; exact ⟨ok g.2.1, rfl⟩
  · obtain ⟨g, rfl⟩ := h; exact ⟨ok g.1, rfl⟩
theorem dev_key {br a y k} (h : device net o T' KL c occ seed br a = some y) (m : k ∈ a.card) : ∃ b ∈ T'.at? br, k.1.key = (KL b.alg (k.1.seed o (acctSeed net seed))).1 := by
  obtain ⟨b, h0, -⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨hb, g⟩ := Option.filter_eq_some_iff.1 h0
  rw [Option.mem_def.1 m] at g; exact ⟨b, hb, beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 g).2).2).1⟩
/-- give is a release under the account named: by avk, or the banner's when it shows index i, 1 of 1 -/
theorem give_inv {w act br a y k} (h : give net o T' KL c occ seed w act br a = some y) (m : k ∈ a.card) : ∃ b ∈ T'.at? br, ∃ u, release net o T' KL c occ seed (act.under u) br a = some y ∧
    (w = .avk u ∨ ∃ i : Nat, w = .idx i ∧ u = k.1.avk o b.d (acctSeed net seed) ∧ k.1.label = o.num i ∧ k.1.n = 1) := by
  obtain ⟨s, e, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, g, r⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, -, -, p⟩ := dev_ok e m
  refine ⟨b, hb, ?_⟩
  cases w <;> simp only [Who.act] at g
  · split at g; swap; cases g
    next q =>
    obtain ⟨l, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 g
    simp only [p, banner, Option.some.injEq, Pg.pg.injEq, Page.acct.injEq] at q
    exact ⟨_, r, .inr ⟨_, rfl, q.1.symm, q.2.1.trans l.1, q.2.2.2⟩⟩
  · obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 g; exact ⟨_, r, .inl rfl⟩
  · have g := (Option.ite_none_right_eq_some.1 g).1
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases a <;> cases m <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := e; simp at g
    all_goals first | (obtain ⟨_, rfl⟩ := e; simp at g) | (obtain ⟨_, _, rfl⟩ := e; simp at g)
/-- a released payment names one class of life, and the value spent if it pays nobody -/
theorem pay_total {M L g br k en ys q l y} (h : release net o T' KL c occ seed (.pay M L g) br (.press k en ys q l) = some y) :
    (M.till = 0 ∨ M.last < 0) ∧ (∀ t ∈ M.total, sumV (q.acts true) = t) ∧ (M.total = none → M.pay ≠ [] ∨ M.out ≠ 0) := by
  simp only [release, device, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.bind_eq_some_iff, Option.bind_eq_bind, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, ⟨⟨_, _, _, _, r, p, _, _, rfl⟩, u⟩, -⟩ := h
  simp only [yes, Bool.and_eq_true] at u; obtain ⟨a, u⟩ := u.1.1.1.1.2
  obtain ⟨_, _, _, _, p, _⟩ := Table.press_inv p; obtain ⟨_, _, _, _, _, _, e⟩ := DevicePress.pressK_iff.1 p
  refine ⟨by simpa using a, fun t m => ?_, fun m => by simpa [Screen.spent, m] using u⟩
  rw [Screen.spent, Option.mem_def.1 m] at u
  have := all_eq_true.1 u _ (e ▸ mem_append_right _ (mem_append_right _ (.tail _ (.tail _ (.head _)))))
  exact Option.some.inj (beq_iff_eq.1 this)
/-- one card that left a device, under any table -/
structure En1 where
  (seed : Nat) (T : Table W4) (br : U) (a : Ask) (k : Card W4) (en : W4)
variable (net) in
/-- the text shown at Enrol -/
def En1.text (e : En1) : Text := match e.a with | .join R (some z) => if R.lz = .z then ⟨0, 0, 1, 0, []⟩ else z | .join .. => ⟨0, 0, 1, 0, []⟩ | _ => single net e.seed e.k.label
variable (net o KL c occ) in
def En1.Ok (d : Nat) (e : En1) : Prop := (∃ s, device net o e.T KL c occ e.seed e.br e.a = some (s, .card (e.k, e.en))) ∧ (e.k.n < 256 ∧ e.k.place < 256) ∧ ∀ b ∈ e.T.rows, b.d = d
theorem En1.Ok.spec {d} {e : En1} (h : e.Ok net o KL c occ d) (z0 : zero o = .z) : ∃ b ∈ e.T.at? e.br, e.en = e.k.tag o d (acctSeed net e.seed) ∧ algOf e.k = b.alg ∧
    (e.k.single = true ∧ e.text net = single net e.seed e.k.label ∧ (∃ i : Nat, e.a = .one i ∧ e.k.label = o.num i) ∨ e.k.single = false ∧ (2 ≤ e.k.t ∧ 2 ≤ e.k.n) ∧ (e.k.lz = .z ∧ e.text net = ⟨0, 0, 1, 0, []⟩ ∨
      ∃ R, e.k.lz = R.lz ∧ R.lz ≠ .z ∧ (e.text net).th' ≠ 1 ∧ lzRead net o c e.seed (KL b.alg) (e.text net) (acctSeed net e.seed) R = true)) := by
  obtain ⟨sd, T0, br, a, k, en⟩ := e; obtain ⟨⟨_, h⟩, sm, rw⟩ := h
  obtain ⟨b, h0, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨hb, g⟩ := Option.filter_eq_some_iff.1 h0; clear h0
  obtain rfl := rw b (mem_of_find?_eq_some (Option.filter_eq_some_iff.1 hb).1); have al := alg_lt hb
  refine ⟨b, hb, ?_⟩; dsimp only at *
  cases a <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq, and_false, exists_false, Table.enrol, hb, exists_eq_left', enrolK, DefaultFormat.enrol, enrol1, enrolN, ChainCircuits.enrol, Ans.card.injEq] at h
  · obtain ⟨_, ⟨_, _, rfl⟩, -, ⟨⟩⟩ := h
    exact ⟨rfl, (if_pos sm).trans (W4.toNat_ofNat (by omega)), .inl ⟨rfl, rfl, _, rfl, rfl⟩⟩
  · next R z _ =>
    obtain ⟨_, ⟨t, lz, ck, rfl⟩, -, ⟨⟩⟩ := h
    have n := all_eq_true.1 ck _ (.head _); simp only [b.on, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at n
    refine ⟨rfl, (if_pos sm).trans <| (if_pos t).trans (beq_iff_eq.1 (Bool.and_eq_true_iff.1 g).1), .inr ⟨rfl, ⟨t, n.1.1.1.1.2⟩, ?_⟩⟩
    by_cases q : R.lz = .z
    · exact .inl ⟨q, by cases z; rfl; exact if_pos q⟩
    · cases z <;> simp [b.on, z0, q] at lz
      exact .inr ⟨R, rfl, q, by simpa [En1.text, q] using lz⟩
/-- ENROLLED. I: all cards that left devices. A card that is answered is one that this seed enrolled, for this kind of leaf (n = 1: by its index), and the lane text in use is the one
    shown then (so 'kept', SHOW and signatures are the account's); or its tag was FORGED
    (seeds are numbers below 2^256: a larger name of an enrolled seed falls in this case too). -/
theorem enrolled {D d br a y k} {I : List En1} (x : Cx o P D) (z0 : zero o = .z) (hh : c.P.h = hB net.H fun _ => true) (dn : c.dn = W4.ofNat)
    (io : ∀ e ∈ I, e.Ok net o KL c occ d ∧ cardC o d (acctSeed net e.seed) e.k ⊆ D) (h : device net o T' KL c occ seed br a = some y) (m : k ∈ a.card)
    (rw : ∀ b ∈ T'.rows, b.d = d) (kc : cardC o d (acctSeed net seed) k.1 ⊆ D) : let sd := acctSeed net seed
    (∃ e ∈ I, e.seed = seed ∧ asRead o sd k.1 = asRead o sd e.k ∧ ∃ b ∈ T'.at? br, (∃ b0 ∈ e.T.at? e.br, b0.alg = b.alg) ∧ ((k.1.single = false → 2 ≤ k.1.t) ∧ (k.1.n = 1 → ∃ i : Nat, e.a = .one i ∧ k.1.label = o.num i)) ∧
      ∀ (l : Lq) z, l.text net o seed b k.1 k.2 = some z → NC net.H (zero o) ([(19, z.less ++ z.keys), (19, (e.text net).less ++ (e.text net).keys)].map toW) → z = e.text net) ∨
    k.2 = k.1.tag o d sd ∧ ∀ e ∈ I, e.seed = seed → e.en ≠ k.2 := by
  obtain ⟨b, hb, tg, al, -⟩ := dev_ok h m
  obtain rfl := rw b (mem_of_find?_eq_some (Option.filter_eq_some_iff.1 hb).1)
  refine (Classical.em (∃ e ∈ I, e.seed = seed ∧ e.en = k.2)).imp (fun ⟨e, me, q, u⟩ => ?_) fun n => ⟨tg, fun e me a u => n ⟨e, me, a, u⟩⟩
  subst q
  obtain ⟨b0, h0, t0, a0, w⟩ := (io e me).1.spec z0
  have r := x.card kc (io e me).2 (small_of (al ▸ alg_lt hb)) (small_of (a0 ▸ alg_lt h0)) (tg.symm.trans (u.symm.trans t0))
  have r1 : k.1.single = e.k.single := (congrArg Card.single r :); have r2 : k.1.lz = e.k.lz := (congrArg Card.lz r :)
  have r3 : k.1.label = e.k.label := (congrArg Card.label r :); have r4 : k.1.t = e.k.t := (congrArg Card.t r :)
  refine ⟨e, me, rfl, r, b, hb, ⟨b0, h0, by rw [← a0, ← al, algOf, algOf, r1, r2, r3, r4, show k.1.n = e.k.n from (congrArg Card.n r :), show k.1.place = e.k.place from (congrArg Card.place r :)]⟩, ⟨fun n => w.elim (fun v => by rw [r1, v.1] at n; cases n) (r4 ▸ ·.2.1.1),
    fun n => w.elim (r3 ▸ ·.2.2) fun v => by have : k.1.n = e.k.n := (congrArg Card.n r :); have := v.2.1.2; omega⟩, fun l z t nc => ?_⟩
  unfold Lq.text at t
  obtain ⟨v, q, -⟩ | ⟨v, -, ⟨j, q⟩ | ⟨R, j, n, -, q⟩⟩ := w
  · simp only [r1, v, r3, TransparentLane.text, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true] at t
    split at t <;> cases t; exact q.symm
  · split at t; · cases t; exact q.symm
    simp [TransparentLane.text, r1, v, r2, j] at t
  · rw [if_neg (by simp [r2, j, n])] at t
    exact (text_eq hh dn q (r2.trans j) (r1.trans v) t nc).1
variable (o P c) in
/-- release ρ holds a signature under key on msg -/
def OutRelease.gave (ρ : OutRelease) (key msg : Nat) : Prop := ∃ s ∈ ρ.a.scr o P c, ∃ u ∈ ρ.ls, u.1.1 = key ∧ laneMsg c s.1.1 s.1.2.2 s.2.1 s.2.2 u.1.2 = some msg
/-- Own lane coins. A coin at an address of text z leaves only with th (th' from abs on) distinct keys of z verifying on one msg; each release that signed msg was on this txid
    and effect, under the asked card's key, and meant. A key of z that verifies with no such release is a hostile member's or forged. -/
theorem own_end {B Sh ls ch st} (hh : c.P.h = hB net.H fun _ => true) (nm : c.P.num = id) (nf : ∀ t k m e, c.P.vf t 255 k m e = false) (on : ∀ k, P.off k = false) (h : LaneSafe o P c (c.lim B) Sh ls ch st) {Lg : List OutRelease}
    (lg : ∀ ρ ∈ Lg, release net o T' KL c occ ρ.seed ρ.act ρ.br ρ.a = some (.sigs ρ.ps ρ.ls) ∧ (∀ s ∈ ρ.a.scr o P c, s ∈ Sh) ∧ ρ.calls o P c ⊆ B)
    {z vr j y x e} (k : viewC net o z vr j ⊆ B) (n : z.keys ≠ []) (nd : z.keys.Nodup) (r : ∀ a ∈ z.less ++ z.keys, a < 2 ^ 256)
    (my : y ∈ lblks o P ls ch) (mx : x ∈ (TransparentLane.reads (c.lim B)).secs y) (fe : Fil (c.lim B).P e) (ie : e.id ∈ (TransparentLane.reads (c.lim B)).ids x.1)
    (w : e.w = ((view net o z vr).addr net j 0).w) : ∃ t mu f q, LeftBy c (c.lim B) (lblks o P ls ch) e.id x.2.1 t mu f q ∧ ∃ a ∈ (view net o z vr).leaves, ∃ msg,
      (c.lim B).P.h tMsg [mu, lw net a] = some msg ∧ a.abs ≤ t ∧ (q.tris.length = a.th ∧ q.tris ≠ []) ∧ (q.tris.map fun u => (u.alg, u.key)).Nodup ∧
      (∀ u ∈ q.tris, (u.alg = 1 ∧ u.key ∈ z.keys) ∧ c.P.vf t u.alg u.key msg u.ev = true) ∧
      ∀ ρ ∈ Lg, ∀ key, ρ.gave o P c key msg → ∃ s ∈ ρ.a.scr o P c, (s.2.1 = x.2.1 ∧ s.eff c = f.eff) ∧ ∃ m ∈ ρ.act.src, ∃ b ∈ T'.at? ρ.br, ∃ k ∈ ρ.a.card, ∃ l ∈ ρ.a.lq,
        ∃ z ∈ l.text net o ρ.seed b k.1 k.2, k.1.avk o b.d (acctSeed net ρ.seed) = m.1 ∧ key = z.keys.getD k.1.place 0 ∧ Meant net (view net o z (k.1.view o (acctSeed net ρ.seed))) m.2 s.1.2.2 s.2.2 := by
  obtain ⟨t, mu, f, q, a1, a, a2, msg, a3, a4, a5, a6, a7, g⟩ := h.own hh nm k n nd r my mx fe ie w
  obtain ⟨_, _, _, _, _, _, v⟩ := lane_end on h lg my mx fe ie
  refine ⟨t, mu, f, q, a1, a, a2, msg, a3, a4, a5, a6, fun u m => ⟨(a7 u m).1.resolve_right (fun e => by have := (a7 u m).2; rw [e, nf] at this; cases this), (a7 u m).2⟩, fun ρ m key ⟨s, ms, u, mu', e1, e2⟩ => ?_⟩
  obtain ⟨s', ms', M, mM, b, hb, k, mk, l, ml, z, tz, _, av, i, _, _, me, _⟩ := v ρ m u mu'
  cases ms.symm.trans ms'
  have : s.1.2.1 = false := by revert ms; unfold Ask.scr; split <;> rintro ⟨⟩ <;> rfl
  obtain ⟨⟨_, _, _⟩, _⟩ := s; cases this
  exact ⟨_, ms, g _ ((lg ρ m).2.1 _ ms) (gives_of e2 fun t mt => (lg ρ m).2.2 (mem_flatMap.2 ⟨_, Option.mem_toList.2 ms, mem_flatMap.2 ⟨t, Option.mem_toList.2 mt, mem_map_of_mem mu'⟩⟩)),
    M, mM, b, hb, k, mk, l, ml, z, tz, av, e1 ▸ i.1, me⟩
/-- the view leaf is no key: the built lane meets the premise nf of own_end -/
theorem no_view_sig {sub must t k m e} : (cfNet net sub must).P.vf t 255 k m e = false := by simp [cfNet]
/-- AGAIN, moves. A move released on name n and any run that lists n (first id j, notes v) are mined as one section. -/
theorem move_again {D B Sh ls ch st src L n br k en l ps sg j v x x'} (cx : Cx o P D) (h : LaneSafe o P c (c.lim B) Sh ls ch st)
    (r : release net o T' KL c occ seed (.move src L (some n)) br (.lane k en l) = some (.sigs ps sg)) (e : n ∈ names o j v)
    (d : inC o (l.x.head c).2 [] ⊆ D) (d' : inC o j v ⊆ D) (s : (l.x.head c).2 < 2 ^ 256 ∧ j < 2 ^ 256) : let R := TransparentLane.reads (c.lim B); let S := (lblks o P ls ch).flatMap R.secs
    x ∈ S → x' ∈ S → R.ids x.1 = l.x.ins.map (·.id) → (j ≠ 0 → j ∈ R.ids x'.1) → x = x' := fun m m' i i' => by
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, _⟩ | ⟨_, _, _, _, _, ⟨⟩, ⟨⟩, _, _, g, _⟩⟩ := release_sigs r
  obtain ⟨z, rfl⟩ | ⟨_, ⟨⟩, _⟩ := name_in cx d d' s (g _ rfl) e
  refine one_in (f := fun y => (TransparentLane.reads (c.lim B)).ids y.1) (p := (· == (l.x.head c).2)) ?_ x m x' m' ⟨_, ?_, beq_self_eq_true _⟩ ⟨_, i' z, beq_self_eq_true _⟩
  · rw [← countP_eq_length_filter, flatMap_assoc]; exact nodup_iff_count.1 h.paid.once.1 _
  · rw [i]; revert z; unfold Sec.head; cases l.x.ins; exact fun z => (z rfl).elim; exact fun _ => .head _
/-- POOL + LANE, one mined press: notes in + vin = meant + own notes + change + fee + kept + named + surplus -/
theorem one_end {Hs d M L g br l ps sg B Sh ls ch st Cr Ver J N b} {Lg : List (DevicePress.Rel (TransparentLane.reads c))} {ρ} (S : Screened o P Hs d Cr Ver J ch N Lg) (h : LaneSafe o P c (c.lim B) Sh ls ch st)
    (up : ∀ b ∈ T'.rows, ∃ Q, b.par = upP P Q) (m : ρ ∈ Lg) (u : release net o T' KL c occ seed (.pay M L g) br (.press ρ.c ρ.en ρ.ys ρ.F.q l) = some (.sigs ps sg))
    (eM : ρ.M = { M with lane := ρ.F.q.hd.lane } ∧ ρ.sd = acctSeed net seed) (sh : ∀ s ∈ (Ask.press ρ.c ρ.en ρ.ys ρ.F.q l).scr o P c, s ∈ Sh ∧ (s.1.2.2.dig c).isSome)
    (mb : b ∈ Safe.bodies (ch.map (·.1))) (tx : ρ.F.q.hd.m o P = b.m o P) : let vr := ρ.c.view o ρ.sd; let q := ρ.F.q; ρ.Did o P d Cr b ∧ (b.fee.toNat : Int) ≤ M.cap ∧
    ∃ (cg : Got W4) (rest : List (Note W4)), b.cmF = cg.nt.cm o ∧ Cr M.src vr cg ∧ rest <+~ q.acts false ∧ (∀ n ∈ rest, (∃ g, g.nt = n ∧ Cr M.src vr g) ∨ n.v = 0 ∧ n.pk = zero o) ∧
    let pl : Int := (M.pay.map fun y => (y.2.1.toNat : Int)).sum + sumV rest + cg.nt.v.toNat + b.fee.toNat
    ∃ y ∈ lblks o P ls ch, ∃ x', (⟨b.m o P, b.lane, b.coin, toInt b.vbal, b.fee.toNat⟩, x') ∈ y.2.1.zip ((TransparentLane.reads (c.lim B)).read y.1).1 ∧ (L = none ∧ x' = none ∧ sumV (q.acts true) = pl ∨
      ∃ L' ∈ L, ∃ a ∈ x', ∃ R ∈ T'.at? br, ∃ z ∈ l.bind (·.text net o seed R ρ.c ρ.en), ∃ kept, kept ++ L'.named ~ a.2.2.outs ∧ (∀ w ∈ kept, (view net o z vr).own net w = true) ∧
        kept.length ≤ (if z.keys = [] then 0 else 2) ∧ a.2.2.vin = L'.vin ∧ ∃ s : Int, 0 ≤ s ∧ s ≤ L'.tip ∧ sumV (q.acts true) + a.2.2.vin = pl + vO kept + vO L'.named + s) := by
  have D := ((S b mb).1 _ m tx).1.1
  obtain ⟨⟨_, hd, _, _, _, f, _⟩, cg, _, rest, a1, a2, a3, _, a4, _, _, e⟩ := id D
  obtain ⟨_, _, y, my, x', mx, w⟩ := join_end h up u sh mb hd
  rw [eM.1] at e f a2 a4; dsimp only at e; rw [← eM.2] at w
  refine ⟨D, f, cg, rest, a1, a2, (sublist_append_right ..).subperm.trans a3.subperm, a4, y, my, x', mx, w.imp (fun ⟨i, j, v⟩ => ⟨i, j, by omega⟩)
    fun ⟨L', i, a, j, R, n, z, tz, v, _, ⟨_, ln⟩, kp, _, p1, p2, p3, s, s1, s2, s3⟩ => have p := (p3.symm.append_left kp).trans p1
      ⟨L', i, a, j, R, n, z, tz, kp, p, p2, by rw [← p.length_eq, length_append, Nat.add_comm] at ln; exact Nat.le_of_add_le_add_left ln, v, s, s1, s2, by omega⟩⟩
end LedgerRules.ChainCircuits.SingleDevice
#print axioms LedgerRules.ChainCircuits.SingleDevice.give_inv
#print axioms LedgerRules.ChainCircuits.SingleDevice.pay_total
#print axioms LedgerRules.ChainCircuits.SingleDevice.enrolled
#print axioms LedgerRules.ChainCircuits.SingleDevice.own_end
#print axioms LedgerRules.ChainCircuits.SingleDevice.move_again
#print axioms LedgerRules.ChainCircuits.SingleDevice.one_end
