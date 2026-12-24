import PaymentPages.JoinedHalves
import WalletProgram.NetGrounds
/-! LawL.page as a discharge, for any program whose payment pages are the device's. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N} in
/-- the field page of LawL -/
def PageLaw (E : Env N) (U : Univ P) : Prop := ∀ {c b k k0 y p q z a i x l g v}, U.act i (.pay x l g v) → z.fits x = true → (x.to.all fun t => t.2.1 == 0 || x.strs.any (N.fpOf · == t.1)) = true →
    U.ch (b :: c) → Hon U E k → Hon U E k0 → y ∈ walk k 0 c b → Drew U E p q (.pay z 0) a → z.src = N.avk k0 → P.about q = N.txid y.1 → (mined (b :: c)).count (N.txid y.1) = 1 →
    let gone := (y.2.map (·.1)).filter (N.hit k c b y.1); let new := (N.made k c b y.1).filter fun i => y.2.all (·.1.id != i.id)
    let due := z.to.filter fun t => t.2.1 != 0 && x.strs.any fun s => N.fpOf s == t.1 && N.owns k s
    sub due (new.map (·.to)) = true ∧ (z.src = N.avk k → sumV gone - sumV new + (due.map fun t => (t.2.1 : Int)).sum ≤ z.cost ∧ new.countP (fun e => e.to.2.1 != 0 && e.kind == 0) ≤ due.length + 3 ∧ ∀ t ∈ z.total, sumV gone ≤ t) ∧ c.length ≤ z.till ∧ N.pub y.1 = z.out
example {N} {P : Prog N} {E} {U : Univ P} (L : LawL U E) : PageLaw E U := L.page
namespace OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.ChainCircuits.SingleDevice
variable {S : Setup} {P : Prog (net S)} (F : Fam S.o S.b0.par S.Hs) (occ : W4 → P.Req → W4 → Card W4 → SReq W4 → Bool) (ask : P.Req → W4 → U × Ask)
/-- a payment screen is SingleDevice.device's, on the ask that request and coin name -/
def Dv : Prop := ∀ sd q co pg y z r, P.dev sd q co = some (pg, y) → read S pg = some (.pay z r) →
  ∃ KL ans, SingleDevice.device S.net S.o S.T KL S.c (occ sd q) sd.toNat (ask q co).1 (ask q co).2 = some (pg.1, ans) ∧ P.about q = txA S (ask q co).2
/-- the card that pays is the honest key's -/
def TieLaw (E : Env (net S)) (U : Univ P) : Prop := ∀ p q z y k, Drew U E p q (.pay z 0) y → Hon U E k → z.src = k.au → ∀ sd ∈ E.seeds[p]?, ∀ co pg, U.word co → P.dev sd q co = some (pg, y) →
  read S pg = some (.pay z 0) → TieAt S k sd.toNat (ask q co).1 (ask q co).2
/-- an honest member's device drew the roster's pages, with the label, t and n of her group -/
def joins (E : Env (net S)) (Y : Lst P) (q : Nat × P.Req) : Bool := E.seeds[q.1]?.any fun sd => Y.word.any fun co => match (P.dev sd q.2 co).bind (read S ·.1) with
  | some (.enrol l _ t n) => E.grps.any fun g => g.label == l && g.hon.contains q.1 && g.t == t && g.mem.length == n | _ => false
def keysOf (E : Env (net S)) (Y : Lst P) : List Key := E.seeds.flatMap (fun s => (range S.T.cap).map (one S s)) ++ ((Y.rq.filter (joins E Y)).filterMap (P.ros ·.2)).map (net S).many
def strsOf : HushGames.Act W4 → List (List W4) | .pay x .. => x.strs | _ => []
def pageF (E : Env (net S)) (Y : Lst P) : Cs := .join ((keysOf E Y).flatMap fun k => Y.act.flatMap fun x => Y.blk.flatMap fun b => Y.rq.flatMap fun q => E.seeds[q.1]?.toList.flatMap fun sd =>
  Y.word.map fun co => pageC S k F (occ sd q.2) sd.toNat (strsOf x.2) b.1 b.2.1 (ask q.2 co).2)
variable {F occ ask}
theorem pageC_wf (t : ∀ t, (F.N t).sc.core.Tg) {occ k sd strs c b a} : (pageC S k F occ sd strs c b a).Wf S := by
  have m (h : Hd W4) : Tg (mC S.o h) := by unfold mC; tg
  have f {X : PS W4} {y} : Tg (PS.fpC S.o X y) := by unfold PS.fpC; tg
  have d : Tg (pageC S k F occ sd strs c b a).D := Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨chain_tg t, Tg_flat fun _ => Tg_flat fun _ => f⟩, by cases a <;> first | exact m _ | exact Tg_nil⟩,
    Tg_flat fun _ => Tg_app.2 ⟨Tg_app.2 ⟨m _, Tg_flat fun _ => Tg_app.2 ⟨Tg_flat fun _ => f, Tg_flat fun _ => by unfold PS.gotC; tg⟩⟩,
      by cases a <;> first | exact Tg_nil | exact Tg_flat fun _ => Tg_flat fun _ => rel_tg t⟩⟩
  have l : Sm (pageC S k F occ sd strs c b a).B := Sm_app Sm_map (Sm_flat fun _ => Sm_app (Sm_app Sm_map Sm_map) (sm_sec _))
  refine ⟨fun x u => (d x u).imp_right fun h => ⟨h.1, Nat.lt_trans h.2 (by decide)⟩, nofun, fun x u => Nat.lt_trans (l x u) (by decide), fun x u => ?_⟩
  cases a <;> simp only [pageC, askX, kemX, mem_flatMap, mem_map, not_mem_nil] at u
  obtain ⟨_, _, _, _, _, _, ⟨V, _⟩, _, _, _, _, _, rfl⟩ := u; cases V <;> rfl
/-- from any bridge: br gives each accepted chain its Ground over F -/
theorem page_of {a E Y} {U : Univ P} (h : PgOk S) (dv : Dv occ ask) (i : U.In Y) (g : Good S a) (s : (pageF F occ ask E Y).Sub a) (tie : TieLaw ask E U)
    (br : ∀ b c, U.ch (b :: c) → blkL S (b :: c) ⊆ a.B ∧ ∃ Sg Sh, ∃ G : Ground S Sg a.D a.D2 a.B Sh (b :: c), G.F = F) : PageLaw E U := by
  intro c b k _ y p q z r j x _ _ _ ua ft st uc hk _ my dr _ ab _
  obtain ⟨l, _, _, G, rfl⟩ := br b c uc
  obtain ⟨uq, sd, hs, co, pg, uw, d, rd⟩ := dr.1
  obtain ⟨_, _, e, tx⟩ := dv _ _ _ _ _ _ _ d rd
  obtain ⟨⟨t, _, ub, _⟩, _⟩ := uc
  have mk : k ∈ keysOf E Y := by
    cases hk with
    | one u v => exact mem_append_left _ (mem_flatMap.2 ⟨_, u, mem_map_of_mem (mem_range.2 v)⟩)
    | many u w v =>
      obtain ⟨⟨u, _, a1, co, _, a2, a3, a4⟩, -⟩ := u; obtain ⟨g, b1, b2, b3, b4, b5⟩ := w
      refine mem_append_right _ (mem_map_of_mem (mem_filterMap.2 ⟨_, mem_filter.2 ⟨i.rq u, (Option.any_eq_true ..).2 ⟨_, a1, any_eq_true.2 ⟨co, i.word a2, ?_⟩⟩⟩, v⟩))
      dsimp only; rw [a3, Option.bind_some, show read S _ = _ from a4]; exact any_eq_true.2 ⟨g, b1, by simp [*]⟩
  refine page_at h g G my (fun _ u => l (mem_append_left _ (mem_append_left _ u)))
    (s.of_join (mem_flatMap.2 ⟨k, mk, mem_flatMap.2 ⟨_, i.act ua, mem_flatMap.2 ⟨_, i.blk ub, mem_flatMap.2 ⟨_, i.rq uq, mem_flatMap.2 ⟨sd, Option.mem_toList.2 hs, mem_map_of_mem (i.word uw)⟩⟩⟩⟩⟩))
    e rd (tx.symm.trans ab) (fun o => tie _ _ _ _ _ dr hk o sd hs co pg uw d rd) fun t m n => ?_
  simp only [Pay.fits, Bool.and_eq_true, isPerm_iff] at ft
  have pm : z.to ~ x.to := by tauto
  simpa [n] using all_eq_true.1 st t (pm.subset m)
/-- the node's bridge -/
theorem page_gives {sp ft} (ti : Tie S F sp) (h : PgOk S) (dv : Dv occ ask) (tie : Gives ft (TieLaw ask)) :
    Gives (fun E Y => .join [nodeC F sp Y, pageF (mix S F sp) occ ask E Y, ft E Y]) (PageLaw (P := P)) := by
  refine ⟨fun E Y => .join (forall_mem_cons.2 ⟨nodeC_wf ti Y, forall_mem_cons.2 ⟨.join fun _ u => ?_, forall_mem_singleton.2 (tie.1 E Y)⟩⟩), fun E ms a w s g => ?_⟩
  · simp only [mem_flatMap, mem_map] at u
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := u; exact pageC_wf (F := mix S F sp) ti.tg
  · have n := s.of_join (.head _)
    have r := @page_of _ _ _ _ _ _ _ _ _ h dv (of_in E ms) g (s.of_join (.tail _ (.head _))) (tie.2 E ms a w (s.of_join (.tail _ (.tail _ (.head _)))) g) fun b c ⟨⟨_, _, u, o⟩, v⟩ =>
      let ⟨_, _, _, _, _, _, G⟩ := grounds ti h.lo.builtLane (of_in E ms) n g v u o
      ⟨(n.of_join (mem_map_of_mem ((of_in E ms).blk u))).B, _, _, G [] (nil_subset _)⟩
    exact @r
theorem len_of (h : ∀ V ∈ DefaultFormat.all S.T.tab, match V with | .inl X => 0 < X.len | .inr X => 0 < X.le) (s : List W4) (n : s.length = 3) : adrOf S s = none := by
  cases e : adrOf S s with | none => rfl | some y =>
  obtain ⟨b, _, u⟩ := exists_of_findSome?_eq_some e
  obtain ⟨⟨_, m⟩, rfl, _, k, _⟩ := DefaultFormat.getPub_spec b.on u
  have := h _ (DefaultFormat.row_all m); obtain ⟨V, y⟩ := y
  cases V <;> simp only [PS.putA, length_cons, Vs.okEk] at n k this <;> omega
theorem reach_of (n : S.rowFrom.length + 1 = S.T.rows.length) (u : S.rowFrom.Pairwise (· < ·)) (z : 0 ∉ S.rowFrom) : ∀ B ∈ S.T.rows, ∃ t ∈ 0 :: S.rowFrom, br S t = B := fun B m => by
  obtain ⟨i, h, rfl⟩ := getElem_of_mem m
  have k {t} (e : row S t = i) : br S t = S.T.rows[i] := by rw [br, e, getD_eq_getElem?_getD, getElem?_eq_getElem h]; rfl
  obtain _ | i := i
  · exact ⟨0, .head _, k (countP_eq_zero.2 fun a v w => z (Nat.le_zero.1 (of_decide_eq_true w) ▸ v))⟩
  have l : i < S.rowFrom.length := by omega
  refine ⟨S.rowFrom[i], .tail _ (getElem_mem l), k ?_⟩
  have e : S.rowFrom.take i ++ S.rowFrom[i] :: S.rowFrom.drop (i + 1) = S.rowFrom := by rw [← drop_eq_getElem_cons l, take_append_drop]
  generalize S.rowFrom[i] = x at e; unfold row; rw [← e] at u ⊢
  obtain ⟨_, p, q⟩ := pairwise_append.1 u
  rw [countP_append, countP_cons, countP_eq_length.2 fun a v => decide_eq_true (Nat.le_of_lt (q a v x (.head _))),
    countP_eq_zero.2 fun a v w => Nat.not_le_of_lt ((pairwise_cons.1 p).1 a v) (of_decide_eq_true w), length_take_of_le (Nat.le_of_lt l)]; simp
end OnceLinks
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.OnceLinks.reach_of
#print axioms LedgerRules.HushGames.OnceLinks.page_gives
