import DevicePrivacy.LedgerRules.LiveBorn
import DevicePrivacy.LedgerRules.WalletDerivability
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Plans with own = false in closed form: part, join, prove. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {E : Env W}
variable (o P) in
def raws (ks : Acct → PK W) (q : Req (Note W) W) (ck gr : W) : List (Raw W) :=
  q.ins.zipIdx.map (bSp o ks q (coin o ck) gr) ++ q.outs.zipIdx.map (bOu o P (coin o ck) gr)
theorem fm_get {α β} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome = true) →
    (l.filterMap f).length = l.length ∧ ∀ t : Nat, (l.filterMap f)[t]? = l[t]?.bind f
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | a :: l, h => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (h a (.head _))
    have := fm_get (l := l) fun x m => h x (.tail _ m)
    rw [filterMap_cons, e]
    exact ⟨by simp [this.1], fun | 0 => e.symm | t + 1 => this.2 t⟩
theorem mkCells_z {co : Nat → W} {rho x1 fee} : ∀ (ls : List (List (Raw W))) j s ow (k : Nat) c,
    (mkCells P co rho x1 fee j s ow ls)[k]? = some c → c.z = co (8 * (j + k) + 5)
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, _, _, _, 0, _, h => by cases h; rfl
  | _ :: r, j, _, _, k + 1, c, h => by rw [mkCells_z r _ _ _ k c h]; congr 2; omega
theorem align_self {c : Core W} {g : (W × Nat × W) × Nat → c.Note} : ∀ (xs : List (W × Nat × W)) (k),
    (∀ y ∈ xs.zipIdx k, c.owner (g y) = y.1.1 ∧ c.value (g y) = y.1.2.1) → align ((xs.zipIdx k).map g) xs = ((xs.zipIdx k).map g).map some
  | [], _, _ => rfl
  | x :: r, k, h => by
    have a := h (x, k) (.head _)
    rw [zipIdx_cons, map_cons, align, find?_cons_of_pos (by simp [a.1, a.2])]
    dsimp only
    rw [erase_cons_head, align_self r _ fun y m => h y (.tail _ m)]; rfl
variable (o P E) in
/-- what join makes of the request q of party p -/
structure Cf (p : Nat) (q : Req (Note W) W) (ck gr : W) (ord : List Nat) (pl : Plan W) (dg : W) : Prop where
  perm : ord.Perm (range (q.ins.length + q.outs.length)) ∧ 0 < ord.length ∧ ord.length < 2 ^ 16
  ok : ∃ x1 rg, ChainCircuits.PlanOk o P pl (nkOf o E p) ((ord.filterMap ((raws o P (ksOf o E p) q ck gr)[·]?)).map (Raw.res (nkOf o E p)))
    (q.chg, coin2 o ck dg 0, .ofNat q.cap, .ofNat q.cap) x1 rg
  hx : pl.hx.flatten = (ord.filterMap ((raws o P (ksOf o E p) q ck gr)[·]?)).map (·.2.2)
  hd : pl.q.hd = ⟨.ofNat ord.length, pl.q.hd.As, ofInt q.pub, P.branch, .ofNat q.ext.till, q.ext.coin, zero o, q.memo⟩
  z : ∀ (j : Nat) c, pl.q.cells[j]? = some c → c.z = coin2 o ck dg (8 * j + 5)
  au : q.ins ≠ [] → pl.au = (ksOf o E p (0, 0)).au
  shut : pl.dr.acts = []
theorem part_cf (hP : P.Ok) (ow : P.own = false) {p dk ch co y} {pl : Plan W} {q : Req (Note W) W}
    (h : (coreR o P Hs low).part (ksOf o E p) dk ch q co = some (pl, y)) (pk : ∀ y ∈ q.ins, y.2.pk = (ksOf o E p y.1).pk o P) :
    ∃ ck gr, (∃ vw, ck = o.H DomainTagNumber.ck [(ksOf o E p (0, 0)).hk, co 0, vw]) ∧
      align (c := coreR o P Hs low) pl.outs q.outs = q.outs.zipIdx.map (fun y => some (bOu o P (coin o ck) gr y).1.nt) ∧
      ∀ ord pl', (coreR o P Hs low).join pl [] ord = some pl' → ∃ dg, Cf o P E p q ck gr ord pl' dg := by
  obtain ⟨d, a, c, _, jn⟩ := part_inv h
  have k := draft_ok (nk := nkOf o E p) hP a (fun y m => ⟨pk y m, rfl, rfl⟩) id
  rw [draft_eq] at a
  obtain ⟨g, a⟩ := ite_some a
  obtain ⟨gr, -, a⟩ := Option.map_eq_some_iff.1 a
  generalize hc : bCk o P _ _ q (co 0) [] (zero o) = ck at a
  have nf : ∀ y, bFold P q y = false := fun y => by simp [bFold, ow]
  have bo : bOuts P q = q.outs := filter_eq_self.2 fun y _ => by simp [nf]
  have da : d.acts = (raws o P (ksOf o E p) q ck gr).map some := by
    rw [← a]; simp [bDraft, bO, nf, raws, Function.comp_def]
  have ln : d.acts.length = q.ins.length + q.outs.length := by simp [da, raws]
  simp only [bGuard, bW, bN, bo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, all_eq_true, length_nil, Nat.add_zero] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, -⟩, -⟩, g4⟩, g5⟩, g6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := g
  refine ⟨ck, gr, ⟨_, hc.symm⟩, ?_, fun ord pl' j => ?_⟩
  · have e : pl.dr.acts = d.acts := by rw [← close_dr c]
    have : pl.outs = q.outs.zipIdx.map fun y => (bOu o P (coin o ck) gr y).1.nt := by
      rw [Plan.outs, if_neg (by rw [e, isEmpty_iff, ← length_eq_zero_iff]; omega), Draft.outs, e, da]
      simp [raws, filterMap_map, Function.comp_def, bSp, bOu]
    rw [this]
    refine (align_self (c := coreR o P Hs low) (g := fun y => (bOu o P (coin o ck) gr y).1.nt) _ _ fun y m => ⟨rfl, ?_⟩).trans map_map
    have := g6 _ (mem_zip1 m); have := P.MAX.toNat_lt
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']; omega
  rw [jn] at j
  obtain ⟨p1, c', rfl⟩ := Option.map_eq_some_iff.1 j
  have B := k.close hP c'
  obtain ⟨ok, _, pm, hd, _⟩ := close_ok hP k.ok c'
  have fm : (ord.filterMap fun i => (d.acts[i]?).join) = ord.filterMap ((raws o P (ksOf o E p) q ck gr)[·]?) := by
    congr 1; funext i; rw [da, getElem?_map]; cases (raws o P (ksOf o E p) q ck gr)[i]? <;> rfl
  have n1 := ok.n.1
  rw [Draft.all, fm] at ok n1
  obtain ⟨_, gd, c2⟩ := Option.bind_eq_some_iff.1 c'
  obtain ⟨prev, -, c2⟩ := Option.bind_eq_some_iff.1 c2
  have pr : ord.Perm (range (q.ins.length + q.outs.length)) := by simpa [guard, isPerm_iff, ln] using gd
  have ol : ord.length = q.ins.length + q.outs.length := by simpa using pr.length_eq
  have := hP.sum.2
  have fe : d.fee o ord = (q.chg, d.co o ord 0, .ofNat q.cap, .ofNat q.cap) := by
    rw [← a]; simp only [Draft.fee, bDraft, bW, bo, ← g1, Option.getD_none, Int.add_sub_cancel]
    congr 3; rw [← UInt64.toNat_inj]; simp [ofInt]; omega
  have ck' : d.ck = ck := by rw [← a]; rfl
  rw [fe, Draft.co, ck'] at ok
  refine ⟨_, ⟨pr, by omega, by omega⟩, ⟨_, _, ok.shut⟩, ?_, ?_, fun j c e => ?_, fun ne => (B.au.resolve_right fun g => ne g.1).2.2, rfl⟩
  · cases c2
    show (map (map _) (chunks _ _ _)).flatten = _
    rw [← map_flatten, fm, flatten_chunks P _ _ _ fun k l e => ?_]
    · rw [chunks_eq, length_map, length_range, show d.hd.n.toNat = _ from n1, length_map]; exact cells_ge hP.C.1 _
    · rw [chunks_eq] at e; obtain ⟨j, a, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map ▸ e)
      obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 a; simp at a; rw [a]
  · show p1.q.hd = _
    rw [hd, ← a, ol]; simp [bDraft, bHd, bN, bo, Plan.shut]
  · cases c2; rw [mkCells_z _ _ _ _ _ _ e, Nat.zero_add, ck']; rfl
theorem apply_top {s s' : St W (Hs.S W)} {b} (a : apply o P Hs s b = .ok s') : s'.n = s.n + 1 ∧ s'.ancs.head?.map (·.2) =
    some (Anc.word o P ⟨s'.n, s'.fr.root o DomainTagNumber.nd, Hs.root o s'.hs, (s.sp o P).root o DomainTagNumber.sp⟩) := by
  simp only [apply, bind, Except.bind] at a
  iterate 4 (split at a; cases a)
  cases a; exact ⟨rfl, rfl⟩
theorem chain_top {ch s} (c : Chain o P Hs ch s) : (arch o P Hs ch).ancs.length = ch.length + 1 ∧ s.n = ch.length ∧
    ∃ an, (arch o P Hs ch).ancs[ch.length]? = some an ∧ an.n = ch.length ∧ s.ancs.head?.map (·.2) = some (an.word o P) := by
  induction c with
  | nil => exact ⟨rfl, rfl, _, rfl, rfl, by simp [genesis, Anc.word, Par.x]⟩
  | cons c a ih =>
    rw [arch_cons c.arch.1 a]
    have := apply_top a
    exact ⟨by simp [ih.1], by simp [ih.2.1, this.1], ⟨_, _, _, _⟩, by rw [length_cons, ← ih.1, getElem?_concat_length], by simp [ih.2.1, this.1], this.2⟩
end DevicePrivacy.LedgerRules.Criterion
