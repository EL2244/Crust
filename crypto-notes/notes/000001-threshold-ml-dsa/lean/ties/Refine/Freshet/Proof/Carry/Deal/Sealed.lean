import Refine.Freshet.Proof.Carry.Deal.Rows
/-! # The dealing under the dealer's marks, beside the dealing of the reduction -/
noncomputable section
namespace Refine.Freshet.Whole.Deal
open Common Rust Spec Prepare Prepare.Sharing Classical Function
open Refine.Nilas (label first bodyBytes padBytes drawnVec used)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length pack_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatMap_range flatten_get flatten_length cut_flatten bind_ok lagrange_eval)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open Oracle
variable [Lock] {Y : Setting}

/-! ## The coupling of fresh values -/
/-- The parcel of an honest party stands in place of its stream, and the listed opening in place of the hiding bytes. -/
def turn (g : Group) (T : Y.Table) (κ : Fin Y.U) (l : Party Y) (R : Fresh Y) : Fresh Y := { R with
  stream := fun m => if m ∉ Y.C ∧ ¬ g.Streams (l + 1) (m + 1) then (fun i => (pointsOf T κ l m)[i.val]!) - R.stream m else R.stream m
  hide := fun b k => R.hide b k ^^^ (opening T κ l b)[k.val]! }
omit [Lock] in
theorem xor_xor (x y : Fin 256) : x ^^^ y ^^^ y = x := by
  have lt : ∀ u v : Fin 256, (u ^^^ v).val = u.val ^^^ v.val := fun u v => Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) u.isLt v.isLt)
  exact Fin.ext (by rw [lt, lt, Nat.xor_xor_cancel_right])
omit [Lock] in
theorem unif_turn {α β : Type} [Fintype α] [Nonempty α] {e : α → α} (h : Involutive e) (f : α → PMF β) :
    (unif α).bind (fun x => f (e x)) = (unif α).bind f := by
  conv_rhs => rw [unif, ← Dealing.map_uniform_of_bijective e h.bijective, PMF.bind_map]
  rfl
theorem law_turn (g : Group) (T : Y.Table) (κ l) : (Fresh.law Y).map (turn g T κ l) = Fresh.law Y := by
  simp only [Fresh.law, bind, pure, PMF.map_bind, PMF.pure_map, turn]
  refine congrArg _ (funext fun s => congrArg _ (funext fun c => Eq.trans (congrArg _ (funext fun u => ?_))
    (unif_turn (e := fun u m => if m ∉ Y.C ∧ ¬ g.Streams (l + 1) (m.val + 1) then (fun i => (pointsOf T κ l m)[i.val]!) - u m else u m)
      (fun u => funext fun m => by dsimp only; split <;> simp) _)))
  exact unif_turn (e := fun (h : Lot Y → Fin 48 → Fin 256) b k => h b k ^^^ (opening T κ l b)[k.val]!)
    (fun h => funext fun b => funext fun k => xor_xor ..) fun h => (unif _).bind fun gr => (unif _).bind fun lf => (unif _).bind fun p =>
      PMF.pure (⟨s, c, _, h, gr, lf, p⟩ : Fresh Y)

/-! ## The parts of the reduction's dealing -/
section Parts
variable (g : Group) (l : Party Y) (R : Fresh Y) (sh : Shape) (sid : Bytes) (keys : Keys) (o : DealOut Y.G)
def sentOf (m : Party Y) : Bytes := let ct := keys.ciphertexts[m.val]!
  if ct = [] ∨ m = l then [] else if g.Streams (l + 1) (m + 1) then ct
  else ct ++ pack (if m ∈ Y.C then subVals (pointsIn o m) (.ofFn (R.stream m)) else .ofFn (R.stream m))
def rootFrom (m : Party Y) : Bytes := let k := sieve Y.O sid (l + 1) (m.val + 1) keys.secrets[m.val]!
  if keys.ciphertexts[m.val]! = [] ∧ m ≠ l then zeros 48 else root Y.O (if m ∈ Y.C then leaves Y.O g sh k ((pointsIn o m).drop (Y.shape.low g))
    else leaves (marked Y.O (Link.leaves ⟨sid, [], [], keys.secrets[m.val]!, R.grain m, R.leaf m⟩ l m)) g sh k [])
def headerOf : Bytes := digestsDig Y.O (digestsOf o) ++ backDig Y.O (backOf o R.hide) ++
  (List.ofFn fun m => if sentOf g l R keys o m = [] then zeros 64 else parcelDig Y.O keys.digests[m.val]! (sentOf g l R keys o m)).flatten ++
  (List.ofFn (rootFrom g l R sh sid keys o)).flatten ++ pack (atBases g (l + 1) o.scores)
/-- The state of a dealer with the given points and rows. -/
def dealtWith (x : Joined) (P : List ℕ) (low high : Vals) (rows : List Vals) : Dealt :=
  let n := g.s.n; let own {α : Type} (u v : α) := (List.replicate n u).set l v
  ⟨x.session, x.seeds, x.keys, g.s.parties.map fun j => if j ∈ P then cut x.lives (64 * (j - 1)) 64 else zeros 64,
    ⟨own [] low, own [] high, own [] (digestsOf o), own (zeros 64) (headerDig Y.O sid (l + 1) (headerOf g l R sh sid keys o)),
      ⟨l + 1, .ofFn fun m : Party Y => link Y.O sid (l + 1) (m.val + 1) keys.secrets[m.val]!, .replicate n (zeros 98), .replicate n false⟩,
      own (zeros 98) (sieve Y.O sid (l + 1) (l + 1) keys.secrets[l.val]!), rows⟩, own 1 0, .replicate n []⟩
/-- The seal on the header. -/
def sealOf (once : Bytes × Bytes) : Option Bytes := Y.O.sign 87 once.2
  (Nilas.formatted (label "freshet/deal") (headerDig Y.O sid (l + 1) (headerOf g l R sh sid keys o))) (fix 32 ((List.ofFn R.coins).drop (32 * g.s.n)))
end Parts

variable {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {l : Party Y} {g : Group} {R : Fresh Y} {x : Joined} {req sid : Bytes} {sh : Shape}
  {P : List ℕ} {keys : Keys}
theorem parties_map {α : Type} (hg : g.s = Y.s) (f : ℕ → α) : g.s.parties.map f = List.ofFn fun m : Party Y => f (m + 1) := by
  rw [hg]; exact List.ext_getElem (by simp [Setting.parties]) fun k _ _ => by simp [Setting.parties, add_comm]
theorem pointsIn_eq {m : Party Y} (hm : m ∈ Y.C) : pointsIn (outOf T a.2 κ l) m = pointsOf T κ l m := by
  simp only [pointsIn, outOf, if_pos hm, Option.bind_some, Option.map_some, Option.getD_some, pointsOf]
variable (T a κ l g R x req) in
/-- The oracles of the dealer's call. -/
abbrev dealer : Oracles := tabled a T κ x.session.sid [] 0 (dealerMark g T a κ l R x req)
theorem fair : Fair (dealerMark g T a κ l R x req) := (only_dealer l R x req).mono
theorem plain : Agree (dealer T a κ l g R x req) Y.O ("freshet/parcel" :: fixedLabels) := tabled_agree (only_dealer l R x req) _

/-- The setting of an honest dealing. -/
structure Ready (Y : Setting) (a : Rho × Mat) (l : Party Y) (g : Group) (R : Fresh Y) (x : Joined) (req : Bytes) (sh : Shape) (sid : Bytes)
    (P : List ℕ) (keys : Keys) : Prop where
  (ok : Y.Ok) (hg : g.s = Y.s) (ha : g.a = a) (sizes : Sizes Y g sh) (fits : sh.Fits g) (session : x.session = ⟨g.mark, l + 1, sh, sid⟩)
  (sid : sid.length = 64) (admit : x.admit Y.O g req = .ok P) (keys : sealAll Y.O g P (req.drop g.s.n) (.ofFn R.coins) = .ok keys)
variable (h : Ready Y a l g R x req sh sid P keys)
include h
theorem Ready.secret (m : Party Y) : secretsOf g x req R m = keys.secrets[m.val]! := by
  simp only [secretsOf, h.admit, bind, Except.bind, h.keys, Except.toOption, Option.map_some, Option.getD_some]
theorem Ready.sid_eq : x.session.sid = sid := by rw [h.session]
theorem Ready.streams (m : Party Y) : stream (dealer T a κ l g R x req) sid (l + 1) (m + 1) keys.secrets[m.val]! (Y.shape.low g + Y.shape.high g) =
    streamsOf g T κ l R m := by
  rw [← h.secret, ← h.sid_eq]
  exact stream_read (tabled_hit fair (dealer_stream l R x req h.ok m)) (streamsOf_length h.ok h.hg ..)
theorem Ready.lots : Lots T a κ l (dealer T a κ l g R x req) g sh sid (turn g T κ l R).hide := by
  rw [← h.sid_eq]
  refine ⟨form_dealer h.ok h.hg h.ha h.sizes.keyLots l R x req, fun b => ?_⟩
  have ol : (opening T κ l b).length = 48 := by
    rw [opening, cut_length, List.length_ofFn, Setting.reads]; split <;> rfl
  rw [listed_read (tabled_hit fair (dealer_listed l R x req h.ok b)) List.length_ofFn]
  exact List.ext_getElem (by rw [List.length_zipWith, ol, List.length_ofFn, List.length_ofFn, min_self]) fun k _ hk => by
    rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, ← getElem!_pos (opening T κ l b)]; rfl
/-- The dealer draws the model's dealing. -/
theorem Ready.draws (lasting : Bytes) : ∃ d, x.draw (dealer T a κ l g R x req) g req (.ofFn R.seed) lasting =
    .ok ⟨x, P, keys, (List.ofFn R.coins).drop (32 * g.s.n), d⟩ ∧ Rows T κ l g d ∧ d.digests = digestsOf (outOf T a.2 κ l) ∧
      d.back = backOf (outOf T a.2 κ l) (turn g T κ l R).hide := by
  have rd := fun z => tabled_hit (a := a) (T := T) (κ := κ) (sid := x.session.sid) (own := []) (pd := 0) fair
    (dealer_coins (g := g) (T := T) (a := a) (κ := κ) l R x req (List.prefix_append (.ofFn R.seed) z))
  refine ⟨_, ?_, rows_streams (v := fun j => stream (dealer T a κ l g R x req) sid (l + 1) j keys.secrets[j - 1]! (Y.shape.low g + Y.shape.high g))
    h.ok h.hg (fun m c => by rw [Nat.add_sub_cancel, h.streams, streamsOf, if_pos c]) ..⟩
  simp only [Joined.draw, plain.admit, plain.sealAll, h.admit, bind, Except.bind, List.append_assoc,
    (rd _).bytes (n := 32 * (g.s.n + 1)) (by rw [h.hg]; exact List.length_ofFn), h.keys, pure, Except.pure]
  rw [(rd _).vals _ (n := x.session.shape.fresh g) (by rw [h.session, h.sizes.fresh]; exact freshOf_length h.ok h.hg l)]
  simp only [h.session, new_eq h.hg h.sizes h.lots, h.sizes.low, h.sizes.high]

section Drawn
variable {d : Dealing} (r : Rows T κ l g d) (rnd : Bytes)
include r
theorem Ready.parcel (m : Party Y) : Drawn.parcel (dealer T a κ l g R x req) g ⟨x, P, keys, rnd, d⟩ (m + 1) =
    sentOf g l (turn g T κ l R) keys (outOf T a.2 κ l) m := by
  have pl := pointsOf_length (T := T) (κ := κ) h.ok h.hg l m
  have pt : lowTrue T κ m l ++ highTrue T κ m l = pointsOf T κ l m := rfl
  simp only [Drawn.parcel, sentOf, h.session, Nat.add_sub_cancel, r.points h.ok h.hg m, pt, pl, h.streams, Nat.add_right_cancel_iff, Fin.val_inj]
  split
  · rfl
  split
  · rfl
  rename_i c
  rw [streamsOf, if_neg c]
  refine congrArg (_ ++ pack ·) ?_
  split <;> rename_i b
  · rw [pointsIn_eq b, show (turn g T κ l R).stream m = R.stream m from if_neg fun k => k.1 b]
  · rw [show (turn g T κ l R).stream m = _ from if_pos ⟨b, c⟩]
    rw [h.sizes.fixed.1, h.sizes.fixed.2] at pl
    exact List.ext_getElem (by simp only [subVals, List.length_zipWith, List.length_ofFn, pl, min_self]) fun i h1 _ => by
      simp only [subVals, List.getElem_zipWith, List.getElem_ofFn, Pi.sub_apply]
      rw [getElem!_pos]
omit r in
/-- The leaves for an honest party do not read its points. -/
theorem Ready.hidden {m : Party Y} (hm : m ∉ Y.C) (high : Vals) :
    leaves (dealer T a κ l g R x req) g sh (sieve Y.O sid (l + 1) (m + 1) keys.secrets[m.val]!) high =
      leafBytes ⟨sid, [], [], keys.secrets[m.val]!, R.grain m, R.leaf m⟩ := by
  have c := dealer_leaves (g := g) (T := T) (a := a) (κ := κ) l R x req h.ok hm
  rw [h.secret, h.sid_eq] at c
  exact (leaves_read h.ok κ h.sizes.lots ⟨sid, [], [], keys.secrets[m.val]!, R.grain m, R.leaf m⟩ l m h.sid (leaves_tabled fair c) high).1
theorem Ready.rootFor (m : Party Y) : Drawn.rootFor (dealer T a κ l g R x req) g ⟨x, P, keys, rnd, d⟩ (m + 1) =
    rootFrom g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) m := by
  simp only [Drawn.rootFor, rootFrom, h.session, Nat.add_sub_cancel, r.points h.ok h.hg m, ne_eq, Nat.add_right_cancel_iff, Fin.val_inj]
  rw [plain.root, plain.sieve]
  refine ite_congr rfl (fun _ => rfl) fun _ => congrArg _ ?_
  split <;> rename_i b
  · rw [pointsIn_eq b, pointsOf, List.drop_left' (lowOf_length h.ok h.hg ..)]
    refine congrFun (leaves_same fun s hs z hz => ?_).1 _
    rw [sieve_take h.sid] at hz
    have e := dealer_off (g := g) (T := T) (a := a) (κ := κ) l R x req h.ok b hs (h.sid_eq ▸ hz)
    exact tabled_miss fair e (by revert hs; generalize s = s; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> decide)
  · exact (h.hidden b _).trans (leaves_read h.ok κ h.sizes.lots ⟨sid, [], [], keys.secrets[m.val]!, R.grain m, R.leaf m⟩ l m h.sid
      (leaves_marked (only_leaves _ l m).mono covers_refl) []).1.symm
theorem Ready.header (e1 : d.digests = digestsOf (outOf T a.2 κ l)) (e2 : d.back = backOf (outOf T a.2 κ l) (turn g T κ l R).hide) :
    Drawn.header (dealer T a κ l g R x req) g ⟨x, P, keys, rnd, d⟩ = headerOf g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) := by
  have w := fun front => (scores_read (sid := sid) (i := l + 1) (front := front) h.ok h.hg h.sizes
    (tabled_hit (a := a) (T := T) (κ := κ) (sid := x.session.sid) (own := []) (pd := 0) fair (dealer_weights (g := g) (T := T) (a := a) (κ := κ) l R x req _))).2
  rw [Drawn.header, Dealing.close, h.session, r.scores h.ok h.hg (w _), e1, e2, plain.digestsDig, plain.backDig, plain.parcelDig, List.flatMap_def,
    List.flatMap_def, parties_map h.hg, parties_map h.hg]
  simp only [h.parcel r, h.rootFor r, Nat.add_sub_cancel]
  rfl
end Drawn

end Refine.Freshet.Whole.Deal
