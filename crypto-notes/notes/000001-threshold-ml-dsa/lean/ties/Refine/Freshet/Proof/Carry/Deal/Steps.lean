import Refine.Freshet.Proof.Carry.Deal.Sealed
import Refine.Freshet.Proof.Carry.Take.Model
/-! # The step of a dealer and the run of the reduction in closed form -/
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
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {g : Group} {R : Fresh Y} {x : Joined}
  {sh : Shape} {req sid : Bytes} {P : List ℕ} {keys : Keys} {t : Kept Y} {m : Dealing.State Y.G}

/-- A request that fails ahead of the lots fails in both runs. -/
theorem refused (hg : g.s = Y.s) {e} (h : (x.admit Y.O g req >>= fun P => sealAll Y.O g P (req.drop g.s.n) (.ofFn R.coins)) = .error e) (lasting : Bytes) :
    x.deal (dealer T a κ l g R x req) g req (.ofFn R.seed) lasting = .error e ∧
      deals g κ l (turn g T κ l R) t x req = pure (plainly (.gone, some (.error e)) t) := by
  have rd := fun z => tabled_hit (a := a) (T := T) (κ := κ) (sid := x.session.sid) (own := []) (pd := 0) fair
    (dealer_coins (g := g) (T := T) (a := a) (κ := κ) l R x req (List.prefix_append (.ofFn R.seed) z))
  simp only [Joined.deal, Joined.draw, deals, plain.admit, plain.sealAll, List.append_assoc, show (turn g T κ l R).coins = R.coins from rfl,
    (rd _).bytes (n := 32 * (g.s.n + 1)) (by rw [hg]; exact List.length_ofFn)]
  cases hP : x.admit Y.O g req with
  | error e' => rw [hP] at h; cases h; exact ⟨rfl, rfl⟩
  | ok P =>
    rw [hP] at h
    simp only [bind, Except.bind] at h ⊢
    simp only [h, and_self]

variable (T a κ l g R sh sid keys) in
/-- What the dealer sends under the seal σ. -/
def sends (once : Bytes × Bytes) (σ : Bytes) : Prepare.Deal := let o := outOf T a.2 κ l; let R' := turn g T κ l R
  ⟨headerOf g l R' sh sid keys o ++ once.1 ++ σ ++ digestsOf o, backOf o R'.hide, .ofFn (sentOf g l R' keys o)⟩
variable (T a κ l g R x sh sid P keys) in
/-- The state of the dealer, and the state with zeros. -/
def trueDealt : Dealt := dealtWith g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) x P (lowTrue T κ l l) (highTrue T κ l l)
  (.ofFn fun e : Fin (Y.s.f + 1) => rowVals fun v c => (coinsOf T κ l).rows v c e)
variable (T a κ l g R x sh sid P keys) in
def zeroDealt : Dealt := dealtWith g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) x P (.replicate (Y.shape.low g) 0)
  (.replicate (Y.shape.high g) 0) (.replicate (Y.s.f + 1) (.replicate (36 * Y.G.V) 0))
variable (T a κ l m) in
/-- The model's state after the dealing. -/
def dealtModel : Dealing.State Y.G := let m₁ : Dealing.State Y.G := { m with dealt := update m.dealt κ (update (m.dealt κ) l True) }
  m₁.put κ l (Take.gets (m.proc κ l) l (DealOut.got (outOf T a.2 κ l)) (heldOf T κ l l))

variable (h : Ready Y a l g R x req sh sid P keys)
include h
theorem Ready.seals {d : Dealing} (r : Rows T κ l g d) (e1 : d.digests = digestsOf (outOf T a.2 κ l))
    (e2 : d.back = backOf (outOf T a.2 κ l) (turn g T κ l R).hide) :
    Drawn.«seal» (dealer T a κ l g R x req) g ⟨x, P, keys, (List.ofFn R.coins).drop (32 * g.s.n), d⟩ = oneTime Y.O x.once >>= fun once =>
      (sealOf g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) once).elim (.error .Signature) fun σ =>
        .ok (trueDealt T a κ l g R x sh sid P keys, sends T a κ l g R sh sid keys once σ) := by
  have ons : x.session.on g = .ok () := by rw [h.session]; exact if_pos rfl
  have p := plain (T := T) (a := a) (κ := κ) (l := l) (g := g) (R := R) (x := x) (req := req)
  simp only [Drawn.«seal», ons, h.header r _ e1 e2, p.rest.oneTime, p.rest.sign, p.headerDig, p.link, p.sieve, bind, Except.bind]
  cases oneTime Y.O x.once with
  | error e => rfl
  | ok once =>
    simp only [sealOf, h.session, show (turn g T κ l R).coins = R.coins from rfl]
    cases Y.O.sign 87 once.2 _ _ with
    | none => rfl
    | some σ =>
      simp only [parties_map h.hg (Drawn.parcel _ _ _), parties_map h.hg fun j => link Y.O sid (l + 1) j keys.secrets[j - 1]!, h.parcel r,
        Nat.add_sub_cancel, r.points h.ok h.hg l, h.sizes.locksAt, h.sizes.views, r.coefs h.ok h.hg, e1, e2, trueDealt, dealtWith, sends, h.session,
        Option.elim_some, pure, Except.pure]
theorem Ready.deal (lasting : Bytes) : x.deal (dealer T a κ l g R x req) g req (.ofFn R.seed) lasting = oneTime Y.O x.once >>= fun once =>
    (sealOf g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) once).elim (.error .Signature) fun σ =>
      .ok (trueDealt T a κ l g R x sh sid P keys, sends T a κ l g R sh sid keys once σ) := by
  obtain ⟨d, e, r, e1, e2⟩ := h.draws (T := T) (κ := κ) lasting
  rw [Joined.deal, e]; exact h.seals r e1 e2
theorem Ready.deals_refused {e} (ho : oneTime Y.O x.once = .error e) :
    deals g κ l (turn g T κ l R) t x req = pure (plainly (.gone, some (.error e)) t) := by
  simp only [deals, h.admit, show (turn g T κ l R).coins = R.coins from rfl, h.keys, ho, bind, Except.bind]
/-- The reduction deals in the model and sends the same bytes. -/
theorem Ready.deals_run (hl : l ∉ Y.C) (hd : ¬ m.dealt κ l) (hg : (m.proc κ l).got l = none) {once} (ho : oneTime Y.O x.once = .ok once) :
    below T a k (deals g κ l (turn g T κ l R) t x req) m = PMF.pure ((sealOf g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) once).elim
      (plainly (.gone, some (.error .Signature)) t) (fun σ => let y := sends T a κ l g R sh sid keys once σ
        (.dealt (zeroDealt T a κ l g R x sh sid P keys), some (.ok (y.front :: y.back :: y.parcels, none)),
          some (outOf T a.2 κ l, fun j => if j ∈ Y.C then (secretsOf g x req R j, streamsOf g T κ l R j) else ([], [])), DealOut.got (outOf T a.2 κ l),
          { t with out := update t.out κ (update (t.out κ) l (some (outOf T a.2 κ l))) })), dealtModel T a κ l m) := by
  have more : (fun j : Party Y => if j ∉ Y.C then (([], []) : Bytes × Vals) else (keys.secrets[j.val]!,
      if g.Streams (l + 1) (j + 1) then pointsIn (outOf T a.2 κ l) j else .ofFn ((turn g T κ l R).stream j))) =
      fun j => if j ∈ Y.C then (secretsOf g x req R j, streamsOf g T κ l R j) else ([], []) := funext fun j => by
    by_cases c : j ∈ Y.C
    · rw [if_neg (not_not.2 c), if_pos c, h.secret, pointsIn_eq c, streamsOf, show (turn g T κ l R).stream j = R.stream j from if_neg fun k => k.1 c]
    · rw [if_pos c, if_neg c]
  have e : (do let P ← x.admit Y.O g req; pure (P, ← sealAll Y.O g P (req.drop g.s.n) (.ofFn (turn g T κ l R).coins), ← oneTime Y.O x.once) :
      Except Spec.Abort _) = .ok (P, keys, once) := by
    simp only [h.admit, show (turn g T κ l R).coins = R.coins from rfl, h.keys, ho, bind, Except.bind, pure, Except.pure]
  rw [deals, e]
  simp only [below_bind, below_ask T a k κ hl, act_deal T a hd, PMF.pure_bind]
  rw [Take.act_take T a h.ok hl (by simp only [update_self]) (by exact hg), PMF.pure_bind, ← more]
  simp only [h.session, h.sizes.keyLots, h.sizes.low, h.sizes.high, h.sizes.views, Nat.add_sub_cancel, zeroDealt, dealtWith, show g.s.f = Y.s.f by rw [h.hg]]
  split <;> rename_i hσ <;> rw [show sealOf g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) once = _ from hσ] <;> rfl

/-- The lengths of the parts of a front, and each parcel passes at its honest receiver. -/
theorem Ready.passes {once σ} (ho : oneTime Y.O x.once = .ok once) (hσ : sealOf g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) once = some σ) :
    let y := sends T a κ l g R sh sid keys once σ; let o := outOf T a.2 κ l
    y.front.take g.headerLen = headerOf g l (turn g T κ l R) sh sid keys o ∧ y.front.drop (g.headerLen + 7219) = digestsOf o ∧
    y.front.take 64 = digestsDig Y.O (digestsOf o) ∧ g.headerLen ≤ y.front.length ∧
    ∀ j ∉ Y.C, ∀ seed, let e : Link Y := ⟨sid, y.front, y.parcels[j.val]!, keys.secrets[j.val]!, R.grain j, R.leaf j⟩
      e.parcel ≠ [] → Y.O.decaps seed (e.parcel.take 1568) = e.secret →
      receive (tabled a T κ sid [] 0 (.any [streamMark sid e.secret l j (streamsOf g T κ l R j), e.leaves l j, weightMark (T (.weights κ l o.hd))]))
        g sh sid (l + 1) (j + 1) (e.front.take g.headerLen) e.parcel seed =
        .ok ⟨lowTrue T κ j l, highTrue T κ j l, link Y.O sid (l + 1) (j + 1) e.secret, sieve Y.O sid (l + 1) (j + 1) e.secret⟩ := by
  intro y o
  have hs : g.s.Ok := h.hg ▸ h.ok.size
  have L := h.ok.lengths
  have hn : g.s.n = Y.s.n := by rw [h.hg]
  have hl : (headerOf g l (turn g T κ l R) sh sid keys o).length = g.headerLen := by
    have c : ∀ (base : Vals) (n : ℕ) (f : Fq → List Vals) (u : Fq → Vals), (base.flatMap fun z => blend (f z) (u z) 0 n).length = n * base.length :=
      fun base n f u => (Refine.RangeKeys.Bridge.flatMap_cut base _ fun _ => blend_length ..).1
    simp only [headerOf, List.length_append, digestsDig, backDig, Sharing.bytesG_length, pack_length, atBases, c, (lowBase_facts hs _).2, (highBase_facts hs _).2]
    rw [flatten_length (m := 64) _ fun j => by split <;> simp only [zeros, List.length_replicate, parcelDig, Sharing.bytesG_length],
      flatten_length (m := 48) _ fun j => by unfold rootFrom; dsimp only; split <;> simp only [zeros, List.length_replicate, root, Sharing.bytesG_length], ← hn]
    rfl
  have o1 : (once.1 ++ σ).length = 7219 := by
    unfold oneTime at ho
    split at ho <;> cases ho
    rw [List.length_append, (L.once _ _ ‹_›).1, L.full _ _ _ (L.once _ _ ‹_›).2 _ hσ]
  have fr : y.front = headerOf g l (turn g T κ l R) sh sid keys o ++ ((once.1 ++ σ) ++ digestsOf o) := by simp only [y, o, sends, List.append_assoc]
  refine ⟨by rw [fr, List.take_left' hl], by rw [fr, ← List.drop_drop, List.drop_left' hl, List.drop_left' o1], ?_,
    by rw [fr, List.length_append, hl]; omega, fun j hj seed => ?_⟩
  · simp only [fr, headerOf, List.append_assoc]; exact List.take_left' (Sharing.bytesG_length ..)
  intro e ne dec
  obtain ⟨d, dr, r, e1, e2⟩ := h.draws (T := T) (κ := κ) []
  have sl := h.seals r e1 e2
  simp only [ho, hσ, bind, Except.bind, Option.elim_some] at sl
  have drew : Drew (dealer T a κ l g R x req) g ⟨x, P, keys, (List.ofFn R.coins).drop (32 * g.s.n), d⟩ :=
    ⟨hs, by rw [h.session]; exact party_mem h.hg l, by rw [h.session]; exact h.fits, _, _, _, dr⟩
  have pc : e.parcel = sentOf g l (turn g T κ l R) keys o j := ofFn_get _ j
  have ct : keys.ciphertexts[j.val]! ≠ [] ∧ ∃ z, e.parcel = keys.ciphertexts[j.val]! ++ z := by
    rw [pc, sentOf] at ne ⊢
    by_cases c : keys.ciphertexts[j.val]! = [] ∨ j = l
    · exact absurd (if_pos c) ne
    · rw [if_neg c]
      refine ⟨fun b => c (.inl b), ?_⟩
      split
      · exact ⟨[], (List.append_nil _).symm⟩
      · exact ⟨_, rfl⟩
  have mem : j.val + 1 ∈ P := by
    have hK := h.keys
    unfold sealAll at hK
    dsimp only at hK
    split_ifs at hK
    by_contra c
    exact ct.1 (by rw [← Except.ok.inj hK]; simp only [parties_map h.hg, ofFn_get, if_neg c])
  obtain ⟨-, -, _, _, z, hz, cz⟩ := (drew_facts drew).2 _ mem
  obtain ⟨u, hu⟩ := ct.2
  have tk : e.parcel.take 1568 = keys.ciphertexts[j.val]! := by
    rw [hu]; exact List.take_left' (by rw [show keys.ciphertexts[j.val]! = _ from cz]; exact (L.encaps _ _ z hz).1)
  have rc := (Prepare.passes (dealer T a κ l g R x req) g _ _ _ _ seed ⟨L.1, L.2, L.3, L.4, L.5, L.6, L.7, L.8⟩ drew sl mem (by rw [tk] at dec; exact dec)).2.2.2
  have p := plain (T := T) (a := a) (κ := κ) (l := l) (g := g) (R := R) (x := x) (req := req)
  have ot := only_taker e l j (streamsOf g T κ l R j) (T (.weights κ l o.hd))
  have p' := tabled_fixed (a := a) (T := T) (κ := κ) (sid := sid) (own := []) (pd := 0) ot.mono
  have s1 := stream_read (tabled_hit (a := a) (T := T) (κ := κ) (sid := sid) (own := []) (pd := 0) ot.mono (taker_stream e l j _ _))
    (streamsOf_length h.ok h.hg l R j)
  have w1 := fun front => (scores_read (sid := sid) (i := l + 1) (front := front) h.ok h.hg h.sizes
    (tabled_hit (a := a) (T := T) (κ := κ) (sid := sid) (own := []) (pd := 0) ot.mono (taker_weights e l j _ _ _))).1
  have w2 := fun front => (scores_read (sid := sid) (i := l + 1) (front := front) h.ok h.hg h.sizes
    (tabled_hit (a := a) (T := T) (κ := κ) (sid := x.session.sid) (own := []) (pd := 0) fair (dealer_weights (g := g) (T := T) (a := a) (κ := κ) l R x req _))).1
  have l1 := fun high => (leaves_read (g := g) (sh := sh) h.ok κ h.sizes.lots e l j h.sid
    (leaves_tabled (a := a) (T := T) (κ := κ) (sid := sid) (own := []) (pd := 0) ot.mono (taker_leaves e l j _ _)) high).1
  simp only [h.session, Nat.add_sub_cancel, r.points h.ok h.hg j, p.link, p.sieve] at rc
  refine Eq.trans ?_ rc
  simp only [receive, p.rest.decaps, p'.rest.decaps, p.link, p'.link, p.sieve, p'.sieve, p.root, p'.root, show Y.O.decaps seed (List.take 1568 y.parcels[j.val]!) = keys.secrets[j.val]! from dec,
    h.sizes.low, h.sizes.high, h.streams, h.hidden hj, w2, e, y] at s1 w1 l1 ⊢
  simp only [s1, w1, l1, o]
  rfl

end Refine.Freshet.Whole.Deal
