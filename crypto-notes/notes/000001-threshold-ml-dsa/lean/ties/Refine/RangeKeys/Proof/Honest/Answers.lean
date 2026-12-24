import Refine.RangeKeys.Proof.Honest.Plan
import Refine.RangeKeys.Proof.Game.Run
import Refine.RangeKeys.Proof.Game.Oracles
/-! # The three rounds of signing among honest parties -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Code Classical
open Refine.Nilas (padBytes)
variable {R : Run}

theorem padFrom_pad {b : ℕ} (p : Pad b) : padFrom b (padBytes p) = p := funext fun i => by
  rw [padFrom, padBytes, field_bitPack _ (fun _ => ZMod.val_lt _) ⟨192 * b, by ring⟩, ZMod.natCast_zmod_val]
theorem padBytes_length {b : ℕ} (p : Pad b) : (padBytes p).length = 192 * b := by
  rw [padBytes, bitPack, List.length_ofFn]; omega
theorem sum_range_list {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp
theorem index_le {v : ℕ} (h : v < 2 ^ 32) (x : Bytes) : Spec.index (le 4 v ++ x) = .ok v := by
  rw [Spec.index, if_neg (by rw [List.length_append, le_length]; omega), List.take_left' (le_length 4 v), number_le,
    Nat.mod_eq_of_lt (by omega)]
theorem form_nonce {O : Oracles} {g : Group} {sh : Shape} {sid : Bytes} {i a : ℕ} (σ : Vals) (h : sh.keyLots ≤ a) :
    let t := form O g sh sid i a σ; let y := commitNonce O g.b sid i a (seedBytes t.op)
    t.cm = y.1 ∧ t.body = padBytes (y.2 + ShortLived.enc g.b (image g.a.2 t.x)) := by
  simp only [form, if_neg (not_lt.2 h), and_self]
theorem on_session (l : ℕ) : (R.session l).on R.g = .ok () := if_pos rfl

/-- The openings of the nonce's lots give their digests, and the sum of the rounded images. -/
theorem opened_at (C : R.Checks) (L : R.Lays) (S : R.Gathers) :
    R.layout.opened R.O R.sid R.v (R.ops R.places) (R.counted.nonceSum R.g R.layout R.v) =
      (R.places.flatMap fun e => (R.lot e.1 e.2).cm, R.w) := by
  have pl : ∀ j < R.g.f + 1, R.places[j]! = R.layout.place R.v j := fun j hj => range_map_get _ hj
  have mem : ∀ j ∈ List.range (R.g.f + 1), R.layout.place R.v j ∈ R.places := fun j hj => List.mem_map_of_mem hj
  have each : ∀ j ∈ List.range (R.g.f + 1), let e := R.layout.place R.v j
      let y := commitNonce R.O R.g.b R.sid e.1 e.2 (cut (R.ops R.places) (51 * j) 51)
      (R.lot e.1 e.2).cm = y.1 ∧ padFrom R.g.b (R.counted.body R.g e.1 e.2) =
        y.2 + ShortLived.enc R.g.b (image R.g.a.2 (R.lot e.1 e.2).x) := fun j hj => by
    intro e y
    have hj' := List.mem_range.1 hj
    obtain ⟨a, b⟩ := L.nonce.1.2 e (mem j hj)
    have := form_nonce (O := R.O) (g := R.g) (sid := R.sid) (i := e.1) (cut (R.fresh e.1) (17 * e.2) 17) (L.nonce.2 e (mem j hj))
    have op := (S.ops _ L.nonce.1).2.2 j hj'
    rw [pl j hj'] at op
    simp only [y, op]
    exact ⟨this.1, by rw [(C.parts _ a _ b).2]; exact (congrArg _ this.2).trans (padFrom_pad _)⟩
  rw [Layout.opened, L.nonces.2.1]
  refine Prod.ext ?_ ?_
  · show _ = (List.map _ _).flatMap _
    rw [List.flatMap_map]
    exact List.flatMap_congr fun j hj => (each j hj).1.symm
  · show (List.map _ (List.map _ _)).sum - _ = (List.map _ (List.map _ _)).sum
    rw [List.map_map, List.map_map, sub_eq_iff_eq_add', sum_range_list, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun j hj => (each j hj).2)

theorem nonce_at (h : R.Fair) (L : R.Lays) (l : ℕ) : R.v < (R.nonces l).length ∧ (R.nonces l)[R.v]! =
    ⟨.Fresh, R.share R.places l, R.opening R.places l, dig R.O "range-keys/group" ((R.held l).gather R.places).2.2,
      cut R.marks (32 * R.v) 32, zeros 64, zeros 64, []⟩ := by
  have hv : R.v < R.layout.nonces := L.nonces.1 ▸ h.index
  exact ⟨by rwa [Run.nonces, List.length_map, List.length_range], range_map_get _ hv⟩
theorem signing_at (h : R.Fair) (L : R.Lays) (st) (l : ℕ) : R.v < (R.signing st l).nonces.length ∧ (R.signing st l).nonces[R.v]! =
    ⟨st, R.share R.places l, R.opening R.places l, dig R.O "range-keys/group" ((R.held l).gather R.places).2.2,
      cut R.marks (32 * R.v) 32, R.requestDig, R.mu, R.request.drop 4⟩ := by
  obtain ⟨a, b⟩ := nonce_at h L l
  refine ⟨by rwa [Run.signing, Signer.put, List.length_set], ?_⟩
  rw [Run.signing, put_get (R.signer l) a, if_pos rfl, b]
theorem request_drop : R.request.drop 4 = padBytes (R.counted.nonceSum R.g R.layout R.v) := List.drop_left' (le_length 4 _)

theorem echo_at {O : Oracles} {g : Group} {req ctx M : Bytes} {v : ℕ} {x : Signer} (on : x.session.on g = .ok ())
    (ix : Spec.index req = .ok v) (len : req.length = 4 + 192 * g.b) (hv : v < x.nonces.length)
    (mark : short O "range-keys/mark" (req.drop 4) = x.nonces[v]!.mark) (hc : ctx.length ≤ 255) (st : x.nonces[v]!.stage = .Fresh) :
    let mu := take 64 (O.h (x.tr ++ Nilas.formatted ctx M)); let d := dig O "range-keys/request" (x.plan ++ mu ++ req)
    echo O g req v ctx M x =
      (.ok (x.session.links.echo O d), x.put v { x.nonces[v]! with stage := .Echoed, request := d, mu, sum := req.drop 4 }) := by
  simp only [echo, on, ix, Bind.bind, Except.bind, len, mark, ne_eq, not_true_eq_false, false_or, if_false, if_neg (not_le.2 hv),
    if_neg (not_lt.2 hc), pure, Except.pure, st, if_true]
theorem unknown_put (x : Signer) {v : ℕ} (hv : v < x.nonces.length) (e : Nonce) : (x.put v e).unknown v = x.unknown v :=
  congrArg Finset.card (Finset.filter_congr fun u hu => by rw [put_get x hv, if_neg (Finset.mem_range.1 hu).ne])
theorem unknown_le (x : Signer) (v : ℕ) : x.unknown v ≤ v := (Finset.card_filter_le ..).trans (Finset.card_range v).le
theorem answer_at {O : Oracles} {g : Group} {ops : Bytes} {v : ℕ} {x : Signer} (on : x.session.on g = .ok ()) (h32 : v < 2 ^ 32)
    (len : ops.length = 51 * (g.f + 1)) (hv : v < x.nonces.length) (st : x.nonces[v]!.stage = .Held) (fit : SeedsFit ops)
    (room : ∀ j, x.ledger j + 2402 * 2 ^ 32 * (x.unknown v + 1) ≤ g.row.budget.val * 2 ^ 32) {ds w}
    (op : x.layout.opened O x.session.sid v ops (padFrom g.b x.nonces[v]!.sum) = (ds, w))
    (grp : dig O "range-keys/group" ds = x.nonces[v]!.digests) :
    (answer O g (le 4 v ++ 1 :: ops) x).1 =
      .ok (pack (List.ofFn (vec5 x.nonces[v]!.share + scale (challenge O g x.nonces[v]!.mu w).2 x.share))) := by
  have b4 : (le 4 v ++ 1 :: ops)[4]! = 1 := by rw [append_get!, le_length, if_neg (by omega)]; rfl
  have l : (le 4 v ++ 1 :: ops).length = 5 + 51 * (g.f + 1) := by
    rw [List.length_append, le_length, List.length_cons, len]; omega
  have c : cut (le 4 v ++ 1 :: ops) 5 (5 + 51 * (g.f + 1) - 5) = ops := by
    have := cut_append (le 4 v ++ [1]) ops [] (m := 5) (by rw [List.length_append, le_length]; rfl) len
    rwa [List.append_nil, List.append_assoc, ← Nat.add_sub_cancel_left 5 (51 * (g.f + 1))] at this
  have hd : ∀ tags, hold O g v tags x = (.ok (), x) := fun tags => by simp only [hold, Signer.stage, if_pos hv, st]
  obtain ⟨k, hk⟩ : ∃ k, k = (challenge O g x.nonces[v]!.mu w).2 := ⟨_, rfl⟩
  have ch : ∀ j, ShortLived.charge k j ≤ 2402 * 2 ^ 32 := fun j => by
    rw [hk]; simp only [challenge]
    generalize O.h _ = o
    exact ShortLived.charge_le (ShortLived.light_ball o) j
  obtain ⟨z, e, e₁, e₂, un⟩ : ∃ z, charge O g v ops x = (.ok (), z) ∧ z.ledger = x.ledger + ShortLived.charge k ∧
      z.nonces[v]!.share = List.ofFn (vec5 x.nonces[v]!.share + scale k x.share) ∧ z.unknown v = x.unknown v := by
    unfold charge
    simp only [op, ← hk]
    rw [if_neg (not_not.2 ⟨fit, grp⟩), if_neg (not_not.2 fun j => by
      have := ch j; have := room j; rw [Nat.mul_add] at this; omega)]
    refine ⟨_, rfl, rfl, ?_, unknown_put x hv _⟩
    simp only [put_get x hv, if_true]
  have top : Finset.univ.sup z.ledger ≤ g.row.budget.val * 2 ^ 32 - 2402 * 2 ^ 32 * x.unknown v := Finset.sup_le fun j _ => by
    have := ch j; have := room j
    rw [Nat.mul_add] at this
    rw [e₁, Pi.add_apply]; omega
  have fits : ¬ (g.row.budget.val * 2 ^ 32 - Finset.univ.sup z.ledger) / 2 ^ 32 < 2402 * z.unknown v := by
    have := room 0
    rw [un]
    generalize Finset.univ.sup z.ledger = t at *
    generalize x.unknown v = n at *
    generalize g.row.budget.val = B at *
    omega
  rw [answer_eq, on, index_le h32]
  simp only [b4, hd, c]
  rw [if_neg (not_or.2 ⟨fun n => n.1 l, by decide⟩), if_pos st, e, ← hk]
  dsimp only
  rw [if_neg (not_not.2 rfl), if_neg fits, e₂]

theorem open_at {O : Oracles} {g : Group} {x : Key} {t : Attempt g.b} (hp : t.plan = x.plan) (hv : t.index < x.layout.nonces)
    {rs seed ops w nm} (o : x.counted.openings O g (x.layout.lots g t.index) rs seed = (.ok ops, nm))
    (e : (x.layout.opened O x.counted.opened.sid t.index ops t.sum).2 = w) : let r : ℤ := g.row.radius.val
    x.open O g t rs seed = (.ok ops, { t with named := nm, found := some ⟨(ShortLived.pick r g.a.2 (ShortLived.dec w)).val,
      ShortLived.steered r g.a.2 (ShortLived.dec w), (challenge O g t.mu w).1, (challenge O g t.mu w).2⟩ }) := by
  unfold Key.open
  simp only [if_neg (not_or.2 ⟨not_not.2 hp, not_le.2 hv⟩), o, e]
theorem low_response {f : ℕ} {a b : ℕ → Vals} (ha : Curve f 1280 a) (hb : Curve f 1280 b) (c : Fin 256 → ℤ) :
    Curve f 1280 fun l => List.ofFn (vec5 (a l) + scale c (vec5 (b l))) :=
  .of_lt (fun _ => List.length_ofFn) fun k hk => by
    simp only [fun v : Vec 5 Fq => ofFn_get v ⟨k, hk⟩, Pi.add_apply, vec5, scale, ringMul]
    exact (ha.2 k).add (Low.sum _ fun e _ => (hb.2 _).mul_left _)

theorem answers (h : R.Deals) (G : R.Greets) (_I : R.Invites) (C : R.Checks) (L : R.Lays) (S : R.Gathers) : R.Answers := by
  have hf := h.toFair
  have hv : R.v < R.layout.nonces := L.nonces.1 ▸ hf.index
  have op := opened_at C L S
  refine ⟨?_, fun l _ => ?_, fun l hl => ?_, fun seed => ?_, fun room l _ => ?_, fun l => by rw [(signing_at hf L _ l).2],
    low_response (S.share _ L.nonce.1).1 (S.share _ L.key.1).1 _, ?_⟩
  · exact if_neg (not_or.2 ⟨not_lt.2 hf.ctx, not_le.2 hv⟩)
  · obtain ⟨a, b⟩ := nonce_at hf L l
    exact echo_at (x := R.signer l) (on_session l) (index_le L.nonces.2.2 _)
      (by rw [Run.request, List.length_append, le_length, padBytes_length]) a
      (by rw [request_drop, ← L.mark]; exact (congrArg Nonce.mark b).symm) hf.ctx (congrArg Nonce.stage b)
  · obtain ⟨a, b⟩ := signing_at hf L .Echoed l
    have hd : hold R.O R.g R.v (R.tags R.requestDig l) (R.signing .Echoed l) = (.ok (), R.signing .Held l) := by
      simp only [hold, Signer.stage, if_pos a, b, show (R.signing .Echoed l).session.links = R.links l from rfl, G.hold _ l hl]
      simp only [Run.signing, Signer.put, List.set_set, (nonce_at hf L l).2]
    rw [open_eq, show (R.signing .Echoed l).session = R.session l from rfl, on_session, index_le L.nonces.2.2]
    simp only [List.drop_left' (le_length 4 R.v), hd, (signing_at hf L .Held l).2]
  · exact open_at (x := R.key) (t := R.attempt) rfl hv (S.openings _ seed L.nonce.1) (congrArg Prod.snd op)
  · obtain ⟨a, b⟩ := signing_at hf L .Held l
    obtain ⟨o1, o2, -⟩ := S.ops _ L.nonce.1
    have := answer_at (O := R.O) (g := R.g) (x := R.signing .Held l) (w := R.w) (ds := R.places.flatMap fun e => (R.lot e.1 e.2).cm)
      (on_session l) L.nonces.2.2 o1 a (by rw [b]) o2 (fun j => by
        have := unknown_le (R.signing .Held l) R.v
        rw [show (R.signing .Held l).ledger j = 0 from rfl]; omega)
      (by rw [b]; dsimp only; rw [request_drop, padFrom_pad]; exact op) (by rw [b, S.digests _ L.nonce.1])
    rw [this, congrArg Nonce.share b, congrArg Nonce.mu b, Run.response, Run.c,
      show (R.signing .Held l).share = vec5 (R.share R.keyPlaces l) from rfl]
  · rw [Run.response, (S.share _ L.nonce.1).2, (S.share _ L.key.1).2, vec5_ofFn, vec5_ofFn, modq_add, modq_scale]
    rfl

end Refine.RangeKeys.Honest
