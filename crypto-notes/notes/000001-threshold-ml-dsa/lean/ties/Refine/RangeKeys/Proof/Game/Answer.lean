import Refine.RangeKeys.Proof.Game.Signing
/-! # The last round of signing plays the game -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {O : Oracles} {s : State F.G} {π : GamePlan F}

theorem opsOf_cut {n : ℕ} (x : Bytes) (a : ℕ) : (opsOf (cut x a (51 * n)) : Fin n → Op) = opsOf (x.drop a) := by
  funext j k
  have := j.isLt; have := k.isLt
  simp only [opsOf, cut, List.drop_take, List.take_take, List.drop_drop]
  rw [min_eq_left (by omega)]
theorem opened_fst (y : Layout) {b : ℕ} (sid : Bytes) (v : ℕ) (ops : Bytes) (u u' : Pad b) :
    (y.opened O sid v ops u).1 = (y.opened O sid v ops u').1 := rfl
/-- The challenge at any name of the number of bits. -/
theorem challenge_at {g : Group} {b : ℕ} (h : b = g.b) (y : Layout) (sid : Bytes) (v : ℕ) (ops e mu : Bytes) :
    (y.opened O sid v ops (padFrom g.b e)).1 = (y.opened O sid v ops (padFrom b e)).1 ∧
    (challenge O g mu (y.opened O sid v ops (padFrom g.b e)).2).2 = sampleInBall (O.h (take 48 (O.h (mu ++ w1Encode
      (ShortLived.steered g.row.radius.val g.a.2 (ShortLived.dec (y.opened O sid v ops (padFrom b e)).2)))))) := by
  subst h; exact ⟨rfl, by simp only [challenge]⟩
/-- The commitments that the code opens are the game's. -/
theorem opened_eq {sid : Bytes} (hO : Reads W κ O sid) (hd : π.deal.Ok) {y : Layout} {v : ℕ} (hw : y.width = F.G.D)
    (hp : ∀ j : Fin F.G.D, y.place v j.val = ((π.place (some v) j).1.val + 1, (π.place (some v) j).2.val)) {ops : Bytes}
    (fit : SeedsFit ops) (hl : ops.length = 51 * F.G.D) (u : Pad F.G.b) :
    let c j : Dig × Cover F.G := W.T (.g (κ, π.place (some v) j) (opsOf ops j))
    y.opened O sid v ops u = (joinDigs fun j => (c j).1, u - ∑ j, (c j).2.2) := by
  intro c
  have e : ∀ j : Fin F.G.D, commitNonce O F.G.b sid (y.place v j.val).1 (y.place v j.val).2 (cut ops (51 * j.val) 51) =
      (List.ofFn (c j).1, (c j).2.2) := fun j => by
    have := j.isLt
    rw [hp, ← opBytes_opsOf fit j (by omega)]
    exact hO.nonce _ _ _ ((hd.2 _).2.1 _)
  simp only [Layout.opened, hw, flatMap_range, Finset.sum_range, e, joinDigs]
theorem load_split (p : _root_.RangeKeys.Process F.G) {v : ℕ} (hv : v ≤ F.G.L) (j : Fin 128) : p.load v j =
    p.load 0 j + ShortLived.worst * ((Finset.range v).filter fun u => p.known u = none).card := by
  have : ∀ u, (p.known u).elim (if u < v then ShortLived.worst else 0) (ShortLived.charge · j) =
      (p.known u).elim (if u < 0 then ShortLived.worst else 0) (ShortLived.charge · j) +
        if u < v ∧ p.known u = none then ShortLived.worst else 0 := fun u => by cases p.known u <;> simp
  simp only [_root_.RangeKeys.Process.load, this, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    mul_comm]
  congr 3
  ext u; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
theorem load_known (p : _root_.RangeKeys.Process F.G) {v : ℕ} (hv : v < F.G.L) (h : p.known v = none) (c : Fin 256 → ℤ) :
    _root_.RangeKeys.Process.load { p with known := update p.known v (some c) } 0 = p.load 0 + ShortLived.charge c := by
  funext j
  simp only [_root_.RangeKeys.Process.load, Pi.add_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hv), ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hv), update_self, h,
    Finset.sum_congr rfl fun u hu => by rw [update_of_ne (Finset.ne_of_mem_erase hu)]]
  simp [add_comm]

/-- A charge in the code is a charge in the game. -/
theorem charge_step (hF : F.Ok) {x : Signer} (h : Signs W κ l s π x) (hO : Reads W κ O x.session.sid) {v : ℕ} (hs : v < π.size)
    (st : x.nonces[v]!.stage = .Held) {ops : Bytes} (hl : ops.length = 51 * F.G.D)
    (apart : let ds := (x.layout.opened O x.session.sid v ops (0 : Pad F.g.b)).1
      dig F.O "range-keys/group" ds = dig F.O "range-keys/group" (digsAt π (some v)) → ds = digsAt π (some v)) :
    (∃ k, charge O F.g v ops x = (.error k, x)) ∨ ∃ y s₁ c, charge O F.g v ops x = (.ok (), y) ∧
      _root_.RangeKeys.Next F.g.a s.1 κ l s₁ ∧ Signs W κ l (s₁, s.2) π y ∧ y.nonces[v]!.stage = .Charged ∧
      (s₁.proc κ l).req = (s.1.proc κ l).req ∧ (s₁.proc κ l).known = update (s.1.proc κ l).known v (some c) ∧
      c = (challenge O F.g x.nonces[v]!.mu (x.layout.opened O x.session.sid v ops (padFrom F.g.b x.nonces[v]!.sum)).2).2 ∧
      eval (needs W) (act s.1 κ l F.g.a (.answer v (opsOf ops))) = eval (needs W) (_root_.RangeKeys.respond s₁ κ l π v c) := by
  unfold charge
  dsimp only
  split
  · exact .inl ⟨_, rfl⟩
  split
  · exact .inl ⟨_, rfl⟩
  rename_i c1 c2
  rw [not_not] at c1 c2
  have n := h.2.2.2.2.2.2.2.1
  have e := (n.2.2.2.2 v hs).1
  have e2 := e.2
  rw [if_neg (by rw [st]; exact nofun), if_neg (by rw [st]; exact nofun)] at e2
  obtain ⟨k0, sh, op, r, hr, mu, sum, hold⟩ := e2
  have hold := hold st
  have at' := challenge_at (O := O) hF.2.2.2.2.2.2.2.2.2.1 x.layout x.session.sid v ops x.nonces[v]!.sum x.nonces[v]!.mu
  have eq := opened_eq hO h.2.2.1 n.2.1 (n.2.2.2.2 v hs).2 c1.1 hl (padFrom F.G.b x.nonces[v]!.sum)
  have ds : (joinDigs fun j => (W.T (.g (κ, π.place (some v) j) (opsOf ops j)) : Dig × Cover F.G).1) = digsAt π (some v) := by
    have := apart (by rw [opened_fst _ _ _ _ _ (padFrom F.g.b x.nonces[v]!.sum), ← e.1, ← c1.2, dig, dig, hO.group])
    rw [opened_fst _ _ _ _ _ (padFrom F.g.b x.nonces[v]!.sum), at'.1, eq] at this
    exact this
  set c := (challenge O F.g x.nonces[v]!.mu (x.layout.opened O x.session.sid v ops (padFrom F.g.b x.nonces[v]!.sum)).2).2
  let p := s.1.proc κ l
  let s₁ := s.1.put κ l { p with known := update p.known v (some c) }
  have hp : s₁.proc κ l = { p with known := update p.known v (some c) } := _root_.RangeKeys.put_same ..
  have nx : _root_.RangeKeys.Next F.g.a s.1 κ l s₁ := .known π v r c hold k0
  have load : x.ledger + ShortLived.charge c = (s₁.proc κ l).load 0 := by
    rw [hp, load_known p (hs.trans_le (min_le_left ..)) k0, h.2.2.2.2.2.2.2.2.1]
  have bound : ∀ j, (x.ledger + ShortLived.charge c) j ≤ F.G.B * 2 ^ 32 := fun j => hF.2.2.2.2.2.1 ▸ c2 j
  refine .inr ⟨_, s₁, c, rfl, nx, h.put (e := { x.nonces[v]! with
      stage := .Charged, share := List.ofFn (vec5 x.nonces[v]!.share + scale c x.share), sum := [] }) (.of_next nx) hs ⟨e.1, ?_⟩ (by rw [hp])
    (fun u hu => by rw [hp]; exact ⟨rfl, update_of_ne hu ..⟩) load bound, ?_, by rw [hp], by rw [hp], rfl, ?_⟩
  · rw [if_pos rfl]
    refine ⟨r, c, nx.le.holdsRequest hold, mu, by rw [hp]; exact update_self .., .inl (Prod.ext ?_ op)⟩
    have : vec5 x.nonces[v]!.share = sumAt W κ l π (some v) := funext fun i => by rw [sh]; exact ofFn_get _ i
    dsimp only
    rw [this, h.2.2.2.2.2.2.1]
  · show (x.put v _).nonces[v]!.stage = _
    rw [put_get x (n.2.2.1 ▸ hs), if_pos rfl]
  · have hc : c = sampleInBall (W.T (.h (take 48 (W.T (.h (r.mu ++ w1Encode (ShortLived.steered F.G.R F.g.a.2 (ShortLived.dec
        (r.sum - (∑ j, (W.T (.g (κ, π.place (some v) j) (opsOf ops j)) : Dig × Cover F.G).2).2))))))))) := by
      rw [at'.2, eq, hO.h, hO.h, mu, sum, hF.2.2.2.2.2.2.2.2.2.2.1, Prod.snd_sum]
    simp only [act, hold.1, hold.2.1, if_pos hold, k0, Option.elim_none, eval_bind, eval_pads, Option.bind_some,
      if_pos fun j => congrFun (joinDigs_inj ds) j, Option.elim_some, challengeOf, _root_.RangeKeys.needHash, eval_call, eval_pure]
    have e : ({ got := p.got, deal := p.deal, plan := some π, t := p.t, req := p.req, known := update p.known v (some c) } :
      _root_.RangeKeys.Process F.G) = s₁.proc κ l := by rw [hp, show p.plan = some π from hold.1]
    generalize hz : sampleInBall _ = z
    obtain rfl : z = c := hz.symm.trans hc.symm
    simp only [p] at e
    rw [e, if_pos fun j => load ▸ bound j, hp]

/-- The test of the budget in the code is that of the game. -/
theorem budget_iff (hF : F.Ok) {x : Signer} (h : Signs W κ l s π x) {v : ℕ} (hs : v < π.size) :
    (∀ j, (s.1.proc κ l).load v j ≤ F.G.B * 2 ^ 32) ↔
      ¬ (F.g.row.budget.val * 2 ^ 32 - Finset.univ.sup x.ledger) / 2 ^ 32 < 2402 * x.unknown v := by
  have n := h.2.2.2.2.2.2.2.1
  have un : x.unknown v = ((Finset.range v).filter fun u => (s.1.proc κ l).known u = none).card := by
    refine congrArg Finset.card (Finset.filter_congr fun u hu => ?_)
    have e := (n.2.2.2.2 u ((Finset.mem_range.1 hu).trans hs)).1.2
    split at e
    · rename_i c; obtain ⟨_, _, -, -, k, -⟩ := e; simp only [c, k]; simp
    · rename_i c; simp only [ne_eq, c, e.1]; simp
  have top : Finset.univ.sup x.ledger ≤ F.G.B * 2 ^ 32 := Finset.sup_le fun j _ => h.2.2.2.2.2.2.2.2.2 j
  simp only [load_split _ (hs.le.trans (min_le_left ..)), ← h.2.2.2.2.2.2.2.2.1, ← un, ← hF.2.2.2.2.2.1, not_lt,
    Nat.le_div_iff_mul_le (by norm_num : 0 < 2 ^ 32), show ShortLived.worst = 2402 * 2 ^ 32 from rfl]
  constructor
  · intro k
    obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty x.ledger
    have := k j
    rw [e]; nlinarith [Nat.sub_add_cancel (e ▸ top)]
  · intro k j
    have := Finset.le_sup (f := x.ledger) (Finset.mem_univ j)
    nlinarith [Nat.sub_add_cancel top]

theorem answer_eq (g : Group) (req : Bytes) (x : Signer) : answer O g req x =
    match x.session.on g, index req with
    | .error k, _ | .ok _, .error k => (.error k, x)
    | .ok _, .ok v => let e := 5 + 51 * (g.f + 1)
      if (req.length ≠ e ∧ req.length ≠ e + 32 * g.n) ∨ 1 < req[4]!.val then (.error .Malformed, x) else
      match hold O g v (req.drop e) x with
      | (.error k, y) => (.error k, y)
      | (.ok _, y) => match (if y.nonces[v]!.stage = .Held then charge O g v (cut req 5 (e - 5)) y else (.ok (), y)) with
        | (.error k, z) => (.error k, z)
        | (.ok _, z) => (if req[4]! ≠ 1 then .ok []
          else if (g.row.budget.val * 2 ^ 32 - Finset.univ.sup z.ledger) / 2 ^ 32 < 2402 * z.unknown v then .error .Budget
          else .ok (pack z.nonces[v]!.share), z) := by
  have bind_eq : ∀ {α β : Type} (p : Step α) (k : α → Step β) (x : Signer), (p >>= k) x =
      match p x with | (.error e, y) => (.error e, y) | (.ok a, y) => k a y := fun p k x => by
    show StateT.bind p (ExceptT.bindCont k) x = _
    unfold StateT.bind
    rcases p x with ⟨_ | _, y⟩ <;> rfl
  have get_eq : ∀ x : Signer, (get : Step Signer) x = (.ok x, x) := fun _ => rfl
  cases e1 : x.session.on g <;> cases e2 : index req <;> simp only [answer, bind_eq, get_eq, need, e1, e2]
  rename_i v
  by_cases c : (req.length ≠ 5 + 51 * (g.f + 1) ∧ req.length ≠ 5 + 51 * (g.f + 1) + 32 * g.n) ∨ 1 < req[4]!.val
  · simp only [if_pos c]
  · simp only [if_neg c]
    rcases hold O g _ _ x with ⟨_ | _, y⟩
    · rfl
    · by_cases k : y.nonces[v]!.stage = .Held
      · simp only [if_pos k, bind_eq, get_eq, need]
        rcases charge O g _ _ y with ⟨_ | _, z⟩ <;> rfl
      · simp only [if_neg k, bind_eq, get_eq, need]

theorem follows_answer (hF : F.Ok) (hl : l ∉ F.G.C) {x : Signer} (h : Plays W κ l s (.signer x))
    (hO : Reads W κ O x.session.sid) (req : Bytes) (fair : Fair W κ l s O (.signer x) (.answer req)) :
    Follows W κ l s O (.signer x) (.answer req) := by
  obtain ⟨π, h⟩ := h
  have hD : F.G.D = F.g.f + 1 := congrArg (· + 1) hF.f
  have quiet : ∀ k y, Signs W κ l s π y → ¬ Charges (number (req.take 4)) (.signer x) (.signer y) →
      answer O F.g req x = (.error k, y) → Follows W κ l s O (.signer x) (.answer req) := fun k y hy c e => by
    simp only [Follows, step, stays, e]; exact ⟨s, .refl s, ⟨π, hy⟩, ⟨rfl, (if_neg c).symm⟩, (if_neg c).mpr rfl⟩
  have still : ¬ Charges (number (req.take 4)) (.signer x) (.signer x) := fun c => c.1 c.2
  have e := answer_eq (O := O) F.g req x
  split at e
  · exact quiet _ x h still e
  · exact quiet _ x h still e
  rename_i v _ e2
  have hv := index_ok e2
  dsimp only at e
  split at e
  · exact quiet _ x h still e
  rename_i len
  rcases hold_step hF hl h hv (hD ▸ fair.1) with ⟨k, e3⟩ | ⟨y, e3, hy, hs, st, ses, lay, -, ch, mu, sum⟩ <;> rw [e3] at e
  · exact quiet _ x h still e
  dsimp only at e
  have e5 : 5 + 51 * (F.g.f + 1) - 5 = 51 * F.G.D := by omega
  -- the state after the charge
  obtain ⟨k, e4⟩ | ⟨z, s₁, c, e4, nx, hz, zs, rq, kn, ev, old, ka⟩ : (∃ k, (if y.nonces[v]!.stage = .Held then
      charge O F.g v (cut req 5 (51 * F.G.D)) y else (.ok (), y)) = (.error k, y) ∧ y.nonces[v]!.stage = .Held) ∨ ∃ z s₁ c,
      (if y.nonces[v]!.stage = .Held then charge O F.g v (cut req 5 (51 * F.G.D)) y else (.ok (), y)) = (.ok (), z) ∧
      _root_.RangeKeys.Next F.g.a s.1 κ l s₁ ∧ Signs W κ l (s₁, s.2) π z ∧ z.nonces[v]!.stage = .Charged ∧
      (s₁.proc κ l).req = (s.1.proc κ l).req ∧ (s₁.proc κ l).known v = some c ∧ eval (needs W) (act s.1 κ l F.g.a
        (.answer v (opsOf (req.drop 5)))) = eval (needs W) (_root_.RangeKeys.respond s₁ κ l π v c) ∧
      (x.nonces[v]!.stage = .Charged → s₁ = s.1) ∧
      (s₁.proc κ l).known = knownAfter O F.g (s.1.proc κ l).known (.signer x) (.answer req) (.signer z) := by
    rcases st with st | st
    · rw [if_pos st]
      rcases charge_step hF hy (ses ▸ hO) hs st (ops := cut req 5 (51 * F.G.D)) (by rw [cut_length]; omega)
        (by rw [ses, lay, hv]; exact fair.2 π h.1.1 (hv ▸ hs)) with ⟨k, a⟩ | ⟨z, s₁, c, a, b, d, f, g, i, i', j⟩
      · exact .inl ⟨k, a, st⟩
      · have nc : x.nonces[v]!.stage ≠ .Charged := fun k => by rw [ch.2 k] at st; cases st
        refine .inr ⟨z, s₁, c, a, b, d, f, g, by rw [i, update_self], opsOf_cut req 5 ▸ j, fun k => absurd k nc, ?_⟩
        simp only [knownAfter, ← hv, ← hD]
        rw [if_pos ⟨nc, f⟩, i, i', mu, sum, ses, lay]
    · rw [if_neg (by rw [st]; exact nofun)]
      have e2 := (hy.2.2.2.2.2.2.2.1.2.2.2.2 v hs).1.2
      rw [if_pos st] at e2
      obtain ⟨r, c, hr, -, kn, -⟩ := e2
      refine .inr ⟨y, s.1, c, rfl, .same, hy, st, rfl, kn, ?_, fun _ => rfl, (if_neg fun k => k.1 (hv ▸ ch.1 st)).symm⟩
      simp only [act, hr.1, hr.2.1, if_pos hr, kn, Option.elim_some]
  · rw [e5, e4.1] at e
    exact quiet k y hy (fun c => by have := c.2; rw [← hv, e4.2] at this; cases this) e
  rw [e5, e4] at e
  dsimp only at e
  have fits := budget_iff hF hz hs
  have out : eval (needs W) (_root_.RangeKeys.respond s₁ κ l π v c) = some (if ∀ j, (s₁.proc κ l).load v j ≤ F.G.B * 2 ^ 32 then
      some (needs W (.response κ π v l c)) else none, s₁) := by
    unfold _root_.RangeKeys.respond; split <;> rfl
  have sv := serves (s := s) hl (ev.trans out)
  simp only [Follows, step, stays, e]
  refine ⟨(s₁, s.2), .of_next nx, ⟨π, hz⟩, ⟨rq, ka⟩, ?_⟩
  split_ifs with c1 c2
  · exact ⟨_, hv ▸ sv, .inl rfl⟩
  · rw [if_neg (fun k => fits.1 k c2)] at sv
    simp only [Silent, ← hv]
    split
    · exact hv ▸ sv
    · rename_i k; rw [old (not_not.1 fun k' => k ⟨k', zs⟩)]
  · rw [if_pos (fits.2 c2)] at sv
    refine ⟨_, hv ▸ sv, ?_⟩
    have e2 := (hz.2.2.2.2.2.2.2.1.2.2.2.2 v hs).1.2
    rw [if_pos zs] at e2
    obtain ⟨r, c', -, -, kn', a | a⟩ := e2
    · refine .inr ⟨π, h.1.1, _, rfl, c, hv ▸ kn, ?_⟩
      obtain rfl : c' = c := Option.some.inj (kn'.symm.trans kn)
      rw [show z.nonces[v]!.share = _ from congrArg Prod.fst a, ← hv]
      have : sumAt W κ l π (some v) + scale c' (sumAt W κ l π none) = needs W (.response κ π v l c') +
          (∑ j, (theirs W κ l π (some v) j).2) + scale c' (∑ j, (theirs W κ l π none j).2) := by
        simp only [sumAt, sharesAt_eq, Prod.snd_add, Finset.sum_add_distrib, scale_add, needs, _root_.RangeKeys.Witness.ans]
        abel
      rw [this]
    · exact .inl (by rw [show z.nonces[v]!.share = [] from congrArg Prod.fst a]; rfl)

end Refine.RangeKeys.Bridge
