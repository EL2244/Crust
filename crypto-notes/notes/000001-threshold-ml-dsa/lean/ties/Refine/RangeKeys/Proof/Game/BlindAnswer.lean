import Refine.RangeKeys.Proof.Game.BlindSign
import Refine.RangeKeys.Proof.Game.Answer
/-! # The reduction at round 3 of signing -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {g : Group} {W : World (frame Y g)} {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {O : Oracles}
variable {π : GamePlan (frame Y g)}

theorem hide_put' {m₁ : Model Y} (x : Signer) {v : ℕ} (hv : v < x.nonces.length) (e : Nonce)
    (hk : ∀ u ≠ v, (m₁.1.proc κ l).known u = (m.1.proc κ l).known u) :
    hideS W κ l m₁ π (x.put v e) = (hideS W κ l m π x).put v (hideNonce W κ l m₁ π v e) := by
  simp only [hideS, Signer.put, Signer.mk.injEq, true_and, and_true]
  refine List.ext_getElem (by simp) fun u h1 h2 => ?_
  simp only [List.getElem_mapIdx, List.getElem_set]
  split <;> rename_i c
  · subst c; rfl
  · simp only [hideNonce, hk u (Ne.symm c)]
theorem charge_err {O' : Oracles} (p : Plain Y g.a O) (p' : Plain Y g.a O') {x : Signer} {v : ℕ} {ops : Bytes}
    (hop : SeedsFit ops → ∀ u : Pad g.b, x.layout.opened O' x.session.sid v ops u = x.layout.opened O x.session.sid v ops u)
    (hch : SeedsFit ops → let w := (x.layout.opened O x.session.sid v ops (padFrom g.b x.nonces[v]!.sum)).2
      challenge O' g x.nonces[v]!.mu w = challenge O g x.nonces[v]!.mu w) {k}
    (h : (charge O g v ops x).1 = .error k) : charge O' g v ops (hideS W κ l m π x) = (.error k, hideS W κ l m π x) := by
  have fs := hide_fields (W := W) (κ := κ) (l := l) (m := m) (π := π) x v
  have dg : dig O' "range-keys/group" = dig O "range-keys/group" := by rw [p'.dig_eq "range-keys/group", p.dig_eq "range-keys/group"]
  unfold charge at h ⊢
  simp only [hideS_session, hideS_layout, hideS_ledger, fs.2.1, fs.2.2.2.2.1, fs.2.2.2.2.2.1, dg] at h ⊢
  by_cases c1 : SeedsFit ops
  · rw [hop c1, hch c1]
    split_ifs at h ⊢ <;> (try cases h) <;> rfl
  · simp only [c1, false_and, not_false_eq_true, if_true] at h ⊢
    cases h; rfl
theorem charge_ok {O' : Oracles} (p : Plain Y g.a O) (p' : Plain Y g.a O') {x : Signer} {v : ℕ} {ops : Bytes}
    (hv : v < x.nonces.length) (hs : x.nonces[v]!.share ≠ []) (ho : x.nonces[v]!.openings ≠ []) (kn : (m.1.proc κ l).known v = none)
    (hop : SeedsFit ops → ∀ u : Pad g.b, x.layout.opened O' x.session.sid v ops u = x.layout.opened O x.session.sid v ops u)
    (hch : SeedsFit ops → let w := (x.layout.opened O x.session.sid v ops (padFrom g.b x.nonces[v]!.sum)).2
      challenge O' g x.nonces[v]!.mu w = challenge O g x.nonces[v]!.mu w) {y : Signer}
    (h : charge O g v ops x = (.ok (), y)) {m₁ : Model Y}
    (hk : (m₁.1.proc κ l).known = update (m.1.proc κ l).known v (some (challenge O g x.nonces[v]!.mu
      (x.layout.opened O x.session.sid v ops (padFrom g.b x.nonces[v]!.sum)).2).2)) :
    charge O' g v ops (hideS W κ l m π x) = (.ok (), hideS W κ l m₁ π y) := by
  have fs := hide_fields (W := W) (κ := κ) (l := l) (m := m) (π := π) x v
  have dg : dig O' "range-keys/group" = dig O "range-keys/group" := by rw [p'.dig_eq "range-keys/group", p.dig_eq "range-keys/group"]
  unfold charge at h ⊢
  simp only [hideS_session, hideS_layout, hideS_ledger, fs.2.1, fs.2.2.2.2.1, fs.2.2.2.2.2.1, dg] at h ⊢
  by_cases c1 : SeedsFit ops
  · rw [hop c1, hch c1]
    split_ifs at h ⊢ with c2 c3
    all_goals (try (cases h; done))
    · cases h
      refine congrArg _ ?_
      have he := hide_nonce (W := W) (κ := κ) (l := l) (m := m) (π := π) x v
      rw [if_pos hv] at he
      simp only [hideS, Signer.put, Signer.mk.injEq, and_true, true_and]
      refine List.ext_getElem (by simp only [List.length_set, List.length_mapIdx]) fun u h1 h2 => ?_
      simp only [List.getElem_set, List.getElem_mapIdx]
      split <;> rename_i c
      · cases c
        rw [show (List.mapIdx (hideNonce W κ l m π) x.nonces)[v]! = (hideS W κ l m π x).nonces[v]! from rfl, he]
        simp only [hideNonce, hk, update_self, Option.elim_some, if_neg hs, if_neg ho, kn, Option.elim_none, add_zero, vec5_ofFn]
        rw [if_neg (List.ne_nil_of_length_pos (by rw [List.length_ofFn]; norm_num))]
      · simp only [hideNonce, hk, update_of_ne (Ne.symm c)]
  · simp only [c1, false_and, not_false_eq_true, if_true] at h
    cases h

theorem hold_same (x : Signer) (v : ℕ) (tags : Bytes) : let y := (hold O g v tags x).2
    y.session = x.session ∧ y.layout = x.layout ∧ y.ledger = x.ledger ∧ y.share = x.share ∧ y.nonces.length = x.nonces.length ∧
      ∀ u : ℕ, y.nonces[u]!.mu = x.nonces[u]!.mu ∧ y.nonces[u]!.sum = x.nonces[u]!.sum ∧ y.nonces[u]!.share = x.nonces[u]!.share ∧
        y.nonces[u]!.openings = x.nonces[u]!.openings ∧ (y.nonces[u]!.stage = .Held ∨ y.nonces[u]!.stage = .Charged →
          x.nonces[u]!.stage ≠ .Fresh) := by
  have same : ∀ y : Signer, y = x → y.session = x.session ∧ y.layout = x.layout ∧ y.ledger = x.ledger ∧ y.share = x.share ∧
      y.nonces.length = x.nonces.length ∧ ∀ u : ℕ, y.nonces[u]!.mu = x.nonces[u]!.mu ∧ y.nonces[u]!.sum = x.nonces[u]!.sum ∧
        y.nonces[u]!.share = x.nonces[u]!.share ∧ y.nonces[u]!.openings = x.nonces[u]!.openings ∧
        (y.nonces[u]!.stage = .Held ∨ y.nonces[u]!.stage = .Charged → x.nonces[u]!.stage ≠ .Fresh) := by
    rintro y rfl; refine ⟨rfl, rfl, rfl, rfl, rfl, fun u => ⟨rfl, rfl, rfl, rfl, fun h k => ?_⟩⟩
    rw [k] at h; simp at h
  unfold hold Signer.stage
  by_cases hv : v < x.nonces.length
  · rw [if_pos hv]
    cases st : x.nonces[v]!.stage
    · exact same _ rfl
    · dsimp only
      cases Links.hold O g x.session.links x.nonces[v]!.request tags
      · exact same _ rfl
      · dsimp only
        refine ⟨rfl, rfl, rfl, rfl, by simp only [Signer.put, List.length_set], fun u => ?_⟩
        simp only [Signer.put]
        rw [get_set! _ _ _ _ hv]
        split <;> rename_i c
        · subst c; exact ⟨rfl, rfl, rfl, rfl, fun _ k => by rw [st] at k; cases k⟩
        · exact (same x rfl).2.2.2.2.2 u
    all_goals exact same _ rfl
  · rw [if_neg hv]
    exact same _ rfl

theorem hold_err {x : Signer} {v : ℕ} {tags : Bytes} {k y} (h : hold O g v tags x = (.error k, y)) : y = x := by
  unfold hold Signer.stage at h
  by_cases hv : v < x.nonces.length
  · rw [if_pos hv] at h
    revert h
    cases x.nonces[v]!.stage
    · intro h; cases h; rfl
    · dsimp only; cases Links.hold O g x.session.links x.nonces[v]!.request tags
      · intro h; cases h; rfl
      · intro h; cases h
    all_goals (intro h; cases h)
  · rw [if_neg hv] at h; cases h; rfl
/-- Hold leaves a charged nonce as it is, and charges none. -/
theorem hold_charged {x : Signer} {v : ℕ} {tags : Bytes} {a y} (h : hold O g v tags x = (a, y)) :
    y.nonces[v]!.stage = .Charged ↔ x.nonces[v]!.stage = .Charged := by
  unfold hold Signer.stage at h
  by_cases hv : v < x.nonces.length
  · rw [if_pos hv] at h
    revert h
    cases st : x.nonces[v]!.stage
    · intro h; cases h; rw [st]
    · dsimp only; cases Links.hold O g x.session.links x.nonces[v]!.request tags
      · intro h; cases h; rw [st]
      · intro h; cases h
        simp only [Signer.put]; rw [get_set! _ _ _ _ hv, if_pos rfl]; simp
    all_goals (intro h; cases h; rw [st])
  · rw [if_neg hv] at h; cases h; rfl
theorem charge_err_state {x : Signer} {v : ℕ} {ops : Bytes} {k y} (h : charge O g v ops x = (.error k, y)) : y = x := by
  unfold charge at h; dsimp only at h; split_ifs at h <;> cases h <;> rfl
theorem charge_ok_stage {x : Signer} {v : ℕ} {ops : Bytes} {u : Unit} {y} (hv : v < x.nonces.length) (h : charge O g v ops x = (.ok u, y)) :
    y.nonces[v]!.stage = .Charged := by
  unfold charge at h; dsimp only at h; split_ifs at h <;> cases h
  simp only [Signer.put]; rw [get_set! _ _ _ _ hv, if_pos rfl]
/-- The reduction's reply: the share of its own state where the code replies with a share. -/
def repOf (z : Signer) (v : ℕ) : Except Spec.Abort Bytes → Except Spec.Abort Bytes
  | .ok [] => .ok [] | .ok _ => .ok (pack z.nonces[v]!.share) | .error k => .error k
theorem repOf_pack (z : Signer) (v : ℕ) : repOf (hideS W κ l m π z) v (.ok (pack z.nonces[v]!.share)) =
    .ok (pack (hideS W κ l m π z).nonces[v]!.share) := by
  by_cases c : z.nonces[v]!.share = []
  · have := (hide_fields (W := W) (κ := κ) (l := l) (m := m) (π := π) z v).2.2.2.2.2.2.1.2 c
    rw [c, this, pack_nil]; rfl
  · have c' : (hideS W κ l m π z).nonces[v]!.share ≠ [] := fun k =>
      c ((hide_fields (W := W) (κ := κ) (l := l) (m := m) (π := π) z v).2.2.2.2.2.2.1.1 k)
    have : pack z.nonces[v]!.share ≠ [] := fun k => by
      have := congrArg List.length k
      simp only [pack_length, packedLen, List.length_nil] at this
      exact c (List.eq_nil_of_length_eq_zero (by omega))
    unfold repOf; split
    · rename_i h; exact absurd (Except.ok.inj h) this
    · rfl
    · rename_i h; cases h
theorem hideS_congr {m₁ : Model Y} (h : (m₁.1.proc κ l).known = (m.1.proc κ l).known) : hideS W κ l m₁ π = hideS W κ l m π := by
  funext x; simp only [hideS, hideNonce_known h]
theorem hide_unknown (x : Signer) (v : ℕ) : (hideS W κ l m π x).unknown v = x.unknown v := by
  simp only [Signer.unknown, hide_stage]
theorem answer_hide {O' : Oracles} (p : Plain Y g.a O) (p' : Plain Y g.a O') {x : Signer} {req : Bytes} {m₁ : Model Y}
    (facts : ∀ v < x.nonces.length, x.nonces[v]!.stage ≠ .Charged →
      x.nonces[v]!.share ≠ [] ∧ x.nonces[v]!.openings ≠ [] ∧ (m.1.proc κ l).known v = none)
    (hop : number (req.take 4) < x.nonces.length → 5 + 51 * (g.f + 1) ≤ req.length → SeedsFit (cut req 5 (51 * (g.f + 1))) → ∀ u : Pad g.b, x.layout.opened O' x.session.sid (number (req.take 4))
      (cut req 5 (51 * (g.f + 1))) u = x.layout.opened O x.session.sid (number (req.take 4)) (cut req 5 (51 * (g.f + 1))) u)
    (hch : number (req.take 4) < x.nonces.length → 5 + 51 * (g.f + 1) ≤ req.length → SeedsFit (cut req 5 (51 * (g.f + 1))) → let w := (x.layout.opened O x.session.sid (number (req.take 4))
      (cut req 5 (51 * (g.f + 1))) (padFrom g.b x.nonces[number (req.take 4)]!.sum)).2
      challenge O' g x.nonces[number (req.take 4)]!.mu w = challenge O g x.nonces[number (req.take 4)]!.mu w)
    (hk : (m₁.1.proc κ l).known = knownAfter O g (m.1.proc κ l).known (.signer x) (.answer req) (.signer (answer O g req x).2)) :
    answer O' g req (hideS W κ l m π x) = (repOf (hideS W κ l m₁ π (answer O g req x).2) (number (req.take 4)) (answer O g req x).1,
      hideS W κ l m₁ π (answer O g req x).2) := by
  have same : ∀ y, (m₁.1.proc κ l).known = (m.1.proc κ l).known → ∀ k, answer O g req x = (.error k, y) →
      answer O' g req (hideS W κ l m π x) = (.error k, hideS W κ l m π y) → answer O' g req (hideS W κ l m π x) =
        (repOf (hideS W κ l m₁ π (answer O g req x).2) (number (req.take 4)) (answer O g req x).1, hideS W κ l m₁ π (answer O g req x).2) :=
    fun y hm k h1 h2 => by rw [h2, h1, hideS_congr hm]; rfl
  have tr := answer_eq (O := O) (g := g) req x
  have hd := answer_eq (O := O') (g := g) req (hideS W κ l m π x)
  rw [hideS_session] at hd
  have noCharge : ∀ y, (answer O g req x).2 = y → x.nonces[number (req.take 4)]!.stage = .Charged ∨
      y.nonces[number (req.take 4)]!.stage ≠ .Charged → (m₁.1.proc κ l).known = (m.1.proc κ l).known := fun y hy h => by
    rw [hk, hy]; simp only [knownAfter]
    rw [if_neg]; rintro ⟨a, b⟩; rcases h with h | h
    · exact a h
    · exact h b
  cases e1 : x.session.on g with
  | error k =>
    have r : answer O g req x = (.error k, x) := by rw [tr, e1]
    exact same x (noCharge x (by rw [r]) (Classical.em _)) k r (by rw [hd, e1])
  | ok _ =>
  cases e2 : index req with
  | error k =>
    have r : answer O g req x = (.error k, x) := by rw [tr, e1, e2]
    exact same x (noCharge x (by rw [r]) (Classical.em _)) k r (by rw [hd, e1, e2])
  | ok v =>
  have hv := index_ok e2
  subst hv
  by_cases c : (req.length ≠ 5 + 51 * (g.f + 1) ∧ req.length ≠ 5 + 51 * (g.f + 1) + 32 * g.n) ∨ 1 < req[4]!.val
  · have r : answer O g req x = (.error .Malformed, x) := by rw [tr, e1, e2]; simp only [if_pos c]
    exact same x (noCharge x (by rw [r]) (Classical.em _)) _ r (by rw [hd, e1, e2]; simp only [if_pos c])
  have h3 := hold_hide (W := W) (κ := κ) (l := l) (m := m) (π := π) p p' x (number (req.take 4)) (req.drop (5 + 51 * (g.f + 1)))
  have hs3 := hold_same (O := O) (g := g) x (number (req.take 4)) (req.drop (5 + 51 * (g.f + 1)))
  cases e3 : hold O g (number (req.take 4)) (req.drop (5 + 51 * (g.f + 1))) x with
  | mk a y =>
  rw [e3] at h3 hs3
  dsimp only at h3 hs3
  cases a with
  | error k =>
    have r : answer O g req x = (.error k, y) := by rw [tr, e1, e2]; simp only [if_neg c, e3]
    obtain rfl := hold_err e3
    exact same y (noCharge y (by rw [r]) (Classical.em _)) k r (by rw [hd, e1, e2]; simp only [if_neg c, h3])
  | ok u =>
  have hlt := hold_ok_lt (O := O) (show (hold O g (number (req.take 4)) (req.drop (5 + 51 * (g.f + 1))) x).1 = .ok u by rw [e3])
  set v := number (req.take 4)
  set ops := cut req 5 (5 + 51 * (g.f + 1) - 5)
  have hops : ops = cut req 5 (51 * (g.f + 1)) := by simp only [ops, Nat.add_sub_cancel_left]
  have hylen : v < y.nonces.length := hs3.2.2.2.2.1 ▸ hlt
  /- the last part of the step, from the state z after a charge or none -/
  have last : ∀ z : Signer, (m₁.1.proc κ l).known = (m.1.proc κ l).known ∨ True →
      (if req[4]! ≠ 1 then Except.ok [] else if (g.row.budget.val * 2 ^ 32 - Finset.univ.sup (hideS W κ l m₁ π z).ledger) / 2 ^ 32 <
        2402 * (hideS W κ l m₁ π z).unknown v then .error .Budget else .ok (pack (hideS W κ l m₁ π z).nonces[v]!.share)) =
      repOf (hideS W κ l m₁ π z) v (if req[4]! ≠ 1 then .ok [] else if (g.row.budget.val * 2 ^ 32 - Finset.univ.sup z.ledger) / 2 ^ 32 <
        2402 * z.unknown v then .error .Budget else .ok (pack z.nonces[v]!.share)) := fun z _ => by
    rw [hideS_ledger, hide_unknown]
    split
    · rfl
    · split
      · rfl
      · exact (repOf_pack z v).symm
  have len : 5 + 51 * (g.f + 1) ≤ req.length := by
    rcases not_or.1 c with ⟨c1, -⟩
    rcases not_and_or.1 c1 with h | h <;> (rw [not_not] at h; omega)
  by_cases st : y.nonces[v]!.stage = .Held
  · have xc : x.nonces[v]!.stage ≠ .Charged := fun k => by
      have := (hold_charged e3).2 k; rw [this] at st; cases st
    obtain ⟨fs, fo, kn⟩ := facts v hlt xc
    have y1 := hs3.2.2.2.2.2 v
    have hop' : SeedsFit ops → ∀ u : Pad g.b, y.layout.opened O' y.session.sid v ops u = y.layout.opened O y.session.sid v ops u :=
      fun f u => by rw [hs3.1, hs3.2.1, hops]; exact hop hlt len (hops ▸ f) u
    have hch' : SeedsFit ops → challenge O' g y.nonces[v]!.mu (y.layout.opened O y.session.sid v ops (padFrom g.b y.nonces[v]!.sum)).2 =
        challenge O g y.nonces[v]!.mu (y.layout.opened O y.session.sid v ops (padFrom g.b y.nonces[v]!.sum)).2 :=
      fun f => by rw [hs3.1, hs3.2.1, y1.1, y1.2.1, hops]; exact hch hlt len (hops ▸ f)
    cases e4 : charge O g v ops y with
    | mk a z =>
    cases a with
    | error k =>
      have hz := charge_err_state e4
      rw [hz] at e4
      have r : answer O g req x = (.error k, y) := by rw [tr, e1, e2]; simp only [if_neg c, e3, if_pos st]; rw [e4]
      have h4 := charge_err (W := W) (κ := κ) (l := l) (m := m) (π := π) p p' hop' hch' (show (charge O g v ops y).1 = .error k by rw [e4])
      exact same y (noCharge y (by rw [r]) (.inr (by rw [st]; exact nofun))) k r (by
        rw [hd, e1, e2]; simp only [if_neg c, h3, hide_stage, if_pos st]; rw [h4])
    | ok u' =>
      have zc := charge_ok_stage hylen e4
      have r : answer O g req x = ((if req[4]! ≠ 1 then .ok [] else if (g.row.budget.val * 2 ^ 32 - Finset.univ.sup z.ledger) / 2 ^ 32 <
          2402 * z.unknown v then .error .Budget else .ok (pack z.nonces[v]!.share)), z) := by
        rw [tr, e1, e2]; simp only [if_neg c, e3, if_pos st]; rw [e4]
      have hk' : (m₁.1.proc κ l).known = update (m.1.proc κ l).known v (some (challenge O g y.nonces[v]!.mu
          (y.layout.opened O y.session.sid v ops (padFrom g.b y.nonces[v]!.sum)).2).2) := by
        rw [hk, r]; simp only [knownAfter]
        rw [if_pos ⟨xc, zc⟩, hs3.1, hs3.2.1, y1.1, y1.2.1, hops]
      have h4 := charge_ok (W := W) (κ := κ) (l := l) (m := m) (π := π) p p' hylen (y1.2.2.1 ▸ fs) (y1.2.2.2.1 ▸ fo) kn hop' hch' e4 hk'
      rw [hd, e1, e2]; simp only [if_neg c, h3, hide_stage, if_pos st]; rw [h4, r]
      dsimp only
      rw [last z (.inr trivial)]
  · have r : answer O g req x = ((if req[4]! ≠ 1 then .ok [] else if (g.row.budget.val * 2 ^ 32 - Finset.univ.sup y.ledger) / 2 ^ 32 <
        2402 * y.unknown v then .error .Budget else .ok (pack y.nonces[v]!.share)), y) := by
      rw [tr, e1, e2]; simp only [if_neg c, e3, if_neg st]
    have hm := noCharge y (by rw [r]) (by
      by_cases k : y.nonces[v]!.stage = .Charged
      · exact .inl ((hold_charged e3).1 k)
      · exact .inr k)
    rw [hd, e1, e2]; simp only [if_neg c, h3, hide_stage, if_neg st]; rw [r]
    dsimp only
    rw [hideS_congr hm]
    rw [← hideS_congr (m₁ := m₁) (m := m) hm, last y (.inl hm), hideS_congr hm]

end Refine.RangeKeys.Code
