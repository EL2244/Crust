import Refine.RangeKeys.Proof.Game.Fair
import Refine.RangeKeys.Proof.Game.Run
/-! # The notes keep their meaning -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {g : Group} {W W' : World (frame Y g)} {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {O : Oracles}

theorem Sent.aside {j e} (h : Sent W κ l m j e) (hT : W'.T = W.T) (le : m.1.Le m'.1) : Sent W' κ l m' j e := by
  unfold Sent at *; rw [hT]; exact ⟨le.dealt _ _ h.1, h.2⟩
theorem Stored.same {H x} (h : Stored (g := g) κ l m H x) (e : m'.1.proc κ l = m.1.proc κ l) : Stored (g := g) κ l m' H x := by
  cases x <;> simpa only [Stored, e] using h
/-- The notes of other processes keep their meaning. -/
theorem Noted.aside {t x} (h : Noted W κ l m t x) (hT : W'.T = W.T) (le : m.1.Le m'.1) (e : m'.1.proc κ l = m.1.proc κ l) :
    Noted W' κ l m' t x :=
  ⟨h.stored.same e, fun d hd => (h.echoed d hd).mono (List.Subset.refl _) le, fun j k hk => (h.links j k hk).aside hT le,
    by rw [e]; exact h.asked, h.signer⟩
/-- What each step needs: the notes grow, and the new state's digests and the new echoes have their meaning. -/
theorem Noted.grow {t t' : Notes} {x y : Local} (h : Noted W κ l m t x) (hT : W'.T = W.T) (le : m.1.Le m'.1) (sub : t.hashed ⊆ t'.hashed)
    (st : Stored (g := g) κ l m' t'.hashed y) (ec : ∀ d ∈ t'.echoed, d ∈ t.echoed ∨ Means (g := g) κ l m' t'.hashed d)
    (li : t'.links = t.links) (ak : t'.asked = t.asked) (rq : (m'.1.proc κ l).req = (m.1.proc κ l).req)
    (sg : (∃ z, x = .signer z) → ∃ z, y = .signer z) : Noted W' κ l m' t' y := by
  refine ⟨st, fun d hd => ?_, fun j k hk => ?_, fun v => ?_, fun k => ?_⟩
  · exact (ec d hd).elim (fun k => (h.echoed d k).mono sub le) fun k => k
  · rw [li] at hk; exact (h.links j k hk).aside hT le
  · rw [ak, rq]; exact h.asked v
  · rw [ak] at k; exact sg (h.signer k)
theorem after_T {F : Frame} (W : World F) (κ l x y) : (W.after κ l x y).T = W.T := by unfold World.after; split <;> rfl
theorem hold_request (v tags) (x : Signer) (u : ℕ) : (hold O g v tags x).2.nonces[u]!.request = x.nonces[u]!.request ∧
    (hold O g v tags x).2.plan = x.plan := by
  unfold hold Signer.stage
  split <;> try exact ⟨rfl, rfl⟩
  rename_i e
  have : v < x.nonces.length := by split at e <;> first | assumption | cases e
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨by dsimp only; rw [put_get x this]; split <;> simp_all, rfl⟩
theorem put_request (x : Signer) (v : ℕ) (e : Nonce) (h : e.request = x.nonces[v]!.request) (u : ℕ) :
    (x.put v e).nonces[u]!.request = x.nonces[u]!.request := by
  by_cases c : v < x.nonces.length
  · rw [put_get x c]; split <;> simp_all
  · simp only [Signer.put, List.set_eq_of_length_le (not_lt.1 c)]
theorem later_request {x : Signer} {c : Call} (hc : ∀ a b d e, c ≠ .request a b d e) :
    ∃ y, (step O g (.signer x) c).1 = .signer y ∧ y.plan = x.plan ∧ ∀ u : ℕ, y.nonces[u]!.request = x.nonces[u]!.request := by
  cases c with
  | request => exact absurd rfl (hc _ _ _ _)
  | forget v => exact ⟨_, rfl, by unfold Signer.forget; split <;> rfl, fun u => by
      unfold Signer.forget; split
      · exact put_request x v { x.nonces[v]! with share := [] } rfl u
      · rfl⟩
  | «open» req =>
    refine ⟨_, rfl, ?_⟩
    rw [open_eq]; split <;> try exact ⟨rfl, fun _ => rfl⟩
    have := hold_request (O := O) (g := g) ‹_› (req.drop 4) x
    split <;> (rename_i e; rw [e] at this; exact ⟨(this 0).2, fun u => (this u).1⟩)
  | answer req =>
    refine ⟨_, rfl, ?_⟩
    rw [answer_eq]; split <;> try exact ⟨rfl, fun _ => rfl⟩
    dsimp only
    split
    · exact ⟨rfl, fun _ => rfl⟩
    rename_i v _ _ _
    have h1 := hold_request (O := O) (g := g) v (req.drop (5 + 51 * (g.f + 1))) x
    split <;> (rename_i y e; rw [e] at h1)
    · exact ⟨(h1 0).2, fun u => (h1 u).1⟩
    have h2 : ∀ u : ℕ, (if y.nonces[v]!.stage = .Held then charge O g v (cut req 5 (5 + 51 * (g.f + 1) - 5)) y else (.ok (), y)).2.nonces[u]!.request =
        y.nonces[u]!.request ∧ (if y.nonces[v]!.stage = .Held then charge O g v (cut req 5 (5 + 51 * (g.f + 1) - 5)) y
          else (.ok (), y)).2.plan = y.plan := fun u => by
      split
      · unfold charge; dsimp only; split_ifs <;> first | exact ⟨rfl, rfl⟩ | exact ⟨put_request y v _ (by rfl) u, rfl⟩
      · exact ⟨rfl, rfl⟩
    split <;> (rename_i e; rw [e] at h2; exact ⟨(h2 0).2.trans (h1 0).2, fun u => (h2 u).1.trans (h1 u).1⟩)
  | _ => exact ⟨x, rfl, rfl, fun _ => rfl⟩

theorem Stored.keep {H H' x} (h : Stored (g := g) κ l m H x) (plays : Plays W κ l m x) (le : m.1.Le m'.1)
    (rq : (m'.1.proc κ l).req = (m.1.proc κ l).req) (s : H ⊆ H') : Stored (g := g) κ l m' H' x := by
  have pl : ∀ π, (m.1.proc κ l).plan = some π → ∀ π' ∈ (m'.1.proc κ l).plan, π' ∈ (m.1.proc κ l).plan := fun π e π' e' =>
    e.trans (((le.proc κ l).plan _ e).symm.trans e')
  have dl : ∀ d, (m.1.proc κ l).deal = some d → ∀ d' ∈ (m'.1.proc κ l).deal, d' ∈ (m.1.proc κ l).deal := fun d e d' e' =>
    e.trans (((le.proc κ l).deal _ e).symm.trans e')
  cases x with
  | dealt x => exact fun i hi e => (h i hi e).mono s
  | checked x => exact fun i hi e => (h i hi e).mono s
  | echoed x => obtain ⟨d, e, -⟩ := plays; exact fun d' hd => (h d' (dl d e.2.2.2.2 d' hd)).mono s
  | spared x => obtain ⟨d, e, -⟩ := plays; exact fun d' hd => (h d' (dl d e.2.2.2.2 d' hd)).mono s
  | planned x => obtain ⟨π, e, -⟩ := plays; exact fun π' hp => (h π' (pl π e π' hp)).mono s
  | opened x =>
    obtain ⟨π, e, -⟩ := plays
    exact fun π' hp => ⟨(h π' (pl π e.1 π' hp)).1.mono s, fun v hv => s ((h π' (pl π e.1 π' hp)).2 v hv)⟩
  | signer x =>
    obtain ⟨π, e, -⟩ := plays
    exact fun π' hp => have k := h π' (pl π e.1 π' hp); ⟨k.1.mono s, fun v hv => s (k.2.1 v hv), fun v r hr => (k.2.2 v r (rq ▸ hr)).mono s⟩
  | _ => trivial
/-- A step of key generation, by its two ends. -/
theorem next_cases {α : Type} {f : α → Local} {r : Except range_keys.Abort (α × Bytes)} {P : Local × Told → Prop}
    (h1 : ∀ e, P (.gone, some (.error e))) (h2 : ∀ y reply, r = .ok (y, reply) → P (f y, some (.ok reply))) : P (next f r) := by
  cases r with
  | error e => exact h1 e
  | ok y => exact h2 _ _ rfl

theorem take64 (o : Out) : (take 64 o).length = 64 := by rw [take, List.length_take, List.length_ofFn]; rfl
theorem echo_cases (O : Oracles) (g : Group) (req : Bytes) (u : ℕ) (ctx M : Bytes) (x : Signer) :
    (∃ r, (∀ y, r = .ok y → x.nonces[number (req.take 4)]!.stage ≠ .Fresh) ∧ echo O g req u ctx M x = (r, x)) ∨
    ∃ v, v = number (req.take 4) ∧ v = u ∧ v < x.nonces.length ∧ x.nonces[v]!.stage = .Fresh ∧
      let mu := take 64 (O.h (x.tr ++ Nilas.formatted ctx M)); let d := dig O "range-keys/request" (x.plan ++ mu ++ req)
      echo O g req u ctx M x = (.ok (x.session.links.echo O d),
        x.put v { x.nonces[v]! with stage := .Echoed, request := d, mu, sum := req.drop 4 }) := by
  unfold echo
  generalize er : (do
    x.session.on g
    let v ← index req
    if req.length ≠ 4 + 192 * g.b then .error .Malformed else
    if v ≠ u ∨ x.nonces.length ≤ v then .error .Index else
    if short O "range-keys/mark" (req.drop 4) ≠ x.nonces[v]!.mark then .error .Sum else
    if 255 < ctx.length then .error .Malformed else pure v : Except range_keys.Abort ℕ) = r
  cases r with
  | error k => exact .inl ⟨.error k, nofun, rfl⟩
  | ok v =>
    obtain ⟨_, -, er⟩ := bind_ok er
    obtain ⟨w, e2, er⟩ := bind_ok er
    split_ifs at er with c1 c2
    cases er
    have hv := index_ok e2
    by_cases c : x.nonces[v]!.stage = .Fresh
    · exact .inr ⟨v, hv, by omega, by omega, c, if_pos c⟩
    · refine .inl ?_
      simp only [if_neg c]
      split
      · exact ⟨.error .Index, nofun, rfl⟩
      · exact ⟨_, fun _ _ => hv ▸ c, rfl⟩
/-- A step other than a dealing keeps the meaning of the party's own notes. -/
theorem noted_step (hF : (frame Y g).Ok) {t : Notes} {x : Local} {c : Ask} {R : Fresh Y} {pub seed lasting st}
    (hc : ∀ z r, x = .joined z → c ≠ .deal r) (hs : ∀ z, x = .checked z → z.session.sid.length = 64) (h : Noted W κ l m t x)
    (plays : Plays W κ l m x) (p : Plain Y g.a O) (le : m.1.Le m'.1) :
    let P (y : Local × Told) := Plays (W.after κ l x y.1) κ l m' y.1 →
      (m'.1.proc κ l).req = reqAfter (F := frame Y g) (m.1.proc κ l).req x (c.call R l pub) y →
      Noted (W.after κ l x y.1) κ l m' (t.after O g seed lasting st x c y.1 y.2) y.1
    P (step O g x (c.call R l pub)) := by
  intro P
  have hT := after_T W κ l x
  have sub := hashed_sub t O g seed lasting st x c
  have hn : g.n = Y.n := hF.2.2.2.1.symm
  have idle : t.after O g seed lasting st x c x none = t → P (x, none) := fun e _ rq => by
    have rq : (m'.1.proc κ l).req = (m.1.proc κ l).req := rq.trans (by cases x <;> cases c <;> rfl)
    rw [e]; exact h.grow (hT _) le (List.Subset.refl _) (h.stored.keep plays le rq (List.Subset.refl _)) (fun _ => .inl) rfl rfl rq id
  have gone : (∀ z, x ≠ .signer z) → ∀ e, P (.gone, some (.error e)) := fun n e _ rq => by
    have : t.after O g seed lasting st x c .gone (some (.error e)) = t := by
      cases x <;> cases c <;> first | rfl | exact absurd rfl (n _)
    rw [this]
    exact h.grow (hT _) le (List.Subset.refl _) trivial (fun _ => .inl) rfl rfl (rq.trans (reqAfter_other _ n ..)) fun ⟨z, e⟩ => absurd e (n z)
  have later : ∀ z, x = .signer z → (∀ a b d e, c ≠ .request a b d e) → P (step O g x (c.call R l pub)) := fun z e n _ rq => by
    subst e
    obtain ⟨y, e1, e2, e3⟩ := later_request (O := O) (g := g) (x := z) (c := c.call R l pub) (by
      cases c <;> first | exact absurd rfl (n _ _ _ _) | exact fun _ _ _ _ e => Call.noConfusion e)
    have rq : (m'.1.proc κ l).req = (m.1.proc κ l).req := rq.trans (by cases c <;> first | rfl | exact absurd rfl (n _ _ _ _))
    have k := h.stored.keep plays le rq (sub (step O g (.signer z) (c.call R l pub)).1 (step O g (.signer z) (c.call R l pub)).2)
    refine h.grow (hT _) le (sub _ _) ?_ (fun d hd => .inl ?_) ?_ ?_ rq fun _ => ⟨y, e1⟩
    · conv_rhs => rw [e1]
      exact fun π hπ => ⟨e2 ▸ (k π hπ).1, (k π hπ).2.1, fun v r hr => e3 v ▸ (k π hπ).2.2 v r hr⟩
    all_goals cases c <;> first | exact absurd rfl (n _ _ _ _) | exact hd | rfl
  cases x with
  | idle => cases c with
    | hello =>
      exact next_cases (gone nofun) fun y r _ _ rq =>
        h.grow (hT _) le (List.Subset.refl _) trivial (fun _ => .inl) rfl rfl rq nofun
    | _ => exact idle rfl
  | greeted x => cases c with
    | join =>
      exact next_cases (gone nofun) fun y r _ _ rq =>
        h.grow (hT _) le (List.Subset.refl _) trivial (fun _ => .inl) rfl rfl rq nofun
    | _ => exact idle rfl
  | joined x => cases c with
    | deal => exact absurd rfl (hc _ _ rfl)
    | _ => exact idle rfl
  | dealt x => cases c with
    | check req =>
      refine next_cases (gone nofun) fun y r e _ rq => h.grow (hT _) le (sub _ _) (fun i hi ne => ?_) (fun _ => .inl) rfl rfl rq nofun
      obtain ⟨_, -, e⟩ := bind_ok e
      split_ifs at e
      cases e
      simp only [Dealt.settle, withGood_get _ _ _ (hn ▸ hi)] at ne ⊢
      cases a : x.verdicts O g (bytes req.val) (i + 1) with
      | good v key cm hd =>
        have mem : ∀ e ∈ [("range-keys/header", x.session.sid ++ Rust.le 1 (i + 1) ++ (shownIn g x (bytes req.val) (i + 1)).take g.headerLen),
            ("range-keys/digests", cm)], ∀ y r, e ∈ (t.after O g seed lasting st (.dealt x) (.check req) (.checked y) r).hashed :=
          fun e he _ _ => List.mem_append_left _ (List.mem_flatMap.2 ⟨i + 1, List.mem_range'_1.2 ⟨by omega, by omega⟩, by rw [a]; exact he⟩)
        simp only [Dealt.verdicts, Dealt.verdict] at a
        split_ifs at a with f au
        split at a <;> cases a
        exact ⟨_, mem _ (List.mem_cons_self ..) .., by simp only [headerDig, p.dig_fixed "range-keys/header"]; rfl,
          au.1.trans (congrFun (p.dig_fixed "range-keys/digests") _), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ..⟩
      | _ => simp only [a] at ne ⊢; exact (h.stored i hi ne).mono (sub _ _)
    | _ => exact idle rfl
  | checked x => cases c with
    | echoDeal req =>
      refine next_cases (gone nofun) fun y r e after rq => ?_
      obtain ⟨d, ⟨-, -, ris, is, hd⟩, -⟩ := after
      obtain ⟨_, -, e⟩ := bind_ok e
      dsimp only at e
      split_ifs at e with c1 c2
      cases e
      have at' : DealAt (g := g) (_ :: t.hashed) _ d :=
        ⟨x, bytes req.val, hs _ rfl, not_lt.1 c1, List.mem_cons_self .., congrFun (p.dig_fixed "range-keys/deal") _, is, ris, fun i hi => by
          have := ris.2 i hi
          have lt : i - 1 < Y.n := by have : i ≤ g.n := this.2; omega
          have k := h.stored (i - 1) lt fun e => c2 (.inr (.inr ⟨i, hi, e⟩))
          rw [Nat.sub_add_cancel this.1] at k
          exact k.mono (List.subset_cons_self ..)⟩
      exact h.grow (hT _) le (sub _ _) (fun d' hd' => Option.some.inj (hd.symm.trans hd') ▸ at')
        (fun _ k => (List.mem_cons.1 k).elim (fun e => .inr (e ▸ .inl ⟨d, hd, at'⟩)) .inl) rfl rfl rq nofun
    | _ => exact idle rfl
  | echoed x => cases c with
    | spares req =>
      refine next_cases (gone nofun) fun y r e _ rq => h.grow (hT _) le (List.Subset.refl _) ?_ (fun _ => .inl) rfl rfl rq nofun
      obtain ⟨_, -, e⟩ := bind_ok e
      obtain ⟨_, -, e⟩ := bind_ok e
      cases e; exact h.stored.keep plays le rq (List.Subset.refl _)
    | _ => exact idle rfl
  | spared x => cases c with
    | echoPlan req =>
      refine next_cases (gone nofun) fun y r e after rq => ?_
      obtain ⟨π, hπ, ech, pl, -⟩ := after
      obtain ⟨_, -, e⟩ := bind_ok e
      obtain ⟨z, hz, e⟩ := bind_ok e
      cases e
      have at' : PlanAt (g := g) (_ :: t.hashed) _ π :=
        ⟨x.deal, bytes req.val, x.counted, z, (h.stored.keep plays le rq (List.subset_cons_self ..)) _ ech.2.2.2.2, List.mem_cons_self ..,
          congrFun (p.dig_fixed "range-keys/plan") _, (show x.session.shape = shapeOf Y.sh from ech.1.1) ▸ hz, pl⟩
      exact h.grow (hT _) le (sub _ _) (fun π' hπ' => Option.some.inj (Eq.trans (Eq.symm hπ) hπ') ▸ at')
        (fun _ k => (List.mem_cons.1 k).elim (fun e => .inr (e ▸ .inr ⟨π, hπ, .inl at'⟩)) .inl) rfl rfl rq nofun
    | _ => exact idle rfl
  | planned x => cases c with
    | openKey req =>
      refine next_cases (gone nofun) fun y r e after rq => h.grow (hT _) le (sub _ _) (fun π hπ => ?_) (fun _ => .inl) rfl rfl rq nofun
      have k := h.stored.keep plays le rq (sub (.opened y) (some (.ok r))) π hπ
      obtain ⟨π₁, h1, -, -, -, -, -, -, non, -⟩ := after
      obtain ⟨π₀, h0, ech, -⟩ := plays
      obtain rfl : π₁ = π := Option.some.inj (h1.1.symm.trans hπ)
      obtain rfl : π₀ = π₁ := Option.some.inj (((le.proc κ l).plan _ h0).symm.trans hπ)
      refine ⟨?_, fun v hv => List.mem_append_left _ (List.mem_map.2 ⟨v, List.mem_range.2 (non.1 ▸ hv), ?_⟩)⟩
      · obtain ⟨_, -, e⟩ := bind_ok e
        obtain ⟨_, -, e⟩ := bind_ok e
        cases e; exact k
      · have : y.layout.lots g v = List.ofFn fun j => ((π₀.place (some v) j).1.val + 1, (π₀.place (some v) j).2.val) := by
          have hD : Y.G.D = g.f + 1 := congrArg (· + 1) hF.f
          refine List.ext_getElem (by simp [Layout.lots, hD]) fun j _ hj => ?_
          simp only [Layout.lots, List.getElem_map, List.getElem_range, List.getElem_ofFn]
          exact (non.2.2.2.2 v hv).2 ⟨j, by simpa using hj⟩
        rw [this, gather_eq hF ech k.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1]
    | _ => exact idle rfl
  | opened x => cases c with
    | vouch req =>
      refine next_cases (gone nofun) fun y r e _ rq => h.grow (hT _) le (List.Subset.refl _) (fun π hπ => ?_) (fun _ => .inl) rfl rfl rq nofun
      have k := h.stored.keep plays le rq (List.Subset.refl _) π hπ
      obtain ⟨_, -, e⟩ := bind_ok e
      split_ifs at e
      obtain ⟨_, -, e⟩ := bind_ok e
      obtain ⟨_, -, e⟩ := bind_ok e
      cases e
      refine ⟨k.1, k.2, fun v r hr => ?_⟩
      have a := h.asked v
      rw [← show (m'.1.proc κ l).req = (m.1.proc κ l).req from rq, show (m'.1.proc κ l).req v = some r from hr] at a
      obtain ⟨_, e⟩ := h.signer ⟨v, by rw [a]; exact nofun⟩
      cases e
    | _ => exact idle rfl
  | signer x => cases c with
    | request req u ctx M =>
      intro after rq
      obtain ⟨π, sg⟩ := id plays
      have hπ := (le.proc κ l).plan _ sg.1.1
      have same : ∀ r, (∀ y, r = .ok y → x.nonces[number ((bytes req.val).take 4)]!.stage ≠ .Fresh) →
          echo O g (bytes req.val) u.val (bytes ctx.val) (bytes M.val) x = (r, x) → Noted W κ l m' (t.after O g seed lasting st
            (.signer x) (.request req u ctx M) (.signer x) (some r)) (.signer x) := fun r hr e => by
        simp only [Ask.call, step, stays, e] at rq
        have e' : t.after O g seed lasting st (.signer x) (.request req u ctx M) (.signer x) (some r) = t ∧
            (m'.1.proc κ l).req = (m.1.proc κ l).req := by
          cases r with
          | error k => exact ⟨rfl, rq⟩
          | ok y => exact ⟨if_neg (hr y rfl), rq.trans (if_neg (hr y rfl))⟩
        rw [e'.1]
        exact h.grow (W' := W) rfl le (List.Subset.refl _) (h.stored.keep plays le e'.2 (List.Subset.refl _))
          (fun _ => .inl) rfl rfl e'.2 id
      rcases echo_cases O g (bytes req.val) u.val (bytes ctx.val) (bytes M.val) x with ⟨r, hr, e⟩ | ⟨v, hv, hu, lt, c, e⟩
      · simp only [Ask.call, step, stays, e]; exact same r hr e
      subst hv
      simp only [Ask.call, step, stays, e, reqAfter, Notes.after, if_pos c, put_get x lt, if_pos] at rq ⊢
      rw [← hu]
      have k := h.stored π sg.1.1
      have at' : RequestAt (g := g) (_ :: t.hashed) _ π (number ((bytes req.val).take 4)) ⟨Nilas.formatted (bytes ctx.val) (bytes M.val),
          take 64 (O.h (x.tr ++ Nilas.formatted (bytes ctx.val) (bytes M.val))), padFrom Y.G.b ((bytes req.val).drop 4)⟩ :=
        ⟨x.plan, bytes req.val, k.1.mono (List.subset_cons_self ..), List.mem_cons_self ..,
          congrFun (p.dig_fixed "range-keys/request") _, take64 _, rfl, rfl⟩
      refine ⟨fun π' hπ' => ?_, fun d hd => ?_, fun j e he => (h.links j e he).aside rfl le, fun w => ?_, fun _ => ⟨_, rfl⟩⟩
      · obtain rfl : π' = π := Option.some.inj (Eq.trans (Eq.symm hπ') hπ)
        refine ⟨k.1.mono (List.subset_cons_self ..), fun w hw => List.mem_cons_of_mem _ (k.2.1 w hw), fun w r hr => ?_⟩
        rw [rq] at hr
        rw [put_get x lt]
        split <;> rename_i b
        · subst b; rw [update_self] at hr; cases hr; exact at'
        · rw [update_of_ne b] at hr; exact (k.2.2 w r hr).mono (List.subset_cons_self ..)
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact .inr ⟨π, hπ, .inr ⟨_, _, by rw [rq]; exact update_self .., at'⟩⟩
        · exact (h.echoed d hd).mono (List.subset_cons_self ..) le
      · simp only [Notes.add, rq]
        by_cases b : w = number ((bytes req.val).take 4)
        · subst b; simp only [update_self]; rfl
        · rw [update_of_ne b, update_of_ne b]; exact h.asked w
    | _ => exact later _ rfl nofun
  | gone => cases c <;> exact idle rfl

end Refine.RangeKeys.Code
