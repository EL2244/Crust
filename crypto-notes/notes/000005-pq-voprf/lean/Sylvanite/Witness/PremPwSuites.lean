import Sylvanite.Witness.PremPw
import Sylvanite.Witness.Answered
import Sylvanite.Proof.Impl.Pw.Shim
import Sylvanite.Proof.Impl.Pw.Envelope
import Sylvanite.Solution.Live
import Sylvanite.Solution.Hardening
/-! On api.rs at P192T and V192T, harden.rs makes the waiting sessions that its last steps assume. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal
namespace Sylvanite.Witness.PremPwSuites
open Final Sylvanite.Pw Impl Impl.Pw Claim PremPw
open Sylvanite.Comp hiding pure bind

theorem blinds {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) {ok t xs} (o : ok t xs)
    (h : true ∈ ((S.honest ok fun _ _ => pure (t, xs)).eval H).support) :
    ∃ pk ref l₀ k l r, (l₀, some k) ∈ ((S.validate pk ref).eval H).support ∧ (l, some r) ∈ ((S.blind k t xs).eval H).support := by
  simp only [Scheme.honest, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨s, -, ⟨l, k⟩, -, h⟩ := h
  rcases k with _ | ⟨sk, pk⟩
  · simp at h
  simp only [pure_bind, o, if_true, Scheme.checked, Scheme.session, Scheme.request, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨r, ⟨⟨l₁, q⟩, ⟨⟨l₀, k⟩, hk, hq⟩, hr⟩, h⟩ := h
  rcases q with _ | q
  · obtain rfl : r = _ := by simpa using hr
    simp at h
  rcases k with _ | k
  · simp at hq
  simp only [eval_map, PMF.mem_support_map_iff, Prod.mk.injEq] at hq
  obtain ⟨⟨l₂, _⟩, hb, -, rfl⟩ := hq
  exact ⟨_, _, _, k, l₂, q, hk, hb⟩

/-- Under some hash function, Blind of api.rs answers for a key that it validated. -/
theorem api_blinds (s : SuiteId) (twice) (hs : ∀ O, Hashing O) {t xs} (al : s.row.Allowed t xs) :
    ∃ O pk ref l₀ k l r, (l₀, some k) ∈ (((s.row.api twice (hs O)).validate pk ref).eval O).support ∧
      (l, some r) ∈ (((s.row.api twice (hs O)).blind k t xs).eval O).support := by
  have h := lt_of_le_of_lt ((Claim.live s).2.1 twice hs (fun _ _ => pure (t, xs)) 0 (2 ^ 42) (fun _ _ => .pure ..) le_rfl) (Sylvanite.Witness.Answered.small s)
  by_contra n
  refine absurd h (not_lt.2 (le_trans ?_ (@MeasureTheory.lintegral_mono _ (_) _ (fun _ => 1) _ fun O => ?_)))
  · simp
  · have := PMF.tsum_coe ((Scheme.honest (s.row.api twice (hs O)) s.row.Allowed fun _ _ => pure (t, xs)).eval O)
    rw [tsum_fintype, Fintype.sum_bool, (PMF.apply_eq_zero_iff ..).2 fun h => n ⟨O, blinds _ O al h⟩, zero_add] at this
    exact this.ge

def tg : Final.Bytes := 6 :: str "harden" ++ 3 :: List.replicate 3 1 ++ 32 :: List.replicate 32 8

theorem step {η K St SK α β} {ans : ∀ q : Call K St SK, η → q.Ans × η} {c : Party K St SK α} {f : α → Party K St SK β} {a h h' o}
    (e : exec ans c.run h = some (.ok a, h')) (e' : exec ans (f a).run h' = o) : exec ans (c >>= f).run h = o := by
  change exec ans (Comp.bind c.run _) h = o
  generalize c.run = d at e
  induction d generalizing h with
  | pure x => cases e; exact e'
  | query q k ih => exact ih _ e
  | sample => cases e

/-- The party of `rekey` succeeds if the key has a shape and Blind answers twice. -/
theorem rekey_ok {η K St SK} (ans : ∀ q : Call K St SK, η → q.Ans × η) (shape) (kref : Final.Bytes) (l : kref.length < 256) {x}
    (hx : shape kref = some x) (k : K) {h₀ h₁ h₂ r} (hr : r.1.length < 2 ^ 32)
    (e₀ : ans (.oprf (.blind k tg (List.replicate 56 6))) h₀ = (some r, h₁))
    (e₁ : ans (.oprf (.blind k tg (List.replicate 56 6))) h₁ = (some r, h₂)) :
    ∃ y h, exec ans (Harden.rekey shape ⟨List.replicate 3 1, (kref, k), [], ⟨19456, 2, 1⟩, []⟩
      ⟨List.replicate 32 9, List.replicate 8 5, List.replicate 32 8, some (List.replicate 56 6)⟩).run h₀ = some (.ok y, h) ∧
      y.2.1.states ≠ [] := by
  have a {h h'} (e : ans (.oprf (.blind k tg (List.replicate 56 6))) h = (some r, h')) :
      exec ans (Pw.ask shape (kref, k) tg (List.replicate 56 6)).run h = some (.ok (put32 r.1, r.2, x.resp), h') :=
    step (by rw [hx]; rfl) (step (a := some r) (h' := h') (by change some (Except.ok (ans _ h).1, (ans _ h).2) = _; rw [e])
      (step rfl (step (a := ()) (h' := h') (by rw [decide_eq_true hr]; rfl) rfl)))
  have b {n y h} (e : exec ans ((List.replicate n ()).mapM fun _ => Pw.ask shape (kref, k) tg (List.replicate 56 6)).run h₀ =
      some (.ok y, h)) (v : n = if x.verifiable then 1 else 2) (ne : y ≠ []) :
      ∃ z h, exec ans (Harden.rekey shape ⟨List.replicate 3 1, (kref, k), [], ⟨19456, 2, 1⟩, []⟩
        ⟨List.replicate 32 9, List.replicate 8 5, List.replicate 32 8, some (List.replicate 56 6)⟩).run h₀ = some (.ok z, h) ∧
        z.2.1.states ≠ [] := by
    refine ⟨?z, h, ?e, ?n⟩
    case e =>
      refine step (a := n) (h' := h₀) (step (a := x) (h' := h₀) (by change exec ans (need _ (shape kref)).run _ = _; rw [hx]; rfl) (by rw [v]; rfl)) ?_
      refine step rfl (step (step (a := k) (h' := h₀) (by simp only [Harden.Web.blank, List.lookup, beq_self_eq_true]; rfl) (step (a := tg) rfl
        (step (a := BitVec.ofNat 8 kref.length :: kref) (h' := h₀)
          (by change exec ans (Pw.lift (put8 kref)).run _ = _; rw [put8, if_pos l]; rfl) (step e rfl)))) ?_)
      with_unfolding_all rfl
    case n => simpa using ne
  cases v : x.verifiable
  · exact b (n := 2) (step (a e₀) (step (a e₁) rfl)) (by rw [v]; rfl) nofun
  · exact b (n := 1) (step (a e₀) rfl) (by rw [v]; rfl) nofun

/-- In both tagged suites and both shipped settings, under some hash function, key and tape: `rekey` runs on api.rs, on arguments that meet
its premises, and returns open sessions that meet the premise of `enrolled`. -/
theorem rekeys (s : SuiteId) (ht : s.tagged) (g : Given) (sh : g.Shipped s.rust.id) : let X := g.on s
    ∃ O, letI := X.hs O; ∃ w v h m p k h', WebIs w v ∧ OpenedWf opened ∧ (X.shapes v.key.1).isSome ∧
      harden.rekey (X.host O) h w opened = .ok (.Ok (m, p, k), h') ∧ WaitingWf p ∧ sessionsV p.states.val ≠ [] := by
  intro X
  obtain ⟨O, pk, ref, l₀, k, l, r, hk, hb⟩ := api_blinds s g.twice g.hs (t := tg) (xs := [List.replicate 56 6])
    ⟨by decide, fun h => (by cases s <;> cases ht <;> cases h), (by cases s <;> cases ht <;> rfl), by simp⟩
  obtain ⟨x, hx, -⟩ := s.honestShape ht sh fun _ => 0
  have sr : short r.1 := by
    obtain ⟨ρ⟩ := X.refines O (X.hs O) X.twice
    obtain ⟨⟨_, _⟩, -, -, ⟨ck⟩⟩ := coupled_support (ρ.validate pk ref) hk
    obtain ⟨⟨_, _⟩, ho, -, ⟨e⟩⟩ := coupled_support (ρ.blind _ _ tg _ ck) hb
    exact e.1 ▸ ((X.brief O).mapLeak _).blind _ _ _ _ ho _ rfl
  replace hb : (l, some r) ∈ (((clip (X.code O)).blind k tg [List.replicate 56 6]).eval O).support := by
    rw [eval_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, hb, Prod.ext rfl (filter_fix (o := some r) (p := (short ·.1)) (by rintro _ ⟨⟩; exact sr))⟩
  obtain ⟨c, hc, e⟩ := (PMF.mem_support_map_iff ..).1 ((X.coins O).blind_law k tg _ ▸ hb)
  have lc := mem_bytes.1 hc
  have lr : (Final.kref s.C fun _ => 0).length < 256 := by simp [Final.kref]
  have a (t ls) : (X.coins O).ans X.hard (.oprf (.blind k tg (List.replicate 56 6))) (c ++ t, ls) = (some r, t, l :: ls) := by
    simp only [onTape, Coins.need, Coins.call, next, ← lc, List.append_assoc, List.take_left, List.drop_left, e]
    rfl
  obtain ⟨y, h', ey, ne⟩ := rekey_ok _ X.shapes _ lr hx k (((X.coins O).blind_short k tg _ c r (by rw [e]; rfl)).trans (by decide))
    (a (c ++ []) []) (a [] [l])
  let _ := X.hs O
  have w : WebIs ⟨fill 3 1, vecOf [named (Final.kref s.C fun _ => 0, k)], costs, fill 0 0⟩
      ⟨List.replicate 3 1, (Final.kref s.C fun _ => 0, k), [], ⟨19456, 2, 1⟩, []⟩ :=
    ⟨fill_val 3 1, by rw [vecOf_val (by simp)]; simp only [keysV, namedV, named, List.map, bV_buf (lr.trans (by decide))], rfl,
      fill_val 0 0, fill_small 0 0⟩
  obtain ⟨⟨m, p, z⟩, ec, v, wf, -⟩ := returns (X.spec O) (.rekey opened w opened_wf) (by
    simp only [openedV, opened, Option.map, fill_val 32 9, fill_val 8 5, fill_val 32 8, fill_val 56 6]; exact ey)
  exact ⟨O, _, _, _, m, p, z, h', w, opened_wf, by rw [hx]; rfl, ec, wf, by rw [← v] at ne; exact ne⟩

/-- `Carries` applies at the stores and clocks of `PremPw.carries`. -/
theorem carried (s : PwId) : ∃ (f : s.row.Follows) (g : Given), g.Shipped s.row.rust.id ∧ let X := s.row.pw f g
    let t i := (400000 + 1000 * i, 5000 + 1000 * i)
    X.Works [⟨19456, 2, 1⟩, ⟨2 ^ 16, 3, 4⟩] (fun O => Impl.Pw.ofTwo fun old new =>
        @YardStory.story (X.hs O).toHasher _ _ _ _ (X.host O) rate rates [9] t [1] [2] [3] [4] old new home)
      (Pw.ofTwo fun old new => Yard.story X.shapes (rateV rate) (ratesV rates) [9] t [1] [2] [3] [4] old new home.view) (1 / 2 ^ 66) := by
  obtain ⟨f, ⟨g, sh⟩, h⟩ := Claim.harden s
  obtain ⟨a, b, c, d, e, -⟩ := carries
  exact ⟨f, g, sh, ((h g).2.2 sh).2 _ _ rate rates [9] _ [1] [2] [3] [4] home a b (by decide) c d e (by simp)⟩

end Sylvanite.Witness.PremPwSuites
