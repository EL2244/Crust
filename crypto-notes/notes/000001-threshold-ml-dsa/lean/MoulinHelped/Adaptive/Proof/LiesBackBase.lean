import MoulinHelped.Adaptive.Proof.LiesBase
import MoulinHelped.Adaptive.Proof.SaneCurve
/-! # A miss that shows in a later state, read in an earlier one -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (stage back)
open MoulinHelped.Adaptive.Queue (Lie)
variable {G : Setup} {g : Oracles} {s s' : State G} {a a' : OnlineRun G} {d e : Transcript G} {c : ℕ}

theorem hit_congr {x log} {o o' : OutputShares} (h : Hit g d x log o) (e : ∀ x, x ≠ .pad → x ≠ .wideMask → x ≠ .part → o' x = o x) :
    Hit g d x log o' := by
  obtain ⟨S, key, K, ht, y, hy, c, hc, l⟩ := h
  refine ⟨S, key, K, ht, y, hy, c, hc, ?_⟩
  unfold Lie imaged macOf testShare maskedOf at l ⊢
  simpa only [fun τ => e (.nonce τ) nofun nofun nofun, fun τ => e (.cross τ) nofun nofun nofun, fun τ => e (.noise τ) nofun nofun nofun,
    e .key nofun nofun nofun, e .macKeys nofun nofun nofun, e .keyMask nofun nofun nofun] using l
theorem hit_stage {x log o} (h : Hit g d x log o) : 2 ≤ stage x := by
  obtain ⟨S, key, K, -, y, -, c, -, τ, -, l⟩ := h
  cases x <;> first | exact l.elim | simp [stage]
theorem back_pre (d : Transcript G) (k : ℕ) : (back d k).Pre d := by
  refine ⟨by simp [back], ?_⟩
  simp only [back, Transcript.upto, List.length_drop, Transcript.mk.injEq, true_and]
  rcases le_total k d.past.length with h | h
  · rw [Nat.sub_sub_self h]
  · rw [List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (by omega)]
theorem pre_back (h : d.Pre e) : d = back e (e.past.length - d.past.length) := h.2
theorem back_twice (d : Transcript G) (k n : ℕ) : back (back d k) n = back d (k + n) := by simp [back]
theorem back_on (a : OnlineRun G) (r : Broadcast G) (n : ℕ) : back (a.on r).transcript (n + 1) = back a.transcript n := rfl
theorem back_on_ne (a : OnlineRun G) (r : Broadcast G) (n : ℕ) : back (a.on r).transcript (n + 1) ≠ (a.on r).transcript := fun e => by
  have := congrArg (·.past.length) e
  simp only [back, OnlineRun.on, List.length_drop, List.length_cons] at this
  omega

/-- The two runs have one party and one session, and the same points but for the deposit. -/
def Alike (b b' : OnlineRun G) : Prop := b'.party = b.party ∧ b'.own.1 = b.own.1 ∧ ∀ x, x ≠ .part → b'.own.2 x = b.own.2 x
theorem Alike.refl (b : OnlineRun G) : Alike b b := ⟨rfl, rfl, fun _ _ => rfl⟩
/-- The points of each party that has entered stay. -/
def Stays (s s' : State G) : Prop := ∀ no j, (∃ b ∈ s.runs, b.party = j ∧ b.own.1 = no) → ∀ x, x ≠ .part → s'.sharesOf no j x = s.sharesOf no j x
theorem stays_of {L l : List (OnlineRun G)} (h : List.Forall₂ Alike s.runs L) (e : s'.runs = L ++ l) : Stays s s' := by
  intro no j hb x hx
  unfold State.sharesOf
  rw [e]
  clear e
  generalize s.runs = M at h hb
  induction h with
  | nil => obtain ⟨_, hb, -⟩ := hb; cases hb
  | @cons b b' M L k _ ih =>
    rw [List.cons_append, List.find?_cons, List.find?_cons, k.1, k.2.1]
    by_cases m : b.party = j ∧ b.own.1 = no
    · rw [decide_eq_true m]; exact k.2.2 x hx
    · rw [decide_eq_false m]
      obtain ⟨y, hy, my⟩ := hb
      exact ih ⟨y, (List.mem_cons.1 hy).resolve_left fun q => m (q ▸ my), my⟩
theorem alike_all (M : List (OnlineRun G)) : List.Forall₂ Alike M M := List.forall₂_same.2 fun b _ => .refl b
theorem alike_set : ∀ {M : List (OnlineRun G)} {c : ℕ}, M[c]? = some a → Alike a a' → List.Forall₂ Alike M (M.set c a')
  | b :: M, 0, h, k => by obtain rfl := Option.some.inj h; exact .cons k (alike_all M)
  | b :: M, c + 1, h, k => .cons (.refl b) (alike_set (M := M) (c := c) h k)
theorem set_last {β : Type} (l : List β) (x y : β) {n : ℕ} (h : n = l.length) : (l ++ [x]).set n y = l ++ [y] := by
  subst h; simp

section
variable [Bad]
theorem total_stays (N : Nice g s) (st : Stays s s') (ha : a ∈ s.runs) (up : a.party ∉ G.corrupt) (p : e.Pre a.transcript) (m : s.Marked a.party e)
    {t : Task G} (ht : t = a.transcript.task) (x : Output) (hx : x ≠ .part) : total s t a.own.1 x = total s' t a.own.1 x := by
  obtain ⟨-, -, -, en, -⟩ := N.fit a ha up e p m
  rw [p.t, ← ht] at en
  exact total_congr fun j hj => (st _ j (en j hj) x hx).symm
/-- The step and its marks are old. -/
theorem told_old (N : Nice g s) (st : Stays s s') (mono : ∀ j d, s.Marked j d → s'.Marked j d) (ha : a ∈ s.runs) (up : a.party ∉ G.corrupt)
    {post y pre} (hl : a.log = post ++ y :: pre) (p : d.Pre a.transcript) (len : pre.length = stage y.1.step) (m0 : s.Marked a.party d)
    (m1 : s.Marked a.party (back d pre.length)) (m2 : ¬ s'.Marked a.party (back d (pre.length + 1)))
    (hit : Hit g d y.1.step pre (total s' d.task a.own.1)) : Told g s :=
  ⟨a, ha, up, post, y, pre, d, hl, p, len, m0, m1, fun m => m2 (mono _ _ m),
    hit_congr hit fun x _ _ hx => total_stays N st ha up p m0 p.t x hx⟩
/-- A move that forms no message of round 2, 3 or 4. -/
theorem told_calm (N : Nice g s) (st : Stays s s') (mono : ∀ j d, s.Marked j d → s'.Marked j d)
    (new : ∀ j d, s'.Marked j d → s.Marked j d ∨ ∀ b ∈ s.runs, b.party = j → ¬ d.Pre b.transcript)
    (runs : ∀ b' ∈ s'.runs, b'.party ∉ G.corrupt → b'.log.length ≤ 1 ∨ (∀ d : Transcript G, d.Pre b'.transcript → ¬ s'.Marked b'.party d) ∨
      ∃ b ∈ s.runs, b.party = b'.party ∧ b.own.1 = b'.own.1 ∧ b.log = b'.log ∧
        ∀ d : Transcript G, d.Pre b'.transcript → s'.Marked b'.party d → d.Pre b.transcript) (h : Told g s') : Told g s := by
  obtain ⟨b', hb', up, post, y, pre, d, hl, p, len, m0, m1, m2, hit⟩ := h
  rcases runs b' hb' up with k | k | ⟨b, hb, e1, e2, e3, k⟩
  · have := hit_stage hit
    rw [hl, List.length_append, List.length_cons] at k
    omega
  · exact absurd m0 (k d p)
  have p' := k d p m0
  rw [← e1] at up m0 m1 m2
  rw [← e2] at hit
  exact told_old N st mono hb up (e3.trans hl) p' len ((new _ _ m0).resolve_right fun n => n b hb rfl p')
    ((new _ _ m1).resolve_right fun n => n b hb rfl ((back_pre ..).trans p')) m2 hit
end

/-- A further fall changes no secret. -/
theorem told_fall {z : Stand G} {j : Party G} (fit : G.Fit) (bears : G.Bears z.fallen) (may : z.May j) (N : @Nice G g (Bad.of z.fallen) z.s)
    (h : @Told G g (Bad.of (z.without j).fallen) (z.without j).s) : @Told G g (Bad.of z.fallen) z.s := by
  rw [Stand.fallen_without] at h
  obtain ⟨b', hb', up, post, y, pre, d, hl, p, len, m0, m1, m2, hit⟩ := h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb'
  rw [corrupt_of, mem_insert, not_or] at up
  have ne : a.party ≠ j := fun e => up.1 (by rw [if_pos e]; exact e)
  rw [if_neg ne] at up hl p m0 m1 m2 hit
  have up' : a.party ∉ @Setup.corrupt (Bad.of z.fallen) G := by rw [corrupt_of]; exact up.2
  obtain ⟨ok, old, hold, -, k, fits⟩ := @Nice.fit G g (Bad.of z.fallen) z.s N a ha up' d p m0
  have same (no i) : (z.without j).s.sharesOf no i = z.s.sharesOf no i := by
    unfold State.sharesOf
    show ((z.s.runs.map _).find? _).elim _ _ = _
    rw [List.find?_map]
    have : ∀ b : OnlineRun G, (if b.party = j then { b with wait := none, result := none } else b).party = b.party ∧
        (if b.party = j then { b with wait := none, result := none } else b).own = b.own := fun b => by split_ifs <;> exact ⟨rfl, rfl⟩
    simp only [comp_def, (this _).1, (this _).2]
    cases z.s.runs.find? _
    exacts [rfl, congrArg Prod.snd (this _).2]
  have at' (F : Finset (Party G)) (hF : G.Bears F) (sub : z.fallen ⊆ F) (x) (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) (h3 : x ≠ .part) :
      @secretOf (Bad.of F) G d.task.parties d.task.f (z.s.sharesOf a.own.1) x = curve d.task.f k 0 x := by
    let _ := Bad.of F
    rw [← secretOf_curve (fit.ok hF) ok old (v := fun i => curve d.task.f k (G.point i)) fun _ _ => rfl, hold]
    refine total_congr fun i hi => ?_
    rw [corrupt_of] at hi fits
    rw [fits i (sdiff_subset_sdiff subset_rfl sub hi) x h1 h2 h3]
    simp only [curve, Finset.sum_apply, Pi.smul_apply]
  refine ⟨a, ha, up', post, y, pre, d, hl, p, len, m0, m1, m2, hit_congr hit fun x h1 h2 h3 => ?_⟩
  unfold total
  rw [funext (same _), at' _ bears subset_rfl x h1 h2 h3, at' _ may.2 (subset_insert ..) x h1 h2 h3]
end MoulinHelped.Adaptive.Liar
