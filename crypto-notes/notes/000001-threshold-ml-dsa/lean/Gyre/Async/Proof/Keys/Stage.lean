import Gyre.Async.Proof.Count.Map
import Gyre.Async.Proof.Fallback.StageRows
import Gyre.Async.Proof.Keys.GoodSizes
import Gyre.Async.Proof.Keys.StageInside
import Gyre.Async.Proof.Keys.Trial
import Gyre.Async.Proof.Model.PlanBits
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {a : Foe L} {n : ℕ}
variable {σ σf : State ℕ (V L)}

theorem Env.good (hE : E.Fit) : (E.c ω).Good ∧ (E.c ω).BitsOk :=
  ⟨good_of_fit hE, Plan.bitsOk (fits_params E.p E.u ω.H ω.τ ω.υ ω.π _ E.dims (lies_inField _ _) (lies_inField _ _))⟩
theorem inside (hE : E.Fit) (n : ℕ) : Inside E ω (realAt E ω a n).st := inside_all hE n

theorem below_reply (x : Call₂ (V L)) (σ : State ℕ (V L)) : Below σ (realH E ω x σ).2 := by
  rcases x with (x | ⟨s, b, i, l, h, x⟩ | x | b) | x | ⟨x, v⟩
  · cases x <;> exact Below.refl σ
  · exact Below.refl σ
  · exact Below.refl σ
  · show Below σ (((E.p.move ω.τ ω.ς ((E.c ω).step .none) b σ).getD σ))
    cases hm : E.p.move ω.τ ω.ς ((E.c ω).step .none) b σ with
    | none => exact Below.refl σ
    | some σ' =>
      simp only [Setup.move, Option.filter_eq_some_iff, Option.bind_eq_some_iff] at hm
      obtain ⟨⟨b', -, hs⟩, -⟩ := hm
      exact below_step hs
  · exact Below.refl σ
  · exact Below.refl σ
theorem below_succ (n : ℕ) : Below (realAt E ω a n).st (realAt E ω a (n + 1)).st := by
  rcases stage_step (realH E ω) a .init n with e | ⟨x, k, -, e⟩
  · unfold realAt; rw [e]; exact Below.refl _
  · unfold realAt; rw [e]; exact below_reply x _
theorem below {j : ℕ} (h : j ≤ n) : Below (realAt E ω a j).st (realAt E ω a n).st := by
  induction h with
  | refl => exact Below.refl _
  | step _ ih => exact ih.trans (below_succ _)

theorem mem_used {s : Sd L} {st : Step} {pub : Pub ℕ (V L)} : (s, st, pub) ∈ used σ ↔ ∃ run, σ.Had (.used s st run pub) := by
  simp only [used, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, y, hy, e⟩
    split at e
    · cases e
      exact ⟨_, x, hx, hy⟩
    · cases e
  · rintro ⟨run, x, hx, hy⟩
    exact ⟨x, hx, _, hy, rfl⟩
theorem mem_pairs {z : Sd L × ℕ × ℕ} : z ∈ pairs E σ ↔ ∃ run pub, σ.Had (.used z.1 .coms run pub) ∧ z.2 ∈ E.p.kept z.1 pub := by
  simp only [pairs, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s, st, pub⟩, hu, hz⟩
    split at hz
    · rename_i e
      cases e
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      obtain ⟨run, h⟩ := mem_used.1 hu
      exact ⟨run, _, h, hy⟩
    · cases hz
  · rintro ⟨run, pub, h, hz⟩
    exact ⟨(z.1, .coms, pub), mem_used.2 ⟨run, h⟩, List.mem_map.2 ⟨z.2, hz, rfl⟩⟩
theorem made_mem (n : ℕ) : (made E ω a n).Nodup ∧ ∀ z, z ∈ made E ω a n ↔ z ∈ pairs E (realAt E ω a n).st := by
  induction n with
  | zero => exact ⟨List.nodup_nil, fun z => ⟨nofun, fun h => by
      obtain ⟨_, _, ⟨_, hx, _⟩, -⟩ := mem_pairs.1 h
      cases hx⟩⟩
  | succ n ih =>
    refine ⟨List.nodup_append.2 ⟨ih.1, (List.nodup_dedup _).filter _, fun y hy z hz e => ?_⟩, fun z => ?_⟩
    · exact of_decide_eq_true (List.mem_filter.1 hz).2 (e ▸ hy)
    · simp only [made, List.mem_append, List.mem_filter, decide_eq_true_eq]
      refine ⟨fun h => h.elim (fun h => ?_) And.left, fun h => (Classical.em _).imp_right fun k => ⟨h, k⟩⟩
      obtain ⟨run, pub, h1, h2⟩ := mem_pairs.1 ((ih.2 z).1 h)
      exact mem_pairs.2 ⟨run, pub, (below_succ n).had h1, h2⟩
theorem made_spec (hE : E.Fit) (n : ℕ) : (made E ω a n).Nodup ∧ (made E ω a n).length ≤ E.p.NC ∧
    (∀ z, z ∈ made E ω a n ↔ z ∈ pairs E (realAt E ω a n).st) ∧ ∀ j ≤ n, made E ω a j <+: made E ω a n := by
  refine ⟨(made_mem n).1, ?_, (made_mem n).2, fun j hj => ?_⟩
  · exact ((made_mem n).1.subperm fun z hz => ((made_mem n).2 z).1 hz).length_le.trans (inside (a := a) hE n).cap.2.2
  · induction hj with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem Inside.gate (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) {x} (hx : x ∈ σ.procs) {s j sh st run pub}
    (hl : (E.c ω).live x s = some (j, sh)) (hg : (E.c ω).gate .none x s st run = some pub ∨ x.startedOn s st run = some pub) :
    (run = 1 ∧ (E.c ω).Prescribed .none σ s st pub ∨ run = 2 ∧ (E.c ω).PrescribedM .none σ s st pub) ∧
      x.heldDec s (.deal 1) = some (.deal s 1 pub.deal) ∧
      (E.c ω).wires .none s pub ((E.c ω).myPt x s) = (E.c ω).wires .none s pub ((E.c ω).truePt s j) :=
  Rows.gate₂ (good_of_fit hE) (from_of_reach h.reach) hn hx hl hg
theorem Inside.bared (hE : E.Fit) (h : Inside E ω σ) : E.p.bared ω.τ σ = [] := by
  unfold Setup.bared
  refine List.flatMap_eq_nil_iff.2 fun y hy => ?_
  split
  · rename_i fr e
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro z hz hc
    obtain ⟨hc, hp⟩ : E.p.cor y.x.1 = true ∧ E.p.pair fr.sid z.2.1 z.2.2 := of_decide_eq_true hc
    obtain ⟨k1, k2, k3⟩ := Rows.frame_to_corrupt (good_of_fit hE) (from_of_reach h.reach) hy e hc
    have ph : ∀ {s : Sid ℕ (V L)} {i l : ℕ}, E.p.pair s i l → (E.c ω).honest s i = true ∧ (E.c ω).honest s l = true :=
      fun h => ⟨h _ (by simp), h _ (by simp)⟩
    obtain ⟨p1, p2⟩ := ph hp
    rcases List.mem_append.1 hz with hz | hz
    · split at hz
      · rw [List.mem_singleton.1 hz, k1] at p2
        cases p2
      · rename_i e'
        rw [List.mem_singleton.1 hz, k2 _ _ _ _ e'] at p1
        cases p1
      · cases hz
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hz
      obtain ⟨m1, m2⟩ := List.mem_filter.1 hlf
      rcases k3 lf m1 with k | k | k
      · have p3 := (ph ((of_decide_eq_true m2).resolve_left k.1)).1
        rw [k.2] at p3
        cases p3
      · rw [k] at p1
        cases p1
      · rw [k] at p2
        cases p2
  · rfl

theorem Inside.ranges (hE : E.Fit) (h : Inside E ω σ) {s} (hs : σ.Joined s) : Ranges E.p s := by
  obtain ⟨h1, h2, ho, -⟩ := Top.joinedOk _ (good_of_fit (ω := ω) hE) σ h.reach s hs
  simp only [Ctx.openOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨-, hB, -, -, -⟩ := hE.ok
  exact ranges_of h1 h2 ⟨ho.1.2, ho.2⟩ (degree_le _).2 hB
theorem dealt_eta {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
    {σ : State P A} (hG : c.Good) (hR : c.From .none σ) {x} (hx : x ∈ σ.procs) {s ks H} (hd : .dealt s ks H ∈ x.mem) :
    ∀ y ∈ H.prev, s.t - s.f ≤ y.eta := by
  obtain ⟨⟨ds, hh, e⟩, -⟩ := (Dealing.inv_reachF hG hR).facts x hx _ hd
  rw [e]
  intro y hy
  obtain ⟨⟨D, b⟩, hz, rfl⟩ := List.mem_map.1 hy
  have := (c.always_heldCountsF hG σ hR s (b + 1) D ⟨x, hx, hh b D (List.mem_zipIdx_iff_getElem?.1 hz)⟩).2
  show _ ≤ eta s (Ctx.counted .none s (b + 1) D)
  unfold eta
  omega
theorem Inside.sizes (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) {s} (hs : σ.Joined s) :
    (E.c ω).committeeOk s.committee ∧ (E.p.X (degree s.committee)).dim = E.p.counts.e s ∧ Luck.epsNum s.n s.f s.t * q ^ (16 - degree s.committee) ≤ E.p.eps ∧
    (∀ η, E.p.sizes.tau s η ≤ 64) ∧ (∀ i ks H, DealtBy σ s i ks H → (E.c ω).nmask s H.prev < 60) ∧
    (∀ η vals k, ((E.c ω).circ.prods s η vals k).length ≤ 64 * 88901) ∧
    ∀ s' r r', σ.Joined s' → attemptNo s r = attemptNo s' r' → s = s' ∧ r = r' := by
  have hG := good_of_fit (ω := ω) hE
  have hR := h.ranges hE hs
  refine ⟨(Top.joinedOk _ hG σ h.reach s hs).1, E.dims _, ?_, fun η => tau_eq E.p s η ▸ hR.tau η,
    fun i ks H ⟨x, hx, _, hd⟩ => hR.nmask _ _ _ _ _ _ (dealt_eta hG (from_of_reach h.reach) hx hd),
    fun η vals k => le_trans ?_ (hR.len η k), fun s' r r' hs' e => ?_⟩
  · obtain ⟨j, sh, x, hx, hj⟩ := hs
    exact h.committee _ ⟨x, hx, ((Basic.loc_reach _ σ h.reach x hx).1 _ hj).2.2.1⟩
  · show ((E.p.whole E.u ω.H).prods s η vals k).length ≤ _
    rw [prods_eq]
    split_ifs with hk
    · rw [len_sign E.p hk, tau_eq]
      exact Sg.prods_len k
    · rw [List.length_map]
      exact products_len E.p hk _ k
  · have e := Encodable.encode_injective (α := ℕ × List ℕ × ℕ) e
    simp only [Prod.mk.injEq] at e
    refine ⟨sid_of_heads hG h.reach hn _ s s' rfl hs hs' (code_inj e.1) ?_, e.2.2⟩
    refine List.map_injective_iff.2 code_inj ?_
    simpa only [List.map_map, Function.comp_def] using e.2.1

variable [Fintype L]
theorem mass_mono {X Y : Ω I → Prop} (h : ∀ ω, X ω → Y ω) : mass I X ≤ mass I Y :=
  mean_mono _ fun ω _ => ind_mono (h ω)
theorem mass_or (X Y : Ω I → Prop) : mass I (fun ω => X ω ∨ Y ω) ≤ mass I X + mass I Y := by
  unfold mass
  rw [← mean_add]
  refine mean_mono _ fun ω _ => ?_
  unfold ind
  by_cases hx : X ω <;> by_cases hy : Y ω <;> simp [hx, hy]
theorem mass_exists (n : ℕ) (X : ℕ → Ω I → Prop) :
    mass I (fun ω => ∃ j < n, X j ω) ≤ ∑ j ∈ Finset.range n, mass I (X j) := by
  induction n with
  | zero => simp [mass, ind]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (mass_mono fun ω (h : ∃ j < n + 1, X j ω) => ?_).trans ((mass_or _ _).trans (add_le_add ih le_rfl))
    obtain ⟨j, hj, hx⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact Or.inl ⟨j, hj, hx⟩
    · exact Or.inr hx
theorem win_split (test : Test) : mass I (fun ω => RealWin E ω a test n) ≤
    mass I (fun ω => RealWin E ω a test n ∧ Fine E ω a n) +
      ∑ j ∈ Finset.range n, mass I fun ω => Fine E ω a j ∧ ∃ x ∈ (realAt E ω a j).head, Hid E ω x := by
  refine (mass_mono fun ω h => ?_).trans ((mass_or _ _).trans (add_le_add le_rfl (mass_exists n _)))
  by_cases hc : ∃ j < n, ∃ x ∈ (realAt E ω a j).head, Hid E ω x
  · right
    classical
    let j := Nat.find hc
    have hj : j < n ∧ ∃ x ∈ (realAt E ω a j).head, Hid E ω x := Nat.find_spec hc
    refine ⟨j, hj.1, ⟨(below hj.1.le).noLuck' (h.choose_spec.2.1), fun i hi x hx hh => ?_⟩, hj.2⟩
    exact Nat.find_min hc hi ⟨lt_trans hi hj.1, x, hx, hh⟩
  · left
    simp only [not_exists, not_and] at hc
    exact ⟨h, h.choose_spec.2.1, fun j hj x hx hh => hc j hj x hx hh⟩
theorem mass_le {X Y : Ω I → Prop} (Φ : Ω I → Ω I) (hi : Set.InjOn Φ {ω | X ω}) (h : ∀ ω, X ω → Y (Φ ω)) :
    mass I X ≤ mass I Y :=
  Count.mean_le_of_injOn _ _ X Y Φ (fun x y hx hy e => hi hx hy e)
    (fun _ _ => le_of_eq (by rw [unif, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply])) h
end Gyre.Async.Coupling
