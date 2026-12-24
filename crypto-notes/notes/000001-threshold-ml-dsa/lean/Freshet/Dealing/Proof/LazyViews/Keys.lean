import Freshet.Dealing.Proof.LazyViews.KeysBase
/-! # The step of keys

At the first step of a session that needs its keys, the lazy game draws the honest lots at the places of each key, and the
reduction gives each key to the views game. The views game's vector is coupled with the bits of the lazy game's lot at the
first honest place, and the offset makes the views game's key the claimed sum less the pads. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ τ : Joint G} {κ : Fin G.U} {k : Fin G.K} {π : Plan G}

/-- The lazy game's processes and the reduction's flags are those of `σ`. -/
structure Frame (σ σ' : Joint G) : Prop where
  s : σ'.L.s = σ.L.s
  keyed : σ'.R.keyed = σ.R.keyed
  tabled : σ'.R.tabled = σ.R.tabled
  dealtV : σ'.R.dealtV = σ.R.dealtV
theorem Frame.trans {σ' σ'' : Joint G} (h : Frame σ σ') (h' : Frame σ' σ'') : Frame σ σ'' :=
  ⟨h'.s.trans h.s, h'.keyed.trans h.keyed, h'.tabled.trans h.tabled, h'.dealtV.trans h.dealtV⟩
theorem LotStep.frame {i : Party G} {b : Lot G} {σ' : Joint G} (h : LotStep κ i b σ σ') : Frame σ σ' :=
  ⟨by rw [h.L], by rw [h.R], by rw [h.R], by rw [h.R]⟩
theorem LotStep.sent {i : Party G} {b : Lot G} {σ' : Joint G} (h : LotStep κ i b σ σ') : σ'.L.sent = σ.L.sent := by
  rw [h.L]

/-- Each drawn honest lot at a place of key `k` has an opening that gives its digest. -/
def Entries (σ : Joint G) (κ : Fin G.U) (π : Plan G) (k : Fin G.K) : Prop :=
  ∀ i, (π.place (.inl k) i).1 ∉ G.C → σ.L.lots κ (π.place (.inl k) i).1 (π.place (.inl k) i).2 ≠ none →
    ∃ op pad, σ.L.own (.commit (κ, π.place (.inl k) i) op) =
      some (π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2, pad)
/-- What holds in the loop over the places of key `k`, from the state `τ`. -/
structure Places (m : Marks G) (κ : Fin G.U) (π : Plan G) (k : Fin G.K) (τ : Joint G)
    (rest : List (Fin G.D)) (σ : Joint G) : Prop where
  link : Link κ m σ
  frame : Frame τ σ
  sent : σ.L.sent = τ.L.sent
  VS : σ.VS = τ.VS
  keep : ∀ i b, τ.L.lots κ i b ≠ none →
    σ.L.lots κ i b = τ.L.lots κ i b ∧ ∀ op, σ.L.own (.commit (κ, i, b) op) = τ.L.own (.commit (κ, i, b) op)
  entries : Entries σ κ π k
  done : ∀ i, i ∉ rest → (π.place (.inl k) i).1 ∉ G.C → σ.L.lots κ (π.place (.inl k) i).1 (π.place (.inl k) i).2 ≠ none

/-- The side conditions of a draw at a place of key `k`. -/
theorem place_free (hG : G.Valid) (I : Inv κ σ.L) (hp : heldPlan σ.L.s κ = some π) (hk : ¬ m.kf k) (i : Fin G.D) :
    (∀ k', m.kf k' → ∃ d, heldDeal σ.L.s κ = some d ∧ (π.place (.inl k) i).2 ≠ d.key (π.place (.inl k) i).1 k') ∧
    (m.lf → ∃ d, heldDeal σ.L.s κ = some d ∧ ∀ n < G.ny, (π.place (.inl k) i).2 ≠ d.kept (π.place (.inl k) i).1 n) := by
  obtain ⟨-, h2, h3⟩ := I.plan_facts hG hp
  refine ⟨fun k' hk' => ⟨_, h3, fun e => hk ?_⟩, fun _ => ⟨_, h3, fun n _ e => ?_⟩⟩
  · have : k = k' := (h2.2 _).2.1 e
    exact this ▸ hk'
  · have h4 := (h2.2 (π.Kd k i)).1 k
    have h5 := h2.kept_ge (π.Kd k i) n
    have e' : π.deal.key (π.Kd k i) k = π.deal.kept (π.Kd k i) n := e
    rw [e'] at h4; omega
/-- An honest dealer at a place of key `k` has dealt, with the deal's digests. -/
theorem place_sent (hG : G.Valid) (I : Inv κ σ.L) (hp : heldPlan σ.L.s κ = some π) {i : Fin G.D}
    (hi : (π.place (.inl k) i).1 ∉ G.C) :
    ∃ snt, σ.L.sent κ (π.place (.inl k) i).1 = some snt ∧ snt.cm = π.deal.cm (π.place (.inl k) i).1 := by
  obtain ⟨h1, h2, h3⟩ := I.plan_facts hG hp
  exact I.counted_sent hG h3 ((layout G hG π h1 h2 (.inl k) trivial).2 i).1 hi

/-- **The other lots at the places of a key**, drawn on both sides. -/
theorem both_places (hG : G.Valid) (h : Link κ m τ) (hp : heldPlan τ.L.s κ = some π) (hk : ¬ m.kf k)
    (he : Entries τ κ π k) :
    Both a τ (ensurePlaces κ a π (.inl k)) (ensurePlacesV κ a π (.inl k)) fun _ _ σ => Places m κ π k τ [] σ := by
  refine Both.forM (Places m κ π k τ) (fun j rest σ P => ?_) _ τ
    ⟨h, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ _ => ⟨rfl, fun _ => rfl⟩, he, fun i hi => absurd (List.mem_finRange i) hi⟩
  by_cases hj : (π.place (.inl k) j).1 ∈ G.C
  · simp only [if_pos hj]
    refine Both.pure ⟨P.link, P.frame, P.sent, P.VS, P.keep, P.entries, fun i hi hC => P.done i (fun e => ?_) hC⟩
    rcases List.mem_cons.1 e with rfl | e
    · exact hC hj
    · exact hi e
  · simp only [if_neg hj]
    have hp' : heldPlan σ.L.s κ = some π := P.frame.s ▸ hp
    obtain ⟨f1, f2⟩ := place_free (m := m) hG P.link.inv hp' hk j
    obtain ⟨snt, hs, hcm⟩ := place_sent hG P.link.inv hp' hj
    refine (both_ensureLot hG P.link hj f1 f2).mono fun _ _ σ' ⟨l', st⟩ => ?_
    have hd : σ'.L.lots κ (π.place (.inl k) j).1 (π.place (.inl k) j).2 ≠ none := st.drawn (by simp [hs])
    -- away from the label of the drawn lot nothing changes
    have away : ∀ e : Party G × Lot G, e ≠ π.place (.inl k) j → σ'.L.lots κ e.1 e.2 = σ.L.lots κ e.1 e.2 ∧
        ∀ op, σ'.L.own (.commit (κ, e) op) = σ.L.own (.commit (κ, e) op) := fun e ne =>
      ⟨st.other κ e.1 e.2 fun e' => ne (Prod.ext_iff.1 e').2,
        fun op => st.ownL _ fun op' e' => ne (Prod.ext_iff.1 (Point.commit.inj e').1).2⟩
    refine ⟨l', P.frame.trans st.frame, st.sent.trans P.sent, st.VS.trans P.VS, fun i b hb => ?_, fun i hC hl => ?_,
      fun i hi hC => ?_⟩
    · obtain ⟨k1, k2⟩ := P.keep i b hb
      by_cases e : (i, b) = π.place (.inl k) j
      · have : σ' = σ := st.old (by rw [← e, k1]; exact hb)
        rw [this]; exact ⟨k1, k2⟩
      · obtain ⟨a1, a2⟩ := away (i, b) e
        exact ⟨a1.trans k1, fun op => (a2 op).trans (k2 op)⟩
    · by_cases e : π.place (.inl k) i = π.place (.inl k) j
      · by_cases ho : σ.L.lots κ (π.place (.inl k) j).1 (π.place (.inl k) j).2 = none
        · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hd
          obtain ⟨pad, hpad⟩ := st.entry ho snt y hs hy
          rw [e]; exact ⟨y.2, pad, hcm ▸ hpad⟩
        · have : σ' = σ := st.old ho
          rw [this] at hl ⊢; exact P.entries i hC hl
      · obtain ⟨a1, a2⟩ := away _ e
        obtain ⟨op, pad, ho⟩ := P.entries i hC (a1 ▸ hl)
        exact ⟨op, pad, (a2 op).trans ho⟩
    · by_cases e : π.place (.inl k) i = π.place (.inl k) j
      · rw [e]; exact hd
      · have hij : i ≠ j := fun e' => e (e' ▸ rfl)
        rw [(away _ e).1]
        exact P.done i (fun e' => (List.mem_cons.1 e').elim hij hi) hC

/-- Each opening has a number. -/
theorem opAt_surjective : Surjective opAt := fun op => by
  refine ⟨(finFunctionFinEquiv fun i : Fin 17 => (⟨(op i).val, ZMod.val_lt _⟩ : Fin Common.q)).val, funext fun i => ?_⟩
  have e := finFunctionFinEquiv_symm_apply_val
    (finFunctionFinEquiv fun i : Fin 17 => (⟨(op i).val, ZMod.val_lt _⟩ : Fin Common.q)) i
  rw [Equiv.symm_apply_apply] at e
  rw [opAt, ← ZMod.natCast_mod, ← e]
  exact ZMod.natCast_zmod_val (n := Common.q) (op i)
/-- The joint state after the reduction's step for a key. -/
def Joint.keyed (σ : Joint G) (a : Rho × Mat) (κ : Fin G.U) (π : Plan G) (k : Fin G.K) (i0 : Fin G.D) (op0 : Op)
    (snt : Sent G) (sh : Pair) (co : G.C → Share G) : Joint G :=
  let l' := writeOwn (.commit (κ, π.place (.inl k) i0) op0)
    (snt.cm (π.place (.inl k) i0).2, snt.bodies (π.place (.inl k) i0).2 - (image a.2 sh, 0)) σ.R.l
  Joint.setKey { σ with R := { σ.R with l := l' } } κ k (keyOfDraw a (keyOffset σ.R.l κ π k i0 snt) sh co) co
/-- **After the views game's step, the key is linked.** -/
theorem link_keyed (hG : G.Valid) {i0 : Fin G.D} {y : G.Bits × Op} {snt : Sent G}
    (h : Link κ (m.except (.commit (κ, π.place (.inl k) i0) y.2)) σ) (hex : ∀ z, ¬ m.ex z)
    (hp : heldPlan σ.L.s κ = some π) (h0 : firstHonest π (.inl k) = some i0) (hk : ¬ m.kf k)
    (hn : σ.VS.keys (G.offset κ + k) = none) (hcm : snt.cm = π.deal.cm (π.place (.inl k) i0).1)
    (hy : σ.L.lots κ (π.place (.inl k) i0).1 (π.place (.inl k) i0).2 = some y)
    (ho : σ.L.own (.commit (κ, π.place (.inl k) i0) y.2) = some (sealedAs a.2 snt (π.place (.inl k) i0).2 y.1))
    (he : Entries σ κ π k) (hd : Drawn σ κ π (.inl k)) (co : G.C → Share G) :
    Link κ m (σ.keyed a κ π k i0 y.2 snt (G.shape (π.place (.inl k) i0).2 y.1) co) ∧
      KeyOK (σ.keyed a κ π k i0 y.2 snt (G.shape (π.place (.inl k) i0).2 y.1) co) κ k := by
  obtain ⟨h1, h2, h3⟩ := h.inv.plan_facts hG hp
  have hb : (π.place (.inl k) i0).2.val < G.ks := (h2.2 (π.Kd k i0)).1 k
  have hv : sealedAs a.2 snt (π.place (.inl k) i0).2 y.1 = (snt.cm (π.place (.inl k) i0).2,
      snt.bodies (π.place (.inl k) i0).2 - (image a.2 (G.shape (π.place (.inl k) i0).2 y.1), 0)) := by
    unfold sealedAs RangeKeys.content; rw [if_pos hb]
  rw [hv] at ho
  refine ⟨(h.writeR trivial ho).setKey hn hk _ co, π, i0, y, _, hp, h0, hy, update_self _ _ _, rfl, rfl, ?_, hd,
    fun i => if i = i0 then snt.bodies (π.place (.inl k) i0).2 - (image a.2 (G.shape (π.place (.inl k) i0).2 y.1), 0)
      else padAt σ.R.l κ π (π.place (.inl k) i), ?_, fun i => ?_⟩
  · show co = update σ.R.coinsK κ (update (σ.R.coinsK κ) k co) κ k
    rw [update_self, update_self]
  · show image a.2 (rotP 0 (G.shape (π.place (.inl k) i0).2 y.1)) + keyOffset σ.R.l κ π k i0 snt = _
    rw [← add_sum_erase _ _ (mem_univ i0)]
    beta_reduce
    rw [if_pos rfl, image_rotP, rot_zero, sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]]
    unfold keyOffset
    simp only [Prod.fst_sub]
    abel
  · beta_reduce
    by_cases e : i = i0
    · subst e
      rw [if_pos rfl]
      exact .inl ⟨y.2, hcm ▸ ho⟩
    · rw [if_neg e]
      have hne : π.place (.inl k) i ≠ π.place (.inl k) i0 := fun e' =>
        e (Plan.dealer_inj hG.2.2.2.1 h1 (.inl k) (congrArg Prod.fst e'))
      have eq : ∀ op, σ.L.own (.commit (κ, π.place (.inl k) i) op) = σ.R.l.own (.commit (κ, π.place (.inl k) i) op) :=
        fun op => h.tabs.own _ trivial fun e' =>
          e'.elim (hex _) fun e' => hne (Prod.ext_iff.1 (Point.commit.inj e').1).2
      unfold padAt
      split_ifs with hc
      · obtain ⟨x, hx, hd'⟩ := Option.map_eq_some_iff.1 (Nat.find_spec hc)
        refine .inl ⟨opAt (Nat.find hc), (eq _).trans ?_⟩
        rw [hx]; exact congrArg some (Prod.ext hd' rfl)
      · have none' : ∀ op pad, σ.L.own (.commit (κ, π.place (.inl k) i) op) ≠
            some (π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2, pad) := fun op pad e' => by
          obtain ⟨n, rfl⟩ := opAt_surjective op
          exact hc ⟨n, by rw [← eq, e']; rfl⟩
        refine .inr (.inr ⟨by_contra fun hC => ?_, none'⟩)
        obtain ⟨op, pad, e'⟩ := he i hC (hd i hC)
        exact none' op pad e'

/-- **One key.** -/
theorem both_keyOne (hG : G.Fit) (h : Link κ m σ) (hex : ∀ z, ¬ m.ex z) (hp : heldPlan σ.L.s κ = some π)
    (hf : KeyFree σ κ k) (hk : ¬ m.kf k) :
    Both a σ (ensureWhole κ a π (.inl k)) (keyOne a κ π k) fun _ _ σ' => Link κ m σ' ∧ KeyOK σ' κ k ∧ Frame σ σ' := by
  have hV := hG.1
  obtain ⟨h1, h2, h3⟩ := h.inv.plan_facts hV hp
  obtain ⟨i0, h0⟩ := firstHonest_exists hV h1 h2 (w := .inl k) trivial
  have hC := firstHonest_honest h0
  obtain ⟨snt, hs, hcm⟩ := place_sent hV h.inv hp hC
  have free : ∀ i, σ.L.lots κ (π.place (.inl k) i).1 (π.place (.inl k) i).2 = none := fun i => by
    by_contra hl
    obtain ⟨d, e1, e2⟩ := hf.2 _ _ hl
    obtain rfl : π.deal = d := Option.some.inj (h3.symm.trans e1)
    exact e2 rfl
  have hb : (π.place (.inl k) i0).2.val < G.ks := (h2.2 (π.Kd k i0)).1 k
  have law : (unif G.Bits).map (G.shape (π.place (.inl k) i0).2) = G.share := (hG.1.2.2.2.2.2.2.2.2.2.1 _).trans (if_pos hb)
  obtain ⟨f1, f2⟩ := place_free (m := m) hV h.inv hp hk i0
  rw [ensureWhole_some h0, keyOne_some h0]
  unfold Both
  rw [runL_bind, runR_bind, runL_ensureLot_new h.fresh hs (free i0), runR_markTarget, PMF.bind_map, PMF.bind_map]
  -- the views game's vector is drawn before the other lots
  let g (op0 : Op) (r : (Unit × Sim G) × World G) (sh : Pair) : PMF ((Unit × Sim G) × World G) :=
    if r.1.2.l.sent κ (π.place (.inl k) i0).1 = some snt ∧ r.2.1.keys (G.offset κ + k) = none then
      (unif (G.C → Share G)).map fun co =>
        let τ := (Joint.mk σ.L σ.TL r.1.2 r.2.1 r.2.2).keyed a κ π k i0 op0 snt sh co
        (((), τ.R), τ.VS, τ.TV)
    else runR a (keyTail κ π k i0 op0) r.1.2 r.2
  have early : ∀ (op0 : Op) (R : Sim G), runR a (ensurePlacesV κ a π (.inl k) >>= fun _ => keyTail κ π k i0 op0) R
      (σ.VS, σ.TV) = G.share.bind fun sh => (runR a (ensurePlacesV κ a π (.inl k)) R (σ.VS, σ.TV)).bind fun r =>
        g op0 r sh := fun op0 R => by
    rw [runR_bind]
    refine bind_draw_early _ _ _ _ fun r _ => ?_
    by_cases c : r.1.2.l.sent κ (π.place (.inl k) i0).1 = some snt ∧ r.2.1.keys (G.offset κ + k) = none
    · simp only [g, if_pos c]
      exact runR_keyTail hG r.1.2 r.2.1 r.2.2 op0 c.1 c.2
    · simp only [g, if_neg c, PMF.bind_const]
  simp only [Function.comp_def, early]
  refine cpl_target _ law _ _ fun y y' hy => ?_
  -- the target is drawn
  have l1 := h.drawLot hV hC (free i0) y y' hy (.inr ⟨π, .inl k, i0, hp, trivial, h0, rfl⟩) f1 f2
    (sealedAs a.2 snt (π.place (.inl k) i0).2 y.1)
  set τ : Joint G := { σ with
    L := writeOwn (.commit (κ, (π.place (.inl k) i0).1, (π.place (.inl k) i0).2) y.2)
      (sealedAs a.2 snt (π.place (.inl k) i0).2 y.1) (setLot κ (π.place (.inl k) i0).1 (π.place (.inl k) i0).2 y σ.L),
    TL := update σ.TL (.draw (κ, (π.place (.inl k) i0).1, (π.place (.inl k) i0).2) 0) (some y),
    R := { σ.R with l := setLot κ (π.place (.inl k) i0).1 (π.place (.inl k) i0).2 y' σ.R.l } } with hτ
  have t1 : τ.L.lots κ (π.place (.inl k) i0).1 (π.place (.inl k) i0).2 = some y := by
    simp only [τ, writeOwn, setLot, update_self]
  have t2 : τ.L.own (.commit (κ, π.place (.inl k) i0) y.2) = some (sealedAs a.2 snt (π.place (.inl k) i0).2 y.1) := by
    simp only [τ, writeOwn]; exact update_self (β := fun z : Point G => Option z.Ans) _ _ _
  have he : Entries τ κ π k := fun i _ hl => by
    by_cases e : i = i0
    · subst e; exact ⟨y.2, _, t2.trans (by rw [← hcm]; rfl)⟩
    · have hne : (π.place (.inl k) i).1 ≠ (π.place (.inl k) i0).1 := fun e' =>
        e (Plan.dealer_inj hV.2.2.2.1 h1 (.inl k) e')
      refine absurd ?_ hl
      simp only [τ, writeOwn, setLot, update_self, update_of_ne hne, free i]
  have c := both_places (a := a) (k := k) hV l1 hp hk he
  rw [← PMF.bind_pure (runL _ _ _)]
  refine Cpl.bind c fun r r' P => ?_
  obtain ⟨k1, k2⟩ := P.keep _ _ (by rw [t1]; simp)
  have s' : r.1.2.sent κ (π.place (.inl k) i0).1 = some snt := (congrFun (congrFun P.sent κ) _).trans hs
  have sR : r'.1.2.l.sent κ (π.place (.inl k) i0).1 = some snt := (congrFun (congrFun P.link.draws.sent κ) _).symm.trans s'
  have kn : r'.2.1.keys (G.offset κ + k) = none := (congrFun (congrArg Views.State.keys P.VS) _).trans hf.1
  simp only [g, if_pos (And.intro sR kn)]
  rw [PMF.map]
  refine Cpl.bind_right _ fun co _ => Cpl.pure ?_
  obtain ⟨q1, q2⟩ := link_keyed (σ := Joint.after r r') hV P.link hex (P.frame.s ▸ hp) h0 hk kn hcm (k1.trans t1)
    ((k2 _).trans t2) P.entries (fun i => P.done i List.not_mem_nil) co
  rw [hy]
  exact ⟨q1, q2, P.frame.s, P.frame.keyed, P.frame.tabled, P.frame.dealtV⟩

/-- With all its honest lots drawn, a key or nonce draws nothing. -/
theorem runL_ensureWhole_drawn {w : Fin G.K ⊕ Fin G.V} (hd : Drawn σ κ π w) :
    runL (ensureWhole κ a π w) σ.L σ.TL = PMF.pure (((), σ.L), σ.TL) := by
  have places : runL (ensurePlaces κ a π w) σ.L σ.TL = PMF.pure (((), σ.L), σ.TL) := by
    unfold ensurePlaces
    induction List.finRange G.D with
    | nil => rfl
    | cons i l ih =>
      refine (runL_bind σ.L σ.TL _ fun _ => l.forM _).trans ?_
      by_cases hi : (π.place w i).1 ∈ G.C
      · simp only [if_pos hi, runL_pure, PMF.pure_bind]; exact ih
      · simp only [if_neg hi, runL_ensureLot_old σ.TL (.inr (hd i hi)), PMF.pure_bind]; exact ih
  rcases h0 : firstHonest π w with _ | i0
  · unfold ensureWhole; rw [h0]; exact places
  · rw [ensureWhole_some h0, runL_bind, runL_ensureLot_old σ.TL (.inr (hd i0 (firstHonest_honest h0))), PMF.pure_bind]
    exact places

/-- The marks in the loop over the keys of session `κ`: the keys outside `done` went to the views game, and those in `rest`
did not. -/
def keyMarks (R : Sim G) (κ : Fin G.U) (done rest : List (Fin G.K)) : Marks G :=
  { marksOf κ R with kd := fun k' => k' ∉ done, kf := fun k' => k' ∈ rest }

theorem keysStep (hG : G.Fit) : KeysStep G := by
  intro a κ σ h
  have hV := hG.1
  unfold ensureKeysAll ensureKeyed
  refine Both.get_left (Both.get_right ?_)
  rw [← h.link.same.heldPlan κ]
  by_cases hk : σ.R.keyed κ = true
  · rw [if_pos hk]
    rcases hp : heldPlan σ.L.s κ with _ | π
    · exact Both.pure ⟨h, Kept.refl σ, fun _ => hk⟩
    · refine (Both.forM_left (fun _ σ' => σ = σ') (fun k l σ' e => ?_) _ σ rfl).mono fun _ _ σ' e => by
        subst e; exact ⟨h, Kept.refl σ, fun _ => hk⟩
      subst e
      obtain ⟨π', -, -, -, e1, -, -, -, -, -, -, hd, -⟩ := h.link.kd k hk
      obtain rfl : π = π' := Option.some.inj (hp.symm.trans e1)
      unfold Both
      rw [runL_ensureWhole_drawn hd]
      exact Cpl.pure rfl
  · rw [if_neg hk]
    have hk' : σ.R.keyed κ = false := by simpa using hk
    rcases hp : heldPlan σ.L.s κ with _ | π
    · exact Both.pure ⟨h, Kept.refl σ, fun e => by simp [hp] at e⟩
    · refine Both.modify_right ?_
      set σ1 : Joint G := { σ with R := { σ.R with keyed := update σ.R.keyed κ true } } with hσ1
      let I (rest : List (Fin G.K)) (σ' : Joint G) : Prop :=
        rest.Nodup ∧ Link κ (keyMarks σ.R κ rest rest) σ' ∧ Frame σ1 σ'
      have start : I (List.finRange G.K) σ1 :=
        ⟨List.nodup_finRange _, (h.link.setKeyed _).weaken (fun _ e => e) (fun k' e => absurd (List.mem_finRange k') e)
          (fun _ _ => hk') (fun _ e => e) (fun _ e => e) (fun _ e => e) id id id, rfl, rfl, rfl, rfl⟩
      refine (Both.forM I (fun k rest σ' ⟨nd, l, fr⟩ => ?_) _ σ1 start).mono fun _ _ σ' ⟨_, l, fr⟩ => ?_
      · obtain ⟨hkr, nd'⟩ := List.nodup_cons.1 nd
        have hf : KeyFree σ' κ k := l.kf k List.mem_cons_self
        have l' : Link κ (keyMarks σ.R κ (k :: rest) rest) σ' := l.weaken (fun _ e => e) (fun _ e => e)
          (fun _ e => List.mem_cons_of_mem _ e) (fun _ e => e) (fun _ e => e) (fun _ e => e) id id id
        refine (both_keyOne hG l' (fun _ e => e) (fr.s ▸ hp) hf hkr).mono
          fun _ _ σ'' ⟨q1, q2, q3⟩ => ⟨nd', ⟨q1.tabs, q1.fresh, q1.draws, q1.same, q1.others, q1.inv, q1.votes,
            fun k' e => ?_, q1.kf, q1.nd, q1.pd, q1.tf, q1.lf, q1.sd, q1.sf⟩, fr.trans q3⟩
        by_cases e' : k' = k
        · subst e'; exact q2
        · exact q1.kd k' fun hm => (List.mem_cons.1 hm).elim e' e
      · have kk : σ'.R.keyed = update σ.R.keyed κ true := fr.keyed
        have tt : σ'.R.tabled = σ.R.tabled := fr.tabled
        have dd : σ'.R.dealtV = σ.R.dealtV := fr.dealtV
        have now : σ'.R.keyed κ = true := by rw [kk]; exact update_self _ _ _
        have up : ∀ κ', σ.R.keyed κ' = true → σ'.R.keyed κ' = true := fun κ' e => by
          rw [kk]; by_cases e' : κ' = κ
          · subst e'; exact update_self _ _ _
          · rw [update_of_ne e']; exact e
        exact ⟨⟨l.weaken (fun _ e => e) (fun _ _ => List.not_mem_nil)
          (fun _ e => absurd (now.symm.trans e) (by simp))
          (fun _ e => (congrFun tt κ).symm.trans e) (fun _ e => (congrFun tt κ).symm.trans e)
          (fun _ e => (congrFun tt κ).symm.trans e) (fun e => (congrFun tt κ).symm.trans e)
          (fun ⟨v, e⟩ => ⟨v, (congrFun (congrFun dd κ) v).symm.trans e⟩)
          (fun e v => (congrFun (congrFun dd κ) v).symm.trans (e v)),
          fun _ => now, fun v v' e => dd ▸ h.flags.dealt v v' (dd ▸ e)⟩,
          ⟨fr.s, fun κ' v e => dd ▸ e, up, fun κ' e => tt ▸ e⟩, fun _ => now⟩
end Freshet.Dealing.LazyViews
