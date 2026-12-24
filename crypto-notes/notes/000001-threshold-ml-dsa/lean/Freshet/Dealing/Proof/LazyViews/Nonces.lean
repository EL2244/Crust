import Freshet.Dealing.Proof.LazyViews.Lots
import Freshet.Dealing.Proof.LazyViews.Steps
import ShortLived.Proof.Commit
/-! # The nonces go to the views game

The views game draws the nonces of a key at once, and the lazy game draws the first honest lot of each nonce in turn. The
bits of these lots may be drawn first (`firstLots_family`), and the sampler's law couples them with the views' nonces. Then
each target gets one opening on both sides, and the reduction's pad is the lazy game's, since rotations commute with the
public form. The other honest lots at the nonces' places are drawn alike on both sides. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ σ' : Joint G} {κ : Fin G.U} {π : Plan G}

/-! ## Loops and families of draws -/
section General
variable {α β ι κ' σ₁ σ₂ : Type}
private theorem forM_flatMap {M : Type → Type _} [Monad M] [LawfulMonad M] (l : List ι) (f : ι → List κ') (g : κ' → M Unit) :
    (l.flatMap f).forM g = l.forM fun i => (f i).forM g := by
  have app : ∀ l₁ l₂ : List κ', (l₁ ++ l₂).forM g = (l₁.forM g >>= fun _ => l₂.forM g) := by
    intro l₁ l₂
    induction l₁ with
    | nil => exact (pure_bind () fun _ => l₂.forM g).symm
    | cons x l₁ ih =>
      show (g x >>= fun _ => (l₁ ++ l₂).forM g) = ((g x >>= fun _ => l₁.forM g) >>= fun _ => l₂.forM g)
      rw [LawfulMonad.bind_assoc, ih]
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, app, ih]; rfl
private theorem forM_map' {M : Type → Type _} [Monad M] (l : List ι) (f : ι → κ') (g : κ' → M Unit) :
    (l.map f).forM g = l.forM fun i => g (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => show (g (f i) >>= fun _ => (l.map f).forM g) = _; rw [ih]; rfl
/-- Two loops on two states, step by step. -/
private theorem Cpl.loopP {K : ι → σ₁ → PMF σ₁} {K' : ι → σ₂ → PMF σ₂} (I : List ι → σ₁ → σ₂ → Prop)
    (step : ∀ i l s t, I (i :: l) s t → Cpl (I l) (K i s) (K' i t)) :
    ∀ l s t, I l s t → Cpl (I []) (loopP K l s) (loopP K' l t) := by
  intro l
  induction l with
  | nil => intro s t h; exact Cpl.pure h
  | cons i l ih => intro s t h; exact Cpl.bind (step i l s t h) fun s' t' e => ih s' t' e
/-- Independent draws, coupled place by place. -/
private theorem Cpl.each {n : ℕ} {Rel : Fin n → α → β → Prop} {p : Fin n → PMF α} {q : Fin n → PMF β}
    (h : ∀ i, Cpl (Rel i) (p i) (q i)) : Cpl (fun x y => ∀ i, Rel i (x i) (y i)) (each n p) (each n q) := by
  induction n with
  | zero => exact Cpl.pure fun i => i.elim0
  | succ n ih =>
    have e : ∀ {γ : Type} (p : Fin (n + 1) → PMF γ), Common.each (n + 1) p = (p 0).bind fun x =>
        (Common.each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons x w : Fin (n + 1) → γ) := fun _ => rfl
    rw [e p, e q]
    refine Cpl.bind (h 0) fun x y r => Cpl.bind (ih (Rel := fun j => Rel j.succ) fun j => h j.succ) fun w w' r' =>
      Cpl.pure fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact r
    · exact r' j
private theorem unif_snd [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β :=
  ext_mean fun g => by simp only [mean_map, mean_unif_prod, mean_const]
private theorem bind_map_bind_map {γ δ ε : Type} (p : PMF α) (q : α → PMF β) (f : α → β → γ) (g : γ → δ) (k : δ → PMF ε) :
    ((p.bind fun x => (q x).map (f x)).map g).bind k = p.bind fun x => (q x).bind fun y => k (g (f x y)) := by
  simp only [PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
end General

/-! ## Marks inside the loops -/
/-- The marks of the flags `R`, but that the nonces `nd` went to the views game, the nonces `pd` have their lots drawn and the
tables of the keys `tf` did not go. -/
private def nonceMarks (R : Sim G) (κ : Fin G.U) (nd pd : Fin G.V → Prop) (tf : Fin G.K → Prop) : Marks G :=
  { marksOf κ R with nd := nd, pd := pd, tf := tf, lf := False }
private theorem Link.remark {R : Sim G} {nd pd nd' pd' : Fin G.V → Prop} {tf tf' : Fin G.K → Prop}
    (h : Link κ (nonceMarks R κ nd pd tf) σ) (hnd : ∀ v, nd' v → nd v ∨ NonceOK σ κ v)
    (hpd : ∀ v, pd' v → pd v ∨ PlacesOK σ κ v) (htf : ∀ k, tf' k → tf k) : Link κ (nonceMarks R κ nd' pd' tf') σ :=
  ⟨h.tabs, h.fresh, h.draws, h.same, h.others, h.inv, h.votes, h.kd, h.kf, fun v e => (hnd v e).elim (h.nd v) id,
    fun v e => (hpd v e).elim (h.pd v) id, fun k e => h.tf k (htf k e), h.lf, h.sd, h.sf⟩
/-- A change of the flag of tables, of the views' corrupt shares of nonces and of the views game's nonces. -/
private theorem Link.nonceFrame (h : Link κ m σ) (tb : Fin G.U → Bool) (cn : Fin G.U → Fin G.V → G.C → Share G)
    (ns : ℕ → ℕ → Option (Views.Nonce G.views)) (htb : σ.R.tabled κ = true → tb κ = true)
    (hnd : ∀ v, m.nd v → cn κ v = σ.R.coinsN κ v ∧ ns (G.offset κ + keyOf v) = σ.VS.nonces (G.offset κ + keyOf v))
    (htf : ∀ k : Fin G.K, m.tf k → ns (G.offset κ + k) = σ.VS.nonces (G.offset κ + k))
    (others : ∀ τ, τ ≠ κ → Away τ σ
      { σ with R := { σ.R with tabled := tb, coinsN := cn }, VS := { σ.VS with nonces := ns } } := by intro τ e; (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)) :
    Link κ m { σ with R := { σ.R with tabled := tb, coinsN := cn }, VS := { σ.VS with nonces := ns } } := by
  refine ⟨⟨h.tabs.h, h.tabs.g, h.tabs.own, h.tabs.rest⟩, h.fresh,
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, h.draws.lotOp, h.draws.lotEq, h.draws.rows, h.draws.pre⟩,
    h.same, fun τ e => (h.others τ e).away (others τ e), h.inv,
    ⟨h.votes.v1, h.votes.v3, h.votes.tabs, h.votes.keys, fun l hl e => htb (h.votes.tabled l hl e)⟩,
    h.kd, h.kf, fun v e => ?_, h.pd, fun k e n => ?_, h.lf, fun e => ?_, fun e => ?_⟩
  · obtain ⟨π, nn, h1, h2, h3, h4⟩ := h.nd v e
    obtain ⟨e1, e2⟩ := hnd v e
    exact ⟨π, nn, h1, (congrFun e2 _).trans h2, h3.trans e1.symm, h4⟩
  · exact (congrFun (htf k e) n).trans (h.tf k e n)
  · obtain ⟨d, φ, ρ, w⟩ := h.sd e
    exact ⟨d, φ, ρ, w.held, w.locks, w.honest, w.corrupt, w.inbox, w.rows⟩
  · have w := h.sf e
    exact ⟨w.locks, w.rows, w.inbox, w.decoded⟩
/-- What the loops keep: the lazy game's processes and what was sent, and the reduction's flags. -/
private structure Frame (σ σ' : Joint G) : Prop where
  s : σ'.L.s = σ.L.s
  keyed : σ'.R.keyed = σ.R.keyed
  tabled : σ'.R.tabled = σ.R.tabled
  dealt : σ'.R.dealtV = σ.R.dealtV
private theorem Frame.refl (σ : Joint G) : Frame σ σ := ⟨rfl, rfl, rfl, rfl⟩
private theorem Frame.lot {σ'' : Joint G} {i : Party G} {b : Lot G} (f : Frame σ σ') (h : LotStep κ i b σ' σ'') : Frame σ σ'' :=
  ⟨(congrArg LState.s h.L).trans f.s, (congrArg Sim.keyed h.R).trans f.keyed, (congrArg Sim.tabled h.R).trans f.tabled,
    (congrArg Sim.dealtV h.R).trans f.dealt⟩

/-! ## The second loop: the other honest lots at the nonces' places -/
private theorem both_places (hG : G.Valid) {σ₀ : Joint G} (hkf : ∀ k, ¬ m.kf k) (hlf : ¬ m.lf) (h : Link κ m σ)
    (f : Frame σ₀ σ) (hπ : heldPlan σ₀.L.s κ = some π) {w : Fin G.K ⊕ Fin G.V} (hw : π.Uses w) :
    Both a σ (ensurePlaces κ a π w) (ensurePlacesV κ a π w) fun _ _ σ' => Link κ m σ' ∧ Frame σ₀ σ' ∧ Drawn σ' κ π w := by
  refine (Both.forM (fun l σ' => Link κ m σ' ∧ Frame σ₀ σ' ∧ ∀ i, i ∉ l → (π.place w i).1 ∉ G.C →
    σ'.L.lots κ (π.place w i).1 (π.place w i).2 ≠ none) ?_ (List.finRange G.D) σ
    ⟨h, f, fun i hi => absurd (List.mem_finRange i) hi⟩).mono fun _ _ σ' r => ⟨r.1, r.2.1, fun i => r.2.2 i (by simp)⟩
  rintro i l σ' ⟨h', f', dr⟩
  by_cases hC : (π.place w i).1 ∈ G.C
  · simp only [if_pos hC]
    refine Both.pure ⟨h', f', fun j hj hjC => dr j ?_ hjC⟩
    rintro (_ | ⟨_, e⟩)
    · exact hjC hC
    · exact hj e
  · simp only [if_neg hC]
    refine (both_ensureLot hG h' hC (fun k e => absurd e (hkf k)) fun e => absurd e hlf).mono ?_
    rintro - - σ'' ⟨h'', st⟩
    have hπ' : heldPlan σ'.L.s κ = some π := f'.s ▸ hπ
    obtain ⟨p1, p2, p3⟩ := h'.inv.plan_facts hG hπ'
    refine ⟨h'', f'.lot st, fun j hj hjC => ?_⟩
    by_cases e : π.place w j = π.place w i
    · obtain ⟨snt, hs, -⟩ := h'.inv.counted_sent hG p3 ((layout G hG π p1 p2 w hw).2 i).1 hC
      rw [e]; exact st.drawn (by simp [hs])
    · have ne : (κ, (π.place w j).1, (π.place w j).2) ≠ (κ, (π.place w i).1, (π.place w i).2) := fun e' =>
        e (Prod.ext (congrArg (·.2.1) e') (congrArg (·.2.2) e'))
      rw [st.other _ _ _ ne]
      refine dr j ?_ hjC
      rintro (_ | ⟨_, e'⟩)
      · exact e rfl
      · exact hj e'
/-- On the left alone, places whose honest lots are drawn are passed with no change. -/
private theorem left_places {w : Fin G.K ⊕ Fin G.V} (hd : Drawn σ κ π w) : Both a σ (ensurePlaces κ a π w) (pure ()) fun _ (_ : Unit) σ' => σ' = σ := by
  refine Both.forM_left (fun _ σ' => σ' = σ) ?_ (List.finRange G.D) σ rfl
  rintro i l σ' rfl
  by_cases hC : (π.place w i).1 ∈ G.C
  · simp only [if_pos hC]; exact Both.pure rfl
  · simp only [if_neg hC]
    unfold Both
    rw [runL_ensureLot_old _ (.inr (hd i hC))]
    exact Cpl.pure rfl

/-! ## The first loop: the targets -/
/-- The first honest place of nonce number `v`, within the supply. -/
private def tgt (π : Plan G) (v : Fin G.V) : Option (Fin G.D) := if v.val < π.size then firstHonest π (.inr v) else none
private theorem tgt_some {v : Fin G.V} {i0 : Fin G.D} (h : tgt π v = some i0) : v.val < π.size ∧ firstHonest π (.inr v) = some i0 := by
  unfold tgt at h; split_ifs at h with hv; exact ⟨hv, h⟩
/-- The lazy game's draw of the first honest lot of nonce number `v`. -/
private def firstLot (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (v : Fin G.V) : LM G Unit := if v.val < π.size then
    (match firstHonest π (.inr v) with
      | some i0 => let e := π.place (.inr v) i0; ensureLot κ a.2 e.1 e.2
      | none => pure ())
  else pure ()
private theorem firstLot_some {v : Fin G.V} {i0 : Fin G.D} (h : tgt π v = some i0) :
    firstLot κ a π v = ensureLot κ a.2 (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 := by
  obtain ⟨h1, h2⟩ := tgt_some h
  simp only [firstLot, if_pos h1, h2]
private theorem firstLot_none {v : Fin G.V} (h : tgt π v = none) : firstLot κ a π v = pure () := by
  unfold tgt at h
  unfold firstLot
  split_ifs at h ⊢ with hv
  · simp only [h]
  · rfl
/-- The same draw with the lot's bits given. -/
private def firstK (A : Mat) (κ : Fin G.U) (π : Plan G) (v : Fin G.V) (bits : G.Bits) (u : LState G × TabL G) :
    PMF (LState G × TabL G) :=
  match tgt π v with
  | some i0 => match u.1.sent κ (π.place (.inr v) i0).1 with
    | some snt => (unif Op).map fun op =>
      (writeOwn (.commit (κ, π.place (.inr v) i0) op) (sealedAs A snt (π.place (.inr v) i0).2 bits)
        (setLot κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 (bits, op) u.1),
        update u.2 (.draw (κ, π.place (.inr v) i0) 0) (some (bits, op)))
    | none => PMF.pure u
  | none => PMF.pure u
private theorem fresh_drawLot {L : LState G} {TL : TabL G} (h : Fresh L TL) (i : Party G) (b : Lot G) (y : G.Bits × Op)
    (z : Point G) (w : z.Ans) : Fresh (writeOwn z w (setLot κ i b y L)) (update TL (.draw (κ, i, b) 0) (some y)) := by
  refine ⟨h.pre, fun κ' i' b' e => ?_, fun κ' i' b' e => ?_, fun κ' i' hΛ e => ?_, fun κ' i' e => ?_⟩
  · have e' : (setLot κ i b y L).lots κ' i' b' = none := e
    have ne : (κ', i', b') ≠ (κ, i, b) := fun q => by
      obtain ⟨rfl, rfl, rfl⟩ : κ' = κ ∧ i' = i ∧ b' = b := by simpa using q
      simp [setLot_self] at e'
    rw [setLot_ne ne] at e'
    rw [update_of_ne (by simpa using ne)]; exact h.lot _ _ _ e'
  · rw [update_of_ne (by simp)]; exact h.seed _ _ _ e
  · rw [update_of_ne (by simp)]; exact h.master _ _ _ e
  · rw [update_of_ne (by simp)]; exact h.rows _ _ e
/-- Targets of different nonces are different lots. -/
private theorem tgt_ne (hG : G.Valid) (p1 : π.Ok) (p2 : π.deal.Ok) {v v' : Fin G.V} {i0 i0' : Fin G.D} (h : tgt π v = some i0)
    (h' : tgt π v' = some i0') (ne : v' ≠ v) :
    (κ, (π.place (.inr v') i0').1, (π.place (.inr v') i0').2) ≠ (κ, (π.place (.inr v) i0).1, (π.place (.inr v) i0).2) := by
  intro e
  have e' : π.place (.inr v') i0' = π.place (.inr v) i0 := Prod.ext (congrArg (·.2.1) e) (congrArg (·.2.2) e)
  have := ((layout G hG π p1 p2 (.inr v') (tgt_some h').1).2 i0').2.2.2 (.inr v) i0 (tgt_some h).1 e'
  exact ne (Sum.inr.inj this.1)
/-- **The bits of a key's targets may be drawn first.** -/
private theorem firstLots_family (hG : G.Valid) (p1 : π.Ok) (p2 : π.deal.Ok) (k : Fin G.K) {L : LState G} {TL : TabL G}
    (hF : Fresh L TL) (hl : ∀ n i0, tgt π (slotView k n) = some i0 →
      L.lots κ (π.place (.inr (slotView k n)) i0).1 (π.place (.inr (slotView k n)) i0).2 = none) :
    runL ((List.finRange G.L).forM fun n => firstLot κ a π (slotView k n)) L TL =
      (each G.L fun _ => unif G.Bits).bind fun B =>
        (loopP (fun n => firstK a.2 κ π (slotView k n) (B n)) (List.finRange G.L) (L, TL)).map fun u => (((), u.1), u.2) := by
  rw [runL_forM, loopP_family (fun _ => unif G.Bits) _ (fun n bits u => firstK a.2 κ π (slotView k n) bits u)
    (fun l u => Fresh u.1 u.2 ∧ l.Nodup ∧ ∀ n ∈ l, ∀ i0, tgt π (slotView k n) = some i0 →
      u.1.lots κ (π.place (.inr (slotView k n)) i0).1 (π.place (.inr (slotView k n)) i0).2 = none) ?_ ?_ _
      (List.nodup_finRange _) (L, TL) ⟨hF, List.nodup_finRange _, fun n _ => hl n⟩, PMF.map_bind]
  · rintro n l u ⟨f, -, fr⟩
    rcases ht : tgt π (slotView k n) with _ | i0
    · simp [firstLot_none ht, firstK, ht, PMF.pure_map]
    · rw [firstLot_some ht]
      rcases hs : u.1.sent κ (π.place (.inr (slotView k n)) i0).1 with _ | snt
      · rw [runL_ensureLot_old _ (.inl hs)]; simp [firstK, ht, hs, PMF.pure_map]
      · rw [runL_ensureLot_new f hs (fr n List.mem_cons_self i0 ht), unif_prod]
        simp only [firstK, ht, hs, PMF.map_bind, PMF.map_comp, Function.comp_def]
  · rintro n l u bits ⟨f, nd, fr⟩ u' hu'
    obtain ⟨hn, nd⟩ := List.nodup_cons.1 nd
    have same : u' = u → Fresh u'.1 u'.2 ∧ l.Nodup ∧ ∀ n ∈ l, ∀ i0, tgt π (slotView k n) = some i0 →
        u'.1.lots κ (π.place (.inr (slotView k n)) i0).1 (π.place (.inr (slotView k n)) i0).2 = none :=
      fun e => e ▸ ⟨f, nd, fun n' h' => fr n' (List.mem_cons_of_mem _ h')⟩
    rcases ht : tgt π (slotView k n) with _ | i0
    · simp only [firstK, ht, PMF.mem_support_pure_iff] at hu'; exact same hu'
    · rcases hs : u.1.sent κ (π.place (.inr (slotView k n)) i0).1 with _ | snt
      · simp only [firstK, ht, hs, PMF.mem_support_pure_iff] at hu'; exact same hu'
      · simp only [firstK, ht, hs, PMF.mem_support_map_iff] at hu'
        obtain ⟨op, -, rfl⟩ := hu'
        refine ⟨fresh_drawLot f _ _ _ _ _, nd, fun n' h' i0' ht' => ?_⟩
        have ne : slotView k n' ≠ slotView k n := fun e => hn ((slotView_inj e).2 ▸ h')
        exact (setLot_ne (tgt_ne hG p1 p2 ht ht' ne) _ _).trans (fr n' (List.mem_cons_of_mem _ h') i0' ht')

/-- The joint state from a state of the lazy side and one of the reduction's side. -/
private abbrev Joint.of (u : LState G × TabL G) (t : Sim G × World G) : Joint G := ⟨u.1, u.2, t.1, t.2.1, t.2.2⟩
/-- A nonce lot hides the public form of its image, which is the views game's form turned back. -/
private theorem content_nonce (A : Mat) {b : Lot G} (hb : ¬ b.val < G.ks) (g : ZMod 512) (y : Pair) :
    RangeKeys.content (G := G.toSetting) A b y = (0, rot (-g) (enc G.b (image A (rotP g y)))) := by
  rw [image_rotP, enc_rot, rot_neg_rot]
  exact if_neg hb
/-- **One nonce.** -/
private theorem cpl_nonceOne (hG : G.Valid) (h : Link κ m σ) (hkf : ∀ k, ¬ m.kf k) (hlf : ¬ m.lf)
    (hπ : heldPlan σ.L.s κ = some π) (v : Fin G.V) (hv : ¬ m.nd v) (bits : G.Bits) {nn : Views.Nonce G.views}
    (hn : σ.VS.nonces (G.offset κ + keyOf v) (v.val % G.L) = some nn) (hg : nn.g = firstRot π v)
    (ht : ∀ i0, tgt π v = some i0 → σ.L.lots κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 = none ∧
      nn.y = G.shape (π.place (.inr v) i0).2 bits) (x : Pad G.b × (G.C → Share G))
    (hx1 : x.1 = enc G.b (image a.2 (rotP nn.g nn.y))) (hx2 : nn.coins = x.2) :
    Cpl (fun u t => Link κ m (Joint.of u t) ∧ NonceOK (Joint.of u t) κ v ∧ Frame σ (Joint.of u t) ∧ t.2.1 = σ.VS ∧
        ∀ v' i0', v' ≠ v → tgt π v' = some i0' → u.1.lots κ (π.place (.inr v') i0').1 (π.place (.inr v') i0').2 =
          σ.L.lots κ (π.place (.inr v') i0').1 (π.place (.inr v') i0').2)
      (firstK a.2 κ π v bits (σ.L, σ.TL))
      ((runR a (nonceOne κ π v x) σ.R (σ.VS, σ.TV)).map
        fun r => (r.1.2, r.2)) := by
  obtain ⟨p1, p2, p3⟩ := h.inv.plan_facts hG hπ
  have h1 := h.nonceFrame σ.R.tabled (update σ.R.coinsN κ (update (σ.R.coinsN κ) v x.2)) σ.VS.nonces
    (fun e => e) (fun v' e => ⟨by
      have e2 : v' ≠ v := fun e2 => hv (e2 ▸ e)
      rw [update_self, update_of_ne e2], rfl⟩) fun _ _ => rfl
  have hc : x.2 = update σ.R.coinsN κ (update (σ.R.coinsN κ) v x.2) κ v := by rw [update_self, update_self]
  unfold nonceOne
  rw [runR_modify_bind]
  rcases htg : tgt π v with _ | i0
  · have hv' : ¬ v.val < π.size := fun e => by
      obtain ⟨i0, e'⟩ := firstHonest_exists hG p1 p2 (w := .inr v) e
      simp [tgt, e, e'] at htg
    simp only [if_neg hv', firstK, htg, runR_pure, PMF.pure_map]
    exact Cpl.pure ⟨h1, ⟨π, nn, hπ, hn, hx2.trans hc, fun e => absurd e hv'⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ _ => rfl⟩
  · obtain ⟨hv', hf⟩ := tgt_some htg
    obtain ⟨hl, hy⟩ := ht i0 htg
    have hC := firstHonest_honest hf
    have lay := (layout G hG π p1 p2 (.inr v) hv').2 i0
    obtain ⟨snt, hs, -⟩ := h.inv.counted_sent hG p3 lay.1 hC
    have hs' : σ.R.l.sent κ (π.place (.inr v) i0).1 = some snt := h.draws.sent ▸ hs
    have hb : ¬ (π.place (.inr v) i0).2.val < G.ks := fun e => by simpa using lay.2.2.1.1 e
    simp only [if_pos hv', hf, firstK, htg, hs]
    rw [runR_bind, runR_markTarget, PMF.bind_map, PMF.map_bind, ← unif_snd (α := G.Bits), PMF.map_comp, PMF.map]
    refine Cpl.bind_same _ fun y' => ?_
    simp only [Function.comp_def]
    rw [runR_getL_bind]
    have hs'' : (setLot κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 y' σ.R.l).sent κ (π.place (.inr v) i0).1 =
      some snt := hs'
    simp only [hs'', ownWrite_eq, runR_modifyL, PMF.pure_map]
    have h2 := h1.drawLot hG hC hl (bits, y'.2) y' rfl (.inr ⟨π, .inr v, i0, hπ, hv', hf, rfl⟩)
      (fun k e => absurd e (hkf k)) (fun e => absurd e hlf) (sealedAs a.2 snt (π.place (.inr v) i0).2 bits)
    have val : sealedAs a.2 snt (π.place (.inr v) i0).2 bits = (snt.cm (π.place (.inr v) i0).2,
        snt.bodies (π.place (.inr v) i0).2 - (0, rot (-(firstRot π v)) x.1)) := by
      rw [sealedAs, content_nonce a.2 hb nn.g, hx1, hy, hg]
    have h3 := h2.writeR (z := .commit (κ, (π.place (.inr v) i0).1, (π.place (.inr v) i0).2) y'.2) trivial
      (v := sealedAs a.2 snt (π.place (.inr v) i0).2 bits) (by simp [writeOwn])
    rw [← val]
    refine Cpl.pure ⟨h3, ⟨π, nn, hπ, hn, hx2.trans hc, fun _ => ⟨i0, (bits, y'.2), hf, setLot_self _ _, hy, ?_⟩⟩,
      ⟨rfl, rfl, rfl, rfl⟩, rfl, fun v' i0' ne ht' => setLot_ne (tgt_ne hG p1 p2 htg ht' ne) _ _⟩
    simp [hg, firstRot, hv', hf]

/-- The views game's state after it shows the nonces `ys` of key `κ'`. -/
private def tabledVS (VS : Views.State G.views) (κ' : ℕ) (g : Fin G.L → ZMod 512) (ys : Fin G.L → Pair)
    (cs : Fin G.L → G.C → Share G) : Views.State G.views :=
  { VS with nonces := update VS.nonces κ' fun n =>
      if h : n < G.L then some ⟨ys ⟨n, h⟩, g ⟨n, h⟩, cs ⟨n, h⟩⟩ else none }
private theorem hV_table (VS : Views.State G.views) (TV : TabV G) (κ' : ℕ) (g : Fin G.L → ZMod 512)
    (h1 : (VS.keys κ').isSome) (h2 : ∀ n, VS.nonces κ' n = none) :
    hV a (.table κ' g) (VS, TV) = (each G.L fun _ => G.nonce).bind fun ys =>
      (unif (Fin G.L → G.C → Share G)).map fun cs =>
        (some fun n => (enc G.b (image a.2 (rotP (g n) (ys n))), cs n), tabledVS VS κ' g ys cs, TV) := by
  rw [hV_eq]
  simp only [bareStep, Views.step, if_pos (And.intro h1 h2)]
  rw [lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun ys => ?_)
  rw [lawWith_sample_seq, PMF.map_bind]
  simp only [lawWith_pure, PMF.pure_map]
  rfl
private theorem runR_nonceKey (k : Fin G.K) (R : Sim G) (VS : Views.State G.views) (TV : TabV G)
    (h1 : (VS.keys (G.offset κ + k)).isSome) (h2 : ∀ n, VS.nonces (G.offset κ + k) n = none) :
    runR a (nonceKey κ π k) R (VS, TV) = (each G.L fun _ => G.nonce).bind fun ys =>
      (unif (Fin G.L → G.C → Share G)).bind fun cs => runR a ((List.finRange G.L).forM fun n => nonceOne κ π (slotView k n)
        (enc G.b (image a.2 (rotP (firstRot π (slotView k n)) (ys n))), cs n)) R
        (tabledVS VS (G.offset κ + k) (fun n => firstRot π (slotView k n)) ys cs, TV) := by
  unfold nonceKey
  rw [runR_bind, runR_liftV]
  erw [hV_table VS TV _ (fun n => firstRot π (slotView k n)) h1 h2]
  exact bind_map_bind_map _ _ _ _ _
/-- **The nonces of one key.** -/
private theorem both_nonceKey (hG : G.Fit) {R : Sim G} {σ₀ : Joint G} (hk : R.keyed κ = true) (k : Fin G.K) (ks : List (Fin G.K))
    (hks : k ∉ ks) (h : Link κ (nonceMarks R κ (fun v => keyOf v ∉ k :: ks) (fun _ => False) (· ∈ k :: ks)) σ)
    (f : Frame σ₀ σ) (hπ : heldPlan σ₀.L.s κ = some π)
    (hl : ∀ v i0, keyOf v ∈ k :: ks → tgt π v = some i0 →
      σ.L.lots κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 = none) :
    Both a σ ((List.finRange G.L).forM fun n => firstLot κ a π (slotView k n)) (nonceKey κ π k) fun _ _ σ' =>
      Link κ (nonceMarks R κ (fun v => keyOf v ∉ ks) (fun _ => False) (· ∈ ks)) σ' ∧ Frame σ₀ σ' ∧
      ∀ v i0, keyOf v ∈ ks → tgt π v = some i0 → σ'.L.lots κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 = none := by
  have hV' := hG.1
  have hπ' : heldPlan σ.L.s κ = some π := f.s ▸ hπ
  obtain ⟨p1, p2, p3⟩ := h.inv.plan_facts hV' hπ'
  have hkey : (σ.VS.keys (G.offset κ + k)).isSome := by
    obtain ⟨_, _, _, key, _, _, _, e, _⟩ := h.kd k hk
    simp [e]
  have hfree := h.tf k List.mem_cons_self
  unfold Both
  rw [firstLots_family hV' p1 p2 k h.fresh fun n i0 e => hl _ i0 (by simp [keyOf_slotView]) e,
    runR_nonceKey k _ _ _ hkey hfree]
  have cpl : Cpl (fun (B : Fin G.L → G.Bits) (ys : Fin G.L → Pair) => ∀ n, ∀ i0, tgt π (slotView k n) = some i0 →
      ys n = G.shape (π.place (.inr (slotView k n)) i0).2 (B n)) (each G.L fun _ => unif G.Bits)
      (each G.L fun _ => G.nonce) := by
    refine Cpl.each (Rel := fun n bits y => ∀ i0, tgt π (slotView k n) = some i0 →
      y = G.shape (π.place (.inr (slotView k n)) i0).2 bits) fun n => ?_
    rcases ht : tgt π (slotView k n) with _ | i0
    · exact Coupled.of_forall _ fun _ _ _ i0 e => by simp at e
    · have hb : ¬ (π.place (.inr (slotView k n)) i0).2.val < G.ks := fun e => by
        simpa using ((layout G hV' π p1 p2 (.inr (slotView k n)) (tgt_some ht).1).2 i0).2.2.1.1 e
      have law := hG.1.2.2.2.2.2.2.2.2.2.1 (π.place (.inr (slotView k n)) i0).2
      rw [if_neg hb] at law
      rw [← law]
      exact (Cpl.of_map_left _ _).mono fun bits y e i0' e' => by obtain rfl := Option.some.inj e'; exact e
  refine Cpl.bind cpl fun B ys hB => ?_
  refine Cpl.bind_right _ fun cs _ => ?_
  rw [runR_forM]
  refine Cpl.map ?_
  set g : Fin G.L → ZMod 512 := fun n => firstRot π (slotView k n) with hg
  set VS' := tabledVS σ.VS (G.offset κ + k) g ys cs with hVS
  have h0 : Link κ (nonceMarks R κ (fun v => keyOf v ∉ k :: ks) (fun _ => False) (· ∈ ks))
      (Joint.of (σ.L, σ.TL) (σ.R, VS', σ.TV)) := by
    have h' : Link κ (nonceMarks R κ (fun v => keyOf v ∉ k :: ks) (fun _ => False) (· ∈ ks)) σ :=
      h.remark (fun _ e => .inl e) (fun _ e => .inl e) fun _ e => List.mem_cons_of_mem _ e
    refine h'.nonceFrame σ.R.tabled σ.R.coinsN VS'.nonces (fun e => e) (fun v e => ⟨rfl, ?_⟩) (fun k' e => ?_)
      fun τ e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)
    · exact update_of_ne (fun e' => e ((key_index_inj (κ := κ) (k := keyOf v) (k' := k) e').symm ▸ List.mem_cons_self)) _ _
    · exact update_of_ne (fun e' => hks (key_index_inj (κ := κ) (k := k') (k' := k) e' ▸ e)) _ _
  refine (Cpl.loopP (fun l u t => l.Nodup ∧
      Link κ (nonceMarks R κ (fun v => keyOf v ∉ k :: ks ∨ (keyOf v = k ∧ ∀ n ∈ l, v ≠ slotView k n)) (fun _ => False)
        (· ∈ ks)) (Joint.of u t) ∧ Frame σ₀ (Joint.of u t) ∧ t.2.1 = VS' ∧
      ∀ v i0, (keyOf v ∈ ks ∨ ∃ n ∈ l, v = slotView k n) → tgt π v = some i0 →
        u.1.lots κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 = none) ?_ _ _ _
    ⟨List.nodup_finRange _, h0.remark (fun v e => .inl ?_) (fun _ e => .inl e) (fun _ e => e), ⟨f.s, f.keyed, f.tabled, f.dealt⟩,
      rfl, fun v i0 e => hl v i0 ?_⟩).mono ?_
  · rintro n l u t ⟨nd, hu, fu, hVS', fr⟩
    obtain ⟨hn, nd⟩ := List.nodup_cons.1 nd
    have hnn : (Joint.of u t).VS.nonces (G.offset κ + keyOf (slotView k n)) ((slotView k n).val % G.L) =
        some ⟨ys n, g n, cs n⟩ := by
      show t.2.1.nonces _ _ = _
      rw [hVS', keyOf_slotView, slotView_mod]
      simp [VS', tabledVS]
    refine (cpl_nonceOne hV' hu (fun k' e => by simp [nonceMarks, marksOf, hk] at e) (fun e => e)
      (fu.s ▸ hπ) (slotView k n) ?_ (B n) hnn rfl
      (fun i0 e => ⟨fr _ i0 (.inr ⟨n, List.mem_cons_self, rfl⟩) e, hB n i0 e⟩) _ rfl rfl).mono ?_
    · rintro (e | e)
      · exact e (by simp [keyOf_slotView])
      · exact e.2 n List.mem_cons_self rfl
    · rintro u' t' ⟨l1, l2, l3, l4, l5⟩
      refine ⟨nd, l1.remark (fun v e => ?_) (fun _ e => .inl e) (fun _ e => e),
        ⟨l3.s.trans fu.s, l3.keyed.trans fu.keyed, l3.tabled.trans fu.tabled, l3.dealt.trans fu.dealt⟩, l4.trans hVS',
        fun v i0 e ht => ?_⟩
      · by_cases hv : v = slotView k n
        · exact .inr (hv ▸ l2)
        · refine .inl (e.imp id fun e => ⟨e.1, fun n' hn' => ?_⟩)
          rcases List.mem_cons.1 hn' with rfl | hn'
          · exact hv
          · exact e.2 n' hn'
      · have hv : v ≠ slotView k n := by
          rintro rfl
          rcases e with e | ⟨n', hn', e⟩
          · exact hks (keyOf_slotView k n ▸ e)
          · exact hn ((slotView_inj e).2 ▸ hn')
        rw [l5 v i0 hv ht]
        exact fr v i0 (e.imp id fun ⟨n', hn', e⟩ => ⟨n', List.mem_cons_of_mem _ hn', e⟩) ht
  · rcases e with e | ⟨e1, e2⟩
    · exact e
    · obtain ⟨n, hn⟩ := exists_slotView v
      exact absurd (e1 ▸ hn) (e2 n (List.mem_finRange n))
  · rcases e with e | ⟨n, -, rfl⟩
    · exact List.mem_cons_of_mem _ e
    · simp [keyOf_slotView]
  · rintro u t ⟨-, l1, l2, -, l3⟩
    refine ⟨l1.remark (fun v e => .inl ?_) (fun _ e => .inl e) (fun _ e => e), l2, fun v i0 e => l3 v i0 (.inl e)⟩
    by_cases hv : keyOf v = k
    · exact .inr ⟨hv, by simp⟩
    · exact .inl fun e' => (List.mem_cons.1 e').elim hv e

/-! ## The step -/
/-- **Keys, then nonces.** -/
theorem noncesStep (hG : G.Fit) (hk : KeysStep G) : NoncesStep G := by
  intro a κ σ r
  have hV' := hG.1
  unfold ensureTabled
  refine (hk a κ σ r).bind ?_
  rintro - - σ₁ ⟨r₁, k₁, rd⟩
  unfold ensureNoncesAll
  refine Both.get_left (Both.get_right ?_)
  rw [← r₁.link.same.heldPlan κ]
  rcases hπ : heldPlan σ₁.L.s κ with _ | π
  · simp only [ite_self]
    exact Both.pure ⟨r₁, k₁, fun e => by simp [hπ] at e⟩
  show Both a σ₁ ((List.finRange G.V).forM (firstLot κ a π) >>= fun _ =>
    (List.finRange G.V).forM fun v => if v.val < π.size then ensurePlaces κ a π (.inr v) else pure ()) _ _
  have hkd : σ₁.R.keyed κ = true := rd (by simp [hπ])
  by_cases ht : σ₁.R.tabled κ = true
  · rw [if_pos ht]
    have dr : ∀ v, v.val < π.size → Drawn σ₁ κ π (.inr v) := fun v hv => by
      obtain ⟨π', e, d⟩ := r₁.link.pd v ht
      obtain rfl : π' = π := Option.some.inj (e.symm.trans hπ)
      exact d hv
    refine Both.left (Both.forM_left (fun _ σ' => σ' = σ₁) ?_ _ σ₁ rfl) ?_
    · rintro v l σ' rfl
      rcases htg : tgt π v with _ | i0
      · rw [firstLot_none htg]; exact Both.pure rfl
      · rw [firstLot_some htg]
        unfold Both
        rw [runL_ensureLot_old _ (.inr (dr v (tgt_some htg).1 i0 (firstHonest_honest (tgt_some htg).2)))]
        exact Cpl.pure rfl
    · rintro - σ' rfl
      refine (Both.forM_left (fun _ σ'' => σ'' = σ') ?_ _ σ' rfl).mono ?_
      · rintro v l σ'' rfl
        by_cases hv : v.val < π.size
        · rw [if_pos hv]; exact left_places (dr v hv)
        · rw [if_neg hv]; exact Both.pure rfl
      · rintro - - σ'' rfl
        exact ⟨r₁, k₁, fun _ => ht⟩
  rw [if_neg ht]
  have ht' : σ₁.R.tabled κ = false := by simpa using ht
  obtain ⟨p1, p2, p3⟩ := r₁.link.inv.plan_facts hV' hπ
  refine Both.modify_right ?_
  set σ₂ : Joint G := { σ₁ with R := { σ₁.R with tabled := update σ₁.R.tabled κ true } } with hσ₂
  have h₁ : Link κ (nonceMarks σ₁.R κ (fun v => keyOf v ∉ List.finRange G.K) (fun _ => False) (· ∈ List.finRange G.K)) σ₁ :=
    r₁.link.weaken (fun _ e => e) (fun _ e => e) (fun _ e => e) (fun v e => absurd (List.mem_finRange _) e)
      (fun _ e => False.elim e) (fun _ _ => ht') (fun e => False.elim e) (fun e => e) fun e => e
  have h₂ : Link κ (nonceMarks σ₁.R κ (fun v => keyOf v ∉ List.finRange G.K) (fun _ => False) (· ∈ List.finRange G.K)) σ₂ :=
    h₁.nonceFrame (update σ₁.R.tabled κ true) σ₁.R.coinsN σ₁.VS.nonces (fun _ => update_self ..) (fun _ _ => ⟨rfl, rfl⟩)
      fun _ _ => rfl
  have free : ∀ v i0, tgt π v = some i0 → σ₂.L.lots κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 = none := by
    intro v i0 e
    by_contra hne
    obtain ⟨d, hd, hb⟩ := r₁.link.lf ht' _ _ hne
    obtain rfl : d = π.deal := Option.some.inj (hd.symm.trans p3)
    exact hb _ (Plan.row_lt (tgt_some e).1 i0) rfl
  rw [finRange_views, forM_flatMap, ← finRange_views]
  simp only [forM_map']
  refine Both.bind (Both.forM (fun ks σ' => ks.Nodup ∧
      Link κ (nonceMarks σ₁.R κ (fun v => keyOf v ∉ ks) (fun _ => False) (· ∈ ks)) σ' ∧ Frame σ₂ σ' ∧
      ∀ v i0, keyOf v ∈ ks → tgt π v = some i0 → σ'.L.lots κ (π.place (.inr v) i0).1 (π.place (.inr v) i0).2 = none)
    ?_ _ σ₂ ⟨List.nodup_finRange _, h₂, Frame.refl _, fun v i0 _ e => free v i0 e⟩) ?_
  · rintro k ks σ' ⟨nd, l1, l2, l3⟩
    obtain ⟨hks, nd⟩ := List.nodup_cons.1 nd
    exact (both_nonceKey hG hkd k ks hks l1 l2 hπ l3).mono fun _ _ _ e => ⟨nd, e⟩
  rintro - - σ₃ ⟨-, l1, l2, -⟩
  refine (Both.forM (fun vs σ' =>
      Link κ (nonceMarks σ₁.R κ (fun _ => True) (· ∉ vs) (fun _ => False)) σ' ∧ Frame σ₂ σ') ?_ _ σ₃
    ⟨l1.remark (fun _ _ => .inl (by simp)) (fun v e => absurd (List.mem_finRange v) e) (fun _ e => False.elim e), l2⟩).mono ?_
  · rintro v vs σ' ⟨l1, l2⟩
    have up : ∀ σ'', Link κ (nonceMarks σ₁.R κ (fun _ => True) (· ∉ v :: vs) (fun _ => False)) σ'' → PlacesOK σ'' κ v →
        Link κ (nonceMarks σ₁.R κ (fun _ => True) (· ∉ vs) (fun _ => False)) σ'' := fun σ'' l ok =>
      l.remark (fun _ e => .inl e) (fun v' e => by
        by_cases hv : v' = v
        · exact .inr (hv ▸ ok)
        · exact .inl fun e' => (List.mem_cons.1 e').elim hv e) fun _ e => e
    by_cases hv : v.val < π.size
    · simp only [if_pos hv]
      refine (both_places (κ := κ) hV' (fun k' e => by simp [nonceMarks, marksOf, hkd] at e)
        (fun e => e) l1 l2 hπ (w := .inr v) hv).mono ?_
      rintro - - σ'' ⟨m1, m2, m3⟩
      exact ⟨up σ'' m1 ⟨π, m2.s ▸ hπ, fun _ => m3⟩, m2⟩
    · simp only [if_neg hv]
      exact Both.pure ⟨up σ' l1 ⟨π, l2.s ▸ hπ, fun e => absurd e hv⟩, l2⟩
  · rintro - - σ₄ ⟨l1, l2⟩
    have tb : ∀ κ', σ₄.R.tabled κ' = update σ₁.R.tabled κ true κ' := fun κ' => congrFun l2.tabled κ'
    have kd : σ₄.R.keyed = σ₁.R.keyed := l2.keyed
    have dl : σ₄.R.dealtV = σ₁.R.dealtV := l2.dealt
    have tT : σ₄.R.tabled κ = true := (tb κ).trans (update_self ..)
    have tF : ¬ σ₄.R.tabled κ = false := by simp [tT]
    refine ⟨⟨l1.weaken (fun _ e => e) (fun k e => (congrFun kd κ).symm.trans e) (fun k e => (congrFun kd κ).symm.trans e)
      (fun _ _ => trivial) (fun _ _ => List.not_mem_nil) (fun _ e => tF e) tF
      (fun ⟨v, e⟩ => ⟨v, (congrFun (congrFun dl κ) v).symm.trans e⟩)
      (fun e v => (congrFun (congrFun dl κ) v).symm.trans (e v)), fun _ => (congrFun kd κ).trans hkd, fun v v' e => ?_⟩,
      k₁.trans ⟨l2.s, fun κ' v e => dl ▸ e, fun κ' e => kd ▸ e, fun κ' e => ?_⟩, fun _ => tT⟩
    · rw [dl] at e ⊢; exact r₁.flags.dealt v v' e
    · rw [tb]
      by_cases e' : κ' = κ
      · subst e'; simp
      · rw [update_of_ne e']; exact e
end Freshet.Dealing.LazyViews
