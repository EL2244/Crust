import Sylvanite.Proof.Math.Final.ClientClosed
import Sylvanite.Proof.Math.Final.UnlinkTape
import Sylvanite.Proof.Math.Final.Average
/-! UNLINK: in the exact simulated world the hidden place is named with probability at most `1/m`. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α σ : Type}
  {ok : (∀ q, R q) → Prop} {S : Scheme Q R Leak} {X : S.ClientSim}

/-- The challenger in front of the clients `h`. -/
noncomputable def unlinkC (h : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ))
    (D : Head → PMF Bytes) (n m : ℕ) : ∀ q : Unlink, Issued × σ → Comp Q R (q.Ans Leak × Issued × σ)
  | .load l, s => (fun o => (o.1, { s.1 with refs := s.1.refs ++ [o.1.2] }, o.2)) <$> h (.load l) s.2
  | .start k t c, s => coin (draws (D (s.1.refs.getD k none, t, c)) n) >>= fun xs => (fun o => (o.1,
      { s.1 with sessions := s.1.sessions ++ [((s.1.refs.getD k none, t, c), xs)] }, o.2)) <$>
      h (.start k t xs) s.2
  | .finish j r, s => (fun o => ((o.1.1, o.1.2.isSome),
      if o.1.2.isSome then { s.1 with outs := Function.update s.1.outs j o.1.2 } else s.1, o.2)) <$>
      h (.finish j r) s.2
  | .show j, s => .pure <| if s.1.Open n j then
      (some (s.1.token n j), { s.1 with shown := j :: s.1.shown }, s.2) else (none, s)
  | .challenge j js, s => if ¬ s.1.Ready n m j (j :: js) then .pure ([], s) else
      (fun p => ((p.1 :: p.2).map (s.1.token n),
        { s.1 with shown := j :: js ++ s.1.shown, hidden := some p.1 }, s.2)) <$> coin (pick j js)

theorem serve_unlink {β} (h : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ)) (D n m)
    (A : M.Adv Unlink (Unlink.Ans Leak) α) (s : σ) (f : α × Issued → β) :
    Prod.fst <$> serve h (f <$> wrap (unlink D n m) A {}) s =
      (fun o => f (o.1, o.2.1)) <$> serve (unlinkC h D n m) A ({}, s) := by
  rw [serve_map, serve_wrap_of _ h (unlinkC h D n m)]
  · simp
  · rintro (l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩) s <;> simp only [unlink, unlinkC, loadRef]
    · simp
    · simp
    · simp
    · split_ifs <;> rfl
    · split_ifs
      · simp
      · rfl

section worlds
variable (X) (H : ∀ q, R q) (lim : ℕ∞) (D : Head → PMF Bytes) (n m : ℕ) (len : Head → ℕ)

/-- The token for the input `x` under a reference and a tag. -/
noncomputable def tok (c : SimCanon X) (hd : Head) (x : Bytes) : Token :=
  (x, (hd.1.bind (c.tbl.lookup ·)).elim [] fun k => fnAt X H k.2 X.one hd.2.1 x)

abbrev Late := (Issued × SimCanon X) × List ℕ

/-- Sessions run on blanks. -/
noncomputable abbrev onBlanks := 
  unlinkC (simCanon X true lim) (fun hd => PMF.pure (List.replicate (len hd) 0)) n m

def shownOne (z : Late X) (j : ℕ) : Late X := (({ z.1.1 with shown := j :: z.1.1.shown }, z.1.2), z.2)
def asked (z : Late X) (j : ℕ) (js : List ℕ) : Late X :=
  (({ z.1.1 with shown := j :: js ++ z.1.1.shown, hidden := some 0 }, z.1.2), j :: js)
noncomputable def tokAt (z : Late X) (j : ℕ) := tok X H z.1.2 (z.1.1.head n j)

/-- Inputs are drawn when a token is shown. The list holds the places of the challenge. -/
noncomputable def lateDraw : ∀ q : Unlink, Late X → Comp Q R (q.Ans Leak × Late X)
  | .show j, z => if z.1.1.Open n j then
      (fun xs => (some (tokAt X H n z j xs), shownOne X z j)) <$> coin (D (z.1.1.head n j))
      else .pure (none, z)
  | .challenge j js, z => if ¬ z.1.1.Ready n m j (j :: js) then .pure ([], z) else
      (fun xss => (xss.map (tokAt X H n z j), asked X z j js)) <$>
        coin (draws (D (z.1.1.head n j)) (js.length + 1))
  | q, z => (fun o => (o.1, o.2, z.2)) <$> onBlanks X lim n m len q z.1

abbrev Tape := List Bytes × Option ℕ

/-- Inputs are drawn at the start, and replaced when a token is shown. -/
noncomputable def taped : ∀ q : Unlink, Late X × Tape → Comp Q R (q.Ans Leak × Late X × Tape)
  | .show j, (z, x) => if z.1.1.Open n j then
      (fun o => (some (tokAt X H n z j o.1), shownOne X z j, o.2, x.2)) <$>
        coin (take (D (z.1.1.head n j)) j x.1)
      else .pure (none, z, x)
  | .challenge j js, (z, x) => if ¬ z.1.1.Ready n m j (j :: js) then .pure ([], z, x) else
      coin (pick j js) >>= fun p => (fun o => (o.1.map (tokAt X H n z j), asked X z j js, o.2,
        some p.1)) <$> coin (takes (D (z.1.1.head n j)) (p.1 :: p.2) x.1)
  | .start k t c, (z, x) => coin (draws (D (z.1.1.refs.getD k none, t, c)) n) >>= fun xs =>
      (fun o => (o.1, (o.2, z.2), x.1 ++ xs, x.2)) <$> onBlanks X lim n m len (.start k t c) z.1
  | q, (z, x) => (fun o => (o.1, (o.2, z.2), x)) <$> onBlanks X lim n m len q z.1

noncomputable def hid : List ℕ → PMF (Option ℕ)
  | [] => PMF.pure none
  | j :: js => (pick j js).map (some ·.1)

noncomputable def fill (z : Late X) : PMF Tape :=
  (indep D ((z.1.1.sessions.map Prod.fst).flatMap (List.replicate n))).bind fun l => (hid z.2).map (l, ·)

omit X in
theorem comm_map {β γ δ : Type} (p : PMF β) (κ : PMF γ) (f : β → γ → δ) :
    (p.bind fun a => κ.map (f a)) = κ.bind fun x => p.map (f · x) := PMF.bind_comm ..

omit X in
theorem draws_pure {β : Type} (b : β) (n) : draws (PMF.pure b) n = PMF.pure (List.replicate n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [draws, ih, PMF.pure_map, List.replicate_succ]

omit X in
theorem law_at {n} (hn : 0 < n) (u : Issued) (p a)
    (h : ((u.sessions.map Prod.fst).flatMap (List.replicate n))[p]? = some a) : a = u.head n p := by
  rw [getElem?_flat hn, List.getElem?_map] at h
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
  simp [Issued.head, e]

theorem late_taped (hn : 0 < n) (q) (z : Late X) :
    ((lateDraw X H lim D n m len q z).eval H).bind (fun o => (fill X D n o.2).map fun x => (o.1, o.2, x)) =
      (fill X D n z).bind fun x => (taped X H lim D n m len q (z, x)).eval H := by
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩ <;> simp only [lateDraw, taped]
  · simp only [unlinkC, eval_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
    exact comm_map _ (fill X D n z) _
  · simp only [unlinkC, eval_map, eval_bind, eval_coin, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, fill, List.map_append, List.map_singleton, List.flatMap_append,
      List.flatMap_singleton, indep_append, PMF.bind_bind, PMF.map_bind, draws_pure]
    rw [PMF.bind_comm]
    congr; funext l
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    congr; funext xs
    exact PMF.bind_comm ..
  · simp only [unlinkC, eval_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine Eq.trans ?_ (comm_map ..)
    congr; funext o
    congr 1
    split_ifs <;> rfl
  · split_ifs
    · have := congrArg (PMF.bind · fun o => (hid z.2).map fun i =>
        ((some (tokAt X H n z j o.1), shownOne X z j, o.2, i) : Option Token × _ × Tape))
        (indep_take _ D _ j fun a h => congrArg D (law_at hn z.1.1 j a h))
      simp only [eval_map, eval_coin, fill, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp,
        Function.comp_def] at this ⊢
      refine this.symm.trans ?_
      congr; funext l
      exact PMF.bind_comm ..
    · simp only [eval_pure, PMF.pure_bind]; rfl
  · split_ifs with g
    · simp only [eval_map, eval_bind, eval_coin, fill, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
        PMF.map_comp, Function.comp_def, PMF.bind_const, asked, hid]
      conv_rhs => rw [PMF.bind_comm]
      refine Eq.trans ?_ (bind_congr_support _ fun p hp => (congrArg (PMF.map fun o =>
        ((o.1.map (tokAt X H n z j), asked X z j js, o.2, some p.1) : List Token × _ × Tape))
        (indep_takes _ D _ (p.1 :: p.2) fun i hi a h => congrArg D ((law_at hn z.1.1 i a h).trans
          (g.2.2.2 i ((pick_perm hp).subset hi)).2))).symm.trans (PMF.map_bind ..))
      refine Eq.trans ?_ (bind_congr_support _ fun p hp => by rw [← (pick_perm hp).symm.length_eq])
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, List.length_cons]
      conv_rhs => rw [PMF.bind_comm]
      congr; funext xss
      exact PMF.bind_comm ..
    · simp only [eval_pure, PMF.pure_bind]; rfl

theorem late_inv (q) (z : Late X) (h : z.2.Nodup ∧ (z.2 = [] ∨ m ≤ z.2.length)) (o)
    (ho : May H (lateDraw X H lim D n m len q z) o) : o.2.2.Nodup ∧ (o.2.2 = [] ∨ m ≤ o.2.2.length) := by
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩ <;> simp only [lateDraw, May] at ho
  iterate 3
    rw [eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho; exact h
  · split_ifs at ho
    · rw [eval_map, PMF.mem_support_map_iff] at ho
      obtain ⟨_, -, rfl⟩ := ho; exact h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho; exact h
  · split_ifs at ho with c
    · rw [eval_map, PMF.mem_support_map_iff] at ho
      obtain ⟨_, -, rfl⟩ := ho; exact ⟨c.2.2.1, .inr c.2.1⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho; exact h

theorem hid_le {l : List ℕ} (h : l.Nodup ∧ (l = [] ∨ m ≤ l.length)) (a : ℕ) :
    Pr (hid l) (· = some a) ≤ (m : ℝ≥0∞)⁻¹ := by
  cases l with
  | nil => simp [hid]
  | cons j js =>
    rw [hid, Pr_map]
    simp only [Option.some.injEq]
    exact (pick_le h.1 a).trans (ENNReal.inv_le_inv.2 (by exact_mod_cast h.2.resolve_left (by simp)))

/-- The game on drawn inputs and the game on blanks with a tape. -/
structure Taped (s : Issued × SimCanon X) (w : Late X × Tape) : Prop where
  twin : Twin H s.2 w.1.1.2
  refs : s.1.refs = s.2.refs
  refs' : w.1.1.1.refs = s.1.refs
  heads : w.1.1.1.sessions.map Prod.fst = s.1.sessions.map Prod.fst
  len : s.1.sessions.length = s.2.sessions.length
  len' : w.2.1.length = s.1.sessions.length * n
  size : ∀ x ∈ s.1.sessions, x.2.length = n
  tape : ∀ p ∉ s.1.shown, w.2.1[p]? = s.1.sessions[p / n]?.bind (·.2[p % n]?)
  shown : w.1.1.1.shown = s.1.shown
  outs : ∀ j, (w.1.1.1.outs j).isSome = (s.1.outs j).isSome
  hidden : w.2.2 = s.1.hidden
  flag : w.1.1.1.hidden.isNone = s.1.hidden.isNone
  exact : Exact H s.2 s.1.outs
  link : ∀ j a, info s.2 j = some a → ∃ ρ pk c,
    s.1.sessions[j]? = some ((some ρ, a.2.1, c), a.2.2) ∧ s.2.tbl.lookup ρ = some (pk, a.1)

variable {X H lim D n m len} {s : Issued × SimCanon X} {w : Late X × Tape}

theorem Taped.head (h : Taped X H n s w) (j) :
    w.1.1.1.head n j = s.1.head n j := by
  have := congrArg (·.getD (j / n) (default : Head × List Bytes).1) h.heads
  simpa only [List.getD_map, Issued.head] using this

theorem Taped.open (h : Taped X H n s w) (j) : w.1.1.1.Open n j ↔ s.1.Open n j := by
  rw [Issued.Open, Issued.Open, h.outs, h.shown]

theorem Taped.ready (h : Taped X H n s w) (j js) : 
    w.1.1.1.Ready n m j js ↔ s.1.Ready n m j js := by
  simp only [Issued.Ready, h.flag, h.open, h.head]

theorem Taped.token (hn : 0 < n) (h : Taped X H n s w) {i j} (o : s.1.Open n i)
    (e : s.1.head n i = s.1.head n j) :
    w.2.1[i]? = some (s.1.token n i).1 ∧ tokAt X H n w.1 j (s.1.token n i).1 = s.1.token n i := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 o.1
  obtain ⟨a, ha, rfl⟩ := h.exact _ v hv
  obtain ⟨ρ, pk, c, e1, e2⟩ := h.link _ a ha
  have g : s.1.sessions.getD (i / n) default = ((some ρ, a.2.1, c), a.2.2) := by simp [e1]
  have lt : i % n < a.2.2.length :=
    (Nat.mod_lt i hn).trans_eq (h.size _ (List.mem_of_getElem? e1)).symm
  refine ⟨by rw [h.tape i o.2, e1, Issued.token, g]; simp [lt], ?_⟩
  rw [tokAt, h.head, ← e, Issued.token, Issued.head, g, hv, tok, ← h.twin.tbl]
  simp [e2, exactOut, lt]

theorem taped_step (hn : 0 < n) (hX : SimLaws X H)
    (hD : ∀ hd, ∀ x ∈ (D hd).support, x.length = len hd) (q) (s w) (h : Taped X H n s w) : Lift (fun o o' => o.1 = o'.1 ∧ Taped X H n o.2 o'.2) 0
      ((unlinkC (simCanon X true lim) D n m q s).eval H) ((taped X H lim D n m len q w).eval H) := by
  obtain ⟨u, c⟩ := s
  obtain ⟨⟨⟨u', c'⟩, cand⟩, tape, hd⟩ := w
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩ <;> simp only [unlinkC, taped]
  · simp only [eval_map, PMF.map_comp]
    refine Lift.map_iff ((twin_load l h.twin).mono_support ?_)
    rintro o mo o' - ⟨e, tw, e1, e2, e3⟩
    have gi : ∀ j, info o.2 j = info c j := fun j => by rw [info, e2]; rfl
    have tb : c.tbl <+: o.2.tbl := by
      cases l <;> simp only [simCanon, canon] at mo
      · rw [eval_map, PMF.mem_support_map_iff] at mo
        obtain ⟨_, -, rfl⟩ := mo; simp
      · split_ifs at mo
        · rw [eval_map, PMF.mem_support_map_iff] at mo
          obtain ⟨_, -, rfl⟩ := mo; simp
        · obtain rfl := (PMF.mem_support_pure_iff ..).1 mo; simp
    refine ⟨e, { h with
      twin := tw, refs := by rw [e1, ← h.refs], refs' := by simp [← e, show u'.refs = u.refs from h.refs']
      len := e2 ▸ h.len, exact := h.exact.of_info fun j a x => (gi j).trans x
      link := fun j a x => ?_ }⟩
    obtain ⟨ρ, pk, y, a1, a2⟩ := h.link j a (gi j ▸ x)
    obtain ⟨ex, tb⟩ := tb
    exact ⟨ρ, pk, y, a1, tb ▸ lookup_append_of a2⟩
  · have hr : u'.refs = u.refs := h.refs'
    simp only [eval_bind, eval_coin, eval_map, PMF.pure_bind, PMF.map_comp, draws_pure, hr]
    refine Lift.bind_same _ fun xs mx => ?_
    obtain ⟨d1, d2⟩ := length_draws _ mx
    refine Lift.map_iff ((twin_start hX (k := k) (k' := k) (t := t) (xs := xs) h.twin (h.twin.key rfl)
      (by simpa [SameLengths, List.eq_replicate_iff, d1] using fun y my => hD _ y (d2 y my))).mono
      ?_ le_rfl)
    rintro o o' ⟨e, tw, st, st'⟩
    obtain ⟨l1, i1, i2⟩ := st.info
    have hl := h.len; have hl' := h.len'
    dsimp only at hl hl'
    refine ⟨e, { h with
      twin := tw, refs := h.refs.trans st.1.symm, refs' := rfl, heads := by simp [← h.heads]
      len := by simp [l1, hl], len' := by simp [hl', d1, add_mul], tape := fun j nj => ?_
      size := fun y my => (List.mem_append.1 my).elim (h.size y) fun e => by
        rw [List.mem_singleton.1 e]; exact d1
      exact := h.exact.of_info fun j a x => (i1 j (info_lt x).ne).trans x
      link := fun j a y => ?_ }⟩
    · have := h.tape j nj
      have dm := Nat.div_add_mod' j n
      have ml := Nat.mod_lt j hn
      simp only [Function.comp, List.getElem?_append, hl', Nat.div_lt_iff_lt_mul hn] at this ⊢
      split_ifs with g
      · exact this
      · have : u.sessions.length ≤ j / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le this
        rw [hr, add_mul] at dm
        rw [hr, Nat.add_sub_cancel_left]
        cases r with
        | zero => rw [show j - u.sessions.length * n = j % n by omega]; rfl
        | succ r => rw [List.getElem?_eq_none (by rw [add_mul r] at dm; omega)]; rfl
    · by_cases ej : j = c.sessions.length
      · subst ej
        obtain ⟨k1, k2⟩ := i2 a y
        obtain ⟨y, k1, ey⟩ := Option.map_eq_some_iff.1 k1
        obtain ⟨ρ, k0, k1⟩ := Option.bind_eq_some_iff.1 k1
        refine ⟨ρ, y.1, x, ?_, by rw [st.2.1, ← ey]; exact k1⟩
        have := h.refs
        dsimp only at this
        simp only [← hl, List.getElem?_concat_length, k2, this, k0]
      · obtain ⟨ρ, pk, z, a1, a2⟩ := h.link j a (i1 j ej ▸ y)
        exact ⟨ρ, pk, z, by
          dsimp only
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a1).1]; exact a1,
          by rw [st.2.1]; exact a2⟩
  · simp only [eval_map, PMF.map_comp]
    refine Lift.map_iff ((twin_finish hX j r h.twin).mono ?_ le_rfl)
    rintro o o' ⟨e1, e2, tw, f, -⟩
    obtain ⟨f1, f2, f3, f4, f5⟩ := f
    have lk := fun j a x => f2 ▸ h.link j a (f4 j ▸ x)
    have ex := h.exact.of_info (n := o.2) fun j a x => (f4 j).trans x
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [Function.comp, ← e2]
    split_ifs with g
    · refine { h with
        twin := tw, refs := h.refs.trans f1.symm, len := h.len.trans f3.symm, link := lk
        outs := fun i => ?_, exact := fun i v hv => ?_ }
      · by_cases ei : i = j
        · simp [ei, e2]
        · simpa [ei] using h.outs i
      · by_cases ei : i = j
        · subst ei
          obtain ⟨a, a1, a2⟩ := f5 v (by simpa using hv)
          exact ⟨a, (f4 _).trans a1, a2 rfl⟩
        · exact ex i v (by simpa [ei] using hv)
    · exact { h with
        twin := tw, refs := h.refs.trans f1.symm, len := h.len.trans f3.symm, link := lk, exact := ex }
  · have := h.open j
    dsimp only at this
    simp only [this]
    split_ifs with g
    · obtain ⟨t1, t2⟩ := h.token hn (j := j) g rfl
      refine Lift.of_forall fun a ha b hb => ?_
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      rw [eval_map, eval_coin, PMF.mem_support_map_iff] at hb
      obtain ⟨o, mo, rfl⟩ := hb
      obtain ⟨o1, o2, o3⟩ := mem_take t1 mo
      refine ⟨by rw [o1, t2], { h with
        len' := o2.trans h.len', shown := congrArg (j :: ·) h.shown, tape := fun i ni => ?_ }⟩
      simp only [List.mem_cons, not_or] at ni
      exact (o3 i ni.1).trans (h.tape i ni.2)
    · exact Lift.pure ⟨rfl, h⟩
  · have := h.ready (m := m) j (j :: js)
    dsimp only at this
    simp only [this]
    split_ifs with g
    · simp only [eval_bind, eval_coin, eval_map]
      refine Lift.bind_same _ fun p mp => Lift.of_forall fun a ha b hb => ?_
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      obtain ⟨o, mo, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      have pp := pick_perm mp
      have tk := fun i hi => h.token hn (g.2.2.2 i (pp.subset hi)).1 (g.2.2.2 i (pp.subset hi)).2
      obtain ⟨o1, o2, o3⟩ := mem_takes (pp.nodup_iff.2 g.2.2.1) (fun i => (u.token n i).1)
        (fun i hi => (tk i hi).1) mo
      refine ⟨?_, { h with
        len' := o2.trans h.len', shown := congrArg (j :: js ++ ·) h.shown, tape := fun i ni => ?_
        hidden := rfl, flag := rfl }⟩
      · rw [o1, List.map_map]
        exact List.map_congr_left fun i hi => (tk i hi).2.symm
      · rw [List.mem_append, not_or] at ni
        exact (o3 i fun c => ni.1 (pp.subset c)).trans (h.tape i ni.2)
    · exact Lift.pure ⟨rfl, h⟩
end worlds

theorem unlink_canon (hM : M.Pointwise ok) (hX : ∀ H, ok H → SimLaws X H) {D : Head → PMF Bytes}
    {len : Head → ℕ} (hD : ∀ hd, ∀ x ∈ (D hd).support, x.length = len hd) {n} (hn : 0 < n)
    (lim : ℕ∞) (m : ℕ)
    (A : M.Adv Unlink (Unlink.Ans Leak) ℕ) : (S.simulated X true).withCanon lim
      ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D n m) A {}) true
      ≤ (m : ℝ≥0∞)⁻¹ := by
  rw [withCanon_sim, serve_unlink, ← pr_true_eq, run_map', Pr_map]
  refine Model.Pointwise.pr_le_const hM fun H o τ e t => ?_
  have l := serve_lift e t (Taped X H n) (taped_step (lim := lim) (m := m) hn (hX H o) hD) A
    (s := ({}, {})) (s' := ((({}, {}), []), [], none))
    ⟨.init, rfl, rfl, rfl, rfl, by simp, by simp, by simp, rfl, by simp, rfl, rfl, fun _ _ h => (by cases h),
      fun _ _ h => by simp [info] at h⟩
  rw [← serve_at, ← serve_at] at l
  refine (l.pr_le (E' := fun o => o.2.2.2 = some o.1) ?_).trans ?_
  · rintro a b ⟨x, y⟩ z
    rw [y.hidden, ← x]; exact of_decide_eq_true z
  have k := serve_kernel e t (fill X D n) (late_taped X H lim D n m len hn) A (({}, {}), [])
  rw [show fill X D n (({}, {}), []) = PMF.pure ([], none) by simp [fill, indep, hid, PMF.pure_map],
    PMF.pure_bind] at k
  rw [add_zero, ← k]
  refine Pr_bind_le _ _ _ fun a ha => ?_
  rw [Pr_map, fill]
  refine Pr_bind_le _ _ _ fun _ _ => ?_
  rw [Pr_map]
  exact hid_le m (serve_inv e t (fun z : Late X => z.2.Nodup ∧ (z.2 = [] ∨ m ≤ z.2.length))
    (late_inv X H lim D n m len) A (by simp) a (serve_at H e t _ A _ ▸ ha)) a.1

theorem envBound_unlink {D n m} {A : M.Adv Unlink (Unlink.Ans Leak) α} {qH qL qS qF}
    (hH : Model.Hashes A qH) (hL : Calls A Unlink.wLoad qL) (hS : Calls A Unlink.wStart qS)
    (hF : Calls A Unlink.wFinish qF) :
    EnvBound (wrap (unlink D n m) A {} : Env M Leak _) qH qL qS qF := by
  have c : ∀ (w : Cli (List Bytes) → ℕ) (v : Unlink → ℕ), (∀ l, w (.load l) ≤ v (.load l)) →
      (∀ k t x c, w (.start k t x) ≤ v (.start k t c)) → (∀ j r, w (.finish j r) ≤ v (.finish j r)) →
      ∀ q s, Calls (unlink (M := M) (Leak := Leak) D n m q s) w (v q) := by
    rintro w v a b d (l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩) s <;> simp only [unlink, loadRef]
    · exact (((Calls.call w _).map _).map _).mono (a l)
    · exact ((Calls.coin _ w 0).bind fun y => ((Calls.call w _).map _).mono (b k t y x)).mono (by simp)
    · exact ((Calls.call w _).map _).mono (d j r)
    · exact .pure ..
    · split_ifs
      exacts [(Calls.coin ..).map _, .pure ..]
  refine ⟨Hashes.wrap (w := fun _ => 0) (m := 0) ?_ hH (Calls.zero A) _,
    Calls.wrap (c _ _ (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl) hL _,
    Calls.wrap (c _ _ (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl) hS _,
    Calls.wrap (c _ _ (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl) hF _⟩
  rintro (l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩) s <;> simp only [unlink, loadRef]
  · exact ((Hashes.call _).map _).map _
  · exact (Hashes.coin _ 0).bind fun x => (Hashes.call _).map _
  · exact (Hashes.call _).map _
  · exact .pure ..
  · split_ifs
    exacts [(Hashes.coin ..).map _, .pure ..]

variable {D : Head → PMF Bytes} {len : Head → ℕ}
  (hD : ∀ hd, ∀ x ∈ (D hd).support, x.length = len hd) {m qH qL qS qF : ℕ}
include hD

/-- **UNLINK.** -/
theorem ClientHyp.unlink_le {good cL cB cF cV εs εk εd} (h : ClientHyp S X M ok good cL cB cF cV εs εk)
    (hn : 0 < S.nOut) {A : M.Adv Unlink (Unlink.Ans Leak) ℕ} (hH : Model.Hashes A qH)
    (hL : Calls A Unlink.wLoad qL) (hS : Calls A Unlink.wStart qS) (hF : Calls A Unlink.wFinish qF)
    (d : S.DevCore X M εd) (lim : ℕ) :
    S.unlinkProb lim D m A ≤ (m : ℝ≥0∞)⁻¹ + (ClientHyp.key εk cL cB cF qH qL qS qF +
      εs (qH + cL * qL) qL qS qF + εd lim (qH + cL * qL) qL qS qF) := by
  have := (h.close_exact ((envBound_unlink (D := D) (n := S.nOut) (m := m) hH hL hS hF).map
    fun o => decide (o.2.hidden = some o.1)) d lim (· = true)).1
  rw [pr_true_eq, pr_true_eq] at this
  exact this.trans (add_le_add (unlink_canon h.avg (fun H o => (h.sim H o).1) hD hn lim m A) le_rfl)

omit hD in
theorem unlink_down {Q' : Type} {R' : Q' → Type} {ι : ∀ q, Comp Q R (R' q)} (n q s) :
    downA (M := M) ι (unlink (Leak := Leak) D n m q s) = unlink D n m q s := by
  cases q
  exacts [rfl, rfl, rfl, rfl, (downA_ite ..).trans rfl]

theorem Closed.unlink {Q' : Type} {R' : Q' → Type} {ι : ∀ q, Comp Q R (R' q)} {S : Scheme Q' R' Leak}
    {X : S.ClientSim} {good l s f v ρ fs fk δ fd} (h : Closed M ι S X good l s f v ρ fs fk)
    (d : ClosedDev M ι S X l s f δ fd) (h0 : 0 < S.nOut) {lim : ℕ∞} {n T : ℕ} (hn : min lim qF ≤ n)
    {A : M.Adv Unlink (Unlink.Ans Leak) ℕ} (hH : Model.Hashes A qH) (hL : Calls A Unlink.wLoad qL)
    (hS : Calls A Unlink.wStart qS) (hF : Calls A Unlink.wFinish qF)
    (hT : qH + 2 * l * qL + s * qS + f * qF + n ≤ T) : (S.lower ι).unlinkProb lim D m A ≤
      (m : ℝ≥0∞)⁻¹ + (fk T + (qS * ρ + fs T) + (n * δ + fd T)) := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, hl, k'⟩ := h.unpack
  obtain ⟨εd, d, hd⟩ := d
  obtain ⟨k1, k2⟩ := k' qH qL qS qF T (by omega)
  obtain ⟨r, hr, e'⟩ : ∃ r ≤ n, (S.lower ι).unlinkProb lim D m A = (S.lower ι).unlinkProb r D m A :=
    (lim_cases hn).elim (fun ⟨r, a, x⟩ => ⟨r, a, x ▸ rfl⟩) fun ⟨a, x⟩ => ⟨qF, a, congrArg (· true)
      (withClients_top _ ((envBound_unlink hH hL hS hF).finish.map _) x)⟩
  have k3 := Closed.dev_le hd hl hr hT
  have : (S.lower ι).unlinkProb r D m A = S.unlinkProb r D m (upA ι j A) := by
    simp only [unlinkProb, ← withClients_down ι S, downA_map, downA_wrap, unlink_down, downA_upA e]
  rw [e', this]
  exact (H.unlink_le hD h0 (hH.upA c) hL.upA hS.upA hF.upA d r).trans (by gcongr)

end Sylvanite.Final.Scheme
