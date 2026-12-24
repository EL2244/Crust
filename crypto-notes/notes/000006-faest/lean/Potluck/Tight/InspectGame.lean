import Potluck.Tight.InspectDamp
/-! Games 1 and 2 as damped processes. After a miss, a visit is the same in both. -/
namespace Faest.Tight.Damp
open Prog hiding pure bind
open Quantum
open Quantum.Setup (after)
variable {C : Ctx} {m d : Nat} {α β : Type}

theorem pick (v : BitVec m) (f : BitVec m → Rat) : lsum Enum.elems (fun y => if v = y then f y else 0) = f v := by
  rw [lsum_ite_eq Enum.nodup, ite_eq_left (Enum.complete v)]

theorem as_avg [Enum α] (f : α → Rat) : (Faest.card α : Rat)⁻¹ * lsum Enum.elems f = avg f := by
  rw [avg, Rat.div_def, Rat.mul_comm]

def unifS (n : Nat) : Step m d (Fin (n + 1)) :=
  ⟨Enum.elems, (Faest.card (Fin (n + 1)) : Rat)⁻¹, fun _ _ u => u, Rat.le_of_lt (Rat.inv_pos.2 card_pos'), fun _ _ _ _ _ _ => rfl,
    fun _ _ => by rw [as_avg, avg_const]; exact Rat.le_refl⟩

def askS (q : Query) : Step m d (BitVec m) :=
  ⟨Enum.elems, 1, fun y H u w => if H q = y then u w else 0, by decide, fun y H a u b v => by funext w; simp only [cmb]; grind,
    fun H u => by
      rw [Rat.one_mul, lsum_congr (g := fun y => if H q = y then qnorm u else 0) fun y _ => by split <;> simp [qnorm_zero], pick]
      exact Rat.le_refl⟩

def opS (U : Fn m → QState d → QState d) (lin : ∀ H a u b v, U H (cmb a u b v) = cmb a (U H u) b (U H v))
    (short : ∀ H u, qnorm (U H u) ≤ qnorm u) : Step m d Unit :=
  ⟨[()], 1, fun _ => U, by decide, fun _ => lin, fun H u => by simpa [Rat.add_zero] using short H u⟩

def cutS (b : Fin d → Bool) : Step m d Bool :=
  ⟨[true, false], 1, fun r _ => cut b r, by decide, fun r _ a u c v => by funext w; simp only [cmb, cut]; grind,
    fun _ u => by simp [Rat.add_zero, qnorm_cut]⟩

theorem gate_cmb (U a b) (u v : QState d) : applyGate U (cmb a u b v) = cmb a (applyGate U u) b (applyGate U v) := by
  show applyGate U (qadd (fun w => a * u w) fun w => b * v w) = _
  rw [applyGate_add, applyGate_smul, applyGate_smul]; rfl

theorem answer_cmb (H : Fn m) (x put a b) (u v : QState d) :
    answer H x put (cmb a u b v) = cmb a (answer H x put u) b (answer H x put v) := rfl

def ofP : Prog (RO m) α → (α → Tr m d) → Tr m d
  | .pure a, K => K a
  | .unif n k, K => .step (unifS n) fun i => ofP (k i) K
  | .query q k, K => .step (askS q) fun y => ofP (k y) K

theorem ofP_bind (P : Prog (RO m) α) (f : α → Prog (RO m) β) (K : β → Tr m d) : ofP (P.bind f) K = ofP P fun a => ofP (f a) K := by
  induction P <;> simp only [Prog.bind, ofP, *]

theorem pev_bind (P : Prog (RO m) α) (f : α → Prog (RO m) β) (ψ : PState m d) (K) : pev (P.bind f) ψ K = pev P ψ fun a χ => pev (f a) χ K := by
  induction P generalizing ψ <;> simp only [Prog.bind, pev, *]

theorem pev_mono {Q : α → Prop} {P : Prog (RO m) α} (h : All Q P) {K K' : α → PState m d → Rat} (e : ∀ a, Q a → ∀ χ, K a χ ≤ K' a χ) (ψ) :
    pev P ψ K ≤ pev P ψ K' := by
  induction P generalizing ψ with
  | pure a => exact e a h ψ
  | unif n k ih => exact avg_mono fun i => ih i (h i) ψ
  | query q k ih => exact lsum_mono fun y _ => ih y (h y) _

theorem pev_congr {Q : α → Prop} {P : Prog (RO m) α} (h : All Q P) {K K' : α → PState m d → Rat} (e : ∀ a, Q a → ∀ χ, K a χ = K' a χ) (ψ) :
    pev P ψ K = pev P ψ K' :=
  Rat.le_antisymm (pev_mono h (fun a k χ => e a k χ ▸ Rat.le_refl) ψ) (pev_mono h (fun a k χ => e a k χ ▸ Rat.le_refl) ψ)

theorem pev_mul (P : Prog (RO m) α) (ψ : PState m d) (c : Rat) (K) : c * pev P ψ K = pev P ψ fun a χ => c * K a χ := by
  induction P generalizing ψ <;> simp only [pev, ← avg_mul_left, ← lsum_mul_left, *]

theorem ev_pev (D : Prog (RO m) β) (H) (P : Prog (RO m) α) (ψ : PState m d) (K : β → α → PState m d → Rat) :
    D.ev H (fun b => pev P ψ (K b)) = pev P ψ fun a χ => D.ev H fun b => K b a χ := by
  induction P generalizing ψ <;> simp only [pev, ev_avg, ev_lsum, *]

theorem lim_ofP {l} (P : Prog (RO m) α) {K : α → Tr m d} (h : ∀ a, Lim (K a) l) : Lim (ofP P K) l := by
  induction P with
  | pure a => exact h a
  | unif n k ih => exact ih
  | query q k ih => exact ih

section
variable (Bl : Nat → List Query) (p a c : Rat) (ψ : PState m d) (H : Fn m)

theorem F_unif (n k) : F Bl p a c (.step (unifS n) k) ψ H = avg fun i => F Bl p a c (k i) ψ H := as_avg _
theorem F_ask (q k) : F Bl p a c (.step (askS q) k) ψ H = lsum Enum.elems fun y => F Bl p a c (k y) (keep q y ψ) H := Rat.one_mul _
theorem F_op (U h h' k) : F Bl p a c (.step (opS U h h') k) ψ H = F Bl p a c (k ()) (fun H => U H (ψ H)) H :=
  (Rat.one_mul _).trans (Rat.add_zero _)
theorem F_cut (b k) : F Bl p a c (.step (cutS b) k) ψ H =
    F Bl p a c (k true) (fun H => cut b true (ψ H)) H + F Bl p a c (k false) (fun H => cut b false (ψ H)) H :=
  (Rat.one_mul _).trans (congrArg (_ + ·) (Rat.add_zero _))

theorem F_zero {T : Tr m d} {l} (h : Lim T l) : F Bl p a c T (fun _ _ => 0) H = 0 := by
  simpa only [Rat.zero_mul] using scale Bl p a c (fun _ => 0) T h (fun _ _ _ _ _ => rfl) (fun _ _ => 0) H

theorem G_ofP (L) (P : Prog (RO m) α) (K) : G L H Bl p a c (ofP P K) ψ = pev P ψ fun r χ => G L H Bl p a c (K r) χ := by
  induction P generalizing ψ with
  | pure a => rfl
  | unif n k ih => simp only [pev, ← ih]; simp only [ofP, G, F_unif, Es_avg]
  | query q k ih => simp only [pev, ← ih]; simp only [ofP, G, F_ask, Es_lsum]

/-- Reading points that are not visited later is just reading the oracle. -/
theorem F_local {V : Query → Bool} {P : Prog (RO m) α} (hP : P.AtMost V 0) {K : α → Tr m d}
    (hK : ∀ r q y ψ, V q = false → F Bl p a c (K r) (keep q y ψ) H = if H q = y then F Bl p a c (K r) ψ H else 0) :
    F Bl p a c (ofP P K) ψ H = P.ev H fun r => F Bl p a c (K r) ψ H := by
  induction P generalizing ψ with
  | pure a => rfl
  | unif n k ih => rw [ofP, F_unif]; exact avg_congr fun i => ih i ψ (hP i)
  | query q k ih =>
    have v : V q = false := by cases e : V q <;> simp [Prog.AtMost, e] at hP ⊢
    simp only [Prog.AtMost, v, Bool.false_eq_true, ite_false] at hP
    rw [ofP, F_ask]
    refine (lsum_congr fun y _ => ?_).trans (pick (H q) fun y => (k y).ev H fun r => F Bl p a c (K r) ψ H)
    rw [ih y _ (hP y)]; simp only [hK _ _ _ _ v]; split <;> simp

theorem F_keep {T : Tr m d} {l} (h : Lim T l) {q} (hq : ∀ j ∈ l, q ∉ Bl j) (y) :
    F Bl p a c T (keep q y ψ) H = if H q = y then F Bl p a c T ψ H else 0 := by
  have e : keep q y ψ = fun H w => (if H q = y then 1 else 0) * ψ H w := by funext H w; unfold keep; split <;> simp
  rw [e, scale Bl p a c (fun H => if H q = y then 1 else 0) T h fun j hj H G s => by rw [s q (hq j hj)]]
  split <;> simp
end

theorem F_askOver (Bl p a c) (ψ : PState C.P.M d) (H ov q) {K : C.Ans → Tr C.P.M d} {l} (h : ∀ y, Lim (K y) l) :
    F Bl p a c (ofP (askOver C ov q) K) ψ H =
      lsum Enum.elems fun y => F Bl p a c (K y) (fun H w => if ovr ov H q = y then ψ H w else 0) H := by
  unfold askOver ovr
  cases ov q with
  | none => exact F_ask ..
  | some z =>
    refine ((lsum_congr fun y _ => ?_).trans (pick z fun y => F Bl p a c (K y) ψ H)).symm
    by_cases e : z = y <;> simp only [Option.getD_some, e, ite_true, ite_false, F_zero _ _ _ _ _ (h y)]

variable (X : Setup C α)

noncomputable def tr (w : Bool) : QProg C.PreSig C.P.M d α → Live C → Tr C.P.M d
  | .pure a, s => .leaf (fun H => X.g a s.signed (seen s H)) fun _ => X.g01 ..
  | .unif n k, s => .step (unifS n) fun i => tr w (k i) s
  | .gate U h k, s => .step (opS (fun _ => applyGate U) (fun _ _ _ _ _ => gate_cmb ..) fun _ => h) fun _ => tr w k s
  | .measure b k, s => .step (cutS b) fun r => tr w (k r) s
  | .qquery x put h k, s => .step (opS (fun H => answer (seen s H) x put) (fun _ _ _ _ _ => answer_cmb ..)
      fun H u => by rw [qnorm_put h]; exact Rat.le_refl) fun _ => tr w k s
  | .query q k, s => ((visit C s q).filter (· < X.ps.length)).elim id Tr.vis (ofP (X.hd w q s) fun r => tr w (k r.1) r.2)

def finP (e : Session C) (msg : Bits) : Prog C.O (Option (Signature C.P) × Cache C.P.M) := (C.digest X.pk msg).bind e.fin

theorem oracles_fin {ss : List (Session C)} {s : Live C} {j e} (h : j < s.count ∧ j ∉ s.used) (he : ss[j]? = some e) (msg) :
    oracles C X.pk ss (.fin j msg) s = (finP X e msg).bind fun r => .pure (some (e.a, r.1), after s j msg r) := by
  simp only [oracles, ite_eq_left h, he, finP, bind_assoc']; rfl

theorem tr_ro (w x) (k : _ → QProg C.PreSig C.P.M d α) (s) :
    tr X w (.query (.ro x) k) s = ofP (askOver C (s.prog.lookup ·) x) fun y => tr X w (k y) s := by
  simp only [tr, visit, Option.filter_none, Option.elim_none, id, Setup.hd, oracles, ofP_bind, ofP]

theorem tr_fin (w) {s : Live C} {j x} (h : j < s.count ∧ j ∉ s.used) (hx : X.ps[j]? = some x) (msg) (k : _ → QProg C.PreSig C.P.M d α) :
    tr X w (.query (.fin j msg) k) s = .vis j (ofP (finP X (session C w x) msg) fun r => tr X w (k (some (x.a, r.1))) (after s j msg r)) := by
  have e := oracles_fin X (ss := X.ps.map (session C w)) (e := session C w x) h (by simp [hx]) msg
  simp only [tr, visit, ite_eq_left h, Option.filter_some, (List.getElem?_eq_some_iff.1 hx).1, decide_true, ite_true, Option.elim_some, Setup.hd, e, ofP_bind, ofP]
  rfl

/-- A call that reads nothing and finishes nothing. -/
def Quiet (s : Live C) (q : C.PreQ) (r : C.PreSig.R q) (c : Nat) : Prop := (visit C s q).filter (· < X.ps.length) = none ∧
  ∀ (ss : List (Session C)) pr, ss.map (·.pub) = X.ps.map (·.pub) →
    oracles C X.pk ss q { s with prog := pr } = .pure (r, { s with count := c, prog := pr })

theorem kinds (s : Live C) (q : C.PreQ) : (∃ x, q = .ro x) ∨ (∃ r c, Quiet X s q r c) ∨
    ∃ j msg x, q = .fin j msg ∧ (j < s.count ∧ j ∉ s.used) ∧ X.ps[j]? = some x := by
  cases q with
  | ro x => exact .inl ⟨x, rfl⟩
  | sign _ _ => exact .inr (.inl ⟨none, s.count, rfl, fun _ _ _ => rfl⟩)
  | pre => exact .inr (.inl ⟨(X.ps.map (·.pub))[s.count]?.getD (noPub C), s.count + 1, rfl, fun ss _ e => by simp only [oracles, ← List.getElem?_map, e]⟩)
  | fin j msg =>
    by_cases h : (j < s.count ∧ j ∉ s.used) ∧ j < X.ps.length
    · exact .inr (.inr ⟨j, msg, _, rfl, h.1, List.getElem?_eq_getElem h.2⟩)
    refine .inr (.inl ⟨none, s.count, by simp only [visit]; grind, fun ss _ e => ?_⟩)
    have l : ss.length = X.ps.length := by simpa using congrArg List.length e
    have : (if j < s.count ∧ j ∉ s.used then ss[j]? else none) = none := by clear e; grind
    simp only [oracles, this]

theorem Quiet.tr {X : Setup C α} {s q r c} (h : Quiet X s q r c) (w pr) (k : _ → QProg C.PreSig C.P.M d α) :
    tr X w (.query q k) { s with prog := pr } = tr X w (k r) { s with count := c, prog := pr } := by
  have : visit C { s with prog := pr } q = visit C s q := rfl
  simp only [Damp.tr, this, h.1, Setup.hd, h.2 (X.ps.map (session C w)) pr (by rw [List.map_map]; rfl)]; rfl

theorem Quiet.tr' {X : Setup C α} {s q r c} (h : Quiet X s q r c) (w) (k : _ → QProg C.PreSig C.P.M d α) :
    Damp.tr X w (.query q k) s = Damp.tr X w (k r) { s with count := c } := h.tr w s.prog k

theorem lim (w) (B : QProg C.PreSig C.P.M d α) (s : Live C) (l) (h : ∀ j < X.ps.length, j ∉ s.used → j ∈ l) : Lim (tr X w B s) l := by
  induction B generalizing s l with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i s l h
  | gate U _ k ih => exact fun _ => ih s l h
  | measure b k ih => exact fun i => ih i s l h
  | qquery x put _ k ih => exact fun _ => ih s l h
  | query q k ih =>
    obtain ⟨x, rfl⟩ | ⟨r, c, Q⟩ | ⟨j, msg, x, rfl, v, hx⟩ := kinds X s q
    · rw [tr_ro]; exact lim_ofP _ fun _ => ih _ s l h
    · rw [Q.tr']; exact ih _ _ l h
    · rw [tr_fin X w v hx]
      refine ⟨h j (List.getElem?_eq_some_iff.1 hx).1 v.2, lim_ofP _ fun _ => ih _ _ _ fun i a b => ?_⟩
      simp only [after, List.mem_cons, not_or] at b
      exact (List.mem_erase_of_ne b.1).2 (h i a b.2)

theorem lim_all (w) (B : QProg C.PreSig C.P.M d α) (s) : Lim (tr X w B s) (List.range X.ps.length) :=
  lim X w B s _ fun _ h _ => List.mem_range.2 h

/-- At rate zero the process is the game. -/
theorem undamped (w) (B : QProg C.PreSig C.P.M d α) (s ψ H) : F X.BL 0 1 0 (tr X w B s) ψ H = X.V w B s H (ψ H) := by
  induction B generalizing s ψ with
  | pure a => exact Rat.one_mul _
  | unif n k ih => simp only [tr, F_unif, ih]; rfl
  | gate U _ k ih => simp only [tr, F_op, ih]; rfl
  | measure b k ih => simp only [tr, F_cut, ih]; rfl
  | qquery x put _ k ih => simp only [tr, F_op, ih]; rfl
  | query q k ih =>
    have e : ∀ (o : Option Nat) (T : Tr C.P.M d), F X.BL 0 1 0 (o.elim id Tr.vis T) ψ H = F X.BL 0 1 0 T ψ H := fun o T => by
      cases o <;> simp [F, damp_zero, Rat.zero_add]
    rw [tr, e, F_local _ _ _ _ _ _ (atMost_false _ 0) fun r x y χ _ => ?_]
    · simp only [ih, Setup.V, runK_sim_query]
    · split <;> rename_i h
      · rw [ih, ih]; unfold keep; simp only [ite_eq_left h]
      · refine Eq.trans ?_ (F_zero X.BL 0 1 0 H (lim_all X w (k r.1) r.2))
        rw [ih, ih]; unfold keep; simp only [ite_eq_right h]

/-- Finishing `e` reads and writes only block `j`. -/
def Fits (j : Nat) (e : Session C) : Prop := ∀ mu, (e.fin mu).AtMost (fun q : Query => q ∉ X.BL j) 0 ∧
  All (fun r => ∀ q ∉ X.BL j, r.2.lookup q = none) (e.fin mu)

theorem tbl_out {j x} (hx : X.ps[j]? = some x) (mu l) : ∀ q ∉ X.BL j, (tbl x.pub.ch2 x.a mu 0 l).lookup q = none :=
  fun _ hq => tbl_lookup _ _ _ fun c e => hq (e ▸ X.pts j x hx mu c)

theorem fits_fixed {j x} (hx : X.ps[j]? = some x) (l) : Fits X j (fixed C (tokenOf C x l)) := fun mu => ⟨trivial, tbl_out X hx mu l⟩

theorem fits_session {j x} (hx : X.ps[j]? = some x) (w) : Fits X j (session C w x) := fun mu =>
  have h := session_avoids (V := fun q : Query => q ∉ X.BL j) w x mu fun c => by simpa using X.pts j x hx mu c
  ⟨h.1, h.2.mono fun _ k q hq => k q (decide_eq_true hq)⟩

theorem tag_of {j q} (h : q ∈ X.BL j) : q.tag = .H23 := (blk_tag (X.sub j q h)).1
theorem apart {i j q} (h : q ∈ X.BL i) (k : q ∈ X.BL j) : i = j := X.disj i j q (X.sub i q h) (X.sub j q k)

theorem F_fin {j e} (he : Fits X j e) (w p a c msg s) (k : _ → QProg C.PreSig C.P.M d α) (ψ H) :
    F X.BL p a c (ofP (finP X e msg) fun r => tr X w (k r) (after s j msg r)) ψ H =
      (e.fin ((H ⟨.H20, C.z0 X.pk msg⟩).setWidth _)).ev H fun r => F X.BL p a c (tr X w (k r) (after s j msg r)) ψ H := by
  have hl := fun r => lim X w (k r) (after s j msg r) ((List.range X.ps.length).filter (· ≠ j)) fun i h n => by
    simp only [after, List.mem_cons, not_or] at n; simp [h, n.1]
  rw [finP, ofP_bind, F_local (V := fun q => q.tag = .H23) (P := C.digest X.pk msg) _ _ _ _ _ _ (fun _ => trivial)
    fun _ q y χ v => F_keep _ _ _ _ _ _ (lim_ofP _ hl) (fun i _ h => by simp [tag_of X h] at v) y]
  exact F_local _ _ _ _ _ _ (he _).1 fun r q y χ v => F_keep _ _ _ _ _ _ (hl r)
    (fun i hi h => by have := apart X (j := j) h (by simpa using v); simp [this] at hi) y

/-- The table says nothing on the blocks still to be visited. -/
def Clear (t : Cache C.P.M) (used : List Nat) : Prop := ∀ j ∉ used, ∀ q ∈ X.BL j, t.lookup q = none

theorem ovr_append (t u : Cache m) (H : Fn m) : ovr ((t ++ u).lookup ·) H = ovr (t.lookup ·) (ovr (u.lookup ·) H) := by
  funext q; simp only [ovr, List.lookup_append]; cases t.lookup q <;> rfl

/-- Such a table can be moved from the oracle to the list of overwritten points. -/
theorem shift (w p a c) {t : Cache C.P.M} (ht : ∀ z, t.lookup ⟨.H20, z⟩ = none) (B : QProg C.PreSig C.P.M d α) (s : Live C) (pr : Cache C.P.M)
    (hc : Clear X t s.used) (hs : ∀ H, ovr (s.prog.lookup ·) (ovr (t.lookup ·) H) = ovr (pr.lookup ·) H) (ψ H) :
    F X.BL p a c (tr X w B s) ψ (ovr (t.lookup ·) H) = F X.BL p a c (tr X w B { s with prog := pr }) (fun H => ψ (ovr (t.lookup ·) H)) H := by
  induction B generalizing s pr ψ with
  | pure a => simp only [tr, F, seen, hs]
  | unif n k ih => simp only [tr, F_unif, ih _ s pr hc hs]
  | gate U _ k ih => simp only [tr, F_op, ih s pr hc hs]
  | measure b k ih => simp only [tr, F_cut, ih _ s pr hc hs]
  | qquery x put _ k ih => simp only [tr, F_op, ih s pr hc hs]; simp only [seen, hs]
  | query q k ih =>
    obtain ⟨x, rfl⟩ | ⟨r, n, Q⟩ | ⟨j, msg, x, rfl, v, hx⟩ := kinds X s q
    · rw [tr_ro, tr_ro, F_askOver _ _ _ _ _ _ _ _ fun _ => lim_all .., F_askOver _ _ _ _ _ _ _ _ fun _ => lim_all ..]
      exact lsum_congr fun y _ => by rw [ih y s pr hc hs]; simp only [hs]
    · rw [Q.tr', Q.tr]; exact ih r { s with count := n } pr hc hs ψ
    · have e : ∀ H, PiS (X.BL j) ψ (ovr (t.lookup ·) H) = PiS (X.BL j) (fun H => ψ (ovr (t.lookup ·) H)) H :=
        fun H => funext fun _ => Es_ovr (hc j v.2) _ H
      have fit := fits_session X hx w
      rw [tr_fin X w v hx, tr_fin X w (s := { s with prog := pr }) v hx, F, F, F_fin X fit, F_fin X fit, e,
        show ovr (t.lookup ·) H ⟨.H20, C.z0 X.pk msg⟩ = H ⟨.H20, C.z0 X.pk msg⟩ by simp only [ovr, ht, Option.getD_none],
        ev_agree (fit _).1 (H := ovr (t.lookup ·) H) (H' := H) fun q hq => by simp only [ovr, hc j v.2 q (by simpa using hq), Option.getD_none]]
      refine congrArg _ (congrArg _ (funext fun r => ?_))
      rw [ih _ (after s j msg r) (r.2 ++ pr) (fun i hi => hc i fun b => hi (List.mem_cons_of_mem _ b))
        fun H => by simp only [after, ovr_append, hs]]
      unfold damp; simp only [e]; rfl

theorem clear_fin {j e} (he : Fits X j e) {s : Live C} (hs : Clear X s.prog s.used) (msg) :
    All (fun r => Clear X (after s j msg r).prog (after s j msg r).used) (finP X e msg) :=
  all_bind.2 (all_of_forall (fun mu => (he mu).2.mono fun r h i hi q hq => by
    simp only [after, List.mem_cons, not_or] at hi
    simp only [after, List.lookup_append, hs i hi.2 q hq, h q fun b => hi.1 (apart X hq b)]; rfl) _)

variable {L : List Query} (hB : ∀ j, ∀ q ∈ X.BL j, q ∈ L) (hL : ∀ q ∈ L, q.tag = .H23) (H0 : Fn C.P.M)
include hB hL

/-- After a miss, finishing in either game is finishing with values drawn in advance. -/
theorem after_miss (w w' p a c) {s : Live C} (hs : Clear X s.prog s.used) {j x} (hj : j ∉ s.used) (hx : X.ps[j]? = some x) (msg)
    (k : _ → QProg C.PreSig C.P.M d α) (ψ) :
    G L H0 X.BL p a c (ofP (finP X (session C w' x) msg) fun r => tr X w (k r.1) (after s j msg r)) (PiS (X.BL j) ψ) =
      (C.sampleUntil (2 ^ 32)).ev H0 fun l =>
        G L H0 X.BL p a c (ofP (finP X (fixed C (tokenOf C x l)) msg) fun r => tr X w (k r.1) (after s j msg r)) (PiS (X.BL j) ψ) := by
  have e : ∀ {e}, Fits X j e → G L H0 X.BL p a c (ofP (finP X e msg) fun r => tr X w (k r.1) (after s j msg r)) (PiS (X.BL j) ψ) =
      Es L (fun H => (e.fin ((H0 ⟨.H20, C.z0 X.pk msg⟩).setWidth _)).ev H fun r =>
        F X.BL p a c (tr X w (k r.1) (after s j msg r)) (PiS (X.BL j) ψ) H) H0 := fun he =>
    Es_congr_on fun H same => by rw [F_fin X he, same ⟨.H20, C.z0 X.pk msg⟩ fun b => nomatch hL _ b]
  simp only [e (fits_session X hx w'), e (fits_fixed X hx _)]; clear e
  generalize BitVec.setWidth _ (H0 _) = mu
  cases w'
  · simp only [Setup.ev_session_false]
    rw [finish_resample x mu fun c => hB j _ (X.pts j x hx mu c)]
    refine congrArg _ (funext fun l => Es_congr fun H => ?_)
    have out := tbl_out X hx mu l
    show _ = F X.BL p a c (tr X w (k (Single.sigOf C (tokenOf C x l) mu)) (after s j msg (Single.sigOf C (tokenOf C x l) mu, tbl x.pub.ch2 x.a mu 0 l))) _ H
    generalize tbl x.pub.ch2 x.a mu 0 l = t at out ⊢
    generalize Single.sigOf C (tokenOf C x l) mu = σ
    have e : (fun H => PiS (X.BL j) ψ (ovr (t.lookup ·) H)) = PiS (X.BL j) ψ := by
      funext H i; exact Es_inv _ fun q hq => by simp only [ovr, out q hq]; rfl
    rw [shift X w p a c (fun z => out ⟨.H20, z⟩ fun b => nomatch tag_of X b) _ (after s j msg (σ, [])) (t ++ s.prog)
      (fun i hi q hq => out q fun b => hi (apart X b hq ▸ List.mem_cons_self)) fun H => funext fun q => ?_, e]
    · rfl
    · simp only [ovr, after, List.lookup_append]
      by_cases b : q ∈ X.BL j
      · simp [hs j hj q b]
      · simp [out q b]
  · rw [Es_congr fun H => Setup.ev_session_true x mu H H0 _, Es_ev]
    exact congrArg _ (funext fun l => rfl)

/-- At rate one the two games are the same. -/
theorem damped (B : QProg C.PreSig C.P.M d α) (s : Live C) (hs : Clear X s.prog s.used) (ψ) :
    G L H0 X.BL 1 1 0 (tr X false B s) ψ = G L H0 X.BL 1 1 0 (tr X true B s) ψ := by
  induction B generalizing s ψ with
  | pure a => rfl
  | unif n k ih => simp only [tr, G_step, ih _ s hs]
  | gate U _ k ih => simp only [tr, G_step, ih s hs]
  | measure b k ih => simp only [tr, G_step, ih _ s hs]
  | qquery x put _ k ih => simp only [tr, G_step, ih s hs]
  | query q k ih =>
    obtain ⟨x, rfl⟩ | ⟨r, n, Q⟩ | ⟨j, msg, x, rfl, v, hx⟩ := kinds X s q
    · simp only [tr_ro, G_ofP, ih _ s hs]
    · rw [Q.tr', Q.tr']; exact ih r { s with count := n } hs ψ
    · simp only [tr_fin X _ v hx, G_vis, damp_one, after_miss X hB hL H0 _ _ 1 1 0 hs v.2 hx msg fun σ => k (some (x.a, σ))]
      refine congrArg _ (congrArg _ (funext fun l => ?_))
      rw [G_ofP, G_ofP]
      exact pev_congr (clear_fin X (fits_fixed X hx l) hs msg) (fun r h χ => ih _ _ h χ) _

end Faest.Tight.Damp
