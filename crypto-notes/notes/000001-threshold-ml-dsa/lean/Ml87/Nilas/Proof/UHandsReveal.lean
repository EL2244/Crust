import Ml87.Nilas.Proof.UHandsPads
import Ml87.Nilas.Proof.UPre
-- A copy of `Nilas.Proof.UHandsReveal` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: a Reveal of run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {g : Table P I}

theorem leftAt_notes (J : Set (Handle P U)) (u : ℕ) (label S ds) (b : Box P U) :
    leftAt g J (notes P I U label S ds) b = left g u (notes P I U label S ds) b := by
  unfold notes
  induction S.zip ds generalizing b with
  | nil => rfl
  | cons x l ih =>
    refine (leftAt_bind g J (toBoxCall P I U (.note (label x.1) x.2)) _ b).trans
      (Eq.trans ?_ (left_bind g u (toBoxCall P I U (.note (label x.1) x.2)) _ b).symm)
    rw [leftAt_call, left_call]
    exact congrArg _ (funext fun y => ih y.2)
/-- The pad that a target foresees. -/
def padNext (g : Table P I) (b : Box P U) (x : Label) (d : Dig) : x.Pd P.b :=
  @dite _ (∃ pad, ⟨x, d, pad⟩ ∈ b.known) (Classical.dec _) (fun h => h.choose) fun _ => padAt g x d
theorem padNext_ok (b : Box P U) (x d) : PadOK g b x d (padNext g b x d) := by
  unfold padNext; split
  next h => exact .inl h.choose_spec
  next h => exact .inr ⟨fun p m => h ⟨p, m⟩, rfl⟩
theorem PadOK.cons {b b' : Box P U} {x d p y} (h : PadOK g b x d p) (e : b'.known = y :: b.known) (ne : y.1 ≠ x) : PadOK g b' x d p :=
  h.imp (fun m => e ▸ .tail _ m) fun ⟨no, q⟩ => ⟨fun p' m => (List.mem_cons.1 (e ▸ m)).elim (fun c => ne (congrArg Sigma.fst c).symm) (no p'), q⟩
variable (mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P)) (T : Bytes → Option Out)
theorem runAt_padOf (b : Box P U) (x d t) : runAt mh γ (padOf P I b x d) t = .pure (padNext (tableOf γ T) b x d, t) := by
  unfold padOf padNext; split <;> rfl
theorem runAt_mapM {ι α : Type} (l : List ι) {f : ι → Low P I α} {v : ι → α} (h : ∀ x t, runAt mh γ (f x) t = .pure (v x, t)) (t) :
    runAt mh γ (l.mapM f) t = .pure (l.map v, t) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, runAt_bind, h, ih, PMF.pure_bind, runAt_pure, List.map_cons]
theorem runAt_othersNonce (b : Box P U) (kid S ds r place t) : runAt mh γ (othersNonce P I b kid S ds r place) t =
    .pure (othersOf (fun j => padNext (tableOf γ T) b (.nonce kid j)) S ds r place, t) := by
  rw [othersNonce, runAt_bind, runAt_mapM mh _ (v := fun x => if x.2 = place then 0 else
    rot (turn r x.2) (padNext (tableOf γ T) b (.nonce kid x.1.1) x.1.2)), PMF.pure_bind]
  · rfl
  · intro x t
    split_ifs
    · rfl
    · exact (runAt_map ..).trans ((congrArg _ (runAt_padOf mh T b (.nonce kid x.1.1) x.1.2 t)).trans (PMF.pure_map ..))
theorem runAt_othersShare (b : Box P U) (h S ds r place t) : runAt mh γ (othersShare P I b h S ds r place) t =
    .pure (othersOf (fun j => padNext (tableOf γ T) b (.share h j)) S ds r place, t) := by
  rw [othersShare, runAt_bind, runAt_mapM mh _ (v := fun x => if x.2 = place then 0 else
    rot (turn r x.2) (padNext (tableOf γ T) b (.share h x.1.1) x.1.2)), PMF.pure_bind]
  · rfl
  · intro x t
    split_ifs
    · rfl
    · exact (runAt_map ..).trans ((congrArg _ (runAt_padOf mh T b (.share h x.1.1) x.1.2 t)).trans (PMF.pure_map ..))
theorem fixed_lookAt (y) : fixed (fun y => γ (.inr y)) (look T y) = .pure (hashAt (tableOf γ T) y) := by
  show _ = PMF.pure ((T y).getD (γ (.inr y)))
  unfold look; cases T y <;> rfl
theorem nonceBody_skip {b b' : Box P U} {u k j : ℕ} {h} (eh : handle P U u (k + 1) = some h) (e : b'.made = update b.made h none)
    (ne : j ≠ k) : nonceBody b' u j = nonceBody b u j := by
  unfold nonceBody
  cases c : handle P U u (j + 1) with
  | none => rfl
  | some h' =>
    rw [Option.bind_some, Option.bind_some, e, update_of_ne fun q => ne (by
      have := (handle_eq.1 c).2; have := (handle_eq.1 eh).2; subst q; omega)]

/-- The desks after a Reveal of run `u` that passed. -/
theorem reveal_close {n u k cnt : ℕ} {dL dR : Desk P I U} {tL tR t : Signers P} (R : Same n u γ dL dR tL tR) {r qL qR : Run I.PK P.b}
    (hL : dL.s.2.runs u = some r) {sL sR : Held P I} {b : Box P U} {log} {cL cR c : Prop} (nL : ¬ cL) (nc : ¬ c)
    (hsL : sL = (dL.s.1, { dL.s.2 with runs := update dL.s.2.runs u (some qL), log := log }))
    (hsR : sR = (dL.s.1, { dL.s.2 with runs := update dL.s.2.runs u (some qR), log := log })) (w : wipe qR = wipe qL)
    (later : r.Later qL) (good : qL.Good P) (mk : r.made ≤ qL.made) (used : b.used = dL.b.used)
    (made : ∀ h v, b.made h = some v → dL.b.made h = some v) (known : ∀ e ∈ dL.b.known, e ∈ b.known) (wr : CellsKnown b)
    (t1 : t.1 = tR.1) (t2 : t.2.table = tR.2.table ∧ t.2.next = tR.2.next ∧ t.2.shifts = tR.2.shifts)
    (t3 : ∀ ℓ, ℓ ≠ u → t.2.slots ℓ = tR.2.slots ℓ) {y op cm β} (hb : qL.nonces k = some ⟨y, op, cm, some β⟩) {st D}
    (hst : t.2.slots u = some (.real st)) (lv : LiveU (tableOf γ tL.2.table) u dL.s.1.1 qL b (dR.keys u) (update (dR.slots u) k cnt)
      (update (dR.mus u) cnt (some β.mu)) st D) :
    ((dL.after sL b).record cL u k cnt).flag = .lost ∨ Good n (((dR.after sR b).raise c .lost).record cR u k cnt, t) ∨
      Same n u γ ((dL.after sL b).record cL u k cnt) (((dR.after sR b).raise c .lost).record cR u k cnt) tL t := by
  by_cases lost : b.lost ∨ Twins sL.2
  · have : (dL.after sL b).flag = .lost := raise_lost _ lost (by rw [R.fair.1]; nofun)
    exact .inl ((raise_flag _ _ _ (by show (dL.after sL b).flag ≠ _; rw [this]; nofun)).trans this)
  have aL : dL.after sL b = { dL with s := sL, b := b } := if_neg fun e => lost e.2
  have aR : dR.after sR b = { dR with s := sR, b := b } := if_neg fun e => lost (e.2.imp id fun z => by
    subst hsL hsR; exact twins_put (G := dL.s.2) w _ _ z)
  obtain ⟨_, _, ns, _, eq, hns⟩ := wipe_cases w
  obtain ⟨y', op', hb'⟩ := wipe_some ((hns k).trans (congrArg _ hb))
  have mL : (((sL.2.runs u).bind (·.nonces k)).bind (·.bound)).map (·.mu) = some β.mu := by
    simp only [hsL, update_self, Option.bind_some, hb, Option.map_some]
  have mR : (((sR.2.runs u).bind (·.nonces k)).bind (·.bound)).map (·.mu) = some β.mu := by
    simp only [hsR, update_self, Option.bind_some, eq, hb', Option.map_some]
  obtain ⟨-, -, -, -, -, -, q, gm, hq⟩ := R.pair hL
  rw [aL, aR, raise_not nc, Desk.record, Desk.record, raise_not fun e => nL e.1]
  dsimp only
  rw [mL, mR]
  unfold Desk.raise
  split_ifs
  · exact .inr (.inl ⟨rfl, q, gm, hq⟩)
  refine .inr (.inr (same_putU R hL _ _ t (rL' := qL) (rR' := qR) (by rw [hsL]) (by rw [hsL]; exact ⟨rfl, rfl, rfl⟩) (by rw [hsL])
    (by simp only [hsL, hsR, update_idem]) w ⟨later.p, later.L, later.i, later.h⟩ rfl ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩)
    (fun ℓ ne => by simp only [update_of_ne ne]; exact R.slots ℓ ne) (by rw [R.mus]) R.fair t1 t2 t3
    (made_put R.made hL later (by rw [hsL]) rfl made known) (fun z => lost (.inr z)) ?_ good wr ⟨st, D, hst, ?_⟩))
  · subst hsL; exact used ▸ used_put R hL mk
  · subst hsL; simpa only [update_self] using lv

theorem onStep_reveal (n u k : ℕ) (salt ds sum ctx M) (eL eR : Desk P I U × Signers P) (R : Same n u γ eL.1 eR.1 eL.2 eR.2)
    {r : Run I.PK P.b} (hL : eL.1.s.2.runs u = some r) :
    Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) (.reveal u k salt ds sum ctx M) eL))
      (fixed γ (stepAtL P I U W ∅ u u (u + 1) (.reveal u k salt ds sum ctx M) eR)) := by
  obtain ⟨dL, tL⟩ := eL
  obtain ⟨dR, tR⟩ := eR
  dsimp only at R hL ⊢
  have gd := (R.good u r hL).2
  obtain ⟨r', hR, w, sR, hp, inG, q, gm, hq⟩ := R.pair hL
  have hp' : r'.p ∉ dR.s.2.corrupt := by rw [← R.state.2.1, show r'.p = r.p from (congrArg Run.p w :)]; exact hp
  obtain ⟨st, hst, -, live⟩ := R.signer
  obtain ⟨D, lv⟩ := live r hL
  generalize hg : tableOf γ tL.2.table = g at lv
  have hgR : tableOf γ tR.2.table = g := R.table ▸ hg
  obtain ⟨L, el, er, -⟩ := left_both (g := g) (u := u) (reveal_wipe (a := dL.s.1.1) k salt ds sum ctx M)
    (noDraw_reveal k salt ds sum ctx M) w dL.b
  have same := (both (o := seen g dL.b.cells) (m := id) (reveal_wipe (a := dL.s.1.1) k salt ds sum ctx M) w).1
  rw [stepAt_eq, stepAtL_eq]
  simp only [host, hL, hR, show ¬ (u + 1 ≤ u) by omega, false_and, if_false, le_refl, true_and, inG, hp', not_false_eq_true,
    if_true, runAt_map, revealTarget, runAt_bind]
  rw [runAt_plain _ (manyHost_hash _), runAt_boxed γ (manyHostL_hash _), hg, hgR, leftAt_mine, leftAt_code (u := u), ← R.box,
    ← R.held, er, PMF.pure_map, PMF.pure_bind]
  simp only [boxHost, hL, if_neg hp]
  rw [left_bind, el, PMF.pure_bind]
  have nl {s b} (c : ¬ (b.lost ∨ Twins s.2)) (d : Desk P I U) : d.after s b = { d with s := s, b := b } := if_neg fun e => c e.2
  rcases eval_reveal (a := dL.s.1.1) (seen g dL.b.cells) k salt ds sum ctx M r with ⟨e, he⟩ |
      ⟨o, t, e, ho, ht, hn, len, free, own, lt, he⟩ <;>
    rcases eval_reveal (a := dL.s.1.1) (seen g dL.b.cells) k salt ds sum ctx M r' with ⟨e', he'⟩ |
      ⟨o', t', e', ho', ht', hn', -, free', -, -, he'⟩ <;> rw [he, he'] at same <;> rw [he, he'] <;> cases same
  · simp only [left_pure, runAt_pure, PMF.pure_map, Except.isOk, Except.toBool, Bool.false_eq_true, if_false]
    by_cases lost : L ∨ Twins (dL.s.put u r).2
    · exact follows_pure rfl (.inl (raise_lost _ lost (by rw [R.fair.1]; nofun)))
    refine follows_pure rfl (.inr (.inr ?_))
    have lost' : ¬ (L ∨ Twins (dR.s.put u r').2) := fun c => lost (c.imp id fun t =>
      twins_put (G := dL.s.2) w _ _ (by simpa only [sR, Held.put, update_idem] using t))
    rw [nl (b := { dL.b with lost := L }) lost, nl (b := { dL.b with lost := L }) lost']
    exact same_putU R hL { dL with s := dL.s.put u r, b := { dL.b with lost := L } }
      { dR with s := dR.s.put u r', b := { dL.b with lost := L } } tR rfl ⟨rfl, rfl, rfl⟩ rfl
      (by simp only [sR, Held.put, update_idem]) w ⟨rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩)
      R.slots R.mus R.fair rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) (made_put R.made hL (.refl r) rfl rfl (fun _ _ m => m) fun _ m => m)
      (fun c => lost (.inr c)) (used_put R hL le_rfl) gd R.written ⟨st, D, hst, hg ▸
        ⟨lv.closed, lv.opened, lv.nonces, lv.inj, lv.unused, lv.light, lv.ledger, lv.early, lv.recorded⟩⟩
  obtain ⟨s', op', ns, sp, rfl, hns⟩ := wipe_cases w
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  have cm : e.cm = e'.cm := by
    have := hns k
    rw [hn, show ns k = some e' from hn'] at this
    exact (congrArg Nonce.cm (Option.some.inj this)).symm
  obtain ⟨N, en, n1, n2⟩ := left_notes g u (.nonce o.kid) o.S ds { dL.b with lost := L }
  obtain ⟨lo, o', ho', made, -⟩ := lv.nonces k e hn
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨hd, eh, made⟩ := made free
  obtain ⟨-, -, -, -, pd, pads, -, -, -, -, key⟩ := lv.opened o ho
  have shown (ρ off) : runAt (manyHostL P U W (u + 1)) γ (many P I (.signer u (.open r.count (formatted ctx M) ρ (dL.s.1.1.2, off)))) tR =
      P.nonce.map fun y => (some (enc P.b (image dL.s.1.1.2 (rotP ρ y))), tR.1, { tR.2 with slots := (update tR.2.slots u
        (some (.real { st with sessions := (update st.sessions r.count
        (some ⟨muAt (bare g) (PK.of dL.s.1.1 t) (formatted ctx M), chAt (bare g) (muAt (bare g) (PK.of dL.s.1.1 t) (formatted ctx M))
          (steered P.R dL.s.1.1.2 (dec (off + enc P.b (image dL.s.1.1.2 (rotP ρ y))))), y.1, ρ⟩)) }))) }) := by
    rw [signer_step hst, R.matrix.2]
    simp only [Many.lateStepWith, Many.stepWith, key t ht, lv.unused _ le_rfl]
    rw [if_pos lt]
    simp only [digest, challengeOf, fixed_bind, fixed_draw', fixed_lookAt, hgR, PMF.pure_bind, fixed_pure, PMF.map,
      PMF.bind_bind, comp_def, signer, rounded]
    rfl
  have body : nonceBody { dL.b with noted := N, lost := L } u k = nonceBody dL.b u k := rfl
  simp only [ho, ht, update_self, Run.vouch, left_bind, en, left_map, showNonceBox,
    left_show (b := { dL.b with noted := N, lost := L }) g u eh made, runAt_bind, runAt_map, runAt_boxed γ (manyHostL_hash _), hgR,
    leftAt_notes ∅ u, runAt_othersNonce _ tR.2.table, shown, showAs, eh, runAt_sample, PMF.bind_bind,
    PMF.pure_bind, comp_def, left_pure, runAt_pure, Option.getD_some, Option.elim_some, enc_image_rotP, rot_neg_rot,
    update_idem, body, ← cm, ← PMF.bind_pure_comp, Except.isOk, Except.toBool, if_true]
  have old {j e' x} (c : update r.nonces k (some x) j = some e') (ne : j ≠ k) : r.nonces j = some e' :=
    (update_of_ne ne ..).symm.trans c
  have below {j e'} (c : r.nonces j = some e') (hb : e'.bound ≠ none) : dR.slots u j < r.count := by
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 hb
    obtain ⟨-, o', -, -, k2⟩ := lv.nonces j e' c
    exact (k2 β hβ).2.1
  have out : r.count ∉ D := fun c => lt_irrefl _ (mem_range.1 (lv.ledger.1 c))
  have keep {x d p} {b' : Box P U} {z} (h : PadOK g dL.b x d p) (e : b'.known = ⟨.nonce o.kid r.i, z⟩ :: dL.b.known)
      (ne : Label.nonce o.kid r.i ≠ x) : PadOK g b' x d p := h.cons e ne
  subst hg
  refine .bind _ fun y _ => .bind _ fun op _ => follows_pure rfl (reveal_close R hL not_false nofun rfl
    (by simp only [sR, Held.put, update_idem]; rfl) ?_ ⟨rfl, rfl, rfl, rfl, fun _ c => ho.symm.trans c, fun _ c => ht.symm.trans c⟩
    ⟨gd.1, gd.2.1, fun o' c => gd.2.2 o' (ho.trans c)⟩ le_rfl rfl (fun h v c => ?_) (fun _ m => .tail _ m)
    (fun x m dg pd c => (written_show (c := dL.b) x m dg pd c).elim (fun z => .tail _ (R.written x m dg pd z)) id) rfl ⟨rfl, rfl, rfl⟩
    (fun ℓ ne => update_of_ne ne ..) (update_self ..) (D := D) (update_self ..) (⟨fun c => (nomatch c), fun o' c => ?_,
      fun j e' c => ?_, fun j j' e₁ e₂ c₁ b₁ c₂ b₂ eq => ?_, fun j l => ?_, fun j e' c => ?_,
      ⟨lv.ledger.1.trans (range_mono (Nat.le_succ _)), lv.ledger.2.1,
        fun j => le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (lv.ledger.2.2 j)⟩, fun c => (nomatch c), fun j e' β c hβ => ?_⟩))
  · simp only [wipe, wipe_update]
    exact congrArg (fun z : Run I.PK P.b => (⟨z.p, z.L, z.h, z.i, z.s, z.op, z.cm, some o, some t, update z.nonces k _, z.made,
      r.count + 1, z.answered, z.ledger, z.spent⟩ : Run I.PK P.b)) w
  · by_cases z : h = hd
    · subst z; cases (update_self h none dL.b.made).symm.trans c
    · exact (update_of_ne z ..).symm.trans c
  · cases c
    obtain ⟨a1, a2, a3, a4, pd', pads', a5, a6, a7, a8, a9⟩ := lv.opened o ho
    exact ⟨a1, a2, a3, fun x m => n1 _ (a4 x m), pd', pads', .tail _ a5, fun x m ne => keep (a6 x m ne) rfl nofun, a7, a8,
      fun t' c => a9 t' (ht.trans c)⟩
  · by_cases ne : j = k
    · subst ne
      obtain rfl := put_some c
      refine ⟨lo, o, rfl, fun c => (nomatch c), fun β c => ?_⟩
      cases c
      simp only [update_self]
      refine ⟨own, Nat.lt_succ_self _, out, n2, _, fun i => padNext (tableOf γ tL.2.table) { dL.b with noted := N, lost := L } (.nonce o.kid i), .head _,
        fun x _ ne => (padNext_ok _ _ _).cons rfl fun c => ne (Label.nonce.inj c).2.symm, ?_⟩
      rw [chWith, rot_sub, ← sub_add]
      simp only [mu_bare, Run.place]
    · obtain ⟨l, o', ho', m1, m2⟩ := lv.nonces j e' (old c ne)
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      simp only [update_of_ne ne]
      refine ⟨l, o, rfl, fun b => ?_, fun β hβ => ?_⟩
      · rw [nonceBody_skip (b := dL.b) eh rfl ne]
        exact (m1 b).skip (fun v => ne (by have := (handle_eq.1 eh).2; omega)) ..
      obtain ⟨a1, a2, a3, a4, pd', pads', a5, a6, a7⟩ := m2 β hβ
      exact ⟨a1, Nat.lt_succ_of_lt a2, a3, fun x m => n1 _ (a4 x m), pd', pads', .tail _ a5,
        fun x m z => keep (a6 x m z) rfl fun c => z (Label.nonce.inj c).2.symm, by rw [update_of_ne a2.ne]; exact a7⟩
  · by_cases n₁ : j = k <;> by_cases n₂ : j' = k
    · rw [n₁, n₂]
    · subst n₁; rw [update_self, update_of_ne n₂] at eq; exact absurd (below (old c₂ n₂) b₂) (by omega)
    · subst n₂; rw [update_self, update_of_ne n₁] at eq; exact absurd (below (old c₁ n₁) b₁) (by omega)
    · rw [update_of_ne n₁, update_of_ne n₂] at eq
      exact lv.inj j j' e₁ e₂ (old c₁ n₁) b₁ (old c₂ n₂) b₂ eq
  · dsimp only at l ⊢
    rw [update_of_ne (by omega)]; exact lv.unused j (by omega)
  · by_cases ne : j = r.count
    · subst ne; rw [← put_some c]; dsimp only; exact light_chAt (bare (tableOf γ tL.2.table)) _ _
    · exact lv.light j e' ((update_of_ne ne ..).symm.trans c)
  · dsimp only
    rw [update_of_ne fun c : i = r.count => out (c ▸ hi)]
  · by_cases ne : j = k
    · subst ne
      obtain rfl := put_some c
      cases hβ
      rw [update_self, update_self]
    · rw [update_of_ne ne, update_of_ne (below (old c ne) (by rw [hβ]; nofun)).ne]
      exact lv.recorded j e' β (old c ne) hβ
end Nilas.U.Hands
