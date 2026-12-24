import DevicePrivacy.LedgerRules.PrivacyReorderArchive
import DevicePrivacy.LedgerRules.LiveDuty
import DevicePrivacy.LedgerRules.PartWireForms
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The core under two orders: Prove, strangers, and what the witnesses of a statement say. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {two : Bool} {R : Nat}
theorem mapM_left {α β γ} {S : β → γ → Prop} {f : α → Option β} {g : α → Option γ} (k : ∀ x y, f x = some y → ∃ z, g x = some z ∧ S y z) :
    ∀ {s : List α} {r}, s.mapM f = some r → ∃ r', s.mapM g = some r' ∧ F2 S r r'
  | [], _, e => by cases e; exact ⟨[], rfl, .nil⟩
  | x :: s, _, e => by
    obtain ⟨y, t, a, b, rfl⟩ := mapM_cons_some e
    obtain ⟨z, p, q⟩ := k x y a; obtain ⟨r', u, v⟩ := mapM_left k b
    exact ⟨z :: r', by rw [mapM_cons, p, u]; rfl, .cons q v⟩
theorem wits_rel {p : Plan W} {nk an find hist hist' sig ws} (k : ∀ ps rows, hist ps = some rows → ∃ r, hist' ps = some r)
    (e : p.wits o P nk an find hist sig = some ws) : ∃ ws', p.wits o P nk an find hist' sig = some ws' ∧
      F2 (fun w w' => ∃ r, w' = ({ w.1 with hist := r }, w.2)) ws ws' := by
  refine mapM_left (fun ⟨⟨c, hx, lk, pv⟩, i⟩ y a => ?_) e
  obtain ⟨ps, a1, a⟩ := bind_some a; obtain ⟨rows, a2, a⟩ := bind_some a; cases a
  obtain ⟨r, q⟩ := k _ _ a2
  exact ⟨_, by dsimp only; rw [a1]; show (hist' _ >>= _) = _; rw [q]; rfl, r, rfl⟩
theorem chk_mono (hP : P.Ok) {hr x rs} {ps ps' : Ps W} (h : F2 (fun p p' => p'.2 = p.2 ∧ (p'.1 = true → p.1 = true)) ps ps')
    (a : P.ok (gapChk P two (val o) hr x ps rs) = true) : P.ok (gapChk P two (val o) hr x ps' rs) = true := by
  rw [gapChk_iff o P two hP] at a ⊢; rw [h.map_eq (f := (·.2)) (g := (·.2)) fun _ _ _ _ r => r.1]
  refine ⟨a.1, ?_⟩; replace a := a.2; generalize foldl _ _ rs = cur at a
  induction h generalizing cur with
  | nil => exact nofun
  | @cons y _ _ _ r _ ih => cases cur with
    | nil => exact nofun
    | cons u cur => exact forall_mem_cons.2 ⟨fun q => a (y, u) (.head _) (r.2 q), ih cur fun q m => a q (.tail _ m)⟩
theorem on_keys {α} (f : α → Bool × W × U) : ∀ (bs : List Bool) (ps : List α), bs.length = ps.length →
    F2 (fun p p' => p'.2 = p.2 ∧ (p'.1 = true → p.1 = true)) (ps.map f) ((bs.zip ps).map fun q => (q.1 && (f q.2).1, (f q.2).2))
  | [], [], _ => .nil
  | _ :: bs, _ :: ps, e => .cons ⟨rfl, fun q => (Bool.and_eq_true_iff.1 q).2⟩ (on_keys f bs ps (Nat.succ.inj e))
theorem birth_no : birth o P (noPath o P) = 0 := by
  have : ∀ n, ofBits (replicate n false) = 0 := fun n => by induction n with | zero => rfl | succ n ih => show 2 * ofBits _ + 0 = 0; rw [ih]
  simp only [birth, noPath, drop_replicate, map_replicate, val, this]; rfl
abbrev H1 (P : Par) (two R) := hGap (emp P) two R
theorem run_wide {Hs vs s} (r : Run o P Hs vs s) : ∀ v ∈ vs, v.pairs.length ≤ 2 ^ P.dI := by
  induction r with | nil => exact nofun | snoc _ f _ ih => exact all_app ih (all_one (Nat.le_of_lt f.2.1))
def SR (o : Ops W) (l : W → W → Bool) (P : Par) (two : Bool) (R : Nat) (s s' : Stp W) : Prop := (∃ x w r, s = .own (.v x) (.v [] w) ∧ s' = .own (.v x) (.v [] { w with hist := r }) ∧
  ChainCircuits.R o (emp P) (H1 P two R) box (.v x) (.v [] w) = some [] ∧ ChainCircuits.R (reO o l) (emp P) (H1 P two R) box (.v x) (.v [] { w with hist := r }) = some []) ∨
  ∃ x w, s = .own (.s x) (.s w) ∧ s' = s
theorem prove_re (g : Agree Q o.lt l) (c : Closed o Q) (hP : (emp P).Ok) (ho : Gap.Ord l) (hn : Safe.NumInj o) (hl : two = true → P.lag = 0)
    {a : Arch W (Win W)} (A : ArchOk (reO o l) (emp P) (H1 P two R) a) (v : ViewQ Q a.views) {nk p fee n z}
    (e : prove o (emp P) (H1 P two R) a nk p [] fee n = some z) :
    ∃ z', prove (reO o l) (emp P) (H1 P two R) a nk p [] fee n = some z' ∧ z'.1 = z.1 ∧ F2 (SR o l P two R) z.2 z'.2 := by
  obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
  rw [proveWith_eq] at e; obtain ⟨ws, e, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e, q⟩ := Option.filter_eq_some_iff.1 ‹Option.filter _ _ = some ws›
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 q
  obtain ⟨ws', e', r⟩ := wits_rel (fun _ _ => build_re g c ho (v.take n)) e
  have e' : p.wits (reO o l) (emp P) nk an (a.find (reO o l) (emp P) n) ((H1 P two R).build (reO o l) (a.views.take n)) [] = some ws' :=
    Eq.trans (by krfl) e'
  have b : p.body (reO o l) (emp P) (H1 P two R) ((emp P).x an.n) fee ws' = p.body o (emp P) (H1 P two R) ((emp P).x an.n) fee ws := by
    unfold Plan.body; simp only [flatMap_def]
    rw [r.map_eq (f := fun w => w.1.pos.map fun y => (y.g0 (val o) (emp P) (H1 P two R) w.1.rho w.1.e, y.g1 (val o) (emp P) (H1 P two R) w.1.rho w.1.e))
      fun _ _ _ _ ⟨_, q⟩ => by subst q; rfl]; rfl
  generalize p.body o _ _ _ fee ws = bd at *
  obtain ⟨n1, _, ⟨sn, rn, hr⟩, _⟩ := A.spec.anc.opn n an ea
  have ln : (a.views.take n).length = an.n := by rw [n1, length_take]; exact Nat.min_eq_left (A.spec.anc.le ea)
  have key : ∀ x w t s, ({ w with hist := t }, s) ∈ ws' → ChainCircuits.R o (emp P) (H1 P two R) box (.v x) (.v [] w) = some [] →
      ChainCircuits.R (reO o l) (emp P) (H1 P two R) box (.v x) (.v [] { w with hist := t }) = some [] := fun x w t s m a => by
    obtain ⟨⟨m1, _, m2, _⟩, m3, m4, _⟩ := wits_mem e' _ m
    have a := (LedgerRules.ite_some a).1
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨⟨a1, ⟨a2, a3⟩, _⟩, a4⟩ := a
    obtain ⟨h1, h2⟩ := (hGap_law (reO o l) two hP R ho hn hl).build_ok rn (by rw [length_map]; exact a2) (forall_mem_map.2 fun y my _ => by
      show (birth (reO o l) (emp P) y.path).toNat ≤ _
      rcases m4 y my with u | ⟨_, u⟩
      · rw [u, birth_no]; exact Nat.zero_le _
      · rw [ln, n1]; exact ((A.find hP ea _).1 _ u).2.2) m3 (run_wide rn)
    refine ite_eq_left ?_
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨a1, ⟨a2, a3⟩, h1⟩, ?_⟩
    unfold V at a4 ⊢; rw [gap_ok_append, Bool.and_eq_true] at a4 ⊢
    rw [← hr, ← m2, ln, ← m1] at h2
    exact ⟨a4.1, chk_mono hP (on_keys _ _ _ (by simp only [VPub.on, length_map]; exact a1.trans a2.symm)) h2⟩
  have vo := (vOk_iff o (emp P) (H1 P two R) box).1 q2
  refine ⟨([(bd, an.n, an.word (reO o l) (emp P))], (tabOf (reO o l) (emp P) bd (an.word (reO o l) (emp P)) ws').map fun y => .own y.1 y.2),
    Option.bind_eq_some_iff.2 ⟨an, ea, by
    rw [proveWith_eq, e', Option.filter_some, ite_eq_left, Option.map_some, b]
    rw [b, Bool.and_eq_true]
    refine ⟨Eq.trans (congrArg _ (all_eq r fun _ _ ⟨_, q⟩ => by subst q; rfl)) q1, (vOk_iff _ _ _ box).2 fun k w' u => ?_⟩
    obtain ⟨w, u', t, rfl⟩ := (OR.get r.flip k).left u
    exact key _ _ _ _ (mem_of_getElem? u) (vo k w u')⟩, rfl, ?_⟩
  have := (r.zipIdx 0).imp (S := fun y y' => F2 (SR o l P two R) [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y.2)) (.v [] y.1.1), .own (.s (bd.spub o (emp P) y.2)) (.s y.1.2)]
      [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y'.2)) (.v [] y'.1.1), .own (.s (bd.spub o (emp P) y'.2)) (.s y'.1.2)]) fun ⟨w, k⟩ m ⟨w', _⟩ m' ⟨⟨t, u⟩, u'⟩ => by
    cases u; cases u'
    have := vo k w (mem_zipIdx_iff_getElem?.1 m)
    exact .cons (.inl ⟨_, _, _, rfl, rfl, this, key _ _ _ _ (fst_mem_of_mem_zipIdx m') this⟩) (.cons (.inr ⟨_, _, rfl, rfl⟩) .nil)
  rw [show tabOf (reO o l) (emp P) bd (an.word (reO o l) (emp P)) ws' = tabOf o (emp P) bd (an.word o (emp P)) ws' by krfl]
  simp only [tabOf, map_flatMap]
  generalize ws.zipIdx = s at this; generalize ws'.zipIdx = s' at this
  induction this with | nil => exact .nil | cons x _ ih => exact x.app ih
theorem mapM_perm {α β : Type} {f : α → Option β} {a b : List α} (p : a ~ b) : OR (· ~ ·) (a.mapM f) (b.mapM f) := by
  have : ∀ {a : List α} {r}, a.mapM f = some r → r = a.filterMap f := fun {a} => by
    induction a with
    | nil => intro _ e; cases e; rfl
    | cons x a ih => intro _ e; obtain ⟨y, t, u, v, rfl⟩ := mapM_cons_some e; rw [filterMap_cons, u, ih v]
  have ex : ∀ {a b : List α} {r}, a ~ b → a.mapM f = some r → ∃ r', b.mapM f = some r' := fun p e =>
    let ⟨r, q, _⟩ := gap_mapM f _ fun x m => (by obtain ⟨_, _, u⟩ := mapM_all e x (p.symm.subset m); rw [u]; rfl); ⟨r, q⟩
  exact .of (fun r e => let ⟨r', q⟩ := ex p e; ⟨r', q, this e ▸ this q ▸ p.filterMap f⟩) fun r e => let ⟨_, q⟩ := ex p.symm e; q ▸ rfl
theorem agg_perm (hP : P.Ok) {X} (a : Arch W X) (op) {ks ks' : List (Pack W)} (p : F2 (· ~ ·) ks ks') : OR (fun y y' => y.1 ~ y'.1 ∧ y.2 ~ y'.2 ∧
    ∀ s ∈ y.2, ∃ o' ps, s = .via o' ps ∧ ps ⊆ ks.flatMap (Pack.facts o P)) (agg o P a op ks) (agg o P a op ks') := by
  cases op with
  | merge =>
    show OR _ (ite _ _ _) (ite _ _ _); rw [one_perm (flat_perm p)]
    split; exact .some ⟨flat_perm p, .nil, nofun⟩; exact .none
  | cut => cases p with
    | nil => exact .none
    | cons x r => exact .some ⟨by simp only [← (flat_perm r).any_eq]; exact x.filter _, .nil, nofun⟩
  | lift d => cases p with
    | nil => exact .none
    | cons x r => cases r with
      | cons => exact .none
      | nil =>
        refine OR.same fun an _ => (mapM_perm (x.filter _)).bind fun st st' e _ q => .some ⟨x.map _, q.flatten, fun s m => ?_⟩
        obtain ⟨t, mt, m⟩ := mem_flatten.1 m
        obtain ⟨y, my, e⟩ := LedgerRules.mapM_mem e t mt
        obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨j, mj, rfl⟩ := mem_map.1 m
        refine ⟨_, _, rfl, cons_subset.2 ⟨mem_append_left _ (mem_flatMap.2 ⟨y, (mem_filter.1 my).1, mem_flatMap.2 ⟨j, mj, ?_⟩⟩), nil_subset _⟩⟩
        simp [hP.on]
end DevicePrivacy.LedgerRules.Criterion.TwoOrders
