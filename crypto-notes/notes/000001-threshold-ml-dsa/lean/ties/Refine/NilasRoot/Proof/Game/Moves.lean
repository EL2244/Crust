import Refine.NilasRoot.Proof.Game.Tables
import Refine.Nilas.Proof.Game.All
import Refine.Nilas.Proof.Game.Carry
import Refine.Nilas.Proof.Game.Win
import Refine.NilasRoot.Proof.Approver
/-! # Each move has the same reply on the code and through the reduction -/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Classical
open Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Root Vouched Fields sharedH testVouches certContext)

variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} {n : ℕ} {C : Calls Y}
  (F : Face Y root) (W : Tester C.toOutside) (t : Tables Y Z₀) (a : Rho × Mat) (ps : List Party)

/-! ## Certificates on bytes -/
theorem certOf_eq (O : Oracles) (l c : Slice U8) : certOf W a l c =
    (vouchedOf O (listOf (bytes l.val)).2 (listOf (bytes l.val)).1 (bytes c.val)).map fun c => recast c c.L c.vouches := by
  unfold certOf vouchedOf
  dsimp only
  split
  · cases termsOf _ with
    | none => rfl
    | some τ => simp only [Option.bind_some]; split <;> rfl
  · rfl
theorem certOf_some {l c : Slice U8} {v} (h : certOf W a l c = some v) : let L := (listOf (bytes l.val)).1
    v.L = L ∧ v.S = (((bytes c.val).drop 1).take L.t).map Fin.val ∧ 1 + L.t ≤ (bytes c.val).length ∧
      ((bytes c.val).getD 0 0).val = L.t ∧ (∀ σ ∈ v.vouches, σ ≠ []) ∧
      PK.encode ⟨v.rho, 0, v.t1⟩ = ((bytes c.val).drop (1 + L.t)).take 1952 ∧
      ∃ τ ∈ termsOf ((bytes c.val).drop (1 + L.t + 1952)), v.terms = τ.1 := by
  unfold certOf vouchedOf at h
  dsimp only at h
  split at h
  swap; · cases h
  next h1 =>
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨τ, hτ, hw⟩ := Option.bind_eq_some_iff.1 hw
  split at hw
  swap; · cases hw
  next h2 =>
  cases hw
  refine ⟨rfl, rfl, by omega, h1.2, fun σ hσ e => ?_, encode_read _ (by
    rw [List.length_take, List.length_drop]; omega) _, τ, hτ, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hσ
  have := congrArg List.length e
  have hj := Nat.mul_le_mul_right (sigLen (listOf (bytes l.val)).2) (Nat.succ_le_of_lt (List.mem_range.1 hj))
  have : 0 < sigLen (listOf (bytes l.val)).2 := by unfold sigLen; split <;> omega
  rw [Nat.succ_mul, Nat.mul_comm j] at hj
  simp only [List.length_take, List.length_drop, List.length_nil] at *
  omega
/-- What stock Verify takes. -/
abbrev taken (k m σ : Bytes) : Prop := (C.O t.nilas a).verify (setOf k) k m σ = true
/-- The parameters at the threshold `T`. -/
abbrev atT (Y : Setting) (T : ℕ) : Nilas.Params := { Y.P with T := T }
/-- The hash of a list, from the table or from the tester. -/
def hashOf (x : Bytes) (L : Nilas.Committee Bytes) : Dig := if (listOf x).2 = Y.set then t.nilas (.list L) else W.hash x
theorem setOf_key {x : Bytes} (wf : ListWf x) {j k} (h : (listOf x).1.key j = some k) : setOf k = (listOf x).2 := by
  have len := keys_length wf k (by
    unfold Nilas.Committee.key at h; split at h; · cases h
    exact List.mem_of_getElem? h)
  have s : (listOf x).2 = 65 ∨ (listOf x).2 = 87 := wf.2.1
  unfold setOf
  rcases s with s | s <;> rw [s] at len ⊢ <;> simp [len]
theorem fixed_tests (x : Bytes) (v : Vouched (judge (W.V a))) : Common.fixed t.nilas (tests W x v) =
    PMF.pure (passed (atT Y v.L.t) (hashOf W t x v.L) (taken (C := C) t a) v) := by
  let g : Y.Table := fun | .list L => hashOf W t x L | z => t.nilas z
  refine (fixed_via t.nilas g (fun z => ?_) _).trans (fixed_test (P := atT Y v.L.t) g _ (fun k m σ => ?_) v)
  · cases z <;> try rfl
    dsimp only [g, hashOf]; split <;> rfl
  · exact (fixed_via g (fun y => t.nilas (.h y)) (fun _ => rfl) _).trans
      ((fixed_via t.nilas (fun y => t.nilas (.h y)) (fun _ => rfl) _).symm.trans (W.verify t.nilas a k m σ))
theorem formed_eq (H : Claim) {l c : Slice U8} (p : Policy) (now : U64) (hl : ListGood (bytes l.val)) (hc : Short c) (anchor)
    (hr : ∀ r ∈ anchor, HoldsAnchor r (anchorOf r)) :
    @formed { toExt := C.X (C.O t.nilas a) } l p c now anchor = some (((certOf W a l c).bind fun v =>
      passed (atT Y v.L.t) (hashOf W t (bytes l.val) v.L) (taken (C := C) t a) v).bind fun f =>
        if Allows p f.terms now.val then stringFor W anchor f else none) := by
  have hX := (C.runs t.nilas a).1
  obtain ⟨hs, -, -, ha⟩ := H.2 (C.O t.nilas a)
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (hs { toExt := C.X (C.O t.nilas a) } l p hX)
  unfold formed
  rw [value_ok e, Option.bind_some]
  rcases r with ap | k
  swap; · exact absurd hl h.2
  obtain ⟨-, hL, rfl⟩ := h
  have big := usize_big
  have both := ha _ (atT Y (listOf (bytes l.val)).1.t) _ { toExt := C.X (C.O t.nilas a) } ap c now hX hL hl.2 rfl
    (by unfold Short at hc; omega)
  have e : tested (C.O t.nilas a) (listOf (bytes l.val)).2 (atT Y (listOf (bytes l.val)).1.t) (listOf (bytes l.val)).1
      (bytes c.val) = (certOf W a l c).bind fun v =>
        passed (atT Y v.L.t) (hashOf W t (bytes l.val) v.L) (taken (C := C) t a) v := by
    have facts := fun v => certOf_some W a (l := l) (c := c) (v := v)
    rw [certOf_eq W a (C.O t.nilas a)] at facts ⊢
    unfold tested
    cases hv : vouchedOf (C.O t.nilas a) (listOf (bytes l.val)).2 (listOf (bytes l.val)).1 (bytes c.val) with
    | none => rfl
    | some v =>
      have eL : v.L = (listOf (bytes l.val)).1 := (facts _ (by rw [hv]; rfl)).1
      have := eval_test (P := atT Y (listOf (bytes l.val)).1.t) (ans (C.O t.nilas a) (listOf (bytes l.val)).2 Y.row.b)
        (fun k m σ => (C.O t.nilas a).verify (listOf (bytes l.val)).2 k m σ = true) v
      have eh : ∀ L, L = (listOf (bytes l.val)).1 →
          ans (C.O t.nilas a) (listOf (bytes l.val)).2 Y.row.b (.list L) = hashOf W t (bytes l.val) L := by
        rintro _ rfl
        unfold hashOf; split
        · next s =>
          exact (congrArg (fun s => ans (C.O t.nilas a) s Y.row.b (.list (listOf (bytes l.val)).1)) s).trans
            (C.tables t.nilas a (.list _) (by rw [← s]; exact ⟨hL.1, hL.2.2.2.2.1⟩))
        · next s => exact W.apart t.nilas a _ hl.1 s
      rw [eh _ eL, passed_congr (φ' := taken (C := C) t a) (fun j k hk m σ => by rw [taken, setOf_key hl.1 (eL ▸ hk)])] at this
      refine (congrArg Option.join this).trans ?_
      show passed _ _ _ _ = passed (atT Y v.L.t) _ _ _
      rw [show v.L.t = (listOf (bytes l.val)).1.t from congrArg (·.t) eL]; rfl
  rw [e, W.fixed] at both
  generalize ((certOf W a l c).bind fun v => passed (atT Y v.L.t) (hashOf W t (bytes l.val) v.L) (taken (C := C) t a) v) = w
    at both ⊢
  rcases anchor with _ | r
  · obtain ⟨r, e, h⟩ := WP.spec_imp_exists both.1
    dsimp only [Option.elim]
    rw [value_ok e, Option.map_some]
    rcases w with _ | f
    · obtain ⟨k, rfl, -⟩ := h; rfl
    · dsimp only [Option.bind_some] at h ⊢
      split_ifs at h ⊢
      · obtain ⟨s, rfl, h⟩ := h; exact congrArg (fun x => some (some (Nilas.formatted certContext x))) h
      · subst h; rfl
  · obtain ⟨r', e, h⟩ := WP.spec_imp_exists (both.2 r _ (hr r rfl))
    dsimp only [Option.elim]
    rw [value_ok e, Option.map_some]
    rcases w with _ | f
    · obtain ⟨k, rfl, -⟩ := h; rfl
    · dsimp only [Option.bind_some, stringFor, Option.elim] at h ⊢
      split_ifs at h ⊢
      · subst h; rfl
      · revert h
        cases _root_.NilasRoot.X509.string (anchorOf r) (W.serial f.bytes) (List.ofFn f.h) (keyBytes f) f.terms with
        | none => rintro rfl; rfl
        | some M => rintro ⟨s, rfl, h⟩; exact congrArg (fun x => some (some (Nilas.formatted [] x))) h
      · subst h; rfl
theorem forms_of {both : Prop} {anchor f m} (hb : ∀ r ∈ anchor, both) (h : m ∈ stringFor W anchor f) : Forms both f m := by
  rcases anchor with _ | r
  · exact .inl (Option.some.inj h).symm
  · dsimp only [stringFor, Option.elim] at h
    split at h
    · cases h
    obtain ⟨M, hM, e⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨hb r rfl, _, _, M, hM, e.symm⟩
theorem check_marked (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) {v : Vouched (judge (W.V a))} {f}
    (hk : ∀ j k, v.L.key j = some k → setOf k = Y.set) (h : passed Y.P (t.nilas (.list v.L)) (taken (C := C) t a) v = some f) :
    Common.fixed t.nilas (check Y (marked a v)) = PMF.pure (some f) := by
  obtain ⟨sh, rfl, hv⟩ := passed_some h
  have sh' : Shaped Y.P (recast (v := lenient Y) (marked (Y := Y) a v) v.L (marked (Y := Y) a v).vouches) :=
    ⟨⟨sh.1.1, sh.1.2.1, sh.1.2.2.1, sh.1.2.2.2.1, sh.1.2.2.2.2.1, by
      simp [recast, marked, sh.1.2.2.1, sh.1.2.2.2.2.2]⟩, sh.2⟩
  rw [fixed_check nd _ _ fun e => by
    have := sh.1.2.2.1; have := sh.1.2.1; have := sh.1.1.1
    rw [show v.S = [] from e, List.length_nil] at *; omega, passed]
  refine congrArg PMF.pure ((dif_pos sh').trans (if_pos fun x hx => ?_))
  have e : v.S.zip (marked (Y := Y) a v).vouches = (v.S.zip v.vouches).map fun x =>
      (x.1, if ∃ k ∈ v.L.key x.1, fix 32 k = a.1 then [] else x.2) := by
    refine List.ext_getElem (by simp [marked]) fun i h1 h2 => by simp [marked]
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (e ▸ hx)
  obtain ⟨k, hk', w⟩ := hv y hy
  rw [taken, hk _ k hk'] at w
  refine ⟨k, hk', ?_⟩
  by_cases c : ∃ k ∈ v.L.key y.1, fix 32 k = a.1
  · exact .inl (if_pos c)
  · exact .inr ((congrArg (fun σ => Common.fixed t.nilas ((Y.K.verify k _ σ).via Nilas.hashH)) (if_neg c)).trans
      (C.vouch t.nilas a k _ _ (fun e => c ⟨k, hk', e⟩) w))
theorem passed_fit {x : Bytes} (fits : Fits Y x) {v : Vouched (judge (W.V a))} (eL : v.L = (listOf x).1) (φ) :
    passed (atT Y v.L.t) (hashOf W t x v.L) φ v = passed Y.P (t.nilas (.list v.L)) φ v := by
  rw [hashOf, if_pos fits.2.1, show v.L.t = Y.T from eL ▸ fits.2.2]
theorem check_sent (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) {x : Bytes} (wf : ListWf x) {v : Vouched (judge (W.V a))} {f}
    (eL : v.L = (listOf x).1) (h : passed (atT Y v.L.t) (hashOf W t x v.L) (taken (C := C) t a) v = some f) :
    Common.fixed t.nilas (check Y (sent a x v (some f))) = PMF.pure (some f) := by
  unfold sent; split
  · next fits =>
    exact check_marked W t a nd (fun j k hk => (setOf_key wf (eL ▸ hk)).trans fits.2.1) ((passed_fit W t a fits eL _).symm.trans h)
  · exact fixed_foreign ..

/-! ## The relation -/
def Passed (u : Pass root) (u' : _root_.NilasRoot.Pass (join F n)) : Prop := u'.move = u.move ∧ ListGood (bytes u.list.val) ∧
  ∃ v, certOf W a u.list u.cert = some v ∧ (Fits Y (bytes u.list.val) → u'.cert = marked a v) ∧
    (∃ sh : Shaped (atT Y v.L.t) v, u'.fields = fieldsOf (hashOf W t (bytes u.list.val) v.L) v sh) ∧
    Allows u.policy v.terms u.now.val ∧ ∃ y ∈ root.names u.move, Forms F.both u'.fields y.2
structure Related (T : Tab) (s : State root) (u : Notes) (m : (join F n).game.σ) : Prop where
  (leaf : Rel' (C.O t.nilas a) ps s.leaf u T m.2.2.2) (frame : m.2.2.1 = (a, keysOf ps)) (held : m.2.1 = s.held)
  (passes : List.Forall₂ (Passed F W t a) s.passes m.1.passes)
abbrev Same (T : Tab) {α : Type} (v : α × State root) (w : (α × Notes) × (join F n).game.σ) : Prop :=
  v.1 = w.1.1 ∧ Related F W t a ps T v.2 w.1.2 w.2

theorem free_of {ctx : Bytes} (M : Bytes) (h3 : label "nilas-root/" <+: certContext)
    (h : (ctx.length ≤ 255 ∧ ctx ≠ [] ∧ ¬ label "nilas-root/" <+: ctx) ∨ F.Other ctx ∨
      F.both ∧ _root_.NilasRoot.X509.Units (Nilas.formatted ctx M)) : Free F.both (Nilas.formatted ctx M) := by
  rcases h with h | (rfl | rfl | ⟨rfl, h⟩) | ⟨-, u⟩
  · exact .inl (.inl ⟨ctx, M, h.1, h.2.1, fun e => h.2.2 (e ▸ h3), rfl⟩)
  · exact .inl (.inl ⟨_, M, by decide, by decide, by decide, rfl⟩)
  · exact .inl (.inl ⟨_, M, by decide, by decide, by decide, rfl⟩)
  · exact .inr (.inl ⟨h, M, rfl⟩)
  · exact .inr (.inr u)

theorem follows' (H : Claim) (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) (r : root.I) (x : Move Y root) (hx : ∀ y, x ≠ .leaf y)
    (T s u) (m : (join F n).game.σ) (h : Related F W t a ps T s u m) :
    Coupled (Same F W t a ps T) 1 0 (Common.fixed t (host F C.toOutside (C.O t.nilas a) (r, a, ps.map Party.key) x s))
      (under' t (relay F W (r, a, ps.map Party.key) x u) m) := by
  obtain ⟨d, ρ, ak, m⟩ := m
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h2 h3
  have still : ∀ {α : Type} (y : α), Coupled (Same (n := n) F W t a ps T) 1 0 (PMF.pure (y, s))
    (PMF.pure ((y, u), d, s.held, (a, keysOf ps), m)) := fun y => Coupled.pure ⟨rfl, h1, rfl, rfl, h4⟩
  cases x with
  | own z => exact still (t (.inr z))
  | leaf x => exact absurd rfl (hx x)
  | root x ctx M =>
    obtain ⟨b, e, hb⟩ := WP.spec_imp_exists (H.1.2.1 ctx)
    simp only [host, relay, value_ok e, hb, bytes_length]
    split
    · next c =>
      rw [fixed_map, fixed_ofRoot, under_map, under_root t x d _ _ fun y hy => (c y hy).elim (fun c' => by
        rw [c'.2]; exact free_of F _ H.1.1.2.1 (by rw [bytes_length, ← c'.2]; exact c'.1)) fun e => .inl (.inr e), PMF.map_comp]
      exact Coupled.map ((Coupled.refl _).mono (fun v w e => e ▸ ⟨rfl, h1, rfl, rfl, h4⟩) le_rfl le_rfl)
    · exact still _
  | approve x l p c now anchor =>
    rw [host, relay]
    split
    swap; · exact still _
    next g =>
    rw [formed_eq W t a H p now g.1.2.1 g.2 anchor fun r hr => (g.1.2.2 r hr).2.2]
    dsimp only
    cases hv : certOf W a l c with
    | none => rw [if_neg (by simp)]; exact still _
    | some v =>
      rw [Option.elim_some, under_bind, under_oracles, fixed_tests W t a, PMF.pure_map,
        PMF.pure_bind, Option.bind_some]
      dsimp only
      cases hf : passed (atT Y v.L.t) (hashOf W t (bytes l.val) v.L) (taken (C := C) t a) v with
      | none => rw [if_neg (by simp), if_neg (by simp)]; exact still _
      | some f =>
        obtain ⟨sh, ef, -⟩ := passed_some hf
        have et : f.terms = v.terms := by rw [ef]; rfl
        rw [Option.bind_some, Option.bind_some, et]
        by_cases al : Allows p v.terms now.val
        swap; · rw [if_neg al, if_neg (by simp), if_neg fun c => al c.1]; exact still _
        rw [if_pos al]
        by_cases nm : ∃ y ∈ root.names x, y.2 ∈ stringFor W anchor f
        swap; · rw [if_neg nm, if_neg fun c => nm c.2]; exact still _
        rw [if_pos nm, if_pos ⟨al, nm⟩]
        obtain ⟨y, hy, hs⟩ := nm
        have fm := forms_of W (fun r hr => (g.1.2.2 r hr).1) hs
        rw [under_map, under_approve t x _ f (check_sent W t a nd g.1.2.1.1 (certOf_some W a hv).1 hf) hy fm, fixed_map, fixed_ofRoot, PMF.map_comp]
        refine Coupled.map ((Coupled.refl _).mono (fun w _ e => e ▸ ⟨rfl, h1, rfl, rfl, ?_⟩) le_rfl le_rfl)
        dsimp only [Function.comp]
        split
        · exact .cons ⟨rfl, g.1.2.1, v, hv, fun c => if_pos c, ⟨sh, ef⟩, al, y, hy, fm⟩ h4
        · exact h4

/-! ## The hosts between the code and the relay -/
omit ps a W in
/-- A move of Nilas's game in the composition. -/
def leafAt (x : Nilas.Move Y.P Y.I) (m : (join F n).game.σ) : PMF (x.Reply × (join F n).game.σ) := under' t (step F x) m
omit ps a W in
theorem under_leaf {α : Type} (p : Below Y α) (m : (join F n).game.σ) : under' t (p.via (step F)) m = lawWith (leafAt F t) p m := by
  induction p generalizing m with
  | ret x => rfl
  | draw l k ih => exact congrArg (PMF.bind l) (funext fun b => ih b m)
  | ask x k ih => exact (under_bind t (step F x) _ m).trans (congrArg _ (funext fun w => ih w.1 w.2))
omit ps a in
def lateAt (i : Input root) (x : Move Y root) (u : Notes × (join F n).game.σ) : PMF (x.Reply × Notes × (join F n).game.σ) :=
  (under' t (relay F W i x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
omit ps a in
def tableAt (k : (x : Nilas.Code.Move Y) → Notes × Tab × (join F n).game.σ → PMF (x.Reply × Notes × Tab × (join F n).game.σ))
    (i : Input root) : (x : Move Y root) → Notes × Tab × (join F n).game.σ → PMF (x.Reply × Notes × Tab × (join F n).game.σ)
  | .leaf x, u => k x u
  | x, u => (under' t (relay F W i x u.1) u.2.2).map fun r => (r.1.1, r.1.2, u.2.1, r.2)
omit ps a in
theorem tableAt_other {k i} {x : Move Y root} (hx : ∀ y, x ≠ .leaf y) (u) : tableAt (n := n) F W t k i x u =
    (under' t (relay F W i x u.1) u.2.2).map fun r => (r.1.1, r.1.2, u.2.1, r.2) := by
  cases x <;> first | rfl | exact absurd rfl (hx _)
omit ps a t in
theorem relay_same (i) {x : Move Y root} (hx : ∀ y, x ≠ .leaf y) (u) : Leaves (·.2 = u) (relay (n := n) F W i x u) := by
  have any : ∀ {α β : Type} {P : β → Prop} (p : Under F n α) (f : α → Under F n β), (∀ a, Leaves P (f a)) → Leaves P (p >>= f) := by
    intro α β P p f h
    induction p with
    | ret a => exact h a
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ih
  cases x with
  | own z => exact fun _ => rfl
  | leaf x => exact absurd rfl (hx x)
  | root x ctx M => rw [relay]; split; exacts [fun _ => rfl, rfl]
  | approve x l p c now anchor =>
    rw [relay]; split
    swap; · exact rfl
    cases certOf W i.2.1 l c
    · exact rfl
    · exact any _ _ fun f => by split; exacts [fun _ => rfl, rfl]
omit ps a in
theorem deferred (ok : Y.Ok) (i) {α : Type} (φ : α → (join F n).game.σ → ENNReal) (hφ : ∀ a s, φ a s ≤ 1)
    (p : Prog (Move Y root) Move.Reply α) (u m) :
    mean (lawWith (tableAt F W t (earlyStep (leafAt F t)) i) p (u, fun _ => none, m)) (fun r => φ r.1 r.2.2.2) ≤
      mean (under' t (p.serve (relay F W i) u) m) fun r => φ r.1.1 r.2 := by
  have law : ∀ {β : Type} (q : Under F n β) m, under' t q m =
    lawWith (fun z m => Common.fixed (t.model F n) ((join F n).game.answer z m)) q m := fun q m => fixed_serve' ..
  rw [law, lawWith_serve', mean_map]
  simp only [← law]
  refine defer (lotLaw Y) _ (tableAt F W t (readStep (leafAt F t)) i) (lateAt F W t i) Unread (fun x u m Φ hΦ => ?_)
    (fun x u T m j => ?_) φ hφ p u _ m fun _ c => absurd rfl c
  · by_cases c : ∃ y, x = .leaf y
    · obtain ⟨y, rfl⟩ := c; exact step_idle _ y u m Φ hΦ
    · simp only [tableAt_other F W t fun y e => c ⟨y, e⟩, mean_map]
      exact ⟨idle_mean _ fun r => hΦ _ _ _, fun _ => trivial⟩
  · by_cases c : ∃ y, x = .leaf y
    · obtain ⟨y, rfl⟩ := c
      rw [lateAt, relay, under_leaf]; exact step_once _ ok y u T m j
    · have hx := fun y e => c ⟨y, e⟩
      rw [tableAt_other F W t hx, lateAt]
      refine Coupled.map ((coupled_supp (Coupled.refl _)).mono (fun v w e => ?_) le_rfl le_rfl)
      obtain ⟨rfl, hv, -⟩ := e
      rw [law] at hv
      exact ⟨rfl, rfl, (lawWith_leaves _ (relay_same F W i hx u) m v hv).symm ▸ j⟩
theorem follows_table (H : Claim) (HR : Refine.Nilas.Claim) (ok : Y.Ok) (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ))
    (good : Good C t.nilas a ps) (r : root.I) (x : Move Y root) (s) (u : Notes × Tab × (join F n).game.σ)
    (h : Related F W t a ps u.2.1 s u.1 u.2.2) :
    Coupled (fun v w => v.1 = w.1 ∧ Related F W t a ps w.2.2.1 v.2 w.2.1 w.2.2.2) 1 0
      (Common.fixed t (host F C.toOutside (C.O t.nilas a) (r, a, ps.map Party.key) x s))
      (tableAt F W t (earlyStep (leafAt F t)) (r, a, ps.map Party.key) x u) := by
  by_cases c : ∃ y, x = .leaf y
  swap
  · have hx := fun y e => c ⟨y, e⟩
    rw [tableAt_other F W t hx, ← PMF.map_id (Common.fixed t _)]
    exact Coupled.map (follows' F W t a ps H nd r x hx _ s _ _ h)
  obtain ⟨x, rfl⟩ := c
  obtain ⟨u, T, d, ρ, ak, m⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h2 h3
  rw [host, tableAt, fixed_map, fixed_look, earlyStep_frame (hostAt t.nilas a (keysOf ps)) (h' := leafAt F t)
    (e := fun m => (d, s.held, (a, keysOf ps), m)) fun x m => under_step t x d _ a _ m]
  exact Coupled.map ((follows_late C t.nilas a ps x (follows HR Y C t.nilas a ps x ok good) s.leaf u T m h1).mono
    (fun v w e => ⟨e.1, e.2, rfl, rfl, h4⟩) le_rfl le_rfl)
end Refine.NilasRoot.Code
