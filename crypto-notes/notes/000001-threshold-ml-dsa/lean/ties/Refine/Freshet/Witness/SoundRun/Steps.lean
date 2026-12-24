import Refine.Freshet.Witness.SoundRun.Oracles
import Refine.Freshet.Proof.Carry.Run
/-! # The list, one step of the run, and one round -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label first drawnVec used padBytes)
open Refine.Nilas.Code (value value_ok)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen numbers Expands)
open Refine.RangeKeys.Witness (zeros_len cut_zeros take_zeros drop_zeros zeros_add cut_past keyOfParty Nil nil_nil nil_zeros nil_ofFn nil_flatten
  Reach reach_pure reach_sample slice_of)
open Refine.Freshet.Prepare.Witness (one)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open Refine.RangeKeys.Witness (update_all)

def keys0 : Bytes := (List.ofFn keyOfParty).flatten
theorem key_length (i : Fin 4) : (keyOfParty i).length = 1952 := List.length_replicate
theorem keys0_length : keys0.length = 4 * 1952 := Code.flatten_length key_length
def g0 : Group := ⟨⟨4⟩, ⟨zeros 61, keys0, zeros 64⟩, a0⟩
theorem fit0 : g0.m.Fit g0.s := keys0_length
theorem small_val {n : ℕ} (h : n ≤ 4) : (⟨.ofNat _ n⟩ : Usize).val = n := by
  show (BitVec.ofNat System.Platform.numBits n).toNat = n
  rw [BitVec.toNat_ofNat]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
theorem lasting0 : bytes (arr 32#usize 0).val = zeros 32 := (bytes_arr 32#usize 0).trans (List.ofFn_const 32 0)
theorem seed0 : bytes (arr 64#usize 0).val = zeros 64 := (bytes_arr 64#usize 0).trans (List.ofFn_const 64 0)
theorem runs0 : Runs (calls loud) loud := calls_run _ loud_lengths fun _ _ => Nat.two_pow_pos 32
variable [Lock]
section
variable {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {s : State Y} {grp : prepare.shape.Group}
theorem host_enrol {keys : Slice U8} (h : s.group = none ∧ ∀ i ∉ Y.C, keyAt (bytes keys.val) i = (k i).1) {x m}
    (er : setting.Setting.new ⟨.ofNat _ Y.s.n⟩ = ok (.Ok x))
    (em : @members.Members.new (Y.X (based Y a)) x (arr 61#usize Y.frame) keys = ok (.Ok m))
    (eg : @prepare.shape.Group.new (Y.X (based Y a)) x m Y.domain = ok grp) :
    host T a k (.enrol keys) s = pure (some (.ok []), { s with group := some grp }) := by
  have e : (.Ok <$> ok grp : Result (core.result.Result _ freshet.Abort)) = ok (.Ok grp) := bind_tc_ok grp _
  simp only [host, if_pos h, er, em, eg, bind_tc_ok, e, value_ok rfl]
theorem host_ask {κ l c R y u} (hs : s.group = some grp) (hl : l ∉ Y.C) (hc : c.Fits) (hR : R ∈ (Fresh.law Y).support) {p g}
    (hp : s.hall.enter Proc.read .idle .gone κ l c = p) (hg : groupOf Y a grp = g)
    (e : value (@run (Y.X (oraclesFor g T a s κ l R p.read c)) grp (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) p c) = some y)
    (hu : Reach (closes g T a k s κ l c R p y.1 y.2) u) : Reach (host T a k (.ask κ l c) s) u := by
  subst hp hg
  simp only [host, hs, if_neg (not_or.2 ⟨hl, not_not.2 hc⟩)]
  refine .bind (reach_sample hR) ?_
  erw [e]
  exact hu
end
variable {grp : prepare.shape.Group} {L : List (String × Bytes)} {s : State trio} {l : Fin 4}

/-- The four keys are enrolled. -/
theorem enrols (hw : Wide) : ∃ keys grp, GroupIs grp g0 ∧
    host T0 a0 k0 (.enrol keys) .start = pure (some (.ok []), { State.start with group := some grp }) := by
  letI := calls loud
  obtain ⟨keys, e⟩ := slice_of hw keys0 (by rw [keys0_length]; norm_num)
  obtain ⟨r, er, hr⟩ := spec_imp_exists (setting_new_spec ⟨.ofNat _ 4⟩)
  rw [small_val le_rfl, if_pos ⟨le_rfl, by decide⟩] at hr
  obtain ⟨x, rfl, hx⟩ := hr
  obtain ⟨r, em, hr⟩ := spec_imp_exists ((lists loud ⟨4⟩ x ⟨hw, runs0, hx⟩).1 (arr 61#usize 0) keys)
  have inj : Injective keyOfParty := fun i j c => by
    have := congrArg Fin.val ((List.replicate_inj.1 c).2.resolve_left (by norm_num))
    have hi := i.isLt; have hj := j.isLt
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  have nodup : ((List.range 4).map (keyAt keys0)).Nodup := List.nodup_range.map_on fun i hi j hj c =>
    congrArg Fin.val (inj ((Code.keyAt_flatten key_length ⟨i, List.mem_range.1 hi⟩).symm.trans
      (c.trans (Code.keyAt_flatten key_length ⟨j, List.mem_range.1 hj⟩))))
  rw [e, newMembers, if_neg (by rw [keys0_length]; decide), if_pos nodup, bytes_mute "freshet/members",
    show bytes (arr 61#usize 0).val = zeros 61 from (bytes_arr 61#usize 0).trans (List.ofFn_const 61 0)] at hr
  rcases r with m | _
  swap; · cases hr
  obtain ⟨grp, eg, hg, -⟩ := spec_imp_exists ((groups loud).1 x ⟨4⟩ m (arr 32#usize 0) ⟨hw, runs0, hx⟩)
  rw [rho_loud, ← Except.ok.inj hr.1] at hg
  exact ⟨keys, grp, hg, host_enrol ⟨rfl, fun i _ => by rw [e]; exact Code.keyAt_flatten key_length i⟩ er (by rw [based0]; exact em)
    (by rw [based0]; exact eg)⟩

/-- A request to an honest process runs the specification's step, from zero fresh values. -/
theorem host_step (hw : Wide) (hg : GroupIs grp g0) (hs : s.group = some grp) (hl : l ≠ 3) {c : Ask} (hc : c.Fits)
    (ho : ∀ x, oraclesFor g0 T0 a0 s κ0 l R0 x c = loud) {p : Proc} (hp : s.hall.enter Proc.read .idle .gone κ0 l c = p) (good : p.Good g0)
    (m1 : ∀ x, p.read = .greeted x → x.me = l.val + 1) (m2 : ∀ x, p.read = .opened x → x.session.me = l.val + 1) :
    ∃ p' r, step loud g0 one (l.val + 1) (zeros 64) (zeros 32) p.read c = (p'.read, r) ∧ p'.Good g0 ∧
      ∀ u, Reach (closes g0 T0 a0 k0 s κ0 l c R0 p p' r) u → Reach (host T0 a0 k0 (.ask κ0 l c) s) u := by
  have v : (⟨.ofNat _ (l.val + 1)⟩ : Usize).val = l.val + 1 := small_val l.isLt
  obtain ⟨p', r, e1, e2, e3⟩ := run_step (X := calls (oraclesFor g0 T0 a0 s κ0 l R0 p.read c)) ⟨hw, by rw [ho]; exact runs0, hg, fit0⟩ sh0
    ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize 0) (arr 32#usize 0) good hc
  rw [v, shape0, seed0, lasting0] at e3
  exact ⟨p', r, (e3 m1 m2).symm, e2, fun u => host_ask (y := (p', r)) hs (fun m => hl (Finset.mem_singleton.1 m)) hc R0_drawn hp
    (by rw [groupOf, hg.members]; rfl) e1⟩

def replyOf (r : Told) : List Bytes := ((r.bind (·.toOption)).map (·.1)).getD []
/-- The notes after a step of l. -/
def noteAfter (s : State trio) (l : Fin 4) (x : Local) (c : Ask) (y : Local) (r : Told) : Notes trio :=
  (s.notes κ0 l).after g0 l R0 (gotOf g0 T0 (fun j => DealOut.got (outOf T0 a0.2 κ0 j)) κ0 l c) x c y (replyOf r)
theorem reach_signed {σ : Type} (r : Told) (f : Said → σ) : ∃ y, Reach (f <$> signed (fun m => sample (trio.sign (k0 l).2 m)) r) (f y) := by
  unfold signed
  split
  · exact ⟨_, .bind (.bind (reach_sample ((PMF.mem_support_pure_iff ..).2 rfl)) (reach_pure _)) (reach_pure _)⟩
  · exact ⟨_, .bind (reach_pure _) (reach_pure _)⟩
theorem nil_update {N : Fin trio.U → Fin 4 → Fin 4 → Vals} (h : ∀ i j, Nil (N κ0 i j)) {v : Fin 4 → Vals} (hv : ∀ j, Nil (v j)) (i j) :
    Nil (update N κ0 (update (N κ0) l v) κ0 i j) := by
  rw [update_self]; exact update_all (P := fun v : Fin 4 → Vals => ∀ j, Nil (v j)) h hv i j
theorem closes_reach {c : Ask} {p p' : Proc} {r : Told} (ad : s.hall.Admits κ0 c p'.read) (ht : s.tried = [])
    (hs : ∀ i j, Nil (s.streams κ0 i j)) (hp : ∀ i j, Nil (s.pads κ0 i j)) :
    ∃ r' s', Reach (closes g0 T0 a0 k0 s κ0 l c R0 p p' r) (r', s') ∧ s'.group = s.group ∧
      s'.hall = s.hall.leave Proc.read .gone κ0 l p' c ∧ s'.notes κ0 = update (s.notes κ0) l (noteAfter s l p.read c p'.read r) ∧
      (s.sound ∧ Genuine g0 (s.notes κ0) l p.read c ∧ Apart (update (s.notes κ0) l (noteAfter s l p.read c p'.read r)) ∧ Alone s κ0 l c →
        (∀ x req, p.read = .joined x → c = .deal req → Unmet g0 s.notes l x (bytes req.val)) → s'.sound) ∧
      (s'.misled ↔ s.misled ∨ ∃ x req y, p.read = .joined x ∧ c = .deal req ∧ p'.read = .dealt y ∧ ¬ TrueKeys g0 (s.notes κ0) l x (bytes req.val)) ∧
      s'.broke = s.broke ∧ s'.tried = s.tried ∧ (∀ i j, Nil (s'.streams κ0 i j)) ∧ (∀ i j, Nil (s'.pads κ0 i j)) ∧
      s.finals ⊆ s'.finals ∧ ∀ τ h M b v, p.read = .voter τ h → c = .finalize M b → r = some (.ok v) →
        (l, τ.terms.keyFor (trio.view (bytes M.val)), bytes M.val) ∈ s'.finals := by
  unfold closes noteAfter replyOf
  simp only [if_neg (not_not.2 ad)]
  generalize p.read = x
  generalize p'.read = y
  split <;> dsimp only <;> obtain ⟨z, hz⟩ := reach_signed (l := l) _ _ <;> refine ⟨_, _, hz, rfl, rfl, by simp only [update_self], ?_, ?_, rfl, rfl, ?_⟩
  · exact fun h u => ⟨h, u _ _ rfl rfl, fun _ _ c => List.not_mem_nil (ht ▸ c), fun _ c => List.not_mem_nil (ht ▸ c)⟩
  · exact or_congr_right ⟨fun c => ⟨_, _, _, rfl, rfl, rfl, c⟩, fun ⟨_, _, _, e, e', _, c⟩ => by cases e; cases e'; exact c⟩
  · exact ⟨nil_update hs (streams_nil _ _), hp, List.Subset.refl _, nofun⟩
  · exact fun h _ => h
  · exact (or_iff_left nofun).symm
  · exact ⟨hs, hp, List.Subset.refl _, nofun⟩
  · exact fun h _ => h
  · exact (or_iff_left nofun).symm
  · exact ⟨hs, nil_update hp fun _ => nil_ofFn fun _ => rfl, List.Subset.refl _, nofun⟩
  · exact fun h _ => ⟨h, fun _ c => (c (Subsingleton.elim ..)).elim⟩
  · exact (or_iff_left nofun).symm
  · exact ⟨hs, hp, List.Subset.refl _, nofun⟩
  · exact fun h _ => h
  · exact (or_iff_left nofun).symm
  · exact ⟨hs, hp, List.subset_cons_self .., fun _ _ _ _ _ e e' _ => by cases e; cases e'; exact List.mem_cons_self⟩
  · exact fun h _ => h
  · exact (or_iff_left nofun).symm
  · exact ⟨hs, hp, List.Subset.refl _, nofun⟩
  · exact fun h _ => h
  · exact (or_iff_left nofun).symm
  · exact ⟨hs, hp, List.Subset.refl _, nofun⟩
  · exact fun h _ => h
  · exact (or_iff_left fun ⟨u, v, w, e, e', e'', _⟩ => ‹∀ u v w, x = .joined u → c = .deal v → y = .dealt w → False› u v w e e' e'').symm
  · rename_i no _ _
    exact ⟨hs, hp, List.Subset.refl _, fun _ _ _ _ _ e e' e'' => (no _ _ _ _ _ e e' e'').elim⟩

/-- Moves lead from s to s'. -/
def Leads (s s' : State trio) : Prop := ∃ xs : List (Move trio), ∀ ys u,
  Reach ((sends ys).serve (host T0 a0 k0) s') u → Reach ((sends (xs ++ ys)).serve (host T0 a0 k0) s) u
theorem Leads.refl (s : State trio) : Leads s s := ⟨[], fun _ _ h => h⟩
theorem Leads.trans {s s' s'' : State trio} (h : Leads s s') (h' : Leads s' s'') : Leads s s'' :=
  let ⟨xs, a⟩ := h; let ⟨ys, b⟩ := h'
  ⟨xs ++ ys, fun zs _ c => List.append_assoc xs ys zs ▸ a _ _ (b _ _ c)⟩
theorem Leads.one {x : Move trio} {s' r} (h : Reach (host T0 a0 k0 x s) (r, s')) : Leads s s' := ⟨[x], fun _ _ h' => h.bind h'⟩

/-- All links hold, all calls returned, the hashed strings lie in L, shared values are zero, and the session has the name zero or none. -/
structure Base (grp : prepare.shape.Group) (L : List (String × Bytes)) (s : State trio) : Prop where
  (group : s.group = some grp) (sound : s.sound) (whole : ¬ s.broke) (good : ∀ l, (s.hall.proc κ0 l).Good g0)
  (fine : ∀ j, (s.notes κ0 j).hashed ⊆ L) (still : ∀ j, Still (s.notes κ0 j))
  (streams : ∀ i j, Nil (s.streams κ0 i j)) (pads : ∀ i j, Nil (s.pads κ0 i j))
  (named : ∀ x ∈ s.hall.names κ0, x = zeros 64) (tried : s.tried = []) (fair : ¬ s.misled)
/-- The links hold in this call, and a dealer admits true keys. -/
def Fair (s : State trio) (l : Fin 4) : Local → Ask → Prop
  | .joined x, .deal req => Unmet g0 s.notes l x (bytes req.val) ∧ TrueKeys g0 (s.notes κ0) l x (bytes req.val)
  | x, c => Genuine g0 (s.notes κ0) l x c
theorem Fair.genuine {x c} (h : Fair s l x c) : Genuine g0 (s.notes κ0) l x c := by cases x <;> cases c <;> first | trivial | exact h
/-- Strings of L with one digest are equal. -/
def Spread (L : List (String × Bytes)) : Prop := ∀ e ∈ L, ∀ e' ∈ L, bytesG loud e.1 e.2 64 = bytesG loud e'.1 e'.2 64 → e = e'
def X (s : State trio) (l : Fin 4) : Local := (s.hall.proc κ0 l).read
/-- Only the process and the notes of l change, and the votes stay. -/
def Aside (l : Fin 4) (s s' : State trio) : Prop := (∀ j ≠ l, X s' j = X s j ∧ s'.notes κ0 j = s.notes κ0 j) ∧ s.finals ⊆ s'.finals
theorem Aside.trans {s s' s'' : State trio} (h : Aside l s s') (h' : Aside l s' s'') : Aside l s s'' :=
  ⟨fun j hj => ⟨(h'.1 j hj).1.trans (h.1 j hj).1, (h'.1 j hj).2.trans (h.1 j hj).2⟩, List.Subset.trans h.2 h'.2⟩
/-- The premises of each step. -/
structure Given (grp : prepare.shape.Group) (L : List (String × Bytes)) : Prop where (wide : Wide) (group : GroupIs grp g0) (spread : Spread L)

/-- A request to the process that enters, if the process is admitted and the links hold. -/
theorem enters (G : Given grp L) (b : Base grp L s) (hl : l ≠ 3) {c : Ask} (hc : c.Fits) {x y r}
    (good : (s.hall.enter Proc.read .idle .gone κ0 l c).Good g0) (hx : (s.hall.enter Proc.read .idle .gone κ0 l c).read = x)
    (m1 : ∀ z, x = .greeted z → z.me = l.val + 1) (m2 : ∀ z, x = .opened z → z.session.me = l.val + 1)
    (e : step loud g0 one (l.val + 1) (zeros 64) (zeros 32) x c = (y, r)) (ad : s.hall.Admits κ0 c y)
    (gen : Fair s l x c) (al : Alone s κ0 l c)
    (fine : (noteAfter s l x c y r).hashed ⊆ L) (still : Still (noteAfter s l x c y r)) :
    ∃ p' s', Leads s s' ∧ p'.read = y ∧ p'.Good g0 ∧ s'.hall = s.hall.leave Proc.read .gone κ0 l p' c ∧
      s'.notes κ0 = update (s.notes κ0) l (noteAfter s l x c y r) ∧
      ((∀ j, (s'.hall.proc κ0 j).Good g0) → (∀ x ∈ s'.hall.names κ0, x = zeros 64) → Base grp L s') ∧ s.finals ⊆ s'.finals ∧
      ∀ τ h M b v, x = .voter τ h → c = .finalize M b → r = some (.ok v) →
        (l, τ.terms.keyFor (trio.view (bytes M.val)), bytes M.val) ∈ s'.finals := by
  subst hx
  obtain ⟨p', r', e1, e2, go⟩ := host_step G.wide G.group b.group hl hc (fun x => for_loud b.still b.streams b.pads _ _ x c) rfl good m1 m2
  cases e.symm.trans e1
  obtain ⟨r₁, s', a1, a2, a3, a4, a5, a0, a6, a7, a8, a9, a10, a11⟩ := closes_reach (l := l) (r := r)
    (p := s.hall.enter Proc.read .idle .gone κ0 l c) ad b.tried b.streams b.pads
  have f := update_all (l := l) (P := fun t : Notes trio => t.hashed ⊆ L) b.fine fine
  exact ⟨p', s', .one (go _ a1), rfl, e2, a3, a4, fun c1 c2 => ⟨a2.trans b.group,
    a5 ⟨b.sound, gen.genuine, fun j j' e he e' he' => G.spread e (f j he) e' (f j' he'), al⟩ fun _ _ e e' => (by rw [e, e'] at gen; exact gen.1),
    a6 ▸ b.whole, c1, a4 ▸ f, a4 ▸ update_all (P := Still) b.still still, a8, a9, c2, a7.trans b.tried,
    fun c => (a0.1 c).elim b.fair fun ⟨_, _, _, e, e', _, c⟩ => by rw [e, e'] at gen; exact c gen.2⟩, a10, a11⟩
/-- A request other than Hello and Join. -/
theorem advance (G : Given grp L) (b : Base grp L s) (hl : l ≠ 3) {c : Ask} (hc : c.Fits) {x y r}
    (h1 : c ≠ .hello) (h2 : ∀ j z, c ≠ .join j z) (hx : X s l = x)
    (m1 : ∀ z, x = .greeted z → z.me = l.val + 1) (m2 : ∀ z, x = .opened z → z.session.me = l.val + 1)
    (e : step loud g0 one (l.val + 1) (zeros 64) (zeros 32) x c = (y, r)) (gen : Fair s l x c)
    (fine : (noteAfter s l x c y r).hashed ⊆ L) (still : Still (noteAfter s l x c y r)) :
    ∃ s', Leads s s' ∧ Base grp L s' ∧ X s' l = y ∧ s'.notes κ0 l = noteAfter s l x c y r ∧ Aside l s s' ∧
      ∀ τ h M b v, x = .voter τ h → c = .finalize M b → r = some (.ok v) →
        (l, τ.terms.keyFor (trio.view (bytes M.val)), bytes M.val) ∈ s'.finals := by
  have en : s.hall.enter Proc.read .idle .gone κ0 l c = s.hall.proc κ0 l := by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _)
  have lv : ∀ p, s.hall.leave Proc.read .gone κ0 l p c = s.hall.put κ0 l p := fun p => by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _)
  obtain ⟨p', s', a1, a2, a3, a4, a5, a6, a7, a8⟩ := enters G b hl hc (en ▸ b.good l) (en ▸ hx) m1 m2 e
    (by cases c <;> first | trivial | exact absurd rfl (h2 _ _)) gen
    (by cases c <;> first | trivial | exact absurd rfl (h2 _ _)) fine still
  rw [lv] at a4
  have pr : s'.hall.proc κ0 = update (s.hall.proc κ0) l p' := by simp only [a4, Hall.put, update_self]
  exact ⟨s', a1, a6 (pr ▸ update_all (P := Proc.Good g0) b.good a3) (a4 ▸ b.named), by rw [X, pr, update_self, a2], by rw [a5, update_self],
    ⟨fun j hj => ⟨by rw [X, pr, update_of_ne hj]; rfl, by rw [a5, update_of_ne hj]⟩, a7⟩, a8⟩

/-- Each honest party takes its step in turn, while G holds of the notes of all. -/
theorem round {A B : Fin 4 → Local → Notes trio → Prop} {G : Fin 4 → Notes trio → Prop} (hA : ∀ l x t, A l x t → G l t)
    (hB : ∀ l x t, B l x t → G l t) (go : ∀ s l, l ≠ 3 → Base grp L s → (∀ j ≠ 3, G j (s.notes κ0 j)) → A l (X s l) (s.notes κ0 l) →
      ∃ s', Leads s s' ∧ Base grp L s' ∧ B l (X s' l) (s'.notes κ0 l) ∧ Aside l s s')
    (h : Base grp L s ∧ ∀ l ≠ 3, A l (X s l) (s.notes κ0 l)) :
    ∃ s', Leads s s' ∧ Base grp L s' ∧ ∀ l ≠ 3, B l (X s' l) (s'.notes κ0 l) := by
  have key : ∀ n ≤ 3, ∃ s', Leads s s' ∧ Base grp L s' ∧ ∀ l : Fin 4, l ≠ 3 →
      if l.val < n then B l (X s' l) (s'.notes κ0 l) else A l (X s' l) (s'.notes κ0 l) := fun n hn => by
    induction n with
    | zero => exact ⟨s, .refl s, h.1, h.2⟩
    | succ n ih =>
      obtain ⟨s₁, a1, a2, a3⟩ := ih (by omega)
      have ne : (⟨n, by omega⟩ : Fin 4) ≠ 3 := fun e => by have := congrArg Fin.val e; simp at this; omega
      obtain ⟨s₂, b1, b2, b3, b4, -⟩ := go s₁ ⟨n, by omega⟩ ne a2 (fun j hj => by
        have := a3 j hj; split at this; exacts [hB _ _ _ this, hA _ _ _ this]) (by simpa using a3 _ ne)
      refine ⟨s₂, a1.trans b1, b2, fun j hj => ?_⟩
      by_cases c : j = ⟨n, by omega⟩
      · subst c; rwa [if_pos (Nat.lt_succ_self n)]
      · have : j.val ≠ n := fun e => c (Fin.ext e)
        rw [(b4 j c).1, (b4 j c).2]
        simpa only [show j.val < n + 1 ↔ j.val < n by omega] using a3 j hj
  obtain ⟨s', a1, a2, a3⟩ := key 3 le_rfl
  exact ⟨s', a1, a2, fun l hl => by
    have : l.val < 3 := by have := l.isLt; have : l.val ≠ 3 := fun e => hl (Fin.ext e); omega
    simpa [this] using a3 l hl⟩

end Refine.Freshet.Whole.Trio
