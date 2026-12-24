import Refine.Freshet.Witness.SoundRun.Duo.Oracles
import Refine.Freshet.Witness.SoundRun.Duo.Later
import Refine.Freshet.Witness.SoundRun.Steps
/-! # The list, one step of a session, and one round -/
noncomputable section
namespace Refine.Freshet.Whole.Duo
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
open Trio (a0 k0 sh0 shape0 keys0 key_length keys0_length g0 small_val lasting0 seed0 host_enrol host_ask replyOf)

theorem runs0 : Runs (calls loud) loud := calls_run _ loud_lengths fun _ _ => Nat.two_pow_pos 32
theorem update_both {α : Type} {N : Fin 2 → Fin 4 → α} {P : Fin 2 → α → Prop} (h : ∀ κ j, P κ (N κ j)) {κ l t} (ht : P κ t) (κ' j) :
    P κ' (update N κ (update (N κ) l t) κ' j) := by
  by_cases c : κ' = κ
  · subst c; rw [update_self]; exact update_all (P := P κ') (h κ') ht j
  · rw [update_of_ne c]; exact h κ' j
variable [Lock] {grp : prepare.shape.Group} {L : Fin 2 → List (String × Bytes)} {m : Fin 2 → Bytes} {s : State duo} {κ : Fin 2} {l : Fin 4}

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
    (ho : ∀ x, oraclesFor g0 T0 a0 s κ l R0 x c = loud) {p : Proc} (hp : s.hall.enter Proc.read .idle .gone κ l c = p) (good : p.Good g0)
    (m1 : ∀ x, p.read = .greeted x → x.me = l.val + 1) (m2 : ∀ x, p.read = .opened x → x.session.me = l.val + 1) :
    ∃ p' r, step loud g0 one (l.val + 1) (zeros 64) (zeros 32) p.read c = (p'.read, r) ∧ p'.Good g0 ∧
      ∀ u, Reach (closes g0 T0 a0 k0 s κ l c R0 p p' r) u → Reach (host T0 a0 k0 (.ask κ l c) s) u := by
  have v : (⟨.ofNat _ (l.val + 1)⟩ : Usize).val = l.val + 1 := small_val l.isLt
  obtain ⟨p', r, e1, e2, e3⟩ := run_step (X := calls (oraclesFor g0 T0 a0 s κ l R0 p.read c)) ⟨hw, by rw [ho]; exact runs0, hg, Trio.fit0⟩ sh0
    ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize 0) (arr 32#usize 0) good hc
  rw [v, shape0, seed0, lasting0] at e3
  exact ⟨p', r, (e3 m1 m2).symm, e2, fun u => host_ask (y := (p', r)) hs (fun m => hl (Finset.mem_singleton.1 m)) hc R0_drawn hp
    (by rw [groupOf, hg.members]; rfl) e1⟩

/-- The notes after a step of l. -/
def noteAfter (s : State duo) (κ : Fin 2) (l : Fin 4) (x : Local) (c : Ask) (y : Local) (r : Told) : Notes duo :=
  (s.notes κ l).after g0 l R0 (gotOf g0 T0 (fun j => DealOut.got (outOf T0 a0.2 κ j)) κ l c) x c y (replyOf r)
theorem reach_signed {σ : Type} (r : Told) (f : Said → σ) : ∃ y, Reach (f <$> signed (fun m => sample (duo.sign (k0 l).2 m)) r) (f y) :=
  Trio.reach_signed (l := l) r f
/-- A vote is on the message of its session, a finalize vote follows enough notarize votes, and a plain vote lies in another view than this message. -/
def Asks (m : Fin 2 → Bytes) (s : State duo) (κ : Fin 2) : Ask → Prop
  | .notarize M => bytes M.val = m κ
  | .finalize M _ => bytes M.val = m κ ∧ ¬ s.Few κ false (m κ)
  | .pass _ v => v.val = 0 ∧ duo.view (m κ) ≠ 0
  | _ => True
/-- Shared values are zero, nothing was guessed, and the votes of a session are on its message. -/
structure Plain (m : Fin 2 → Bytes) (s : State duo) : Prop where
  (streams : ∀ κ i j, Nil (s.streams κ i j)) (pads : ∀ κ i j, Nil (s.pads κ i j)) (tried : s.tried = []) (whole : ¬ s.broke) (unfound : ¬ s.found)
  (own : ∀ e ∈ s.votes, e.2.2.2 = m e.1) (plains : ∀ e ∈ s.plains, e.2.2.2 ≠ duo.view (m e.1)) (wise : ¬ s.fooled)
/-- The records grow. -/
def More (s s' : State duo) : Prop := s.finals ⊆ s'.finals ∧ s.votes ⊆ s'.votes ∧ s.vouched ⊆ s'.vouched ∧ s.plains ⊆ s'.plains
/-- What a vouch and both votes add to the records. -/
structure Adds (s' : State duo) (κ : Fin 2) (l : Fin 4) (x : Local) (c : Ask) (y : Local) (r : Told) : Prop where
  (vouch : ∀ z τ h, x = .opened z → y = .voter τ h → τ.tab ++ τ.terms.bytes ∈ s'.vouched)
  (first : ∀ τ h M v, x = .voter τ h → c = .notarize M → r = some (.ok v) → (κ, l, false, bytes M.val) ∈ s'.votes)
  (second : ∀ τ h M b v, x = .voter τ h → c = .finalize M b → r = some (.ok v) →
    (κ, l, true, bytes M.val) ∈ s'.votes ∧ (l, τ.terms.keyFor (duo.view (bytes M.val)), bytes M.val) ∈ s'.finals)
  (plain : ∀ τ h f v w p, x = .voter τ h → c = .pass f v → r = some (.ok w) → τ.terms.place v.val = .ok p → (κ, l, f, p) ∈ s'.plains)
theorem closes_reach {c : Ask} {p p' : Proc} {r : Told} (ad : s.hall.Admits κ c p'.read) (b : Plain m s) (ask : Asks m s κ c) :
    ∃ r' s', Reach (closes g0 T0 a0 k0 s κ l c R0 p p' r) (r', s') ∧ s'.group = s.group ∧
      s'.hall = s.hall.leave Proc.read .gone κ l p' c ∧ s'.notes = update s.notes κ (update (s.notes κ) l (noteAfter s κ l p.read c p'.read r)) ∧
      (s.sound ∧ Genuine g0 (s.notes κ) l p.read c ∧ Apart (update (s.notes κ) l (noteAfter s κ l p.read c p'.read r)) ∧ Alone s κ l c →
        (∀ x req, p.read = .joined x → c = .deal req → Unmet g0 s.notes l x (bytes req.val)) → (∀ τ h, p'.read = .voter τ h → Sole s κ τ) → s'.sound) ∧
      (¬ s.misled → (∀ x req, p.read = .joined x → c = .deal req → TrueKeys g0 (s.notes κ) l x (bytes req.val)) → ¬ s'.misled) ∧
      Plain m s' ∧ More s s' ∧ Adds s' κ l p.read c p'.read r := by
  have same : More s s := ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  have none {y} (c : y ∈ s.tried) : False := List.not_mem_nil (b.tried ▸ c)
  unfold closes noteAfter replyOf
  simp only [if_neg (not_not.2 ad)]
  generalize p.read = x
  generalize p'.read = y
  split <;> dsimp only <;> obtain ⟨z, hz⟩ := reach_signed (l := l) _ _ <;> refine ⟨_, _, hz, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h u _ => ⟨h, u _ _ rfl rfl, fun _ _ => none, fun _ => none⟩
  · exact fun h u c => c.elim h fun c => c (u _ _ rfl rfl)
  · exact { b with
      streams := update_both (P := fun _ (v : Fin 4 → Vals) => ∀ j, Nil (v j)) b.streams (streams_nil _ _)
      unfound := fun c => c.elim b.unfound fun ⟨_, c, _⟩ => none c }
  · exact same
  · exact ⟨nofun, nofun, nofun, nofun⟩
  · exact fun h _ _ => h
  · exact fun h _ => h
  · exact { b with }
  · exact same
  · exact ⟨nofun, nofun, nofun, nofun⟩
  · exact fun h _ _ => h
  · exact fun h _ => h
  · exact { b with pads := update_both (P := fun _ (v : Fin 4 → Vals) => ∀ j, Nil (v j)) b.pads fun _ => nil_ofFn fun _ => rfl }
  · exact same
  · exact ⟨nofun, nofun, nofun, nofun⟩
  · exact fun h _ u => ⟨h, u _ _ rfl⟩
  · exact fun h _ => h
  · exact { b with }
  · exact ⟨List.Subset.refl _, List.Subset.refl _, List.subset_cons_self .., List.Subset.refl _⟩
  · exact ⟨fun _ _ _ _ e => by cases e; exact List.mem_cons_self, nofun, nofun, nofun⟩
  · exact fun h _ _ => h
  · exact fun h _ => h
  · exact { b with own := List.forall_mem_cons.2 ⟨ask.1, b.own⟩, wise := fun c => c.elim b.wise fun c => ask.2 (ask.1 ▸ c) }
  · exact ⟨List.subset_cons_self .., List.subset_cons_self .., List.Subset.refl _, List.Subset.refl _⟩
  · exact ⟨nofun, nofun, fun _ _ _ _ _ e e' _ => by cases e; cases e'; exact ⟨List.mem_cons_self, List.mem_cons_self⟩, nofun⟩
  · exact fun h _ _ => h
  · exact fun h _ => h
  · exact { b with own := List.forall_mem_cons.2 ⟨ask, b.own⟩ }
  · exact ⟨List.Subset.refl _, List.subset_cons_self .., List.Subset.refl _, List.Subset.refl _⟩
  · exact ⟨nofun, fun _ _ _ _ _ e _ => by cases e; exact List.mem_cons_self, nofun, nofun⟩
  · exact fun h _ _ => h
  · exact fun h _ => h
  · refine { b with plains := fun e he => (List.mem_append.1 he).elim (fun c => ?_) (b.plains e) }
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 c
    rw [ask.1, Terms.place] at hp
    split at hp <;> simp [Except.toOption] at hp
    exact hp ▸ ask.2.symm
  · exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.subset_append_right ..⟩
  · exact ⟨nofun, nofun, nofun, fun _ _ _ _ _ _ e e' _ c => by cases e; cases e'; rw [c]; exact List.mem_cons_self⟩
  · exact fun h _ _ => h
  · exact fun h _ => h
  · exact { b with }
  · exact same
  · exact ⟨fun z τ h e e' => (‹∀ z τ h, x = .opened z → y = .voter τ h → False› z τ h e e').elim,
      fun τ h M v e e' e'' => (‹∀ τ h M v, x = .voter τ h → c = .notarize M → r = some (.ok v) → False› τ h M v e e' e'').elim,
      fun τ h M b v e e' e'' => (‹∀ τ h M b v, x = .voter τ h → c = .finalize M b → r = some (.ok v) → False› τ h M b v e e' e'').elim,
      fun τ h f v w _ e e' e'' _ => (‹∀ τ h f v w, x = .voter τ h → c = .pass f v → r = some (.ok w) → False› τ h f v w e e' e'').elim⟩

/-- Moves lead from s to s'. -/
def Leads (s s' : State duo) : Prop := ∃ xs : List (Move duo), ∀ ys u,
  Reach ((sends ys).serve (host T0 a0 k0) s') u → Reach ((sends (xs ++ ys)).serve (host T0 a0 k0) s) u
theorem Leads.refl (s : State duo) : Leads s s := ⟨[], fun _ _ h => h⟩
theorem Leads.trans {s s' s'' : State duo} (h : Leads s s') (h' : Leads s' s'') : Leads s s'' :=
  let ⟨xs, a⟩ := h; let ⟨ys, b⟩ := h'
  ⟨xs ++ ys, fun zs _ c => List.append_assoc xs ys zs ▸ a _ _ (b _ _ c)⟩
theorem Leads.one {x : Move duo} {s' r} (h : Reach (host T0 a0 k0 x s) (r, s')) : Leads s s' := ⟨[x], fun _ _ h' => h.bind h'⟩

def X (s : State duo) (κ : Fin 2) (l : Fin 4) : Local := (s.hall.proc κ l).read
/-- The process keeps its invariant, and the table of a voter begins with the digest of the plan of its session. -/
def Fit (κ : Fin 2) (p : Proc) : Prop := p.Good g0 ∧ ∀ τ h, p.read = .voter τ h → τ.bytes.take 64 = p0 κ
/-- All links hold, all calls returned, the hashed strings lie in L, and each session has its name or none. -/
structure Base (grp : prepare.shape.Group) (L : Fin 2 → List (String × Bytes)) (m : Fin 2 → Bytes) (s : State duo) : Prop extends Plain m s where
  (group : s.group = some grp) (sound : s.sound) (good : ∀ κ l, Fit κ (s.hall.proc κ l))
  (fine : ∀ κ j, (s.notes κ j).hashed ⊆ L κ) (still : ∀ κ j, Still κ (s.notes κ j))
  (named : ∀ κ, ∀ x ∈ s.hall.names κ, x = sid κ) (fair : ¬ s.misled)
/-- The links hold in this call, and a dealer admits true keys. -/
def Fair (s : State duo) (κ : Fin 2) (l : Fin 4) : Local → Ask → Prop
  | .joined x, .deal req => Unmet g0 s.notes l x (bytes req.val) ∧ TrueKeys g0 (s.notes κ) l x (bytes req.val)
  | x, c => Genuine g0 (s.notes κ) l x c
theorem Fair.genuine {x c} (h : Fair s κ l x c) : Genuine g0 (s.notes κ) l x c := by cases x <;> cases c <;> first | trivial | exact h
/-- The records grow, and the processes of the other session stay. -/
def Grows (κ : Fin 2) (s s' : State duo) : Prop := More s s' ∧ ∀ κ' ≠ κ, s'.hall.proc κ' = s.hall.proc κ'
theorem Grows.refl : Grows κ s s := ⟨⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩, fun _ _ => rfl⟩
theorem More.trans {s s' s'' : State duo} (h : More s s') (h' : More s' s'') : More s s'' := 
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2.1 h'.2.1, List.Subset.trans h.2.2.1 h'.2.2.1, List.Subset.trans h.2.2.2 h'.2.2.2⟩
theorem Grows.trans {s s' s'' : State duo} (h : Grows κ s s') (h' : Grows κ s' s'') : Grows κ s s'' :=
  ⟨h.1.trans h'.1, fun κ' c => (h'.2 κ' c).trans (h.2 κ' c)⟩
/-- In session κ only the process and the notes of l change. -/
def Aside (κ : Fin 2) (l : Fin 4) (s s' : State duo) : Prop := (∀ j ≠ l, X s' κ j = X s κ j ∧ s'.notes κ j = s.notes κ j) ∧ Grows κ s s'
theorem Aside.trans {s s' s'' : State duo} (h : Aside κ l s s') (h' : Aside κ l s' s'') : Aside κ l s s'' :=
  ⟨fun j hj => ⟨(h'.1 j hj).1.trans (h.1 j hj).1, (h'.1 j hj).2.trans (h.1 j hj).2⟩, h.2.trans h'.2⟩
/-- The premises of each step. -/
structure Given (grp : prepare.shape.Group) (L : Fin 2 → List (String × Bytes)) : Prop where
  (wide : Wide) (group : GroupIs grp g0) (spread : ∀ κ, Spread (L κ))

/-- A request to the process that enters, if the process is admitted and the links hold. -/
theorem enters (G : Given grp L) (b : Base grp L m s) (hl : l ≠ 3) {c : Ask} (hc : c.Fits) {x y r}
    (good : (s.hall.enter Proc.read .idle .gone κ l c).Good g0) (hx : (s.hall.enter Proc.read .idle .gone κ l c).read = x)
    (m1 : ∀ z, x = .greeted z → z.me = l.val + 1) (m2 : ∀ z, x = .opened z → z.session.me = l.val + 1)
    (e : step loud g0 one (l.val + 1) (zeros 64) (zeros 32) x c = (y, r)) (ad : s.hall.Admits κ c y)
    (gen : Fair s κ l x c) (al : Alone s κ l c)
    (fine : (noteAfter s κ l x c y r).hashed ⊆ L κ) (still : Still κ (noteAfter s κ l x c y r))
    (ask : Asks m s κ c) (tab : ∀ τ h, y = .voter τ h → τ.bytes.take 64 = p0 κ) :
    ∃ p' s', Leads s s' ∧ p'.read = y ∧ Fit κ p' ∧ s'.hall = s.hall.leave Proc.read .gone κ l p' c ∧
      s'.notes κ = update (s.notes κ) l (noteAfter s κ l x c y r) ∧
      ((∀ κ j, Fit κ (s'.hall.proc κ j)) → (∀ κ, ∀ x ∈ s'.hall.names κ, x = sid κ) → Base grp L m s') ∧ More s s' ∧ Adds s' κ l x c y r := by
  subst hx
  obtain ⟨p', r', e1, e2, go⟩ := host_step G.wide G.group b.group hl hc (fun x => for_loud (b.still κ) (b.streams κ) (b.pads κ) _ _ x c) rfl good m1 m2
  cases e.symm.trans e1
  obtain ⟨r₁, s', a1, a2, a3, a4, a5, a0, a6, a7, a8⟩ := closes_reach (l := l) (r := r)
    (p := s.hall.enter Proc.read .idle .gone κ l c) ad b.toPlain ask
  have f := update_all (l := l) (P := fun t : Notes duo => t.hashed ⊆ L κ) (b.fine κ) fine
  exact ⟨p', s', .one (go _ a1), rfl, ⟨e2, tab⟩, a3, by rw [a4, update_self], fun c1 c2 => ⟨a6, a2.trans b.group,
    a5 ⟨b.sound, gen.genuine, fun j j' e he e' he' => G.spread κ e (f j he) e' (f j' he'), al⟩ (fun _ _ e e' => by rw [e, e'] at gen; exact gen.1)
      fun τ h e κ' ne j τ' h' e' same => ne (p0_inj (((b.good κ' j).2 τ' h' e').symm.trans (same ▸ tab τ h e))),
    c1, a4 ▸ update_both (P := fun κ (t : Notes duo) => t.hashed ⊆ L κ) b.fine fine, a4 ▸ update_both (P := Still) b.still still, c2,
    a0 b.fair fun _ _ e e' => by rw [e, e'] at gen; exact gen.2⟩, a7, a8⟩
/-- A request other than Hello and Join. -/
theorem advance (G : Given grp L) (b : Base grp L m s) (hl : l ≠ 3) {c : Ask} (hc : c.Fits) {x y r}
    (h1 : c ≠ .hello) (h2 : ∀ j z, c ≠ .join j z) (hx : X s κ l = x)
    (m1 : ∀ z, x = .greeted z → z.me = l.val + 1) (m2 : ∀ z, x = .opened z → z.session.me = l.val + 1)
    (e : step loud g0 one (l.val + 1) (zeros 64) (zeros 32) x c = (y, r)) (gen : Fair s κ l x c)
    (fine : (noteAfter s κ l x c y r).hashed ⊆ L κ) (still : Still κ (noteAfter s κ l x c y r))
    (ask : Asks m s κ c := by exact trivial) (tab : ∀ τ h, y = .voter τ h → τ.bytes.take 64 = p0 κ := by nofun) :
    ∃ s', Leads s s' ∧ Base grp L m s' ∧ X s' κ l = y ∧ s'.notes κ l = noteAfter s κ l x c y r ∧ Aside κ l s s' ∧ Adds s' κ l x c y r := by
  have en : s.hall.enter Proc.read .idle .gone κ l c = s.hall.proc κ l := by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _)
  have lv : ∀ p, s.hall.leave Proc.read .gone κ l p c = s.hall.put κ l p := fun p => by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _)
  obtain ⟨p', s', a1, a2, a3, a4, a5, a6, a7, a8⟩ := enters G b hl hc (en ▸ (b.good κ l).1) (en ▸ hx) m1 m2 e
    (by cases c <;> first | trivial | exact absurd rfl (h2 _ _)) gen
    (by cases c <;> first | trivial | exact absurd rfl (h2 _ _)) fine still ask tab
  rw [lv] at a4
  have pr : s'.hall.proc = update s.hall.proc κ (update (s.hall.proc κ) l p') := by rw [a4]; rfl
  exact ⟨s', a1, a6 (pr ▸ update_both (P := Fit) b.good a3) (a4 ▸ b.named), by rw [X, pr, update_self, update_self, a2], by rw [a5, update_self],
    ⟨fun j hj => ⟨by rw [X, pr, update_self, update_of_ne hj]; rfl, by rw [a5, update_of_ne hj]⟩, a7, fun κ' c => by rw [pr, update_of_ne c]⟩, a8⟩

/-- Each honest party takes its step in turn, while G holds of the notes of all. -/
theorem round {A B : Fin 4 → Local → Notes duo → Prop} {G : Fin 4 → Notes duo → Prop} (hA : ∀ l x t, A l x t → G l t)
    (hB : ∀ l x t, B l x t → G l t) (go : ∀ s l, l ≠ 3 → Base grp L m s → (∀ j ≠ 3, G j (s.notes κ j)) → A l (X s κ l) (s.notes κ l) →
      ∃ s', Leads s s' ∧ Base grp L m s' ∧ B l (X s' κ l) (s'.notes κ l) ∧ Aside κ l s s')
    (h : Base grp L m s ∧ ∀ l ≠ 3, A l (X s κ l) (s.notes κ l)) :
    ∃ s', (Leads s s' ∧ Grows κ s s') ∧ Base grp L m s' ∧ ∀ l ≠ 3, B l (X s' κ l) (s'.notes κ l) := by
  have key : ∀ n ≤ 3, ∃ s', (Leads s s' ∧ Grows κ s s') ∧ Base grp L m s' ∧ ∀ l : Fin 4, l ≠ 3 →
      if l.val < n then B l (X s' κ l) (s'.notes κ l) else A l (X s' κ l) (s'.notes κ l) := fun n hn => by
    induction n with
    | zero => exact ⟨s, ⟨.refl s, .refl⟩, h.1, h.2⟩
    | succ n ih =>
      obtain ⟨s₁, a1, a2, a3⟩ := ih (by omega)
      have ne : (⟨n, by omega⟩ : Fin 4) ≠ 3 := fun e => by have := congrArg Fin.val e; simp at this; omega
      obtain ⟨s₂, b1, b2, b3, b4, b5⟩ := go s₁ ⟨n, by omega⟩ ne a2 (fun j hj => by
        have := a3 j hj; split at this; exacts [hB _ _ _ this, hA _ _ _ this]) (by simpa using a3 _ ne)
      refine ⟨s₂, ⟨a1.1.trans b1, a1.2.trans b5⟩, b2, fun j hj => ?_⟩
      by_cases c : j = ⟨n, by omega⟩
      · subst c; rwa [if_pos (Nat.lt_succ_self n)]
      · have : j.val ≠ n := fun e => c (Fin.ext e)
        rw [(b4 j c).1, (b4 j c).2]
        simpa only [show j.val < n + 1 ↔ j.val < n by omega] using a3 j hj
  obtain ⟨s', a1, a2, a3⟩ := key 3 le_rfl
  exact ⟨s', a1, a2, fun l hl => by
    have : l.val < 3 := by have := l.isLt; have : l.val ≠ 3 := fun e => hl (Fin.ext e); omega
    simpa [this] using a3 l hl⟩

end Refine.Freshet.Whole.Duo
