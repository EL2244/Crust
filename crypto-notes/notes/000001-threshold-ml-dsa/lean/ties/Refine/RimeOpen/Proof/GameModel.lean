import Refine.RimeOpen.Statement.Game
import Refine.RimeOpen.Proof.Eval
import Refine.Rime.Proof.GameModel
/-! # The model's side of the open form's game at fixed tables -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Function Finset Common Common.Hop Rime.Open
attribute [local irreducible] keyCheck gaussianSample outcome sumTest
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α β δ : Type}

/-! ## Draws -/
section
variable {G : Setting} {T : Signer G}
theorem calm_signAs (seed : Key) (c : String) (m : Dig) (rnd : Key) : Calm (signAs (T := T) seed c m rnd) :=
  calm_bind (calm_H _) fun _ => calm_need _
theorem calm_roundZ (p seed i z a r) : Calm (roundZ (T := T) p seed i z a r) := by
  unfold roundZ pairIds pairKeys
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_failure | exact calm_H _ | exact calm_test _ | exact calm_expand _ | exact calm_keyId ..
    | exact calm_piece .. | exact calm_view .. | exact calm_deal .. | exact calm_signAs .. | exact calm_unbox ..
    | exact calm_load .. | apply calm_bind | apply calm_all | apply calm_mapM | apply calm_elim | apply calm_discard
    | apply calm_map | intro _ | split
theorem once_start (p seed i) : Once Key (Rime.start (T := T) p seed i).run := by
  refine fun _ => ⟨⟨rfl, rfl⟩, fun _ => ?_⟩
  refine Calm.still (calm_bind (calm_H _) fun _ => ?_)
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_deal .. | apply calm_bind | apply calm_mapM | intro _
end
section
variable {W : World ℓ.n} (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem still_values (k) : NoDraw (values g a k) := by
  unfold values seeds opened Open.H Open.own
  repeat' with_reducible first
    | exact noDraw_pure _ | exact noDraw_call _ | apply noDraw_bind | apply noDraw_each | apply noDraw_map | intro _
theorem once_offer : Once Seed (Open.offer g a) := by
  refine once_early once_sample fun _ => ?_
  unfold seeds opened Open.H Open.own
  repeat' with_reducible first
    | exact noDraw_pure _ | exact noDraw_call _ | apply noDraw_bind | apply noDraw_each | apply noDraw_map | intro _
theorem still_step (room l) {y : Req ℓ W} (h : (y matches .reveal ..) ∨ (y matches .sign ..)) : NoDraw (Open.step g a room y l) := by
  have picks (c p) : NoDraw (picks g (fips (ℓ := ℓ) (W := W)) c p) := noDraw_each fun _ => still_steer (fun _ => noDraw_call _) _ _ _ _ _
  have mu (k m) : NoDraw (digest (fips (ℓ := ℓ) (W := W)) k m) := still_digest (fun _ => noDraw_call _) _ _
  cases y <;> simp only [Open.step]
  · simp at h
  · simp at h
  all_goals
    simp only [Open.H, Open.own]
    repeat' with_reducible first
      | exact noDraw_pure _ | exact noDraw_call _ | exact still_values _ _ _
      | exact picks _ _ | exact mu _ _ | intro _ | apply still_ite | apply noDraw_bind | apply noDraw_each | apply still_elim | split
theorem once_step (room y l) : Once Seed (Open.step g a room y l) := by
  cases y
  · simp only [Open.step]; split; exacts [once_early (once_offer g a) fun _ => trivial, trivial]
  · simp only [Open.step]; split
    · split
      · refine once_late (still_values _ _ _) fun _ => ?_
        split; exacts [once_early (once_offer g a) fun _ => trivial, trivial]
      · trivial
    · trivial
  all_goals exact once_of_still (still_step g a room l (by simp))
theorem still_final (k least c f s) : NoDraw (Outer.final (ℓ := ℓ) (W := W) k least c f s) :=
  still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ => noDraw_map _
    (noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => trivial)
end
theorem still_answer (a : Held (G φ κ)) (x) : NoDraw (a.answer (T := T φ κ) x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_pure _

/-! ## Tables -/
section
variable (g : Tables φ κ)
theorem text_value (v : δ) (z : Ora (T φ κ)) : value g v ((face φ κ).text z) = oracle g.oracles z := by
  cases z with
  | a rho =>
    have (p : Wide.Spot) : (g.oracles.shake128 (spotBytes p)).cut 0 1344 = g (.inl p) := by
      have e : ∃ p', spotBytes p' = spotBytes p := ⟨p, rfl⟩
      simp only [Tables.oracles, dif_pos e]; rw [spotBytes_injective e.choose_spec]; exact cut_stream _
    show value g v (Wide.expandA Wide.shake rho >>= fun a => Prog.ret a) = _
    simp only [value_bind, value_ret, Wide.expandA, value_each, Wide.shake]
    funext r s; simp only [oracle, Oracles.matrix, this]; rfl
  | _ => rfl
theorem text_still (z : Ora (T φ κ)) : NoDraw ((face φ κ).text z) := by
  cases z with
  | a rho => exact noDraw_bind (noDraw_each fun _ => noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ => trivial
  | _ => exact fun _ => trivial
theorem value_text (v : δ) (p : X (T φ κ) α) : value g v (p.via (face φ κ).text) = value (oracle g.oracles) v p := by
  rw [value_via]; simp only [text_value]
theorem law_once [Fintype δ] [Nonempty δ] {p : X (T φ κ) α} (h : Once δ p) :
    fixed g (p.via (face φ κ).text) = (unif δ).map fun v => value (oracle g.oracles) v p := by
  rw [once_law g _ (once_via text_still h)]; simp only [value_text]
theorem law_still {p : X (T φ κ) α} (h : NoDraw p) : fixed g (p.via (face φ κ).text) = .pure (value (oracle g.oracles) () p) := by
  rw [still_law g () _ (noDraw_via h text_still), value_text]
/-- The model's answer to a move on the fresh bytes τ. -/
def answerAt (O : Oracles φ κ) (τ : Key × Seed) : (y : Outer.Move ℓ (φ.world κ)) → Outer.State ℓ (φ.world κ) → y.Reply × Outer.State ℓ (φ.world κ)
  | .request n y, m => value (oracle O) τ.2 (Outer.answer false (.request n y) m)
  | y, m => value (oracle O) τ.1 (Outer.answer false y m)
theorem answer_law (y : Outer.Move ℓ (φ.world κ)) (m : Outer.State ℓ (φ.world κ)) :
    fixed g ((Outer.answer false y m).via (face φ κ).text) = (unif (Key × Seed)).map fun τ => answerAt g.oracles τ y m := by
  have k (h : Once Key (Outer.answer false y m)) : fixed g ((Outer.answer false y m).via (face φ κ).text) =
      (unif (Key × Seed)).map fun τ => value (oracle g.oracles) τ.1 (Outer.answer false y m) := by
    rw [law_once g h, ← unif_fst, PMF.map_comp]; rfl
  cases y with
  | request n y =>
    have h : Once Seed (Outer.answer false (.request n y) m) := by
      simp only [Outer.answer]; split
      · exact once_map (once_via (still_answer _) (once_map (once_step _ _ _ _ _)))
      · trivial
    rw [law_once g h, ← unif_snd, PMF.map_comp]; simp only [answerAt, Function.comp_def]
  | «name» p => exact k trivial
  | drop => exact k trivial
  | start i => exact k (by simp only [Outer.answer]; repeat' split
                           exacts [once_early (once_start _ _ _) fun _ => trivial, trivial, trivial])
  | deliver n r => exact k (by simp only [Outer.answer]; split
                               exacts [once_of_still (noDraw_bind (calm_roundZ ..).still fun _ => trivial), trivial])
  | recover i r => exact k (by simp only [Outer.answer]; repeat' split
                               exacts [once_of_still (noDraw_bind (calm_recover ..).still fun _ => trivial), trivial, trivial])
  | ack i gid => exact k (by simp only [Outer.answer]; split
                             exacts [once_early once_sample fun _ => noDraw_map _ (calm_signAs ..).still, trivial])
end

/-! ## The steps, with the links and notes that they leave -/
variable (O : Oracles φ κ) (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ)
theorem step_none (y : Req ℓ (φ.world κ)) (h : ¬ (y matches .offer)) : step O g a v y ⟨none, none⟩ = (none, ⟨none, none⟩, []) := by
  cases y <;> first | rfl | simp at h
theorem offer_shape : ∃ f u, step O g a v .offer ⟨none, none⟩ = (some u, ⟨some (f, u), none⟩, [.offer]) := by
  simp only [step, Open.step, and_self, if_true]; rw [runAs_bind]
  generalize runAs O a v (Open.offer g a.toShare) = o; exact ⟨o.1, o.2, rfl⟩
theorem commit_shape (f u salt) (S : SignerSet (G φ κ)) (h : a.i ∈ S.1) :
    step O g a v (.commit u salt S) (ofOffer (f, u)) = (none, ⟨none, none⟩, [.commit]) ∨ ∃ x y z f' u', step O g a v (.commit u salt S) (ofOffer (f, u)) =
      (some (x, y, z, u'), ⟨some (f', u'), some (⟨f, u, salt, S⟩, none)⟩, [.offer, .commit]) := by
  simp only [step, Open.step, ofOffer, h, and_self, if_true]
  rw [runAs_bind, runAs_ite]; split
  · rw [runAs_bind]
    generalize runAs O a v (Open.offer g a.toShare) = o; generalize runAs O a v (values g a.toShare _) = w
    exact .inr ⟨_, _, _, o.1, o.2, runAs_pure ..⟩
  · exact .inl (runAs_pure ..)
theorem reveal_shape (k : Token ℓ (φ.world κ)) (y : Asked ℓ) (h : y.ctx.length < 256) :
    step O g a v (y.req k.u) (ofToken k none) = (none, ⟨none, none⟩, []) ∨ y.cms a.i = (runAs O a () (values g a.toShare k)).cm ∧
      ∃ r, step O g a v (y.req k.u) (ofToken k none) =
        (some r, ofToken k (some (named O g k.S y)), [.bind k.S (named O g k.S y).ct (format y.ctx y.msg)]) := by
  have e : runAs O a v (values g a.toShare k) = runAs O a () (values g a.toShare k) :=
    value_noDraw _ _ _ _ (noDraw_via (still_values _ _ _) (still_answer a))
  simp only [step, Open.step, ofToken, h, and_self, if_true]
  rw [runAs_bind, e, runAs_ite]; split
  · rw [runAs_bind, show runAs O a v (digest fips g.pk (format y.ctx y.msg)) = (named O g k.S y).mu from rfl, runAs_bind,
      show runAs O a v (Open.H (.ct g.gid (named O g k.S y).mu k.S y.pick (y.cms ·) y.padded)) = (named O g k.S y).ct from rfl,
      runAs_bind, runAs_pure]
    generalize φ.sign _ _ _ _ = o
    cases o; exacts [.inl rfl, .inr ⟨‹_›, _, rfl⟩]
  · exact .inl rfl
theorem sign_shape (k : Token ℓ (φ.world κ)) (c : Content ℓ) (y) :
    (step O g a v (.sign k.u y.1 y.2) (ofToken k (some c))).2 = (⟨none, none⟩, given O g a.i k.S c y) := by
  have o : runAs O a v (each ℓ.n fun j => if j ∈ k.S.1 then Open.H (.cm g.gid j k.S (y.1 j)) else pure (c.cms j, 0)) =
      fun j => if j ∈ k.S.1 then hs O (.cm g.gid j k.S (y.1 j)) else (c.cms j, 0) := by
    simp only [runAs_each, runAs_ite]; rfl
  have s : (∑ j, (if j ∈ k.S.1 then hs O (.cm g.gid j k.S (y.1 j)) else (c.cms j, 0) : Dig × (Index ℓ → Wrap ℓ.t)).2) =
      ∑ j ∈ k.S.1, (hs O (.cm g.gid j k.S (y.1 j))).2 := by
    simp only [apply_ite Prod.snd]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have t : (∀ j, (if j ∈ k.S.1 then hs O (.cm g.gid j k.S (y.1 j)) else (c.cms j, 0) : Dig × (Index ℓ → Wrap ℓ.t)).1 = c.cms j) ↔
      ∀ j ∈ k.S.1, (hs O (.cm g.gid j k.S (y.1 j))).1 = c.cms j := ⟨fun h j hj => by simpa [hj] using h j, fun h j => by split; exacts [h j ‹_›, rfl]⟩
  have pk (pad) : runAs O a v (picks g fips c pad) = value (oracle O) () (picks g stockHash c pad) := by
    simp only [picks, steer, runAs_each, runAs_bind, runAs_map, runAs_pure, value_each, value_bind, value_map, value_pure]; rfl
  simp only [step, Open.step, ofToken, if_true, given]
  rw [runAs_bind, o, runAs_ite, apply_ite Prod.snd, apply_ite (Prod.mk _)]
  refine if_congr (and_congr t Iff.rfl) ?_ rfl
  rw [runAs_bind, s, pk, runAs_bind, runAs_bind, runAs_bind]; rfl

/-! ## Moves -/
variable (τ : Key × Seed) (m : Outer.State ℓ (φ.world κ))
theorem run_still {γ : Type} (w : γ) {y : Y (T φ κ) α} (h : Calm y) : run O w y = run O () y := value_noDraw _ _ _ _ h.still
theorem at_name (p) : answerAt O τ (.name p) m = ((), if m.description = none ∧ Names p ∧ ∀ j ∉ κ.C, m.vk j = some (p.keys j)
    then { m with description := p } else m) := by
  simp only [answerAt, Outer.answer, value_pure, Names, and_assoc]
  exact congrArg (Prod.mk ()) (ite_congr rfl (fun _ => rfl) fun _ => rfl)
theorem at_start (i) : answerAt O τ (.start i) m = m.description.elim (none, m) fun p => if i ∈ κ.C then (none, m) else
    let o := run O τ.1 (Rime.start p (m.seed i) i); (o.map (·.1), { m with runs := m.runs ++ [(i, o.map (·.2))] }) := by
  simp only [answerAt, Outer.answer]
  cases m.description with
  | none => rfl
  | some p => by_cases h : i ∈ κ.C <;> simp only [h, not_true, not_false_iff, if_true, if_false, Option.elim_some, value_bind] <;> rfl
theorem at_deliver (n r p i x) (h : m.description = some p) (h' : m.runs[n]? = some (i, some x)) : answerAt O τ (.deliver n r) m =
    let o := run O () (roundZ p (m.seed i) i false x r); (o.map (·.1), { m with runs := m.runs.set n (i, o.bind (·.2)) }) := by
  simp only [answerAt, Outer.answer, h, h', value_bind, ← run_still O τ.1 (calm_roundZ ..)]; rfl
theorem at_deliver_none (n r) (h : ∀ i x, m.runs[n]? ≠ some (i, some x)) : answerAt O τ (.deliver n r) m = (none, m) := by
  simp only [answerAt, Outer.answer]; split
  · exact absurd ‹_› (h _ _)
  · rfl
theorem at_recover (i r p) (h : m.description = some p) : answerAt O τ (.recover i r) m = if i ∈ κ.C then (false, m) else
    let o := run O () (recover p (m.seed i) i r); (o.isSome, { m with processes := m.processes ++ o.toList }) := by
  by_cases c : i ∈ κ.C <;> simp only [answerAt, Outer.answer, h, c, not_true, not_false_iff, if_true, if_false, value_bind,
    ← run_still O τ.1 (calm_recover ..)] <;> rfl
theorem at_ack (i gid) : answerAt O τ (.ack i gid) m =
    (if i ∈ κ.C then none else run O () (signAs (T := T φ κ) (m.seed i) "ack" gid τ.1), m) := by
  by_cases c : i ∈ κ.C <;> simp only [answerAt, Outer.answer, c, not_true, not_false_iff, if_true, if_false, value_bind,
    value_sample, value_map, ← run_still O τ.1 (calm_signAs ..)] <;> rfl
/-- The state after a step of process n. -/
def after (m : Outer.State ℓ (φ.world κ)) (n : ℕ) (gid : Dig) (i : Fin ℓ.n) (st : Outer.Store ℓ (φ.world κ)) (l : List (Note (G φ κ))) :
    Outer.State ℓ (φ.world κ) := { m with kept := update m.kept n st, log := l.map (gid, i, ·) ++ m.log }
theorem at_request (n y g a) (h : m.processes[n]? = some (g, a)) : answerAt O τ (.request n y) m =
    let t := (m.kept n).take y; let r := step O g a τ.2 y t.2.1; (r.1, after m n g.gid a.i (t.2.2.put t.1 r.2.1) r.2.2) := by
  simp only [answerAt, Outer.answer, h, value_map]
  rw [show value (oracle O) τ.2 ((Outer.session g a.toShare y (m.kept n)).via (a.answer (T := T φ κ))) = _ from runAs_map O τ.2 a _ _]; rfl
theorem at_request_none (n y) (h : m.processes[n]? = none) : answerAt O τ (.request n y) m = (none, m) := by
  simp only [answerAt, Outer.answer, h]; rfl
theorem at_drop (n j u gid i) : answerAt O τ (.drop n j u) m = ((), after m n gid i ((m.kept n).drop u j) []) := rfl

/-! ## The front on the model -/
/-- The value of a program of the front that sends moves alone. -/
def under : Below φ κ α → Outer.State ℓ (φ.world κ) → α × Outer.State ℓ (φ.world κ)
  | .ret x, m => (x, m)
  | .draw p k, m => under (k p.support_nonempty.some) m
  | .ask (.inl (.inl _)) k, m => under (k fun _ => 0) m
  | .ask (.inl (.inr _)) k, m => under (k fun _ => 0) m
  | .ask (.inr y) k, m => under (k (answerAt O τ y m).1) (answerAt O τ y m).2
theorem under_pure (x : α) : under O τ (pure x) m = (x, m) := rfl
theorem under_map (y : Outer.Move ℓ (φ.world κ)) (f : y.Reply → α) :
    under O τ (@Functor.map (Below φ κ) _ (no_index y.Reply) α f (move y)) m = (f (answerAt O τ y m).1, (answerAt O τ y m).2) := rfl
theorem under_bind (y : Outer.Move ℓ (φ.world κ)) (f : y.Reply → Below φ κ α) :
    under O τ (@Bind.bind (Below φ κ) _ (no_index y.Reply) α (move y) f) m = under O τ (f (answerAt O τ y m).1) (answerAt O τ y m).2 := rfl
theorem under_drop (f : Front φ κ) (n j b gid i) : under O τ (drop f n j b) m = ((none, f), after m n gid i ((m.kept n).drop (handle b) j) []) := rfl
variable (t : Tables φ κ)
theorem map_law (y : Outer.Move ℓ (φ.world κ)) (f : y.Reply → α) : fixed t ((f <$> move y).serve (Outer.host false (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (f <$> move y) m := by
  show fixed t (Prog.bind ((Outer.answer false y m).via (face φ κ).text) fun r => .ret (f r.1, r.2)) = _
  rw [fixed_bind', answer_law, PMF.bind_map]; rfl
theorem pure_law (x : α) : fixed t ((pure x : Below φ κ α).serve (Outer.host false (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (pure x) m := (PMF.map_const _ _).symm
theorem quiet (n) (y : Asked ℓ) (hd) (τ τ' : Key × Seed) : answerAt O τ (.request n (y.req hd)) m = answerAt O τ' (.request n (y.req hd)) m := by
  cases e : m.processes[n]? with
  | none => rw [at_request_none O τ m n _ e, at_request_none O τ' m n _ e]
  | some x =>
    rw [at_request O τ m n _ x.1 x.2 e, at_request O τ' m n _ x.1 x.2 e]
    simp only [show ∀ l, step O x.1 x.2 τ.2 (y.req hd) l = step O x.1 x.2 τ'.2 (y.req hd) l from fun l =>
      value_noDraw _ _ _ _ (noDraw_via (still_step _ _ _ l (by simp)) (still_answer _))]
theorem front_law (vk) (y : Call φ κ) (f : Front φ κ) : fixed t ((front vk (.inr y) f).serve (Outer.host false (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (front vk (.inr y) f) m := by
  cases y <;> simp only [front, Option.elim, drop]
  case pair n b u c e =>
    split
    swap
    · exact map_law m t _ _
    rename_i w _
    show fixed t (Prog.bind ((Outer.answer false (.request n (w.2.2.req (handle b))) m).via (face φ κ).text) _) = _
    rw [fixed_bind', answer_law, PMF.bind_map]
    have q (τ) := quiet t.oracles m n w.2.2 (handle b) τ (0, 0)
    rw [show (fun τ => under t.oracles τ (move (.request n (w.2.2.req (handle b))) >>= _) m) = _ from
      funext fun τ => (under_bind t.oracles τ m _ _).trans (by rw [q τ])]
    simp only [comp_def, q]
    rw [PMF.bind_const]
    generalize answerAt t.oracles (0, 0) _ m = r
    obtain ⟨_ | own, m'⟩ := r
    · exact pure_law m' t (none, f)
    · exact map_law m' t (.request n (.sign (handle b) _ _)) _
  all_goals repeat' split
  all_goals first | exact map_law m t _ _ | exact pure_law m t _
end Rime.Tie.OpenTie.Code
