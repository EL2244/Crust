import Graupel.Proof.Top.LiveTop
import Graupel.Witness.Reuse.Alg
import Graupel.Witness.Reuse.Batch
/-! # Graupel: the adversary forges when it recovers s1, and never in the real game -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N ρ : ℕ} {st : State E → ℕ → Input → Code E (Output × State E)}
  {C : Finset Party} {g : (z : Oracle) → z.Ans} {α β : Type} {Inv : ConfOf F T N st → Prop} {pk : PK} {t : Task}
  {rid : Digest} {x : Bodies} {I : Finset Attempt} {a : Attempt} {m m1 m2 m3 : Bytes}

/-! ## Properties that the coordinator's rounds keep -/
variable (g Inv) in
def Stays (p : PlayerOf F T N st α) : Prop := ∀ w, Inv w → PlaysOf g p w fun r => Inv r.2
theorem Stays.bind {p : PlayerOf F T N st α} {f : α → PlayerOf F T N st β} (h : Stays g Inv p) (h' : ∀ a, Stays g Inv (f a)) :
    Stays g Inv (p >>= f) := fun w u => (h w u).bind fun r v => h' r.1 r.2 v
theorem stays_pure (a : α) : Stays g Inv (pure a) := fun _ u => u
theorem stays_asks (p : Prog Oracle Oracle.Ans α) : Stays g Inv (asksOf F T N st p) := fun w u =>
  Sure.mono (playsOf_asks (sure_all (P := fun _ => True) p fun _ => trivial) w) fun _ e => e.2 ▸ u
theorem plays_open {w named} {P : ByParty Output → Prop} (h : PlaysOf g (roundOf F T N st ρ
      (.inl (.sign ⟨⟨pk, committee T N⟩, named, m, .inr (rid, I)⟩)) t.signers.toList) w fun r => Inv r.2 ∧ P r.1)
    (h' : ∀ o, Stays g Inv (roundOf F T N st ρ (.inr (.openers o)) t.signers.toList)) :
    PlaysOf g (openRun F T N st ρ pk t named rid x I m) w fun r => Inv r.2 ∧ P r.1.1 := by
  unfold openRun
  refine h.bind fun r u => (stays_asks _ _ u.1).bind fun _ v => (stays_asks _ _ v).bind fun _ v =>
    (stays_asks _ _ v).bind fun _ v => (h' _ _ v).bind fun _ v => ⟨v, u.2⟩
theorem stays_close {r} (h : ∀ v, Stays g Inv (roundOf F T N st ρ (.inr (.values v)) t.signers.toList)) :
    Stays g Inv (closeRun F T N st ρ pk t r) := (h _).bind fun _ => stays_asks _

/-! ## A recovered key signs -/
/-- The commands of steal: a batch, and requests for m1 and m2. -/
def Sent (m1 m2 : Bytes) (_ : Party) (_ : ℕ) (c : Command types) : Prop :=
  (∃ y, c = .other y) ∨ ∃ r, c = .sign r ∧ (r.msg = m1 ∨ r.msg = m2)
theorem steal_shape {pub : Table} : Stays g (fun w : ConfOf F T N st => ∃ n, ShapeOf pub C n (Sent m1 m2) w.log)
    (steal F T N st pk t a m1 m2) := by
  have round {run y} (h : ∀ c, y = .inl c → Sent m1 m2 0 0 c) (l) : Stays g
      (fun w : ConfOf F T N st => ∃ n, ShapeOf pub C n (Sent m1 m2) w.log) (roundOf F T N st run y l) :=
    fun w ⟨n, s⟩ => Sure.mono (round_shapeOf l s fun _ _ => h) fun _ s => ⟨_, s⟩
  have message {run y} := round (run := run) (y := .inr y) nofun t.signers.toList
  have opened {run rid x m} (h : m = m1 ∨ m = m2) : Stays g (fun w : ConfOf F T N st => ∃ n, ShapeOf pub C n (Sent m1 m2) w.log)
      (openRun F T N st run pk t t.signers rid x {a} m) := fun w u => Sure.mono (plays_open (P := fun _ => True) (Sure.mono
    (round (fun _ e => .inr ⟨_, (Sum.inl.inj e).symm, h⟩) _ w u) fun _ v => ⟨v, trivial⟩) fun _ => message) fun _ v => v.1
  unfold steal
  refine Stays.bind ?_ fun _ => (opened (.inl rfl)).bind fun _ => (stays_close fun _ => message).bind fun _ =>
    (opened (.inr rfl)).bind fun _ => (stays_close fun _ => message).bind fun _ => stays_pure _
  unfold prepareOf
  exact (round (fun _ e => .inl ⟨_, (Sum.inl.inj e).symm⟩) _).bind fun _ => message.bind fun _ =>
    message.bind fun _ => message.bind fun _ => stays_pure _
theorem serve_bindOf (p : PlayerOf F T N st α) (f : α → PlayerOf F T N st β) (w) : (p >>= f).serve (modelOf F T N st).answer w =
    p.serve (modelOf F T N st).answer w >>= fun r => (f r.1).serve (modelOf F T N st).answer r.2 := Law.serve_bind ..
/-- The game starts with the dealer. -/
theorem game_eq (win : Goal (schemeOf F T N st) α) (A : Table → PlayerOf F T N st α) :
    (modelOf F T N st).game C win (fun y => A y.1) = dealer F T N st C >>= fun d =>
      (A d.1.table).serve (modelOf F T N st).answer d.2 >>= fun z => win z.1 z.2 := by
  simp only [Model.game, Model.play, show (schemeOf F T N st).setup = (fun d => (d.1, d.2, ())) <$> deal F T N from rfl,
    deal, dealer, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  exact (LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans
    (bind_congr fun a => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => pure_bind ..))))
theorem sure_dealer : Sure g (dealer F T N st C) fun d => Opens d.1.table.pk (modq d.1.s.1) ∧
    ∃ a K, d.2 = startOf F st C (dealtBy F T N d.1 a K) :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ a _ K _ => ⟨opens_key _ _ hs, a, K, rfl⟩
/-- A bound at each fixed table, with no added term. -/
theorem random_mono {p p' : Prog Oracle Oracle.Ans Prop} (h : ∀ g, fixed g p True ≤ fixed g p' True) :
    (Env.random Oracle.dist).Pr p ≤ (Env.random Oracle.dist).Pr p' := by
  have := random_le Oracle.dist (p'' := pure False) fun g => (h g).trans le_self_add
  rwa [chance_zero (p := pure False) _ fun _ => id, add_zero] at this
theorem fixed_mono {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {f f' : α → Prog Z V Prop}
    (h : Sure g p fun a => fixed g (f a) True ≤ fixed g (f' a) True) : fixed g (p >>= f) True ≤ fixed g (p >>= f') True := by
  have := fixed_le (f'' := fun _ => pure False) (h.mono fun _ u => u.trans le_self_add)
  rwa [fixed_zero (p := p >>= fun _ => pure False) (sure_skip fun _ => id), add_zero] at this
theorem forges : Forges := fun E F T N st C t a m1 m2 m3 few n1 n2 => by
  rw [recovers, forgeOf, Model.adv, game_eq _ fun pub => reuse F T N st pub.pk t a m1 m2 m3]
  refine random_mono fun g => fixed_mono (sure_dealer.mono ?_)
  rintro ⟨κ, _⟩ ⟨opens, a₀, K, e⟩
  dsimp only at opens e ⊢
  subst e
  simp only [reuse, serve_bindOf, LawfulMonad.bind_assoc]
  refine fixed_mono (Sure.mono (steal_shape (pub := κ.table) (C := C) _
    ⟨_, (shape_startOf (dealtBy F T N κ a₀ K)).more le_rfl nofun⟩) ?_)
  rintro ⟨s, w⟩ ⟨n, sh⟩
  by_cases got : s = some (modq κ.s.1)
  swap
  · exact (fixed_zero (p := pure _) fun u => got u.1).trans_le zero_le
  subst got
  refine (PMF.coe_le_one ..).trans_eq (fixed_one (sure_bind.2 (PlaysOf.map (Sure.mono (playsOf_asks (sure_signZero _) w) ?_)))).symm
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  refine sure_winsOf sh few ?_ ?_ (signedZero_accepted opens)
  · rintro _ _ _ _ _ (⟨_, e⟩ | ⟨_, e, -⟩) <;> cases e
  · rintro _ _ r (⟨_, e⟩ | ⟨_, e, u⟩) same <;> cases e
    exact u.elim (fun v => n1 (same.symm.trans v)) fun v => n2 (same.symm.trans v)

/-! ## The real step refuses the second request -/
/-- Each party's attempt stays closed in a round of messages. -/
theorem closed_message {S : Finset Party} {y : Input} (h : ∀ (s : State E) keys, Sure (Control.answers F g keys) (step s ρ y) fun z => Keeps s z.2)
    (e : ∀ p, input p (.inr y) = some y) (l) :
    Stays g (fun w : ConfOf F T N step => ∀ j ∈ S, Closed rid a (w.state j)) (roundOf F T N step ρ (.inr y) l) := fun w u =>
  Sure.mono (round_keepsOf (Inv := fun _ s => Closed rid a s) (Out := fun _ _ => True) l w (fun _ s _ c e' => by
    cases (e _).symm.trans e'; exact (h s _).mono fun _ k => ⟨Closed.keeps c k, trivial⟩) (fun _ => trivial) fun _ => trivial)
    fun _ k j m => k.1 j (u j m)
/-- A request for a closed attempt gets no answer. -/
theorem closed_request {w : ConfOf F T N step} (u : ∀ j ∈ t.signers, Closed rid a (w.state j)) :
    PlaysOf g (roundOf F T N step ρ (.inl (.sign (request T N pk t rid {a} m))) t.signers.toList) w fun r =>
      (∀ j ∈ t.signers, Closed rid a (r.2.state j)) ∧ ∀ j ∈ t.signers, r.1 j = none ∨ r.1 j = some .refused := by
  refine Sure.mono (round_keepsOf (Inv := fun _ s => Closed rid a s) (Out := fun _ o => o = none ∨ o = some .refused) _ w
    (fun _ s y c e => ?_) (fun _ => .inl rfl) fun _ => .inr rfl) fun _ k =>
    ⟨fun j m => k.1 j (u j m), fun j m => k.2 j (mem_toList.2 m) (u j m)⟩
  simp only [input, request] at e
  split_ifs at e
  cases e
  exact (step_sign_closed c).mono fun _ v => ⟨v.1, .inr (congrArg (some ·.1) (v.2 rfl (mem_singleton_self a)))⟩
theorem steal_none (D : Dealt) (h : Signers T N C t a) :
    PlaysOf g (steal F T N step D.table.pk t a m1 m2) (startOf F step C D) fun r => r.1 = none := by
  obtain ⟨few, many, good, has⟩ := h
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have openers {rid run} o := closed_message (F := F) (T := T) (N := N) (g := g) (ρ := run) (rid := rid) (a := a) (S := t.signers)
    (fun _ _ => step_openers_keeps o) (fun _ => rfl) t.signers.toList
  have values {rid run} v := closed_message (F := F) (T := T) (N := N) (g := g) (ρ := run) (rid := rid) (a := a) (S := t.signers)
    (fun _ _ => step_values_keeps v) (fun _ => rfl) t.signers.toList
  refine (plays_batchOf D few many good agrees_step).bind ?_
  rintro ⟨⟨rid, x⟩, w⟩ h
  refine PlaysOf.bind (plays_open (Inv := fun w => ∀ j ∈ t.signers, Closed rid a (w.state j)) (P := fun _ => True) ?_ openers)
    fun _ u => (stays_close values _ u.1).bind fun _ u => (plays_open (Inv := fun w => ∀ j ∈ t.signers, Closed rid a (w.state j))
      (P := fun y => ∀ j ∈ t.signers, y j = none ∨ y j = some .refused) (closed_request u) openers).bind fun r u =>
      (stays_close values _ u.1).bind fun _ _ => if_neg fun all => ?_
  · rcases h with ⟨failed, -⟩ | ⟨sh, view, blocks, u, -, h⟩
    · exact Sure.mono (closed_request fun j m => .inl ((failed.2 j m).2.2 rid)) fun _ v => ⟨v.1, trivial⟩
    refine Sure.mono (round_allOf (cmd' := fun _ _ _ => True) sh (by omega) (fun j m => (good j m).2)
      (fun _ _ _ u => by cases u.1) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      fun j m => ⟨.sign t.signers rid {a} m1, by rw [(h j m).1.secrets]; exact if_pos rfl, step_sign (h j m).1.idle (h j m).1.batch
        ⟨singleton_nonempty a, fun b u => ((h j m).1.has b).2 (mem_singleton.1 u ▸ has)⟩ rfl rfl⟩) fun r v => ⟨fun j m => ?_, trivial⟩
    obtain ⟨_, -, q, -⟩ := v.2.1 j m
    rw [show r.2.state j = _ from congrArg (·.2) q]
    exact .inr (.inr ⟨_, _, _, _, update_self .., if_pos (mem_singleton_self a)⟩)
  · obtain ⟨_, _, _, e⟩ := all j₀ m₀
    rcases u.2 j₀ m₀ with n | n <;> cases n.symm.trans e
/-- An adversary that ends with the void signature has chance 0 in the real game. -/
theorem forge_void {moment} {A : Threshold.Adversary (schemeOf F T N step) (Forgery types)}
    (h : ∀ g (D : Dealt) y, PlaysOf g (A (D.table, y)) (startOf F step C D) fun r => r.1.sig = void) :
    forge F T N moment C A = 0 := by
  unfold forge
  rw [← modelOf_step]
  refine chance_zero _ fun g => sure_gameOf fun D y _ => Sure.mono (h g D y) ?_
  rintro ⟨⟨o, m, _⟩, w⟩ rfl
  exact sure_map.2 (sure_map.2 ((void_rejected (pk := o.key) (msg := m)).mono fun _ v u => v u.1.1))
theorem refused : Refused := fun E F T N C => ⟨forgeOf_step, fun moment t a m1 m2 m3 h => forge_void fun g D _ =>
  (steal_none D h).bind (by
    rintro ⟨_, w⟩ rfl
    exact PlaysOf.map (Sure.mono (playsOf_asks (p := pure void) (P := (· = void)) rfl w) fun _ e => e.1))⟩
end Graupel.Reuse
