import Ml87.Glaze.Game.Proof.Generated.WireRunsWorld
-- A copy of `Glaze.Game.Proof.Generated.WireRunsSteps` at the constants of ML-DSA-87.
/-! # Honest key generation on signatures and a KEM: the frame of a step -/
noncomputable section
namespace Glaze.Game.Generated.WireRuns
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical Runs
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {test : ℕ → Pair → Prop} {α γ : Type} {L : PMF γ}

/-- The keys of all parties. -/
structure Keys (π : Suite Γ.ρ) where (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK)
def Keys.listed (K : Keys π) : Listed π := fun i => ((K.id i).1, (K.kem i).1)
def Keys.secret (K : Keys π) (i : Party Γ.ρ) : Secret π := ((K.id i).2, (K.kem i).2)
/-- The signature of `l` on `x` passes. -/
def Valid (K : Keys π) (l : Party Γ.ρ) (x : Item Γ.ρ) (o : Option π.sig.Sig) : Prop :=
  o.elim False fun s => π.checks (K.id l).1 (π.text (l, x)) s
/-- Under these keys signatures pass and ciphertexts open. -/
structure Keys.Sure (K : Keys π) : Prop where
  sign : ∀ i x, ∀ s ∈ (Env.closed.law (π.sig.sign (K.id i).2 (π.text (i, x)))).support, Valid K i x s
  opens : ∀ i, ∀ c ∈ (Env.closed.law (π.kem.encaps (K.kem i).1)).support, π.opens (K.kem i).2 c.1 = c.2
abbrev seat (K : Keys π) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (es : Entries Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig) : Seat π :=
  ⟨bad, i, K.secret i, K.listed, es, sigs⟩

/-! ## The inner code -/
variable {c : Seat π} {u : Near π} {K : Keys π} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {es : Entries Γ.ρ} {sigs : Party Γ.ρ → Option π.sig.Sig}
theorem sat_ora {z : Ora₅ Γ.ρ} {P} (a : ∀ r ∈ (ro laws₆ (.inl (.inr z)) u.2.2).support, P r.1 (u.1, u.2.1, r.2)) : Sat (low c) (ora₅ z) u P :=
  sat_under.2 (sat_map.2 (sat_hash a))
theorem gives_ora {z : Ora₅ Γ.ρ} {v} (e : five u.2.2 z = some v) : Gives (low c) (ora₅ z) u v := sat_ora fun r hr => by
  rw [ro_some (z := .inl (.inr z)) (T := u.2.2) (v := v) laws₆ e, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
theorem sat_holds {z : Ora₅ Γ.ρ} : Sat (low c) (ora₅ z) u fun v u' => five u'.2.2 z = some v ∧ Runs.Keeps u.2.2 u'.2.2 ∧ u'.1 = u.1 :=
  sat_ora fun _ hr => ⟨(ro_keeps hr).2.1, (ro_keeps hr).1, rfl⟩
theorem gives_check {l x} : Gives (low (seat K bad i es sigs)) (ask₅ (.check l x)) u (Valid K l x (sigs l)) := by
  refine sat_under.2 (sat_map.2 ?_)
  dsimp only
  cases sigs l
  exacts [sat_pure.2 ⟨rfl, rfl⟩, gives_verify.sat ⟨rfl, rfl⟩]
theorem sat_sign {x P} (sure : K.Sure) (a : ∀ s, Valid K i x s → P () ({ u.1 with sig := s }, u.2)) :
    Sat (low (seat K bad i es sigs)) (ask₅ (.sign x)) u P := sat_under.2 (sat_map.2 (sat_signs fun s m => a s (sure.sign i x s m)))
/-- What code of a party gives, from the secrets `s`. -/
abbrev Does (test : ℕ → Pair → Prop) (c : Seat π) (p : Code₅ Γ α) (s : Secrets Γ.ρ × Loaded Γ) (u : Near π)
    (P : α × Secrets Γ.ρ × Loaded Γ → Near π → Prop) : Prop := Sat (low c) (p.serve (operate₅ test c.i 0) s) u P
variable {s : Secrets Γ.ρ × Loaded Γ}
theorem does_bind {β} {p : Code₅ Γ α} {f : α → Code₅ Γ β} {P} (a : Does test c p s u fun r u' => Does test c (f r.1) r.2 u' P) :
    Does test c (p >>= f) s u P := by
  rw [Does, serve_seq]; exact sat_bind.2 a
theorem does_op {x : Op₅ Γ} {P} (a : Sat (low c) (operate₅ test c.i 0 x s) u P) : Does test c (op₅ x) s u P := by
  rwa [Does, op₅, serve_call]
theorem does_oras {n} {z : Fin n → Ora₅ Γ.ρ} (e : ∀ l, (z l).Ans = Dig) {P}
    (a : ∀ d T, Runs.Keeps u.2.2 T → (∀ l, five T (z l) = some (cast (e l).symm (d l))) → P (d, s) (u.1, u.2.1, T))
    {f : Fin n → Code₅ Γ Dig} (hf : ∀ l, HEq (f l) (op₅ (.ora (z l)))) : Does test c (each n f) s u P := by
  rw [Does, serve_each (g := fun l => cast (e l) <$> ora₅ (z l)) fun l => ?_]
  · refine sat_map.2 ((sat_each (fun w' => w'.1 = u.1 ∧ w'.2.1 = u.2.1 ∧ Runs.Keeps u.2.2 w'.2.2)
      (fun l v w' => five w'.2.2 (z l) = some (cast (e l).symm v))
      (fun l w' x => sat_map.2 (sat_ora fun r hr => ?_)) ⟨rfl, rfl, fun _ _ => id⟩).mono fun d w' c => ?_)
    · have k := ro_keeps hr
      exact ⟨⟨x.1, x.2.1, fun _ _ c => k.1 _ _ (x.2.2 _ _ c)⟩, k.2.1.trans (by simp), fun _ _ _ => five_keeps k.1 _ _⟩
    · obtain ⟨_, _, T⟩ := w'
      obtain ⟨⟨⟨⟩, ⟨⟩, k⟩, c⟩ := c
      exact a d T k c
  · have key {y : Ora₅ Γ.ρ} {D : Type} (e : y.Ans = D) (p : Code₅ Γ D) (h : HEq p (op₅ (.ora y))) :
        p.serve (operate₅ test c.i 0) s = (·, s) <$> cast e <$> ora₅ y := by
      subst e; obtain rfl := eq_of_heq h
      exact (serve_call ..).trans (congrArg _ (id_map _).symm)
    exact key _ _ (hf l)
theorem does_checks {x : Party Γ.ρ → Item Γ.ρ} {P} (a : P (fun l => Valid K l (x l) (sigs l), s) u) :
    Does test (seat K bad i es sigs) (each _ fun l => op₅ (.check l (x l))) s u P := by
  rw [Does, serve_each (g := fun l => ask₅ (.check l (x l))) fun l => serve_call ..]
  exact sat_map.2 ((gives_each (f := fun l => ask₅ (.check l (x l))) fun _ => gives_check).sat a)
/-- The step ends with a signed message on the view `t`. -/
def Posted (K : Keys π) (i : Party Γ.ρ) (t : Trail Γ.ρ) (F : Body Γ.ρ → Secrets Γ.ρ → Near π → Prop) (y : Said₅ Γ)
    (r : Option (Run Γ.ρ) × Secrets Γ.ρ) (u : Near π) : Prop :=
  ∃ b, y = .signed (.inl (t, b)) ∧ r.1 = some ⟨t, b, none, false⟩ ∧ Valid K i (.inl (t, b)) u.1.sig ∧ F b r.2 u
theorem does_post {t b} {F : Body Γ.ρ → Secrets Γ.ρ → Near π → Prop} (sure : K.Sure) (a : ∀ o, F b s.1 ({ u.1 with sig := o }, u.2)) :
    Does test (seat K bad i es sigs) (post t b) s u fun r u' => Posted K i t F r.1.1 (r.1.2, r.2.1) u' :=
  does_bind (does_op (sat_map.2 (sat_sign sure fun o v => sat_pure.2 ⟨b, rfl, rfl, v, a o⟩)))
theorem via_turn {x} {s : (scheme₅ Γ test).State} {P : γ → Said₅ Γ → Option (Run Γ.ρ) × Secrets Γ.ρ → Loaded Γ → Near π → Prop}
    (a : Via (low c) ((control₅ True i x (s.1 0).1).serve (operate₅ test i 0) ((s.1 0).2, s.2)) u L fun c r u' => P c r.1.1 (r.1.2, r.2.1) r.2.2 u') :
    Via (low c) ((scheme₅ Γ test).step i 0 x () s) u L fun c r u' => P c r.1.1 (r.2.1 0) r.2.2 u' :=
  via_fmap (a.mono fun _ _ _ c => by simpa using c)
theorem sat_turn {x} {s : (scheme₅ Γ test).State} {P : Said₅ Γ → Option (Run Γ.ρ) × Secrets Γ.ρ → Loaded Γ → Near π → Prop}
    (a : Sat (low c) ((control₅ True i x (s.1 0).1).serve (operate₅ test i 0) ((s.1 0).2, s.2)) u fun r u' => P r.1.1 (r.1.2, r.2.1) r.2.2 u') :
    Sat (low c) ((scheme₅ Γ test).step i 0 x () s) u fun r u' => P r.1.1 (r.2.1 0) r.2.2 u' :=
  sat_map.2 (a.mono fun _ _ c => by simpa using c)
theorem via_advance {t P} (valid : ∀ l, Valid K l (.inl (t, es l)) (sigs l))
    (a : Via (low (seat K bad i es sigs)) ((Runs.after True i ⟨t, es i, none, false⟩ es).serve (operate₅ test i 0) s) u L P) :
    Via (low (seat K bad i es sigs)) ((advance True i ⟨t, es i, none, false⟩ es).serve (operate₅ test i 0) s) u L P := by
  rw [advance_eq, serve_seq]
  refine Sat.bind_via (does_checks (P := fun a u' => a = (fun l => Valid K l (.inl (t, es l)) (sigs l), s) ∧ u = u') ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  dsimp only
  rwa [if_neg (not_not.2 ⟨valid, rfl, nofun⟩)]

/-! ## The outer code -/
/-- One step of the inner code, with its calls answered by the party. -/
def inner (test : ℕ → Pair → Prop) (i : Party Γ.ρ) (keys : Listed π) (es : Entries Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig)
    (y : Command (types₅ Γ) ⊕ In₅ Γ) (z : (scheme₅ Γ test).State) (w : Wire π) :
    Code₆ π (((Said₅ Γ × List (Note (types₅ Γ))) × (scheme₅ Γ test).State) × Wire π) :=
  ((scheme₅ Γ test).step i 0 y () z).serve (answering i keys es sigs) { w with sig := none }
def out (s : Inner₆ π test) (k : ℕ) (r : ((Said₅ Γ × List (Note (types₅ Γ))) × (scheme₅ Γ test).State) × Wire π) :
    ((Said₅ Γ × Option π.sig.Sig) × List (Note (types₅ Γ))) × Inner₆ π test := (((r.1.1.1, r.2.sig), r.1.1.2), r.1.2, update s.2.1 0 r.2, k)
theorem wired_next (s : Inner₆ π test) : wired test i 0 (.inr (.next es sigs)) s = ask₆ .describe >>= fun keys =>
    (if ∃ r ∈ (s.1.1 0).1, r.trail = [] then each _ fun l => if l = i then pure 0 else crypt (.decaps (π.ofBytes ((es l).tag.1 i)))
      else pure (s.2.1 0).got) >>= fun got => inner test i keys es sigs (.inr (.next es)) s.1 { s.2.1 0 with got } >>= fun r =>
    out s s.2.2 <$> if ∃ y ∈ (r.1.2.1 0).1, y.dealt then inner test i keys es sigs (.inr (.seal (fun _ => [], r.2.sealed))) r.1.2 r.2 else pure r := by
  unfold wired
  refine congrArg _ (funext fun keys => ?_)
  dsimp only
  split <;> rfl
theorem wired_keygen (c a) (s : Inner₆ π test) : wired test i 0 (.inl (.keygen c a)) s = ask₆ .describe >>= fun keys =>
    if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then
      (each _ fun l => if l = i then pure ([], 0) else Prod.map π.toBytes id <$> crypt (.encaps s.2.2 l (keys l).2)) >>= fun e =>
      out s (s.2.2 + 1) <$> inner test i keys (fun _ => {}) (fun _ => none) (.inl (.keygen c (a.1, (e · |>.1), 0))) s.1 { sent := (e · |>.2) }
    else pure (((.quiet, none), []), s) := rfl
theorem wired_last (s : Inner₆ π test) : wired test i 0 (.inr (.last sigs)) s = ask₆ .describe >>= fun keys =>
    inner test i keys (fun _ => {}) sigs (.inr .last) s.1 (s.2.1 0) >>= fun r =>
    (match r.1.1.1 with | .loaded y => ask₆ (.live y) | _ => pure ()) >>= fun _ => pure (out s s.2.2 r) := by
  unfold wired
  refine congrArg _ (funext fun keys => congrArg _ (funext fun r => ?_))
  obtain ⟨⟨⟨y, _⟩, _⟩, _⟩ := r
  cases y <;> rfl
variable {w : Desk π} {n : ℕ → Prop}
theorem via_inner {x z W} {P : γ → _ → Desk π → Prop} (only : Only (Fine n) ((scheme₅ Γ test).step i 0 x () z))
    (a : Via (low (seat K bad i es sigs)) ((scheme₅ Γ test).step i 0 x () z) ({ W with sig := none }, w) L fun c r u => P c (r, u.1) u.2) :
    Via (code bad i (K.secret i)) (inner test i K.listed es sigs x z W) w L fun c r w' =>
      P c r w' ∧ Adds n w w' ∧ r.2.sent = W.sent ∧ r.2.got = W.got :=
  via_served ((a.and (sat_stays only)).mono fun _ _ _ c => ⟨c.1, c.2.toAdds, c.2.sent, c.2.got⟩)
theorem sat_inner {x z W} {P : _ → Desk π → Prop} (only : Only (Fine n) ((scheme₅ Γ test).step i 0 x () z))
    (a : Sat (low (seat K bad i es sigs)) ((scheme₅ Γ test).step i 0 x () z) ({ W with sig := none }, w) fun r u => P (r, u.1) u.2) :
    Sat (code bad i (K.secret i)) (inner test i K.listed es sigs x z W) w fun r w' =>
      P r w' ∧ Adds n w w' ∧ r.2.sent = W.sent ∧ r.2.got = W.got :=
  sat_serve.2 ((a.and (sat_stays only)).mono fun _ _ c => ⟨c.1, c.2.toAdds, c.2.sent, c.2.got⟩)

/-! ## The states between steps -/
/-- No party is corrupt, the keys are those of the set-up, and no key is loaded. -/
structure Calm (K : Keys π) (z : Outer π test) : Prop where
  honest : ∀ i, ¬ z.1.log.Corrupt i
  keys : z.1.shared.keys = K.listed
  live : z.1.shared.live = ∅
  secret : ∀ i, (z.1.state i).1 = K.secret i
/-- All parties signed the messages `es` on the view `t`, and hold the secrets `sec` and the channels `W`. -/
structure At (K : Keys π) (t : Trail Γ.ρ) (es : Entries Γ.ρ) (sec : Party Γ.ρ → Secrets Γ.ρ) (W : Party Γ.ρ → Wire π) (r : Said₆ π)
    (z : Outer π test) : Prop extends Calm K z where
  said : ∀ i, (r i).1 = .signed (.inl (t, es i))
  valid : ∀ i, Valid K i (.inl (t, es i)) (r i).2
  run : ∀ i, (z.1.state i).2.1.1 0 = (some ⟨t, es i, none, false⟩, sec i)
  wire : ∀ i, (z.1.state i).2.2.1 0 = W i
abbrev model₆ (π : Suite Γ.ρ) (test : ℕ → Pair → Prop) (R₀ Qa Qs Qr : ℕ) : Model (scheme₆ π test) := modelOn test _ _ _ R₀ Qa Qs Qr
/-- One of the steps 2 to 8. -/
abbrev next (y : Said₆ π) : Net₆ π test (Said₆ π) := everyone₆ (.inr (.next (bodies fun i => (y i).1) fun i => (y i).2))
variable {R₀ Qa Qs Qr : ℕ} {z y : Outer π test} {r : Said₆ π} {t : Trail Γ.ρ} {sec : Party Γ.ρ → Secrets Γ.ρ} {W : Party Γ.ρ → Wire π}
theorem lets_next {w} : Lets (model₆ π test R₀ Qa Qs Qr) (.inr (.next es sigs)) i w := ⟨trivial, fun c => by cases c⟩
theorem lets_last {w} : Lets (model₆ π test R₀ Qa Qs Qr) (.inr (.last sigs)) i w := ⟨trivial, fun c => by cases c⟩
theorem At.bodies (h : At K t es sec W r z) : (bodies fun i => (r i).1) = es := funext fun i => by simp only [Generated.bodies, h.said]
theorem Calm.next (h : Calm K z) (a : (∀ i, ¬ y.1.log.Corrupt i) ∧ Adds n z.desk y.desk ∧ ∀ i, (y.1.state i).1 = (z.1.state i).1) : Calm K y :=
  ⟨a.1, a.2.1.keys.trans h.keys, a.2.1.live.trans h.live, fun i => (a.2.2 i).trans (h.secret i)⟩
/-- What party `i` said and holds after a step. -/
abbrev After (P : Said₅ Γ → Option (Run Γ.ρ) × Secrets Γ.ρ → Near π → Prop) (W : Wire π) (o : Said₅ Γ × Option π.sig.Sig) (s : Inner₆ π test)
    (w : Desk π) : Prop := (o.2 = (s.2.1 0).sig ∧ (s.2.1 0).sent = W.sent ∧ (s.2.1 0).got = W.got) ∧ P o.1 (s.1.1 0) (s.2.1 0, w)
/-- One of the steps 3 to 8, in which all checks of signatures pass. -/
theorem At.round (h : At K t es sec W r z) (ne : t ≠ []) (P : Party Γ.ρ → γ → Said₅ Γ → Option (Run Γ.ρ) × Secrets Γ.ρ → Near π → Prop)
    (keep : ∀ i a y s x w w', Runs.Keeps w.2 w'.2 → P i a y s (x, w) → P i a y s (x, w'))
    (step : ∀ i bad ld w, Runs.Keeps z.2 w.2 → Via (low (seat K bad i es fun l => (r l).2))
      ((Runs.after True i ⟨t, es i, none, false⟩ es).serve (operate₅ test i 0) (sec i, ld)) ({ W i with sig := none }, w) L
      fun a r u => (∀ y ∈ r.1.2, y.dealt = false) ∧ P i a r.1.1 (r.1.2, r.2.1) u) :
    Via (net (model₆ π test R₀ Qa Qs Qr)) (next r) z (each Γ.ρ.N fun _ => L) fun a r y => (Calm K y ∧ Adds (· = t.length) z.desk y.desk) ∧
      ∀ i, After (P i (a i)) (W i) (r i) (y.1.state i).2 y.desk := by
  rw [next, h.bodies]
  refine (round_via (Adds (· = t.length)) .refl (fun _ _ _ => .trans) (fun i a => After (P i a) (W i)) h.honest (fun _ => lets_next)
    (fun _ _ _ _ _ _ _ => lets_next) (fun i a _ _ _ _ g p => ⟨p.1, keep i a _ _ _ _ _ g.table p.2⟩) fun i bad w _ g => ?_).mono
    fun _ _ _ c => ⟨⟨h.toCalm.next c.1, c.1.2.1⟩, c.2⟩
  rw [wired_next, h.secret, if_neg (by simp [h.run, ne]), h.wire]
  refine (sat_describe (n := (· = t.length))).bind_via ?_
  rintro _ w' ⟨rfl, g'⟩
  rw [pure_bind, g.keys, h.keys]
  refine (via_inner (n := (· = t.length)) (P := fun a r w => (∀ y ∈ (r.1.2.1 0).1, y.dealt = false) ∧ P i a r.1.1.1 (r.1.2.1 0) (r.2, w))
    (only_next (r := ⟨t, es i, none, false⟩) (by rw [h.run]))
    (via_turn (P := fun a y r _ u => (∀ y ∈ r.1, y.dealt = false) ∧ P i a y r u) ?_)).bind fun a x w'' c => sat_map.2 ?_
  · rw [h.run]
    exact via_advance h.valid (step i bad _ w' (g.trans g').table)
  · rw [if_neg fun ⟨y, m, d⟩ => by simp [c.1.1 y m] at d]
    exact sat_pure.2 ⟨g'.trans c.2.1, by simpa [out] using c.2.2, by simpa [out] using c.1.2⟩
/-- The keys of the channels stay. -/
abbrev Same (W W' : Party Γ.ρ → Wire π) : Prop := ∀ i, (W' i).sent = (W i).sent ∧ (W' i).got = (W i).got
theorem Calm.at {F : Party Γ.ρ → Body Γ.ρ → Secrets Γ.ρ → Near π → Prop} (h : Calm K y)
    (p : ∀ i, After (Posted K i t (F i)) (W i) (r i) (y.1.state i).2 y.desk) :
    ∃ es sec W', At K t es sec W' r y ∧ Same W W' ∧ ∀ i, F i (es i) (sec i) (W' i, y.desk) := by
  choose a es e₁ e₂ e₃ e₄ using p
  exact ⟨es, _, _, ⟨h, e₁, fun i => (a i).1 ▸ e₃ i, fun i => Prod.ext (e₂ i) rfl, fun _ => rfl⟩, fun i => (a i).2, e₄⟩
/-- One of the steps 3 to 7. -/
theorem At.next_via (h : At K t es sec W r z) (ne : t ≠ []) (F : Party Γ.ρ → γ → Body Γ.ρ → Secrets Γ.ρ → Whole Γ → Prop)
    (keep : ∀ i a b s T T', Runs.Keeps T T' → F i a b s T → F i a b s T')
    (step : ∀ i bad ld w, Runs.Keeps z.2 w.2 → Via (low (seat K bad i es fun l => (r l).2))
      ((Runs.after True i ⟨t, es i, none, false⟩ es).serve (operate₅ test i 0) (sec i, ld)) ({ W i with sig := none }, w) L
      fun a r u => Posted K i (t ++ [es]) (fun b s u => F i a b s u.2.2) r.1.1 (r.1.2, r.2.1) u) :
    Via (net (model₆ π test R₀ Qa Qs Qr)) (next r) z (each Γ.ρ.N fun _ => L) fun a r y => ∃ es' sec' W', At K (t ++ [es]) es' sec' W' r y ∧
      Adds (· = t.length) z.desk y.desk ∧ Same W W' ∧ ∀ i, F i (a i) (es' i) (sec' i) y.2 :=
  (h.round ne (fun i a => Posted K i (t ++ [es]) fun b s u => F i a b s u.2.2)
    (fun i a _ _ _ _ _ g ⟨b, p⟩ => ⟨b, p.1, p.2.1, p.2.2.1, keep i a _ _ _ _ g p.2.2.2⟩)
    fun i bad ld w g => (step i bad ld w g).mono fun _ _ _ p => ⟨let ⟨_, p⟩ := p; fun _ m => by cases p.2.1.symm.trans m; rfl, p⟩).mono
    fun a _ _ c => let ⟨es', sec', W', p⟩ := c.1.1.at (F := fun i b s u => F i (a i) b s u.2.2) c.2; ⟨es', sec', W', p.1, c.1.2, p.2⟩
theorem At.next (h : At K t es sec W r z) (ne : t ≠ []) (F : Party Γ.ρ → Body Γ.ρ → Secrets Γ.ρ → Whole Γ → Prop)
    (keep : ∀ i b s T T', Runs.Keeps T T' → F i b s T → F i b s T')
    (step : ∀ i bad ld w, Runs.Keeps z.2 w.2 → Does test (seat K bad i es fun l => (r l).2) (Runs.after True i ⟨t, es i, none, false⟩ es) (sec i, ld)
      ({ W i with sig := none }, w) fun r u => Posted K i (t ++ [es]) (fun b s u => F i b s u.2.2) r.1.1 (r.1.2, r.2.1) u) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (next r) z fun r y => ∃ es' sec' W', At K (t ++ [es]) es' sec' W' r y ∧
      Adds (· = t.length) z.desk y.desk ∧ Same W W' ∧ ∀ i, F i (es' i) (sec' i) y.2 :=
  (h.next_via (L := .pure ()) ne (fun i _ => F i) (fun i _ => keep i) fun i bad ld w g => (step i bad ld w g).via).sat.mono fun _ _ ⟨_, h⟩ => h

end Glaze.Game.Generated.WireRuns
