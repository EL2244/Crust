import Pingo.Game.Contents.Adds
import Pingo.Game.Contents.Plan
import Pingo.Game.Wire.Step.Reveal

/-! # Pingo: each new binding in the mirror is a binding on a desk -/
noncomputable section
namespace Pingo.Game.Contents
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Contents Engine
variable {Γ : Family} {α β : Type}

section Public
variable {o : Aim Γ} {L : Layout Γ} {j : Place Γ} {msg : Bytes}
theorem suits_hash (z : Other Γ) : Only (Suits o j msg) (hash z) := Within.call trivial
theorem suits_dig (z : Point Γ) : Only (Suits o j msg) (dig z) := Within.call trivial
theorem suits_act {x : Act Γ} (h : Suits o j msg (.inr x)) : Only (Suits o j msg) (act x) := Within.call h
theorem suits_fips (p : Common.P α) : Only (Suits o j msg) (fips p) := (Within.any p).via fun _ _ => suits_hash _
theorem suits_node (p : Dig) (b i q x y) : Only (Suits o j msg) (nodeOf p b i q x y) := suits_dig _
theorem suits_oracles (p : Common.Prog (Ora Γ) Ora.Ans α) : Only (Suits o j msg) (onOracles (Ans := Act.Ans) p) :=
  (Within.any p).via fun _ _ => Within.call trivial
attribute [local irreducible] Engine.Within every below tree path climb
theorem suits_answer (x m tr b k pick c π ct) : Only (Suits o j msg) (answer L j x m tr b k pick c π ct) := by
  unfold answer checked
  exact only_ite (only_bind (suits_hash _) fun _ => only_bind (only_every fun _ => only_bind (suits_dig _) fun _ =>
    only_bind (only_climb (suits_node _ _ _) _ _ _) fun _ => only_bind (suits_hash _) fun _ => only_bind (suits_oracles _) fun _ =>
      only_pure _) fun _ => only_ite (only_bind (suits_oracles _) fun _ => only_map (suits_act trivial)) (only_pure _)) (only_pure _)
/-- A message other than Reveal calls for no gate and no reply. -/
theorem suits_stage {y : In Γ} (h : ∀ k b cm σ, y ≠ .reveal k b cm σ) (key ok) (z : Stage Γ) :
    Only (Suits o j msg) (z.step key ok L j y) := by
  unfold Stage.step
  split
  · unfold pooling
    split
    · exact only_ite (only_bind (suits_dig _) fun _ => only_bind (suits_act trivial) fun _ => only_pure _) (only_pure _)
    · refine only_bind (suits_act trivial) fun _ => only_elim (only_pure _) fun _ => ?_
      unfold roots
      exact only_bind (only_every fun _ => only_ite (only_map (suits_act trivial)) (only_pure _)) fun _ => only_bind
        (only_below fun _ => only_ite (only_bind (only_below fun _ => suits_act trivial) fun _ =>
          only_bind (only_tree (suits_node _ _ _) _ _ _) fun _ => only_pure _) (only_pure _)) fun _ => only_pure _
    · exact only_ite (only_bind (suits_dig _) fun _ => only_bind (suits_act trivial) fun _ => only_pure _) (only_pure _)
    · exact only_ite (only_bind (suits_dig _) fun _ => only_pure _) (only_pure _)
    · exact only_pure _
  · refine only_ite (only_map ?_) (only_pure _)
    unfold blocking
    split
    · unfold commit
      exact only_bind (suits_act trivial) fun _ => only_bind (only_below fun _ => only_bind (suits_hash _) fun _ =>
        suits_act trivial) fun _ => only_pure _
    · exact (h _ _ _ _ rfl).elim
    · unfold score
      exact only_bind (only_every fun _ => suits_dig _) fun _ => only_ite (only_bind (only_below fun _ =>
        only_bind (only_every fun _ => suits_hash _) fun _ => only_bind (suits_fips _) fun _ =>
          only_bind (suits_hash _) fun _ => only_elim (only_pure _) fun _ => only_map (suits_act trivial))
        fun _ => only_pure _) (only_pure _)
    · refine only_elim (only_pure _) fun _ => ?_
      unfold proving
      exact only_ite (only_bind (suits_hash _) fun _ => only_bind (suits_act trivial) fun _ => only_elim (only_pure _) fun _ =>
        only_bind (only_path (suits_node _ _ _) _ _ _ _) fun _ => only_pure _) (only_pure _)
    · exact only_map (suits_answer ..)
    · exact only_ite (only_map (suits_answer ..)) (only_pure _)
    · exact only_pure _
  · exact only_pure _
end Public

variable {X : Ctx Γ} {h : Ghost Γ} {s : Mir Γ} {L : Rec Γ} {Y : Layout Γ} {j : Place Γ} {y : Option (In Γ)} {u : Stage Γ} {msg : Bytes}
theorem Adding.tri {o} {m : M Γ α} (a : Adding o m) (st : Steady m) : X.Tri m s L fun _ s' L' => Adds o s s' ∧ L <:+ L' :=
  fun r hr => .inr ⟨a.adds _ _ _ r hr, (st.grows _ _ _ r hr).record⟩
/-- Steps that call oracles alone, then the rest. -/
theorem tri_pub {c : Acts Γ α} {f : α → Acts Γ β} {a l} {Q : β → Mir Γ → Rec Γ → Prop} (P : Pub X.g c a l) (H : X.Held h s L)
    (S : Shut X.C s) (k : ∀ s' L', X.Held h s' L' → Shut X.C s' → Quiet X.C s L s' L' → (∀ z ∈ l, Knows X.g s' L' z) →
      X.Tri (X.mirrored Y j y u msg (f a)) s' L' Q) : X.Tri (X.mirrored Y j y u msg (c >>= f)) s L Q := by
  induction P generalizing s L with
  | ret a => exact k _ _ H S (.same ..) (by simp)
  | @ask z c a l P ih =>
    have e := X.mirrored_bind Y j y u msg (Common.call (R := Two Ora.Ans Act.Ans) (.inl z)) fun r => c r >>= f
    rw [X.mirrored_call] at e
    refine (congrArg (X.Tri · s L Q) e).mpr (.bind (.oracle calls unmoved H (.inl S) fun s' L' H' q m =>
      ih H' ((unmoved Γ X _ _ _ _ h q).2.1 S) fun s'' L'' H'' S'' q' m' => k _ _ H'' S'' (q.then q') ?_))
    exact List.forall_mem_cons.2 ⟨m.quiet q', m'⟩

/-- What Reveal leaves: the block `v` shows each content to which the step has bound its signer. -/
def Revealed (X : Ctx Γ) (j : Place Γ) (tr : Dig) (b : Serial) (msg : Bytes) (s : Mir Γ) (v : Block Γ) (s' : Mir Γ) (L' : Rec Γ) : Prop :=
  Adds none s s' ∨ ∃ ct, Adds (some (ct, j, msg)) s s' ∧ v.content = some ct ∧
    ∃ mu cm d, L'.Gave (.content tr b mu cm d) ct ∧ L'.Digests X.p.key msg mu
theorem tri_reveal (H : X.Held h s L) (S : Shut X.C s) {x tr b mu cm} (dg : L.Digests X.p.key msg mu) (σ v) :
    X.Tri (X.mirrored Y j y u msg (reveal Y j x tr b mu cm σ v)) s L fun a => Revealed X j tr b msg s a.2 := by
  rcases σ with sum | d <;> cases v <;> try exact .pure (.inl (.same rfl rfl))
  · rw [Pingo.reveal]
    split_ifs with ok
    swap; · exact .pure (.inl (.same rfl rfl))
    refine tri_pub (.dig _) H S fun s₁ L₁ H₁ S₁ q₁ _ => tri_pub (.dig _) H₁ S₁ fun s₂ L₂ _ _ q₂ k => ?_
    rw [X.mirrored_bind]
    refine .seq ((Adding.mirrored Y j X y u msg (suits_act (by exact rfl))).tri inferInstance) fun _ s₃ L₃ ⟨a, r⟩ => .pure (.inr
      ⟨_, (Adds.quiet (q₁.then q₂)).trans a, rfl, _, _, _, Rec.Gave.mono (k _ List.mem_cons_self).2 r, dg.mono ((q₁.then q₂).record.trans r)⟩)
  · rw [Pingo.reveal]
    refine tri_pub (.dig _) H S fun s₁ L₁ _ _ q k => ?_
    rw [X.mirrored_bind]
    refine .seq ((Adding.mirrored Y j X y u msg (only_every fun _ => only_ite (only_map (suits_act (by exact rfl))) (only_pure _))).tri inferInstance)
      fun _ s₃ L₃ ⟨a, r⟩ => .pure (.inr ⟨_, (Adds.quiet q).trans a, rfl, _, _, _, Rec.Gave.mono (k _ List.mem_cons_self).2 r,
        dg.mono (q.record.trans r)⟩)

/-- What a move adds to the ledger is a binding on the desks after it, with its inputs in the record. -/
def Moved (X : Ctx Γ) (x : Move (scheme Γ)) (s : Mir Γ) (a : x.Reply) (s' : Mir Γ) (L' : Rec Γ) : Prop :=
  Adds none s s' ∨ ∃ (z : Content Γ) (j : Place Γ), Adds (some (z.ct, j, format z.msg)) s s' ∧
    (z.L.S j, z) ∈ bindings (scheme Γ) id s'.book.desk x a ∧
    ∃ tr mu cm d, L'.Gave (.content tr z.b mu cm d) z.ct ∧ L'.Digests X.p.key (format z.msg) mu
theorem tri_stepping {i n x code} {Q : Option (Said Γ) → Mir Γ → Rec Γ → Prop} (e : (s.book.desk i).step X.p i n x = .inr (Y, j, code))
    (k : X.Tri (X.mirrored Y j x.getRight? (((s.book.desk i).pool n).elim .ended (·.stage)) (msgOf (s.book.desk i) x) code) s (noted L x)
      fun a t => Q a.1 ((t.readied a.2).stepped i n x ((s.book.desk i).after n Y j a.2))) :
    X.Tri (M.stepping X.C X.p X.part i n x) s L Q := fun r hr => by
  rw [Ctx.run_stepping e, PMF.mem_support_map_iff] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  refine (k v hv).imp_left fun k => ?_
  generalize v.1.1.2 = w; cases w <;> exact k
theorem Adds.stepped {o} {t : Mir Γ} (a : Adds o s t) (u i n x d) : Adds o s ((t.readied u).stepped i n x d) :=
  a.trans (.same (by cases u <;> rfl) (by cases u <;> rfl))

theorem moved {c} (F : X.Fine c s L) (x : Move (scheme Γ)) : X.Tri (M.move X.C X.p X.part x) s L (Moved X x s) := by
  have plain {β} {m : M Γ β} {L} (a : Adding none m) : X.Tri m s L fun _ t _ => Adds none s t := fun r hr => .inr (a.adds _ _ _ r hr)
  cases x with
  | oracle z => exact (plain (.oracle ..)).mono fun _ _ _ => .inl
  | corrupt i => exact .pure (.inl (.same rfl rfl))
  | ideal who x => exact (plain (.cond (.fmap (.resource ..)) (.pure _))).mono fun _ _ _ => .inl
  | step i n x =>
    rw [M.move]
    refine .book_seq ?_
    split_ifs
    swap; · exact .pure (.inl (.same rfl rfl))
    refine .map ?_
    rcases e : (s.book.desk i).step X.p i n x with d | ⟨Y, j, code⟩
    · rw [M.stepping]
      refine .book_seq ?_
      simp only [e]
      exact .sure rfl (.inl (.same rfl rfl))
    refine tri_stepping e ?_
    have calm (k : Only (Suits none j (msgOf (s.book.desk i) x)) code) : X.Tri (X.mirrored Y j x.getRight?
        (((s.book.desk i).pool n).elim .ended (·.stage)) (msgOf (s.book.desk i) x) code) s (noted L x) fun a t =>
          Moved X (.step i n x) s (some (a.1, [])) ((t.readied a.2).stepped i n x ((s.book.desk i).after n Y j a.2)) :=
      (plain (.mirrored Y j X _ _ _ k)).mono fun _ _ _ a => .inl (a.stepped ..)
    rcases x with (_ | _ | _ | _ | _ | Y') | y <;> simp only [Desk.step, reduceCtorEq] at e
    · split at e <;> cases e
      exact calm (only_map (suits_act trivial))
    rcases q : (s.book.desk i).pool n with _ | ⟨Y', j', u⟩ <;> rw [q] at e
    · cases e
    obtain ⟨rfl, rfl, rfl⟩ : Y = Y' ∧ j = j' ∧ code = u.step X.p.key (s.book.desk i).approved Y' j' y := by cases e; exact ⟨rfl, rfl, rfl⟩
    by_cases rv : ∀ k b cm σ, y ≠ .reveal k b cm σ
    · exact q ▸ calm (suits_stage rv ..)
    push Not at rv
    obtain ⟨k, b, cm, σ, rfl⟩ := rv
    simp only [Stage.step, In.block] at calm ⊢
    rw [q] at calm
    cases u <;> try exact calm (only_pure _)
    rename_i x m tr
    dsimp only at calm ⊢
    split_ifs at calm ⊢ with hb
    swap; · exact calm (only_pure _)
    simp only [blocking, msgOf] at calm ⊢
    rcases ap : (s.book.desk i).approved k with _ | r <;> simp only [ap, Option.elim] at calm ⊢
    · exact calm (only_pure _)
    split_ifs at calm ⊢ with hr
    swap; · exact calm (only_pure _)
    obtain ⟨h, N, D⟩ := (F.note (List.ofFn cm)).rest
    obtain rfl : Y.S j = i := (D.pool _ _ _ q).2.1
    have t : Trace (hashOn X.g) (digest call X.p.key.pk (format r.2)) _ _ := (Trace.call _).bind ((Trace.call _).bind (.pure _))
    rw [← bind_pure_comp, X.mirrored_bind]
    refine .seq (tri_pub (.fips t) ⟨F.fine, (F.note _).tabs, N⟩ F.shut fun s₁ L₁ H₁ S₁ q₁ k₁ => (tri_reveal H₁ S₁
      ⟨_, _, k₁ (.other (.fips _)) (by simp), k₁ (.other (.fips _)) (by simp), rfl⟩ σ _).mono
        (Q' := fun a => Revealed X j tr b (format r.2) s a.2) fun _ _ _ k => k.imp (Adds.quiet q₁).trans
          fun ⟨ct, a, k⟩ => ⟨ct, (Adds.quiet q₁).trans a, k⟩) fun a t L' k' => .pure ?_
    refine k'.imp (·.stepped ..) fun ⟨ct, ad, v, mu, cm', d, gc, dg⟩ =>
      ⟨⟨Y, x.pid, b, ct, r.2⟩, j, ad.stepped .., ⟨rfl, k, cm, σ, j, { x with block := update x.block b a.2 }, m, tr, rfl, ?_, ?_, rfl, hb, ?_⟩,
        tr, mu, cm', d, gc, dg⟩
    · simp [Mir.stepped, Desk.after, ap, ← hr]
    · simp [Mir.stepped, Desk.after]
    · simpa using v
end Pingo.Game.Contents
