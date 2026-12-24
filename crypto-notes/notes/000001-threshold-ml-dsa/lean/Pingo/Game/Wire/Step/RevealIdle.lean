import Pingo.Game.Wire.Step.RevealEnter
import Pingo.Game.Wire.Step.RevealExpose
import Pingo.Game.Wire.Tables

/-! # Pingo: an idle signer sends its gates -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s : Mir Γ} {L : Rec Γ} {J : Job Γ}

/-- The cover of a gate between honest signers is drawn at most once. -/
theorem gate_covering {ct pid b Y j i} (H : X.Held h s L) (hp : s.ledger.place ct = some (pid, b, Y)) (hj : Y.S j ∉ X.C)
    (hi : Y.S i ∉ X.C) (idle : ¬ Γ.Active b j) (keeper : i ∈ Γ.keepers b) :
    X.Tri (M.covering Y ct j i) s L fun u s' L' => L <:+ L' ∧ Tabs X.g X.C X.p.key s' L' ∧ s'.truth.cover ct j i = some u ∧
      ∃ cv, s' = { s with truth := { s.truth with cover := cv } } ∧
        ∀ c a b, cv c a b = s.truth.cover c a b ∨ s.truth.cover c a b = none ∧ (c, a, b) = (ct, j, i) := by
  unfold M.covering
  refine .get_seq ?_
  rcases e : s.truth.cover ct j i with _ | u
  · simp only [e, Option.elim]
    refine .bind (.mint H.fine (.alter_seq (.pure ⟨List.suffix_cons _ _, H.tabs.on_cover hp hj hi idle keeper e rfl, if_pos rfl, _, rfl,
      fun c a b => ?_⟩))) fun _ => .seq (.alter fun _ => ⟨rfl, rfl, id⟩) fun _ => .pure _
    by_cases q : (c, a, b) = (ct, j, i)
    · cases q; exact .inr ⟨e, rfl⟩
    · exact .inl (if_neg q)
  · simp only [e, Option.elim]
    exact .pure ⟨List.suffix_rfl, H.tabs, e, _, rfl, fun _ _ _ => .inl rfl⟩

/-- The gate toward an honest keeper is sent, its cover is shown, and the state of the keeper opens if it can. -/
theorem Job.send (hc : Calls) (hu : Unmoved) (K : J.Known X h s L) (H : X.Held h s L) (S : Shut X.C s) (idle : ¬ Γ.Active J.b J.j)
    (B : Bound s J.Y J.j J.pid J.b J.ct) {p : Place Γ} (keeper : p ∈ Γ.keepers J.b) (hp : J.Y.S p ∉ X.C)
    (new : ¬ s.ledger.Has (.gate J.ct J.j p)) :
    X.Tri (do
      let (g, u) ← M.inner X.C X.p.key X.part (.gate J.ct J.j p)
      M.program (.cover J.ct (J.Y.S J.j) (J.Y.S p) g) u
      M.change fun s => { s with gated := fun c l l' => s.gated c l l' ∨ (c, l, l') = (J.ct, J.j, p) }
      M.expose X.C X.p.key X.part J.Y J.pid J.ct J.b J.msg p; pure g) s L fun v s' L' =>
      v = s.truth.tapes {J.Y.S J.j, J.Y.S p} (.gate J.ct (J.Y.S J.j) (J.Y.S p)) ∧ X.Held h s' L' ∧ Shut X.C s' ∧
        Change X.C (fun t => t = .call (.gate J.ct J.j p) ∨ J.opens p t) s L h s' L' h := by
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.gate J.ct J.j p) := ⟨new, B.2, _, B.1, idle, keeper, hp⟩
  refine .bind (.inner ok ?_)
  simp only [M.truth, B.1, Option.elim]
  refine .get_seq (.map ((gate_covering H B.1 (K.honest H) hp idle keeper).mono ?_))
  rintro u s' L' ⟨r, T, e, cv, rfl, k⟩
  have alt : Alters s.ledger (.gate J.ct J.j p) s.truth { s.truth with cover := cv } :=
    ⟨rfl, rfl, fun _ _ _ _ => .inl rfl, nofun, fun _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl,
      fun c a b => (k c a b).imp_right fun q => ⟨q.1, .inl (by cases q.2; rfl)⟩, fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ => .inl⟩
  have c₁ : Change X.C (· = .call (.gate J.ct J.j p)) s L h _ L' h :=
    .push (s.truth.tapes {J.Y.S J.j, J.Y.S p} (.gate J.ct (J.Y.S J.j) (J.Y.S p)), u) H.lawful ok alt (.inr rfl) r
  obtain ⟨y, hy, m⟩ := T.cover _ _ _ _ e
  cases B.1.symm.trans hy
  have c : Change X.C (· = .call (.gate J.ct J.j p)) s L h _ L' h := c₁.trans (.book (B := { s.book with
      table := update s.book.table (.other (.cover J.ct (J.Y.S J.j) (J.Y.S p)
        (s.truth.tapes {J.Y.S J.j, J.Y.S p} (.gate J.ct (J.Y.S J.j) (J.Y.S p))))) (some u)
      gated := fun c l l' => s.book.gated c l l' ∨ (c, l, l') = (J.ct, J.j, p) }) c₁.lawful
    (table := fun z a q => by
      by_cases w : z = .other (.cover J.ct (J.Y.S J.j) (J.Y.S p)
        (s.truth.tapes {J.Y.S J.j, J.Y.S p} (.gate J.ct (J.Y.S J.j) (J.Y.S p))))
      · subst w; simp only [update_self]; rw [T.mints _ _ m, T.mints _ _ (T.table _ _ q)]
      · simpa only [update_of_ne w] using q)
    (gated := fun c l l' => ⟨.inl, Or.imp_right fun q => by cases q; rfl⟩))
  have N := H.names.frame c
    (about := by
      rintro x ⟨⟩ - y hy
      simp only [Ledger.about, (B.frame c).1, Option.map_some, Option.mem_def, Option.some.injEq] at hy
      exact hy ▸ K.owner)
    (gated := by rintro ct j i ⟨⟩; simp)
  refine .change_seq (.change_seq (.seq (Job.expose hc hu (K.frame c ?_) ⟨H.fine, T.on_gate B.1 e rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, N⟩
    (B.frame c).1 fun ct j ne a b => ?_) fun _ s' L' ⟨a, b, c'⟩ => .pure
      ⟨rfl, a, b, (c.mono fun _ => .inl).trans (c'.mono fun _ => .inr)⟩))
  · rintro _ rfl; exact .inr (.inl ⟨p, rfl⟩)
  · exact S ct j a fun y hy kp l hl il =>
      (b y (c.legal.place_later c.suffix hy) kp l hl il).resolve_right fun q => ne (by cases q; rfl)

/-- One call of the vault for a gate. -/
theorem Job.gate (hc : Calls) (hu : Unmoved) (K : J.Known X h s L) (H : X.Held h s L) (S : Shut X.C s) (idle : ¬ Γ.Active J.b J.j)
    {a : Slot Γ} (keeps : Keeps a) (new : ¬ s.ledger.Has (.gate J.ct J.j (Γ.seat J.j J.b a))) {n σ} {x : Pool Γ} {m}
    (hx : x.pid = J.pid) :
    X.Tri (M.vault X.C X.p.key X.part J.Y J.j (some (.reveal n J.b J.cm σ)) (.ready x m J.tr) J.msg
      (.gate J.ct (J.Y.S (Γ.seat J.j J.b a)))) s L fun v s' L' =>
      s.truth.tapes {J.Y.S J.j, J.Y.S (Γ.seat J.j J.b a)} (.gate J.ct (J.Y.S J.j) (J.Y.S (Γ.seat J.j J.b a))) = v ∧
        X.Held h s' L' ∧ Shut X.C s' ∧ Bound s' J.Y J.j J.pid J.b J.ct ∧
        Change X.C (fun t => J.enters t ∨ t = .call (.gate J.ct J.j (Γ.seat J.j J.b a)) ∨ J.opens (Γ.seat J.j J.b a) t) s L h s' L' h := by
  simp only [M.vault, hx]
  refine .seq (Job.enter K H S) (fun _ s₁ L₁ ⟨H₁, S₁, c₁, B₁⟩ => ?_) fun _ => by
    split
    · exact .seq (.inner ..) fun _ => .seq (.program ..) fun _ => .seq (.change _) fun _ => .seq (.expose ..) fun _ => .pure _
    · exact .inner ..
  split
  · next e =>
    have q : e.2.choose = Γ.seat J.j J.b a := J.Y.S.injective e.2.choose_spec
    rw [q]
    refine (Job.send hc hu (K.frame c₁ fun _ => .inl) H₁ S₁ idle B₁ ((seat_mem_keepers X.row).2 keeps) e.1
      fun o => new (c₁.old o (by simp))).mono fun v s' L' ⟨e, H', S', c⟩ => ?_
    exact ⟨by rw [e, c₁.tapes], H', S', B₁.frame c, (c₁.mono fun _ => .inl).trans (c.mono fun _ => .inr)⟩
  · next e =>
    have bad : J.Y.S (Γ.seat J.j J.b a) ∈ X.C := by_contra fun q => e ⟨q, _, rfl⟩
    have ok : s₁.ledger.Allows X.C s₁.truth.tapes s₁.truth.pick (.read {J.Y.S J.j, J.Y.S (Γ.seat J.j J.b a)}
        (.gate J.ct (J.Y.S J.j) (J.Y.S (Γ.seat J.j J.b a)))) := fun d => disjoint_left.1 d (by simp) bad
    refine .inner_sure ok trivial rfl ?_
    have q := Quiet.tried (C := X.C) (s := s₁) (L := L₁) (x := .read {J.Y.S J.j, J.Y.S (Γ.seat J.j J.b a)}
      (.gate J.ct (J.Y.S J.j) (J.Y.S (Γ.seat J.j J.b a))))
      (s₁.truth.tapes {J.Y.S J.j, J.Y.S (Γ.seat J.j J.b a)} (.gate J.ct (J.Y.S J.j) (J.Y.S (Γ.seat J.j J.b a)))) trivial (by rintro _ _ ⟨⟩; exact ok) s₁.truth.bad
    obtain ⟨u₁, u₂, -⟩ := hu Γ X _ _ _ _ h q
    exact ⟨by rw [c₁.tapes], ⟨H₁.fine, H₁.tabs.on_unread (by exact trivial) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, u₁ H₁.names⟩, u₂ S₁,
      B₁.frame (.quiet (V := J.all) (h := h) q H₁.lawful), (c₁.mono fun _ => .inl).trans (.quiet q H₁.lawful)⟩

theorem Job.gates (hc : Calls) (hu : Unmoved) (K : J.Known X h s L) (H : X.Held h s L) (S : Shut X.C s) (idle : ¬ Γ.Active J.b J.j)
    (free : Unbound s J.Y J.j J.pid J.b) {n σ} {x : Pool Γ} {m} (hx : x.pid = J.pid) {v : Vault Γ} {w : Ideal Γ}
    (tapes : w.tapes = s.truth.tapes) :
    X.Runs J.Y J.j (some (.reveal n J.b J.cm σ)) (.ready x m J.tr) J.msg
      (every fun a => if Keeps a then some <$> act (.gate J.ct (J.Y.S (Γ.seat J.j J.b a))) else pure none) v w s L
      fun _ v' w' s' L' => v' = v ∧ w' = w ∧ X.Held h s' L' ∧ Shut X.C s' ∧ Change X.C J.all s L h s' L' h ∧
        Bound s' J.Y J.j J.pid J.b J.ct := by
  refine .unbroken fun whole => .every (a := fun _ => none) (fun D _ v' w' s' L' => v' = v ∧ w' = w ∧ X.Held h s' L' ∧ Shut X.C s' ∧
    Change X.C J.all s L h s' L' h ∧ (∀ a ∉ D, ¬ s'.ledger.Has (.gate J.ct J.j (Γ.seat J.j J.b a))) ∧
      ((∃ a ∈ D, Keeps a) → Bound s' J.Y J.j J.pid J.b J.ct))
    ⟨rfl, rfl, H, S, .grow H.lawful List.suffix_rfl, fun a _ o => ?_, by simp⟩ ?_ ?_
  · obtain ⟨b, y, e, -⟩ := H.legal.backed o
    exact free _ (K.place H whole e ▸ e) b
  · rintro D a r v' w' s' L' ha ⟨rfl, rfl, H', S', c, new, B⟩
    split
    · next keeps =>
      refine .map (.act_sure (a := w'.tapes {J.Y.S J.j, J.Y.S (Γ.seat J.j J.b a)} (.gate J.ct (J.Y.S J.j) (J.Y.S (Γ.seat J.j J.b a))))
        (v' := v') (w' := w') ?_ ((Job.gate hc hu (K.frame c fun _ => id) H' S' idle keeps (new a ha) hx).mono
          fun g s'' L'' ⟨e, H'', S'', B', c'⟩ => ⟨by rw [← e, c.tapes, tapes], rfl, rfl, H'', S'', c.trans (c'.mono ?_),
            fun a' ha' o => new a' (fun q => ha' (.inr q)) (c'.old o ?_), fun _ => B'⟩))
      · refine (X.real_map ..).trans ((congrArg (PMF.map _) (X.real_ask ..)).trans ((PMF.pure_map ..).trans ?_))
        simp only [Ideal.answer]
        rw [if_pos ⟨_, rfl, by simp⟩]
      · rintro t (q | q | q)
        exacts [.inl q, .inr (.inl ⟨_, q⟩), .inr (.inr (.inr ⟨_, q⟩))]
      · have : a' ≠ a := fun q => ha' (.inl q)
        simpa [seat_inj X.row] using this
    · next other =>
      exact .pure ⟨rfl, rfl, H', S', c, fun a' ha' => new a' fun q => ha' (.inr q),
        fun ⟨a', m, k⟩ => B ⟨a', m.resolve_left fun q => other (q ▸ k), k⟩⟩
  · rintro r v' w' s' L' ⟨e, e', H', S', c, -, B⟩
    exact ⟨e, e', H', S', c, B ⟨⟨0, active_pos X.row⟩, trivial, Nat.zero_le _⟩⟩
end Pingo.Game
