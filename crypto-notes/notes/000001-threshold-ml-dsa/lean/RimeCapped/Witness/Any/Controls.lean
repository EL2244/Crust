import RimeCapped.Witness.Any.Gather
import RimeCapped.Witness.Any.Samplers
/-! # Runs without masks, without the view in their labels, and without (C9) -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {α : Type} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G} {W W' : World G} {msg : Bytes}

theorem held_holder {s s' : State G} {S : Signers G} {first n} (h : S.at n ∉ G.C.1) : held s s' S first n = s.sessions[number S first n]? := by
  rw [held, if_neg h]
theorem Answered.clear' {B : Begun O P} {j rd} (A : Answered key B msg j rd W W') {n} (h : P.S.at n ∉ G.C.1) :
    W'.1.sessions[P.number n]?.bind (Wit.clear key j) = some (plain key (P.S.at n) P.S (rd n).1) := held_holder h ▸ A.clear n
/-- What the caller gets at the start. -/
abbrev View.input (v : View G α) : Input G := (v.a, v.key.shown, v.checks)
/-- One session from the first state, if nothing can fail. -/
theorem one_session {k} (St : Steady D k) (hk : 1 ≤ k) (F : O.Fits) {gid j S l v} (e : Ends O (answer D) (sessions D gid j ((S, msg) :: l)) v) :
    let P := v.plan gid S 0
    ∃ (B : Begun O P) (W' : World G) (rd out : _), Flagged v.key B msg P.fresh W' ∧ Answered v.key B msg j rd P.fresh W' ∧
      v.out = some (fun n => B.response v.key (muOf O P msg) j n (rd n)) :: out ∧
      Can O.rel ((turns D v.input P.t gid j l (0 + #S.honest)).serve (answer D v.a v.key) W'.1) (out, v.state) := by
  obtain ⟨o, W', c, out, c', e⟩ := can_turns (x := v.input) e.sessions
  obtain ⟨B, fl, _, ⟨⟩, rd, A, rfl⟩ := gather_steady St F (start_fresh rfl rfl) (fun n => books_fresh n ▸ St.empty hk) rfl c
  exact ⟨B, W', rd, out, fl, A, e, c'⟩

theorem unmasked : Unmasked := fun G D gid msg j S St _ => by
  have ends (O : Ora D) (F : O.Fits) v (e : Ends O (without D .masks) (sessions D gid j [(S, msg)]) v) :
      ∃ (B : Begun (O.wire .masks) (v.plan gid S 0)) (W' : World G) (rd : _), Answered v.key B msg j rd (v.plan gid S 0).fresh W' ∧ W'.1 = v.state ∧
        v.out = [some fun n => plain v.key (S.at n) S (rd n).1] := by
    obtain ⟨B, W', rd, out, -, A, e, c⟩ := one_session St le_rfl (F.wire _) e.wire
    obtain ⟨rfl, e'⟩ := Prod.mk.inj (can_turns_nil (x := v.input) c)
    refine ⟨B, W', rd, A, e'.symm, e.trans ?_⟩
    exact congrArg (fun z => [some z]) (funext fun n => (congrArg (_ + ·) (masks_zero (O := O.wire .masks) rfl n _)).trans (add_zero _))
  refine ⟨odds_one fun O F v e b c => ?_, fun η γ1 γ2 γ β Sh => odds_one fun O F v e b c => ?_⟩ <;> obtain ⟨B, W', rd, A, s, o⟩ := ends O F v e <;>
    refine can_pure.1 c ▸ ⟨_, o, fun n => ?_⟩
  · intro h
    have := A.clear' h
    rwa [s] at this
  obtain ⟨x, I, r, -, rfl, -⟩ := A.lives St.room.2.1
  refine (size_centre_cast _).trans ((size_add_le _ _).trans (add_le_add (Sh.draws _ _ _ (B.hY n j)).1 ?_))
  simp only [Begun.set, Ora.ch]
  exact size_scale_challenge_int _ (size_answering (fun U => Sh.piece _ (mem_key e.1 U)) (S.at n) S)

/-- The books of a signer after a session in which all responded have room for the sessions that are left. -/
theorem room_after {b : Books G.ρ} {k ℓ I c} (L : G.ρ.Ledgered) (h : b.Holds (G.ρ.ns + k)) (may : (afterOpen b).MayAnswer ℓ) (p : Peak G.ρ.P c) :
    ((afterOpen b).answered ℓ I c).Holds k := ((h.open L).drawn _).answer L may.2 I p
/-- Two sessions of one signer set, if nothing can fail. -/
theorem two_sessions (St : Steady D 2) (F : O.Fits) {gid j S msg' v} (e : Ends O (answer D) (sessions D gid j [(S, msg), (S, msg')]) v) :
    let P := v.plan gid S 0; let P' := v.plan gid S #S.honest
    ∃ (B : Begun O P) (B' : Begun O P') (rd rd' : Fin G.ρ.T → Ready G.ρ × Bytes), v.out = [some fun n => B.response v.key (muOf O P msg) j n (rd n),
      some fun n => B'.response v.key (muOf O P' msg') j n (rd' n)] ∧ ∀ n, S.at n ∉ G.C.1 →
        v.clear S 0 n j = some (plain v.key (S.at n) S (rd n).1) ∧ v.clear S #S.honest n j = some (plain v.key (S.at n) S (rd' n).1) := by
  intro P P'
  obtain ⟨B, W, rd, out, fl, A, e₁, c⟩ := one_session St one_le_two F e
  rw [zero_add] at c
  obtain ⟨o, W', c₁, out', c₂, e₂⟩ := can_turns (x := v.input) c
  obtain ⟨rfl, e₃⟩ := Prod.mk.inj (can_turns_nil (x := v.input) c₂)
  have S' : Start v.key P' (W.1, keyed P.t gid) := ⟨rfl, fl.frame.key, fl.frame.gid, fl.length.trans (zero_add _), rfl⟩
  obtain ⟨L, hT, -, -, -, hK, hQ, hH⟩ := St.room
  obtain ⟨x, I, r, -, rfl, -⟩ := A.lives hT
  obtain ⟨B', fl', _, ⟨⟩, rd', A', rfl⟩ := gather_steady St F S' (fun n => by
    rw [S'.books]
    split_ifs with h
    · exact St.empty one_le_two
    have b := (A.has n).books
    have may := A.may n
    rw [World.side, if_neg (show P.S.at n ∉ _ from h), books_fresh] at b
    rw [books_fresh] at may
    rw [show W.1.books (P'.S.at n) = _ from b]
    exact ⟨⟨by simp only [Books.empty, Books.answered, afterOpen, Books.drawn, Books.opened]; omega,
      room_after L (by rwa [← two_mul]) may (by simp only [Begun.set, Ora.ch]; exact (St.tests.2.1 I _).2)⟩,
      by simp only [Books.empty, Books.answered, afterOpen, Books.drawn, Books.opened]; omega⟩) rfl c₁
  refine ⟨B, B', _, rd', e₁.trans (congrArg _ e₂), fun n h => ⟨?_, ?_⟩⟩
  · have old : v.state.sessions[number S 0 n]? = W.1.sessions[number S 0 n]? :=
      (congrArg (·.sessions[number S 0 n]?) e₃).trans (fl'.frame.old _ ((number_lt h).trans_eq (zero_add _)))
    exact (congrArg (·.bind (clear v.key j)) old).trans (A.clear' h)
  · exact (congrArg (·.sessions[number S #S.honest n]?.bind (clear v.key j)) e₃).trans (A'.clear' h)
theorem cancels : Cancels := fun G D gid msg msg' j S St _ => odds_one fun O F v e b c => by
  obtain ⟨B, B', rd, rd', o, k⟩ := two_sessions St (F.wire _) e.wire
  exact can_pure.1 c ▸ ⟨_, _, o, fun n h => ⟨_, (k n h).1, _, (k n h).2, add_sub_add_right_eq_sub _ _ _⟩⟩

/-- Reveal and Sign, if nothing can fail and the tags pass. -/
theorem signed_steady {k} (St : Steady D k) (hk : 1 ≤ k) (F : O.Fits) (h : P.shown = key.shown) (z : P.first = 0) {mute skip o}
    (tagged : ∀ B : Begun O P, ∀ n, P.S.at n ∉ skip → B.Tagged (muOf O P msg) mute n)
    (c : Crewed O key P (do signs D P skip (← reveals D P msg mute) : OptionT (Crew D) _).run P.fresh o W') :
    ∃ B : Begun O P, W'.1.sessions.length = #P.S.honest ∧ W'.1.key = some P.t ∧ msg ∈ W'.1.approved ∧
      (∀ n, W'.Has P n (B.signed key (muOf O P msg) mute skip .empty n).u (afterOpen .empty)) ∧
      ∀ f, f ∈ W'.1.flags ↔ ∃ n, (P.S.at n ∉ G.C.1 ∧ P.S.at n ∉ skip) ∧
        f ∈ flagsOf (P.S.at n) (B.revealed 0 (muOf O P msg) mute n) (B.ready (muOf O P msg) mute n key) := by
  have S := start_fresh h z
  have stop {T} (st : Stopped O P P.fresh T) : False := by
    rcases st.why with ⟨n, tk, h⟩ | ⟨⟨n, h⟩, -⟩
    exacts [St.commit F _ _ _ _ h, h (books_fresh n ▸ (St.empty hk).1)]
  rcases c.obind with ⟨c₁, rfl⟩ | ⟨r, T, c₁, c⟩ <;> rcases reveals_ends S c₁ with ⟨e, st⟩ | ⟨B, e, sh⟩ <;> cases e
  · exact (stop st).elim
  obtain ⟨v, c₂, rfl⟩ := c.olift
  obtain ⟨rfl, M⟩ := signs_ends h sh.has (tagged B) c₂
  simp only [books_fresh] at M
  have Fr := sh.frame.trans M.frame
  refine ⟨B, M.length.trans (sh.length.trans (by rw [z, zero_add])), Fr.key, (Fr.approved _).2 (.inr (.inl ⟨rfl, honest_nonempty St.room.2.1 _⟩)),
    fun n => ?_, fun f => (Fr.flags f).trans ?_⟩
  · have := M.has n
    unfold Begun.signed at this ⊢
    split_ifs at this ⊢ <;> exact this
  · simp only [List.not_mem_nil, false_or]
    refine exists_congr fun n => ?_
    unfold Begun.signed
    split_ifs with k
    · simp [k]
    · simp only [k, not_false_eq_true, and_true]; rfl
theorem untagged : Untagged := fun G D gid S msg n St _ hn => odds_one fun O F v e b c => by
  obtain ⟨B, len, -, -, has, fl⟩ := signed_steady St le_rfl (F.wire _) rfl rfl (fun B n _ => B.tagged_zero rfl _ _ n) e.wire.run.2
  refine can_pure.1 c ▸ ⟨fun i hi j => ?_, len, B.revealed 0 (muOf (O.wire .tags) (v.plan gid S 0) msg) {S.at n} n, ?_, fun j => ?_⟩
  · obtain ⟨ne, hi⟩ := mem_erase.1 hi
    obtain ⟨m, rfl, hm⟩ := exists_at_honest hi
    obtain ⟨x, I, r, -, k⟩ := B.steady St j
    exact ⟨_, _, (fl _).2 ⟨m, ⟨hm, notMem_singleton.2 ne⟩, mem_flagsOf.2 ⟨j, _, k _ _ _ _ (notMem_singleton.2 ne), rfl⟩⟩⟩
  · have := (has n).held
    rw [held_holder (S := (v.plan gid S 0).S) hn, Begun.signed, if_pos (by exact mem_singleton_self _)] at this
    exact this
  · exact congrFun (if_pos (mem_singleton_self _)) j
end RimeCapped.Any.Wit
