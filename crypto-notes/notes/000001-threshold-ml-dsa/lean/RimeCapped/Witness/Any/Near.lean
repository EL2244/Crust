import RimeCapped.Witness.Any.NearClaims
import RimeCapped.Witness.Any.Guard
import RimeCapped.Witness.Any.Apart
import RimeCapped.Witness.Any.ZeroRun
import RimeCapped.Witness.Any.RowsLive
import RimeCapped.Witness.Near
/-! # The controls for any samplers and tests, and their runs at the rows -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Real Common Row RimeCapped.Wit
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall
variable {G : Sharing} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G} {W W' : World G} {msg : Bytes}

theorem outside : Outside := fun _ D _ _ St near => not_accepts D.coins St.tests.1 near.accept

/-- Reveal and Sign, if each Commit passes, the books have room and the tags pass. -/
theorem signed_open (commits : ∀ i tk, O.commit i P.a.2 P.gid tk ≠ none) (hT : 1 ≤ G.ρ.T) (room : Room (Books.empty : Books G.ρ)) (h : P.shown = key.shown)
    (z : P.first = 0) {mute skip o} (tagged : ∀ B : Begun O P, ∀ n, P.S.at n ∉ skip → B.Tagged (muOf O P msg) mute n)
    (c : Crewed O key P (do signs D P skip (← reveals D P msg mute) : OptionT (Crew D) _).run P.fresh o W') :
    ∃ B : Begun O P, (∃ x ∈ o, ∀ n, P.S.at n ∉ skip → x n ≠ none) ∧ W'.1.key = some P.t ∧ msg ∈ W'.1.approved ∧
      (∀ n, W'.Has P n (B.signed key (muOf O P msg) mute skip .empty n).u (afterOpen .empty)) ∧
      ∀ f, f ∈ W'.1.flags ↔ ∃ n, (P.S.at n ∉ G.C.1 ∧ P.S.at n ∉ skip) ∧
        f ∈ flagsOf (P.S.at n) (B.revealed 0 (muOf O P msg) mute n) (B.ready (muOf O P msg) mute n key) := by
  have S := start_fresh h z
  have stop {T} (st : Stopped O P P.fresh T) : False := by
    rcases st.why with ⟨n, tk, h⟩ | ⟨⟨n, h⟩, -⟩
    exacts [commits _ _ h, h (books_fresh n ▸ room)]
  rcases c.obind with ⟨c₁, rfl⟩ | ⟨r, T, c₁, c⟩ <;> rcases reveals_ends S c₁ with ⟨e, st⟩ | ⟨B, e, sh⟩ <;> cases e
  · exact (stop st).elim
  obtain ⟨v, c₂, rfl⟩ := c.olift
  obtain ⟨rfl, M⟩ := signs_ends h sh.has (tagged B) c₂
  simp only [books_fresh] at M
  have Fr := sh.frame.trans M.frame
  refine ⟨B, ⟨_, rfl, fun n k => by simp [k]⟩, Fr.key, (Fr.approved _).2 (.inr (.inl ⟨rfl, honest_nonempty hT _⟩)), fun n => ?_, fun f => (Fr.flags f).trans ?_⟩
  · have := M.has n
    unfold Begun.signed at this ⊢
    split_ifs at this ⊢ <;> exact this
  · simp only [List.not_mem_nil, false_or]
    refine exists_congr fun n => ?_
    unfold Begun.signed
    split_ifs with k
    · simp [k]
    · simp only [k, not_false_eq_true, and_true]; rfl
theorem Opens.commit (p : Opens D) (F : O.Fits) (i A gid tk) : O.commit i A gid tk ≠ none := commit_ne F p.pads (fun _ _ => p.nonce ..) i gid tk
theorem Opens.empty (p : Opens D) : Room (Books.empty : Books G.ρ) := ⟨(zero_add _).trans_le p.room.2.1, p.room.2.2⟩
theorem approved_open (p : Opens D) (F : O.Fits) {x gid S l} {a : Rho × Mat} {s out u}
    (c : Can O.rel ((approved D x gid S msg {l} (a, key.shown, s)).serve (answer D a key) start) (out, u)) :
    out = O.blank a msg ∧ u.key = some (image a.2 (nearest (key.piece G.C)) + -image a.2 (nearest x)) ∧ msg ∈ u.approved ∧ ∀ f ∈ u.flags, f.1 ≠ l ∧ f.2.1 = S := by
  have c := can_dealt c
  simp only [Functor.discard, map_const, comp_apply, serve_seq, serve_map, can_bind, can_map] at c
  obtain ⟨_, ⟨w, c, rfl⟩, c'⟩ := c
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((reads_blank a msg).eq _ _ _ _ c')
  obtain ⟨B, -, k, ap, -, fl⟩ := signed_open (P := ⟨a, key.shown, _, gid, S, 0⟩) (W' := (w.2, w.1.2)) (fun _ _ => p.commit F _ _ _ _) p.room.1 p.empty rfl rfl
    (fun B n _ => B.tagged _ n) c
  refine ⟨e₁, e₂ ▸ k, e₂ ▸ ap, fun f m => ?_⟩
  obtain ⟨n, ⟨-, ne⟩, m⟩ := (fl f).1 (e₂ ▸ m)
  obtain ⟨j, r, -, rfl⟩ := mem_flagsOf.1 m
  exact ⟨notMem_singleton.1 ne, rfl⟩

theorem whenever : Whenever := fun G D gid msg msg' j S => by
  refine ⟨odds_zero fun O F v e c => ?_, odds_zero fun O F v e c => ?_, fun n hn => odds_zero fun O F v e c => ?_,
    fun p => ⟨fun l => odds_one fun O F v e b c => ?_, fun x l hl => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨z, o, n, h, k⟩ := of_eq_true (can_pure.1 c).symm
    obtain ⟨o', W', c₁, out, c', e₁⟩ := can_turns (x := v.input) e.wire.sessions
    obtain ⟨rfl, e₂⟩ := Prod.mk.inj (can_turns_nil (x := v.input) c')
    obtain ⟨B, rd, -, A, rfl⟩ := gathered (P := v.plan gid S 0) (start_fresh rfl rfl) c₁ (List.cons.inj (e₁.symm.trans o)).1
    refine k (((congrArg (fun s : State G => s.sessions[number S 0 n]?.bind (clear v.key j)) e₂).trans (A.clear' h)).trans (congrArg some ?_))
    exact ((congrArg (_ + ·) (masks_zero (O := O.wire .masks) rfl n _)).trans (add_zero _)).symm
  · obtain ⟨z, z', o, n, h, k⟩ := of_eq_true (can_pure.1 c).symm
    obtain ⟨o₁, W, c₁, out, c, e₁⟩ := can_turns (x := v.input) e.wire.sessions
    rw [zero_add] at c
    obtain ⟨o₂, W', c₂, out', c₃, e₂⟩ := can_turns (x := v.input) c
    obtain ⟨rfl, e₃⟩ := Prod.mk.inj (can_turns_nil (x := v.input) c₃)
    obtain ⟨k₁, k₂⟩ := List.cons.inj (e₁.symm.trans o)
    obtain ⟨B, rd, fl, A, rfl⟩ := gathered (P := v.plan gid S 0) (start_fresh rfl rfl) c₁ k₁
    obtain ⟨B', rd', fl', A', rfl⟩ := gathered (P := v.plan gid S #S.honest) (W := (W.1, keyed _ gid))
      ⟨rfl, fl.frame.key, fl.frame.gid, fl.length.trans (zero_add _), rfl⟩ c₂ (List.cons.inj (e₂.symm.trans k₂)).1
    have old : v.state.sessions[number S 0 n]? = W.1.sessions[number S 0 n]? :=
      (congrArg (·.sessions[number S 0 n]?) e₃).trans (fl'.frame.old _ ((number_lt h).trans_eq (zero_add _)))
    exact k ⟨_, (congrArg (·.bind (clear v.key j)) old).trans (A.clear' h), _,
      (congrArg (fun s : State G => s.sessions[number S #S.honest n]?.bind (clear v.key j)) e₃).trans (A'.clear' h), add_sub_add_right_eq_sub _ _ _⟩
  · obtain ⟨x, o, k⟩ := of_eq_true (can_pure.1 c).symm
    have c := e.wire.run.2
    rw [show v.out.1 = some x from o] at c
    obtain ⟨c₁, e₀⟩ | ⟨r, T, c₁, c⟩ := c.obind
    · cases e₀
    rcases reveals_ends e.wire.run.1 c₁ with ⟨e₁, -⟩ | ⟨B, e₁, sh⟩ <;> cases e₁
    obtain ⟨y, c₂, e₂⟩ := c.olift
    cases e₂
    obtain ⟨rfl, M⟩ := signs_ends rfl sh.has (fun n _ => B.tagged_zero rfl _ _ n) c₂
    simp only [books_fresh] at M
    refine k ⟨fun m ne => ?_, B.revealed 0 (muOf (O.wire .tags) (v.plan gid S 0) msg) {S.at n} n, ?_, fun j => ?_⟩
    · exact (if_neg (notMem_singleton.2 fun h => ne (at_injective S h))).trans_ne (Option.some_ne_none _)
    · have := (M.has n).held
      rw [held_holder (S := (v.plan gid S 0).S) hn, Begun.signed, if_pos (by exact mem_singleton_self _)] at this
      exact this
    · exact congrFun (if_pos (mem_singleton_self _)) j
  · obtain ⟨B, ⟨x, o, -⟩, -⟩ := signed_open (fun _ _ => p.commit (F.wire _) _ _ _ _) p.room.1 p.empty rfl rfl
      (fun B n _ => B.tagged_zero rfl _ _ n) e.wire.run.2
    exact can_pure.1 c ▸ Option.ne_none_iff_exists'.2 ⟨x, o⟩
  · rw [tied, odds_eq, Pr]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [watch, law_sample, bind_apply']
    refine le_mean _ fun a _ => ?_
    rw [law_sample, bind_apply']
    refine mean_mono _ fun key _ => ?_
    rw [law_sample, bind_apply']
    refine mean_mono _ fun s _ => ?_
    by_cases h : key.piece G.C = x ∧ key.Passes s
    · refine (ind_le_one _).trans (ge_of_eq ((ENNReal.toReal_eq_one_iff _).1 (pr_one fun O F b c => ?_)))
      obtain ⟨⟨o, u⟩, c, c'⟩ := can_bind.1 c
      obtain ⟨e₁, e₂, -, fl⟩ := approved_open p F c
      rw [h.1, add_neg_cancel] at e₂
      refine (verified_blank (v := ⟨a, key, s, o, u⟩) e₁ e₂ c').2 ⟨h.2, ?_⟩
      rintro ⟨f, m, -, all⟩
      exact (fl _ (all l ((fl f m).2 ▸ hl))).1 rfl
    · rw [ind_neg h]; exact zero_le
  · rw [tied]
    refine odds_zero fun O F v k c => ?_
    obtain ⟨e₁, e₂, ap, -⟩ := approved_open p F k.2
    rw [Verified, e₂, Option.elim] at c
    exact (of_eq_true ((is_forged O _ _ _).eq _ c).symm).2.2 (e₁ ▸ ap)

/-- On these answers, at the matrix 0 and the key 0, each Commit passes and each signer that is told so flags each attempt on the challenge c. -/
structure Lucky (O : Ora D) (c : Challenge) : Prop where
  commits : ∀ i gid tk, O.commit i 0 gid tk ≠ none
  ready : ∀ P : Plan G, P.a.2 = 0 → ∀ (B : Begun O P) j mu mute n, P.S.at n ∉ mute → ∃ r, B.ready mu mute n (Key.of 0 0) j = some r ∧ r.1.c = c
theorem Lucky.gather {c₀} (L : Lucky O c₀) (a : P.a.2 = 0) (S : Start (Key.of 0 0) P W) (ns : 1 ≤ G.ρ.ns)
    (room : ∀ n, Room (W.books P n) ∧ (W.books P n).res < G.ρ.Q) {j o} (c : Crewed O (Key.of 0 0) P (gather D P msg fun _ => some j).run W o W') :
    ∃ (B : Begun O P) (rd : _), Flagged (Key.of 0 0) B msg W W' ∧ Answered (Key.of 0 0) B msg j rd W W' ∧ (∀ n, (rd n).1.c = c₀) ∧ o.isSome := by
  rcases gather_ends S c with ⟨-, st⟩ | ⟨B, fl, k⟩
  · rcases st.why with ⟨n, tk, h⟩ | ⟨⟨n, h⟩, -⟩
    exacts [absurd (a ▸ h) (L.commits _ _ _), absurd (room n).1 h]
  obtain ⟨_, ⟨⟩, rd, A, rfl⟩ := k.resolve_left fun h => h.2 ⟨j, rfl, fun n =>
    ⟨let ⟨_, e, _⟩ := L.ready P a B j _ ∅ n (notMem_empty _); e ▸ rfl, may_open ns (room n).2 j⟩⟩
  refine ⟨B, rd, fl, A, fun n => ?_, rfl⟩
  obtain ⟨r, e, k⟩ := L.ready P a B j _ ∅ n (notMem_empty _)
  exact Option.some.inj (e.symm.trans (A.ready n)) ▸ k
theorem lucky_zero (s : D.short = pure false ∧ D.short' = pure false) {o keys I v₀ v₁ v₂} (m₀ : v₀ ∈ D.coins.support) (m₁ : v₁ ∈ D.coins.support)
    (m₂ : v₂ ∈ D.coins.support) (h₀ : D.nonce 0 v₀ = some 0) (h₁ : ∀ I, D.finer 0 0 I v₁ = some 0) (h₂ : ∀ I c, D.accept (theta (ρ := G.ρ) I c 0 0) v₂)
    (J : 0 < G.ρ.J) (sets : ∀ e, places (ρ := G.ρ) 0 0 keys e = some I) (admits : G.ρ.admits I (sampleInBall o)) (r : Rule) :
    Lucky ((zeroOra o keys v₀ v₁ v₂ : Ora D).wire r) (sampleInBall o) := by
  refine ⟨commit_ne ((zeroOra_fits s o keys m₀ m₁ m₂).wire r) s fun _ _ => congrArg Option.isSome h₀, fun P hP B j mu mute n hn => ?_⟩
  have Y n j : B.Y n j = 0 := Option.some.inj ((B.hY n j).symm.trans (hP ▸ h₀))
  have st e : B.sets j e = some I := by
    rw [Begun.sets, B.low_sum]
    simp only [Y, image_zero, index_zero, low_zero, sum_const_zero, hP]
    exact sets e
  obtain ⟨e, I', z, L⟩ := B.lives (j := j) ⟨⟨0, J⟩, by rw [st]; rfl⟩ fun n I => by rw [Y, hP]; exact congrArg Option.isSome (h₁ I)
  cases (st e).symm.trans L.2.1
  have Z n : z n = 0 := Option.some.inj ((L.2.2 n).symm.trans (by rw [Y, hP]; exact h₁ I))
  refine ⟨_, (L.ready hn).trans (if_pos ⟨admits, ?_⟩), rfl⟩
  rw [rest_zero, show B.y j z n = 0 by simp [Begun.y, Y, Z]]
  exact h₂ _ _
theorem played {c₀} {O : Ora D} (F : O.Fits) (d : O.dom = .univ) (L : ∀ r, Lucky (O.wire r) c₀) (k : (Key.of 0 0 : Key G) ∈ D.key.support) (hT : 1 ≤ G.ρ.T)
    (led : G.ρ.Ledgered) (ns : 1 ≤ G.ρ.ns) (hK : 2 * G.ρ.K ≤ G.ρ.Qa) (hQ : 2 ≤ G.ρ.Q) (hH : (Books.empty : Books G.ρ).Holds (G.ρ.ns + G.ρ.ns))
    (pk : Peak G.ρ.P c₀) (gid msg msg' j) (S : Signers G) :
    0 < odds D (without D .masks) (sessions D gid j [(S, msg)]) (fun v => pure (∃ z, v.out = [some z])) ∧
      0 < odds D (without D .labels) (sessions D gid j [(S, msg), (S, msg')]) (fun v => pure (∃ z z', v.out = [some z, some z'])) ∧
      0 < odds D (answer D) (sessions D gid j [(S, msg), (S, msg')]) (fun v => pure (∃ z z', v.out = [some z, some z'])) ∧
      ∀ l, 0 < odds D (without D .tags) (split D gid S msg l) (fun v => pure (∀ i ∈ S.honest.erase l, ∀ j, ∃ vw y, (i, S, vw, j, y) ∈ v.state.flags)) := by
  have room : Room (Books.empty : Books G.ρ) ∧ (Books.empty : Books G.ρ).res < G.ρ.Q :=
    ⟨⟨by simp only [Books.empty]; omega, hH.fewer led (by omega)⟩, by simp only [Books.empty]; omega⟩
  have two (r s out u) (e : Ends (O.wire r) (answer D) (sessions D gid j [(S, msg), (S, msg')]) ⟨(0, 0), Key.of 0 0, s, out, u⟩) :
      ∃ z z', out = [some z, some z'] := by
    obtain ⟨o, W, c₁, out', c', e₁⟩ := can_turns (x := ((0, 0), _, s)) e.sessions
    rw [zero_add] at c'
    obtain ⟨o', W', c₂, out'', c₃, e₂⟩ := can_turns (x := ((0, 0), _, s)) c'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (can_turns_nil (x := ((0, 0), _, s)) c₃)
    obtain ⟨B, rd, fl, A, ch, k⟩ := (L r).gather rfl (start_fresh rfl rfl) ns (fun n => books_fresh n ▸ room) c₁
    obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 k
    have S' : Start (Key.of 0 0) ⟨(0, 0), _, _, gid, S, #S.honest⟩ (W.1, keyed _ gid) := ⟨rfl, fl.frame.key, fl.frame.gid, fl.length.trans (zero_add _), rfl⟩
    obtain ⟨-, -, -, -, -, k⟩ := (L r).gather rfl S' ns (fun n => by
      rw [S'.books]
      split_ifs with h
      · exact room
      have b := (A.has n).books
      have may := A.may n
      rw [World.side, if_neg (by exact h), books_fresh] at b
      rw [books_fresh] at may
      rw [show W.1.books (S.at n) = _ from b]
      exact ⟨⟨by simp only [Books.empty, Books.answered, afterOpen, Books.drawn, Books.opened]; omega, room_after led hH may (ch n ▸ pk)⟩,
        by simp only [Books.empty, Books.answered, afterOpen, Books.drawn, Books.opened]; omega⟩) c₂
    obtain ⟨z', rfl⟩ := Option.isSome_iff_exists.1 k
    exact ⟨_, _, e₁.trans (congrArg _ e₂)⟩
  refine ⟨odds_pos F d (0, 0) k fun v ea ek e b c => ?_, odds_pos F d (0, 0) k fun v ea ek e b c => ?_,
    odds_pos (F.wire .tags) rfl (0, 0) k fun v ea ek e b c => ?_, fun l => odds_pos F d (0, 0) k fun v ea ek e b c => ?_⟩ <;>
    obtain ⟨a, key, s, out, u⟩ := v <;> dsimp only at ea ek <;> subst ea ek <;> refine can_pure.1 c ▸ ?_
  · obtain ⟨o, W', c₁, out', c', e₁⟩ := can_turns (x := ((0, 0), _, s)) e.wire.sessions
    obtain ⟨rfl, -⟩ := Prod.mk.inj (can_turns_nil (x := ((0, 0), _, s)) c')
    obtain ⟨-, -, -, -, -, k⟩ := (L _).gather rfl (start_fresh rfl rfl) ns (fun n => books_fresh n ▸ room) c₁
    obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 k
    exact ⟨_, e₁⟩
  · exact two _ _ _ _ e.wire
  · exact two _ _ _ _ e
  · obtain ⟨B, -, -, -, -, fl⟩ := signed_open (fun _ _ => (L _).commits _ _ _) hT room.1 rfl rfl (fun B n _ => B.tagged_zero rfl _ _ n) e.wire.run.2
    intro i hi j
    obtain ⟨ne, hi⟩ := mem_erase.1 hi
    obtain ⟨m, rfl, hm⟩ := exists_at_honest hi
    obtain ⟨r, k, -⟩ := (L _).ready _ rfl B j _ {l} m (notMem_singleton.2 ne)
    exact ⟨_, _, (fl _).2 ⟨m, ⟨hm, notMem_singleton.2 ne⟩, mem_flagsOf.2 ⟨j, _, k, rfl⟩⟩⟩

theorem rows_two : ∀ r ∈ rows, (r.row (widest r)).Ledgered ∧ (Books.empty : Books (r.row (widest r))).Holds (r.ns + r.ns) := fun r hr => by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num [Ledgered], fun v => ?_, fun v => ?_⟩ <;>
    simp only [Books.empty, List.map_nil, List.sum_nil, zero_add, card_empty, Nat.cast_zero, Books.reserve1, Books.reserve2] <;>
    exact mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v)
theorem rows_counts : ∀ r ∈ rows, 2 * r.K ≤ r.Qa ∧ 2 ≤ r.Q ∧ r.lm ≤ 2 ^ 16 := by decide
theorem rowsPlayed : RowsPlayed := fun r hr C => by
  intro G
  have F : Fit G _ _ := Rows.rowsFit r hr _ (widest_sound r) C (1 / 2 ^ 60) 0
  have R := F.row.1
  obtain ⟨D, total, near, s, s', key, checks, h₀, h₁, v₂, m₂, h₂⟩ := samplers_total G (r.choice (1 / 2 ^ 60) 0)
    (by simp [Ints.choice, RimeCapped.Ints.choice]; positivity) (by simp [Ints.choice, RimeCapped.Ints.choice])
    (by simp [Ints.choice, RimeCapped.Ints.choice]) (by simp [Ints.choice, RimeCapped.Ints.choice]) {0}
  have hm : r.m ≤ 256 := R.sizes.2.2.1
  obtain ⟨s1, s2, g, -⟩ := F.widths
  have k : (Key.of 0 0 : Key G) ∈ D.key.support := key 0 0 (fun _ => by
      rw [exactPiece]
      split_ifs
      · exact (PMF.mem_support_map_iff _ _ _).2 ⟨0, zero_key, smul_zero _⟩
      · exact zero_gauss₂ (by positivity) (by positivity))
    fun X => by have v := (F.sizes.2.2 _ X.2).2.2; exact zero_gauss₂ (by positivity) (by positivity)
  have ms := checks (fun _ _ => some (first hm, flat)) fun _ _ => ⟨_, rfl, flat_ball⟩
  have p : (Key.of 0 0 : Key G).Passes fun _ _ => some (first hm, flat) := fun i _ S _ => (rest_zero i S).symm ▸ widest_check r _
  obtain ⟨led, hH⟩ := rows_two r hr
  obtain ⟨hK, hQ, hM⟩ := rows_counts r hr
  refine ⟨D, near, ⟨total, ⟨s, s'⟩, F.sizes.1, show r.K ≤ r.Qa by omega, hH.fewer led le_self_add⟩,
    mean_pos k (mean_pos ms (by rw [ind_pos ⟨rfl, p⟩]; exact zero_lt_one)), fun hn => ?_⟩
  obtain ⟨v₀, m₀, h₀⟩ := h₀ 0 0 (mem_singleton_self _) (zero_nonce R 0)
  obtain ⟨v₁, m₁, h₁⟩ := h₁ 0 (mem_singleton_self _) 0 (fun _ => some 0) (zero_finer R 0)
  obtain ⟨o, ho⟩ := sample_onto flat_ball
  refine played (zeroOra_fits ⟨s, s'⟩ o (fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num [G])⟩) m₀ m₁ m₂) rfl
    (lucky_zero ⟨s, s'⟩ m₀ m₁ m₂ h₀ h₁ (fun I c => h₂ _ ?_) (by norm_num) (sets_first R (fun _ => rfl) (by simp [G, RimeCapped.Ints.edge])) (ho ▸ rowsAdmit r hr hn hm))
    k F.sizes.1 led R.sizes.1 hK hQ hH (ho ▸ flat_peak)
  rw [theta_zero]; exact accepts_zero hM
end RimeCapped.Any.Wit
