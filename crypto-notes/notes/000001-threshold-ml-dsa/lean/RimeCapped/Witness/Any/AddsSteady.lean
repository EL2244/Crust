import RimeCapped.Witness.Any.Gather
/-! # Sessions with each holder in turn, if nothing can fail -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
attribute [local irreducible] sampleInBall
variable {G : Sharing} {D : Draws G} {O : Ora D} {key : Key G} {x : Input G} {t : Vec 6 Fq} {gid : Dig} {j : Fin G.ρ.K}

/-- The number of sessions of a list in which the party i signs. -/
def signsIn (l : List (Signers G × Bytes)) (i : Party G) : ℕ := l.countP (i ∈ ·.1.1)
theorem signsIn_cons (y : Signers G × Bytes) (l) (i : Party G) : signsIn (y :: l) i = signsIn l i + if i ∈ y.1.1 then 1 else 0 := by
  simp only [signsIn, List.countP_cons, decide_eq_true_eq]
theorem InTurn.signsIn {l : List (Signers G × Bytes)} {n} (h : InTurn (l.map (·.1)) n) :
    (∀ y ∈ l, #y.1.honest = 1) ∧ ∀ i ∉ G.C.1, signsIn l i = n :=
  ⟨fun y m => h.1 _ (List.mem_map_of_mem m), fun i hi => by rw [← h.2 i hi, List.countP_map]; rfl⟩
theorem nil_of_zero {l : List (Signers G × Bytes)} (one : ∀ y ∈ l, #y.1.honest = 1) (cnt : ∀ i ∉ G.C.1, signsIn l i = 0) : l = [] := by
  rcases l with _ | ⟨y, l⟩
  · rfl
  obtain ⟨i, hi⟩ := card_eq_one.1 (one y List.mem_cons_self)
  obtain ⟨a, b⟩ := mem_sdiff.1 (show i ∈ y.1.1 \ G.C.1 from hi.ge (mem_singleton_self i))
  have := cnt i b
  rw [signsIn_cons, if_pos a] at this
  omega
theorem books_holder {P : Plan G} {W : World G} {n u b} (H : W.Has P n u b) (h : P.S.at n ∉ G.C.1) : W.1.books (P.S.at n) = b := by
  have := H.books
  rwa [World.side, if_neg h] at this
theorem side_holder {P : Plan G} {n} (h : P.S.at n ∉ G.C.1) : O.side P n = O := if_neg h
theorem response_alone {P : Plan G} (B : Begun O P) (one : #P.S.honest = 1) {n} (h : P.S.at n ∉ G.C.1) (mu j r) :
    B.response key mu j n r = plain key (P.S.at n) P.S r.1 := by
  rw [Begun.response, side_holder h]
  exact (congrArg _ (masks_alone one (mem_honest.2 h) _)).trans (add_zero _)
/-- The books have room for k more sessions. -/
def Left (b : Books G.ρ) (k : ℕ) : Prop := b.att + k * G.ρ.K ≤ G.ρ.Qa ∧ b.res + k ≤ G.ρ.Q ∧ b.Holds (k * G.ρ.ns)
theorem turns_steady {n} (St : Steady D n) (hn : 1 ≤ n) (F : O.Fits) (hx : x.2.1 = key.shown) {l : List (Signers G × Bytes)}
    (one : ∀ y ∈ l, #y.1.honest = 1) {first s r} (k : s.key = some t) (g : s.gid = some gid) (len : s.sessions.length = first)
    (left : ∀ i ∉ G.C.1, Left (s.books i) (signsIn l i)) (c : Can O.rel ((turns D x t gid j l first).serve (answer D x.1 key) s) r) :
    (∀ i ∉ G.C.1, (r.2.books i).res = (s.books i).res + signsIn l i) ∧ (∀ h < first, r.2.sessions[h]? = s.sessions[h]?) ∧
      ∀ h, ∀ y ∈ l[h]?, ∃ z, r.1[h]? = some (some z) ∧
        ∀ m, y.1.at m ∉ G.C.1 → r.2.sessions[number y.1 (first + h) m]?.bind (clear key j) = some (z m) := by
  induction l generalizing first s r with
  | nil => cases can_turns_nil c; exact ⟨fun _ _ => rfl, fun _ _ => rfl, nofun⟩
  | cons y l ih =>
    obtain ⟨S, msg⟩ := y
    have h1 : #S.honest = 1 := one _ List.mem_cons_self
    obtain ⟨o, W', c₁, out, c₂, e⟩ := can_turns c
    have St₀ : Start key ⟨x.1, x.2.1, t, gid, S, first⟩ (s, keyed t gid) := ⟨hx, k, g, len, rfl⟩
    have L := St.room.1
    have more m (h : S.at m ∉ G.C.1) : Left (s.books (S.at m)) (signsIn l (S.at m) + 1) := by
      simpa only [signsIn_cons, at_mem, if_true] using left _ h
    obtain ⟨B, fl, _, ⟨⟩, rd, A, rfl⟩ := gather_steady St F St₀ (fun m => by
      rw [St₀.books]
      split_ifs with h
      · exact St.empty hn
      · obtain ⟨a, b, c⟩ := more m h
        rw [add_one_mul] at a c
        exact ⟨⟨by dsimp only at *; omega, c.fewer L (by omega)⟩, by dsimp only at *; omega⟩) rfl c₁
    obtain ⟨e', I, u, -, rfl, -⟩ := A.lives St.room.2.1
    have step i (hi : i ∉ G.C.1) : Left (W'.1.books i) (signsIn l i) ∧ (W'.1.books i).res = (s.books i).res + if i ∈ S.1 then 1 else 0 := by
      by_cases m : i ∈ S.1
      · obtain ⟨k', rfl⟩ := exists_at m
        clear m; rename Fin G.ρ.T => m
        have b := books_holder (A.has m) hi
        have may := A.may m
        rw [St₀.books, if_neg hi] at b may
        obtain ⟨a₁, a₂, a₃⟩ := more m hi
        rw [add_one_mul] at a₁ a₃
        rw [show W'.1.books (S.at m) = _ from b, if_pos (at_mem S m)]
        exact ⟨⟨by simp only [Books.answered, afterOpen, Books.drawn, Books.opened] at *; omega,
          by simp only [Books.answered, afterOpen, Books.drawn, Books.opened] at *; omega,
          ((Books.Holds.open L (add_comm _ G.ρ.ns ▸ a₃)).drawn _).answer L may.2 I (St.tests.2.1 I _).2⟩, rfl⟩
      · rw [fl.frame.books i fun c => m (mem_sdiff.1 c).1, if_neg m]
        exact ⟨by simpa only [signsIn_cons, if_neg m, add_zero] using left i hi, rfl⟩
    obtain ⟨p₁, p₂, p₃⟩ := ih (fun y m => one y (List.mem_cons_of_mem _ m)) (fl.frame.key.trans k) (fl.frame.gid.trans g) fl.length
      (fun i hi => (step i hi).1) c₂
    rw [h1] at p₂ p₃
    refine ⟨fun i hi => by rw [p₁ i hi, (step i hi).2, signsIn_cons]; dsimp only; omega, fun h lt => (p₂ h (lt.trans (Nat.lt_succ_self _))).trans (fl.frame.old h lt), fun h y hy => ?_⟩
    rw [e]
    rcases h with _ | h
    · cases hy
      refine ⟨_, rfl, fun m hm => ?_⟩
      have := A.clear m
      rw [held, if_neg hm] at this
      rw [add_zero, p₂ _ ((number_one h1 hm).trans_lt (Nat.lt_succ_self _)), this]
      exact congrArg some (response_alone B h1 hm ..).symm
    · obtain ⟨z, a, b⟩ := p₃ h y hy
      exact ⟨z, a, by rwa [add_assoc, add_comm 1] at b⟩
theorem counts_ends {gid j n} {l : List (Signers G × Bytes)} (St : Steady D n) (T : InTurn (l.map (·.1)) n) (F : O.Fits) {v}
    (e : Ends O (answer D) (sessions D gid j l) v) : ∑ i ∈ G.C.1ᶜ, (v.state.books i).res = #G.C.1ᶜ * n ∧ ∀ (h : ℕ), ∀ x ∈ l[h]?,
      ∃ z, v.out[h]? = some (some z) ∧ ∀ k, x.1.at k ∉ G.C.1 → v.clear x.1 h k j = some (z k) := by
  obtain ⟨one, cnt⟩ := T.signsIn
  have c := e.sessions
  generalize image v.a.2 (total v.key) = t at c
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl := nil_of_zero one cnt
    obtain ⟨-, e'⟩ := Prod.mk.inj (can_turns_nil (x := (v.a, v.key.shown, v.checks)) c)
    refine ⟨by simp [e', Books.empty], ?_⟩
    intro h x hx
    simp at hx
  have left : Left (Books.empty : Books G.ρ) n := by
    obtain ⟨-, -, -, -, -, K, Q, H⟩ := St.room
    exact ⟨(zero_add _).trans_le K, (zero_add _).trans_le Q, H⟩
  have left' i (hi : i ∉ G.C.1) : Left ((keyed t gid : State G).books i) (signsIn l i) := (cnt i hi).symm ▸ left
  obtain ⟨p₁, -, p₃⟩ := turns_steady (x := (v.a, v.key.shown, v.checks)) St hn F rfl one rfl rfl rfl left' c
  refine ⟨?_, fun h y hy => by simpa only [List.length_nil, zero_add, View.clear] using p₃ h y hy⟩
  rw [sum_congr rfl fun i hi => (p₁ i (mem_compl.1 hi)).trans ((zero_add _).trans (cnt i (mem_compl.1 hi))), sum_const, smul_eq_mul]
end RimeCapped.Any.Wit
