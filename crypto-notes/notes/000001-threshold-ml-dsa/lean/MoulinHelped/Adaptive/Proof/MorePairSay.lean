import MoulinHelped.Adaptive.Proof.MorePairSum
/-! # The right message of a party outside P -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More.Pair
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {bd : Transcript G → Table G}

theorem fresh_lot (h : Lane g Sx Sp ω D z n who l) (st : Starts g z t u C) (most : C.at u.a.transcript ≤ 6) (hy : n.moved[u.a.own.1]? = some y) :
    ∃ c, n.coins[y.k]? = some c ∧ c.round u.a.party u.a.place.1 u.a.place.2 = lot ω y.k u.a.party (place C u.a.transcript) := by
  have ro := h.neat.roster
  have no := (ro.one _ C st.crowd).1
  have hC := List.mem_of_getElem? st.crowd
  obtain ⟨lt, inj⟩ := h.recs.2 _ y hy
  refine ⟨n.coins[y.k], List.getElem?_eq_getElem lt, ?_⟩
  have far (d₀) (at' : At z n y.k (place C u.a.transcript) d₀) (C') (hC' : C' ∈ crowds z.w) : ¬ Stepped z.s C' u.a.party d₀ := fun s => by
    obtain ⟨C₀, h₀, r₀, pl, y₀, hy₀, k₀⟩ := at'
    have e : C₀ = C := Option.some.inj ((inj _ y₀ hy₀ k₀ ▸ roster_get ro h₀ :).symm.trans st.crowd)
    subst e
    obtain rfl := ro.apart _ h₀ C' hC' d₀ r₀.under (s.round h.neat hC').1.under
    exact st.new.2 d₀ s most pl
  have := h.drawn.round y.k u.a.party (place C u.a.transcript)
  dsimp only at this
  rw [if_neg, if_neg, if_neg] at this
  · rw [st.log.2]
    simpa only [lot, now, List.getElem?_eq_getElem lt, Option.getD_some] using this
  · rintro ⟨d₀, at', m⟩
    obtain ⟨C', hC', s⟩ := h.drawn.first d₀ _ m
    exact far d₀ at' C' hC' s
  · rintro ⟨d₀, at', m⟩
    obtain ⟨C', hC', s⟩ := h.neat.marks _ d₀ m
    exact far d₀ at' C' hC' s
  · rintro ⟨d₀, at', m⟩
    obtain ⟨C', hC', s⟩ := h.drawn.first d₀ _ m
    exact far d₀ at' C' hC' s
theorem keeps_at (keeps : Keeps g Sx j z₁ n₁ who₁ l₁ zf nf whof lf) (ro : Roster z₁.w) (hC : C ∈ crowds z₁.w) (r : Round C d)
    (hy : n₁.moved[C.no]? = some y) : At zf nf y.k (place C d) d := by
  obtain ⟨-, -, -, ⟨I, hI, -⟩, -⟩ := ro.one _ C (roster_get ro hC)
  obtain ⟨yf, hf, k, -⟩ := keeps.drift _ I hI y hy
  exact ⟨C, keeps.onward.crowds.subset hC, r, rfl, yf, hf, k⟩
theorem shut_congr (hw : crowds z'.w = crowds z.w) (marks : z'.s.fast.marks = z.s.fast.marks) : Shut D z' d ↔ Shut D z d := by
  simp only [Shut, hw, State.Marked, marks]
theorem say_right {a : OnlineRun G} {x Y : Vals} {n₃ : Notes G} (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P))
    (neat : Neat g z) (up : Onward z z₁) (h₁ : Lane g Sx Sp ω (insert j P) z₁ n₁ who₁ l₁) (said₁ : Said g (insert j P) z₁ n₁ l₁) (hw : z₁.w = z.w)
    (scope : Scope Sx Sp (insert j P) zf) (last : Lane g Sx Sp ω (insert j P) zf nf whof lf) (keeps : Keeps g Sx j z₁ n₁ who₁ l₁ zf nf whof lf)
    (deal : Dealt' g P j ω ω' bd zf nf whof) (hC : C ∈ crowds z.w) (r : Round C d) (hy : n₁.moved[C.no]? = some y)
    (ha : a.transcript = d ∧ a.own.1 = C.no ∧ a.party = i) (hi : i ∈ d.task.signers \ P) (new : ¬ z.s.Marked i d)
    (marks₁ : z₁.s.fast.marks = ((i, d), Y) :: z.s.fast.marks) (marks' : s'.fast.marks = z.s.fast.marks)
    {dep : Party G → Vals} (pts : ∀ k ∈ C.t.signers \ P, z₁.s.Marked k d → z₁.s.sharesOf C.no k = s'.sharesOf C.no k +
      ((zeroOn P C.t.committee k - zeroOn (insert j P) C.t.committee k) • (totals' nf C.no + owing g P zf nf lf C.no - y.total) + Pi.single .pad (dep k)))
    (boxed : Boxed g Sx Sp (Shut P z) z.w n₃ l') (notes : n₃.moved = n₁.moved ∧ n₃.masks = n₁.masks)
    (sent : ∀ k, n₃.sent d k = if k ∈ d.task.signers \ P ∧ z.s.Marked k d then want g P j zf nf d k else 0) (lag : Lag (onBlocks Sx) l₁ l') :
    ∃ τ' n₄ l₁', Goes (box G g) (@Sim.say G (Bad.of P) (nth (lot ω' y.k i (place C d)).2.1) a (said g C i d) x s' n₃) l' τ'
        (s'.formed a (said g C i d) (want g P j zf nf d i + x), n₄) l₁' ∧ n₄.masks = n₃.masks ∧
      n₄.sent = update n₃.sent d (update (n₃.sent d) i (want g P j zf nf d i)) ∧ Lag (onBlocks Sx) l₁ l₁' := by
  let _ := Bad.of P
  obtain ⟨rfl, no, rfl⟩ := ha
  have hC₁ : C ∈ crowds z₁.w := hw ▸ hC
  have mk (k e) : z₁.s.Marked k e ↔ (k = a.party ∧ e = a.transcript) ∨ z.s.Marked k e := by
    simp only [State.Marked, marks₁, List.map_cons, List.mem_cons, Prod.mk.injEq]
  have lastIff : s'.Last a ↔ ∀ k ∈ (a.transcript.task.signers \ P).erase a.party, z.s.Marked k a.transcript := by
    simp only [State.Last, corrupt_of, State.Marked, marks']
  by_cases fin : s'.Last a
  swap
  · have m₁ := (mk _ _).2 (.inl ⟨rfl, rfl⟩)
    have := deal.msg _ _ _ (keeps_at keeps h₁.neat.roster hC₁ r hy) _ hi (keeps.onward.marks.map _ |>.subset m₁) fun c =>
      fin (lastIff.2 ((closer_new marks₁ hi).1 ((closer_on last.neat.once keeps.onward.marks m₁).1 c)))
    rw [say_other fin, this]
    exact ⟨_, _, _, goes_pure.2 ⟨rfl, rfl, rfl⟩, rfl, rfl, lag⟩
  have all := lastIff.1 fin
  have shut : Shut P z₁ a.transcript := ⟨⟨C, hC₁, r⟩, fun k hk => (mk _ _).2 ((eq_or_ne k a.party).imp (⟨·, rfl⟩) fun ne => all k (mem_erase.2 ⟨ne, hk⟩))⟩
  have sc₁ := scope.back keeps.onward
  have ch := chain_shut fit bears (subset_insert j P) neat (sc₁.back up)
  have ch₁ := chain_shut fit bears (subset_insert j P) h₁.neat sc₁
  have chL := chain_shut fit bears subset_rfl h₁.neat sc₁
  have grow : Shut P z₁ = fun e => Shut P z e ∨ e = a.transcript := funext fun e => propext ⟨fun q => (eq_or_ne e a.transcript).symm.imp_left fun ne =>
    ⟨hw ▸ q.1, fun k hk => ((mk _ _).1 (q.2 k hk)).resolve_left fun q => ne q.2⟩, fun q => q.elim (·.on up) (· ▸ shut)⟩
  have shutL : Shut (insert j P) z₁ a.transcript := ⟨shut.1, fun k hk => shut.2 k (sdiff_subset_sdiff subset_rfl (subset_insert _ _) hk)⟩
  have mask (σ) : n₃.mask a.transcript σ (stepOf g C a.transcript) = n₁.mask a.transcript σ (stepOf g C a.transcript) :=
    mask_eq h₁.boxed (hw ▸ boxed) h₁.neat.roster chL (hw ▸ ch) h₁.recs.1 notes lag.bare hC₁ r fun lt => ⟨chL.pred _ shutL C hC₁ r.under lt, by
      have := ch₁.pred _ shut C hC₁ r.under lt
      rw [grow] at this
      refine this.resolve_right fun e => ?_
      have := congrArg (·.past.length) e
      have len := @Crowd.Under.length (Bad.of P) G _ _ r.under
      simp only [pred, List.length_tail] at this
      omega⟩
  have sum := want_sum (s' := s') fit out bears h₁ said₁ scope last keeps hC₁ r shut hy
    (fun k hk => pts k hk (shut.2 k (by rw [@Crowd.Under.t (Bad.of P) G _ _ r.under]; exact hk))) lag.bare mask
  rw [grow, hw] at ch₁
  obtain ⟨τ', x', v', l₁', go, -, -, hb, same, -, -, mus⟩ := boxed.close (a := a) (f := said g C a.party a.transcript) neat.roster ch ch₁ scope.few
    (fun q => new (q.2 _ hi)) hC r (notes.1 ▸ hy) ⟨rfl, no⟩ ⟨said_step .., said_sum _ _ _ _⟩ P s'
  have val : whole g P s' n₃ l' C y a.transcript - ∑ k ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, n₃.sent a.transcript k =
      want g P j zf nf a.transcript a.party := by
    rw [corrupt_of, ← sum, ← add_sum_erase _ _ hi, sum_congr rfl fun k hk => (sent k).trans (if_pos ⟨mem_of_mem_erase hk, all k hk⟩), add_sub_cancel_right]
  refine ⟨τ', wrote { n₃ with extra := x', sums := v' } a.transcript a.party (want g P j zf nf a.transcript a.party), l₁', ?_, rfl, rfl,
    hb.trans lag.bare, fun key b k q => (same key b k q).trans (lag.same key b k q), fun key mu m => ?_⟩
  · rw [say_last fin, goes_map]
    exact ⟨_, go, by simp only [val]⟩
  · rcases mus key mu m with q | ⟨rfl, k, hk, b, hb', rfl⟩
    · exact lag.mus key q
    · exact h₁.boxed.mus C hC₁ _ shutL r.under k hk b (by rw [base, ← lag.bare]; exact hb')
end MoulinHelped.Adaptive.More.Pair
