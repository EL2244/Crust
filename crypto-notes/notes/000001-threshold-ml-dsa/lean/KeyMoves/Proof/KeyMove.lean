import KeyMoves.Proof.KeyRows
import KeyMoves.Proof.KeyRepair
import KeyMoves.Proof.KeyLoads

/-! # The keys in the code of the places do not show -/
noncomputable section
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {κ k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {α : Type} {t : Pos T → Val T}

theorem planned (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {st tr s pre x} (H : At D C k t st tr s pre x) : Planned D C κ k t st tr s x := by
  cases x
  case invite => exact planned_invite hD hC H
  case roots => exact planned_roots hD hC H
  case deal => exact planned_deal hD hC H
  case bind => exact planned_bind hD hC H
  case openCoin => exact planned_openCoin hD hC H
  case combine => exact planned_combine hD hC H
  case commit => exact planned_commit hD hC H
  case openShare => exact planned_openShare hD hC H
  case echoShare => exact planned_echoShare hD hC H
  case store => exact planned_store hD hC H
  case answer => exact planned_answer hD hC H
  case file => exact planned_file hD hC H
  case mend => exact planned_mend hD hC H
  case point => exact planned_point hD hC H
  case keepFirst => exact planned_keepFirst hD hC H
  case badPoint => exact planned_badPoint hD hC H
  case takeGenesis => exact planned_takeGenesis hD hC H
  case bare => exact planned_bare hD hC H
  case vouch => exact planned_vouch hD hC H
  case sendTerm => exact planned_sendTerm hD hC H
  case sendVerdict => exact planned_sendVerdict hD hC H
  case testVerdict => exact planned_testVerdict hD hC H
  case look => exact planned_look hD hC H
  case piece => exact planned_piece hD hC H
  case stream => exact planned_stream hD hC H
  case link => exact planned_link hD hC H
  case testCell => exact planned_testCell hD hC H
  case openSeal => exact planned_openSeal hD hC H
  case weights => exact fun _ => delta_known rfl
  all_goals trivial

theorem at_states {xs ys : List (Act T)} {x} (h : x :: ys <:+ xs) {st tr} (e : states D C k t xs = st :: tr) :
    ∃ pre, At D C k t st tr (after D C k t ys) pre x := by
  have suf : states D C k t (x :: ys) <:+ states D C k t xs := by
    obtain ⟨zs, rfl⟩ := h
    clear e
    induction zs with
    | nil => exact List.suffix_rfl
    | cons z zs ih => exact ih.trans (List.suffix_cons _ _)
  obtain ⟨pre, hp⟩ := states_head D C k t ys
  refine ⟨pre, e ▸ states_on D C k t xs, ?_, fun o s' hs => ?_⟩
  · rw [← e, ← hp]; exact (List.suffix_cons _ _).trans suf
  · rw [← e]; exact suf.subset (by simp [states, after, hs])

/-- The sign reads no secret that moves. -/
theorem signOf_shift (σ : Shift T) (st : State T) (tr : List (State T)) : signOf ((st :: tr).map (·.shift σ)) = signOf (st :: tr) := by
  have was {p n r} : Was ((st :: tr).map (·.shift σ)) p n r ↔ ∃ r', Was (st :: tr) p n r' ∧ r = r'.shift σ p n := by
    simp only [Was, List.mem_map]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
      obtain ⟨r', a, b⟩ := Option.map_eq_some_iff.1 e
      exact ⟨r', ⟨s, hs, a⟩, b.symm⟩
    · rintro ⟨r', ⟨s, hs, a⟩, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, Option.map_eq_some_iff.2 ⟨r', a, rfl⟩⟩
  unfold signOf
  congr 1
  · funext p n y
    exact propext ⟨fun ⟨_, a, b⟩ => by obtain ⟨r, a', rfl⟩ := was.1 a; exact ⟨r, a', b⟩, fun ⟨r, a, b⟩ => ⟨_, was.2 ⟨r, a, rfl⟩, b⟩⟩
  · funext p n
    exact propext ⟨fun ⟨_, x, y, a, b⟩ => by obtain ⟨r, a', rfl⟩ := was.1 a; exact ⟨r, x, y, a', b⟩, fun ⟨r, x, y, a, b⟩ => ⟨_, x, y, was.2 ⟨r, a, rfl⟩, b⟩⟩
  · funext rid γ
    exact propext ⟨fun ⟨p, n, _, x, y, a, b⟩ => by obtain ⟨r, a', rfl⟩ := was.1 a; exact ⟨p, n, r, x, y, a', b⟩,
      fun ⟨p, n, r, x, y, a, b⟩ => ⟨p, n, _, x, y, was.2 ⟨r, a, rfl⟩, b⟩⟩

/-- Blinds and weights stand still. -/
def keyMover (hH : Injective D.H) (C : Picks T) (move : (ℕ → T.V) → ℕ → T.V) : Mover (Sign T × (ℕ → T.V)) T where
  still _ := {z | (∃ su U name v, z.2 = D.H (.seed su U (.blind name v))) ∨ ∃ g, z.2 = D.H (.weights g)}
  by_ y t := y.1.delta D C (move y.2) t
  zero sg t := by
    rintro ⟨_ | key, _⟩ (⟨su, U, name, v, rfl⟩ | ⟨g, rfl⟩) <;> simp [Sign.delta, Design.word_H hH, Sign.amount]
  reads y t t' h := by
    generalize y.1 = sg, move y.2 = κ
    have b : sg.blind D t = sg.blind D t' := by
      funext o v x; unfold Sign.blind
      exact congrArg List.sum (List.map_congr_left fun U _ => by rw [h _ (.inl ⟨_, _, _, _, rfl⟩)])
    have v : sg.verdictMove D C κ t = sg.verdictMove D C κ t' := by
      funext g v a b'; unfold Sign.verdictMove; rw [b, h (some .common, _) (.inr ⟨_, rfl⟩)]
    funext z; unfold Sign.delta Sign.amount; rw [v]

theorem mid_keys (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T α} (hA : NoDraw A) (b b' : Bool) (W : α → Prop) :
    chance (play (keyed (midOn D C b false)) (({}, {}), 0) A) (fun r => W r.1) ≤
      chance (play (keyed (midOn D C b' false)) (({}, {}), 0) A) fun r => W r.1 := by
  have hH := hD.names
  have hosts (b) : Hosts (keyed (midOn D C b false)) := keyed_hosts fun k => mid_hosts D C k _ false
  obtain ⟨I, hI⟩ := exists_cover (serve_noDraw (hosts b) hA (({}, {}), 0) [])
  obtain ⟨J, hJ⟩ := exists_cover (serve_noDraw (hosts b') hA (({}, {}), 0) [])
  classical
  have hI := hI.mono (subset_union_left (s₂ := J))
  have hJ := hJ.mono (subset_union_right (s₁ := I))
  rw [chance_eager (hosts b) hA _ hI, chance_eager (hosts b') hA _ hJ]
  have sts (b) (t t') {xs ys : List (Act T)} (h : ys <:+ xs) : (stateAfter (keyed (midOn D C b false)) (({}, {}), 0) t ys).1.1 ::
      (history (keyed (midOn D C b false)) (({}, {}), 0) t ys).map (·.2.1.1) = states D C (if b then keysAfter D C t' xs else 0) t ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [history, states, List.map_cons, ih ((List.suffix_cons _ _).trans h)]
      rw [(keyed_mid hH b false t t' h).2.1, midOn, stateAfter_mid]
  refine move_le hI hJ (keyMover hH C fun k => (if b' then k else 0) - if b then k else 0)
    (fun z => (signOf (z.2.1.1.1 :: z.2.2.map (·.2.1.1)), z.2.1.2)) (fun z => (signOf (z.2.1.1.1 :: z.2.2.map (·.2.1.1)), z.2.1.2))
    (fun z => W z.1) (fun z => W z.1) ?_
  rintro t ⟨a, s₁, l⟩ e w
  obtain ⟨e₁, e₂⟩ := noting_state (hosts b) e
  generalize l.map (·.1) = xs at e₁ e₂
  subst e₁ e₂
  have now (b t') := keyed_mid (C := C) hH b false t' t (List.suffix_refl xs)
  generalize hk : keysAfter D C t xs = k at now
  obtain ⟨tr, htr⟩ := states_head D C (if b then k else 0) t xs
  simp only [sts b t t (List.suffix_refl xs), (now b t).1, hk, htr]
  obtain ⟨a₁, a₂⟩ := mid_shift (k' := k) (xs := xs) fun x ys h =>
    let ⟨_, H⟩ := at_states h htr; planned (κ := (if b' then k else 0) - if b then k else 0) hD hC H
  rw [show (if b then k else 0) + (Sign.plan ..).key = if b' then k else 0 from add_sub_cancel _ _] at a₁ a₂
  refine ⟨_, follow (hosts b) (hosts b') e ((now b' _).2.2.trans (a₂.trans (now b t).2.2.symm)), w, Prod.ext ?_ (now b' _).1⟩
  simp only [sts b' _ t (List.suffix_refl xs), hk]
  exact (congrArg signOf (a₁.trans (by rw [htr]))).trans (signOf_shift ..)

end KeyMoves
