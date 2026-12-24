import Sylvanite.Witness.MoreWins
import Sylvanite.Witness.ClientFinal
/-! Uniqueness, the batch game and UNLINK can be won against clients that accept a shifted reply. -/
set_option linter.unusedSectionVars false
open ENNReal

namespace Sylvanite.Final
open Model
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak K : Type} {M : Model Q R}
  {mk : Comp Q R (Option (K × Bytes))} {a b c d : ℕ} (hm : mk.QBound a) {t : Bytes}
  {reply reply' : K → Bytes → Comp Q R Bytes} (hr : ∀ k r, (reply k r).QBound b)
include hm hr

theorem hashes_answerTwice (hr' : ∀ k r, (reply' k r).QBound c) {xs} :
    Model.Hashes (Scheme.answerTwice (M := M) (Leak := Leak) mk t xs reply reply') (a + (b + c)) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  swap; · exact .pure _ _
  refine .bind0 (hashes_call _) fun _ => .bind0 (hashes_call _) fun _ => .bind0 (hashes_call _) fun _ => ?_
  split
  swap; · exact .pure _ _
  exact .bind (hashes_alone (hr ..)) fun _ => .bind (m := 0) (hashes_alone (hr' ..)) fun _ =>
    .bind0 (hashes_call _) fun _ => .bind0 (hashes_call _) fun _ => .pure _ _

theorem hashes_answerSwap (hr' : ∀ k r, (reply' k r).QBound c) {x₀ x₁ i judge}
    (hj : ∀ k y, (judge k y).QBound d) :
    Model.Hashes (Scheme.answerSwap (M := M) (Leak := Leak) mk t x₀ x₁ i reply reply' judge)
      (a + (b + (c + d))) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  swap; · exact .pure _ _
  refine .bind0 (hashes_call _) fun _ => ?_
  split
  swap; · exact .pure _ _
  refine .bind0 (hashes_call _) fun _ => .bind0 (hashes_call _) fun _ => ?_
  split
  swap; · exact .pure _ _
  refine .bind (hashes_alone (hr ..)) fun _ => .bind (hashes_alone (hr' ..)) fun _ =>
    .bind0 (hashes_call _) fun _ => .bind0 (hashes_call _) fun _ => ?_
  split_ifs
  exacts [.bind0 (hashes_call _) fun _ => hashes_alone (hj ..), .pure _ _]

theorem hashes_answerMoved {x₀ x₁ i j judge} (hj : ∀ k y, (judge k y).QBound d) :
    Model.Hashes (Scheme.answerMoved (M := M) (Leak := Leak) mk t x₀ x₁ i j reply judge)
      (a + (b + d)) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  swap; · exact .pure _ _
  refine .bind0 (hashes_call _) fun _ => ?_
  split
  swap; · exact .pure _ _
  refine .bind0 (hashes_call _) fun _ => ?_
  split
  swap; · exact .pure _ _
  refine .bind (hashes_alone (hr ..)) fun _ => .bind0 (hashes_call _) fun _ => ?_
  split_ifs
  exacts [.bind0 (hashes_call _) fun _ => hashes_alone (hj ..), .pure _ _]

theorem hashes_answerUnlink (hr' : ∀ k r, (reply' k r).QBound c) {x n i judge}
    (hj : ∀ k y, (judge k y).QBound d) :
    Model.Hashes (Scheme.answerUnlink (M := M) (Leak := Leak) mk t x n i reply reply' judge)
      (a + (b + (c + d))) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  swap; · exact .pure _ _
  refine .bind0 (hashes_call _) fun _ => ?_
  split
  swap; · exact .pure _ _
  refine .bind0 (hashes_call _) fun _ => .bind0 (hashes_call _) fun _ => ?_
  split
  swap; · exact .pure _ _
  refine .bind (hashes_alone (hr ..)) fun _ => .bind (hashes_alone (hr' ..)) fun _ =>
    .bind0 (hashes_call _) fun _ => .bind0 (hashes_call _) fun _ => ?_
  split_ifs
  exacts [.bind0 (hashes_call _) fun _ => (hashes_alone (hj ..)).map _, .pure _ _]

omit hm hr
theorem calls_answerTwice (xs) :
    Calls (Scheme.answerTwice (M := M) (Leak := Leak) mk t xs reply reply') (fun _ => 1) 8 := by
  unfold Scheme.answerTwice
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

theorem calls_answerSwap (x₀ x₁ i j) :
    Calls (Scheme.answerSwap (M := M) (Leak := Leak) mk t x₀ x₁ i reply reply' j) (fun _ => 1) 8 := by
  unfold Scheme.answerSwap
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

theorem calls_answerMoved (x₀ x₁ i j judge) :
    Calls (Scheme.answerMoved (M := M) (Leak := Leak) mk t x₀ x₁ i j reply judge) (fun _ => 1) 8 := by
  unfold Scheme.answerMoved
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

theorem calls_answerUnlink (x n i j) :
    Calls (Scheme.answerUnlink (M := M) (Leak := Leak) mk t x n i reply reply' j) (fun _ => 1) 8 := by
  unfold Scheme.answerUnlink
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

namespace Scheme
variable {S : Scheme Q R Leak} {good} (hM : M.Lifts good) {e : ℝ≥0∞} (he : e ≠ ⊤) {done : Comp Q R Bool}
  {lim : ℕ∞}
include hM he

theorem le_batchAdv_swap (hl : 2 ≤ lim) {x₀ x₁} (hx : SameLengths x₀ x₁) {i} (hi : i < x₀.length) {judge}
    (h : ∀ H, e * done.eval H true ≤
        (S.pairExp mk t x₀ x₁ reply reply' (fun k y => judge k y.1[i]?) true).eval H true ∧
      true ∉ ((S.pairExp mk t x₀ x₁ reply reply' (fun k y => judge k y.1[i]?) false).eval H).support) :
    e * M.run (hon done) true ≤ S.batchAdv lim (answerSwap (M := M) mk t x₀ x₁ i reply reply' judge) := by
  rw [batchAdv]
  erw [batch_answerSwap _ _ _ hl hx hi _ _ _ false, batch_answerSwap _ _ _ hl hx hi _ _ _ true]
  exact (hM _ _ _ _ _ he fun H _ => (h H).1).trans (le_adv (hM.zero fun H _ => (h H).2))

theorem le_batchAdv_moved (hl : lim ≠ 0) {x₀ x₁} (hx : SameLengths x₀ x₁) {i j} (hi : i < x₀.length)
    (hj : x₁[j]? = x₀[i]?) {judge}
    (h : ∀ H, e * done.eval H true ≤ (S.oneExp mk t x₁ reply fun k y => judge k y[j]?).eval H true ∧
      true ∉ ((S.oneExp mk t x₀ reply fun k y => judge k y[i]?).eval H).support) :
    e * M.run (hon done) true ≤ S.batchAdv lim (answerMoved (M := M) mk t x₀ x₁ i j reply judge) := by
  rw [batchAdv]
  erw [batch_answerMoved _ _ _ hl hx hi hj _ _ false, batch_answerMoved _ _ _ hl hx hi hj _ _ true]
  exact (hM _ _ _ _ _ he fun H _ => (h H).1).trans (le_adv (hM.zero fun H _ => (h H).2))

theorem le_unlinkProb (hl : 2 ≤ lim) {D x n i} (hn : n = S.nOut) (hi : i < n) {judge}
    (h : ∀ H, e * done.eval H true ≤ (S.unlinkExp mk t D n i reply reply' judge).eval H true) :
    e * M.run (hon done) true ≤
      S.unlinkProb lim (fun _ => D) 2 (answerUnlink (M := M) mk t x n i reply reply' judge) := by
  subst hn
  rw [unlinkProb_answerUnlink _ _ _ hl D x hi]
  exact hM _ _ _ _ _ he fun H _ => h H
end Scheme

end Sylvanite.Final

namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Bridge
open _root_.Sylvanite.Comp hiding pure

section
variable {S : Suite} {Z : Seeding S} {W : S.Codec}

theorem inputs_get (xs : S.Inputs) (i : Fin S.P.nMain) : (W.inputs xs)[i.val]? = some (W.input (xs i)) := by
  simp [Suite.Codec.inputs]

theorem lt_inputs (xs : S.Inputs) (i : Fin S.P.nMain) : i.val < (W.inputs xs).length := by
  simp [Suite.Codec.inputs]

theorem qb_direct (sk : S.ServerKey) (tag x) : (S.direct sk tag x).QBound 3 := by
  refine .bind' (m := 2) (Cost.ask _) (fun _ => ?_) le_rfl
  dsimp only; split
  · refine .bind' (m := 1) (Cost.ask _) (fun _ => ?_) le_rfl
    split_ifs
    exacts [.pure _ _, (Cost.ask _).map _]
  · exact .pure _ _

theorem qb_rightAt (eo tag xs δ i sk y) :
    (Z.lift (rightAt eo tag xs δ i sk y)).QBound (3 * (S.P.nMain + 6)) := by
  refine BW.qb_lift (.bind' (n := S.P.nMain + 3) (m := 3) ?_
    (fun _ => .bind' (qb_direct ..) (fun _ => .pure _ 0) le_rfl) (by omega))
  refine .bind' (m := S.P.nMain + 2) (Cost.ask _) (fun _ => ?_) (by omega)
  dsimp only; split
  · exact .bind (BW.qb_forFin fun _ => (Cost.ask _).map _) fun _ =>
      .bind' (Cost.ask _) (fun _ => .bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1)) (Nat.le_refl 2)
  · exact .pure _ _

theorem qb_redeems (eo tag sk k) : (Z.lift (redeems W eo tag sk k)).QBound (3 * 3) := by
  refine BW.qb_lift ?_
  unfold redeems; split
  exacts [(qb_direct ..).map _, .pure _ _]
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec) (Good : P.PkWit → Prop)
  (β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R)
  (fin : (C.suite N).ClientState → (C.suite N).Response → (C.suite N).M (Option (C.suite N).Outputs))
  (M : Model Final.Bytes (RB Final.Bytes Block))

/-- KeyGen and one or two calls of Blind succeed, Evaluate is defined, and H2 separates the right
value from the shifted one, with probability at least `p`. -/
def Completes (p : ℝ≥0∞) : Prop :=
  ∀ (δ : Fin P.nMain → P.F) i, δ i ≠ 1 → ∀ tag x₀ x₁, ∀ xss ∈ [[W.inputs x₁], [W.inputs x₁, W.inputs x₀]],
    p ≤ M.run (Model.hon ((scheme W (changed W (C.suite N).checkKey fin id) Good β).completes (oneKey W β)
      (W.tag tag) xss fun sk =>
        ((C.seeding N).lift (every [distinct tag x₀ δ i sk, distinct tag x₁ δ i sk])).subst β.read)) true

/-- Against clients that finish with `fin`, a server with an honest key and `Few` calls
wins with at least `p`, in two sessions: uniqueness on any inputs, the batch game on any
two lists of inputs of equal lengths, and UNLINK between two tokens for any law of the inputs. -/
def ShiftLinks (p : ℝ≥0∞) : Prop :=
  let S := scheme W (changed W (C.suite N).checkKey fin id) Good β
  ∃ i : Fin P.nMain, ∀ (lim : ℕ∞) tag, 2 ≤ lim → ∃ reply reply',
    (∀ xs, let A : Env M ℕ Unit := answerTwice (oneKey W β) (W.tag tag) (W.inputs xs) reply reply'
      Few A ∧ p ≤ S.uniqAdv lim A) ∧
    (∀ x₀ x₁, SameLengths (W.inputs x₀) (W.inputs x₁) → ∃ judge,
      let A := answerSwap (M := M) (oneKey W β) (W.tag tag) (W.inputs x₀) (W.inputs x₁) i reply reply' judge
      Few A ∧ p ≤ S.batchAdv lim A) ∧
    ∀ D : PMF Final.Bytes, D.support ⊆ Set.range W.input → ∃ judge,
      let A := answerUnlink (M := M) (oneKey W β) (W.tag tag) [] P.nMain i reply reply' judge
      Few A ∧ p ≤ S.unlinkProb lim (fun _ => D) 2 A

/-- Such a server wins the batch game with at least `p` in one session, in which an input moves from position `i` to `j`. -/
def MoveLinks (i j : Fin P.nMain) (p : ℝ≥0∞) : Prop :=
  ∀ (lim : ℕ∞) tag x₀ x₁, lim ≠ 0 → x₁ j = x₀ i → SameLengths (W.inputs x₀) (W.inputs x₁) →
    ∃ reply judge,
      let A := answerMoved (M := M) (oneKey W β) (W.tag tag) (W.inputs x₀) (W.inputs x₁) i j reply judge
      Few A ∧
        p ≤ (scheme W (changed W (C.suite N).checkKey fin id) Good β).batchAdv lim A

variable {W Good β fin M} (F : Facts W Good) (hs : Small W β) {good} (hM : M.Lifts good) {p : ℝ≥0∞}
  (hp : Completes W Good β fin M p) {δ : Fin P.nMain → P.F} {i} (hi : δ i ≠ 1) {fits}
  (ha : Accepts (S := C.suite N) fin δ fits) (hu : Unblinds fin)
  {Γ : Type} [Fintype Γ] [Nonempty Γ] {pat : Γ → Fin P.nGrp → P.F}
  (hpat : ∀ t, ∃ g, fits ((C.seeding N).sel t) (pat g))
include F hs hM hp hi ha hu hpat

theorem shiftLinks (h1 : Accepts (S := C.suite N) fin 1 fun _ p => p = 1) :
    ShiftLinks W Good β fin M ((Fintype.card Γ : ℝ≥0∞)⁻¹ * p) := by
  have hk := qb_read β hs.card (c := publish _ W (fullKey _)) (hs.full.map _)
  have hc := fun tag δ pat sk req => qb_read β hs.card (qb_cheat (Z := C.seeding N) (W := W) tag δ pat sk req)
  have L := fun O => runs F β O (val := (C.suite N).checkKey) (fin := fin) id fun _ _ _ => isSome_checkKey F ..
  obtain ⟨_, _, hB⟩ := F.bounded
  have := hs.main
  refine ⟨i, fun lim tag hl => ⟨guessing fun sk req b => (cheat _ W tag δ (pat b) sk req).subst β.read,
    fun sk req => (cheat _ W tag 1 1 sk req).subst β.read,
    fun xs => ⟨?_, (mul_le_mul_right (hp δ i hi tag xs xs _ (by simp)) _).trans
      ((hM _ _ _ _ _ (by simp) fun O _ => uniq_won (β.eval_read O) F.sup F.noWrap hB F.req encD_injective
        (L O) (made_fullKey F) ha h1 hpat xs).trans (pairExp_le_uniqAdv _ _ _ hl ..))⟩,
    fun x₀ x₁ hx => ⟨fun sk y => ((C.seeding N).lift (rightAt encD tag x₀ δ i sk y)).subst β.read, ?_, ?_⟩,
    fun D hD => ⟨fun sk k => ((C.seeding N).lift (redeems W encD tag sk k)).subst β.read, ?_, ?_⟩⟩⟩
  · exact ⟨(hashes_answerTwice hk (qb_guessing fun _ _ _ => hc ..) fun _ _ => hc ..).mono (by norm_num),
      calls_answerTwice ..⟩
  · refine ⟨(hashes_answerSwap hk (qb_guessing fun _ _ _ => hc ..) (fun _ _ => hc ..)
      fun _ _ => qb_read β hs.card (qb_rightAt ..)).mono ?_, calls_answerSwap ..⟩
    change _ + (_ + (_ + _ * (3 * (P.nMain + 6)))) ≤ _
    omega
  · exact (mul_le_mul_right (hp δ i hi tag x₀ x₁ _ (by simp)) _).trans
      (le_batchAdv_swap hM (by simp) hl hx (lt_inputs x₀ i) fun O => swap_won (β.eval_read O) F.sup F.noWrap
        hB F.req encD_injective (L O) (made_fullKey F) ha h1 hu hpat x₀ x₁)
  · exact ⟨(hashes_answerUnlink hk (qb_guessing fun _ _ _ => hc ..) (fun _ _ => hc ..)
      fun _ _ => qb_read β hs.card (qb_redeems ..)).mono (by norm_num), calls_answerUnlink ..⟩
  · refine le_trans (mul_le_mul_right ?_ _) (le_unlinkProb hM (by simp) hl rfl i.2 fun O =>
      unlink_won (β.eval_read O) F.sup F.noWrap hB F.req encD_injective (L O) (made_fullKey F) ha h1 hpat
        F.ok.input hD)
    have one : ∀ {α} {q : PMF α} {f : α → PMF Bool}, (∀ a ∈ q.support, p ≤ f a true) → p ≤ q.bind f true :=
      fun {α q f} h => by
        rw [PMF.bind_apply]
        refine le_trans (by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]) (ENNReal.tsum_le_tsum
          (f := fun a => q a * p) fun a => ?_)
        by_cases e : a ∈ q.support
        · exact mul_le_mul_right (h a e) _
        · simp [(PMF.apply_eq_zero_iff ..).2 e]
    simp only [Model.hon_bind, Model.hon_coin, Model.run_coin_bind]
    refine one fun xs h => one fun xs' h' => ?_
    obtain ⟨x, rfl⟩ := draws_inputs hD h
    obtain ⟨x', rfl⟩ := draws_inputs hD h'
    simp only [distinct₂, Function.partialInv_left (inputs_inj F)]
    exact hp δ i hi tag x' x _ (by simp)

theorem moveLinks {j} (hj : δ j = 1) : MoveLinks W Good β fin M i j ((Fintype.card Γ : ℝ≥0∞)⁻¹ * p) := by
  intro lim tag x₀ x₁ hl hx e
  have hk := qb_read β hs.card (c := publish _ W (fullKey _)) (hs.full.map _)
  have hc := fun tag δ pat sk req => qb_read β hs.card (qb_cheat (Z := C.seeding N) (W := W) tag δ pat sk req)
  obtain ⟨_, _, hB⟩ := F.bounded
  have := hs.main
  refine ⟨guessing fun sk req b => (cheat _ W tag δ (pat b) sk req).subst β.read,
    fun sk y => ((C.seeding N).lift (rightAt encD tag x₀ δ i sk y)).subst β.read, ?_, ?_⟩
  · refine ⟨(hashes_answerMoved hk (qb_guessing fun _ _ _ => hc ..)
      fun _ _ => qb_read β hs.card (qb_rightAt ..)).mono ?_, calls_answerMoved ..⟩
    change _ + (_ + _ * (3 * (P.nMain + 6))) ≤ _
    omega
  exact (mul_le_mul_right (hp δ i hi tag x₀ x₁ _ (by simp)) _).trans
    (le_batchAdv_moved hM (by simp) hl e (lt_inputs x₀ i)
      ((inputs_get x₁ j).trans (hx ▸ (inputs_get x₀ i).symm)) fun O =>
      moved_won (β.eval_read O) F.sup F.noWrap hB F.req encD_injective
        (runs F β O (val := (C.suite N).checkKey) (fin := fin) id fun _ _ _ => isSome_checkKey F ..)
        (made_fullKey F) ha hu hpat hx hj)

omit hi ha hu hpat

omit hp in
/-- The real Finalize: guess which check slots repeat output `i`. -/
theorem links_root (hp : Completes W Good β (C.suite N).finalize M p) (i) (hl : 1 < P.l) {guess : Γ → _}
    (hc : Covers (C.seeding N) i guess) :
    ShiftLinks W Good β (C.suite N).finalize M ((Fintype.card Γ : ℝ≥0∞)⁻¹ * p) ∧
    ∀ j, j ≠ i → MoveLinks W Good β (C.suite N).finalize M i j ((Fintype.card Γ : ℝ≥0∞)⁻¹ * p) := by
  obtain ⟨u, hu, h1⟩ := exists_root P hl
  have hi : devAt i u i ≠ 1 := fun e => h1 ((devAt_self (P := P) i u).symm.trans e)
  have hpat : ∀ t, ∃ g, P.fold (shifts (devAt i u) (guess g)) =
      pattern (S := C.suite N) ((C.seeding N).sel t) (devAt i u) :=
    fun t => (hc u t).imp fun g e => congrArg P.fold e
  exact ⟨shiftLinks F hs hM hp hi (accepts_finalize (devAt_pow i hu)) unblinds_finalize hpat
      (accepts_finalize fun _ => one_pow _).one,
    fun j hj => moveLinks F hs hM hp hi (accepts_finalize (devAt_pow i hu)) unblinds_finalize hpat
      (Function.update_of_ne hj ..)⟩

omit hp in
/-- A client that ignores the check hash. -/
theorem links_noCheck (hp : Completes W Good β finalizeNoCheck M p) (i) (hl : 1 < P.l) :
    ShiftLinks W Good β finalizeNoCheck M p ∧ ∀ j, j ≠ i → MoveLinks W Good β finalizeNoCheck M i j p := by
  obtain ⟨u, hu, h1⟩ := exists_root P hl
  have hi : devAt i u i ≠ 1 := fun e => h1 ((devAt_self (P := P) i u).symm.trans e)
  have e : (Fintype.card Unit : ℝ≥0∞)⁻¹ * p = p := by simp
  rw [← e]
  exact ⟨shiftLinks F hs hM hp hi (accepts_noCheck (devAt_pow i hu)) unblinds_noCheck (pat := fun _ => 1)
      (fun _ => ⟨(), trivial⟩)
      fun a b c d e f g h i _ => accepts_noCheck (fun _ => one_pow _) a b c d e f g h i trivial,
    fun j hj => moveLinks F hs hM hp hi (accepts_noCheck (devAt_pow i hu)) unblinds_noCheck
      (pat := fun _ => 1) (fun _ => ⟨(), trivial⟩) (Function.update_of_ne hj ..)⟩

end Sylvanite.Witness
