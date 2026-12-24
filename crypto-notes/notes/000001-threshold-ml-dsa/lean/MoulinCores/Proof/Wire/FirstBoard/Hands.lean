import MoulinCores.Proof.Wire.FirstBoard.Hands.Tables

/-! # Deposits are uniform, and the last message under a label completes the sum of the values -/
noncomputable section
namespace MoulinCores.Wire.First.Mid
namespace Hand
open Common Common.KeyOnly Finset Function Classical Algebra
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) {α β : Type} {ε : ℝ}
attribute [-instance] instDecidableEqSum

theorem coupled_and {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {P : α → Prop} (h : ∀ a ∈ μ.support, P a) :
    Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun F F' h1 hF => by
  rw [mean_congr μ (g := F) (g' := fun a => if P a then F a else 0) fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => ?_
  split_ifs with e
  exacts [hF a b ⟨r, e⟩, zero_le]

/-! ## Reads in front -/
def lots (κ ν : Name) : Run R Unit := do
  let _ ← look (.hands (.pool κ.1)); let _ ← look (.hands (.kit κ)); let _ ← look (.hands (.nonce ν)); pure ()
def touch : (x : Bytes ⊕ Post R) → Board R → Run R Unit
  | .inr (.send j l J), B => if B.1.Allows panel C B.2.1.who (.send j l J) then Mid.hidden l.kit >>= fun _ => match l with
      | .open _ v => lots v.kit J.nonce
      | .answer a v e => look (.keys a v e) >>= fun _ => lots v.kit J.nonce
      | _ => pure ()
    else pure ()
  | .inr (.give j y J), B => if B.1.Allows panel C B.2.1.who (.give j y J) then Mid.hidden J.kit >>= fun _ => look (.hands y) >>= fun _ => pure ()
    else pure ()
  | _, _ => pure ()
/-- The message before wrap and lock, where `h` gives the sums of hand pads. -/
def plain (M : Notes R) (J : Job R) (s : Hidden R) (h : p.Party → Places R) (ξ : p.Party → Twin R) (j : p.Party) (l : Label R) (u : l.Msg) : l.Msg :=
  l.gather J.crew j fun O => if (O \ C).erase j ⊆ M.who l then honest panel C C' J s h ξ l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
/-- The board after the message `y`. -/
def after (B : Board R) (j : p.Party) (l : Label R) (J : Job R) (y out : l.Msg) : Board R :=
  (B.1.note (.send j l J) out, noted B.2.1 j l y, keep B.2.2 j l y)
/-- Top and stages read no hand pad. -/
def slim (j : p.Party) (l : Label R) (J : Job R) (B : Board R) : Run R (l.Msg × Board R) :=
  if B.1.Allows panel C B.2.1.who (.send j l J) then do
    let s ← Mid.hidden l.kit; let u ← sample (unif l.Msg)
    let y := plain panel C C' B.2.1 J s 0 0 j l u
    pure (l.shown j y, after B j l J y (l.shown j y))
  else pure (0, B)
def left : Side R
  | .inr (.send j (.top a m) J), B => slim panel C C' j (.top a m) J B
  | .inr (.send j (.stage a s v) J), B => slim panel C C' j (.stage a s v) J B
  | x, B => touch panel C x B >>= fun _ => padSide panel C C' x B
def right : Side R := fun x B => touch panel C x B >>= fun _ => mid panel C C' 0 0 x B

theorem drop_three {γ δ : Type} (g₁ : Run R α) (g₂ : Run R β) (g₃ : Run R γ) {f : α → β → γ → Run R δ} {q : Run R δ} (h : ∀ a b c, f a b c = q) :
    Blur (ν R) (g₁ >>= fun a => g₂ >>= fun b => g₃ >>= fun c => f a b c) q := by
  simp only [h]; exact (Blur.drop _ _).trans ((Blur.drop _ _).trans (Blur.drop _ _))
theorem blur_left (x : Bytes ⊕ Post R) (B : Board R) : Blur (ν R) (padSide panel C C' x B) (left panel C C' x B) := by
  rcases x with z | _ | z | ⟨j, l, J⟩ | _ | _
  iterate 3 exact (Blur.drop _ _).symm
  · rcases l with _ | _ | _ | _
    iterate 2
      simp only [padSide, side, left, slim]
      split_ifs
      · simp only [terms, cover, map_bind, bind_assoc, bind_map_left, pure_bind, map_pure]
        exact drop_three _ _ _ fun _ _ _ => rfl
      · exact .refl _
    all_goals exact (Blur.drop _ _).symm
  all_goals exact (Blur.drop _ _).symm

/-! ## The last message under a label -/
variable {panel C C'} (F : Fine (R := R) panel C C' ε) (M : Notes R) (J : Job R) (s : Hidden R) (j : p.Party)
include F
omit F in
theorem less (l : Label R) (O : Finset p.Party) {x y : l.Msg} (h : x + known panel C C' J.crew J.named l O = y) :
    x - ∑ i ∈ (O \ C).erase j, M.sent l i = y - rest panel C C' M J l O {j} := by
  rw [← h, rest, sdiff_singleton_eq_erase]; abel
theorem plain_top (a : Name) (m : Bytes) (u) : plain panel C C' M J s 0 0 j (.top a m) u =
    (Label.top (R := R) a m).gather J.crew j fun O => if (O \ C).erase j ⊆ M.who (.top a m) then
      R.digitsOf J.fixed.lead J.fixed.arc - rest panel C C' M J (.top a m) O {j} else u := by
  funext e
  simp only [plain, Label.gather, less M J j _ _ (sum_top F J s 0 0 (F.ok.openers J.crew (p.slot e.1)).2 a m)]
theorem plain_stage (a : Name) (n : ℕ) (v : View) (u) (t : p.Party → Tag R)
    (ht : n = p.last → Done C M J j (.stage a p.last v) → t = fun i =>
      trueTag J v.chal (tagKey C' J.named.tagKey s.tagKeys i) - (rest panel C C' M J (.stage a p.last v) (p.signers J.crew) {j}).2.2 i) :
    plain panel C C' M J s 0 0 j (.stage a n v) u =
    (Label.stage (R := R) a n v).gather J.crew j fun O => if (O \ C).erase j ⊆ M.who (.stage a n v) then
      let r := rest panel C C' M J (.stage a n v) O {j}
      (J.base.low v.chal - r.1, J.base.masked v.chal - r.2.1, fun i => if i ∈ C then trueTag J v.chal (J.named.tagKey i) - r.2.2 i else t i)
      else u := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [plain, Label.gather, less M J j _ _ (sum_stage F J s 0 0 (F.ok.openers J.crew (p.slot i)).2 a n v)]
    split_ifs <;> rfl
  · simp only [plain, Label.gather, less M J j _ _ (sum_stage F J s 0 0 (signers_lt F J.crew) a n v)]
    split_ifs with h₁ h₂
    · subst h₁
      refine Prod.ext rfl (funext fun i => ?_)
      rw [ht rfl h₂]
      simp only [Prod.snd_sub, Pi.sub_apply]
      split_ifs with _ c
      · simp only [tagKey, if_pos (F.sub c)]
      all_goals rfl
    all_goals rfl
variable {J s} {hp dp : p.Party → p.Party → (Lot.pool 0).Msg R} {hk dk : p.Party → p.Party → (Lot.kit 0).Msg R}
  {hn dn : p.Party → p.Party → (Lot.nonce 0).Msg R}
variable (panel C J hp hk hn) in
/-- The sums of the hand pads toward a signer. -/
def toward (j : p.Party) : Places R :=
  let A := (panel J.crew \ p.signers J.crew) \ C; (∑ i ∈ A, hp i j, ∑ i ∈ A, hk i j, ∑ i ∈ A, hn i j)
variable (panel C C' J dp dk dn) in
/-- The sum of all deposits. -/
def summed : Places R :=
  let x (j : p.Party) := products C' (panel J.crew) J.named (blank J.named) 0 j; let A := panel J.crew \ p.signers J.crew
  (∑ j ∈ A, if j ∈ C then (x j).part (.pool 0) else dp j j, ∑ j ∈ A, if j ∈ C then (x j).part (.kit 0) else dk j j,
    ∑ j ∈ A, if j ∈ C then (x j).part (.nonce 0) else dn j j)
theorem summed_eq (lp : Link panel C C' J s (.pool 0) hp dp) (lk : Link panel C C' J s (.kit 0) hk dk) (ln : Link panel C C' J s (.nonce 0) hn dn) :
    summed panel C C' J dp dk dn = ∑ i ∈ panel J.crew \ p.signers J.crew, places (products C' (panel J.crew) J.named s J.base.values i) +
      ∑ i ∈ crowd C J, toward panel C J hp hk hn i := by
  have one (y : Lot) {h d : p.Party → p.Party → y.Msg R} (l : Link panel C C' J s y h d) :
      ∑ j ∈ panel J.crew \ p.signers J.crew, (if j ∈ C then (products C' (panel J.crew) J.named (blank J.named) 0 j).part y else d j j) =
        ∑ j ∈ panel J.crew \ p.signers J.crew, part panel C' J s j y + ∑ i ∈ crowd C J, ∑ j ∈ (panel J.crew \ p.signers J.crew) \ C, h j i := by
    rw [sum_comm, ← sum_honest (C := C) (panel J.crew \ p.signers J.crew), ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with c
    · rw [add_zero, products_mem F (F.sub c) _ _ _ s _ J.base.values]; rfl
    · exact l j (mem_sdiff.2 ⟨hj, c⟩)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum]
  exacts [one _ lp, one _ lk, one _ ln]

/-! ## The two boards, step by step -/
omit F
def Fair (B : Board R) : Prop := (∀ z, B.2.1.set z = none) ∧ ∀ a v J, B.1.jobs (.open a v) = some J → J.kit = v.kit
variable (panel C C') in
def Inv (u u' : Board R × Tab (V R)) : Prop := u.1 = u'.1 ∧ Fair u.1 ∧ Rel panel C C' u.1.1.lots u.2 u'.2
variable (panel C C') in
abbrev Step (r r' : (α × Board R) × Tab (V R)) : Prop := r.1.1 = r'.1.1 ∧ Inv panel C C' (r.1.2, r.2) (r'.1.2, r'.2)
theorem quiet {L : Lot → Option (Job R)} {T T' : Tab (V R)} (h : Rel panel C C' L T T') {q : Run R β} (hq : Quiet q) (g : β → α × Board R)
    (hg : ∀ b, Fair (g b).2 ∧ (g b).2.1.lots = L) :
    Coupled (Step panel C C') 1 0 (lawWith (ro (ν R)) (g <$> q) T) (lawWith (ro (ν R)) (g <$> q) T') := by
  rw [lawWith_map, lawWith_map]
  refine Coupled.map ((hq.run h).mono ?_ le_rfl le_rfl)
  rintro ⟨b, U⟩ ⟨_, U'⟩ ⟨rfl, k, -⟩
  exact ⟨rfl, rfl, (hg b).1, (hg b).2.symm ▸ k⟩
theorem quiet_hidden (κ : Name) : Quiet (Mid.hidden (R := R) κ) := ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
theorem hidden_step {L : Lot → Option (Job R)} {T T' : Tab (V R)} (h : Rel panel C C' L T T') (κ : Name) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Rel panel C C' L r.2 r'.2 ∧ Grows T r.2) ∧ Has r.2 κ r.1) 1 0
      (lawWith (ro (ν R)) (Mid.hidden κ) T) (lawWith (ro (ν R)) (Mid.hidden κ) T') := coupled_and ((quiet_hidden κ).run h) (has_hidden κ T)
theorem read_mono (B : Record R) (J : Job R) (ys : List Lot) (y : Lot) (J' : Job R) (h : B.lots y = some J') : (B.read J ys).lots y = some J' := by
  simp only [Record.read, h]; split_ifs <;> rfl
theorem agree_self (J : Job R) (y : Lot) : J.Agree J y := by cases y <;> simp [Job.Agree]
theorem read_fits {B : Record R} {J : Job R} {y : Lot} (h : B.Fits J y) (ys : List Lot) (J' : Job R) (e : (B.read J ys).lots y = some J') :
    J.Agree J' y := by
  rcases k : B.lots y with _ | J₀
  · simp only [Record.read, k] at e
    split_ifs at e
    cases e; exact agree_self ..
  · rw [read_mono B J ys y J₀ k] at e; cases e; exact h _ k
theorem read_mem (B : Record R) (J : Job R) {ys : List Lot} {y : Lot} (h : y ∈ ys) : (B.read J ys).lots y ≠ none := by simp [Record.read, h]
theorem note_lots (B : Record R) (j l J out) : (B.note (.send j l J) out).lots = (B.read J (Record.lotsOf J l)).lots := by
  cases l <;> simp only [Record.note] <;> (try split_ifs) <;> rfl
theorem fair_after {B : Board R} (h : Fair B) {j l J} (ok : B.1.Allows panel C B.2.1.who (.send j l J)) (y out) : Fair (after B j l J y out) := by
  refine ⟨h.1, fun a v J' e => ?_⟩
  have : (B.1.note (.send j l J) out).jobs = update B.1.jobs l (some J) := by
    cases l <;> simp only [Record.note] <;> (try split_ifs) <;> rfl
  rw [after, this] at e
  by_cases k : Label.open a v = l
  · subst k; rw [update_self] at e; cases e; exact ok.2.2.2.2.2.1
  · rw [update_of_ne k] at e; exact h.2 a v J' e
/-- The cells of the three lots of a job stand on both sides. -/
structure Ready (J : Job R) (s : Hidden R) (T T' : Tab (V R)) (hp dp : p.Party → p.Party → (Lot.pool 0).Msg R)
    (hk dk : p.Party → p.Party → (Lot.kit 0).Msg R) (hn dn : p.Party → p.Party → (Lot.nonce 0).Msg R) : Prop where
  (p₁ : T (.inr (.hands (.pool J.kit.1))) = some hp) (k₁ : T (.inr (.hands (.kit J.kit))) = some hk) (n₁ : T (.inr (.hands (.nonce J.nonce))) = some hn)
  (p₂ : T' (.inr (.hands (.pool J.kit.1))) = some dp) (k₂ : T' (.inr (.hands (.kit J.kit))) = some dk) (n₂ : T' (.inr (.hands (.nonce J.nonce))) = some dn)
  (lp : Link panel C C' J s (.pool 0) hp dp) (lk : Link panel C C' J s (.kit 0) hk dk) (ln : Link panel C C' J s (.nonce 0) hn dn)
theorem lots_step {B : Record R} {T T' : Tab (V R)} {ys} (e : ys = [.pool J.kit.1, .kit J.kit, .nonce J.nonce]) (fits : ∀ y ∈ ys, B.Fits J y)
    (h : Rel panel C C' (B.read J ys).lots T T') (b : Has T J.kit s) (ne : (crowd C J).Nonempty) :
    Coupled (fun r r' => Rel panel C C' (B.read J ys).lots r.2 r'.2 ∧ Grows T r.2 ∧
        ∃ hp dp hk dk hn dn, Ready (panel := panel) (C := C) (C' := C') J s r.2 r'.2 hp dp hk dk hn dn) 1 0
      (lawWith (ro (ν R)) (lots J.kit J.nonce) T) (lawWith (ro (ν R)) (lots J.kit J.nonce) T') := by
  have m₀ : Lot.pool J.kit.1 ∈ ys := by simp [e]
  have step {y} (m : y ∈ ys) (n : Names J y) {U U'} (h : Rel panel C C' (B.read J ys).lots U U') (g : Grows T U) :=
    lot_step h ⟨read_fits (fits y m) ys, read_fits (fits _ m₀) ys, n⟩ (read_mem B J m) (read_mem B J m₀) (b.grow g) ne
  simp only [lots, lawWith_seq]
  refine coupled_seq (step m₀ rfl h fun _ _ e => e) ?_
  rintro ⟨hp, T₁⟩ ⟨dp, T₁'⟩ ⟨lp, p₁, p₂, h, g₁, -⟩
  refine coupled_seq (step (y := .kit J.kit) (by simp [e]) rfl h g₁) ?_
  rintro ⟨hk, T₂⟩ ⟨dk, T₂'⟩ ⟨lk, k₁, k₂, h, g₂, g₂'⟩
  refine coupled_seq (step (y := .nonce J.nonce) (by simp [e]) rfl h (g₁.trans g₂)) ?_
  rintro ⟨hn, T₃⟩ ⟨dn, T₃'⟩ ⟨ln, n₁, n₂, h, g₃, g₃'⟩
  exact Coupled.pure ⟨h, (g₁.trans g₂).trans g₃, hp, dp, hk, dk, hn, dn, g₃ _ _ (g₂ _ _ p₁), g₃ _ _ k₁, n₁, g₃' _ _ (g₂' _ _ p₂), g₃' _ _ k₂, n₂, lp, lk, ln⟩
theorem sums_drawn {T T' : Tab (V R)} (r : Ready (panel := panel) (C := C) (C' := C') J s T T' hp dp hk dk hn dn) :
    lawWith (ro (ν R)) (sums panel C C' J) T' = .pure ((summed panel C C' J dp dk dn).join, T') := by
  simp only [sums, aid, deposit, lawWith_seq, lawWith_map, look_drawn r.p₂, look_drawn r.k₂, look_drawn r.n₂, PMF.pure_map, PMF.pure_bind, lawWith_pure]
  rfl
def Keys (T : Tab (V R)) : Label R → (p.Party → Twin R) → Prop
  | .answer a v e, ξ => T (.inr (.keys a v e)) = some ξ
  | _, ξ => ξ = 0
theorem terms_drawn {T T' : Tab (V R)} (r : Ready (panel := panel) (C := C) (C' := C') J s T T' hp dp hk dk hn dn) (b : Has T J.kit s)
    {l : Label R} (e : l.kit = J.kit) {ξ : p.Party → Twin R} (k : Keys T l ξ) :
    lawWith (ro (ν R)) (terms panel C C' J l) T = .pure ((fun i => term panel C' J.crew J.named s J.base.values (J.noise i)
      (toward panel C J hp hk hn i).join (ξ i) i l, ξ), T) := by
  have p₁ : T (.inr (.hands (.pool l.kit.1))) = some hp := by rw [← r.p₁]; congr 3 <;> rw [e]
  have k₁ : T (.inr (.hands (.kit l.kit))) = some hk := by rw [← r.k₁]; congr 3 <;> rw [e]
  rw [← e] at b
  simp only [terms, lawWith_seq, lawWith_map, look_drawn p₁, look_drawn k₁, look_drawn r.n₁, PMF.pure_map, PMF.pure_bind]
  cases l with
  | answer a v e' => simp only [look_drawn (z := .keys a v e') k, PMF.pure_bind, hidden_drawn b, lawWith_pure]; rfl
  | _ => cases k; simp only [PMF.pure_bind, hidden_drawn b, lawWith_pure]; rfl
theorem quiet_cover (c : p.Crew) (ξ : Twin R) (j : p.Party) (l : Label R) (m : l.Msg) : Quiet (cover c ξ j l m : Run R _) := by
  cases l with
  | answer a v e => exact ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
  | _ => trivial

theorem sim (F : Fine (R := R) panel C C' ε) :
    Sim (Inv panel C C') (under (ro (ν R)) (left panel C C')) (under (ro (ν R)) (right panel C C')) := by
  rintro x ⟨B, T⟩ ⟨_, T'⟩ ⟨rfl, fair, h⟩
  dsimp only at fair h
  refine Coupled.map ?_
  show Coupled (Step panel C C') 1 0 _ _
  have same : Inv panel C C' (B, T) (B, T') := ⟨rfl, fair, h⟩
  rcases x with z | ⟨a, y⟩ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, reply⟩
  · exact quiet h (q := call (R := V R) (.inl (.inl z))) ⟨by simp, fun _ => trivial⟩ (·, B) fun _ => ⟨fair, rfl⟩
  · simp only [left, right, touch, padSide, mid, side, pure_bind]
    split_ifs
    · exact Coupled.pure ⟨rfl, rfl, fair, h⟩
    · exact Coupled.pure ⟨rfl, same⟩
  · simp only [left, right, touch, padSide, mid, side, pure_bind, fair.1, Option.elim, Functor.map_map]
    split_ifs
    · exact quiet h (q := look (.hash z)) ⟨by simp, fun _ => trivial⟩ _ fun _ => ⟨fair, rfl⟩
    · exact Coupled.pure ⟨rfl, same⟩
  · by_cases ok : B.1.Allows panel C B.2.1.who (.send j l J)
    swap
    · cases l <;> simp only [left, right, slim, touch, padSide, mid, side, pure_bind, if_neg ok] <;> exact Coupled.pure ⟨rfl, same⟩
    obtain ⟨Rc, M, kept⟩ := B
    have ends (y out : l.Msg) := fair_after fair ok y out
    replace h := h.mono (read_mono Rc J (Record.lotsOf J l))
    have ne : (crowd C J).Nonempty := ⟨j, ok.1⟩
    cases l with
    | top a m =>
      simp only [left, right, slim, touch, mid, side, if_pos ok, bind_assoc, pure_bind, lawWith_seq _ (Mid.hidden _)]
      refine coupled_seq (hidden_step h _) ?_
      rintro ⟨s, U⟩ ⟨_, U'⟩ ⟨⟨rfl, h, -⟩, -⟩
      simp only [plain_top F, bind_pure_comp, lawWith_map, lawWith_sample, top, PMF.monad_map_eq_map, PMF.map_comp]
      exact coupled_maps _ fun u _ => ⟨rfl, rfl, ends _ _, h⟩
    | stage a n v =>
      simp only [left, right, slim, touch, mid, side, if_pos ok, bind_assoc, pure_bind, lawWith_seq _ (Mid.hidden _)]
      refine coupled_seq (hidden_step h _) ?_
      rintro ⟨s, U⟩ ⟨_, U'⟩ ⟨⟨rfl, h, -⟩, has⟩
      simp only [stage, map_bind, map_pure, lawWith_sample_seq]
      refine coupled_binds _ fun u _ => ?_
      have h' : Rel panel C C' (Rc.note (.send j (.stage a n v) J) 0).lots U U' := by rwa [note_lots]
      split_ifs with c
      · simp only [toHonest, lawWith_seq, lawWith_map, look_drawn (h.has has).2.1, PMF.pure_map, PMF.pure_bind]
        rw [plain_stage F M J s j a n v u _ fun _ _ => rfl]
        exact Coupled.pure ⟨rfl, rfl, ends _ _, h'⟩
      · rw [pure_bind, plain_stage F M J s j a n v u u.2.2 fun e d => (c ⟨e, d⟩).elim]
        exact Coupled.pure ⟨rfl, rfl, ends _ _, h'⟩
    | «open» a v =>
      have e : v.kit = J.kit := ok.2.2.2.2.2.1.symm
      simp only [left, right, touch, if_pos ok, bind_assoc, Label.kit, e, lawWith_seq _ (Mid.hidden _), lawWith_seq _ (lots _ _)]
      refine coupled_seq (hidden_step h _) ?_
      rintro ⟨s, U⟩ ⟨_, U'⟩ ⟨⟨rfl, h, -⟩, has⟩
      refine coupled_seq (lots_step rfl ok.2.2.2.2.1 h has ne) ?_
      rintro ⟨_, W⟩ ⟨_, W'⟩ ⟨h, g, hp, dp, hk, dk, hn, dn, r⟩
      replace has := has.grow g
      simp only [padSide, mid, side, if_pos ok, map_bind, lawWith_seq _ (terms ..), terms_drawn r has (l := .open a v) e (ξ := 0) rfl,
        PMF.pure_bind, «open», lawWith_sample_seq, cover, pure_bind, map_pure]
      refine coupled_binds _ fun u _ => ?_
      have t := less M J j _ _ (sum_open F 0 (summed_eq F r.lp r.lk r.ln) a v)
      by_cases c : Done C M J j (.open a v)
      · simp only [c, and_self, if_true, map_bind, map_pure, lawWith_seq, sums_drawn r, look_drawn (h.has has).1, look_drawn (h.has has).2.2,
          PMF.pure_bind, Label.gather, if_pos (show (p.signers J.crew \ C).erase j ⊆ M.who (.open a v) from c), ← t]
        exact Coupled.pure ⟨rfl, rfl, ends _ _, h⟩
      · simp only [c, and_false, if_false, map_pure, Label.gather, if_neg (show ¬ (p.signers J.crew \ C).erase j ⊆ M.who (.open a v) from c)]
        exact Coupled.pure ⟨rfl, rfl, ends _ _, h⟩
    | answer a v e' =>
      have e : v.kit = J.kit := (fair.2 a v J ok.2.2.2.2.2.2.1).symm
      simp only [left, right, touch, if_pos ok, bind_assoc, Label.kit, e, lawWith_seq _ (Mid.hidden _), lawWith_seq _ (lots _ _),
        lawWith_seq _ (look (.keys ..))]
      refine coupled_seq (hidden_step h _) ?_
      rintro ⟨s, U⟩ ⟨_, U'⟩ ⟨⟨rfl, h, -⟩, has⟩
      refine coupled_seq (coupled_and (Quiet.run (q := look (.keys a v e')) ⟨by simp, fun _ => trivial⟩ h)
        (P := fun r => r.2 (.inr (.keys a v e')) = some r.1) fun r hr => ?_) ?_
      · rw [look, lawWith_call] at hr
        rw [(mem_ro _ hr).1]; exact update_self ..
      rintro ⟨ξ, U₁⟩ ⟨_, U₁'⟩ ⟨⟨rfl, h, g₀⟩, key⟩
      refine coupled_seq (lots_step rfl ok.2.2.2.2.1 h (has.grow g₀) ne) ?_
      rintro ⟨_, W⟩ ⟨_, W'⟩ ⟨h, g, hp, dp, hk, dk, hn, dn, r⟩
      replace has := (has.grow g₀).grow g
      replace key := g _ _ key
      have key' : W' (.inr (.keys a v e')) = some ξ := (h.1 _ (by simp)).trans key
      have t := sum_answer F ξ (summed_eq F r.lp r.lk r.ln) a v e'
      have inn (u) : lawWith (ro (ν R)) (inner panel C C' 0 M j a v e' J ξ u) W' =
          .pure (plain panel C C' M J s (toward panel C J hp hk hn) ξ j (.answer a v e') u, W') := by
        by_cases c : Done C M J j (.answer a v e')
        · simp only [inner, if_pos c, if_true, lawWith_seq, sums_drawn r, look_drawn (h.has has).1, PMF.pure_bind, lawWith_pure, plain, Label.gather,
            if_pos (show (p.signers J.crew \ C).erase j ⊆ M.who (.answer a v e') from c), pack]
          rw [less (panel := panel) (C' := C') M J j (.answer a v e') (p.signers J.crew) rfl]
          refine congrArg (fun y => PMF.pure (y, W')) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
          · dsimp only
            split_ifs with hi
            · rw [← t.1 i hi]; rfl
            · rfl
          · dsimp only
            split_ifs with hi
            · rw [← t.1 i hi]; rfl
            · rfl
          · dsimp only
            rw [← t.2]; rfl
        · simp only [inner, if_neg c, lawWith_pure, plain, Label.gather,
            if_neg (show ¬ (p.signers J.crew \ C).erase j ⊆ M.who (.answer a v e') from c), pack]
      simp only [padSide, mid, side, if_pos ok, map_bind, lawWith_seq _ (terms ..), terms_drawn r has (l := .answer a v e') e key,
        PMF.pure_bind, answer, lawWith_seq _ (look (.keys ..)), look_drawn key', lawWith_sample_seq, Nat.zero_le, if_true,
        lawWith_seq _ (inner ..), inn, map_pure]
      refine coupled_binds _ fun u _ => ?_
      simp only [bind_pure_comp]
      exact quiet h (quiet_cover ..) _ fun _ => ⟨ends _ _, rfl⟩
  · by_cases ok : B.1.Allows panel C B.2.1.who (.give j y J)
    swap
    · simp only [left, right, touch, padSide, mid, side, pure_bind, if_neg ok]; exact Coupled.pure ⟨rfl, same⟩
    replace h := h.mono (read_mono B.1 J [.pool J.kit.1, y])
    have ne : (crowd C J).Nonempty := by
      have := signers_lt F J.crew
      have := card_le_card F.sub
      have := F.card
      exact sdiff_nonempty.2 fun k => by have := card_le_card k; omega
    simp only [left, right, touch, if_pos ok, bind_assoc, pure_bind, lawWith_seq _ (Mid.hidden _), lawWith_seq _ (look (.hands _))]
    refine coupled_seq (hidden_step h _) ?_
    rintro ⟨s, U⟩ ⟨_, U'⟩ ⟨⟨rfl, h, -⟩, has⟩
    refine coupled_seq (lot_step h ⟨read_fits ok.2.2.2.1 _, read_fits ok.2.2.1 _, by cases y <;> exact ok.2.2.2.2⟩ (read_mem _ _ (by simp))
      (read_mem _ _ (by simp)) has ne) ?_
    rintro ⟨x, W⟩ ⟨d, W'⟩ ⟨l, e₁, e₂, h, g, -⟩
    simp only [padSide, mid, side, if_pos ok, deposit, map_bind, map_pure, lawWith_seq, lawWith_map, look_drawn e₁, look_drawn e₂,
      hidden_drawn (has.grow g), PMF.pure_bind, PMF.pure_map]
    exact Coupled.pure ⟨(l j ok.1).symm, rfl, fair, h⟩
  · simp only [left, right, touch, padSide, mid, side, pure_bind, test, trueTest, Functor.map_map]
    split_ifs
    · exact quiet h (q := look .tagKeys) ⟨by simp, fun _ => trivial⟩ _ fun _ => ⟨fair, rfl⟩
    · exact Coupled.pure ⟨rfl, same⟩

end Hand
theorem hands {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}
    (F : Fine (R := R) panel C C' ε) : Hands (R := R) panel C C' := fun D =>
  (((Blur.run (Hand.blur_left panel C C') _ _).trans ((Hand.sim F).under
    ⟨rfl, ⟨fun _ => rfl, fun _ _ _ e => by cases e⟩, fun _ _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩)).trans
    (Blur.run (fun _ _ => Blur.drop _ _) _ _)) Prop D Common.ind Common.ind_le_one

end MoulinCores.Wire.First.Mid
