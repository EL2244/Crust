import Nunatak.Engine.Keygen.Proof.Wire.Ends
/-! # What `toLink` keeps of a run

The notes of `toLink` follow the run (`Match`), and give the heads that an honest party expects of the corrupt one. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids Honest
variable {G : FieldQ} {κ : Kem} {Yb σ : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party)
  (T : (x : Call G κ) → x.Reply) (U : PrfCall (ℕ × Str64) → Rec G Yb L) (k : ℕ)

/-- The note `n` and the bytes `S` follow the run `r`. -/
structure Match (r : Run G κ (Yb × Link L)) (S : Wires) (n : Note G κ) : Prop where
  placed : Placed r
  roles : n.roles = r.roles
  shown : n.shown = S
  stage : ∀ i, i ≠ c → n.stage i = (r.party i).stage ∧ n.stopped i = (r.party i).stopped
  seen : ∀ ρ i, i ≠ c → n.seen ρ i = r.sent ρ i c
  gave : ∀ ρ i, 2 ≤ ρ → i ≠ c → n.gave ρ i = (r.party i).got ρ c
  quiet : ∀ ρ i, i ≠ c → (r.party i).stage ≤ ρ + 1 → (r.party i).got ρ c = none
  told : ∀ i, i ≠ c → ¬ (r.party i).stopped → 3 ≤ (r.party i).stage →
    Gave (Fix F c T U k) (r.party i) ((r.party i).stage - 1) (r.sent ((r.party i).stage - 1) i)
  dealt : ∀ i, i ≠ c → ¬ (r.party i).stopped → 3 ≤ (r.party i).stage → (r.party i).role = 0 →
    ∃ hd o lv, r.sent 2 i (r.roles 2) = some (.body hd (.dealt o lv)) ∧ Sound.Ok (Fix F c T U k) (r.party i).dealtTwoAtD o
variable {F c T U k} {r : Run G κ (Yb × Link L)} {S : Wires} {n : Note G κ} {i : Party}
theorem Match.stop (h : Match F c T U k r S n) (i : Party) (s : ℕ) (Tb : Tables G (Yb × Link L)) :
    Match F c T U k (Run.after { r with tables := Tb } i s none) S { n with stopped := update n.stopped i true } := by
  have mine : (Run.after { r with tables := Tb } i s none).party i = (r.party i).stop := update_self ..
  have theirs {j : Party} (a : j ≠ i) : (Run.after { r with tables := Tb } i s none).party j = r.party j := update_of_ne a ..
  refine ⟨h.placed.stop i s Tb, h.roles, h.shown, fun j hj => ?_, h.seen, fun ρ j l hj => ?_, fun ρ j hj => ?_, fun j hj => ?_,
    fun j hj => ?_⟩ <;> by_cases a : j = i
  · rw [a, mine]; exact ⟨(h.stage i (a ▸ hj)).1, update_self ..⟩
  · rw [theirs a]; exact ⟨(h.stage j hj).1, (update_of_ne a ..).trans (h.stage j hj).2⟩
  · rw [a, mine]; exact h.gave ρ i l (a ▸ hj)
  · rw [theirs a]; exact h.gave ρ j l hj
  · rw [a, mine]; exact h.quiet ρ i (a ▸ hj)
  · rw [theirs a]; exact h.quiet ρ j hj
  · rw [a, mine]; exact fun x => absurd rfl x
  · rw [theirs a]; exact h.told j hj
  · rw [a, mine]; exact fun x => absurd rfl x
  · rw [theirs a]; exact h.dealt j hj
theorem dealtTwoAtD_congr {st st' : PState G κ} (e₁ : st'.roles = st.roles) (e₂ : st'.sid = st.sid) (e₃ : st'.keys = st.keys) :
    st'.dealtTwoAtD = st.dealtTwoAtD := by
  cases st; cases st'; cases e₁; cases e₂; cases e₃; rfl
theorem Match.step (h : Match F c T U k r S n) (hi : i ≠ c) (Tb : Tables G (Yb × Link L)) {ib : Outbox G κ} {x}
    (ok : StepOk F c T U k (r.party i) ib x) (o : Option Bytes) :
    Match F c T U k (Run.after { r with tables := Tb } i (r.party i).stage (some x))
      (update S (r.party i).stage (update (S (r.party i).stage) i o)) { n with
        stage := update n.stage i ((r.party i).stage + 1)
        seen := update n.seen (r.party i).stage (update (n.seen (r.party i).stage) i (x.1 c))
        gave := update n.gave ((r.party i).stage - 1) (update (n.gave ((r.party i).stage - 1)) i (bodyOf (ib c)))
        shown := update n.shown (r.party i).stage (update (n.shown (r.party i).stage) i o) } := by
  generalize hs : (r.party i).stage = s
  have mine : (Run.after { r with tables := Tb } i s (some x)).party i = x.2 := update_self ..
  have theirs {j : Party} (a : j ≠ i) : (Run.after { r with tables := Tb } i s (some x)).party j = r.party j := update_of_ne a ..
  have out : (Run.after { r with tables := Tb } i s (some x)).sent s i = x.1 := by simp only [Run.after, update_self]
  have old {ρ : ℕ} {j : Party} (a : ρ ≠ s ∨ j ≠ i) : (Run.after { r with tables := Tb } i s (some x)).sent ρ j = r.sent ρ j := by
    by_cases b : ρ = s
    · simp only [Run.after, b, update_self, update_of_ne (a.resolve_left (not_not.2 b))]
    · simp only [Run.after, update_of_ne b]
  have got {ρ : ℕ} (a : ρ + 1 ≠ s) : x.2.got ρ = (r.party i).got ρ := by
    by_cases b : (r.party i).stage ≤ 2
    · rw [ok.early b]
    · exact (ok.late (by omega)).2.2.2 ρ (hs ▸ a)
  have st : x.2.stage = s + 1 := hs ▸ ok.stage
  refine ⟨h.placed.step s Tb ok, h.roles, by rw [← h.shown], fun j hj => ?_, fun ρ j hj => ?_, fun ρ j l hj => ?_,
    fun ρ j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> by_cases a : j = i
  · rw [a, mine]; exact ⟨(update_self ..).trans st.symm, (h.stage i hi).2.trans ok.base.2.2.2.symm⟩
  · rw [theirs a]; exact ⟨(update_of_ne a ..).trans (h.stage j hj).1, (h.stage j hj).2⟩
  · by_cases b : ρ = s
    · simp only [a, b, update_self, out]
    · simp only [update_of_ne b, old (.inl b), h.seen ρ j hj]
  · rw [old (.inr a), ← h.seen ρ j hj]
    by_cases b : ρ = s <;> simp [b, a]
  · rw [a, mine]
    by_cases b : ρ = s - 1
    · obtain ⟨-, t₁, t₂⟩ := (ok.late (by omega)).2.2.1 c (by rw [(h.placed i).1]; exact hi.symm)
      simp only [b, update_self]
      rw [hs] at t₁ t₂
      cases e : ib c with
      | none => rw [t₁ e, h.quiet _ i hi (by omega)]; rfl
      | some m => obtain ⟨_, _, rfl, -, g⟩ := t₂ m e; rw [g]; rfl
    · simp only [update_of_ne b, h.gave ρ i l hi, got (show ρ + 1 ≠ s by omega)]
  · rw [theirs a, ← h.gave ρ j l hj]
    by_cases b : ρ = s - 1 <;> simp [b, a]
  · rw [a, mine, st]
    exact fun l => by rw [got (by omega), h.quiet ρ i hi (by omega)]
  · rw [theirs a]; exact h.quiet ρ j hj
  · rw [a, mine, st, Nat.add_sub_cancel, out]
    exact fun _ l => hs ▸ ok.gave (by omega)
  · rw [theirs a, old (.inr a)]; exact h.told j hj
  · rw [a, mine, st, ok.base.2.2.2]
    intro live l ro
    replace ro : (r.party i).role = 0 := by unfold PState.role at ro ⊢; rwa [ok.base.1, ok.base.2.1] at ro
    by_cases b : s = 2
    · obtain ⟨hd, o, lv, e, d⟩ := ok.dealt (hs.trans b) ro
      subst b
      exact ⟨hd, o, lv, by rw [out]; rwa [(h.placed i).2] at e, d⟩
    · obtain ⟨hd, o, lv, e, d⟩ := h.dealt i hi live (by omega) ro
      obtain ⟨l₁, l₂, -⟩ := ok.late (by omega)
      exact ⟨hd, o, lv, by rw [old (.inl (Ne.symm b))]; exact e, dealtTwoAtD_congr ok.base.2.1 l₁ l₂ ▸ d⟩
  · rw [theirs a, old (.inr a)]; exact h.dealt j hj

theorem third_roles (ρ : Roles) {a b d : Role} (h₁ : a ≠ b) (h₂ : d ≠ a) (h₃ : d ≠ b) : third (ρ a) (ρ b) = ρ d := by
  have : ∀ x y z : Party, x ≠ y → z ≠ x → z ≠ y → third x y = z := by decide
  exact this _ _ _ (ρ.injective.ne h₁) (ρ.injective.ne h₂) (ρ.injective.ne h₃)
theorem final_due {ρ : ℕ} {a b : Role} {p : Fin 3} (ne : a ≠ b) (h : finalOf ρ a b = some p) :
    dueAt ρ b a ∧ finalOf ρ b a = some p := by
  have : ρ = 3 ∨ ρ = 4 := by unfold finalOf at h; split_ifs at h <;> simp_all
  rcases this with rfl | rfl <;> revert a b p <;> decide
/-- The digests in the heads of a message, if a final is due. -/
def noted : Option (Fin 3) → Option (Msg G κ) → Option (Option (Fin 6 → Str64))
  | none, _ => some none
  | some _, some (.body hd _) => some hd.2
  | some _, _ => none
omit [Fintype Yb] [Nonempty Yb] in
theorem expected_def (l : Str64 × Str32) (ρ : ℕ) (b : Body G) : expected F c n l ρ i b = (do
    let a := n.roles.symm c
    let v := (F l.2 (.inr l.1)).2
    let dealt : Option Dealt := if a = 1 then some v.dealt else match n.seen 2 i with
      | some (.body _ (.dealt o _)) => some o
      | _ => none
    let δ : Option (Option Str64) ←
      if a = 0 then pure (some none)
      else if i = n.roles 0 then dealt.elim (pure none) fun o => (some ∘ some) <$> askOracle (.digest v.held (.held o))
      else pure (((if ρ = a + 1 then some b else n.gave (a + 1) i).bind Body.head).map some)
    pure (δ.bind fun δ => (noted (finalOf ρ a (n.roles.symm i)) (n.seen ρ i)).map (δ, ·))) := rfl
/-- **The heads from the notes** are those that the honest party forms. -/
theorem expected_eq (h : Match F c T U k r S n) (hi : i ≠ c) (live : ¬ (r.party i).stopped) (h3 : 3 ≤ (r.party i).stage)
    {H : (x : Call G κ ⊕ Keygen.Ask G κ (Yb × Link L)) → σ → PMF (Two Call.Reply Keygen.Ask.Reply x × σ)} {u : σ}
    (hO : ∀ x, lawWith H (askOracle x) u = .pure (T x, u)) (b : Body G) :
    lawWith H (expected F c n ((r.party i).sid, (r.party i).keys (third i c)) ((r.party i).stage - 1) i b) u =
      .pure (headsAt F c T U k (r.party i) ((r.party i).stage - 1) c b, u) := by
  obtain ⟨me, rl⟩ := h.placed i
  have told := h.told i hi live h3 c (by rw [me]; exact hi.symm)
  have dealt := h.dealt i hi live h3
  have gave := fun ρ l => h.gave ρ i l hi
  have seen := fun ρ => h.seen ρ i hi
  generalize (r.party i).stage - 1 = ρ at *
  generalize r.party i = st at *
  have ro : st.role = r.roles.symm i := by rw [PState.role, me, rl]
  have ne : r.roles.symm c ≠ r.roles.symm i := fun e => hi (r.roles.symm.injective e).symm
  have chain : ev (ans F c T U k) (chainOf (st.keep ρ c b) (finalOf ρ (r.roles.symm c) (r.roles.symm i))) =
      noted (finalOf ρ (r.roles.symm c) (r.roles.symm i)) (r.sent ρ i c) := by
    rw [chain_keep]
    cases e : finalOf ρ (r.roles.symm c) (r.roles.symm i) with
    | none => rfl
    | some p =>
      obtain ⟨d, e'⟩ := final_due ne e
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (told.1.2 (by rwa [due_isSome, me, rl]))
      obtain ⟨hd, x, rfl, -, o⟩ := told.2 m hm
      rw [headsTo_eq, ro, rl, e'] at o
      simp only [Sound.ok_bind, Sound.ok_pure] at o
      obtain ⟨_, -, g, o, rfl⟩ := o
      rw [hm]; exact (Calm.chainOf ..).ok.1 o
  rw [headsAt, headsFrom_eq, show (st.keep ρ c b).roles = r.roles from rl, show (st.keep ρ c b).role = _ from ro]
  simp only [expected_def, h.roles, seen, Honest.ev_bind, Honest.ev_pure, ← chain]
  generalize ev (ans F c T U k) (chainOf (st.keep ρ c b) (finalOf ρ (r.roles.symm c) (r.roles.symm i))) = g
  have fin (δ : Option (Option Str64)) (e : ev (ans F c T U k) (deltaOf (st.keep ρ c b) (r.roles.symm c)) = δ) :
      PMF.pure (δ.bind fun δ => g.map (δ, ·), u) = .pure (((ev (ans F c T U k) (deltaOf (st.keep ρ c b) (r.roles.symm c))).bind
        fun δ => g.bind fun a => some (δ, a)), u) := by rw [e]; cases g <;> rfl
  have ro' : (st.keep ρ c b).role = r.roles.symm i := ro
  have nc : third i c ≠ c := (third_facts i c hi).1
  have vals (K : Piece) (e : (st.keep ρ c b).lacker K = third i c) :
      ev (ans F c T U k) ((st.keep ρ c b).values K) = some (F (st.keys (third i c)) (.inr st.sid)).2 := by
    rw [PState.values, e]; exact congrArg some (if_neg nc)
  by_cases a₀ : r.roles.symm c = 0
  · rw [if_pos a₀]; exact fin (some none) (by rw [deltaOf, if_pos a₀]; rfl)
  rw [if_neg a₀]
  by_cases d₀ : i = r.roles 0
  · have r₀ : r.roles.symm i = 0 := by rw [d₀, Equiv.symm_apply_apply]
    rw [if_pos d₀]
    by_cases a₁ : r.roles.symm c = 1
    · have k₁ : (st.keep ρ c b).lacker 0 = third i c := by
        rw [d₀, (Equiv.symm_apply_eq _).1 a₁, third_roles r.roles (d := 2) (by decide) (by decide) (by decide), ← rl]; rfl
      simp only [if_pos a₁, Option.elim_some, bind_map_left, lawWith_seq, hO, PMF.pure_bind, lawWith_pure]
      refine fin (some (some _)) ?_
      simp only [deltaOf, PState.delta, ro', r₀, a₁, PState.held, PState.dealtOne, vals _ k₁, Fin.reduceEq, if_true, if_false,
        true_or, ev_map, Honest.ev_bind, Honest.ev_pure, Option.bind_some]
      rfl
    · have a₂ : r.roles.symm c = 2 := by revert a₀ a₁; generalize r.roles.symm c = x; revert x; decide
      have c₂ : c = r.roles 2 := (Equiv.symm_apply_eq _).1 a₂
      have k₂ : (st.keep ρ c b).lacker 1 = third i c := by
        rw [d₀, c₂, third_roles r.roles (d := 1) (by decide) (by decide) (by decide), ← rl]; rfl
      obtain ⟨hd, o, lv, e, ok⟩ := dealt (ro.trans r₀)
      rw [← c₂] at e
      have ok' : ev (ans F c T U k) (st.keep ρ c b).dealtTwoAtD = some o := (Calm.dealtTwoAtD st).ok.1 ok
      simp only [if_neg a₁, e, Option.elim_some, bind_map_left, lawWith_seq, hO, PMF.pure_bind, lawWith_pure]
      refine fin (some (some _)) ?_
      simp only [deltaOf, PState.delta, ro', r₀, a₂, PState.held, vals _ k₂, ok', Fin.reduceEq, if_true, if_false, true_or,
        ev_map, Honest.ev_bind, Option.bind_some]
      rfl
  rw [if_neg d₀]
  refine fin _ ?_
  have r₀ : r.roles.symm i ≠ 0 := fun e => d₀ ((Equiv.symm_apply_eq _).1 e)
  have e₁ : (if r.roles.symm c = 1 then 2 else 3) = (r.roles.symm c : ℕ) + 1 := by
    revert a₀; generalize r.roles.symm c = x; revert x; decide
  have e₂ : (st.keep ρ c b).got ((r.roles.symm c : ℕ) + 1) c =
      if ρ = (r.roles.symm c : ℕ) + 1 then some b else n.gave ((r.roles.symm c : ℕ) + 1) i := by
    rw [gave _ (by have := Fin.pos_iff_ne_zero.2 a₀; omega)]
    split
    · rename_i e; simp only [PState.keep, ← e, update_self]
    · rename_i e; simp only [PState.keep, update_of_ne (Ne.symm e)]
  rw [deltaOf, if_neg a₀, PState.delta, ro', if_neg (by simp [r₀, ne.symm]), e₁,
    show (st.keep ρ c b).roles (r.roles.symm c) = c by rw [show (st.keep ρ c b).roles = r.roles from rl, Equiv.apply_symm_apply],
    PState.body, e₂]
  rcases (if ρ = (r.roles.symm c : ℕ) + 1 then some b else n.gave ((r.roles.symm c : ℕ) + 1) i) with _ | x
  · rfl
  · cases x <;> rfl

end Nunatak.Engine.Keygen.Wire
