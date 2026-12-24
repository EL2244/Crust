import Refine.Nunatak.Proof.Keygen.RoundsModel
import Refine.Nunatak.Proof.Keygen.Bodies
/-! # The relation from one stage to the next -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st st' st₁ : State H} {x x' : nunatak.keygen.Keygen} {P : Party → Bytes} {j : Party}
/-- The stages from which a party knows a digest of the dealing, a piece, and a final. -/
abbrev heldFrom (st : State H) (r : Role) : ℕ := if st.role = 2 then 4 else if st.role = 1 ∧ r = 2 then 5 else 3
abbrev pieceFrom (st : State H) (p : Party) : ℕ := if st.role = 2 then 4 else if st.role = 1 ∧ p = st.roles 0 then 5 else 3
abbrev finalFrom (p : Fin 3) : ℕ := if p = 2 then 5 else 4

theorem take_ok {r : ℕ} (h : Holds H own x st) (s : st.stage = r + 1) (two : 2 ≤ r) (A : Agree r st st') (z : j ≠ st.me)
    (len : bodyLength st.roles r j st.me ≠ 0) (d : st.roles.symm j ≠ 0 → heldFrom st (st.roles.symm j) ≤ r + 1 ∨
      (run H own ((st.keep r j (bodyAt H st P j)).delta (st.roles.symm j))).isSome) :
    run H own (st'.take r j (inbox H own st P)) = some (bodyAt H st P j, st'.keep r j (bodyAt H st P j)) := by
  have K := (Agree.refl r st).keep le_rfl j (bodyAt H st P j)
  rw [run_take s two A z len]
  suffices (heads own (st.keep r j (bodyAt H st P j)) (st.roles.symm j) (finalOf r (st.roles.symm j) st.role)).isSome by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 this; rw [e]; rfl
  have a : (if st.roles.symm j = 0 then some none else
      (run H own ((st.keep r j (bodyAt H st P j)).delta (st.roles.symm j))).map some).isSome := by
    split
    · rfl
    · rename_i n
      rcases d n with y | y
      · obtain ⟨δ, e, -⟩ := h.held _ n (s ▸ y)
        rw [K.delta y n, e]; rfl
      · simpa using y
  obtain ⟨δ, a⟩ := Option.isSome_iff_exists.1 a
  unfold heads
  rw [a]
  cases f : finalOf r (st.roles.symm j) st.role with
  | none => rfl
  | some p =>
    obtain ⟨u, -, v⟩ := finalOf_bound f
    obtain ⟨-, g, e, -⟩ := h.finals p (v fun e => z (st.roles.symm.injective e)) (s ▸ u.le)
    simp only [Option.elim, K.myDigests u.le, Option.mem_def.1 e]; rfl
theorem take_fail {r : ℕ} (s : st.stage = r + 1) (two : 2 ≤ r) (A : Agree r st st') (z : j ≠ st.me)
    (len : bodyLength st.roles r j st.me ≠ 0) (n : st.roles.symm j ≠ 0)
    (d : run H own ((st.keep r j (bodyAt H st P j)).delta (st.roles.symm j)) = none) :
    run H own (st'.take r j (inbox H own st P)) = none := by
  rw [run_take s two A z len, heads, if_neg n, d]; rfl
/-- The digest at the head of a signer's first body to the other signer. -/
theorem delta_head {r : ℕ} {a : Role} (n : st.role ≠ 0) (o : st.role ≠ a) (e : r = if a = 1 then 2 else 3) {b}
    (g : st.got r (st.roles a) = some b) : run H own (st.delta a) = b.head := by
  unfold PState.delta
  rw [if_neg (not_or.2 ⟨n, o⟩), run_bind, run_body, ← e, g, Option.bind_some]
  cases b.head <;> rfl

theorem After.holds (h : After H own x st) (l : x.step.val ≤ 8) : ∃ s : Usize, Holds H own { x with step := s } st :=
  ⟨⟨BitVec.ofNat _ (x.step.val + 1)⟩, h _ (by
    show (BitVec.ofNat _ _).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : _ < 2 ^ 32) (by cases System.Platform.numBits_eq <;> simp [*])))⟩
/-- The messages of a round, with their heads. -/
theorem sends_ok {s : ℕ} (h : After H own x st') (hx : x.step.val = s) (hs : st'.stage = s + 1) (two : 2 ≤ s) (l : s ≤ 8)
    (three : st'.role = 2 → 3 ≤ s) (A : Agree s st' st₁) (ms : List (Party × Body field)) (me : ∀ m ∈ ms, m.1 ≠ st'.me)
    {out : Std.Array (alloc.vec.Vec U8) 3#usize}
    (ho : ∀ j : Party, bytes (out.val[j.val]!).val = (ms.find? (·.1 = j)).elim [] fun m => bodyBytes m.2) :
    ∃ box, run H own (st₁.sendWith s ms) = some box ∧ Outs H st' s out box ∧ Heading H x st' s box := by
  obtain ⟨k, K⟩ := h.holds (hx ▸ l)
  have key (j : Party) : ∃ hd, run H own (st₁.headsTo s j) = some hd ∧ ∀ b, headBytes H (.body hd b) =
      (if st'.role = 0 then [] else bytes (x.held.val[st'.me.val]!).val) ++
        (finalOf s st'.role (st'.roles.symm j)).elim [] fun p => bytes (x.work.chains.val[p.val]!).val := by
    rw [run_headsTo, A.role, A.roles]
    have a : ∃ δ, (if st'.role = 0 then some none else (run H own (st₁.delta st'.role)).map some) = some δ ∧
        δ.elim [] str64 = if st'.role = 0 then [] else bytes (x.held.val[st'.me.val]!).val := by
      split
      · exact ⟨none, rfl, rfl⟩
      · rename_i n
        have t : heldFrom st' st'.role ≤ s + 1 := by
          rcases role_cases st' with e | e | e <;> simp only [heldFrom, e] at three ⊢ <;> simp +decide at three ⊢ <;> omega
        obtain ⟨δ, e, y⟩ := K.held _ n (hs ▸ t)
        refine ⟨some δ, by rw [A.delta t n, e]; rfl, ?_⟩
        rw [← (role_iff _).1 rfl] at y; exact y.symm
    obtain ⟨δ, a, a'⟩ := a
    unfold heads
    rw [a]
    cases f : finalOf s st'.role (st'.roles.symm j) with
    | none => exact ⟨(δ, none), rfl, fun _ => by simp only [headBytes, a']; rfl⟩
    | some p =>
      obtain ⟨u, v, -⟩ := finalOf_bound f
      obtain ⟨-, g, e, y⟩ := K.finals p v (hs ▸ u.le)
      refine ⟨(δ, some g), by simp only [Option.elim, A.myDigests u.le, Option.mem_def.1 e]; rfl, fun _ => ?_⟩
      simp only [headBytes, a']; exact congrArg _ y.symm
  choose hd e₁ e₂ using key
  refine ⟨_, run_sendWith hd ms fun m _ => e₁ m.1, ⟨?_, fun j => ⟨?_, fun _ m hm => ?_⟩⟩, fun _ j m hm => ?_⟩
  · rw [Option.map_eq_none_iff, List.find?_eq_none]
    exact fun m hm => by simpa using me m hm
  · rw [if_neg (by omega), ho]; dsimp only; cases ms.find? (·.1 = j) <;> rfl
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hm
    exact bodyBytes_small y.2
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain rfl : y.1 = j := by simpa using List.find?_some hy
    exact e₂ _ _
theorem sends_none {s : ℕ} (two : 2 ≤ s) {out : Std.Array (alloc.vec.Vec U8) 3#usize} (ho : ∀ j : ℕ, (out.val[j]!).val = []) :
    Outs H st' s out (fun _ => none) ∧ Heading H x st' s fun _ => none :=
  ⟨⟨rfl, fun j => ⟨by rw [if_neg (by omega), ho]; rfl, fun _ _ h => by cases h⟩⟩, fun _ _ _ h => by cases h⟩

/-- The fields that no round after the keys changes. -/
structure Fixed (x x' : nunatak.keygen.Keygen) : Prop where
  job : x'.job = x.job
  party : x'.party = x.party
  step : x'.step = x.step
  own : x'.own = x.own
  nonce : x'.nonce = x.nonce
  keys : x'.keys = x.keys
  sid : x'.sid = x.sid
theorem Fixed.refl (x : nunatak.keygen.Keygen) : Fixed x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Fixed.trans {x'' : nunatak.keygen.Keygen} (h : Fixed x x') (h' : Fixed x' x'') : Fixed x x'' :=
  ⟨h'.job.trans h.job, h'.party.trans h.party, h'.step.trans h.step, h'.own.trans h.own, h'.nonce.trans h.nonce,
    h'.keys.trans h.keys, h'.sid.trans h.sid⟩
theorem Keyed.fixed (K : Keyed H x st) (F : Fixed x x') : Keyed H x' st :=
  ⟨F.party ▸ K.party, F.sid ▸ K.sid, F.keys ▸ K.keys⟩
theorem Keyed.agree {n} (K : Keyed H x st) (A : Agree n st st') : Keyed H x st' :=
  ⟨A.me ▸ K.party, A.sid ▸ K.sid, A.keys ▸ K.keys⟩
theorem Took.fields (T : Took H st P x x') : Fixed x x' ∧ x'.pieces = x.pieces ∧ x'.work = x.work ∧ x'.rho = x.rho ∧
    x'.t = x.t ∧ x'.pk = x.pk ∧ x'.t0 = x.t0 ∧ x'.heard = x.heard := by
  have := T.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← this]
/-- Outside the two first bodies, receive changes no digest of the dealing. -/
theorem Took.held (T : Took H st P x x') (i : Party)
    (h : ¬ (i ≠ st.me ∧ i ≠ st.roles 0 ∧ st.role ≠ 0 ∧ st.stage = (st.roles.symm i).val + 2)) :
    bytes (x'.held.val[i.val]!).val = bytes (x.held.val[i.val]!).val := (T.2 i).trans (if_neg h)
/-- A digest that the party knew stays. -/
theorem Took.known (T : Took H st P x x') {r : Role} (k : heldFrom st r ≤ st.stage) (z : r ≠ 0) :
    bytes (x'.held.val[(st.roles r).val]!).val = bytes (x.held.val[(st.roles r).val]!).val := by
  refine T.held _ fun ⟨a, _, c, d⟩ => ?_
  rw [Equiv.symm_apply_apply] at d
  have o : st.role ≠ r := fun e => a ((role_iff r).1 e).symm
  rw [d] at k
  exact (by decide : ∀ a r : Role, (if a = 2 then 4 else if a = 1 ∧ r = 2 then 5 else 3) ≤ r.val + 2 → r ≠ 0 → a ≠ 0 →
    a ≠ r → False) _ _ k z c o

/-- The clause of Holds on ρ and t. -/
abbrev RhoPart (own : Bytes) (x : nunatak.keygen.Keygen) (st : State H) : Prop :=
  (if st.role = 0 then 7 else 8) ≤ st.stage → Is H own (st.rhoNow noExt) fun ρ => bytes x.rho.val = rhoBytes ρ ∧
    (st.stage ≤ 8 → Is H own (ownT H st ρ) (Below q x.t.val)) ∧
    (st.stage = 9 → Is H own (wholeT H st ρ) fun t => Below q x.t.val t ∧ bytes x.pk.val = (PK.of (ρ, expandA ρ) t).encode ∧
      Below q x.t0.val (modq (low t)))
/-- **The next stage.** What the party knew stays, and what it learns in this round is given. -/
theorem Holds.later {n : ℕ} (h : Holds H own x st) (s : st.stage = n + 1) (two : 2 ≤ n) (l : n ≤ 7) (A : Agree n st st')
    (s' : st'.stage = n + 2) (kept : st'.kept = st.kept) (fresh : st'.fresh = st.fresh) (F : Fixed x x')
    (held : ∀ r ≠ 0, (heldFrom st r ≤ n + 1 → bytes (x'.held.val[(st.roles r).val]!).val =
      bytes (x.held.val[(st.roles r).val]!).val) ∧ (heldFrom st r = n + 2 →
      Is H own (st'.delta r) fun δ => bytes (x'.held.val[(st.roles r).val]!).val = str64 δ))
    (pieces : ∀ p ≠ st.me, (pieceFrom st p ≤ n + 1 → x'.pieces.val[p.val]! = x.pieces.val[p.val]!) ∧
      (pieceFrom st p = n + 2 → Is H own (st'.piece p) (IsPiece (x'.pieces.val[p.val]!).val)))
    (work : n ≤ 3 → st.role ≠ 2 → x'.work.dealt1 = x.work.dealt1 ∧ x'.work.dealt2 = x.work.dealt2 ∧ x'.work.d1 = x.work.d1 ∧
      x'.work.digits = x.work.digits)
    (finals : ∀ p ≠ st.role, (finalFrom p ≤ n + 1 → x'.work.finals.val[p.val]! = x.work.finals.val[p.val]! ∧
      x'.work.chains.val[p.val]! = x.work.chains.val[p.val]!) ∧ (finalFrom p = n + 2 →
      Is H own (finalAt st' p) (IsFinal x'.work.finals.val[p.val]!) ∧
      Is H own (st'.myDigests p) fun g => bytes (x'.work.chains.val[p.val]!).val = chainBytes g))
    (earlyRho : st.role ≠ 0 → n = 5 ∨ n = 6 → ∃ y, st'.got 5 (third st.me (st.roles 0)) = some (.rho y) ∧
      bytes (x'.work.early.val[(third st.me (st.roles 0)).val]!).val = rhoBytes y)
    (earlyT : st.role ≠ 0 → n = 6 → let e := bytes (x'.work.early.val[(st.roles 0).val]!).val
      e.length = openedT (st.roles 0) st.me ∧ ∃ y, st'.got 6 (st.roles 0) = some (.rhoT y (readT (st.roles 0 = st.me + 1) e)))
    (rho : RhoPart own x' st') : After H own x' st' := by
  intro k hk
  have K := (h.keys (by omega))
  refine ⟨?_, ⟨?_, ?_, by omega, kept.trans h.place.2.2.2⟩, ?_, fun j y => by omega, fun y => by omega, fun y => by omega, ?_,
    fun _ => ?_, fun r z t => ?_, fun p z t => ?_, fun a _ c => ?_, fun a _ c => ?_, fun p z t => ?_, fun a b => ?_,
    fun a b => ?_, rho⟩
  · rw [A.roles]; exact F.job ▸ h.job
  · rw [A.me]; exact F.party ▸ h.place.1
  · have := h.place.2.1; have := congrArg (·.val) F.step; simp only at *; omega
  · rw [fresh]; exact F.own ▸ F.nonce ▸ h.seeds
  · rw [A.me]; exact F.keys ▸ h.unused
  · rw [A.sid, A.keys]; exact F.sid ▸ F.keys ▸ K
  · rw [A.role, s'] at t
    rw [A.roles]
    by_cases y : heldFrom st r ≤ n + 1
    · rw [A.delta y z]; simp only [(held r z).1 y]; exact h.held r z (s ▸ y)
    · exact (held r z).2 (by unfold heldFrom at *; omega)
  · rw [A.role, A.roles, s'] at t
    rw [A.me] at z
    by_cases y : pieceFrom st p ≤ n + 1
    · rw [A.piece y z]; simp only [(pieces p z).1 y]; exact h.pieces p z (s ▸ y)
    · exact (pieces p z).2 (by unfold pieceFrom at *; omega)
  · rw [A.role] at a
    obtain ⟨u, v, -⟩ := work (by omega) (by rw [a]; decide)
    rw [A.dealtOne, A.dealtTwoAtD]; simp only [u, v]; exact h.dealer a (by omega) (by omega)
  · rw [A.role] at a
    obtain ⟨u, -, v, w⟩ := work (by omega) (by rw [a]; decide)
    simp only [A.dealtOne, A.dOneAtE₁, A.digits, u, v, w, PState.lacker, A.roles]; exact h.first a (by omega) (by omega)
  · rw [A.role] at z
    rw [s'] at t
    by_cases y : finalFrom p ≤ n + 1
    · rw [A.finalAt y, A.myDigests y]; simp only [((finals p z).1 y).1, ((finals p z).1 y).2]; exact h.finals p z (s ▸ y)
    · exact (finals p z).2 (by unfold finalFrom at *; omega)
  · rw [A.role] at a; rw [A.me, A.roles]; exact earlyRho a (by omega)
  · rw [A.role] at a; rw [A.me, A.roles]; exact earlyT a (by omega)

end Refine.Nunatak.Keygen
