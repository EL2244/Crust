import Refine.Serac.Proof.Party.Fly
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get vec_get_mut rule_ok)
open Refine.NunatakCores.Pool (swap_eq out_map bytes_eq)
set_option linter.unusedSectionVars false
variable [X : serac.Ext] [G : Given]
omit X G in
theorem bound_some {φ : Type} {m : Memory φ} {i part j : ℕ} (e : m.bound i part = some j) : j < m.items.length := by
  simp only [Memory.bound, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨-, -, -, -, -, h, hh, -⟩ := e
  exact (List.getElem?_eq_some_iff.1 hh).1
omit X G in
theorem item_at {φ : Type} (ρ : pool.Flight → φ) (pl : pool.Pool) (j : ℕ) : (memory ρ pl).items[j]? = pl.items.val[j]?.map keptOf := by simp [memory]
omit X G in
theorem _root_.Refine.Serac.FitParty.item {Q : Party} (h : FitParty Q) {j : ℕ} {x : pool.Held} (e : Q.pool.items.val[j]? = some x) :
    FitItem Q.share.group.profile Q.share.me.val x.item := h.pool.items (keptOf x) (List.mem_map_of_mem (List.mem_of_getElem? e))

omit X G in
theorem ok_then {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
omit X G in
theorem err_then {α β : Type} (e : Abort) (f : α → Except Abort β) : (Except.error e >>= f) = .error e := rfl
theorem boundAt_spec (W : Words64) {Q : Party} (h : FitParty Q) {i : Usize} {a : pool.Open} (ha : Q.pool.attempts.val[i.val]? = some a) (part : Usize)
    (hp : part.val ≤ stages Q.share.group.profile) : pool.Pool.bound Q.pool i part ⦃ r => match (memory flying Q.pool).bound i.val part.val with
      | none => r = .Err .Used
      | some j => ∃ k x, r = .Ok k ∧ k.val = j ∧ Q.pool.items.val[j]? = some x ⦄ := by
  obtain ⟨-, -, h3, -⟩ := h.opened ha
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  refine spec_mono (((G.pools W _ flying Q.pool Q.limits).2.2.2.1 i (by rwa [memory_length])).2 part fun x hx => ?_) fun r e => ?_
  · rw [memory_at flying ha] at hx; cases hx
    simp only [openedOf, List.length_map]; omega
  cases c : (memory flying Q.pool).bound i.val part.val with
  | none => rw [c] at e; cases r <;> simp_all [Matches, orElse]
  | some j =>
    have := bound_some c
    rw [c] at e
    cases r with
    | Err _ => exact e.elim
    | Ok k => exact ⟨k, _, rfl, e, List.getElem?_eq_getElem (by simpa [memory] using this)⟩

theorem spend_spec (W : Words64) {Q : Party} (h : FitParty Q) {i : Usize} {a : pool.Open} (ha : Q.pool.attempts.val[i.val]? = some a) (part : Usize)
    (hp : part.val ≤ stages Q.share.group.profile) : Party.spend Q i part ⦃ r Q' => match (memory flying Q.pool).spend i.val part.val with
      | none => r = .Err .Used ∧ Q' = Q
      | some (k, m) => ∃ x v, r = .Ok x ∧ keptOf x = k ∧ Q' = { Q with pool := { Q.pool with items := v } } ∧ memory flying Q'.pool = m ∧
          FitParty Q' ∧ FitItem Q.share.group.profile Q.share.me.val x.item ⦄ := by
  unfold Party.spend Memory.spend
  refine spec_bind (boundAt_spec W h ha part hp) fun r e => ?_
  cases c : (memory flying Q.pool).bound i.val part.val with
  | none =>
    rw [c] at e; subst e
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some j =>
    rw [c] at e
    obtain ⟨k, x, rfl, rfl, e⟩ := e
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨v, ev, hv⟩ := swap_eq Global Q.pool.items k hk
    have er {φ : Type} (ρ : pool.Flight → φ) : memory ρ { Q.pool with items := v } = (memory ρ Q.pool).erase k.val := by
      simp only [memory, Memory.erase, hv, out_map]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ev, uncurry_apply_pair, Option.bind_eq_bind, Option.bind_some, item_at, e,
      Option.map_some, Option.pure_def]
    exact (spec_ok _).2 ⟨_, v, rfl, rfl, rfl, er flying, h.sub (er id ▸ erase_sub _ _), h.item e⟩

theorem erase_eq (Q : Party) (x : pool.Held) : Party.erase Q x = ok Q := by
  obtain ⟨r, e⟩ : ∃ r, rule.SPEND = ok r := by
    unfold rule.SPEND; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
  simp [Party.erase, e, view.Limits.holds]

theorem serves_spec (Q : Party) (j : Usize) (S : U32) (named : Option (Array U8 64#usize)) {x} (e : Q.pool.kits.val[j.val]? = some x) :
    Party.serves Q j S named ⦃ r => (r = true ↔ x.2.signers.val = S.val ∧ ∀ g ∈ named, bytes g.val = bytes x.1.batch.val) ⦄ := by
  obtain ⟨r1, e1⟩ : ∃ r, rule.SETS = ok r := by
    unfold rule.SETS; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
  obtain ⟨r2, e2⟩ : ∃ r, rule.POOL = ok r := by
    unfold rule.POOL; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
  obtain ⟨n, κ⟩ := x
  unfold Party.serves
  simp only [vec_get _ _ e, bind_tc_ok, uncurry_apply_pair, e1, e2, view.Limits.holds, array_eq, ← UScalar.eq_equiv]
  by_cases c : κ.signers = S <;> cases named <;> simp [c]
  split
  · simp_all
  · simpa using fun e => ‹¬ _› (Aeneas.Std.Array.ext _ _ e)

theorem take_kit_spec (W : Words64) {Q : Party} (h : FitParty Q) {i : Usize} {a : pool.Open} (ha : Q.pool.attempts.val[i.val]? = some a)
    (g : pool.Flight) (hv : FitView Q.share.group.profile a.signers.val g.view) (b : Slice U8) :
    Party.take_kit Q i g b ⦃ r Q' g' => match Signing.takeKit Q (stateOf Q false) i.val (openedOf flying a) (flying g) (bytes b.val) with
      | .error e => r = .Err e ∧ Q' = Q
      | .ok (x, σ) => r = .Ok () ∧ flying g' = x ∧ 10 ≤ b.val.length ∧ (∃ v, Q' = { Q with pool := { Q.pool with kits := v } }) ∧
        stateOf Q' false = σ ∧ FitParty Q' ∧ ∃ d y point, g' = { g with d, kit := some y, point } ∧ point.val < wideP ∧
          FitKit Q.share.group.profile y.2.1 ∧ y.2.1.signers.val = a.signers.val ∧
          IsStatistic y.2.2 Q.share.group.profile.scale.val (chal (shown g.view).c) ⦄ := by
  unfold Party.take_kit Signing.takeKit
  have big := @usize_big
  simp only [need, bytes_length]
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have l : 10 ≤ b.val.length := by scalar_tac
  rw [if_pos l]
  step as ⟨s, hs, _⟩
  step as ⟨x1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨x3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have bs : bytes s.val = (bytes b.val).take 8 := by rw [hs, ← bytes_take]; simp [List.slice]
  have en : i6.val = number (((bytes b.val).drop 8).take 2) := by
    have : (b.val.drop 8).take 2 = [x1, x3] := List.ext_getElem (by simp; omega) fun n p q => by
      simp only [List.length_cons, List.length_nil] at q
      rcases n with _ | _ | n <;> first | omega | simp [e1, e3]
    rw [← bytes_drop, ← bytes_take, this, e6, e5, e4, e2]
    simp [number, Nat.ofDigits_cons, bytes, byte]
  refine spec_bind ((G.pools W _ flying Q.pool Q.limits).2.2.1 s i6).1 fun o ho => ?_
  rw [bs, en] at ho
  simp only [stateOf, ok_then, ← ho]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, rfl⟩
  | some j =>
    have hj : j.val < Q.pool.kits.val.length := by
      have := (List.findIdx?_eq_some_iff_getElem.1 ho.symm).1
      simpa [memory] using this
    have ej := List.getElem?_eq_getElem hj
    generalize Q.pool.kits.val[j.val] = y at ej
    obtain ⟨n, κ⟩ := y
    have ek : (memory flying Q.pool).kits[j.val]? = some (nameId n, κ) := by simp [memory, ej]
    have fk := (h.pool.kits (nameId n, κ) (List.mem_of_getElem? (l := (memory id Q.pool).kits) (i := j.val) (by simp [memory, ej]))).1
    refine spec_bind ((G.statistics W _ _ h.row h.limits).1 g.view.c hv.c.1 hv.c.2.1) fun t ht => ?_
    simp only [Option.map_some, orElse, ok_then, ek]
    unfold Party.point
    simp only [bind_assoc]
    refine spec_bind (boundAt_spec W h ha 0#usize (by simp)) fun r e => ?_
    rw [show (0#usize).val = 0 from rfl] at e
    cases c : (memory flying Q.pool).bound i.val 0 with
    | none =>
      rw [c] at e; subst e
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | some k =>
      rw [c] at e
      obtain ⟨k, x, rfl, rfl, e⟩ := e
      have fx := h.item e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, vec_get _ _ e, Option.bind_some, item_at, e, Option.map_some, keptOf]
      cases c' : x.item with
      | Block _ => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Nonce y named =>
        rw [c'] at fx
        simp only [vec_get _ _ ha, bind_tc_ok, bind_assoc]
        refine spec_bind (serves_spec Q j a.signers named ej) fun ok hok => ?_
        by_cases co : ok = true
        swap
        · rw [if_neg co, if_neg (by simpa [openedOf, nameId] using mt hok.2 co)]
          simp [err_then, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        rw [if_pos co, if_pos (by simpa [openedOf, nameId] using hok.1 co)]
        simp only [bind_assoc, ok_then, Except.pure]
        refine spec_bind ((G.statistics W _ _ h.row h.limits).2 t _ y.u.deref Q.share.gamma.deref ht (by simpa using fx.1.u.1)
          (by simpa using fx.1.u.2) (by simpa using h.share.gamma.1) (by simpa using h.share.gamma.2)) fun z hz => ?_
        simp only [vec_get _ _ ej, bind_tc_ok, uncurry_apply_pair, bind_assoc]
        refine spec_bind (addP z κ.mask hz ⟨fk.mask, rfl⟩) fun point hp => ?_
        obtain ⟨v, ev, hv'⟩ := swap_eq Global Q.pool.kits j hj
        rw [(List.getElem?_eq_some_iff.1 ej).2] at ev
        have er {φ : Type} (ρ : pool.Flight → φ) : memory ρ { Q.pool with kits := v } =
            { memory ρ Q.pool with kits := out (memory ρ Q.pool).kits j.val } := by simp only [memory, hv', out_map]
        simp only [bind_tc_ok, ev, uncurry_apply_pair]
        refine spec_bind (G.digests.2.2.2 Q.limits g.d n) fun d hd => (spec_ok _).2
          ⟨rfl, ?_, l, ⟨v, rfl⟩, by rw [er flying], h.sub (er id ▸ kit_sub _ _), d, (n, κ, t), point, rfl, hp.1, fk, (hok.1 co).1, ht⟩
        simp only [flying, hd, hp.2, Option.map_some, deref_val, shown]

end Refine.Serac.Proof
