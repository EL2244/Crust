import Refine.Serac.Proof.Book.Cases
import Refine.Serac.Proof.Book.Keeps
/-! # The entries of signing in the book -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand out block atCore)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {m m' : Memory Flying} {w : Option (ℕ × order.Order)} {i : ℕ} {a : Opened Flying} {x x' : Flying}
open Signing
open _root_.MoulinCores.Wire.First (Desk)
variable {P : party.Party} {A : party.Approval} {secrets : ℕ → Bytes → ℕ → Secrets} {σ σ' : State} {M b : Bytes} {o : Outcome}

/-- What the calls l give for the outcome o. -/
def Good (η : Naming π) (sh : key.Share) (j : π.Party) (C : Finset π.Party) (N : Counts) (B : Book π) (w : Option (ℕ × order.Order))
    (l : List (Call π)) (o : Outcome) : Prop :=
  Takes C N l B (InBook η sh j id o.2.mem (if o.2.failed then none else w)) ∧
  (∀ R (W : Desk (p := π) R), W.book = B → W.pool = η.pool → sh.group.profile.kind = .First →
    ∀ x ∈ l, (∀ n i, x ≠ .act n (.release i j)) → W.Admits N x) ∧ ∀ y, o.1 = .ok y → o.2.failed = false
theorem good_thin (f : Fits η sh j C) (r : InBook η sh j id m w B) (h : o.2.failed = false) (t : Thins m o.2.mem) :
    Good η sh j C N B w (closes η j m o.2.mem) o := by
  refine ⟨by rw [h]; exact takes_closes f r t, fun _ W _ _ _ y hy _ => ?_, fun _ _ => h⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
  trivial
theorem good_one {y : Call π} (h : o.2.failed = false) (t : Takes C N [y] B (InBook η sh j id o.2.mem w))
    (ad : ∀ R (W : Desk (p := π) R), W.book = B → W.pool = η.pool → sh.group.profile.kind = .First →
      (∀ n i, y ≠ .act n (.release i j)) → W.Admits N y) : Good η sh j C N B w [y] o :=
  ⟨by rw [h]; exact t, fun R W h1 h2 h3 _ hy => List.mem_singleton.1 hy ▸ ad R W h1 h2 h3, fun _ _ => h⟩
theorem calls_error {e} (h : σ'.failed = false) : entryCalls η sh j M σ b (.error e, σ') = closes η j σ.mem σ'.mem := by
  simp [entryCalls, h]
/-- The attempt that an entry names. -/
def Names (σ : State) (b : Bytes) (a : Opened Flying) : Prop :=
  (σ.mem.attempt ((b.drop 1).take 8) (b.getD 9 0).val).bind (σ.mem.attempts[·]?) = some a

theorem good_reply (f : Fits η P.share j C) (r : InBook η P.share j id σ.mem w B) (hf : σ.failed = false) (e : σ.mem.attempts[i]? = some a)
    (n : Names σ b a) (k : (b.getD 0 0).val = 1) (hx : a.flight = some x) (hw : x.waits = true) (b' : Bytes) :
    Good η P.share j C N B w (entryCalls η P.share j M σ b (reply P σ i x b')) (reply P σ i x b') := by
  have err (z) : Good η P.share j C N B w (entryCalls η P.share j M σ b (.error z, σ)) (.error z, σ) :=
    calls_error hf ▸ good_thin (o := (.error z, σ)) f r hf (.refl r.tied)
  have fl (x' : Flying) : ((fly σ i x').mem.attempts.find? (·.key = a.key)).bind (·.flight) = some x' := find_flown r.apart e
  have ff (x' : Flying) : (fly σ i x').failed = false := hf
  unfold Names at n
  unfold reply
  simp only
  split_ifs with c1 c2 c3 c4 c5
  · exact err _
  · have : entryCalls η P.share j M σ b (.ok (69, []), fly σ i { x with opened := b'.take 69, waits := false }) = [] := by
      simp only [entryCalls, ff, n, k, hx, fl, Bool.false_eq_true, if_false]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [this]
    exact ⟨by rw [ff]; exact keeps_opened f r e hx c1 _, by simp, fun _ _ => hf⟩
  all_goals first | exact err _ | skip
  all_goals
    split
    · exact err _
    · exact err _
    rename_i y s passes _ ht
    have go (len : ℕ) : let o : Outcome := (.ok (len, []), if passes = true then
        fly σ i { x with view := s, d := next x.d (b'.take (replyBytes P.share.group.profile x.view.parts x.sent)), waits := false } else close σ i)
        Good η P.share j C N B w (entryCalls η P.share j M σ b o) o := by
      cases passes
      · have g : ((close σ i).mem.attempts.find? (·.key = a.key)).bind (·.flight) = none := find_gone (close_gone r.tied e)
        have h : (close σ i).failed = false := hf
        simp only [entryCalls, h, n, k, hx, g, Bool.false_eq_true, if_false]
        exact good_thin (o := (_, close σ i)) f r hf (thins_close r.tied i)
      · simp only [entryCalls, ff, n, k, hx, fl, Bool.false_eq_true, if_false, if_true]
        rcases Nat.eq_zero_or_eq_succ_pred x.sent with hs | hs
        · rw [if_pos hs]
          exact good_one hf (takes_hear f r e hx hs hw (hs ▸ ht)) fun _ _ _ _ _ _ => trivial
        · rw [if_neg (by omega), if_pos (by omega)]
          exact good_one hf (takes_tell f r e hx hs hw (hs ▸ ht)) fun _ _ _ _ _ _ => trivial
    by_cases c : (P.share.group.profile.kind = .First ∧ x.sent = stages P.share.group.profile) ∧ ¬ Check P.share s x.own
      (fOf y, kOf ((b'.drop (replyBytes P.share.group.profile x.view.parts x.sent + 32)).take 32))
    · rw [if_pos c]
      exact ⟨(drops_holds π η _ j C N B _ id _ w f r).2.2.2, by simp [entryCalls, Desk.Admits], by simp⟩
    · rw [if_neg c]
      exact go _

theorem thins_spend (t : Tied m) {part h} (sp : m.spend i part = some (h, m')) : Thins m m' ∧ m'.attempts = m.attempts := by
  obtain ⟨_, k, -, -, -, -, rfl⟩ := spend_some sp
  exact ⟨thins_erase t k, rfl⟩
/-- A refusal after some erasures closes the attempt. -/
theorem good_closed (f : Fits η P.share j C) (r : InBook η P.share j id σ.mem w B) (hf : σ'.failed = false) (t : Thins σ.mem σ'.mem) (z) :
    Good η P.share j C N B w (entryCalls η P.share j M σ b (.error z, close σ' i)) (.error z, close σ' i) :=
  calls_error (σ' := close σ' i) hf ▸ good_thin (o := (.error z, close σ' i)) f r hf (t.trans (thins_close t.tied i))

theorem good_release (f : Fits η P.share j C) (r : InBook η P.share j id σ.mem w B) (hf : σ.failed = false) (e : σ.mem.attempts[i]? = some a)
    (n : Names σ b a) (k : (b.getD 0 0).val = 2) (hx : a.flight = some x) (hw : x.waits = false) (hs : stages P.share.group.profile ≤ x.sent)
    {b' : Bytes} (h : advance P secrets σ i a x b' = some o) : Good η P.share j C N B w (entryCalls η P.share j M σ b o) o := by
  unfold advance at h
  simp only at h
  rw [if_pos (by omega)] at h
  obtain ⟨⟨res, σ'⟩, h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨fl, h⟩ := release_cases h'
  rw [hf] at fl
  have l := last_le P.share.group.profile
  have l' := (r.flies e hx).1
  unfold Names at n
  cases res with
  | error z =>
    refine good_closed f r fl ?_ z
    rcases h with ⟨h, -⟩ | ⟨-, _, sp⟩
    exacts [by rw [h]; exact .refl r.tied, (thins_spend r.tied sp).1]
  | ok sent =>
    rcases h with ⟨h, c⟩ | ⟨c, u, sp⟩
    · have c := c _ rfl
      simp only at c ⊢
      rw [if_pos (by omega)]
      have g : (close σ' i).failed = false := fl
      simp only [entryCalls, g, n, k, hx, Bool.false_eq_true, if_false]
      rw [if_neg (by omega), if_neg (by omega)]
      exact good_thin (o := (_, close σ' i)) f r fl (by simp only [close, h]; exact thins_close r.tied i)
    · simp only at c ⊢
      have calls (τ : State) (g : τ.failed = false) :
          entryCalls η P.share j M σ b (.ok (0, sent), τ) = [.act (η.batch a.key.1) (.release a.key.2 j)] := by
        simp only [entryCalls, g, n, k, hx, Bool.false_eq_true, if_false]
        rw [if_neg (by omega), if_pos (by omega)]
      split_ifs with c'
      · exact calls (close σ' i) fl ▸ good_one fl (takes_release_last f r e hx hw (by omega) sp) fun _ _ _ _ _ q => absurd rfl (q _ _)
      · exact calls (fly σ' i _) fl ▸ good_one fl (takes_open_first f r e hx hw (by omega) sp c') fun _ _ _ _ _ q => absurd rfl (q _ _)

theorem good_stage (f : Fits η P.share j C) (r : InBook η P.share j id σ.mem w B) (hf : σ.failed = false) (e : σ.mem.attempts[i]? = some a)
    (n : Names σ b a) (k : (b.getD 0 0).val = 2) (hx : a.flight = some x) (hw : x.waits = false) (hs : x.sent < stages P.share.group.profile)
    {b' : Bytes} (h : advance P secrets σ i a x b' = some o) : Good η P.share j C N B w (entryCalls η P.share j M σ b o) o := by
  unfold advance at h
  simp only at h
  rw [if_neg (by omega)] at h
  unfold Names at n
  have ha := List.mem_of_getElem? e
  split at h
  · obtain rfl := Option.some.inj h
    exact good_closed f r hf (.refl r.tied) _
  rename_i x₁ σ₁ tk
  have one : σ₁.failed = false ∧ Thins σ.mem σ₁.mem ∧ σ₁.mem.attempts = σ.mem.attempts ∧ x₁.message = x.message ∧ x₁.view = x.view ∧
      x₁.sent = x.sent + 1 ∧ x₁.waits = true ∧ if x.sent + 1 = stages P.share.group.profile then ∃ κ ∈ σ.mem.kits, x₁.kit = some κ ∧
        κ.2.signers.val = a.signers ∧ κ.1 ∉ σ₁.mem.kits.map (·.1) ∧ (P.share.group.profile.kind = .First → η.pool (η.batch a.names[0]!.1) = η.batch κ.1.1)
      else x₁.kit = x.kit := by
    split_ifs at tk ⊢ with c
    · obtain ⟨u, κ, h1, h2, ⟨v, g, y, pool, h3, h4, h5, h6⟩, ⟨_, _, rfl⟩, rfl⟩ := takeKit_cases tk
      refine ⟨hf, thins_kit r.tied u, rfl, rfl, rfl, rfl, rfl, κ, List.mem_of_getElem? h1, rfl, h2, kit_gone r.tied h1, fun kind => ?_⟩
      obtain ⟨a', g', e', h4', nm, st⟩ := bound_some h3
      obtain rfl := Option.some.inj (e.symm.trans e')
      obtain rfl := Option.some.inj (h4.symm.trans h4')
      have hg := List.mem_of_getElem? h4
      obtain ⟨d, hd, q⟩ := (r.items g hg (r.bound g hg _ st).2).2.2 y pool h5 kind
      rw [show a.names[0]! = g.id by simp [nm], q, h6 d hd]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj tk)
      exact ⟨hf, .refl r.tied, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f₁, t₁, att, e1, e2, e3, e4, kit⟩ := one
  obtain ⟨⟨res, σ'⟩, h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨fl, h⟩ := stage_cases h'
  rw [f₁] at fl
  rcases res with z | ⟨sent, x'⟩
  · refine good_closed f r fl ?_ z
    rcases h with ⟨h, -⟩ | ⟨_, sp, -⟩
    exacts [h ▸ t₁, t₁.trans (thins_spend t₁.tied sp).1]
  rcases h with ⟨-, c⟩ | ⟨u, sp, c⟩
  · exact absurd rfl (c _)
  obtain ⟨rest, own, rfl⟩ := c _ _ rfl
  obtain ⟨t₂, att₂⟩ := thins_spend t₁.tied sp
  have fd (x' : Flying) : ((fly σ' i x').mem.attempts.find? (·.key = a.key)).bind (·.flight) = some x' :=
    find_flown t₂.tied.1 (by rw [att₂, att]; exact e)
  have g (x' : Flying) : (fly σ' i x').failed = false := fl
  simp only [entryCalls, g, n, k, hx, fd, Bool.false_eq_true, if_false, if_pos hs, Option.elim_some]
  refine good_one fl (takes_open f r e hx hw hs t₁ att (e3 ▸ sp) e1 e2 e3 e4 ?_) fun R W h1 h2 h3 _ v q ph rq => ?_
  · split_ifs at kit ⊢
    · obtain ⟨κ, k1, k2, k3, k4, -⟩ := kit
      exact ⟨κ, k1, k2, k3, k4⟩
    · exact kit
  · obtain ⟨-, -, M', -, ph'⟩ := r.flies e hx
    rw [if_neg (by omega)] at ph'
    rw [h1] at ph rq
    have : x.sent = π.last := by simpa [phase, hw, hs] using (Prod.mk.inj (Option.some.inj (ph'.symm.trans ph))).1
    rw [if_pos (by have := f.last.1; omega)] at kit
    obtain ⟨κ, -, k2, -, -, k5⟩ := kit
    rw [h2, ((r.attempts a ha).request q rq).1]
    simp only [view, k2, Option.elim_some, nameOf, k5 h3]

theorem good_entry (f : Fits η P.share j C) (ap : Approves P.share M (bytes A.message.val) (bytes A.mu.val)) (hf : σ.failed = false)
    (r : InBook η P.share j id σ.mem w B) (h : entry P A secrets σ b = some o) : Good η P.share j C N B w (entryCalls η P.share j M σ b o) o := by
  have err (z) : Good η P.share j C N B w (entryCalls η P.share j M σ b (.error z, σ)) (.error z, σ) :=
    calls_error hf ▸ good_thin (o := (.error z, σ)) f r hf (.refl r.tied)
  unfold entry at h
  simp only at h
  by_cases c0 : b.length < 10 ∨ 3 < (b.getD 0 0).val
  · rw [if_pos c0] at h; exact Option.some.inj h ▸ err _
  rw [if_neg c0] at h
  split at h
  · rename_i hn
    obtain rfl := Option.some.inj h
    split_ifs
    · have : (σ.mem.attempt ((b.drop 1).take 8) (b.getD 9 0).val).bind (σ.mem.attempts[·]?) = none := by
        cases hi : σ.mem.attempt ((b.drop 1).take 8) (b.getD 9 0).val <;> simp_all
      simp only [entryCalls, hf, this, Bool.false_eq_true, if_false]
      exact good_thin (o := (_, σ)) f r hf (.refl r.tied)
    · exact err _
  rename_i i a hn
  obtain ⟨i', h1, h2⟩ := Option.bind_eq_some_iff.1 hn
  obtain ⟨a', e, h3⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
  have n : Names σ b a' := by unfold Names; rw [h1]; exact e
  by_cases k3 : (b.getD 0 0).val = 3
  · rw [if_pos k3] at h
    obtain rfl := Option.some.inj h
    have g : (close σ i').failed = false := hf
    simp only [entryCalls, g, show _ = some a' from n, k3, Bool.false_eq_true, if_false]
    exact good_thin (o := (_, close σ i')) f r hf (thins_close r.tied _)
  rw [if_neg k3] at h
  by_cases c1 : a'.signers ≠ A.signers.val
  · rw [if_pos c1] at h; exact Option.some.inj h ▸ err _
  rw [if_neg c1] at h
  by_cases k0 : (b.getD 0 0).val = 0
  · rw [if_pos k0] at h
    obtain rfl := Option.some.inj h
    unfold start
    simp only
    split_ifs with c2
    · exact err _
    · have g (x' : Flying) : (fly σ i' x').failed = false := hf
      simp only [entryCalls, g, show _ = some a' from n, k0, Bool.false_eq_true, if_false]
      exact good_one hf (takes_top f r e (by simpa using c2) ap) fun _ _ _ _ _ _ => trivial
  rw [if_neg k0] at h
  split at h
  · exact Option.some.inj h ▸ err _
  rename_i x hx
  obtain ⟨hx, c⟩ := Option.filter_eq_some_iff.1 hx
  simp only [decide_eq_true_eq] at c
  split_ifs at h with k1
  · exact Option.some.inj h ▸ good_reply f r hf e n k1 hx (c.2.2 k1) _
  · have hw : x.waits = false := Bool.eq_false_iff.2 fun z => k1 (c.2.1 z)
    rcases Nat.lt_or_ge x.sent (stages P.share.group.profile) with hs | hs
    exacts [good_stage f r hf e n (by omega) hx hw hs h, good_release f r hf e n (by omega) hx hw hs h]

theorem answer_released (r : InBook η P.share j id σ.mem w B) (e : σ.mem.attempts[i]? = some a) (hx : a.flight = some x) {y}
    (hs : stages P.share.group.profile < x.sent) (h : advance P secrets σ i a x b = some (.ok y, σ')) :
    (∃ M', B.releases (nameOf η a.key) j = some (view η P.share M' x)) ∧ a.key ∉ σ'.mem.keys := by
  obtain ⟨l', -, M', -, ph⟩ := r.flies e hx
  have l := last_le P.share.group.profile
  refine ⟨⟨M', by rwa [if_pos hs] at ph⟩, ?_⟩
  unfold advance at h
  simp only at h
  rw [if_pos (by omega)] at h
  obtain ⟨⟨res, τ⟩, h', q⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, ⟨c, -⟩ | ⟨c, -⟩⟩ := release_cases h'
  · cases res <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and] at q
    rw [if_pos (by omega)] at q
    rw [← q.2]
    simp only [close, c]
    exact close_gone r.tied e
  · simp only at c; omega

theorem takes_entries (f : Fits η P.share j C) (ap : Approves P.share M (bytes A.message.val) (bytes A.mu.val)) :
    ∀ (n : ℕ) (σ : State) (b sent : Bytes) {B : Book π} {x σ'}, σ.failed = false → InBook η P.share j id σ.mem w B →
      entries P A secrets n σ b sent = some (x, σ') →
      Takes C N (allCalls η P.share j P A secrets M n σ b) B (InBook η P.share j id σ'.mem (if σ'.failed then none else w))
  | n, σ, [], _, B, _, _, hf, r, h => by
    obtain ⟨-, rfl⟩ : _ ∧ σ = _ := by cases n <;> exact Prod.mk.inj (Option.some.inj h)
    have : allCalls η P.share j P A secrets M n σ [] = [] := by cases n <;> rfl
    rw [this, hf]; exact r
  | 0, σ, _ :: _, _, B, _, _, hf, r, h => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [allCalls, hf]
    exact takes_closes f r (thins_closeFlights r.tied)
  | n + 1, σ, c :: b, sent, B, _, _, hf, r, h => by
    rw [entries] at h
    · obtain ⟨⟨res, τ⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨t, -, ok⟩ := good_entry (N := N) f ap hf r e
      rw [allCalls, e]
      · rcases res with z | ⟨len, more⟩
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact takes_append (t.mono fun _ r' => takes_closes f r' (thins_closeFlights r'.tied))
        · have g := ok _ rfl
          rw [g] at t
          exact takes_append (t.mono fun _ r' => takes_entries f ap n τ _ _ g r' h)
      · simp
    · simp

theorem signs_holds : Signs := fun π η P A secrets M j C N B w f ap => by
  refine ⟨fun σ b o hf r h => ⟨(good_entry f ap hf r h).1, (good_entry (N := N) f ap hf r h).2.1,
    fun i a e x hx y σ' hs h => answer_released r e hx hs h⟩, fun b x σ r h => ?_⟩
  unfold signs at h
  simp only at h ⊢
  split_ifs at h with c
  · rw [if_pos c]; exact takes_entries f ap _ _ _ _ rfl r h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [if_neg c]
    exact takes_closes f r (thins_closeFlights r.tied)

end Refine.Serac.Model
