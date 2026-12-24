import MoulinHelped.Sealed.Keys.RealKem.Witness.Signs
import MoulinHelped.Sealed.Keys.Witness.Further
/-! # A forgery within the premises, under the stand-in KEM -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
section
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority
open MoulinHelped.Sessions (types Memory)
open MoulinHelped.Sealed.Seen (needsAt tagsAt On sent put_at Stand)
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open Shared.Games Moulin.Proof
/-- The proof of moved, with the run named. -/
theorem moved' : ∃ (W : Wire six) (dec : _) (T : _) (N : ℕ) (key' : KeyInfo), N ≤ 23 ∧ key'.committee = 1 ∧ ∀ o, Akin (table Chain.table T 0) o →
    Budget (ran o (moving W dec N olds) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩).2.log ∧ Capped (ran o (moving W dec N olds) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩).2.log ∧ Keys.Stored (ran o (moving W dec N olds) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩).2.log key' := by
  obtain ⟨key, cy, W, dec, T, N, R, ⟨home, -, len⟩, c0, hW, held, bare', made⟩ := made_on
  let t := short key
  let key' : KeyInfo := { key with runNo := code 1, committee := 1 }
  let M (t' : Task six) (rid : Dig) := t' = .keygen 0 ∧ rid = 0 ∨ t' = t ∧ rid = 1
  let i₀ : Party six := ⟨0, by decide⟩; let i₁ : Party six := ⟨3, by decide⟩
  have h₀ : i₀ ∈ six.members 0 := by decide
  have h₁ : i₁ ∈ six.members 1 := by decide
  have o₀ : i₀ ∈ olds := by decide
  refine ⟨W, dec, T, N, key', len, rfl, fun o like => ?_⟩
  obtain ⟨x₀, c₀, d, P, b, E, r₀, n₀⟩ := made o like M (.inl ⟨rfl, rfl⟩)
  have f := akin_flat like
  have hw := akin_wide like
  have hM : M t 1 := .inr ⟨rfl, rfl⟩
  have look {c : Config (layered W)} (e : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (j) (m : j ∈ six.members 0) :=
    look_up (l := (c.state j).2.records) (e j ▸ (held j m).1) (e j ▸ (held j m).2)
  obtain ⟨x, c₅, q, v, r₅, n₅, last⟩ := six_rounds f hW hw n₀.tidy home c0 hM (akin_name like _)
    (fun _ _ _ => (akin_streams like ..).trans (if_neg one_ne)) n₀.recs n₀.free
    (fun i r => ⟨(n₀.line i r).1, fun k m => have z : r = 0 := ((n₀.line i r).2 k m).1.elim id id; ⟨.inl z, fun e => (one_ne (e.symm.trans z)).elim⟩⟩) (look n₀.recs)
  have apart (j) (m : j ∈ six.members 0) : j ∉ t.receivers := by show j ∉ six.members 1; revert j; decide
  have apart' (j) (m : j ∈ six.members 1) : j ∉ six.members 0 := fun w => apart j w m
  let S := t.receivers
  have : Nonempty (Seat six) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha st pm sh ag using fun i (m : i ∈ S) => n₅.seat i (mem_union_right _ m) fun e => e.2.1 m
  obtain ⟨c₆, r₆, w₆⟩ := ran_toEach (s := S) (x := fun _ => .copy 1 2) (y := fun _ => {})
    (d := fun i => { (c₅.state i).2 with procs := update (c₅.state i).2.procs 2 (some (a i)) }) f n₅.tidy.clear fun i m => by
      simp only [stepAt, Desk.step, Hop.eval_pure, n₅.free i 2 (by decide), if_true, ha i m]
  have t₆ := n₅.tidy.went w₆ (fun _ _ => nofun) fun i _ => ⟨n₅.tidy.armed i, fun _ => .inl⟩
  obtain ⟨y₁, d₁, q₁, u₁, p₁, f₁, g₁⟩ := last_rounds (a₅ := a) f hW hw t₆ c0 hM 1 n₅.carry (fun i m => ⟨by
    rw [w₆.desk, if_pos m]; dsimp only; rw [update_of_ne (by decide), ha i m], st i m, pm i m m, ag i m⟩) last
  obtain ⟨y₂, d₂, q₂, u₂, p₂, f₂, g₂⟩ := last_rounds (a₅ := a) f hW hw u₁ c0 hM 2 n₅.carry (fun i m => ⟨by
    rw [(f₁ i).2.2 2 (by decide), w₆.desk, if_pos m]; dsimp only; rw [update_self], st i m, pm i m m, ag i m⟩) last
  have run : ran o (moving W dec N olds) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((x.2, y₁, y₂), d₂) := by
    refine (ran_then o r₀).trans ?_
    rw [find_one (b := key) (fun i y m => by rw [(n₀.said i).1] at m; split_ifs at m <;> cases m; rfl)
      ⟨i₀, List.mem_finRange _, (n₀.said i₀).1.trans (if_pos h₀)⟩]
    exact (ran_then o r₅).trans ((ran_then o r₆).trans ((ran_then o q₁).trans ((ran_then o q₂).trans rfl)))
  have recs₆ (j) : (c₆.state j).2.records = (c₅.state j).2.records := by rw [w₆.desk]; split_ifs <;> rfl
  have ages₆ (j r) : ages c₆.log j r = ages c₅.log j r := by rw [w₆.ages]; split_ifs <;> rfl
  have kept (j) (m : j ∈ six.members 0) : (d₂.state j).2.records = (c₅.state j).2.records ∧ ∀ r, ages d₂.log j r = ages c₅.log j r := by
    have n : j ∉ S := apart j m
    exact ⟨by rw [(f₂ j).2.1 n, (f₁ j).2.1 n, recs₆], fun r => by rw [g₂, g₁, if_neg fun w => n w.1, ages₆]; rfl⟩
  have fresh (j) (m : j ∈ S) : ∃ l, (d₂.state j).2.records.map (fun z => (z.1, z.2.1)) = (key', cy 0) :: l ∧ ∀ y ∈ l, y = (key', cy 0) :=
    ⟨[(key', cy 0)], by rw [(f₂ j).1, (f₁ j).1, if_pos m, recs₆, n₅.recs, bare' j (apart' j m)]; rfl, fun _ => List.mem_singleton.1⟩
  have one (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  rw [run]
  refine ⟨fun t' rid w => ?_, ⟨one _ 0 fun y ⟨_, w⟩ => ?_, one _ 1 fun y ⟨_, _, _, w⟩ => ?_⟩, ?_⟩
  · rcases u₂.marks t' rid w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i₀, h₀, u₂.clear.clean _, (kept i₀ h₀).2 0 ▸ (n₅.line i₀ 0).1⟩
    · exact ⟨i₀, show i₀ ∈ everyone t from mem_union_left _ o₀, u₂.clear.clean _, (kept i₀ h₀).2 1 ▸ (n₅.line i₀ 1).1⟩
  · exact (u₂.marks _ y w).elim (·.2) (nomatch ·.1)
  · exact (u₂.marks _ y w).elim (nomatch ·.1) (·.2)
  · obtain ⟨l, e, -⟩ := fresh i₁ h₁
    obtain ⟨z, m, e⟩ := List.mem_map.1 (e.symm ▸ List.mem_cons_self : (key', cy 0) ∈ (d₂.state i₁).2.records.map fun z => (z.1, z.2.1))
    exact (show z.1 = key' from congrArg Prod.fst e) ▸ u₂.stored i₁ z m
end
namespace Stand
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
variable {G : Setup} {W : Wire G} {α β : Type} (dec : Bytes → Inner G)
theorem m_all (s x) : Mute (toEach W s x) := mute_each fun i => by split_ifs; exacts [mute_tell .., trivial]
theorem m_hashed (x) : Mute (hashed W x) := ⟨rfl, fun _ => trivial⟩
theorem m_meet (p t) : Mute (meetOn W p t) :=
  (m_all ..).bind fun _ => Mute.bind (mute_each fun _ => by exact ⟨rfl, fun _ => trivial⟩) fun _ => (m_hashed _).bind fun _ => (m_hashed _).bind fun _ => (m_all ..).bind fun _ => trivial
theorem m_reply (t s sp x aux) : Mute (replyOn W dec t s sp x aux) := by
  refine Mute.bind (mute_each fun i => ?_) fun _ => Mute.bind (mute_each fun _ => m_hashed _) fun _ => (m_hashed _).bind fun _ => trivial
  unfold openIn; split
  exacts [trivial, ⟨rfl, fun _ => trivial⟩, trivial]
theorem m_round (p t sp x) : Mute (roundOn W dec p t sp x) := (m_reply dec ..).bind fun _ => (m_all ..).bind fun _ => trivial
theorem m_rounds (p t) : ∀ k x, Mute (roundsOn W dec p t k x)
  | 0, _ => trivial
  | k + 1, x => (m_rounds p t k x).bind fun _ => m_round dec ..
theorem m_closing (t x p) : Mute (closing W dec t x p) :=
  (m_reply dec ..).bind fun _ => (m_all ..).bind fun _ => (m_reply dec ..).bind fun _ => (m_all ..).bind fun _ => (m_reply dec ..).bind fun _ => m_all ..
theorem m_moving (N S) : Mute (moving W dec N S) := by
  refine Mute.bind ((((m_meet 0 _).bind fun x => m_rounds dec 0 _ (N + 1) x).bind fun x => m_round dec 0 _ true x).bind fun x => m_rounds dec 0 _ 5 x) fun made => ?_
  split
  · exact ((m_meet 1 _).bind fun x => m_rounds dec 1 _ 4 x).bind fun _ => (m_all ..).bind fun _ => (m_closing dec ..).bind fun _ => (m_closing dec ..).bind fun _ => trivial
  · trivial
theorem up' {Q : Type} {R : Q → Type} (o : Q → Bool) (p : Prog Q R α) : ∀ {a b}, a ≤ b → Law.Calls o p a → Law.Calls o p b := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw q k ih => exact fun l h b hb => ih b l (h b hb)
  | ask x k ih => exact fun l h => ⟨h.1.trans l, fun r => ih r (Nat.sub_le_sub_right l _) (h.2 r)⟩
theorem carry_calls (c) (a : β) (p : Net W α) : ∀ n, Mute p → Law.Calls (fun _ => true) p n →
    Law.Calls c ((fun _ => a) <$> p.via (RealKem.carried (K := stand))) n := by
  induction p with
  | ret => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n m h b hb => ih b n (m b) (h b hb)
  | ask x k ih =>
    intro n m h
    cases x with
    | oracle z => exact ⟨(Bool.toNat_le _).trans h.1, fun r => up' c _ (Nat.sub_le_sub_left (Bool.toNat_le _) n) (ih r _ (m.2 r) (h.2 r))⟩
    | step i run x => exact ⟨(Bool.toNat_le _).trans h.1, fun r => up' c _ (Nat.sub_le_sub_left (Bool.toNat_le _) n) (ih r _ (m.2 r) (h.2 r))⟩
    | corrupt => cases m.1
    | ideal => cases m.1
set_option exponentiation.threshold 1024 in
theorem winsWithin : RealKem.WinsWithin := by
  obtain ⟨W, dec, T, N, key', len, com, run⟩ := moved'
  let o := zeroed (table Chain.table T (0 : Table six))
  have like : Akin (table Chain.table T 0) o := akin_zeroed fun _ _ => rfl
  have nc : RealKem.NoCoins o := fun _ _ _ _ => rfl
  obtain ⟨b, cap, st⟩ := run o like
  obtain ⟨-, tw, -⟩ := twin_ran (akin_flat like) nc (m_moving (W := W) dec N olds) twin_start
  generalize Seen.ran o (moving W dec N olds) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = y at b cap st tw
  let r : Row := Class.c32.row
  let σ := Correct.assemble (key'.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least r 0 (enc' 14 0) 0))
  obtain ⟨msg, new⟩ := Infinite.exists_notMem_finset (y.2.log.events.filterMap fun | .step _ _ (.inl (.sign r)) _ _ => some r.msg | _ => none).toFinset
  have all : Law.Calls (fun _ => true) (moving W dec N olds) (2 ^ 12) :=
    ((Further.pay_moving (fun x => Bool.toNat_le _) dec N olds).up (show (N + 21) * 20 ≤ _ by omega)).calls
  have pay (c) := carry_calls c ((key', msg, σ) : Claim) _ _ (m_moving (W := W) dec N olds) all
  refine ⟨stand, six, W, dec, N, olds, (key', msg, σ), 2 ^ 12, 2 ^ 12, 2 ^ 12, stand_sized, stand_fail, stand_spread,
    ⟨⟨six_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own]⟩, fun _ => pay _, ⟨fun _ => pay _, fun _ => pay _⟩,
    rfl, com, forges (play_mem (o := o) rfl _) ?_⟩
  have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key'.pk 0) msg σ) = .pure True := More.accepted_zero key' _ msg _ fun _ => rfl
  have valid : fixed o ((layered W).verify y.2.log.pub (key'.rho, high key'.t) msg σ) = .pure True := by
    show fixed o (Prog.via _ _ : Prog _ _ Prop) = _
    rw [lifted o]
    erw [acc]
  show fixed o ((layered W).verify _ _ msg σ >>= _) = _
  rw [fixed_bind, tw.log, valid, PMF.pure_bind]
  refine congrArg PMF.pure (eq_true ⟨trivial, st, fun ⟨k, S, ts, _, _, _, _, _, big, ap⟩ => ?_, b, cap⟩)
  obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) big.ge)
  obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
  exact new (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, m, rfl⟩))
end Stand
end MoulinHelped.Sealed.Keys.Seen
