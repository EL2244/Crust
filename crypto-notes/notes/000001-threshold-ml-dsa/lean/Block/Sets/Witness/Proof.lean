import Block.Sets.Witness.Sign
import Block.Signer.Witness.Tools
import Common.Threshold.Refused.Proof.Bearing
/-! # Proofs of the witnesses and of the controls -/
noncomputable section
namespace Block.Sets.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open BlockSigner (KeySet Rule Params)
open Block.Witness hiding caps table
open Block.Witness.Stops (Keeps shows)
open Block.Middle (Table fixed_bind' law_then law_ora law_digest law_plain blank fetched fetched_got)
open Middle (real law_pick noDraw_pickOf noDraw_assemble plain_assemble)
open Moulin.IdealSigner.Strong.Witness (spot spot_at mono_inj)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]

theorem adv_pos {α : Type} {A : Adversary (scheme caps) α} {win : Goal (scheme caps) α}
    (h : ∀ i c, At (.init _) c [] [] .init .empty (.init _) → Can table (A i) c fun a c' => True ∈ (fixed table (win a c')).support) :
    0 < (model caps).adv (.random Oracle.law) {1} win A := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ nofun
  obtain ⟨r, hr, w⟩ := h _ ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩
    ⟨⟨funext fun i => by simp [Log.Corrupt, bad], fun _ _ _ => by simp [Log.Started], fun _ _ _ => by simp [Log.Noted], fun _ _ _ _ _ _ => by simp⟩,
      rfl, rfl, fun _ _ => id⟩
  exact mem_bind 0 zero_key ((Block.Middle.fixed_bind' table _ _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, w⟩)
/-- Key generation ran, and no resharing. -/
def Still (R : Runs) : Prop := (0, .keygen com (.keygen 0)) ∈ R ∧ ∀ n h new aux, (n, .reshare h new aux) ∉ R
variable {msg : Bytes} {w : Log (scheme caps)} {notes} {R : Runs}
theorem party {c : ℕ} {P : ℕ → Prop} : w.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem unmoved (C : Still R) (T : Told w R notes) {s h new} : ¬ (model caps).Agreed w s h new ∨ h.com.T ≤ #{c ∈ h.com.parties | bad c} := by
  have no (c n aux) : ¬ w.Started c n (.reshare h new aux) := fun e => C.2 _ _ _ _ ((T.started ..).1 e).2
  cases s
  · exact .inl fun ⟨aux, c, _, p⟩ => let ⟨n, e⟩ := party.1 p; no c n aux e
  · by_cases a : (model caps).Agreed w true h new
    · obtain ⟨aux, a⟩ := a
      refine .inr (le_trans a (card_le_card fun c hc => ?_))
      rw [@mem_filter _ _ (_)] at hc ⊢
      refine ⟨hc.1, hc.2.elim (fun p => let ⟨n, e⟩ := party.1 p; (no c n aux e).elim) fun p => by_contra fun b => p ⟨party.2 trivial, fun q => ?_⟩⟩
      exact b (T.corrupt ▸ (party.1 q).1)
    · exact .inl a
theorem stays (C : Still R) (T : Told w R notes) {s h new} (e : h = hold0) : ¬ (model caps).Agreed w s h new :=
  (unmoved C T).resolve_right (by subst e; exact not_le.2 (by convert fit.2.2.2))
theorem line (C : Still R) (T : Told w R notes) {s h} (l : (model caps).Line w s hold0 h) : h = hold0 := by
  induction l with
  | first => rfl
  | next _ a _ _ ih => exact absurd a (stays C T ih)
theorem bears {P : ℕ → Prop} {i : DecidablePred P} (h : ∀ c, P c → bad c) : (model caps).tolerates com (@filter _ P i com.parties) := by
  have : #(@filter _ P i com.parties) ≤ 1 := (card_le_card fun c hc => mem_singleton.2 (h c (mem_filter.1 hc).2)).trans (card_singleton 1).le
  exact ⟨this.trans_lt Nat.one_lt_two, this⟩
theorem protects (C : Still R) (T : Told w R notes) (hn : (0, .key key0) ∈ notes) (s) : (model caps).Protects w s hold0 := by
  refine ⟨.inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (T.started ..).2 ⟨rfl, C.1⟩, (T.noted ..).2 ⟨rfl, hn⟩⟩⟩, fun h r => ?_⟩
  obtain rfl : h = hold0 := by
    induction r with
    | first => rfl
    | next _ a ih => exact absurd a (stays C T ih)
  exact bears fun c p => by_contra fun b => p ⟨party.2 trivial, fun q => b (T.corrupt ▸ (party.1 q).1)⟩
theorem fixed_verify (k) : fixed table ((scheme caps).verify () key0 msg (sig0 k)) = .pure True :=
  (Hop.fixed_eval table (p := (scheme caps).verify () key0 msg (sig0 k)) fun _ _ _ _ _ => trivial).trans
    (congrArg _ (eq_true ((Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ k))))
theorem mem_then {α β : Type} {p : Prog Oracle Oracle.Answer α} {k : α → Prog Oracle Oracle.Answer β} {b} (a) (h : a ∈ (fixed table p).support)
    (h' : b ∈ (fixed table (k a)).support) : b ∈ (fixed table (p >>= k)).support :=
  (Block.Middle.fixed_bind' table p k).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem mem_mapM {α : Type} {f : α → Prog Oracle Oracle.Answer Prop} (l : List α) (h : ∀ y ∈ l, True ∈ (fixed table (f y)).support) :
    l.map (fun _ => True) ∈ (fixed table (l.mapM f)).support := by
  induction l with
  | nil => exact mem_pure _
  | cons y l ih =>
    rw [List.mapM_cons]
    exact mem_then True (h y List.mem_cons_self) (mem_then _ (ih fun y m => h y (List.mem_cons_of_mem _ m)) (mem_pure _))
theorem mem_true {P : Prop} (h : P) : True ∈ (fixed table (pure P : Prog Oracle Oracle.Answer Prop)).support :=
  (PMF.mem_support_pure_iff ..).2 (eq_true h).symm
omit U in
theorem forges : Forges := fun msg => lt_of_lt_of_le (adv_pos (win := (model caps).unanswered 4) fun _ c A => by
  have C : Still runs0 := ⟨List.mem_singleton_self _, by simp⟩
  refine .bind ((sure_keygen A).can.mono ?_)
  rintro _ c ⟨rfl, B, -, A⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((sure_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).can.mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  refine .pure ?_
  have new : (model caps).New c.log c.log.Answered true 4 ⟨hold0, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line C A.told l
    refine absurd e (not_le.2 (bears fun x p => p.elim (fun ⟨y, p⟩ => ?_) fun p => ?_).1)
    · obtain ⟨n, -, p⟩ := party.1 p; simpa using ((A.told.noted ..).1 p).2
    · exact by_contra fun b => p ⟨party.2 trivial, fun q => b (A.told.corrupt ▸ (party.1 q).1)⟩
  exact mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, protects C A.told (List.mem_singleton_self _) _⟩))
    (mem_true ⟨trivial, new⟩)) (((Common.Threshold.Refused.Proof.bearingPlain _ _ _ _ (model caps)).2.2.2 _ {1} 4).1 _).2.1
theorem built_at {K c m b B sid a} (A : At K c R notes m b B) (C : Still R) (key : (0, .key key0) ∈ notes) (kept : ∀ n h, (n, .erased h) ∉ notes)
    (r₁ : (sid, .coordinate (req sid a msg)) ∈ R) (r₂ : (sid + 3, .sign (req sid a msg)) ∈ R)
    (one : ∀ y, (sid, y) ∈ notes ↔ y = .signature (sig0 pick0.offset)) (st : m.stored 0 = some ⟨hold0, false, 0, 0⟩)
    (ld : m.loaded sid = some ⟨blk, sid + 2, 0, hold0, 0, 0⟩) (got : m.got sid false = gotAt sid) (S : Sent sid a msg B) :
    True ∈ (fixed table (built (⟨hold0, 0, sid⟩, req sid a msg) c)).support := by
  have T := A.told
  obtain ⟨v, s₁, s₂, s₃, s₄⟩ := S
  have pair (a L) : Pair01 ⟨sid, blk, a, L⟩ := ⟨rfl, empty_subset _⟩
  have tied : Built c.log id c.state (shown c.shared.2 c.log.Corrupt msg) 0 ⟨hold0, 0, sid⟩ (req sid a msg) := by
    refine ⟨sid, a, 0, 0, 0, rfl, fun y o l σ e s => (T.last _ _ _ _ _ _ e s).trans (by rw [add_zero]; rfl), fun i hi hon => ?_⟩
    obtain rfl : i = 0 := (mem_insert.1 hi).resolve_right fun e => hon (T.corrupt ▸ mem_singleton.1 e)
    rw [A.state, T.corrupt, show c.shared.2 = B from congrArg Prod.snd A.shared]
    exact ⟨_, ld, rfl, rfl, congrArg (·.pub a) got, 0, Field.v.of v, 0, 0, shows (pair _ _) s₁, rfl, shows (pair _ _) s₂,
      by rw [Field.of_self]; exact shows (pair _ _) s₃, by rw [Field.of_self]; exact shows (pair _ _) s₄, rfl⟩
  have mine (x) : own (((c.state 0).stored 0).elim 0 (·.dq)) x = 0 := by rw [A.state, st]; exact own_zero x
  have noted (y) : y ∈ c.log.notes 0 sid ↔ y = .signature (sig0 pick0.offset) := by
    have := T.noted 0 sid y
    rw [eq_self, true_and, one] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (T.corrupt ▸ party.1 q)⟩
  have live : (model caps).Live c.log true ⟨hold0, 0, sid⟩ (req sid a msg) := by
    refine ⟨T.corrupt ▸ by simp [bad], (T.started ..).2 ⟨rfl, r₁⟩, ⟨Subset.rfl, le_rfl, fun x hx cl => ?_, .inl rfl⟩,
      bears fun x p => by_contra fun b => p (clean b), protects C T key _, .first⟩
    obtain rfl : x = 0 := (mem_insert.1 hx).resolve_right fun e => cl.2 (party.2 (T.corrupt ▸ mem_singleton.1 e))
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨rfl, C.1⟩), (T.noted ..).2 ⟨rfl, key⟩⟩), fun p => ?_,
      party.2 ⟨sid + 3, (T.started ..).2 ⟨rfl, r₂⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; exact kept _ _ ((T.noted ..).1 p).2
  exact mem_then _ (PMF.support_nonempty _).some_mem (mem_then True (mem_then True (mem_then _ (mem_mapM _ fun y m => by
    obtain rfl := (noted y).1 m; exact mem_of_eq (fixed_verify _)) (mem_true ⟨True, List.mem_map.2 ⟨_, (noted _).2 rfl, rfl⟩, trivial⟩))
    (mem_true ⟨live, trivial⟩)) (mem_true ⟨trivial, fun x _ => (mine x).symm ▸ tied⟩))
theorem signs_pos {l} (h : ∀ c B, Fresh B 16 → At (.init _) c runs0 [(0, .key key0)] held prep0 B →
    Sure table (l.mapM fun x => sign key0 0 x.1 x.2.1 x.2.2) c fun r c' => ∀ x ∈ r, True ∈ (fixed table (built x c')).support) : 0 < signs l :=
  adv_pos fun _ c A => by
    have : Sure table (do let (key, dq) ← keygen; l.mapM fun x => sign key dq x.1 x.2.1 x.2.2) c
        fun r c' => ∀ x ∈ r, True ∈ (fixed table (built x c')).support :=
      .bind ((sure_keygen A).mono (by rintro _ c ⟨rfl, B, F, A⟩; exact h c B F A))
    refine Can.mono this ?_
    rintro _ c' ⟨r, rfl, h⟩
    exact mem_then _ (mem_mapM r h) (mem_true (by simp))
theorem holds0 {sid} (h : 0 < sid) : Holds sid held :=
  ⟨h, stored_0, by simp [held, Machine.store, Machine.set, fetched_got], fun _ e => e.elim⟩
theorem setOf_mem (sid) : setOf sid ∈ U.D.sets := by
  unfold setOf; cases U.D <;> simp only [KeySet.sets] <;> (try split_ifs) <;> simp
omit U in
theorem opens0 (D R) {sid} (h : 0 < sid) : letI := rules D R; Opens sid prep0 := by
  letI := rules D R
  rw [prep0, name0]
  refine ⟨fun s e => by simp [Prep.give, Prep.empty, show s ≠ 0 by omega], fun x e => ?_, rfl, Nat.one_pos, le_rfl, le_rfl, ?_⟩
  · rcases e with rfl | e; exacts [h, e.elim]
  · exact sum_pos (fun _ _ => Nat.one_pos) ⟨_, setOf_mem 0⟩
omit U in
theorem delivers : Delivers := fun D R sp sid pos a msg => by
  letI := rules D R
  have old : ∀ r ∈ runs0, r.1 < sid := by simpa using pos
  have C : Still (runs1 sid a msg runs0) := ⟨by simp [runs1], by simp [runs1]⟩
  refine ⟨signs_pos fun c B F A => ?_, fun sid' far a' msg' ne => signs_pos fun c B F A => ?_⟩ <;> simp only [List.mapM_cons, List.mapM_nil] <;>
    refine .bind ((sure_sign sp (holds0 pos) (opens0 D R pos) (F.mono (by omega)) old (Nat.zero_le _) A).mono ?_) <;>
    rintro _ c ⟨rfl, B, S, F, A⟩
  · refine .bind (.pure (.pure ?_))
    simp only [List.mem_singleton, forall_eq]
    exact built_at A C (by simp [notes1]) (by simp [notes1]) (by simp [runs1]) (by simp [runs1]) (by simp [notes1, pos.ne']) stored_0 (loaded_1 (a := a)) got_1 S
  have h₀ := holds0 pos
  have o₀ := opens0 D R pos
  have h₁ : Holds sid' (fm sid a msg held) := ⟨by omega, h₀.stored, got_0' h₀, fun x e => by
    rcases e with rfl | e; exacts [by omega, e.elim]⟩
  have two : 2 ≤ caps.blocks := by
    have : ({setOf sid, setOf sid'} : Finset Params) ⊆ D.sets := insert_subset (setOf_mem _) (singleton_subset_iff.2 (setOf_mem _))
    exact (card_pair ne).ge.trans ((card_le_card this).trans_eq (card_eq_sum_ones _))
  have coins : (prep1 sid prep0).coins = [(sid, level)] := by rw [prep0, name0]; rfl
  have o₁ : Opens sid' (prep1 sid prep0) := by
    refine ⟨fun s e => ?_, fun x e => ?_, by rw [coins]; simp; omega, by rw [Allowed, coins]; show _ < 1; simp [ne], ?_⟩
    · have := o₀.new s (by omega)
      exact ⟨(update_of_ne (by omega) ..).trans this.1, (update_of_ne (by omega) ..).trans this.2⟩
    · rcases e with rfl | e; exacts [show sid < sid' by omega, (o₀.fetched x e).trans (by omega)]
    · rw [prep0, name0]; exact ⟨le_rfl, le_rfl, two⟩
  refine .bind (.bind ((sure_sign sp h₁ o₁ (F.mono (by omega)) (by simp [runs1]; omega) le_rfl A.rebase).mono ?_))
  rintro _ c ⟨rfl, B', S', -, A⟩
  refine .bind (.pure (.pure (.pure ?_)))
  have C' : Still (runs1 sid' a' msg' (runs1 sid a msg runs0)) := ⟨by simp [runs1], by simp [runs1]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  obtain ⟨v, s₁, s₂, s₃, s₄⟩ := S
  exact ⟨built_at A C' (by simp [notes1]) (by simp [notes1]) (by simp [runs1]) (by simp [runs1])
      (fun y => by simp [notes1, pos.ne', show sid ≠ sid' by omega, show sid ≠ sid' + 3 by omega, show sid ≠ sid' + 1 by omega]) stored_0
      ((update_of_ne (by omega) ..).trans (loaded_1 (a := a))) ((fetched_got ..).trans ((if_neg (by omega)).trans got_1))
      ⟨v, A.keeps _ _ s₁, A.keeps _ _ s₂, A.keeps _ _ s₃, A.keeps _ _ s₄⟩,
    built_at A C' (by simp [notes1]) (by simp [notes1]) (by simp [runs1]) (by simp [runs1])
      (fun y => by simp [notes1, show sid' ≠ sid by omega, show sid' ≠ sid + 3 by omega, show sid' ≠ sid + 1 by omega, show sid' ≠ 0 by omega])
      stored_0 (loaded_1 (a := a')) got_1 S'⟩
omit U in
theorem spells : Spells := fun {U} => ⟨⟨rfl, rfl⟩, fun file k hk n => by
  let x := Nat.ofDigits 256 (file.map Fin.val ++ [1])
  have f (b : ℕ) (hb : b < 2) : fileOf (2 * (n + 1).pair x + b) = file := by
    rw [fileOf, show (2 * (n + 1).pair x + b) / 2 = (n + 1).pair x by omega, Nat.unpair_pair, Nat.digits_ofDigits 256 (by norm_num) _
      (fun d e => by rcases List.mem_append.1 e with e | e
                     · obtain ⟨y, -, rfl⟩ := List.mem_map.1 e; exact y.2
                     · rw [List.mem_singleton.1 e]; norm_num) (fun _ => by simp), List.dropLast_concat, List.map_map]
    exact (List.map_congr_left fun y _ => by simp).trans (List.map_id _)
  have big := Nat.left_le_pair (n + 1) x
  obtain ⟨D, R, co⟩ := U
  cases D <;> cases k <;> simp [KeySet.sets] at hk
  exacts [⟨_, by omega, f 0 (by omega), by simp [setOf]⟩, ⟨_, by omega, f 1 (by omega), by simp [setOf]⟩,
    ⟨_, by omega, f 0 (by omega), rfl⟩, ⟨_, by omega, f 0 (by omega), rfl⟩]⟩
omit U in
theorem repeated : Repeated := fun {U} four zero i n m sid a msg c W b hb => by
  have r (A w) : BlockSigner.Repeats U.D (BlockSigner.moved U.D U.R (fileOf sid) A w) := four ▸ BlockSigner.Witness.repeats zero ..
  rw [online, show m.loaded sid = some b from hb]
  simp only [Option.elim, openV, pick, BlockSigner.pick, if_pos (r _ _), pure_bind, Option.map_none]
omit U in
theorem capped : Capped := fun R b s k sid e j ne => by
  simp only [Tosses, Allowed, e, j, true_and, List.lookup_cons, beq_eq_false_iff_ne.2 ne, List.lookup_nil, List.countP_singleton,
    decide_eq_true_eq]
  show _ < 1 ↔ _
  by_cases c : @setOf (rules .four R) s = @setOf (rules .four R) sid
  · simp [c]
  · simp [c, Ne.symm c]
end Block.Sets.Witness
