import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundCode
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundEnd
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundLong
open Common Refine.MoulinMajorityFull.Coordinator.Cf Rust moulin_majority_full.coordinator
open MoulinMajority moulin_majority_full.coordinator moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {F : coordinator.Round} {M : Round G} {b : Board G}

theorem nothing_spec : nothing ⦃ y => toldOf y = {} ⦄ :=
  Cf.nothing_spec
theorem join_spec (y more : plan.Finding) (h : y.cheaters.val.length + more.cheaters.val.length ≤ Usize.max) :
    coordinator.join y more ⦃ r => toldOf r = (toldOf y).join (toldOf more) ⦄ :=
  Cf.join_spec y more h
theorem blame_spec (h : QuorumFits c t) {p} (hp : At t p j) (d : Slice U8) (y : plan.Finding)
    (hy : y.cheaters.val.length + y.pairs.val.length < 2 ^ 16) : coordinator.blame c p d y ⦃ r => toldOf r = blame t j (bytes d.val) (toldOf y) ⦄ :=
  Cf.blame_spec h hp d y hy
open Refine.MoulinMajorityFull.Coordinator.Cf
theorem round_new_spec [X : Rust.Ext] {a : alloc.sync.Arc quorum.Quorum} (h : QuorumFits a.val t) (hb : b.Sound t) (y : Outbound)
    (sh : b.fields = if t.slots ≠ 0 then t.rounds.getD b.n [] else codeFields b.fields)
    (e : List.Forall₂ (FieldIs t b.n b.summed) y.fields.val (codeFields b.fields)) (tb : List.Forall₂ (Tabled t b.covers) y.fields.val (codeFields b.fields))
    (rd : Read t y.fields.val b.fields) (word : ∀ k f, (codeFields b.fields)[k]? = some f → Added f → (owned y.data.val).getD k [] = b.word)
    (sums : ∀ k m, (codeFields b.fields)[k]? = some (.packed m) → m ≠ 2 → (owned y.data.val).getD k [] = b.sums) :
    coordinator.Round.new y.fields y.data a ⦃ F => RoundIs a.val t F (.new t b) ∧ F.fields = y.fields ∧ b.Worded t ∧
      ∀ j ∈ t.parties, ¬ b.Awaits t j → (b.parts t j []).isSome ⦄ := by
  obtain ⟨st, few, wd⟩ := sound_stands h hb (fun z => sh.trans (if_pos z)) e tb
  obtain ⟨j, m, aw⟩ := hb.2.1
  have once : ∀ (k k' : ℕ) m m', b.code.fields[k]? = some (.packed m) → b.code.fields[k']? = some (.packed m') → k = k' := fun k k' m m' u w => by
    by_cases z : t.slots = 0
    · obtain ⟨_, -, s⟩ := forall₂_left st.flip _ (List.mem_of_getElem? u); exact (s.formal.1 z).elim
    · rw [if_pos z] at sh; exact (packed_at h z).2 k k' m m' (by rw [← sh]; exact u) (by rw [← sh]; exact w)
  have rd' : Read t y.fields.val b.code.fields := fun z => (rd z).trans (by simp only [Board.code, List.any_eq_true, mem_code]; exact
    ⟨fun ⟨f, m, u⟩ => ⟨f, ⟨m, by rintro e rfl; cases u⟩, u⟩, fun ⟨f, m, u⟩ => ⟨f, m.1, u⟩⟩)
  obtain ⟨F, eF, ⟨u, ef⟩, -⟩ := spec_imp_exists (Cf.round_new_spec (b := b.code) h y.fields y.data st ((List.length_filter_le _ _).trans few) ⟨j, m, awaits_code.2 aw⟩
    word sums tb rd' once)
  rw [eF]
  exact (spec_ok _).2 ⟨⟨new_code (t := t) (b := b) ▸ u, sh, nofun⟩, ef, wd, fun j _ => idle_parts⟩
theorem whole_spec (e : RoundIs c t F M) : F.whole ⦃ r => r = decide (M.owing t = []) ⦄ :=
  Cf.whole_spec (M := M.code) e.code
theorem round_owing_spec (h : QuorumFits c t) (e : RoundIs c t F M) : F.owing ⦃ r => Rust.nats r.val = (M.owing t).map t.partyList.idxOf ⦄ :=
  Cf.round_owing_spec (M := M.code) h e.code
theorem round_sends_spec (h : QuorumFits c t) (e : RoundIs c t F M) {p} (hp : At t p j) : F.sends p ⦃ r => r = decide (M.b.Awaits t j) ⦄ :=
  spec_mono (Cf.round_sends_spec (M := M.code) h e.code hp) fun _ u => u.trans (decide_eq_decide.2 awaits_code)
theorem told_spec (h : QuorumFits c t) (e : RoundIs c t F M) : F.told ⦃ r => r.map (·.val) = M.b.told ⦄ :=
  told_code h e ▸ Cf.told_spec e.code
variable [X : Rust.Ext]
theorem round_take_spec (h : QuorumFits c t) (e : RoundIs c t F M) {p} (hp : At t p j) (d : Slice U8) :
    F.take p d ⦃ r F' => match M.take t j (bytes d.val) with
      | none => r = .Err .NoRun ∧ F' = F
      | some none => r = .Err .BadMessage ∧ F' = F
      | some (some (_, M')) => r = .Ok () ∧ RoundIs c t F' M' ∧ F'.fields = F.fields ⦄ := by
  refine spec_mono (Cf.round_take_spec h e.code hp d) ?_
  rintro ⟨r, F'⟩ u
  simp only [uncurry', Round.take, show M.code.taken = M.taken from rfl, code_b, parts_code] at u ⊢
  split_ifs at u ⊢ with tk
  · exact u
  cases q : M.b.parts t j (bytes d.val) with
  | none => rw [q] at u; exact u
  | some x =>
    rw [q] at u
    refine ⟨u.1, ⟨?_, e.shape, fun i y m => ?_⟩, u.2.2⟩
    · convert u.2.1 using 1
      refine congrArg₂ (Round.mk _) (funext fun i => (code_got i).trans ?_) rfl
      by_cases a : i = j
      · subst a; simp
      · simp [a, code_got]
    · by_cases a : i = j
      · subst a; simp only [Function.update_self, Option.mem_def, Option.some.injEq] at m ⊢
        exact ⟨mem_olds.1 (at_mem hp), trivial, _, m ▸ q⟩
      · simpa [a] using e.got i y (by simpa [a] using m)
theorem replies_spec (h : QuorumFits c t) (e : RoundIs c t F M) (full : M.Full t) (word : M.b.Worded t) (n : Usize) :
    F.replies n ⦃ r => if M.b.Squared t M.m then ∃ y rs, r = .Ok (y, rs) ∧ cargoAt t M.b.n y = M.b.cargo t M.m ∧ y.common.val.val.length ≤ 2 ^ 44 ∧
      y.held.val.map (owned ·.val) = M.code.b.fields.zipIdx.map (heldC F.fields.val M.code.b t M.code.m) ∧
      rs.val.map replyOf = t.partyList.map fun j => if j ∈ M.b.readers t then (M.b.common t M.m, M.b.own t M.m j, n.val) else ([], [], n.val)
      else ∃ x, r = .Err x ⦄ := by
  refine spec_mono (replies_at h e.code (full_code full) (worded_code word) n) fun r u => ?_
  rw [squared_code] at u
  split_ifs at u ⊢
  · obtain ⟨y, rs, a1, a2, a3, a4, a5⟩ := u
    exact ⟨y, rs, a1, cargo_code h e full a2 a3, a4, a3, by simpa only [readers_code, a2, common_code h e full, own_code h e full] using a5⟩
  · exact u
theorem computes_longHash (y : Bytes) : Computes X.toTables (longHash y) (X.hashed "message" (X.longParts y)) :=
  Cf.computes_longHash y
theorem untagged_spec (h : QuorumFits c t) (e : RoundIs c t F M) {p} (hp : At t p j) (d : Slice U8) {x} (hx : M.b.parts t j (bytes d.val) = some x) :
    replay.untagged F.fields.deref c p d ⦃ r => bytes r.val = X.hashed "message" (X.longParts (untagged x)) ⦄ :=
  untagged_bare (msg_of hx) ▸ Cf.untagged_spec (b := M.b.code) h _ (by rw [Plan.deref_val]; exact e.code.fields) e.code.few hp d (by rw [parts_code, hx]; rfl)
end Refine.MoulinMajorityFull.Coordinator
