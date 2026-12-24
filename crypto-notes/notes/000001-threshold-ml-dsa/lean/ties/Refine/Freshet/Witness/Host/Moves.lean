import Refine.Freshet.Proof.Game.Dealt
import Refine.Freshet.Proof.Holding
/-! # The moves of honest parties, one at a time -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function
open Refine.RangeKeys.Spec (cut pack zeros lagrange points numbers Expands)
open Refine.RangeKeys (Wide Gives)
open Refine.Nilas.Code (value value_ok sigOf Hashed)
open _root_.Freshet
variable [Lock] {Y : Setting}

theorem step_returns {α : Type} {r : Result (core.result.Result α freshet.Abort)} {y : α} (e : r = ok (.Ok y)) (s : State Y)
    (f : α → Views.O Y.St (Said × State Y)) : step r s f = f y := by
  rw [step, value_ok e]
theorem stepOn_returns {α : Type} {i : Party Y} {T : table.Table} {r : Result (core.result.Result α freshet.Abort × holding.Holding)}
    {y : α} {h} (e : r = ok (.Ok y, h)) (s : State Y) (f : α → State Y → Views.O Y.St (Said × State Y)) :
    stepOn i T r s f = f y { s with held := update s.held i (some (T, h)) } := by
  rw [stepOn, value_ok e]; exact step_returns rfl _ _
omit [Lock] in
theorem map_ok {α β : Type} (f : α → β) (v : α) : f <$> ok v = ok (f v) := bind_tc_ok v _
omit [Lock] in
theorem vec_fits {b : Bytes} (h : b.length < 2 ^ 32) : ∃ v, vec b = ok v ∧ bytes v.val = b := by
  have := usize_big
  exact ⟨_, dif_pos (by omega), by simp⟩
theorem signs_ok (hw : Wide) {σ : Option Bytes} (hs : ∀ sk b, Y.K.sign sk b = pure σ) (k : Party Y → Bytes × Y.K.SK) (m : members.Members)
    (i : Party Y) {body : alloc.vec.Vec U8} (l : body.val.length < 2 ^ 61) (reply : Bytes) (s : State Y) :
    signs k m i body reply s = pure (some (.ok (reply, σ)), s) := by
  obtain ⟨b, e, -⟩ := spec_imp_exists (message_spec hw m ⟨.ofNat _ (i + 1)⟩ body.deref (by rw [deref_val]; omega))
  rw [signs, value_ok e]
  simp only [hs]
  rfl

/-- The state of a run on the table T: party i holds nothing at stage 0, and has sent j - 1 votes in the view p at stage j. -/
structure At (d : Views.State Y.St) (m : members.Members) (T : Table) (p : ℕ) (s : State Y) (stage : Party Y → ℕ) (n : ℕ) : Prop where
  (model : s.model = d) (members : s.members = some m) (whole : s.broke = false) (votes : s.votes.length = n)
  (empty : ∀ i, stage i = 0 → s.held i = none)
  (held : ∀ i, stage i ≠ 0 → ∃ T' h marks, s.held i = some (T', h) ∧ TableGood T' ∧ tableOf T' = T ∧ HoldingGood T h ∧
    holdingOf h = holds d i ⟨0, 0, 0⟩ T marks ∧ (stage i ≤ 1 → (marks false)[p]! = zeros 64) ∧ (stage i ≤ 2 → (marks true)[p]! = zeros 64))
variable {d : Views.State Y.St} {m : members.Members} {T : Table} {p n : ℕ} {s : State Y} {stage : Party Y → ℕ} {i : Party Y}
theorem At.next (h : At d m T p s stage n) {T' h' marks} (c : ℕ) {n' : ℕ} (w : Prop) (l : List (Party Y × Bool × Bytes)) (hl : l.length = n') (g1 : TableGood T') (g2 : tableOf T' = T)
    (g3 : HoldingGood T h') (g4 : holdingOf h' = holds d i ⟨0, 0, 0⟩ T marks) (g5 : c + 1 ≤ 1 → (marks false)[p]! = zeros 64)
    (g6 : c + 1 ≤ 2 → (marks true)[p]! = zeros 64) :
    At d m T p { s with held := update s.held i (some (T', h')), votes := l, fooled := w } (update stage i (c + 1)) n' := by
  refine ⟨h.model, h.members, h.whole, hl, fun j => ?_, fun j => ?_⟩ <;> by_cases e : j = i
  · subst e; rw [update_self]; nofun
  · simp only [update_of_ne e]; exact h.empty j
  · subst e; simp only [update_self]; exact fun _ => ⟨_, _, _, rfl, g1, g2, g3, g4, g5, g6⟩
  · simp only [update_of_ne e]; exact h.held j
omit [Lock] in
theorem mark_free {l : List Bytes} {p : ℕ} (h : l[p]! = zeros 64) (v : Bytes) : mark l p v = .ok (l.set p v) :=
  if_neg fun c => c.1 h
/-- A holding that a step returns is on the same table. -/
theorem own_good {T' : table.Table} {h : holding.Holding} {marks} (e : tableOf T' = T) (o : Own T' h)
    (g : holdingOf h = holds d i ⟨0, 0, 0⟩ T marks) : HoldingGood T h := by
  subst e
  exact o (Aeneas.Std.Array.ext _ _ (bytes_inj.1 (congrArg Holding.tab g)))

variable [X : Ext] {O : Oracles} {g : Y.Table} {x : setting.Setting} {a : Rho × Mat} {k : Party Y → Bytes × Y.K.SK} {σ : Option Bytes}
theorem At.hold (h : At d m T p s stage n) (U : Under X O x Y.s) (hs : ∀ sk b, Y.K.sign sk b = pure σ) (L : Laid a d T)
    {b : Slice U8} (hb : Short b.val) (e : readTable O Y.s (bytes b.val) = .ok T) (hp : p < Y.views) (hi : i ∉ Y.C) (c : stage i = 0) :
    ∃ s', host x a k (.hold i b ⟨0, 0, 0⟩) s = pure (some (.ok ([], σ)), s') ∧ At d m T p s' (update stage i 1) n := by
  obtain ⟨T' | _, e1, h1⟩ := spec_imp_exists (table_decode_spec U b hb) <;> rw [e] at h1
  swap; · cases h1
  obtain ⟨h1, good, -⟩ := h1
  obtain rfl := Except.ok.inj h1
  obtain ⟨l1, l2⟩ := L.load (i := i) (o := ⟨0, 0, 0⟩)
  obtain ⟨v, e2, h2⟩ := vec_fits (b := dealt d i ⟨0, 0, 0⟩ (tableOf T')) (by omega)
  obtain ⟨h' | _, e3, h3⟩ := spec_imp_exists (((Freshet.votes O).2.2 T' U.wide U.runs good).1 ⟨v⟩) <;> rw [h2, l2] at h3
  swap; · cases h3
  obtain ⟨z1, -, -, -, -, z2, z3, -⟩ := good.sizes
  obtain ⟨body, e4, -, h4⟩ := spec_imp_exists (vouch_body_spec U.wide m T'.tab T'.terms (by omega))
  have z : (List.replicate Y.views (zeros 64))[p]! = zeros 64 := by simp [hp]
  refine ⟨_, ?_, h.next 0 s.fooled s.votes h.votes good rfl h3.2 (Except.ok.inj h3.1).symm (fun _ => z) fun _ => z⟩
  rw [host]
  simp only [h.members, h.model]
  rw [if_pos ⟨hi, h.empty i c, hb, L.ready⟩, step_returns e1, if_pos (by exact L.terms), step_returns (y := h') (by rw [e2, bind_tc_ok, e3]),
    step_returns (y := body) (by rw [e4, map_ok]), signs_ok U.wide hs _ _ _ (by omega)]
theorem At.notarize (h : At d m T p s stage n) (U : Under X O x Y.s) (hs : ∀ sk b, Y.K.sign sk b = pure σ) (L : Laid a d T)
    (ht : ∀ z, Encodable z → ans Y O z = g z) {M : Slice U8} (hM : M.val.length < 2 ^ 60) (e : T.placeOf (bytes M.val) = .ok p)
    (c : stage i = 1) :
    ∃ s' v, host x a k (.notarize i M) s = pure (some (.ok (v, σ)), s') ∧ At d m T p s' (update stage i 2) (n + 1) := by
  have big := max_eq U.wide
  obtain ⟨T', h', marks, e0, good, rfl, g3, g4, g5, g6⟩ := h.held i (by omega)
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.1 (L.ready.2 p (L.place e).2.1)
  have v := L.notarize (i := i) (o := ⟨0, 0, 0⟩) ht marks e hΦ
  simp only [mark_free (g5 c.le), Except.map] at v
  obtain ⟨⟨vote | _, h''⟩, e1, h1⟩ := spec_imp_exists
    ((((Freshet.votes O).2.2 T' U.wide U.runs good).2 h' fun _ => g3).2 M (by unfold Short; omega)).1 <;> rw [g4, v] at h1
  swap; · cases h1.1
  have g7 := (congrArg Prod.snd (Except.ok.inj h1.1)).symm
  obtain ⟨w, e2, h2⟩ := vec_fits (b := (bytes vote.val).take 32) (by rw [List.length_take]; omega)
  have lw : w.val.length ≤ 32 := by rw [← bytes_length, h2, List.length_take]; omega
  obtain ⟨body, e3, -, h3⟩ := spec_imp_exists (statement_spec T'.tab w.deref M (by rw [deref_val]; omega))
  rw [deref_val] at h3
  refine ⟨_, bytes vote.val, ?_, h.next 1 s.fooled ((i, false, bytes M.val) :: s.votes) (congrArg (· + 1) h.votes) good rfl (own_good rfl h1.2 g7) g7 (by omega)
    fun _ => g6 (by omega)⟩
  rw [host]
  simp only [h.members, e0]
  rw [if_pos hM, stepOn_returns e1, step_returns (y := body) (by rw [e2, bind_tc_ok, e3, map_ok]), signs_ok U.wide hs _ _ _ (by omega)]
  simp only [h.members]
theorem At.finalize (h : At d m T p s stage n) (U : Under X O x Y.s) (fit : (membersOf m).Fit Y.s) (L : Laid a d T)
    (ht : ∀ z, Encodable z → ans Y O z = g z) {M b : Slice U8} (hM : M.val.length < 2 ^ 60) (e : T.placeOf (bytes M.val) = .ok p)
    {dig : Dig} {salt : Core.Salt}
    (hb : checkClaim O Y.s (membersOf m) (bytes M.val) (bytes b.val) = .ok ⟨T.tab, .ofFn dig, .ofFn salt, bytes M.val⟩) (c : stage i = 2) :
    ∃ s' v, host x a k (.finalize i M b) s = pure (some (.ok (v, none)), s') ∧ At d m T p s' (update stage i 3) (n + 1) := by
  obtain ⟨T', h', marks, e0, good, rfl, g3, g4, g5, g6⟩ := h.held i (by omega)
  have hp := (L.place e).2.1
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.1 (L.ready.2 p hp)
  obtain ⟨key, hk, -⟩ := L.key hp
  have v := L.finalize (i := i) (o := ⟨0, 0, 0⟩) ht marks e hΦ dig salt hk
  simp only [mark_free (g6 c.le), Except.map] at v
  have sM : Short M.val := by unfold Short; omega
  obtain ⟨o | _, e1, h1⟩ := spec_imp_exists (claim_check_spec U m M b sM fit) <;> rw [hb] at h1
  swap; · cases h1
  obtain ⟨⟨vote | _, h''⟩, e2, h2⟩ := spec_imp_exists
    (((((Freshet.votes O).2.2 T' U.wide U.runs good).2 h' fun _ => g3).2 M sM).2 o (h1.2.trans (congrArg (·.n) L.s).symm)) <;>
    rw [g4, ← Except.ok.inj h1.1, v] at h2
  swap; · cases h2.1
  have g7 := (congrArg Prod.snd (Except.ok.inj h2.1)).symm
  refine ⟨_, bytes vote.val, ?_, h.next 2 (s.fooled ∨ Noted Y (bytes M.val) ∧ s.Few false (bytes M.val))
    ((i, true, bytes M.val) :: s.votes) (congrArg (· + 1) h.votes) good rfl (own_good rfl h2.2 g7) g7 (by omega)
    (by omega)⟩
  rw [host]
  simp only [h.members, e0]
  rw [if_pos hM, step_returns e1, stepOn_returns e2]

end Refine.Freshet.Code
