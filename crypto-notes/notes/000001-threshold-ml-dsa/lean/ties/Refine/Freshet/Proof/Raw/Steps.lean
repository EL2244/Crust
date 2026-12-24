import Refine.Freshet.Proof.Raw.Spots
/-! # A step on bytes is the step on tables -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
open Oracle
set_option maxRecDepth 8000
variable [Lock] {Y : Setting} {κ : Fin Y.U} {sid own x l : Bytes} {pd : Dig} {z : Point Y.G} {s : String} {S : Seats Y} {r : Spot → Block} {O O' : Oracles}
  {t : Y.Table} {a : Rho × Mat} {k : Mark} {n : Dig}

abbrev onto (Y : Setting) (r : Spot → Block) (O : Oracles) : Oracles := reading O (hash (Y := Y) r O)
omit [Lock] in
theorem full_zero : Nilas.Raw.Full 0 :=
  (show Nilas.Raw.stream 0 = 0 from funext fun i => by unfold Nilas.Raw.stream; split <;> rfl) ▸ Nilas.Raw.zero_fits (_, []) rfl
/-- Off the bytes of points, the stream gives the bytes of O up to the head and its values after it, or its commitment. -/
theorem off (h : ¬ Spotted Y (l, x)) : (l = label "freshet/commit" → (onto Y r O).gq l x = O.gq l x) ∧ (l ≠ label "freshet/commit" →
    (∀ i, (∀ p ∈ head Y (l, x), i < p) → (onto Y r O).g l x i = O.g l x i) ∧ ∀ p ∈ head Y (l, x), (onto Y r O).values l x p = O.values l x p) := by
  show (_ → padOfStream (hash r O l x) = _) ∧ (_ → (∀ i, _ → hash r O l x i = _) ∧ ∀ p ∈ _, kept (hash r O l x) p = _)
  rw [hash, if_neg h]
  split
  · next c => exact ⟨fun _ => c.1.symm, fun _ => ⟨fun i _ => rfl, fun p _ => by rw [c.2]⟩⟩
  refine ⟨fun c => ?_, fun n => ⟨fun i c => ?_, fun p (e : _ = _) => funext (kept_laid fun i c hc => ?_)⟩⟩
  · rw [show lay O l x = around (O.gq l x).1 (O.gq l x).2 0 from funext fun _ => if_pos c, pad_around full_zero]
  · rw [lay, if_neg n]; split
    · next e => exact if_pos (c _ e)
    · rfl
  · rw [lay, if_neg n]
    simp only [e, show ¬ p + 3 * i + c < p by omega, if_false, show (p + 3 * i + c - p) / 3 = i by omega, show (p + 3 * i + c - p) % 3 = c by omega]
    rfl
def freeLabels : List String := fixedLabels ++ markLabels ++ ["freshet/tag"]
theorem spot_label {y : Spot} (h : Spotted Y y) : ∃ s ∈ "freshet/table" :: (lotLabels ++ viewLabels), y.1 = label s := by
  obtain ⟨n, z, h⟩ := h
  rcases spot_split h with ⟨_, s, -, c, -, e, -⟩ | ⟨-, -, ⟨s, c, e, -⟩ | ⟨e, -⟩⟩
  exacts [⟨s, .tail _ (List.mem_append_left _ c), e⟩, ⟨s, .tail _ (List.mem_append_right _ c), e⟩, ⟨_, .head _, e⟩]
omit [Lock] in
theorem free_apart : (∀ s ∈ freeLabels, s ∈ "freshet/rho" :: allLabels ∧ s ∉ "freshet/table" :: (lotLabels ++ viewLabels) ∧ s ≠ "freshet/commit") ∧
    lotLabels ++ viewLabels ⊆ "freshet/rho" :: allLabels ∧ "freshet/table" :: (lotLabels ++ viewLabels) ⊆ "freshet/rho" :: allLabels := by decide +kernel
theorem agree (r : Spot → Block) (O : Oracles) :
    Agree (narrow Y.s.n Y.shape.keyLots (onto Y r O)) (narrow Y.s.n Y.shape.keyLots O) freeLabels := by
  refine ⟨fun s hs x => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨h1, h2, h3⟩ := free_apart.1 s hs
  have c : label s ≠ label "freshet/commit" := fun e => h3 (label_inj h1 (by decide) e)
  obtain ⟨a, b⟩ := (off (r := r) (O := O) (l := label s) (x := x) fun c => by
    obtain ⟨s', c, e⟩ := spot_label c
    exact h2 (label_inj h1 (free_apart.2.2 c) e ▸ c)).2 c
  refine ⟨funext fun i => ?_, by simp only [narrow, if_neg c], fun p => ?_⟩ <;> simp only [narrow] <;> split
  exacts [a i ‹_›, rfl, b p (And.left ‹_›), rfl]

section Tabled
variable (ok : Y.Ok) (hk : Fair k) (hS : S.name κ = some n)
local notation "𝕋" => tabled a (read t r S) κ (List.ofFn n) own pd k
include ok hk hS in
/-- At the bytes of a point, the stream is r, and the table holds what the crate reads of it. -/
theorem seen (h : form κ (.ofFn n) own pd z = some (s, x)) (c : s ∉ ["freshet/table", "freshet/tag"]) :
    spot (.ofFn n) z = some (label s, x) ∧ (onto Y r 𝕋).g (label s) x = flow (r (label s, x)) ∧
      Reads 𝕋 s x (shown z (got z (t z) (flow (r (label s, x))))) := by
  have ⟨e, p⟩ : spot (.ofFn n) z = some (label s, x) ∧ place S z = spot (.ofFn n) z := by
    rcases form_split h c with ⟨c1, -, d⟩ | ⟨c1, c2, d⟩
    · obtain ⟨x', d1, d2, -⟩ := d (.ofFn n) [] 0
      obtain ⟨x'', d3, d4, -⟩ := d (.ofFn n) own pd
      cases h.symm.trans d3
      exact ⟨by rw [spot_of d1 c, d2, d4], by rw [place_eq, c1, Option.elim, hS, Option.bind_some]⟩
    · have e := spot_of (d κ (.ofFn n) [] 0) c
      exact ⟨e, (view_place (spot_of (d κ [] [] 0) c) c1 (view_table (List.mem_append_right _ c2))).trans e.symm⟩
  refine ⟨e, if_pos ⟨n, z, e⟩, ?_⟩
  have := tabled_form (T := read t r S) (a := a) ok hk h
  rwa [read, p, e] at this
/-- The same point in another session. -/
def renumbered (κ : Fin Y.U) : Point Y.G → Point Y.G | .commit e op => .commit (κ, e.2) op | .draw e op => .draw (κ, e.2) op | z => z
theorem form_renumbered {κ' y} (h : form κ' sid own pd z = some y) (c : num z = some κ') : form κ sid own pd (renumbered κ z) = some y := by
  cases z <;> cases c
  · simp only [form, renumbered, true_and] at h ⊢; exact h
  · simp only [form, renumbered, if_true] at h ⊢; exact h
theorem unseen (hs : s ∈ lotLabels ++ viewLabels) (hx : s ∈ lotLabels → List.ofFn n <+: x) (h : ∀ z, form κ (.ofFn n) own pd z ≠ some (s, x)) :
    ¬ Spotted Y (label s, x) := fun ⟨n', z, e⟩ => by
  rcases spot_split e with ⟨κ', s', c1, c2, c3, c4, c⟩ | ⟨-, -, ⟨s', c2, c4, -, c⟩ | ⟨c, -⟩⟩
  · obtain rfl : s = s' := label_inj (free_apart.2.1 hs) (free_apart.2.1 (List.mem_append_left _ c2)) c4
    obtain ⟨u, hu⟩ := hx c2
    obtain ⟨w, hw⟩ : ∃ w, ((tail z).at (.ofFn n')).2 = .ofFn n' ++ w := by cases z <;> first | exact ⟨_, rfl⟩ | cases c1
    obtain rfl : n = n' := (ofFn_inj (hu.trans ((congrArg Prod.snd c3).trans hw))).1
    exact h _ (by rw [form_renumbered (c _ own pd).2 c1, ← c3])
  · obtain rfl : s = s' := label_inj (free_apart.2.1 hs) (free_apart.2.1 (List.mem_append_right _ c2)) c4
    exact h _ (c ..)
  · exact view_table hs c
include ok hk hS
theorem same_read (hs : s ∈ lotLabels ++ viewLabels) (hc : label s ≠ label "freshet/commit") (hx : s ∈ lotLabels → List.ofFn n <+: x) {p c : ℕ}
    (hh : head Y (label s, x) = some p ∨ head Y (label s, x) = none ∧ c = 0)
    (h : ∀ z : Point Y.G, form κ (.ofFn n) own pd z = some (s, x) → spot (.ofFn n) z = some (label s, x) → Simple z ∧ hd z = p ∧ cnt z = c) :
    bytesG (onto Y r 𝕋) s x p = bytesG 𝕋 s x p ∧ valsG (onto Y r 𝕋) s x p c = valsG 𝕋 s x p c := by
  by_cases e : ∃ z, form (Y := Y) κ (.ofFn n) own pd z = some (s, x)
  swap
  · obtain ⟨c1, c2⟩ := (off (r := r) (O := 𝕋) (unseen hs hx (not_exists.1 e))).2 hc
    refine ⟨congrArg List.ofFn (funext fun i => c1 _ fun p' hp => ?_), ?_⟩
    · rcases hh with hh | ⟨hh, -⟩ <;> rw [hh] at hp <;> cases hp
      exact i.2
    · rcases hh with hh | ⟨-, rfl⟩
      · rw [valsG, c2 _ hh, valsG]
      · rfl
  obtain ⟨z, e⟩ := e
  obtain ⟨e1, e2, e3⟩ := seen (t := t) (r := r) (a := a) ok hk hS e ((by decide : ∀ s ∈ lotLabels ++ viewLabels, s ∉ _) s hs)
  obtain ⟨c, rfl, rfl⟩ := h z e e1
  obtain ⟨l1, l2⟩ := shown_len c (got z (t z) (flow (r (label s, x))))
  rw [e3.bytes_take l1, e3.vals _ l2, (shown_got ok c ..).1, (shown_got ok c ..).2, bytesG, e2]
  exact ⟨rfl, congrArg (fun F => (List.range _).map (kept F _)) e2⟩
omit ok hk hS in
theorem view_kind (h : form κ sid own pd z = some (s, x)) (hs : s ∈ viewLabels) : Simple z ∧
    (s, hd z, cnt z) ∈ [("freshet/digest", 64, 0), ("freshet/multipliers", 0, 18), ("freshet/check", 32, 0), ("freshet/key", 24, 0),
      ("freshet/salt", 48, 0), ("freshet/pad", 0, Y.s.width)] := by
  rcases form_cases h with ⟨i, b, op, rfl, rfl, e⟩ | ⟨i, b, op, rfl, rfl, e⟩ | ⟨_, rfl, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ |
    ⟨_, _, _, _, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ <;>
  first | exact absurd hs (by decide) | exact ⟨trivial, by simp [hd, cnt]⟩
theorem same_view {p c : ℕ} (hs : s ∈ viewLabels) (h : ∀ p' c', (s, p', c') ∈ [("freshet/digest", 64, 0), ("freshet/multipliers", 0, 18), ("freshet/check", 32, 0),
    ("freshet/key", 24, 0), ("freshet/salt", 48, 0), ("freshet/pad", 0, Y.s.width)] → p' = p ∧ c' = c)
    (hh : ∀ x, head Y (label s, x) = some p ∨ head Y (label s, x) = none ∧ c = 0) (x : Bytes) :
    bytesG (onto Y r 𝕋) s x p = bytesG 𝕋 s x p ∧ valsG (onto Y r 𝕋) s x p c = valsG 𝕋 s x p c :=
  same_read ok hk hS (List.mem_append_right _ hs) ((by decide : ∀ s ∈ viewLabels, label s ≠ _) s hs)
    (fun c => absurd c ((by decide : ∀ s ∈ viewLabels, s ∉ lotLabels) s hs)) (hh x)
    fun _ e _ => ⟨(view_kind e hs).1, h _ _ (view_kind e hs).2⟩
theorem same_votes : digest (onto Y r 𝕋) = digest 𝕋 ∧ multiplier (onto Y r 𝕋) = multiplier 𝕋 ∧ Spec.check (onto Y r 𝕋) = Spec.check 𝕋 ∧
    Spec.salt (onto Y r 𝕋) = Spec.salt 𝕋 ∧ ∀ d i y, Spec.pad (onto Y r 𝕋) d i y Y.s.width = Spec.pad 𝕋 d i y Y.s.width := by
  refine ⟨funext₂ fun _ _ => (same_view (c := 0) ok hk hS (by decide) (by simp) (fun _ => .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩) _).1, funext₂ fun _ _ => ?_, funext₂ fun _ _ => funext₂ fun _ _ => ?_,
    funext₂ fun _ _ => (same_view (c := 0) ok hk hS (by decide) (by simp) (fun _ => .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩) _).1, fun _ _ _ => (same_view ok hk hS (by decide) (by simp) (fun _ => .inl (Reads.fromStart (by dsimp only; decide) _)) _).2⟩
  · rw [multiplier, multiplier, (same_view ok hk hS (by decide) (by simp) (fun _ => .inl (Reads.fromStart (by dsimp only; decide) _)) _).2]
  · rw [Spec.check, Spec.check, (same_view (c := 0) ok hk hS (by decide) (by simp) (fun _ => .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩) _).1,
      (same_view (s := "freshet/key") (c := 0) ok hk hS (by decide) (by simp) (fun _ => .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩) _).1]
theorem same_commit : commit (onto Y r 𝕋) (.ofFn n) = commit 𝕋 (.ofFn n) := funext₃ fun i b op => by
  suffices e : (onto Y r 𝕋).gq (label "freshet/commit") (.ofFn n ++ lotName i b ++ op) = (𝕋).gq _ _ by rw [commit, commit, e]
  have pre : List.ofFn n <+: .ofFn n ++ lotName i b ++ op := by rw [List.append_assoc]; exact List.prefix_append ..
  generalize List.ofFn n ++ lotName i b ++ op = x at pre
  by_cases e : ∃ z, form (Y := Y) κ (.ofFn n) own pd z = some ("freshet/commit", x)
  swap
  · exact (off (unseen (by decide) (fun _ => pre) (not_exists.1 e))).1 rfl
  obtain ⟨z, e⟩ := e
  obtain ⟨e1, e2, e3⟩ := seen (t := t) (r := r) (a := a) ok hk hS e (by decide)
  rcases spot_reads ok List.length_ofFn e1 with ⟨⟨_, _, rfl⟩, -⟩ | ⟨-, c, -⟩
  · rw [e3.gq, got_commit]
    refine (congrArg padOfStream e2).trans (Prod.ext (fix_ofFn _).symm (funext fun j => ?_))
    generalize padOfStream _ = w
    exact (Refine.RangeKeys.Bridge.ofFn_get w.2 j).symm
  · exact absurd rfl c
theorem same_draw (i : ℕ) {b : ℕ} (hb : b < 2 ^ 16) (seed : Bytes) {w₁ w₂ : Fin 6 → ℤ}
    (h : 4096 * Nilas.used w₁ * 5 + 4096 * Nilas.used w₂ * 6 + 48 = if b < Y.shape.keyLots then 90160 else 200752) :
    draw (onto Y r 𝕋) (.ofFn n) i b seed w₁ w₂ = draw 𝕋 (.ofFn n) i b seed w₁ w₂ := by
  have e : head Y (label "freshet/draw", .ofFn n ++ lotName i b ++ seed) = some (4096 * Nilas.used w₁ * 5 + 4096 * Nilas.used w₂ * 6 + 48) := by
    rw [head]; dsimp only
    rw [headAt, if_neg (by decide), if_pos rfl, h, lotName, ← List.append_assoc, List.append_assoc _ (be 2 b),
      numberAt_be _ _ (by simp [Rust.le]) (by omega)]
  obtain ⟨c1, c2⟩ := same_read (t := t) (r := r) (a := a) (own := own) (pd := pd) (s := "freshet/draw") (x := .ofFn n ++ lotName i b ++ seed) (c := 17) ok hk hS
    (by decide) (by decide) (fun _ => by rw [List.append_assoc]; exact List.prefix_append ..) (.inl e) fun z c d => by
      rcases spot_reads ok List.length_ofFn d with ⟨-, u⟩ | ⟨u, -, v | ⟨v, -⟩⟩
      · exact absurd u (by dsimp only; decide)
      · refine ⟨u, Option.some.inj (v.symm.trans e), ?_⟩
        rcases form_cases c with ⟨_, _, _, -, c, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, -, c, -⟩ | ⟨-, c⟩ | ⟨_, -, c, -⟩ |
          ⟨_, _, _, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨_, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ <;> first | rfl | exact absurd c (by decide)
      · cases v.symm.trans e
  simp only [draw, c1, c2]
omit hS in
theorem same_table (h : form κ [] [] pd z = some ("freshet/table", x)) (p : place S z = some (label "freshet/table", x)) :
    bytesG (onto Y r 𝕋) "freshet/table" x 64 = bytesG 𝕋 "freshet/table" x 64 := by
  obtain ⟨c, ⟨_, -, e⟩, -⟩ := place_split p
  have e3 := tabled_form (T := read t r S) (a := a) ok hk ((form_table h).2.2.2.1 (.ofFn n) own)
  rw [read, p, Option.elim] at e3
  have e2 : (onto Y r 𝕋).g (label "freshet/table") x = flow (r (label "freshet/table", x)) :=
    if_pos ⟨n, z, (view_spot c (form_table h).1 _).trans ((view_spot c (form_table h).1 _).symm.trans e)⟩
  rcases form_cases h with ⟨_, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨tb, rfl, -⟩ | ⟨-, c⟩ | ⟨_, -, c, -⟩ |
    ⟨_, _, _, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨_, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ <;> try exact absurd c (by decide)
  rw [e3.bytes List.length_ofFn, bytesG, e2]; rfl
end Tabled

/-! ## The four steps that read points -/
section Four
variable {g : Group} (h : Agree O O' freeLabels)
include h
theorem tag_same : Spec.tag O = Spec.tag O' := by delta Spec.tag; rw [h.bytes "freshet/tag"]
theorem notarize_same (a : digest O = digest O') (b : multiplier O = multiplier O') (c : Spec.check O = Spec.check O') :
    Holding.notarize O = Holding.notarize O' := by
  delta Holding.notarize Holding.ballot mix; rw [a, b, c, h.spice, tag_same h]
theorem claim_same (a : digest O = digest O') (b : Spec.salt O = Spec.salt O') (c : Spec.check O = Spec.check O') : checkClaim O = checkClaim O' := by
  delta Spec.checkClaim readClaim Claim.body; rw [a, b, c, h.rest.signed]
theorem finalize_same (hh : O.h = O'.h) (c : Spec.check O = Spec.check O') (u : Holding) (τ : Table)
    (d : ∀ d i y, Spec.pad O d i y τ.s.width = Spec.pad O' d i y τ.s.width) : u.finalize O τ = u.finalize O' τ := by
  delta Holding.finalize Holding.ballot Spec.Opened.challenge
  simp only [hh, c, d, h.spice, tag_same h]
theorem vouch_same (x : Prepare.Opened) (req : Bytes) (c : commit O x.session.sid = commit O' x.session.sid)
    (d : ∀ keys, x.plan.keys O' g x.session.sid x.sorted x.digests req = .ok keys →
      req.length = 51 * x.session.shape.keys * x.plan.makers.length + 774 * x.session.shape.views → let y := le 1 g.s.n ++ (x.digest ++
        (x.session.shape.terms keys).bytes ++ Nilas.byteList x.base ++ req.drop (51 * x.session.shape.keys * x.plan.makers.length))
      bytesG O "freshet/table" y 64 = bytesG O' "freshet/table" y 64) : x.vouch O g req = x.vouch O' g req := by
  have pk : x.plan.keys O g x.session.sid x.sorted x.digests req = x.plan.keys O' g x.session.sid x.sorted x.digests req :=
    planKeys_congr _ _ _ _ _ fun _ _ _ => by simp only [c]
  have rows : Opened.decodeRows O = Opened.decodeRows O' := by delta Opened.decodeRows Opened.uncover; rw [h.coins, h.columnPad, h.stamp]
  funext columns seed lasting
  unfold Opened.vouch
  refine congrArg _ (funext fun _ => ?_)
  dsimp only
  split
  · rfl
  next l =>
  rw [pk, rows, h.onceSeed]
  cases e : x.plan.keys O' g x.session.sid x.sorted x.digests req with
  | error _ => rfl
  | ok keys =>
    have : tableFrom O g x.session.shape x.digest keys x.base (req.drop (51 * x.session.shape.keys * x.plan.makers.length)) =
        tableFrom O' g x.session.shape x.digest keys x.base (req.drop (51 * x.session.shape.keys * x.plan.makers.length)) := by
      rw [tableFrom, tableFrom, readTable_tab O O', d keys e (not_not.1 l), ← readTable_tab]
    simp only [Except.mapError, Bind.bind, Except.bind, this]
omit [Lock] in
theorem deal_same (x : Joined) (hl : x.session.shape.lots g ≤ 2 ^ 16)
    (c : ∀ i, ∀ b < 2 ^ 16, ∀ seed, Prepare.form O g x.session.shape x.session.sid i b seed = Prepare.form O' g x.session.shape x.session.sid i b seed) :
    x.deal O g = x.deal O' g := by
  have new (i fresh) : Prepare.Dealing.new O g x.session.shape x.session.sid i fresh = Prepare.Dealing.new O' g x.session.shape x.session.sid i fresh := by
    generalize x.session.shape = sh at *; generalize x.session.sid = sid at *
    have kl : sh.keyLots ≤ sh.lots g := by unfold Shape.lots; omega
    have c {α : Type} {l : List ℕ} (hl' : ∀ a ∈ l, a < 2 ^ 16) (f : ℕ → Prepare.Lot → List α) :
        (l.flatMap fun a => f a (Prepare.form O g sh sid i a (seedBytes (RangeKeys.Spec.cut fresh (17 * a) 17)))) =
          l.flatMap fun a => f a (Prepare.form O' g sh sid i a (seedBytes (RangeKeys.Spec.cut fresh (17 * a) 17))) :=
      List.flatMap_congr fun a h => by rw [c i a (hl' a h)]
    have r1 : ∀ a ∈ List.range sh.keyLots, a < 2 ^ 16 := fun a h => by have := List.mem_range.1 h; omega
    have r2 : ∀ a ∈ List.range (sh.lots g), a < 2 ^ 16 := fun a h => by have := List.mem_range.1 h; omega
    have r3 : ∀ a ∈ List.range' sh.keyLots (sh.lots g - sh.keyLots), a < 2 ^ 16 := fun a h => by have := List.mem_range'_1.1 h; omega
    have li : listed O = listed O' := by delta listed; rw [h.bytes "freshet/listed"]
    unfold Prepare.Dealing.new
    simp only [li, c r1 fun _ t => t.vals, c r1 fun _ t => t.digest, c r2 fun _ t => t.body, fun u => c r2 fun _ t => t.atSlot g.s u,
      fun m => c r3 fun a t => listed O' sid i a m t.op]
  have sl : Drawn.«seal» O = Drawn.«seal» O' := by
    delta Drawn.«seal» Drawn.header Drawn.parcel Drawn.rootFor Dealing.close
    rw [h.rest.sign, h.link, h.sieve, h.headerDig, h.rest.oneTime, h.stream, h.digestsDig, h.backDig, h.parcelDig, h.testWeights, h.root, h.leaves]
  delta Joined.deal Joined.draw
  simp only [h.bytes "freshet/request", h.bytes "freshet/dealer", h.vals "freshet/dealer", h.admit, h.sealAll, new, h.stream, sl]
theorem step_of {x : Local} {c : Ask} {sh me seed lasting} (a : ∀ y req, x = .joined y → c = .deal req → y.deal O g = y.deal O' g)
    (b : ∀ y req columns, x = .opened y → c = .vouch req columns → y.vouch O g (bytes req.val) = y.vouch O' g (bytes req.val))
    (d : ∀ τ u, x = .voter τ u → Holding.notarize O = Holding.notarize O' ∧ checkClaim O = checkClaim O' ∧ u.finalize O τ = u.finalize O' τ) :
    step O g sh me seed lasting x c = step O' g sh me seed lasting x c := by
  unfold step
  split
  · rw [h.hello]
  · rw [h.join]
  · rw [a _ _ rfl rfl]
  · rw [h.take]
  · rfl
  · rw [h.echoDeal]
  · rw [h.spares]
  · rw [h.shows]
  · rw [h.echoPlan]
  · rw [h.opens]
  · rw [b _ _ _ rfl rfl]
  · rw [(d _ _ rfl).1]
  · rw [(d _ _ rfl).2.1, (d _ _ rfl).2.2]
  · rfl
  · rfl
end Four

/-- The session of a process before its vouch. -/
def session : Local → Option Session
  | .joined x => x.session | .dealt x => x.session | .checked x => x.session | .echoed x => x.session | .spared x => x.earlier.session
  | .planned x => x.earlier.earlier.session | .opened x => x.session | _ => none
def Live : Local → Prop | .idle | .greeted _ | .gone => False | _ => True
/-- The part of Claimed that reads one process. -/
def Wants (T : Y.Table) (a : Rho × Mat) (S : Seats Y) (κ : Fin Y.U) (t : Notes Y) (g : Group) (x : Prepare.Opened) (req : Bytes) : Prop :=
  let O := tabled a T κ t.sid [] 0 fun _ _ => none; let n := 51 * x.session.shape.keys * x.plan.makers.length
  ∀ keys ∈ (x.plan.keys O g x.session.sid x.sorted x.digests req).toOption, req.length = n + 774 * x.session.shape.views →
    let y := le 1 Y.s.n ++ (x.digest ++ (x.session.shape.terms keys).bytes ++ Nilas.byteList x.base ++ req.drop n)
    ∃ z, form κ [] [] (t.plan.elim 0 fun π => T (.tab κ π (keyVectors O x req))) z = some ("freshet/table", y) ∧ place S z = some (label "freshet/table", y)
/-- Commitments read the points of lots alone. -/
theorem commit_tabled (ok : Y.Ok) {T T' : Y.Table} {own' pd' k'} (hk : Fair k) (hk' : Fair k') (h : ∀ z, num z = some κ → T z = T' z) :
    commit (tabled a T κ sid own pd k) = commit (tabled a T' κ sid own' pd' k') := by
  suffices e : (tabled a T κ sid own pd k).gq (label "freshet/commit") = (tabled a T' κ sid own' pd' k').gq (label "freshet/commit") by delta commit; rw [e]
  funext x
  have move {own pd own' pd' z} (e : form (Y := Y) κ sid own pd z = some ("freshet/commit", x)) : num z = some κ ∧ form κ sid own' pd' z = some ("freshet/commit", x) := by
    rcases form_split e (by decide) with ⟨c, -, d⟩ | ⟨-, c, -⟩
    · obtain ⟨_, d1, d2, -⟩ := d sid own pd; obtain ⟨_, d3, d4, -⟩ := d sid own' pd'
      cases e.symm.trans d1; cases d2.trans d4.symm; exact ⟨c, d3⟩
    · exact absurd c (by decide)
  by_cases e : ∃ z, form (Y := Y) κ sid own pd z = some ("freshet/commit", x)
  · obtain ⟨z, e⟩ := e
    rw [(tabled_form ok hk e).gq, (tabled_form ok hk' (move e).2).gq, h z (move (own' := own) (pd' := pd) e).1]
  · rw [(tabled_formless hk (by decide) (not_exists.1 e)).gq, (tabled_formless hk' (by decide) fun z c => e ⟨z, (move c).2⟩).gq]
/-- **The step of a party whose session bears the name at its seat** is the same on bytes and on the table that is read from them. -/
theorem step_same (ok : Y.Ok) {g : Group} (hg : g.s = Y.s) (s : State Y) (j : Party Y) (R : Fresh Y) (x : Local) (c : Ask) (me seed lasting)
    (live : Live x → (S.name κ).map .ofFn = some (s.notes κ j).sid) (ses : ∀ y ∈ session x, y.sid = (s.notes κ j).sid ∧ y.shape = shapeOf (Y.sh κ))
    (tab : ∀ τ u, x = .voter τ u → τ.s = Y.s)
    (cl : ∀ y req columns, x = .opened y → c = .vouch req columns → Wants (read t r S) a S κ (s.notes κ j) g y (bytes req.val)) : let O := oraclesFor g (read t r S) a s κ j R x c
    step (onto Y r O) g (shapeOf (Y.sh κ)) me seed lasting x c = step O g (shapeOf (Y.sh κ)) me seed lasting x c := by
  intro O
  have kl : (shapeOf (Y.sh κ)).keyLots = Y.shape.keyLots := by rw [← (ok.shapes κ).2.1]; rfl
  have lots : (shapeOf (Y.sh κ)).lots g ≤ 2 ^ 16 := by
    refine le_trans (le_of_eq ?_) (lots_le ok κ)
    rw [← Rows.lots_eq hg, ← (ok.shapes κ).2.1]; rfl
  have nm (h : Live x) : ∃ n, S.name κ = some n ∧ (s.notes κ j).sid = .ofFn n := by
    obtain ⟨n, a, b⟩ := Option.map_eq_some_iff.1 (live h); exact ⟨n, a, b.symm⟩
  have pre : ∀ y, x = .joined y → y.session.sid.length = 64 ∧ y.session.shape.keyLots = (shapeOf (Y.sh κ)).keyLots ∧ y.session.shape.lots g ≤ 2 ^ 16 := by
    rintro y rfl
    obtain ⟨n, -, e⟩ := nm trivial
    rw [(ses _ rfl).1, (ses _ rfl).2, e]; exact ⟨List.length_ofFn, rfl, lots⟩
  have A := agree (Y := Y) r O
  rw [← readsApart (onto Y r O) _ _ _ _ _ _ _ pre, ← readsApart O _ _ _ _ _ _ _ pre, hg, kl]
  refine step_of A (fun y req ex ec => ?_) (fun y req columns ex ec => ?_) fun τ u ex => ?_
  · subst ex ec
    obtain ⟨n, hS, e⟩ := nm trivial
    obtain ⟨e1, e2⟩ := ses _ rfl
    have e1 : y.session.sid = .ofFn n := e1.trans e
    have e2 : y.session.shape = _ := e2
    have hk := (only_dealer (g := g) (T := read t r S) (a := a) (κ := κ) j R y (bytes req.val)).mono (S := markLabels)
    have eO : O = tabled a (read t r S) κ (.ofFn n) [] 0 (dealerMark g (read t r S) a κ j R y (bytes req.val)) := e ▸ rfl
    refine deal_same A y (e2 ▸ lots) fun i b hb seed => ?_
    rw [e1, e2, ← kl, Reads.form_n g _ List.length_ofFn i hb, Reads.form_n g _ List.length_ofFn i hb]
    have cov : Prepare.cover (onto Y r O) = Prepare.cover O := by
      rw [← Reads.cover_n (n := Y.s.n) (k := Y.shape.keyLots), ← Reads.cover_n (n := Y.s.n) (k := Y.shape.keyLots) (O := O)]
      delta Prepare.cover; rw [A.bits "freshet/cover"]
    unfold Prepare.form
    rw [cov, kl, eO, same_commit ok hk hS]
    split
    · next c => rw [same_draw ok hk hS i hb seed (by rw [if_pos c]; decide)]
    · next c => rw [same_draw ok hk hS i hb seed (by rw [if_neg c]; unfold Spec.Setting.last; split_ifs <;> decide)]
  · subst ex ec
    obtain ⟨n, hS, e⟩ := nm trivial
    have cl := cl _ _ _ rfl rfl
    obtain ⟨k, hk, eO⟩ : ∃ k, Fair k ∧ O = tabled a (read t r S) κ (.ofFn n) [] ((s.notes κ j).plan.elim 0 fun π => read t r S (.tab κ π
        (keyVectors (tabled a (read t r S) κ (s.notes κ j).sid [] 0 fun _ _ => none) y (bytes req.val)))) k := by
      rw [← e]; exact ⟨_, (only_pads _ _).mono, rfl⟩
    refine vouch_same A y _ (by rw [Reads.commit_n, Reads.commit_n, show y.session.sid = _ from (ses _ rfl).1.trans e, eO, same_commit ok hk hS]) fun keys e1 e2 => ?_
    obtain ⟨z, f1, f2⟩ := cl keys (by
      rw [Option.mem_def, show some keys = Except.toOption (.ok keys : Except ℕ _) from rfl, ← e1, Reads.Plan_keys_n]
      refine congrArg _ (planKeys_congr _ _ _ _ _ fun _ _ _ => ?_)
      rw [eO, e, commit_tabled ok only_none hk fun _ _ => rfl]) e2
    simp only [bytesG, Reads.g_table, hg]
    rw [eO]; exact same_table ok hk f1 f2
  · subst ex
    obtain ⟨n, hS, e⟩ := nm trivial
    obtain ⟨own, eO⟩ : ∃ own, O = tabled a (read t r S) κ (.ofFn n) own 0 fun _ _ => none := by rw [← e]; exact ⟨_, rfl⟩
    obtain ⟨v1, v2, v3, v4, v5⟩ := same_votes (t := t) (r := r) (a := a) (own := own) (pd := 0) ok only_none hS
    rw [← eO] at v1 v2 v3 v4 v5
    have v1 := (Reads.digest_n (n := Y.s.n) (k := Y.shape.keyLots)).trans (v1.trans (Reads.digest_n (n := Y.s.n) (k := Y.shape.keyLots)).symm)
    have v3 := (Reads.check_n (n := Y.s.n) (k := Y.shape.keyLots)).trans (v3.trans (Reads.check_n (n := Y.s.n) (k := Y.shape.keyLots)).symm)
    exact ⟨notarize_same A v1 (Reads.multiplier_n.trans (v2.trans Reads.multiplier_n.symm)) v3,
      claim_same A v1 (Reads.salt_n.trans (v4.trans Reads.salt_n.symm)) v3,
      finalize_same A rfl v3 _ _ fun d i y => by rw [Reads.pad_n, Reads.pad_n, tab _ _ rfl, v5]⟩

end Refine.Freshet.Whole.Raw
