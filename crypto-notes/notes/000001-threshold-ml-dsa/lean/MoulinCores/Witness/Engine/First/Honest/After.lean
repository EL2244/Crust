import MoulinCores.Witness.Engine.First.Honest.AfterTwin

/-! # The first kind: after the message, signers and helpers on their own points sign as on the ideal steps -/
noncomputable section
namespace MoulinCores.Run.First.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First Wire.First.Witness Wire.First.Witness.Run Wire.First.Ends
open Run.Honest.Late (Five Gives Near refusing)
open Wire.Witness.Run (Joint Asks)
open MoulinCores.Witness (only_bind only_map only_call only_pure)
namespace Late
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts}
  {H : Bytes → Out} {T : (z : Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z} {key : Key}
  {χ : F.Weights} {V : Vault p} {lead : High} {s : Home F ∅ C'} {t : State F.rings} {f : (F.setting ∅ C').Func}

/-- The memory with another book. -/
def booked (s : Home F ∅ C') (B : Book p) (u : Finset Name) : Home F ∅ C' :=
  { s with base := { s.base with desk := { s.base.desk with book := B, tested := u } } }
/-- The test of Check on own values. -/
def Checks (T : (z : Table F.rings) → z.Val) (s : Home F ∅ C') (reply : Tag F.rings) (a : Name) (j : p.Party) (v : View) : Prop :=
  reply + s.kept a j + replies (s.shown j a.1) a.2 j = tagOf (tagKey C'.1 s.more.key.tagKey (T .tagKeys) j)
    (fun y => F.rings.upTop (F.rings.digitsOf (s.base.lead j a) v.top y)) fun i => F.embQ (v.low i - moved (s.shown j a.1) a.2 i)
variable (panel X H T hash key f) in
/-- The message or the test of a step. -/
def result {β : Type} (r : β) (s : Home F ∅ C') (reply : Tag F.rings) : Option ((p.Party × Label F.rings) × MoulinCores.Request p) →
    Option (Name × p.Party × View) → PMF ((β × Option ((l : Label F.rings) × l.Msg) × Prop) × Both F C')
  | some ((j, l), u), _ => (lawWith (Run.Honest.host X.profile X.matching hash) (plain H T (s.send panel key u j l)) f).map fun m =>
      ((r, some ⟨l, l.shown j m.1⟩, False), { s with kept := keep s.kept j l m.1 }, m.2)
  | none, some (a, j, v) => let ok := Checks T s reply a j v
    .pure ((r, none, ok), { s with more := { s.more with checked := if ok then insert (a, j) s.more.checked else s.more.checked } }, f)
  | none, none => .pure ((r, none, False), s, f)
theorem onHome_call {x : MoulinCores.Call p} (named pool reply) (hx : Frame.Late x ∧ (desk s.base.toFront s.more).Admits N x) {r B}
    (e : fixed (refusing H) (Book.step ∅ N x s.base.desk.book) = .pure (r, B)) :
    onHome panel X N H T hash key (.inr (.call x named pool reply)) (s, f) = let W := (desk s.base.toFront s.more).note (fun _ => {}) 0 B x r
      result panel X H T hash key f r (booked s B W.1.tested) reply (toSend B W.2) (testing B x r) := by
  rw [onHome, late, onHome_eq]
  simp only [turn, if_pos hx]
  rw [plain_bind, lawWith_seq, law_plain H T _ _ (refusing H) (fun z => by cases z <;> rfl)]
  erw [e]
  rw [PMF.pure_map, PMF.pure_bind]
  simp only [toSend]
  generalize (desk s.base.toFront s.more).note (fun _ => {}) 0 B x r = W', testing B x r = ts
  rcases W'.2.bind _ with _ | ⟨⟨j, l⟩, u⟩
  · rcases ts with _ | ⟨a, j, v⟩
    · exact PMF.pure_map ..
    · exact (PMF.pure_map ..).trans (congrArg (fun A => PMF.pure ((r, none, Checks T (booked s B W'.1.tested) reply a j v),
        ({ booked s B W'.1.tested with more := { s.more with checked := A } } : Home F ∅ C'), f)) (if_congr Iff.rfl rfl rfl))
  · simp only [result]
    rw [plain_bind, lawWith_seq, PMF.map_bind]
    refine congrArg _ (funext fun m => ?_)
    cases l <;> exact PMF.pure_map ..

theorem Twin.book (h : Twin panel c key χ V lead s t) {B B' : Book p} (near : Near c key.pub B B') (e : B.requests = s.base.desk.book.requests)
    (e' : B'.requests = t.desk.book.requests ∧ B'.made = t.desk.book.made) (u) :
    Twin panel c key χ V lead (booked s B u) { t with desk := { t.desk with book := B', tested := u } } :=
  { h with
    near := near, records := ⟨rfl, h.records.2⟩
    programs := by simpa only [Desk.program, e'.1, e'.2] using h.programs
    requests := by simpa only [booked, e] using h.requests }

variable (zero : ∀ W ψ, tagOf (R := F.rings) χ W ψ = 0) (hT : T .tagKeys = fun _ => χ)
include zero hT
/-- A call of a signer gives one reply on both sides. -/
theorem Twin.call (h : Twin panel c key χ V lead s t) {j} (hj : j ∈ p.signers c) (x : Five p) (named reply) :
    Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ V lead r.2.1 r'.2 ∧ ∀ l m, r.1.2.1 = some ⟨l, m⟩ → l.kit = (0, 0))
      (onHome panel X N H T hash key (.inr (.call (.act 2 (x.act j)) named 0 reply)) (s, f))
      (onWire panel H T C'.1 N key (.inr (.call (.act 2 (x.act j)) named 0 reply)) t) := by
  obtain ⟨⟨q₀, a₁, -, a₂, -⟩, -⟩ := h.near.shaped.1
  obtain ⟨⟨q₀', a₁', -, a₂', -⟩, -⟩ := h.near.shaped.2
  have ad : (desk s.base.toFront s.more).Admits N (.act 2 (x.act j)) ↔ t.desk.Admits N (.act 2 (x.act j)) := by
    cases x <;> simp only [Five.act, Desk.Admits]
    · refine iff_of_true (fun v r _ e => ?_) fun v r _ _ => by rw [h.wire.2.2]; rfl
      obtain rfl : q₀ = r := Option.some.inj (a₁.symm.trans e)
      rw [a₂]; exact h.pool.symm
    · rw [← h.records.1, ← h.records.2.1]; rfl
  have late : Frame.Late (.act 2 (x.act j)) := by cases x <;> trivial
  by_cases a : t.desk.Admits N (.act 2 (x.act j))
  swap
  · have e₁ : onHome panel X N H T hash key (.inr (.call (.act 2 (x.act j)) named 0 reply)) (s, f) = .pure ((none, none, False), s, f) := by
      rw [onHome, Honest.late, onHome_eq]
      simp only [turn, if_neg (mt (fun x => ad.1 (And.right x)) a)]
      exact PMF.pure_map ..
    rw [e₁, onWire, gameHost, move_call, if_neg a]
    exact .pure ⟨rfl, h, nofun⟩
  obtain ⟨r, B, B', g, g', near⟩ := h.near.step (H := H) (N := N) hj x
  rw [onHome_call named 0 reply ⟨late, ad.2 a⟩ g.fixed, onWire, gameHost, move_call, if_pos a, Threshold.Witness.fixed_bind, fixed_early, g'.half,
    PMF.pure_bind, fixed_sending]
  let W₁ := (desk s.base.toFront s.more).note (fun _ => {}) 0 B (.act 2 (x.act j)) r
  let W₂ := t.desk.note named 0 B' (.act 2 (x.act j)) r
  have both : W₂.1 = { t.desk with book := B', tested := W₁.1.tested } ∧ W₁.2 = W₂.2 ∧
      (∀ i l, W₁.2 = some (i, l) → i = j ∧ l.attempt = (2, 0) ∧ l.kit = (0, 0)) ∧
      testing B (.act 2 (x.act j)) r = testing B' (.act 2 (x.act j)) r ∧ ∀ a i v, testing B (.act 2 (x.act j)) r = some (a, i, v) → a = (2, 0) ∧ i = j := by
    have m : (desk s.base.toFront s.more).tested = t.desk.tested := h.records.1
    cases x <;> rcases r with _ | r <;> simp only [W₁, W₂, Five.act, Desk.note, testing, m]
    case top.some => exact ⟨trivial, trivial, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩, trivial, nofun⟩
    case opens.some =>
      refine ⟨trivial, by rw [(near.phase j hj).1], fun i l e => ?_, trivial, nofun⟩
      split at e
      · next n v ph => cases e; exact ⟨rfl, rfl, (near.phase j hj).2 _ _ ph⟩
      · cases e
    case tell.some =>
      refine ⟨trivial, trivial, nofun, by rw [near.opens], fun a i v e => ?_⟩
      obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
      cases e; exact ⟨rfl, rfl⟩
    case release.some =>
      refine ⟨trivial, by rw [near.releases.1], fun i l e => ?_, trivial, nofun⟩
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 e
      cases e; exact ⟨rfl, rfl, near.releases.2 j v hv⟩
    all_goals exact ⟨trivial, trivial, nofun, trivial, nofun⟩
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := both
  have ny : Wire.Outer.noiseAfter t.vault t.vault t.noise (.act 2 (x.act j)) = t.noise := by cases x <;> rfl
  have tw := h.book near (keeps g).1 (keeps g') W₁.1.tested
  change Joint _ (result panel X H T hash key f r (booked s B W₁.1.tested) reply (toSend B W₁.2) _)
    (.pure (outcome panel T C'.1 key r ⟨W₂.1, t.vault, _, t.kept⟩ reply (toSend B' W₂.2) _))
  rw [ny, b₁, ← b₂, ← b₄]
  rcases e : W₁.2 with _ | ⟨i, l⟩
  · rcases e' : testing B (.act 2 (x.act j)) r with _ | ⟨a, i, v⟩
    · exact .pure ⟨rfl, tw, nofun⟩
    obtain ⟨rfl, rfl⟩ := b₅ a i v e'
    have ok : Checks T (booked s B W₁.1.tested) reply (2, 0) i v =
        Passes T C'.1 ⟨{ t.desk with book := B', tested := W₁.1.tested }, t.vault, t.noise, t.kept⟩ reply (2, 0) i v := by
      have k₁ : tagKey C'.1 s.more.key.tagKey (fun _ => χ) i = χ := by rw [h.own.2.1]; exact ite_self _
      have k₂ : tagKey C'.1 (t.desk.at' none 0).tagKey (fun _ => χ) i = χ := by rw [Desk.at', h.wire.1]; exact ite_self _
      have z : replies (s.shown i 2) 0 i = 0 := (h.signers i hj).2.2.2.2
      change (reply + s.kept (2, 0) i + replies (s.shown i 2) 0 i = tagOf (tagKey C'.1 s.more.key.tagKey (T .tagKeys) i) _ _) =
        (reply + t.kept (2, 0) i = tagOf (tagKey C'.1 (t.desk.at' none 0).tagKey (T .tagKeys) i) _ _)
      rw [hT, k₁, k₂, zero, zero, z, add_zero, h.records.2.2.2.2]
    simp only [result, toSend, Option.bind_none, outcome, ok]
    exact .pure ⟨rfl, { tw with records := ⟨rfl, if_congr Iff.rfl (congrArg _ h.records.2.1) h.records.2.1, tw.records.2.2⟩ }, nofun⟩
  · obtain ⟨rfl, at', kt⟩ := b₃ i l e
    have r₁ := (congrArg (·[2]?) (keeps g).1).trans a₁
    have r₂ := (congrArg (·[2]?) (keeps g').1).trans a₁'
    rw [toSend_some (r := q₀) (by rw [at']; exact r₁), toSend_some (r := q₀') (by rw [at']; exact r₂), result,
      tw.send zero hT hj at' kt r₁ r₂, PMF.pure_map]
    exact .pure ⟨rfl, { tw with records := ⟨rfl, tw.records.2.1, tw.records.2.2.1, tw.records.2.2.2.1,
      congrArg (keep · _ _ _) h.records.2.2.2.2⟩ }, by rintro _ _ ⟨⟩; exact kt⟩
/-- An answer of a signer is one on both sides. -/
theorem Twin.answer (h : Twin panel c key χ V lead s t) {j} (hj : j ∈ p.signers c) (e) :
    Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ V lead r.2.1 r'.2) (onHome panel X N H T hash key (.inr (.answer (2, 0) j e)) (s, f))
      (onWire panel H T C'.1 N key (.inr (.answer (2, 0) j e)) t) := by
  obtain ⟨⟨u, a₁, -⟩, -⟩ := h.near.shaped.1
  obtain ⟨⟨u', a₁', -⟩, -⟩ := h.near.shaped.2
  have re := congrFun h.near.releases.1 j
  rw [onHome, late, onHome_eq, onWire, gameHost]
  rcases e₁ : s.base.desk.book.releases (2, 0) j with _ | v
  · simp only [turn, Wire.First.move, e₁, ← re]
    exact (PMF.pure_map ..).symm ▸ Joint.pure ⟨rfl, h⟩
  simp only [turn, Wire.First.move, e₁, ← re, a₁, a₁', ← h.records.2.2.1]
  split_ifs
  · exact (PMF.pure_map ..).symm ▸ Joint.pure ⟨rfl, h⟩
  rw [plain_map, lawWith_map, h.send zero hT hj (l := .answer (2, 0) v e) rfl (h.near.releases.2 j v e₁) a₁ a₁', PMF.pure_map, PMF.pure_map,
    Threshold.Witness.fixed_bind]
  erw [fixed_sends, PMF.pure_bind]
  exact .pure ⟨rfl, { h with records := ⟨h.records.1, h.records.2.1, rfl, h.records.2.2.2⟩ }⟩
omit zero hT
/-- The three lots of the run. -/
def Lots (y : Lot) : Prop := y = .pool 0 ∨ y = .kit (0, 0) ∨ y = .nonce (1, 0)
/-- A deposit of a helper is one on both sides. -/
theorem Twin.deposit (h : Twin panel c key χ V lead s t) {j} (hj : j ∈ panel c \ p.signers c) {y} (hy : Lots y) (named) :
    Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ V lead r.2.1 r'.2) (onHome panel X N H T hash key (.inr (.deposit j y named)) (s, f))
      (onWire panel H T C'.1 N key (.inr (.deposit j y named)) t) := by
  rw [onHome, late, onHome_eq, onWire, gameHost]
  by_cases d : (j, y) ∈ t.desk.deposited
  · simp only [turn, Wire.First.move, dif_neg (show ¬ ∃ c, Deposits panel ∅ s.base.toFront s.more j y c from fun ⟨_, z⟩ => z.2.1 (h.records.2.2.2.1 ▸ d)),
      dif_neg (show ¬ ∃ c, t.desk.Deposits panel ∅ j y c from fun ⟨_, z⟩ => z.2.1 d)]
    exact (PMF.pure_map ..).symm ▸ Joint.pure ⟨rfl, h⟩
  obtain ⟨⟨r₀, a₁, a₂, a₃, a₄⟩, r₁, b₁, b₂, b₃, b₄⟩ := h.requests
  obtain ⟨t₀, t₁, x₁, x₂, x₃⟩ := h.helpers j hj
  have dep : Deposits panel ∅ s.base.toFront s.more j y c := by
    refine ⟨by simpa using hj, h.records.2.2.2.1 ▸ d, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact ⟨t₀, r₀, a₁, a₃, a₂⟩
    · exact ⟨t₀, r₀, a₁, a₃, 0, by omega, by rw [a₂]⟩
    · exact ⟨t₁, r₁, b₁, b₃, ⟨0, by omega, by rw [b₂]⟩, by rw [h.pool]; exact t₀⟩
  have dep' : t.desk.Deposits panel ∅ j y c := by
    refine ⟨by simpa using hj, d, by rw [h.near.key.2]; nofun, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact h.programs.1
    · exact ⟨h.programs.1, h.programs.2.2.1⟩
    · exact ⟨h.programs.2.1, h.programs.2.2.2, by rw [h.wire.2.2]; exact h.programs.1, by rw [h.wire.1]; nofun⟩
  have ex : ∃ c, Deposits panel ∅ s.base.toFront s.more j y c := ⟨c, dep⟩
  have ex' : ∃ c, t.desk.Deposits panel ∅ j y c := ⟨c, dep'⟩
  have ec : ex.choose = c := by
    obtain ⟨-, -, -, u, z, z', -⟩ := ex.choose_spec
    obtain ⟨-, -, -, u', w, w', -⟩ := dep
    rw [← z', ← w', Option.some.inj (z.symm.trans w)]
  have ec' : ex'.choose = c := by
    have d := ex'.choose_spec.2.2.2
    have d' := dep'.2.2.2
    rcases hy with rfl | rfl | rfl
    · exact (Prod.mk.inj (Option.some.inj (d.symm.trans d'))).2
    · exact (Prod.mk.inj (Option.some.inj (d.1.symm.trans d'.1))).2
    · exact (Prod.mk.inj (Option.some.inj (d.1.symm.trans d'.1))).2
  have nm : s.more.name y.batch named = s.more := by
    have : y.batch < 3 := by rcases hy with rfl | rfl | rfl <;> decide
    simp only [More.name, h.own.2.2 _ this, Option.getD_some]; rw [← h.own.2.2 _ this, update_eq_self]
  have nm' : (t.desk.name none named).name y.batch named = t.desk := by
    rw [name_same (W := t.desk) (by rw [h.wire.1]; nofun), name_same (by rw [h.wire.1]; nofun)]
  have tw : Twin panel c key χ V lead { s with more := { s.more with deposited := insert (j, y) s.more.deposited } }
      { t with desk := { t.desk with deposited := insert (j, y) t.desk.deposited } } :=
    { h with records := ⟨h.records.1, h.records.2.1, h.records.2.2.1, by rw [h.records.2.2.2.1], h.records.2.2.2.2⟩ }
  have na (n) (hn : n < 3) := tw.named (r := ⟨.kits, c, 0, 0, fun _ _ => none⟩) (a := 0) (by decide) (fun _ => rfl) hn
  have fin {x o} (e : ∀ u, (ownProducts C'.1 (panel c) (points χ) u x j).part y = (products C'.1 (panel c) (points χ) u o j).part y) :
      Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ V lead r.2.1 r'.2)
        ((((fixed (oracles H T) (ownGive panel ∅ C'.1 c (points χ) x (0, 0) j y)).map (·, f)).map fun r => ((some r.1,
          ({ s with more := { s.more with deposited := insert (j, y) s.more.deposited } } : Home F ∅ C')), r.2)).map fun r => (r.1.1, r.1.2, r.2))
        ((fixed (oracles H T) (give panel ∅ C'.1 c (points χ) o (0, 0) j y)).map fun d => (some d,
          ({ t with desk := { t.desk with deposited := insert (j, y) t.desk.deposited } } : State F.rings))) := by
    obtain ⟨d, e₁, e₂⟩ := fixed_ownGive panel C'.1 H T (κ := (0, 0)) e
    rw [e₁, e₂, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, tw⟩
  simp only [turn, Wire.First.move, dif_pos ex, dif_pos ex', ec, ec', nm, nm']
  rcases hy with rfl | rfl | rfl
  all_goals
    simp only [lot, tw.pool, show t.desk.pool 1 = 0 from congrFun h.wire.2.2 1]
    rw [plain_map, lawWith_map, law_after, Threshold.Witness.fixed_map, tw.wire_points]
    erw [na _ (by decide)]
    refine fin fun u => ?_
  · simp only [Products.part, ownProducts, products, Wire.Rings.Outputs.zip, Frame.Home.points, h.own.1]; rfl
  · simp only [Products.part, ownProducts, products, Wire.Rings.Outputs.zip]
    erw [x₂, x₃]
    simp only [Wire.First.values, Wire.values, h.vault.1]; rfl
  · simp only [Products.part, ownProducts, products, Wire.Rings.Outputs.zip]
    erw [x₁]
    simp only [Wire.First.values, Wire.values, truth, h.vault.1, h.vault.2, Wire.Rings.Outputs.zip]; rfl

/-! ## Programs of such moves -/
theorem mirror {Q α σ τ : Type} {A : Q → Type} {P : Q → Prop} {I : (x : Q) → σ → PMF (A x × σ)} {K : (x : Q) → τ → PMF (A x × τ)} {Rel : σ → τ → Prop}
    (step : ∀ x s t, P x → Rel s t → Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (I x s) (K x t)) {m : Prog Q A α} (h : Only P m) {s t} (i : Rel s t) :
    Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (lawWith I m s) (lawWith K m t) := by
  induction m generalizing s t with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw l k ih => exact (Joint.diag (Rel := fun a b => a = b ∧ a ∈ l.support) fun _ h => ⟨rfl, h⟩).bind fun b _ e => e.1 ▸ ih b (h b e.2) i
  | ask x k ih => exact (step x s t h.1 i).bind fun r r' ⟨e, i'⟩ => e ▸ ih r.1 (h.2 r.1) i'
theorem only_mapM {Q α β : Type} {A : Q → Type} {P : Q → Prop} {g : α → Prog Q A β} (l : List α) (h : ∀ a ∈ l, Only P (g a)) : Only P (l.mapM g) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact only_bind (h a (by simp)) fun _ => only_bind (ih fun i hi => h i (by simp [hi])) fun _ => trivial
theorem only_forM {Q α : Type} {A : Q → Type} {P : Q → Prop} {g : α → Prog Q A Unit} (l : List α) (h : ∀ a ∈ l, Only P (g a)) : Only P (l.forM g) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact only_bind (h a (by simp)) fun _ => ih fun i hi => h i (by simp [hi])
variable (panel c) in
/-- Hashes, deposits of helpers for the three lots, and answers of signers. -/
def Closing : Bytes ⊕ Wire.First.Move F.rings → Prop
  | .inl _ | .inr (.hash _) => True | .inr (.deposit j y _) => j ∈ panel c \ p.signers c ∧ Lots y
  | .inr (.answer a j _) => a = (2, 0) ∧ j ∈ p.signers c | _ => False
theorem only_respond (named) {v : View} (hv : v.kit = (0, 0)) (o) : Only (Closing (F := F) panel c) (respond panel c (1, 0) named (2, 0) v o) := by
  have col {y : Lot} (hy : Lots y) : Only (Closing (F := F) panel c) (collect panel c named y) :=
    only_map _ (only_mapM _ fun j hj => only_map _ (only_call ⟨mem_toList.1 hj, hy⟩))
  exact only_bind (col (.inl (by rw [hv]))) fun _ => only_bind (col (.inr (.inl (by rw [hv])))) fun _ => only_bind (col (.inr (.inr rfl))) fun _ =>
    only_bind (only_mapM _ fun j hj => only_map _ (only_call ⟨rfl, mem_toList.1 hj⟩)) fun _ => only_bind (only_each fun _ => only_call trivial) fun _ =>
    only_bind (only_each fun _ => only_call trivial) fun _ => trivial
variable (c) in
/-- Hashes, calls of signers on the attempt, and the call for its verdict. -/
def Signing : Bytes ⊕ MoulinCores.Call p → Prop
  | .inl _ => True | .inr x => (∃ j ∈ p.signers c, ∃ y : Five p, x = .act 2 (y.act j)) ∨ x = .act 2 (.ask 0)
theorem only_second (k : Public) (msg : Bytes) : Only (Signing c) (MoulinCores.Honest.second (p.signers c) 2 k msg) := by
  have one {j} (hj : j ∈ (p.signers c).toList) (y : Five p) : Signing c (.inr (.act 2 (y.act j))) := .inl ⟨j, mem_toList.1 hj, y, rfl⟩
  have all (y : Five p) : Only (Signing c) (MoulinCores.Honest.all (p.signers c) 2 y.act) := only_forM _ fun j hj => ⟨one hj y, fun _ => trivial⟩
  refine only_bind (only_mapM _ fun j hj => ⟨one hj (.top msg), fun _ => trivial⟩) fun _ => only_bind (all (.hear _)) fun _ =>
    only_bind (only_forM _ fun _ _ => only_bind (only_mapM _ fun j hj => ⟨one hj .opens, fun _ => trivial⟩) fun _ => all (.tell ..)) fun _ =>
    only_bind (all .release) fun _ => ⟨.inr rfl, fun r => ?_⟩
  rcases r with _ | _ | z
  · trivial
  · trivial
  · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ =>
      ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩
theorem read_last (L : Tally F.rings) (x : MoulinCores.Call p) (o) (h : ∀ a, (L.last a).kit = (0, 0))
    (ho : ∀ l m, o.2.1 = some ⟨l, m⟩ → l.kit = (0, 0)) (a) : ((L.read c x o).2.last a).kit = (0, 0) := by
  unfold Tally.read
  split <;> try exact h a
  all_goals dsimp only; split_ifs <;> try exact h a
  simp only [update_apply]; split_ifs
  exacts [ho _ _ rfl, h a]

include zero hT in
theorem twin_runs {α : Type} {A : Adversary p α} (hA : Only (Signing c) A) (named) (L : Tally F.rings) (hL : ∀ a, (L.last a).kit = (0, 0))
    (h : Twin panel c key χ V lead s t) : Joint (fun r r' => r.1 = r'.1 ∧ Twin panel c key χ V lead r.2.2.1 r'.2.2)
      (lawWith (under (onHome panel X N H T hash key) (clerk panel c (1, 0) named)) A (L, s, f))
      (lawWith (onClerk panel H T C'.1 N key c (1, 0) named) A (L, t)) := by
  refine (mirror (Rel := fun s t => s.1 = t.1 ∧ (∀ a, (s.1.last a).kit = (0, 0)) ∧ Twin panel c key χ V lead s.2.1 t.2)
    (fun x ⟨L, s, f⟩ ⟨L', t⟩ hx ⟨e, hL, h⟩ => ?_) hA ⟨rfl, hL, h⟩).mono fun _ _ ⟨a, _, _, b⟩ => ⟨a, b⟩
  obtain rfl : L = L' := e
  rcases x with z | x
  · rw [onClerk_hash]
    simp only [Common.under, clerk, lawWith_map, Wire.First.Witness.play, lawWith_call]
    rw [onHome_hash, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, rfl, hL, h⟩
  rcases hx with ⟨j, hj, y, rfl⟩ | rfl
  · have no : ¬ Asks (.act 2 (y.act j)) := by cases y <;> exact not_false
    simp only [onClerk, Common.under, clerk_call _ _ _ _ no, lawWith_map, Wire.First.Witness.play, lawWith_call, PMF.map_comp]
    exact .map _ _ ((Twin.call zero hT h hj y named _).mono fun _ _ ⟨a, b, d⟩ => ⟨by rw [comp_apply, comp_apply, a], by rw [comp_apply, comp_apply, a],
      read_last _ _ _ hL d, b⟩)
  · simp only [onClerk, Common.under, clerk, lawWith_map, PMF.map_comp]
    refine .map _ _ ((mirror (Rel := fun s t => Twin panel c key χ V lead s.1 t) (fun x ⟨s, f⟩ t hx h => ?_) (only_respond named (hL _) _) h).mono
      fun _ _ ⟨a, b⟩ => ⟨by rw [comp_apply, comp_apply, a], rfl, hL, b⟩)
    rcases x with z | z | _ | ⟨j, y, n⟩ | ⟨a, j, e⟩
    · rw [onHome_hash]; exact .pure ⟨rfl, h⟩
    · rw [onHome_look]; exact .pure ⟨rfl, h⟩
    · exact hx.elim
    · exact h.deposit hx.1 hx.2 n
    · obtain ⟨rfl, hj⟩ := hx; exact Twin.answer zero hT h hj e
end Late
open Late MoulinCores.Honest

theorem signsAfter : SignsAfter := by
  intro p F panel C' X c N H T hash key χ msg ε s f V lead ok fr tg hR hz hT t t' _ _ ht h r hr
  have zero (W ψ) : tagOf (R := F.rings) χ W ψ = 0 := tagOf_zero
    ⟨funext fun i => ((fr.tags tg).1 χ i).trans (by simp [hz.1]), funext fun e => ((fr.tags tg).2 χ e).trans (by simp [hz.2])⟩ W ψ
  have fit : Fits panel ∅ C'.1 F.rings ε := ⟨ok, hR, empty_subset _, C'.2⟩
  obtain ⟨j₀, hj₀⟩ := Wire.Witness.Run.signers_nonempty ok c
  let v : Choices p := ⟨c, 0, 0, ⟨Pi.single j₀ 1, 0⟩, default⟩
  have S : hon v ∅ = p.signers c := sdiff_empty
  obtain ⟨B, pr, sg, made, tied⟩ := exists_start (key := key) (Late.points χ) H T v fit t (by rw [S]; exact (sum_pi_single' ..).trans (if_pos hj₀)) ht
  let V' : Vault p := { V with tries := update V.tries (2, 0) { V.tries (2, 0) with
    plan := { (V.tries (2, 0)).plan with honest := hon v ∅ }, entered := hon v ∅ } }
  have e' : V'.tries (2, 0) = { V.tries (2, 0) with plan := { (V.tries (2, 0)).plan with honest := hon v ∅ }, entered := hon v ∅ } := by
    simp only [V', update_self]
  let y : Name → p.Party → Vec 5 Fq := fun a j => if a = (2, 0) ∧ j ∈ hon v ∅ then s.base.noise (2, 0) j else 0
  have b := h.base
  have tie := tied V' y lead (by rw [e']) (by rw [e']; exact b.noise.1) (by rw [e'])
    (by rw [e', S]; exact b.noise.2.trans (sum_congr rfl fun j hj => (if_pos ⟨rfl, S ▸ hj⟩).symm)) fun _ _ n => if_neg n
  have va : truth (F := F) key V' lead = truth key V lead := by simp only [truth, Wire.values, e']; rfl
  obtain ⟨⟨q₁, -, q₃, q₄, q₅, -⟩, rq, lc⟩ := id pr
  obtain ⟨⟨r₂, a₁, -, a₂, -, a₃, a₄⟩, a₅⟩ := b.requests
  have twin : Late.Twin panel c key χ V' lead s ⟨deskOf (Late.points χ) B lead, V', y, 0⟩ :=
    ⟨⟨rfl, by rw [e']; exact b.noise.1⟩, ⟨⟨b.key', q₁⟩, ⟨⟨⟨r₂, a₁, a₂, a₃, a₄⟩, a₅⟩, ⟨_, by rw [deskOf, rq]; rfl, rfl, rfl, fun _ => rfl⟩, _, by rw [deskOf, rq]; rfl, rfl⟩,
      fun j hj => ⟨(b.held j hj).2.2.2.trans (lc j (S ▸ hj)).2.2.2.symm, fun _ _ e => by rw [(b.held j hj).2.2.2] at e; cases e; rfl⟩,
      fun j hj z hz => by
        rcases hz with rfl | rfl | ⟨x, rfl⟩
        exacts [(b.held j hj).1.trans (lc j (S ▸ hj)).1.symm, (b.held j hj).2.1.trans (lc j (S ▸ hj)).2.1.symm,
          ((b.held j hj).2.2.1 x).trans ((lc j (S ▸ hj)).2.2.1 x).symm],
      by rw [b.quiet.1, deskOf, q₃], by rw [b.quiet.2.1, deskOf, q₄], ⟨by rw [b.quiet.2.2.1, deskOf, q₅], by simp [b.quiet.2.2.1]⟩,
      by rw [deskOf, sg]; exact List.nil_subset _⟩, ⟨b.quiet.2.2.2.2.1, h.fresh⟩, ⟨rfl, rfl, rfl⟩,
      ⟨by rw [Desk.program, deskOf, rq]; rfl, by rw [Desk.program, deskOf, rq]; rfl, made⟩, ⟨b.named, h.named⟩, h.pool, h.requests,
      fun j hj => ⟨(b.points j hj).1, va ▸ (b.points j hj).2, if_pos ⟨rfl, S ▸ hj⟩, h.tags j hj⟩, fun j hj => va ▸ h.helpers j hj⟩
  rw [after, lawWith_via] at hr
  change r ∈ (lawWith (onHome panel X N H T hash key) _ _).support at hr
  rw [lawWith_map, lawWith_serve, PMF.map_comp] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨μ, m₁, m₂, rel⟩ := twin_runs (X := X) (N := N) (H := H) (hash := hash) (f := f) zero hT (only_second key.pub msg) (fun _ => {})
    { lead := update 0 (2, 0) lead } (fun _ => rfl) twin
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 (m₁ ▸ hu :)
  obtain ⟨e₁, tw⟩ := rel x hx
  obtain ⟨w, hw, good, -, sg'⟩ := (joint_second (H := H) (named := fun _ => {}) fit t' key.pub msg tie).right
    (m₂ ▸ (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩ :)
  obtain ⟨-, sig, -, out⟩ := second_ends (v := v) ok (Nat.zero_le _) t' pr.ready V' w (by rw [S, ← same_host]; exact hw)
  have ch : chal H key msg V' = chal H key msg V := by simp only [chal, e']
  have so : sigOf H key msg V' = sigOf H key msg V := by simp only [sigOf, ch, e']
  refine ⟨tw.near.signed (sg' ▸ sig), fun pass => ?_⟩
  have := out (by simpa only [Pass, ch, so, Vault.low, Vault.masked, e'] using pass)
  exact e₁.trans ((good (this ▸ nofun)).trans (this.trans (congrArg some so)))

end MoulinCores.Run.First.Honest
