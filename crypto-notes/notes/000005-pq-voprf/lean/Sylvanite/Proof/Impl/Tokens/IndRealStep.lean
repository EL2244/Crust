import Sylvanite.Proof.Impl.Tokens.IndStep
import Sylvanite.Proof.Impl.Tokens.Serve
/-! `guess` keeps up with the real client. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Client Impl Impl.Tok Impl.Tok.Cl Hide Shade Engine

/-- Only keys are sealed and checked; only three records are plain. -/
def Open (y : BNext) : Prop := True ∧ match y.2.2 with
  | .seal _ => ∃ p e o s, y.2.1 = .keySeal p e o s
  | .check .. => ∃ p e o, y.2.1 = .keyCheck p e o
  | .read r | .swap r .. => r = 0 ∨ r = 1 ∨ r = 3
  | _ => True

section
variable {c : Config L} {m : Memory}
theorem open_ite {p : Prop} [Decidable p] {a b : BNext} (h : p → Open a) (h' : ¬ p → Open b) :
    Open (if p then a else b) := by split <;> simp_all
theorem open_stop (e) : Open (stop m e) := ⟨trivial, trivial⟩
theorem open_finish (e) : Open (finish m e) := by cases e <;> exact ⟨trivial, trivial⟩
theorem open_haveKey (p e) : Open (haveKey m p e) := ⟨trivial, .inr (.inr rfl)⟩
theorem open_needKey (p) : Open (needKey c m p) := by
  unfold needKey; split
  · exact open_stop _
  · exact open_ite (fun _ => open_stop _) fun _ => open_ite (fun _ => open_haveKey ..) fun _ => ⟨trivial, by simp⟩
theorem open_start (op f o now) : Open (start c m op f o now) := by
  unfold start
  repeat' first | exact open_stop _ | exact ⟨trivial, trivial⟩ | exact ⟨trivial, .inl rfl⟩ | split

theorem open_step (p e) : Open (step c m p e) := by
  cases p <;> simp only [step, orStop, orRefund, retry, listed, blinded, Option.elim]
  all_goals repeat' first
    | exact open_stop _ | exact open_finish _ | exact open_haveKey .. | exact open_needKey _
    | exact ⟨trivial, trivial⟩ | exact ⟨trivial, .inl rfl⟩ | exact ⟨trivial, .inr (.inl rfl)⟩ | exact ⟨trivial, .inr (.inr rfl)⟩
    | exact ⟨trivial, _, _, _, rfl⟩ | exact ⟨trivial, _, _, _, _, rfl⟩ | split
end

open Classical in
/-- The event that engine.rs or the caller gives for an action. -/
def Gave (r : U8 → Bytes) (ev : machine.Event) (fault : Option Bool) (ev' : machine.Event) : machine.Action → Prop
  | .Random n => if fault.isSome then ev' = failed else ∃ x : Cl.V, x.length = n.val ∧ ev' = .Bytes x
  | .Validate .. => ev' = failed ∨ ∃ b, ev' = .Bytes b
  | .Blind .. => ev' = failed ∨ ¬ fault.isSome ∧ ∃ b, ev' = .Bytes b
  | .Finalize _ => ev' = failed ∨ ∃ l, ev' = .Outputs l
  | .Load .. => ev' = failed ∨ ev' = .Flag true
  | .Seal _ => ∃ b, ev' = .Bytes b
  | .Check .. => ∃ b, ev' = .Flag b
  | act => ev' = (outer r ev fault act).1

/-- `y'` shows what `y` does, if `next` is its action. -/
def Match (y : BNext) (next : machine.Action) (y' : Next L Unit Unit Stock) : Prop :=
  y'.1 = y.1 ∧ (ended next = false → hollow y'.2.1 = hollow (erP y.2.1) ∧ writes y'.2.2 = writes (erA y.2.2))

/-- The action of `y`, or the end of an operation that has stalled. -/
def Shows (y : BNext) (next : machine.Action) : Prop :=
  ∃ r, actionV r = y.2.2.bytes ∧ (next = redact r ∨ next = .Fail .Network ∧ ∃ d, timed d r = true)

variable {c : Config L} {m : Memory} {cur : Bytes} {p : BPos} {a : Act} {next : machine.Action}

theorem match_er (e) : Match (step c m p e) next (step c m (hollow (erP p)) (erE e)) := by
  obtain ⟨h₁, h₂, h₃⟩ := hollow_step (c := c) (m := m) (erP p) (erE e)
  rw [er_step] at h₁ h₂ h₃
  exact ⟨h₁, fun _ => ⟨h₂, h₃⟩⟩

theorem match_veiled (z : Veiled p) {e : Hide.Ev} {g : Hide.Ev} (h : Shows (step c m p e) next)
    (late : ∀ r d, actionV r = (step c m p e).2.2.bytes → timed d r = true →
      (step c m p (.failed .network : Hide.Ev)).1 = (step c m p e).1)
    (hg : (∀ x, (step c m p e).2.2 ≠ .fail x) → (∀ u l, (step c m p e).2.2 ≠ .get u l) →
      Match (step c m p e) next (step c m (hollow (erP p)) (erE g))) :
    Match (step c m p e) next (step c m (hollow (erP p)) (orNext next (erE g))) := by
  obtain ⟨r, hr, rfl | ⟨rfl, d, t⟩⟩ := h
  · by_cases f : ∃ x, (step c m p e).2.2 = .fail x
    · obtain ⟨x, f⟩ := f
      have := (veiled_step z).1 x f
      rw [f] at hr
      cases r <;> cases hr
      rw [this]; exact match_er (.failed _)
    by_cases u : ∃ u l, (step c m p e).2.2 = .get u l
    · obtain ⟨u, l, f⟩ := u
      have := (veiled_step z).2 u l f
      rw [f] at hr
      cases r <;> cases hr
      rw [this]; exact match_er (.failed _)
    have : orNext (redact r) (erE g) = erE g := by
      clear hg late
      generalize (step c m p e).2.2 = y at hr f u
      cases r <;> cases y <;> first | rfl | cases hr | skip
      all_goals first | rfl | exact absurd ⟨_, rfl⟩ f | exact absurd ⟨_, _, rfl⟩ u | (simp only [redact]; split <;> rfl)
    rw [this]; exact hg (fun x y => f ⟨x, y⟩) fun x y z => u ⟨x, y, z⟩
  · exact ⟨(match_er (next := .List) (.failed .network)).1.trans (late r d hr t), nofun⟩

theorem match_check {q e o z} (h : Shows (step c m (.keyCheck q e o) (.flag z : Hide.Ev)) next) :
    Match (step c m (.keyCheck q e o) (.flag z : Hide.Ev)) next
      (step c m (hollow (erP (.keyCheck q e o))) (.flag (loads next))) := by
  obtain ⟨r, hr, hn⟩ := h
  simp only [step, Event.toFlag, orStop, erP, At.map, hollow] at hr ⊢
  by_cases y : z = true ∧ num(digestBytes) ≤ o.length
  · rw [if_pos y] at hr ⊢
    cases r <;> try cases hr
    all_goals
      obtain rfl | ⟨-, d, t⟩ := hn
      exacts [by rw [if_pos ⟨rfl, y.2⟩]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, by cases t]
  · rw [if_neg y] at hr ⊢
    cases r <;> try cases hr
    all_goals
      obtain rfl | ⟨-, d, t⟩ := hn
      exacts [by rw [if_neg (by simp [redact, loads])]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, by cases t]

/-- The part of `Whole` that the records give. -/
def Whole.of (a : Whole) (j : ℕ) (r : U8 → Bytes) : Whole :=
  { a with stock := Function.update a.stock j (blanks (r 2#u8)), dir := r 0#u8, key := r 1#u8, count := r 3#u8 }

def opens (o : List ℕ) (n : ℕ) (fault : Option Bool) : machine.Action → List ℕ × ℕ
  | .Blind .. => if fault.isSome then (o, n) else (o ++ [n], n + 1)
  | .Finalize _ => (o.tail, n)
  | _ => (o, n)

variable {k : Kind}

theorem keeps (hk : c.kind = k)
    {r : U8 → Bytes} {ra ev ev' fault} (w : Stocked (r 2#u8)) (h : Sane c (r 2#u8) p a) (o : Open (m, p, a))
    (he : a.ends = false) (hr : actionV ra = a.bytes) (x : Gave r ev fault ev' ra)
    (hn : Shows (step c m p ((eventV ev').typed p)) next) (W : Whole) (b : Busy) (hb : b.swap = swapOf ra) (n j) :
    Due c (r 2#u8) a ((eventV ev').typed p) ∧ ∃ E,
      guess k j (W.of j r) b ev fault n next (redact ra) = (E, W.of j (outer r ev fault ra).2,
        { b with opened := (opens b.opened n fault ra).1 }, (opens b.opened n fault ra).2) ∧
      Match (step c m p ((eventV ev').typed p)) next (step c m (hollow (erP p)) E) := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := b
  dsimp only at hb; subst hb
  have pl (ev : machine.Event) : plain ev = erE (eventV ev).plain := rfl
  have ext : Pub.Ext a → ∀ ev : BEvent, ev.typed p = ev.plain ∧ Due c (r 2#u8) a ev.plain := fun e ev =>
    ⟨by cases h <;> first | rfl | exact e.elim,
      .plain _ (by rintro rfl; exact e) (by rintro _ rfl; exact e) (by rintro _ rfl; exact e)⟩
  have num : ∀ (j : U8) (n : U8), j.val = n.val → j = n := fun _ _ => UScalar.eq_of_val_eq
  have isExt : (∀ x y, a ≠ .swapW x y) → a ≠ .readW → (∀ x, a ≠ .random x) → (∀ x y, a ≠ .validate x y) →
      (∀ x y, a ≠ .load x y) → (∀ x y, a ≠ .blind x y) → (∀ x, a ≠ .finalize x) → Pub.Ext a := by
    cases h <;> first | exact fun _ _ _ _ _ _ _ => ‹_› | simp_all
  cases a <;> cases ra <;> simp only [actionV, Action.bytes, reduceCtorEq] at hr <;> try (cases he; done)
  case «seal».Seal =>
    obtain ⟨t, d⟩ := ext trivial (eventV ev')
    obtain ⟨_, _, _, _, rfl⟩ : ∃ q e o s, p = .keySeal q e o s := o.2
    obtain ⟨z, rfl⟩ := x
    rw [t] at hn ⊢
    refine ⟨d, _, rfl, match_veiled (g := .bytes []) (by trivial) hn (fun y d e t => ?_) fun n₁ _ => ?_⟩
    · simp only [step, eventV, BEvent.plain, Event.toBytes, orStop]; split <;> rfl
    · simp only [step, eventV, BEvent.plain, Event.toBytes] at n₁ ⊢
      split
      · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
      · rw [if_neg ‹_›] at n₁; exact absurd rfl (n₁ _)
  case check.Check =>
    obtain ⟨t, d⟩ := ext trivial (eventV ev')
    obtain ⟨_, _, _, rfl⟩ : ∃ q e o, p = .keyCheck q e o := o.2
    obtain ⟨z, rfl⟩ := x
    rw [t] at hn ⊢
    exact ⟨d, _, rfl, match_check hn⟩
  case read.Read _ q =>
    obtain ⟨t, d⟩ := ext (isExt nofun nofun nofun nofun nofun nofun nofun) (eventV ev')
    cases hr
    refine ⟨t ▸ d, plain ev', ?_, t ▸ match_er _⟩
    rcases o.2 with z | z | z
    · obtain rfl := num q 0#u8 z; simp [guess, redact, swapOf, Gave, outer, Whole.of, opens] at x ⊢; rw [x]
    · obtain rfl := num q 1#u8 z; simp [guess, redact, swapOf, Gave, outer, Whole.of, opens] at x ⊢; rw [x]
    · obtain rfl := num q 3#u8 z; simp [guess, redact, swapOf, Gave, outer, Whole.of, opens] at x ⊢; rw [x]
  case swap.Swap _ _ _ q old new =>
    obtain ⟨t, d⟩ := ext (isExt nofun nofun nofun nofun nofun nofun nofun) (eventV ev')
    cases hr
    refine ⟨t ▸ d, plain ev', ?_, t ▸ match_er _⟩
    rcases o.2 with z | z | z
    · obtain rfl := num q 0#u8 z
      simp [guess, redact, swapOf, Gave, outer, Whole.of, opens] at x ⊢; rw [x]
    · obtain rfl := num q 1#u8 z
      simp [guess, redact, swapOf, Gave, outer, Whole.of, opens] at x ⊢; rw [x]
    · obtain rfl := num q 3#u8 z
      simp [guess, redact, swapOf, Gave, outer, Whole.of, opens] at x ⊢; rw [x]
  case readW.Read q =>
    obtain rfl := num q 2#u8 (BAction.read.inj hr)
    have t : ∀ ev : BEvent, ev.typed p = ev.wallet := fun _ => by
      cases h <;> first | rfl | (exfalso; simp_all [Pub.Ext, Action.ends])
    obtain ⟨_, -, -, len⟩ := w.dec
    have e : (eventV ev').typed p = if fault.isSome then .failed .store else .wallet (r 2#u8) (decWallet (r 2#u8)) := by
      rw [t, show ev' = _ from x]
      simp only [outer, access]
      split
      · rfl
      · rw [Un.ofBytes_view, Pub.ofBytes, Option.filter_some, if_pos (by simp; scalar_tac)]
        exact if_pos (len.trans (by decide))
    rw [e]
    refine ⟨by split; exacts [.failed .., w.read.1], erE _, ?_, match_er _⟩
    simp only [guess, redact, if_true, outer, opens]
    split
    · rfl
    · rw [(w.read (c := c)).2]; simp only [Whole.of, Function.update_self]
  case swapW.Swap old new q o' n' =>
    simp only [BAction.swap.injEq] at hr
    obtain rfl := num q 2#u8 hr.1
    have t : ∀ ev : BEvent, ev.typed p = ev.plain := fun _ => by
      cases h <;> first | rfl | (exfalso; simp_all [Pub.Ext, Action.ends])
    obtain ⟨hit, bn, -⟩ := h.hit
    have eo : bytesV o'.val = old := hr.2.1
    have en : bytesV n'.val = new.bytes := hr.2.2
    have sw : swapOf (.Swap 2#u8 o' n') = some (blanks old, blanks new.bytes) := by rw [swapOf, if_pos rfl, eo, en]
    rw [t]
    refine ⟨.plain _ nofun nofun nofun, plain ev', ?_, match_er _⟩
    simp only [guess, redact, if_true, outer, opens, sw, reduceCtorEq, if_false,
      show ev' = _ from x, access, Prod.map, id, eo, en, Whole.of, Function.update_self, Function.update_idem, ← hit]
    by_cases c₁ : r 2#u8 = old <;> cases fault <;> simp [c₁, plain, eventV, BEvent.plain, Event.map, errV]
    all_goals split <;> simp_all
  case random.Random n q =>
    have t : ∀ ev : BEvent, ev.typed p = ev.nonces := fun _ => by
      cases h <;> first | rfl | (exfalso; simp_all [Pub.Ext, Action.ends])
    replace hr := BAction.random.inj hr
    rw [t]
    simp only [Gave] at x
    simp only [guess, redact, outer, opens]
    split at x
    · subst x; rw [if_pos ‹_›]; exact ⟨.failed .., _, rfl, match_er (.failed _)⟩
    · obtain ⟨y, l, rfl⟩ := x
      have l' : (vV y).length = 32 * n := by simpa [hr] using l
      have a : All 32 (chunks (vV y)) := fun z hz => by
        simp only [chunks, List.mem_map, List.mem_range] at hz
        obtain ⟨i, hi, rfl⟩ := hz
        simp only [List.length_take, List.length_drop]; omega
      simp only [eventV, BEvent.nonces, l', Nat.mul_mod_right, if_true, if_neg ‹¬ _›]
      refine ⟨.nonces ⟨a, a, rfl⟩, _, rfl, ?_⟩
      have : (.nonces (.replicate (q.val / 32) ()) : Ind.Ev) = erE (.nonces (chunks (vV y))) := by
        simp only [erE, Event.map, chunks, l', hr, List.map_const', List.length_map, List.length_range]
      exact this ▸ match_er _
  case list.List | get.Get | post.Post =>
    obtain ⟨t, d⟩ := ext trivial (eventV ev')
    refine ⟨t ▸ d, plain ev', ?_, t ▸ match_er _⟩
    simp [guess, redact, swapOf, show ev' = _ from x, outer, Whole.of, opens]
  all_goals
    have t : ∀ ev : BEvent, ev.typed p = ev.plain := fun _ => by
      cases h <;> first | rfl | (exfalso; simp_all [Pub.Ext, Action.ends])
    rw [t] at hn ⊢
  case load.Load =>
    refine ⟨.plain _ nofun nofun nofun, _, rfl, ?_⟩
    cases h <;> try (exfalso; simp_all [Pub.Ext, Action.ends]; done)
    refine match_veiled (g := .flag true) (by trivial) hn (fun y d e t => ?_) fun n₁ n₂ => ?_ <;> rcases x with rfl | rfl
    · rfl
    · simp only [step, eventV, BEvent.plain, haveKey] at e
      cases y <;> first | (cases t; done) | cases e
    · exact absurd rfl (n₂ _ _)
    · exact match_er (.flag true)
  case validate.Validate =>
    refine ⟨.plain _ nofun nofun nofun, _, rfl, ?_⟩
    cases h <;> try (exfalso; simp_all [Pub.Ext, Action.ends]; done)
    · refine match_veiled (g := .bytes []) (by trivial) hn (fun y d e t => ?_) fun n₁ n₂ => ?_ <;>
        rcases x with rfl | ⟨z, rfl⟩
      · rfl
      · simp only [step, eventV, BEvent.plain, haveKey] at e
        cases y <;> first | (cases t; done) | cases e
      · exact absurd rfl (n₂ _ _)
      · exact match_er (.bytes [])
    · refine match_veiled (g := .bytes []) (by trivial) hn (fun y d e t => ?_) fun n₁ n₂ => ?_ <;>
        rcases x with rfl | ⟨z, rfl⟩
      · rfl
      · simp only [step, eventV, BEvent.plain, Event.toBytes] at e ⊢
        by_cases q : (vV z).length ≤ c.kind.maxPublicKey
        · rw [if_pos q] at e
          simp only [orStop] at e
          split at e
          · cases y <;> first | (cases t; done) | cases e
          cases y <;> simp only [orStop, actionV, Action.bytes, reduceCtorEq, BAction.swap.injEq] at e
          simp only [timed, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at t
          rw [t.1] at e; cases e.1
        · rw [if_neg q]; rfl
      · exact absurd rfl (n₁ _)
      · simp only [step, eventV, BEvent.plain, Event.toBytes, erP, At.map, hollow, erE,
          Event.map, List.length_nil, Nat.zero_le, if_true] at n₁ ⊢
        by_cases q : (vV z).length ≤ c.kind.maxPublicKey
        · simp only [if_pos q, orStop]; split <;> exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
        · rw [if_neg q] at n₁; exact absurd rfl (n₁ _)
  case blind.Blind =>
    refine ⟨.plain _ nofun nofun nofun, ?_⟩
    simp only [guess, redact, outer, opens]
    split
    · obtain rfl := x.resolve_right fun z => z.1 ‹_›
      exact ⟨_, rfl, match_er (.failed _)⟩
    refine ⟨_, rfl, ?_⟩
    cases h <;> try (exfalso; simp_all [Pub.Ext, Action.ends]; done)
    refine match_veiled (g := .bytes []) (by trivial) hn (fun y d e t => ?_) fun n₁ n₂ => ?_ <;>
      rcases x with rfl | ⟨-, z, rfl⟩
    · rfl
    · simp only [step, eventV, BEvent.plain, Event.toBytes, blinded, orStop, stop]
      repeat' first | rfl | split
    · exact absurd rfl (n₁ _)
    · simp only [step, eventV, BEvent.plain, Event.toBytes] at n₁ ⊢
      split
      swap; · rw [if_neg ‹_›] at n₁; exact absurd rfl (n₁ _)
      simp only [erP, At.map, hollow, erE, Event.map, step, Event.toBytes, List.length_nil, Nat.zero_le, if_true, orStop,
        blinded, List.length_append, List.length_map, List.length_singleton, Match]
      split
      · exact ⟨rfl, fun _ => ⟨by simp [hollow, At.map, Function.comp_def], rfl⟩⟩
      · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  case finalize.Finalize =>
    have al : ∀ l : alloc.vec.Vec (Array U8 num(digestBytes)#usize), All num(digestBytes) (asV l.val) := fun l z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; simp
    refine ⟨by rcases x with rfl | ⟨l, rfl⟩; exacts [.failed .., .outputs (al l) (al l) rfl], _, rfl, ?_⟩
    cases h <;> try (exfalso; simp_all [Pub.Ext, Action.ends]; done)
    have g : (.outputs (.replicate k.outputs ()) : Ind.Ev) = erE (.outputs (.replicate k.outputs [])) := by
      simp [erE, Event.map]
    rw [g]
    refine match_veiled (by trivial) hn (fun y d e t => ?_) fun n₁ n₂ => ?_ <;> rcases x with rfl | ⟨z, rfl⟩
    · rfl
    · simp only [step, eventV, BEvent.plain]; repeat' split
      all_goals rfl
    · exact absurd rfl (n₁ _)
    · have l : (asV z.val).length = k.outputs := by
        by_contra q
        simp only [step, eventV, BEvent.plain, hk, if_pos q] at n₁
        exact n₁ _ rfl
      have : erE (.outputs (.replicate k.outputs [])) = erE (eventV (.Outputs z)).plain := by
        simp only [erE, Event.map, eventV, BEvent.plain, ← l, List.map_replicate, List.map_const']
      exact this ▸ match_er _

end Sylvanite.Tok.Ind
