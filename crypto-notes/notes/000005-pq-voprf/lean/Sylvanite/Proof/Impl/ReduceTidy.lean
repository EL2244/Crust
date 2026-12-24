import Sylvanite.Proof.Impl.ReduceForgerDefs
import Sylvanite.Proof.Math.Cost.Cross
import Sylvanite.Proof.Math.Final.PoprfForge
/-! The answers of the servers and of the forger are short. -/
namespace Sylvanite.Impl
open Final Cost Scheme Model Forger
open Sylvanite.Comp hiding pure
variable {Q α β : Type} {R : Q → Type}

/-- Every result under `H` has the property. -/
def Every (H : ∀ q, R q) (c : Comp Q R α) (P : α → Prop) : Prop := ∀ a ∈ (c.eval H).support, P a

namespace Every
variable {H : ∀ q, R q} {c : Comp Q R α} {P : α → Prop} {P' : β → Prop}
theorem pure {a : α} (h : P a) : Every H (Pure.pure a) P := fun _ e => (PMF.mem_support_pure_iff _ _).1 e ▸ h
theorem bind {k : α → Comp Q R β} (h : Every H c P) (hk : ∀ a, P a → Every H (k a) P') :
    Every H (c >>= k) P' := fun b e => by
  rw [eval_bind, PMF.mem_support_bind_iff] at e
  obtain ⟨a, ha, e⟩ := e; exact hk a (h a ha) b e
theorem map {f : α → β} (h : Every H c fun a => P' (f a)) : Every H (f <$> c) P' := h.bind fun _ x => pure x
theorem mono {P₂ : α → Prop} (h : Every H c P) (e : ∀ a, P a → P₂ a) : Every H c P₂ := fun a x => e a (h a x)
theorem triv : Every H c fun _ => True := fun _ _ => trivial
theorem of_all (h : ∀ a, P a) : Every H c P := fun a _ => h a
theorem coin {p : PMF α} (h : ∀ a ∈ p.support, P a) : Every H (Comp.coin p) P := by
  rwa [Every, eval_coin]
end Every

abbrev Brief (b : Bytes) : Prop := b.length ≤ 2 ^ 24

theorem good_iff {q : Srv} {r : q.Ans ℕ} (h1 : ∀ n ∈ (Reply.of q r).leak, n < 256)
    (h2 : (Reply.of q r).leak.length ≤ 8) (ha : ∀ x ∈ (Reply.of q r).a, Brief x)
    (hb : ∀ x ∈ (Reply.of q r).b, Brief x)
    (ho : ∀ l ∈ (Reply.of q r).outs, l.length ≤ 1000 ∧ ∀ x ∈ l, Brief x)
    (hc : ∀ i t x y, q = .check i t x y → (Reply.of q r).ok = true → t.length < 65535 ∧ x.length < 65535) :
    Good q r := by
  refine ⟨clip_eq ?_ ?_, h1, hc⟩
  · generalize Reply.of q r = x at *
    obtain ⟨l, a, b, _ | o, k⟩ := x
    · simp [Reply.enc]
    · have := (ho o rfl).1; simp [Reply.enc]; omega
  · generalize Reply.of q r = x at *
    obtain ⟨l, a, b, o, k⟩ := x
    simp only [Reply.enc, List.mem_cons]
    rintro _ (rfl | rfl | rfl | rfl | h)
    · simp at h2 ⊢; omega
    · simp
    · cases a; exacts [by simp, ha _ rfl]
    · cases b; exacts [by simp, hb _ rfl]
    · cases o; exacts [by simp at h, (ho _ rfl).2 _ h]

/-- At most four leaked values, each below 256. -/
def Leaks (l : List ℕ) : Prop := l.length ≤ 4 ∧ ∀ n ∈ l, n < 256
theorem Leaks.nil : Leaks [] := by simp [Leaks]
theorem Leaks.one {n} (h : n < 256) : Leaks [n] := by simpa [Leaks]

section
variable {l : List ℕ} (hl : Leaks l) {a b : Option Bytes} (ha : ∀ x ∈ a, Brief x) (hb : ∀ x ∈ b, Brief x)
include hl
theorem good_key {src} {k : Option (Bytes × Bytes)} (h : ∀ x ∈ k, Brief x.1 ∧ Brief x.2) :
    Good (.key src) (l, k) := by
  refine good_iff hl.2 (hl.1.trans (by norm_num)) ?_ ?_ nofun nofun
  all_goals rcases k with _ | k
  exacts [nofun, fun _ e => Option.some.inj e ▸ (h k rfl).1, nofun, fun _ e => Option.some.inj e ▸ (h k rfl).2]
theorem good_check {i t x y} {v : Bool} (h : v = true → t.length < 65535 ∧ x.length < 65535) :
    Good (.check i t x y) (l, v) :=
  good_iff hl.2 (hl.1.trans (by norm_num)) nofun nofun nofun (by rintro _ _ _ _ ⟨⟩; exact h)
theorem good_finish {j r} {v : Bool} : Good (.finish j r) (l, v) :=
  good_iff hl.2 (hl.1.trans (by norm_num)) nofun nofun nofun nofun
include ha
theorem good_upkeep {i} : Good (.upkeep i) (l, a) :=
  good_iff hl.2 (hl.1.trans (by norm_num)) ha nofun nofun nofun
theorem good_eval {i t r} : Good (.eval i t r) (l, a) :=
  good_iff hl.2 (hl.1.trans (by norm_num)) ha nofun nofun nofun
theorem good_value {i t r} : Good (.value i t r) (l, a) :=
  good_iff hl.2 (hl.1.trans (by norm_num)) ha nofun nofun nofun
theorem good_start {i t r} : Good (.start i t r) (l, a) :=
  good_iff hl.2 (hl.1.trans (by norm_num)) ha nofun nofun nofun
omit hl in
theorem good_corrupt {i} : Good (.corrupt i) a := good_iff nofun (Nat.zero_le _) ha nofun nofun nofun
include hb
theorem good_session {i t xs s} {o : Option (List Bytes)} (ho : ∀ l ∈ o, l.length ≤ 1000 ∧ ∀ x ∈ l, Brief x) :
    Good (.session i t xs s) (l, a, b, o) :=
  good_iff hl.2 (hl.1.trans (by norm_num)) ha hb ho nofun
end

theorem Leaks.snoc {l l' : List ℕ} (h : l.length ≤ 2 ∧ ∀ n ∈ l, n < 256) (h' : l'.length ≤ 2)
    (h'' : ∀ n ∈ l', n < 256) : Leaks (l ++ l') :=
  ⟨by simp; omega, fun n e => (List.mem_append.1 e).elim (h.2 n) (h'' n)⟩

theorem brief_none : ∀ y ∈ (none : Option Bytes), Brief y := nofun
theorem brief_some {x : Bytes} (h : Brief x) : ∀ y ∈ some x, Brief y := fun _ e => Option.some.inj e ▸ h

/-- Leakage below 256 and a short string. -/
def Plain1 (o : ℕ × Option Bytes) : Prop := o.1 < 256 ∧ ∀ x ∈ o.2, Brief x

section
variable (S : Scheme Q R ℕ) (L : S.Last) (X : S.ClientSim) (E : S.Echo X) (H : ∀ q, R q)

/-- The scheme's functions under `H` leak values below 256 and give short strings, and `ok` holds of the keys that
KeyGen makes. -/
structure Tidy (ok : S.SK → Prop) : Prop where
  keyGen : ∀ s, Every H (S.keyGen s) fun o => o.1 < 256 ∧ ∀ k ∈ o.2, ok k.1 ∧ Brief k.2
  names : ∀ k, ok k → Brief (S.secret k) ∧ Brief (S.ref k)
  upkeep : ∀ k, ok k → Every H (S.upkeep k) Plain1
  blindEval : ∀ k t r, Every H (S.blindEval k t r) Plain1
  evaluate : ∀ k t x, Every H (S.evaluate k t x) Plain1
  verify : ∀ k t x y, Every H (S.verify k t x y) fun o =>
    o.1 < 256 ∧ (o.2 = true → t.length < 65535 ∧ x.length < 65535)
  validate : ∀ pk r, Every H (S.validate pk r) (·.1 < 256)
  blind : ∀ k t xs, Every H (S.blind k t xs) fun o => o.1 < 256 ∧ ∀ x ∈ o.2, Brief x.1
  finalize : ∀ st r, Every H (S.finalize st r) fun o =>
    o.1.1 < 256 ∧ ∀ l ∈ o.1.2, l.length ≤ 1000 ∧ ∀ x ∈ l, Brief x
  start : ∀ k t l, Every H (X.start k t l) fun o => o.1 < 256 ∧ ∀ x ∈ o.2, Brief x.1 ∧ l.length ≤ 1000
  finish : ∀ st r, Every H (X.finish st r) (·.1.1 < 256)
  reply : ∀ st, Every H (E.reply st) Brief
  again : ∀ pk t r y, Every H (E.again pk t r y) fun o => o.1 < 256 ∧ ∀ x ∈ o.2, x = y
  permit : ∀ r t n, Every H (L.permit r t n) fun o => o.1 < 256 ∧ (o.2 = true → t.length < 65535 ∧ n < 65535)
  verdict : ∀ r t n m b, Every H (L.verdict r t n m b) (· < 256)
  out : ∀ y ∈ S.out.support, Brief y

variable {S L X E H} {ok : S.SK → Prop} (h : Tidy S L X E H ok)
include h

theorem Tidy.request (sk pk t xs) : Every H (S.fresh.request sk pk t xs) fun o =>
    (o.1.length ≤ 2 ∧ ∀ n ∈ o.1, n < 256) ∧ ∀ x ∈ o.2, Brief x.1 := by
  refine (h.validate _ _).bind ?_
  rintro ⟨l, _ | ck⟩ a
  · exact .pure ⟨⟨by simp, by simpa⟩, nofun⟩
  · exact .map ((h.blind _ _ _).mono fun o b => ⟨⟨by simp, by simpa using ⟨a, b.1⟩⟩, b.2⟩)

theorem Tidy.session (sk pk i t xs shown) : Every H (S.fresh.session sk pk t xs) fun r =>
    Good (.session i t xs shown) (r.1, r.2.1, r.2.2.1, if shown then r.2.2.2 else none) := by
  refine (h.request sk pk t xs).bind ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩ ⟨a, c⟩
  · exact .pure (good_session ⟨a.1.trans (by norm_num), a.2⟩ brief_none brief_none (by simp))
  have c := brief_some (c _ rfl)
  refine (h.blindEval _ _ _).bind ?_
  rintro ⟨l₂, _ | resp⟩ ⟨d, e⟩
  · exact .pure (good_session (.snoc a (by simp) (by simpa)) c brief_none (by simp))
  refine (h.finalize _ _).bind ?_
  rintro ⟨⟨l₃, o⟩, _⟩ ⟨f, g⟩
  refine .pure (good_session (.snoc a (by simp) (by simpa using ⟨d, f⟩)) c e ?_)
  cases shown
  exacts [nofun, g]

theorem Tidy.servers (g : Srv) (s : S.fresh.Servers) (hs : ∀ k, some k ∈ s.keys → ok k.1) :
    Every H (S.fresh.servers g s) fun o => Good g o.1 ∧ ∀ k, some k ∈ o.2.keys → ok k.1 := by
  have on : ∀ {β} (i) (d : β) (c) (P : β → Prop), P d → (∀ sk pk, ok sk → Every H (c sk pk) P) →
      Every H (S.fresh.onKey s i d c) fun o => P o.1 ∧ o.2 = s := fun i _ _ _ a b => by
    unfold onKey; split
    · rename_i k e; exact .map ((b _ _ (hs k (List.mem_of_getElem? e))).mono fun _ x => ⟨x, rfl⟩)
    · exact .pure ⟨a, rfl⟩
  have fin : ∀ {g : Srv} {c : Comp Q R (g.Ans ℕ × S.fresh.Servers)},
      Every H c (fun o => Good g o.1 ∧ o.2 = s) →
      Every H c fun o => Good g o.1 ∧ ∀ k, some k ∈ o.2.keys → ok k.1 := fun x =>
    x.mono fun o y => ⟨y.1, y.2 ▸ hs⟩
  cases g <;> simp only [Scheme.servers]
  case key src =>
    have : Every H (S.fresh.newSeed src s) fun o => o.2.keys = s.keys := by
      rcases src with _ | ⟨j, l⟩
      · exact .map (.of_all fun _ => rfl)
      · simp only [newSeed]; split_ifs
        exacts [.pure rfl, Every.triv.bind fun _ _ => Every.triv.bind fun _ _ => .pure rfl]
    refine this.bind ?_
    rintro ⟨_ | seed, s'⟩ e
    · exact .pure ⟨good_key .nil nofun, by simpa [show s'.keys = _ from e] using hs⟩
    refine (h.keyGen seed).bind ?_
    rintro ⟨l, k⟩ ⟨a, b⟩
    refine .pure ⟨good_key (.one a) ?_, fun x hx => ?_⟩
    · rcases k with _ | k
      · nofun
      · rintro _ ⟨⟩; exact ⟨(b k rfl).2, (h.names _ (b k rfl).1).2⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact hs x (e ▸ hx)
      · exact (b x (List.mem_singleton.1 hx).symm).1
  case corrupt i =>
    exact fin (on _ _ _ (Good (.corrupt i)) (good_corrupt brief_none) fun sk _ a =>
      .pure (good_corrupt (brief_some (h.names _ a).1)))
  case upkeep i =>
    exact fin (on _ _ _ (Good (.upkeep i)) (good_upkeep .nil brief_none) fun sk _ a =>
      (h.upkeep sk a).bind fun o b => .pure (good_upkeep (.one b.1) b.2))
  case eval i t r =>
    exact fin (on _ _ _ (Good (.eval i t r)) (good_eval .nil brief_none) fun sk _ a =>
      (h.blindEval sk t r).bind fun o b => .pure (good_eval (.one b.1) b.2))
  case value i t r =>
    exact fin (on _ _ _ (Good (.value i t r)) (good_value .nil brief_none) fun sk _ a =>
      (h.evaluate sk t r).bind fun o b => .pure (good_value (.one b.1) b.2))
  case check i t x y =>
    exact fin (on _ _ _ (Good (.check i t x y)) (good_check .nil nofun) fun sk _ a =>
      (h.verify sk t x y).bind fun o b => .pure (good_check (.one b.1) b.2))
  case start i t xs =>
    refine (on _ _ _ (fun o => (o.1.length ≤ 2 ∧ ∀ n ∈ o.1, n < 256) ∧ ∀ x ∈ o.2, Brief x.1) (by simp)
      fun sk pk _ => h.request sk pk t xs).bind ?_
    rintro ⟨⟨l, o⟩, _⟩ ⟨⟨a, c⟩, rfl⟩
    refine .pure ⟨good_start ⟨a.1.trans (by norm_num), a.2⟩ ?_, hs⟩
    rcases o with _ | o
    exacts [nofun, brief_some (c o rfl)]
  case finish j r =>
    split
    · exact (h.finalize _ _).bind fun o b => .pure ⟨good_finish (.one b.1), hs⟩
    · exact .pure ⟨good_finish .nil, hs⟩
  case session i t xs shown =>
    exact fin (on _ _ _ (Good (.session i t xs shown)) (good_session .nil brief_none brief_none nofun) fun sk pk _ =>
      (h.session sk pk i t xs shown).bind fun _ b => .pure b)

end

/-! ### The forger -/
section
variable {τ : Type} (g : ∀ q : Srv, τ → PMF (q.Ans ℕ × τ)) (I : τ → Prop) (H : Bytes → Block)

/-- Against `g`, the result has the property and `I` is kept. -/
def Keep (c : timed.Adv Srv (Srv.Ans ℕ) α) (P : α → Prop) : Prop :=
  ∀ t, I t → ∀ o ∈ ((fix H c).run g t).support, P o.1 ∧ I o.2

variable {g I H} {c : timed.Adv Srv (Srv.Ans ℕ) α} {P : α → Prop} {P' : β → Prop}
theorem Keep.pure {a : α} (h : P a) : Keep g I H (Pure.pure a) P := fun _ ht _ e =>
  (PMF.mem_support_pure_iff _ _).1 e ▸ ⟨h, ht⟩
theorem Keep.bind {k : α → timed.Adv Srv (Srv.Ans ℕ) β} (h : Keep g I H c P)
    (hk : ∀ a, P a → Keep g I H (k a) P') : Keep g I H (c >>= k) P' := fun t ht b e => by
  rw [fix_bind, run_bind, PMF.mem_support_bind_iff] at e
  obtain ⟨a, ha, e⟩ := e; exact hk _ (h t ht a ha).1 _ (h t ht a ha).2 b e
theorem Keep.hon {d : Comp Bytes (fun _ => Block) α} (h : Every H d P) : Keep g I H (alone (hon d)) P :=
  fun t ht o e => by
    rw [Eqv.coin_iff.1 (fix_hon d)] at e
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 e; exact ⟨h a ha, ht⟩
theorem Keep.call (hg : ∀ q t, I t → ∀ o ∈ (g q t).support, Good q o.1 ∧ I o.2) (q : Srv) :
    Keep g I H (call q) (Good q) := fun t ht o e => by
  rw [fix_call, run_ask] at e; exact hg q t ht o e

variable {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim} {E : S.Echo X}
  {ok : S.SK → Prop} (h : Tidy S L X E H ok)

/-- The stored responses and function values are short. -/
def Neat (s : S.Forging X) : Prop := (∀ r ∈ s.replies, Brief r.2) ∧ ∀ p y, s.fn.table.get p = some y → Brief y

include h
theorem Tidy.rand (p) {f : Fn} (hf : ∀ p y, f.table.get p = some y → Brief y) :
    ∀ o ∈ (S.rand p f).support, Brief o.1 ∧ ∀ p y, o.2.table.get p = some y → Brief y := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  rcases mem_support_ro _ hx with ⟨a, e⟩ | ⟨-, a, e⟩
  · exact ⟨hf _ _ a, by rw [e]; exact hf⟩
  · refine ⟨h.out _ a, fun p' y => ?_⟩
    dsimp only; rw [e]
    by_cases c : p' = p
    · subst c; rw [Log.get_cons_self]; rintro ⟨⟩; exact h.out _ a
    · rw [Log.get_cons_ne c]; exact hf _ _

theorem Tidy.rands (i t xs) {f : Fn} (hf : ∀ p y, f.table.get p = some y → Brief y) :
    ∀ o ∈ (S.rands i t xs f).support, (o.1.length = xs.length ∧ ∀ y ∈ o.1, Brief y) ∧
      ∀ p y, o.2.table.get p = some y → Brief y := by
  induction xs generalizing f with
  | nil => intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨by simp, hf⟩
  | cons x xs ih =>
    intro o ho
    obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    have a' := h.rand _ hf a ha
    have b' := ih a'.2 b hb
    exact ⟨⟨by simp [b'.1.1], List.forall_mem_cons.2 ⟨a'.1, b'.1.2⟩⟩, b'.2⟩

theorem Tidy.forgeRequest (i t lens k) {s : S.Forging X} (hs : Neat s) :
    Every H (S.forgeRequest X E i t lens k s) fun o => (o.1.1.length ≤ 2 ∧ ∀ n ∈ o.1.1, n < 256) ∧
      Neat o.2 ∧ ∀ x ∈ o.1.2, Brief x.1 ∧ Brief x.2.2 ∧ lens.length ≤ 1000 := by
  refine (h.validate _ _).bind ?_
  rintro ⟨l, _ | ck⟩ a
  · exact .pure ⟨⟨by simp, by simpa⟩, hs, nofun⟩
  refine (h.start _ _ _).bind ?_
  rintro ⟨l', _ | ⟨req, st⟩⟩ ⟨b, c⟩
  · exact .pure ⟨⟨by simp, by simpa using ⟨a, b⟩⟩, hs, nofun⟩
  refine (h.reply _).bind fun r d => .pure ⟨⟨by simp, by simpa using ⟨a, b⟩⟩,
    ⟨List.forall_mem_cons.2 ⟨d, hs.1⟩, hs.2⟩, ?_⟩
  rintro _ ⟨⟩; exact ⟨(c _ rfl).1, d, (c _ rfl).2⟩

variable (hg : ∀ q t, I t → ∀ o ∈ (g q t).support, Good q o.1 ∧ I o.2) {made : List (Named ℕ)}
  (hm : ∀ k ∈ made, Good (.key none) k.1)
include hg

theorem Tidy.forgeHash (b) {s : S.Forging X} (hs : Neat s) :
    Keep g I H (S.forgeHash L X made b s) fun o => Neat o.2 := by
  unfold Scheme.forgeHash
  refine (Keep.hon .triv).bind fun r _ => ?_
  rcases L.parse b with _ | ⟨nm, t, x⟩
  · exact .pure hs
  dsimp only
  rcases (made.map Prod.snd).idxOf? (some nm) with _ | i
  · exact .pure hs
  refine (Keep.call hg _).bind ?_
  rintro ⟨l, _ | _⟩ -
  · exact .pure hs
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  split_ifs
  · refine (Keep.hon (P := fun o => ∀ p y, o.2.table.get p = some y → Brief y) ?_).bind ?_
    · unfold limited; split_ifs
      · exact .map (.coin fun o ho => (h.rand _ hs.2 o ho).2)
      · exact .map (.coin fun o ho => (h.rand _ (f := { s.fn with used := (i, t, x) :: s.fn.used }) hs.2 o ho).2)
      · exact .pure hs.2
    · rintro ⟨_ | y, f⟩ a
      exacts [.pure hs, .pure ⟨hs.1, a⟩]
  · exact .pure hs

include hm
theorem Tidy.forgeCall (q) {s : S.Forging X} (hs : Neat s) :
    Keep g I H (S.forgeCall L X E made q s) fun o => Good q o.1 ∧ Neat o.2 := by
  have on : ∀ {β} (s : S.Forging X) (i) (d : β) (c) (P : β × S.Forging X → Prop), P (d, s) →
      (∀ k, Keep g I H (c k) P) → Keep g I H (S.onLive X s i d c) P := fun s i _ _ _ a b => by
    unfold onLive; cases s.live.getD i none; exacts [.pure a, b _]
  cases q <;> simp only [Scheme.forgeCall]
  case key src =>
    refine .pure ⟨?_, hs⟩
    split_ifs
    · exact good_key .nil nofun
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases e : made[s.live.length]? with _ | k
      · exact good_key .nil nofun
      · have := hm k (List.mem_of_getElem? e)
        exact ⟨this.1, this.2.1, nofun⟩
  case corrupt i =>
    exact on _ _ _ _ _ ⟨good_corrupt brief_none, hs⟩ fun _ => (Keep.call hg _).bind fun _ a => .pure ⟨a, hs⟩
  case upkeep i =>
    exact on _ _ _ _ _ ⟨good_upkeep .nil brief_none, hs⟩ fun _ =>
      (Keep.call hg _).bind fun _ a => .pure ⟨a, hs⟩
  case eval i t r =>
    refine on _ _ _ _ _ ⟨good_eval .nil brief_none, hs⟩ fun k => ?_
    split
    · rename_i resp e
      exact (Keep.hon (h.again _ _ _ _)).bind fun o a => .pure ⟨good_eval (.one a.1) fun x hx =>
        a.2 x hx ▸ hs.1 _ (pair_mem_of_lookup e), hs⟩
    · exact (Keep.call hg _).bind fun _ a => .pure ⟨a, hs⟩
  case value i t x =>
    refine on _ _ _ _ _ ⟨good_value .nil brief_none, hs⟩ fun k => .hon ((h.permit _ _ _).bind ?_)
    rintro ⟨l, _ | _⟩ a
    · exact .pure ⟨good_value (.one a.1) brief_none, hs⟩
    · exact .map (.coin fun o ho => have := h.rand _ hs.2 o ho
        ⟨good_value (.one a.1) (brief_some this.1), hs.1, this.2⟩)
  case check i t x y =>
    refine (Keep.hon (.coin (h.rand _ hs.2))).bind fun o a => ?_
    refine on _ _ _ _ _ ⟨good_check .nil nofun, hs.1, a.2⟩ fun k => .hon ((h.permit _ _ _).bind ?_)
    rintro ⟨l, v⟩ b
    exact (h.verdict _ _ _ _ _).bind fun l' c => .pure ⟨good_check (.one c)
      fun e => b.2 (Bool.and_eq_true_iff.1 e).1, hs.1, a.2⟩
  case start i t xs =>
    refine (on _ _ _ _ (fun o => (o.1.1.length ≤ 2 ∧ ∀ n ∈ o.1.1, n < 256) ∧ Neat o.2 ∧
      ∀ x ∈ o.1.2, Brief x.1 ∧ Brief x.2.2 ∧ (xs.map List.length).length ≤ 1000) ⟨by simp, hs, nofun⟩
      fun k => .hon (h.forgeRequest _ _ _ _ hs)).bind ?_
    rintro ⟨⟨l, o⟩, s'⟩ ⟨a, b, c⟩
    refine .pure ⟨good_start ⟨a.1.trans (by norm_num), a.2⟩ ?_, b⟩
    rcases o with _ | o
    exacts [nofun, brief_some (c o rfl).1]
  case finish j r =>
    split
    · exact (Keep.hon (h.finish _ _)).bind fun o a => .pure ⟨good_finish (.one a), hs⟩
    · exact .pure ⟨good_finish .nil, hs⟩
  case session i t xs shown =>
    refine on _ _ _ _ _ ⟨good_session .nil brief_none brief_none nofun, hs⟩ fun k =>
      .hon ((h.forgeRequest _ _ _ _ hs).bind ?_)
    rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s'⟩ ⟨a, b, c⟩
    · exact .pure ⟨good_session ⟨a.1.trans (by norm_num), a.2⟩ brief_none brief_none nofun, b⟩
    obtain ⟨c1, c2, c3⟩ := c _ rfl
    refine (h.again _ _ _ _).bind ?_
    rintro ⟨l₂, _ | r⟩ ⟨d, e⟩
    · exact .pure ⟨good_session (.snoc a (by simp) (by simpa)) (brief_some c1) brief_none nofun, b⟩
    obtain rfl := e _ rfl
    refine (h.finish _ _).bind ?_
    rintro ⟨⟨l₃, o⟩, _⟩ f
    have lk : Leaks (l ++ [l₂, l₃]) := .snoc a (by simp) (by simpa using ⟨d, f⟩)
    dsimp only; split_ifs
    · exact .pure ⟨good_session lk (brief_some c1) (brief_some c2) nofun, b⟩
    · refine .map (.coin fun o ho => ?_)
      have := h.rands _ _ _ b.2 o ho
      refine ⟨good_session lk (brief_some c1) (brief_some c2) ?_, b.1, this.2⟩
      rintro _ ⟨⟩; exact ⟨by rw [this.1.1]; simpa using c3, this.1.2⟩

omit h hg hm in
theorem good_idle (q : Srv) : Good q q.idle := by
  cases q
  exacts [good_key .nil nofun, good_corrupt brief_none, good_upkeep .nil brief_none,
    good_eval .nil brief_none, good_value .nil brief_none, good_check .nil nofun,
    good_session .nil brief_none brief_none nofun, good_start .nil brief_none, good_finish .nil]

theorem Tidy.forgeStep (q) {s : S.Forging X} (hs : Neat s) :
    Keep g I H (S.forgeStep L X E made (.inr q) s) fun o => Good q o.1 ∧ Neat o.2 := by
  simp only [Scheme.forgeStep]; split_ifs
  · exact .pure ⟨good_idle q, hs⟩
  · exact (h.forgeCall hg hm q hs).bind fun _ a => .pure a

omit hm in
theorem Tidy.forgeStr (b) {s : S.Forging X} (hs : Neat s) :
    Keep g I H (S.forgeStep L X E made (.inl (.inr b)) s) fun o => Neat o.2 := by
  simp only [Scheme.forgeStep]; split_ifs
  · exact (Keep.hon .triv).bind fun _ _ => .pure hs
  · exact h.forgeHash hg b hs
end

end Sylvanite.Impl
