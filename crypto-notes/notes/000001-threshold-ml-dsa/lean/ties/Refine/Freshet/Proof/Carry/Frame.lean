import Refine.Freshet.Proof.Carry.Frame.Keep
/-! # The relation after a call -/
noncomputable section
namespace Refine.Freshet.Whole.Frame
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {g : Group} {grp : prepare.shape.Group}
  {s s' : State Y} {t t' : Kept Y} {m m' m'' : Dealing.State Y.G} {R R' : Fresh Y} {p p' : Proc} {r : Told}

/-- Each lasting fact on l stays if the values that it reads stay. The old states are s, t, m. -/
structure Keeps (T : Y.Table) (a : Rho × Mat) (g : Group) (κ : Fin Y.U) (l : Party Y) (s s' : State Y) (t t' : Kept Y) (m m' : Dealing.State Y.G) : Prop where
  (named : (t'.notes κ l).sid = (t.notes κ l).sid → (t'.notes κ l).seeds = (t.notes κ l).seeds → NamedAt κ s' t' l)
  (links : (t'.notes κ l).sid = (t.notes κ l).sid → (t'.notes κ l).links = (t.notes κ l).links → t'.out κ l = t.out κ l → LinksAt T a κ t' m' l)
  (out : t'.out κ l = t.out κ l → OutAt T a κ t' l)
  (passes : (t'.notes κ l).links = (t.notes κ l).links → s'.streams κ l = s.streams κ l → PassesAt T a g κ s' t' l)
  (echoed : (t'.notes κ l).echoed = (t.notes κ l).echoed → (t.notes κ l).hashed ⊆ (t'.notes κ l).hashed →
    (t'.notes κ l).deal = (t.notes κ l).deal → (t'.notes κ l).plan = (t.notes κ l).plan → EchoedAt κ t' m' l)
  (decided : (t'.notes κ l).sid = (t.notes κ l).sid → ((t'.notes κ l).got = (t.notes κ l).got ∨ (m.proc κ l).deal = none ∧ (m.proc κ l).plan = none) →
    (t.notes κ l).hashed ⊆ (t'.notes κ l).hashed →
    (∀ e ∈ (t'.notes κ l).hashed, e.1 = "freshet/deal" ∨ e.1 = "freshet/plan" → e ∈ (t.notes κ l).hashed) →
    (t'.notes κ l).deal = (t.notes κ l).deal → (t'.notes κ l).plan = (t.notes κ l).plan →
    (m'.proc κ l).deal = (m.proc κ l).deal → (m'.proc κ l).plan = (m.proc κ l).plan → DecidedAt T a g κ t' m' l)
  (columns : (t'.notes κ l).columns = (t.notes κ l).columns → s'.pads κ l = s.pads κ l → t'.pads κ l = t.pads κ l → t'.parts κ l = t.parts κ l →
    ((m'.proc κ l).got = (m.proc κ l).got ∨ (m.proc κ l).deal = none) → (∀ j, (m'.proc κ j).inbox l = (m.proc κ j).inbox l) → ColumnsAt T κ s' t' m' l)
  (finals : (m'.proc κ l).v3 = (m.proc κ l).v3 → ((m'.proc κ l).keys = (m.proc κ l).keys ∨ (m.proc κ l).table = none) → FinalsAt a κ s' m' l)
  (voteless : (m'.proc κ l).table = (m.proc κ l).table → (m'.proc κ l).v1 = (m.proc κ l).v1 → (m'.proc κ l).v3 = (m.proc κ l).v3 →
    t'.sent κ l = t.sent κ l → UnvotedAt κ t' m' l)
  (votes : (m'.proc κ l).v1 = (m.proc κ l).v1 → t'.sent κ l = t.sent κ l → NoNew κ l s s' → VotesAt κ s' t' m' l)
/-- The same, with the vouches. -/
structure Stands (T : Y.Table) (a : Rho × Mat) (g : Group) (κ : Fin Y.U) (l : Party Y) (s s' : State Y) (t t' : Kept Y) (m m' : Dealing.State Y.G) : Prop
    extends Keeps T a g κ l s s' t t' m m' where
  /-- The vouches, if none is added and keys and table of l stay. -/
  (vouched : s'.vouched = s.vouched → t'.vouched = t.vouched → t'.keys κ l = t.keys κ l → (m'.proc κ l).table = (m.proc κ l).table →
    Vouches a s' t' m')
  /-- A vouch of another process. -/
  (other : ∀ e ∈ t.vouched, (e.1, e.2.1) ≠ (κ, l) → VouchedAt a t' m' e)
/-- The same after a call that is no vote. -/
structure Stays (T : Y.Table) (a : Rho × Mat) (g : Group) (κ : Fin Y.U) (l : Party Y) (s s' : State Y) (t t' : Kept Y) (m m' : Dealing.State Y.G) : Prop
    extends Stands T a g κ l s s' t t' m m' where
  (news : NoNew κ l s s')
theorem Stays.unvoted (h : Stays T a g κ l s s' t t' m m') (e1 : (m'.proc κ l).table = (m.proc κ l).table) (e2 : (m'.proc κ l).v1 = (m.proc κ l).v1)
    (e3 : (m'.proc κ l).v3 = (m.proc κ l).v3) (e4 : t'.sent κ l = t.sent κ l) : UnvotedAt κ t' m' l ∧ VotesAt κ s' t' m' l :=
  ⟨h.voteless e1 e2 e3 e4, h.votes e2 e4 h.news⟩
theorem decided_keep {n n' : Notes Y} {d π} (h : Decided T a g κ n d π) (sid : n'.sid = n.sid) (got : n'.got = n.got ∨ d = none ∧ π = none)
    (more : n.hashed ⊆ n'.hashed) (old : ∀ e ∈ n'.hashed, e.1 = "freshet/deal" ∨ e.1 = "freshet/plan" → e ∈ n.hashed)
    (deal : n'.deal = n.deal) (plan : n'.plan = n.plan) : Decided T a g κ n' d π := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨u, h1, h2, h3, req, hd, y, h4, h5, h6, h7, h8, h9, h10⟩ := h.1 x (old _ hx (.inl rfl))
    replace got := got.resolve_right fun c => by rw [c.1] at h2; cases h2
    rw [deal, sid, got]
    refine ⟨u, h1, h2, h3, req, hd, y, h4, h5, h6, h7, h8, h9, fun i hi => ?_⟩
    obtain ⟨front, e1, e2⟩ := h10 i hi
    exact ⟨front, by rw [sid]; exact fun _ e => more (e1 e), by rwa [sid, got]⟩
  · obtain ⟨u, h1, h2, h3, x', req, S, y, h4, h5⟩ := h.2 x (old _ hx (.inr rfl))
    rw [deal, plan]
    exact ⟨u, h1, h2, h3, x', req, S, y, more h4, h5⟩
theorem keeps_of (h : Lasting T a g κ s t m l) (names : ∀ x, s.hall.names κ = some x → s'.hall.names κ = some x) (dealt : m.dealt κ l → m'.dealt κ l)
    (deal : ∀ d, (m.proc κ l).deal = some d → (m'.proc κ l).deal = some d) (plan : ∀ π, (m.proc κ l).plan = some π → (m'.proc κ l).plan = some π)
    (holds : ∀ d, m.HoldsDeal κ l d → m'.HoldsDeal κ l d) (links : ∀ j e, (t.notes κ l).links j = some e → (t'.notes κ l).links j = some e)
    (finals : s.finals ⊆ s'.finals) (more : s.votes ⊆ s'.votes) : Keeps T a g κ l s s' t t' m m' where
  named e1 e2 := by rw [NamedAt, e1, e2]; exact fun c => ⟨names _ (h.named c).1, (h.named c).2⟩
  links e1 e2 e3 := by
    rw [LinksAt, e1, e2, e3]; exact fun j e he => let ⟨h1, h2, h3⟩ := h.links j e he; ⟨h1, dealt h2, h3⟩
  out e := by rw [OutAt, e]; exact h.out
  passes e1 e2 := by rw [PassesAt, e1, e2]; exact h.passes
  echoed e1 e2 e3 e4 := by
    rw [EchoedAt, e1, e3, e4]
    intro d hd
    obtain ⟨e, h1, h2, h3⟩ := h.echoed d hd
    refine ⟨e, e2 h1, h2, h3.imp (fun ⟨u, v, w⟩ => ⟨u, ?_, w⟩) fun ⟨u, v, w⟩ => ⟨u, ?_, w⟩⟩ <;> obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 w
    · rw [hy] at v ⊢; exact deal _ v
    · rw [hy] at v ⊢; exact plan _ v
  decided e1 e2 e3 e4 e5 e6 e7 e8 := by rw [DecidedAt, e7, e8]; exact decided_keep h.decided e1 e2 e3 e4 e5 e6
  columns e1 e2 e3 e4 e5 e6 := by
    rw [ColumnsAt, e1, e2, e3, e4]
    intro j hj c
    obtain ⟨d, e, y, h1, h2, h3, h4⟩ := h.columns j hj c
    replace e5 := e5.resolve_right fun c => by have := h1.1; rw [c] at this; cases this
    have pt : (m'.proc κ l).pt = (m.proc κ l).pt := by funext b v k; rw [Dealing.Process.pt, Dealing.Process.pt, e5]
    have col : (m'.proc κ l).column = (m.proc κ l).column := by funext b v k x; rw [Dealing.Process.column, Dealing.Process.column, pt]
    refine ⟨d, e, y, holds d h1, h2, links _ _ h3, ?_⟩
    rw [pt, col, e6]; exact h4
  finals e1 e2 := by
    rw [FinalsAt, e1]
    intro v M u h1 h2
    rcases e2 with e2 | e2
    · exact finals (h.finals v M u h1 (e2 ▸ h2))
    · rw [(h.unvoted.1 e2).2.1] at h1; cases h1
  voteless e1 e2 e3 e4 := by rw [UnvotedAt, e1, e2, e3, e4]; exact h.unvoted.1
  votes e1 e2 e3 := by
    rw [VotesAt, e1, e2]
    exact ⟨fun b M c => h.unvoted.2.1 b M (e3.1 b M c), fun b u c => h.unvoted.2.2.1 b u (e3.2 b u c),
      fun v M d c e => more (h.unvoted.2.2.2 v M d c e)⟩
variable (κ l) in
/-- The three states change at most at party l of session κ. -/
structure Moved (s s' : State Y) (t t' : Kept Y) (m m' : Dealing.State Y.G) : Prop where
  (kept : KeptAt κ l t t') (model : ModelAt κ l m m') (names : ∀ κ' x, s.hall.names κ' = some x → s'.hall.names κ' = some x)
  (links : ∀ j e, (t.notes κ l).links j = some e → (t'.notes κ l).links j = some e) (finals : s.finals ⊆ s'.finals)
  (away : ∀ κ' j, (κ', j) ≠ (κ, l) → t'.notes κ' j = t.notes κ' j ∧ s'.streams κ' j = s.streams κ' j ∧ s'.pads κ' j = s.pads κ' j ∧
    s'.hall.proc κ' j = s.hall.proc κ' j ∧ t'.hall.proc κ' j = t.hall.proc κ' j)
  (votes : s.votes ⊆ s'.votes ∧ ∀ κ' j, (κ', j) ≠ (κ, l) → NoNew κ' j s s')
  (joined : (t.notes κ l).seeds ≠ [] → (t'.notes κ l).sid = (t.notes κ l).sid ∧ (t'.notes κ l).seeds = (t.notes κ l).seeds)
  (single : s.hall.Named → s'.hall.Named)
namespace Moved
variable (f : Moved κ l s s' t t' m m')
include f
theorem linked (κ' i j e) (he : (t.notes κ' i).links j = some e) : (t'.notes κ' i).links j = some e := by
  by_cases c : (κ', i) = (κ, l)
  · cases c; exact f.links j e he
  · rwa [(f.away κ' i c).1]
theorem lasting {κ' j} (c : (κ', j) ≠ (κ, l)) (h : Lasting T a g κ' s t m j) : Lasting T a g κ' s' t' m' j := by
  obtain ⟨n, h1, h2, -⟩ := f.away κ' j c
  obtain ⟨k1, -, k2, k3, -, -, k4⟩ := f.kept.away κ' j c
  obtain ⟨m1, m2, m3⟩ := f.model.away κ' j c
  have K : Keeps T a g κ' j s s' t t' m m' := keeps_of h (f.names κ') (by rw [m1]; exact id) (f.model.decided κ' j).1 (f.model.decided κ' j).2.1
    (fun _ => f.model.holdsDeal) (f.linked κ' j) f.finals f.votes.1
  exact ⟨K.named (by rw [n]) (by rw [n]), K.links (by rw [n]) (by rw [n]) k1, K.out k1, K.passes (by rw [n]) h1,
    K.echoed (by rw [n]) (by rw [n]) (by rw [n]) (by rw [n]),
    K.decided (by rw [n]) (.inl (by rw [n])) (by rw [n]) (by rw [n]; exact fun _ e _ => e) (by rw [n]) (by rw [n]) (by rw [m2]) (by rw [m2]),
    K.columns (by rw [n]) h2 k2 k3 (.inl (by rw [m2])) m3, K.finals (by rw [m2]) (.inl (by rw [m2])),
    K.voteless (by rw [m2]) (by rw [m2]) (by rw [m2]) k4, K.votes (by rw [m2]) k4 (f.votes.2 κ' j c)⟩
theorem lifts {κ' j z x} (c : (κ', j) ≠ (κ, l)) (h : Lifts T a g κ' j t m z x) : Lifts T a g κ' j t' m' z x := by
  obtain ⟨-, k1, -, -, k2, k3, k4⟩ := f.kept.away κ' j c
  refine lifts_keep h (f.away κ' j c).1 (fun i => f.linked κ' i j) ⟨k1, k2, k3, k4⟩ f.kept.vouched (fun i => ?_) (f.model.away κ' j c).1
    (f.model.away κ' j c).2.1 (fun _ => f.model.holdsDeal) fun _ => f.model.holdsPlan
  by_cases e : (κ', i) = (κ, l)
  · cases e; exact f.kept.out
  · rw [(f.kept.away κ' i e).1]; exact id
theorem signed {i b} (h : SignedAt T g t m i b) : SignedAt T g t' m' i b :=
  h.imp (fun ⟨κ', c, e⟩ => by
    by_cases d : (κ', i) = (κ, l)
    · cases d
      obtain ⟨e1, e2⟩ := f.joined c
      exact ⟨κ, e2 ▸ c, by rw [e, Notes.keys, Notes.keys, e1, e2]⟩
    · exact ⟨κ', by rw [(f.away κ' i d).1]; exact ⟨c, e⟩⟩) (.imp (fun ⟨e, he, r⟩ => ⟨e, f.kept.vouched he, r⟩) fun ⟨κ', v, M, d, c, e, he, h1, h2, h3, r⟩ =>
    ⟨κ', v, M, d, c, e, f.kept.vouched he, h1, h2, (f.model.decided κ' i).2.2 v _ h3, r⟩)
theorem vouch {e} (h : VouchedAt a t m e) (keys : t'.keys e.1 e.2.1 = t.keys e.1 e.2.1)
    (table : (m'.proc e.1 e.2.1).table = (m.proc e.1 e.2.1).table) : VouchedAt a t' m' e := by
  obtain ⟨h1, ⟨tab, h2, h3⟩, h4⟩ := h
  rw [VouchedAt, keys, table]
  exact ⟨h1, ⟨tab, h2, fun c => f.model.vouched (h3 c)⟩, h4⟩
theorem stays (h : Rel T a k s t m) (hg : s.group = some grp) : Stands T a (groupOf Y a grp) κ l s s' t t' m m' := by
  have other : ∀ e ∈ t.vouched, (e.1, e.2.1) ≠ (κ, l) → VouchedAt a t' m' e := fun e he c =>
    f.vouch (h.vouched.2.2 e he) (f.kept.away _ _ c).2.2.2.2.1 (by rw [(f.model.away _ _ c).2.1])
  refine ⟨keeps_of ((facts h hg κ).each l) (f.names κ) f.model.dealt f.model.deal f.model.plan (fun _ => f.model.holdsDeal) f.links f.finals f.votes.1,
    fun e1 e2 e3 e4 => ?_, other⟩
  rw [Vouches, e1, e2]
  refine ⟨h.vouched.1, h.vouched.2.1, fun e he => ?_⟩
  by_cases c : (e.1, e.2.1) = (κ, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
    exact f.vouch (h.vouched.2.2 e he) e3 e4
  · exact other e he c
/-- The relation, from the facts on l, the waiting processes, the signed strings and the vouches. -/
theorem rel (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (group : s'.group = s.group) (whole : ¬ s'.broke)
    (notes : s'.notes = t'.notes) (names : s'.hall.names = t'.hall.names) (pool : s'.hall.pool.map (fun e => (e.1, e.2.read)) = t'.hall.pool)
    (waiting : ∀ e ∈ s'.hall.pool, e.2.Good (groupOf Y a grp) ∧ (e.2.read = .gone ∨ ∃ x, e.2.read = .greeted x ∧ x.me = e.1 + 1))
    (good : (s'.hall.proc κ l).Good (groupOf Y a grp)) (own : Lifts T a (groupOf Y a grp) κ l t' m' (t'.hall.proc κ l) (s'.hall.proc κ l).read)
    (apart : Apart (t'.notes κ)) (lasting : Lasting T a (groupOf Y a grp) κ s' t' m' l)
    (signed : ∀ i b, (i, b) ∈ t'.signed → (i, b) ∈ t.signed ∨ (Reserved i b → SignedAt T (groupOf Y a grp) t' m' i b))
    (vouched : Vouches a s' t' m') (fair : ¬ s'.fooled ∧ ¬ s'.misled) : Rel T a k s' t' m' := by
  refine ⟨h.ok, f.kept.running, whole, notes, names, pool, by rw [group, f.kept.members, h.members], fun c => ?_, fun grp' hg' => ?_,
    fun κ' i hi => ?_, vouched, fair.1, fair.2, f.single h.single⟩
  · rw [group, hg] at c; cases c
  · rw [group, hg] at hg'; cases hg'
    obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := h.group grp hg
    refine ⟨h1, h2, h3, h4, h5, waiting, fun κ' j => ?_, fun κ' => ⟨?_, fun j => ?_⟩,
      fun i b hb hr => (signed i b hb).elim (fun c => f.signed (h9 i b c hr)) (· hr)⟩
    · by_cases c : (κ', j) = (κ, l)
      · cases c; exact ⟨good, fun _ => own⟩
      · rw [(f.away κ' j c).2.2.2.1, (f.away κ' j c).2.2.2.2]
        exact ⟨(h7 κ' j).1, fun hj => f.lifts c ((h7 κ' j).2 hj)⟩
    · by_cases c : κ' = κ
      · exact c ▸ apart
      · rw [show t'.notes κ' = t.notes κ' from funext fun j => (f.away κ' j fun e => c (Prod.mk.inj e).1).1]; exact (h8 κ').apart
    · by_cases c : (κ', j) = (κ, l)
      · cases c; exact lasting
      · exact f.lasting c ((h8 κ').each j)
  · have c : (κ', i) ≠ (κ, l) := fun e => hl ((Prod.mk.inj e).2 ▸ hi)
    rw [(f.away κ' i c).1, (f.kept.away κ' i c).1]; exact h.corrupt κ' i hi
end Moved
theorem after_links {n : Notes Y} {x x' got y} (h : ∀ z, x = .joined z → ∀ j, n.links j = none) (j e) (he : n.links j = some e) :
    (n.after g l R got x c x' y).links j = some e := by
  unfold Notes.after
  split <;> try exact he
  · rw [h _ rfl] at he; cases he
  · split <;> try exact he
    split <;> exact he
theorem after_joined {n : Notes Y} {x x' got y} (h : ∀ z, x ≠ .greeted z) :
    (n.after g l R got x c x' y).sid = n.sid ∧ (n.after g l R got x c x' y).seeds = n.seeds := by
  unfold Notes.after
  split <;> try exact ⟨rfl, rfl⟩
  · exact absurd rfl (h _)
  · split <;> try exact ⟨rfl, rfl⟩
    split <;> exact ⟨rfl, rfl⟩
theorem mem_relayed {x v i b} (h : (i, b) ∈ (relayed g κ l R t x c v).signed) : (i, b) ∈ t.signed ∨ i = l ∧ b ∈ signedOf v.2.1 := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    cases e; exact .inr ⟨rfl, Option.mem_toList.1 hy⟩
  · exact .inl h
section Step
variable (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hc : Later c) {v : Served Y}
include h hg hl hc
theorem moved_after (kept : KeptAt κ l t v.2.2.2.2) (model : ModelAt κ l m m') : let g := groupOf Y a grp
    Moved κ l s (closed g T a s κ l c R (s.hall.proc κ l) p' r).2 t (relayed g κ l R' t (t.hall.proc κ l) c v) m m' := by
  intro g
  obtain ⟨-, h1, -, -, h2, h3⟩ := closed_same (g := g) (T := T) (a := a) (s := s) (κ := κ) (l := l) (c := c) (R := R) (p := s.hall.proc κ l)
    (p' := p') (r := r)
  refine ⟨{ kept with }, model, fun κ' x => ?_, ?_, h2, fun κ' j e => ⟨update_away _ _ e, (h3 κ' j e).1, (h3 κ' j e).2, ?_, ?_⟩, closed_votes,
    fun _ => ?_, ?_⟩
  · rw [h1, leave_later hc]; exact id
  · rw [relayed_notes]
    refine after_links fun z e j => ?_
    have L := lifts h hg κ hl
    rw [e] at L
    cases hx : (s.hall.proc κ l).read <;> rw [hx] at L <;> try exact L.elim
    exact Option.eq_none_iff_forall_ne_some.2 fun y hy => L.2.2.2.1 ((facts h hg κ).links l j y hy).2.1
  · rw [h1, leave_later hc]; exact update_away _ _ e
  · simp only [relayed, leave_later hc]; exact update_away _ _ e
  · rw [relayed_notes]
    refine after_joined fun z e => ?_
    have L := lifts h hg κ hl
    rw [e] at L
    cases hx : (s.hall.proc κ l).read <;> rw [hx] at L <;> exact L.elim
  · rw [h1, leave_later hc]; exact id
theorem stands_after (kept : KeptAt κ l t v.2.2.2.2) (model : ModelAt κ l m m') : let g := groupOf Y a grp
    Stands T a g κ l s (closed g T a s κ l c R (s.hall.proc κ l) p' r).2 t (relayed g κ l R' t (t.hall.proc κ l) c v) m m' :=
  (moved_after h hg hl hc kept model).stays h hg
/-- **The relation after a call.** What is left to show concerns party l alone. -/
theorem rel_moved : let g := groupOf Y a grp; let p := s.hall.proc κ l
    let s' := (closed g T a s κ l c R p p' r).2; let t' := relayed g κ l R' t (t.hall.proc κ l) c v
    p'.Good g → s'.sound → KeptAt κ l t v.2.2.2.2 → ModelAt κ l m m' → t'.notes κ l = noted g T a s κ l c R p.read p'.read r →
    Lifts T a g κ l t' m' v.1 p'.read → Lasting T a g κ s' t' m' l → (∀ b ∈ signedOf v.2.1, Reserved l b → SignedAt T g t' m' l b) →
    Vouches a s' t' m' → ¬ s'.fooled ∧ ¬ s'.misled → Rel T a k s' t' m' := by
  intro g p s' t' good sound kept model note own lasting signed vouched fair
  obtain ⟨h1, h2, h3, h4, -⟩ := closed_same (g := g) (T := T) (a := a) (s := s) (κ := κ) (l := l) (c := c) (R := R) (p := p) (p' := p') (r := r)
  rw [leave_later hc] at h2
  have h5 : t'.hall = t.hall.put κ l v.1 := leave_later hc ..
  have h6 : t'.notes = update t.notes κ (update (t.notes κ) l (noted g T a s κ l c R p.read p'.read r)) := by
    rw [← note, relayed_notes]; rfl
  refine (moved_after h hg hl hc kept model).rel h hg hl h1 (h3 ▸ h.whole) (by rw [h4, h6, h.notes]) (by rw [h2, h5]; exact h.names)
    (by rw [h2, h5]; exact h.pool) (by rw [h2]; exact (h.group grp hg).2.2.2.2.2.1) ?_ ?_ ?_ lasting
    (fun i b hb => (mem_relayed hb).imp id fun ⟨e, hs⟩ => by rw [e]; exact signed b hs) vouched fair
  · rwa [h2, hall_put]
  · rwa [h2, h5, hall_put, hall_put]
  · rw [h6, update_self, ← h.notes]; exact (closed_sound sound).2.2.1
/-- **A call that changes the process alone**: the notes, the records and the model stay, and nothing is signed anew. It covers each refusal. -/
theorem rel_again : let g := groupOf Y a grp; let p := s.hall.proc κ l
    let s' := (closed g T a s κ l c R p p' r).2; let t' := relayed g κ l R' t (t.hall.proc κ l) c v
    p'.Good g → v.2.2.2.2 = t → noted g T a s κ l c R p.read p'.read r = s.notes κ l → t'.notes κ l = t.notes κ l →
    (s'.streams = s.streams ∧ s'.pads = s.pads ∧ s'.vouched = s.vouched) → Lifts T a g κ l t m v.1 p'.read →
    (∀ b ∈ signedOf v.2.1, Reserved l b → SignedAt T g t m l b) → VotesAt κ s' t m l ∧ ¬ s'.fooled → Rel T a k s' t' m := by
  intro g p s' t' good same note note' ⟨e1, e2, e3⟩ own signed votes
  have kept : KeptAt κ l t v.2.2.2.2 := by rw [same]; exact .refl h.running
  have f : Moved κ l s s' t t' m m := moved_after h hg hl hc kept .refl
  have K := f.stays h hg
  obtain ⟨h1, h2, h3, h4, -⟩ := closed_same (g := g) (T := T) (a := a) (s := s) (κ := κ) (l := l) (c := c) (R := R) (p := p) (p' := p') (r := r)
  rw [leave_later hc] at h2
  rw [note, update_eq_self, update_eq_self] at h4
  have h5 : t'.hall = t.hall.put κ l v.1 := leave_later hc ..
  have h6 : t'.notes = t.notes := by
    funext κ' j
    by_cases e : (κ', j) = (κ, l)
    · cases e; exact note'
    · exact (f.away κ' j e).1
  have k1 : t'.out = t.out ∧ t'.pads = t.pads ∧ t'.parts = t.parts ∧ t'.sent = t.sent ∧ t'.vouched = t.vouched ∧ t'.keys = t.keys := by
    rw [← same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k1
  refine f.rel h hg hl h1 (h3 ▸ h.whole) (by rw [h4, h6, h.notes]) (by rw [h2, h5]; exact h.names)
    (by rw [h2, h5]; exact h.pool) (by rw [h2]; exact (h.group grp hg).2.2.2.2.2.1) ?_ ?_ (h6 ▸ (facts h hg κ).apart)
    ⟨K.named (by rw [h6]) (by rw [h6]), K.links (by rw [h6]) (by rw [h6]) (by rw [k1]), K.out (by rw [k1]), K.passes (by rw [h6]) (by rw [e1]),
      K.echoed (by rw [h6]) (by rw [h6]) (by rw [h6]) (by rw [h6]),
      K.decided (by rw [h6]) (.inl (by rw [h6])) (by rw [h6]) (by rw [h6]; exact fun _ e _ => e) (by rw [h6]) (by rw [h6]) rfl rfl,
      K.columns (by rw [h6]) (by rw [e2]) (by rw [k2]) (by rw [k3]) (.inl rfl) fun _ => rfl, K.finals rfl (.inl rfl),
      K.voteless rfl rfl rfl (by rw [k4]), by rw [VotesAt, k4]; exact votes.1⟩
    (fun i b hb => (mem_relayed hb).imp id fun ⟨e, hb⟩ r => f.signed (e ▸ signed b hb (e ▸ r))) (K.vouched e3 k5 (by rw [k6]) rfl)
    ⟨votes.2, closed_fair h.truly fun x req y e _ e' => ?_⟩
  · rwa [h2, hall_put]
  · rw [h2, h5, hall_put, hall_put]; exact lifts_relayed own same note'
  · have L := lifts h hg κ hl
    rw [show (s.hall.proc κ l).read = _ from e] at L
    rw [e'] at own
    cases hz : t.hall.proc κ l <;> rw [hz] at L <;> try exact L.elim
    cases hv : v.1 <;> rw [hv] at own <;> try exact own.elim
    have got := own.2.2.2.2.2.2
    rw [(L.2.2.2.2.1 l).1] at got
    cases got
omit hl hc in
/-- The votes stand if the call notes none. -/
theorem votes_calm (hc : Calm c ∨ ∀ y, r ≠ some (.ok y)) : let s' := (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2
    VotesAt κ s' t m l ∧ ¬ s'.fooled := by
  intro s'
  obtain ⟨e1, e2, e3⟩ : s'.votes = s.votes ∧ s'.plains = s.plains ∧ s'.fooled = s.fooled := closed_calm hc
  rw [VotesAt, e1, e2, e3]; exact ⟨(facts h hg κ).votes l, h.fair⟩
end Step
section Calm
variable (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hc : Calm c) {v : Served Y}
include h hg hl hc
theorem stays_after (kept : KeptAt κ l t v.2.2.2.2) (model : ModelAt κ l m m') : let g := groupOf Y a grp
    Stays T a g κ l s (closed g T a s κ l c R (s.hall.proc κ l) p' r).2 t (relayed g κ l R' t (t.hall.proc κ l) c v) m m' :=
  ⟨stands_after h hg hl hc.later kept model, noNew_of (closed_calm (.inl hc))⟩
/-- The relation after a call that is no vote. -/
theorem rel_dealt : let g := groupOf Y a grp; let p := s.hall.proc κ l
    let s' := (closed g T a s κ l c R p p' r).2; let t' := relayed g κ l R' t (t.hall.proc κ l) c v
    p'.Good g → s'.sound → KeptAt κ l t v.2.2.2.2 → ModelAt κ l m m' → t'.notes κ l = noted g T a s κ l c R p.read p'.read r →
    Lifts T a g κ l t' m' v.1 p'.read → Lasting T a g κ s' t' m' l → (∀ b ∈ signedOf v.2.1, Reserved l b → SignedAt T g t' m' l b) →
    Vouches a s' t' m' → ¬ s'.misled → Rel T a k s' t' m' := fun good sound kept model note own lasting signed vouched truly =>
  rel_moved h hg hl hc.later good sound kept model note own lasting signed vouched ⟨(votes_calm h hg (.inl hc)).2, truly⟩
theorem rel_quiet : let g := groupOf Y a grp; let p := s.hall.proc κ l
    let s' := (closed g T a s κ l c R p p' r).2; let t' := relayed g κ l R' t (t.hall.proc κ l) c v
    p'.Good g → v.2.2.2.2 = t → noted g T a s κ l c R p.read p'.read r = s.notes κ l → t'.notes κ l = t.notes κ l →
    (s'.streams = s.streams ∧ s'.pads = s.pads ∧ s'.vouched = s.vouched) → Lifts T a g κ l t m v.1 p'.read →
    (∀ b ∈ signedOf v.2.1, Reserved l b → SignedAt T g t m l b) → Rel T a k s' t' m := fun good same note note' e own signed =>
  rel_again h hg hl hc.later good same note note' e own signed (votes_calm h hg (.inl hc))
end Calm
/-- The later calls that neither deal nor vote. -/
def Plain : Ask → Prop | .hello | .join .. | .deal _ | .notarize _ | .finalize .. | .pass .. => False | _ => True
omit [Lock] in
theorem Plain.calm (hc : Plain c) : Calm c := by cases c <;> first | trivial | exact hc
/-- The same for these calls. -/
theorem rel_after (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hc : Plain c) {v : Served Y} :
    let g := groupOf Y a grp; let p := s.hall.proc κ l
    let s' := (closed g T a s κ l c R p p' r).2; let t' := relayed g κ l R' t (t.hall.proc κ l) c v
    p'.Good g → s'.sound → KeptAt κ l t v.2.2.2.2 → ModelAt κ l m m' → t'.notes κ l = noted g T a s κ l c R p.read p'.read r →
    Lifts T a g κ l t' m' v.1 p'.read → Lasting T a g κ s' t' m' l → (∀ b ∈ signedOf v.2.1, Reserved l b → SignedAt T g t' m' l b) →
    Vouches a s' t' m' → Rel T a k s' t' m' :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 h9 => rel_dealt h hg hl hc.calm h1 h2 h3 h4 h5 h6 h7 h8 h9 
    (closed_fair h.truly fun _ _ _ _ e => (e ▸ hc : Plain (.deal _)).elim)

/-! ## Calls that a state does not offer -/

/-- The state offers the call. -/
def Offered : Local → Ask → Prop
  | .idle, .hello | .greeted _, .join .. | .joined _, .deal _ | .dealt _, .take .. | .dealt _, .check | .checked _, .echoDeal _
  | .echoed _, .spares _ | .spared _, .show _ | .spared _, .echoPlan _ | .planned _, .open _ | .opened _, .vouch ..
  | .voter .., .notarize _ | .voter .., .finalize .. | .voter .., .pass .. => True
  | _, _ => False
theorem under_none {x : Local} (h : ¬ Offered x c) (O) : under g κ l R O x c = (x, none) := by
  cases x <;> cases c <;> first | rfl | exact (h trivial).elim
theorem serves_none {x : Local} (h : ¬ Offered x c) : serves g κ l R t x c = pure (plainly (x, none) t) := by
  cases x <;> cases c <;> first | rfl | exact (h trivial).elim
theorem after_same {x : Local} (n : Notes Y) (h : ¬ Offered x c) (got y) : n.after g l R got x c x y = n := by
  cases x <;> cases c <;> first | rfl | exact (h trivial).elim
theorem offers_iff {z x : Local} (h : Lifts T a g κ l t m z x) : Offered z c ↔ Offered x c := by
  cases z <;> cases x <;> first | exact h.elim | (cases c <;> exact Iff.rfl)
theorem closed_none (e : p'.read = p.read) : closed g T a s κ l c R p p' none = (none, moved g T a s κ l c R p p' none) := by
  unfold closed
  rw [e]
  cases p.read <;> cases c <;> rfl
/-- **The same as follows_ask, for the state that offers the call alone.** -/
theorem follows_offered (hc : Later c) (h : ∀ s t m grp, Rel T a k s t m → s.group = some grp → l ∉ Y.C → c.Fits →
    let g := groupOf Y a grp; let p := s.hall.proc κ l; let x := t.hall.proc κ l
    Offered p.read c → ∃ e : Fresh Y → Fresh Y, (Fresh.law Y).map e = Fresh.law Y ∧ ∀ R p' r, p'.Good g →
      (p'.read, r) = under g κ l R (oraclesFor g T a s κ l R p.read c) p.read c → (closed g T a s κ l c R p p' r).2.sound →
      ∀ v ∈ (below T a k (serves g κ l (e R) t x c) m).support, v.1.2.2.2.2.Stopped ∨
        v.1.2.1 = r ∧ v.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
          Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l (e R) t x c v.1) v.2) : Follows T a k (.ask κ l c) :=
  follows_ask hc fun s t m grp rel hg hl hf => by
    by_cases o : Offered (s.hall.proc κ l).read c
    · exact h s t m grp rel hg hl hf o
    refine ⟨id, PMF.map_id _, fun R p' r good e _ v hv => .inr ?_⟩
    have L := lifts rel hg κ hl
    have o' := mt (offers_iff L).1 o
    rw [under_none o] at e
    replace e := Prod.mk.inj e
    obtain ⟨e, rfl⟩ := e
    rw [serves_none o', below_pure, PMF.mem_support_pure_iff] at hv
    subst hv
    refine ⟨rfl, by rw [closed_none e]; rfl, rel_again rel hg hl hc good rfl ?_ ?_ ?_ (e ▸ L) (fun _ hb => by cases hb)
      (votes_calm rel hg (.inr nofun))⟩
    · rw [e]; exact after_same _ o _ _
    · rw [relayed_notes]; exact after_same _ o' _ _
    · rw [closed_none e]; exact ⟨rfl, rfl, rfl⟩

end Refine.Freshet.Whole.Frame
