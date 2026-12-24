import Refine.Freshet.Proof.Carry.Frame
import Refine.Freshet.Proof.Carry.Marks
/-! # Tables, the list, other strings, Hello, Join and Check -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}
namespace Simple
open Refine.Freshet.Whole.Frame
variable {c : Ask} {g : Group} {grp : prepare.shape.Group} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {p p' : Proc} {r : Told}
/-- The relation after a change of the waiting processes and the signed strings alone. -/
theorem rel_pool (h : Rel T a k s t m) (hg : s.group = some grp) (P : List (Party Y × Proc)) (x : Prop) (sg : List (Party Y × Bytes))
    (hP : ∀ e ∈ P, e.2.Good (groupOf Y a grp) ∧ (e.2.read = .gone ∨ ∃ x, e.2.read = .greeted x ∧ x.me = e.1 + 1))
    (hs : ∀ i b, (i, b) ∈ sg → Reserved i b → (i, b) ∈ t.signed) :
    Rel T a k { s with hall := { s.hall with pool := P }, sound := x }
      { t with hall := { t.hall with pool := P.map fun e => (e.1, e.2.read) }, signed := sg } m :=
  { h with
    pool := rfl
    idle := fun c => by rw [show s.group = none from c] at hg; cases hg
    group := fun grp' hg' => by
      obtain rfl : grp = grp' := Option.some.inj (hg.symm.trans hg')
      obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := h.group grp hg
      exact ⟨h1, h2, h3, h4, h5, hP, fun κ j => ⟨(h7 κ j).1, fun hj => lifts_keep ((h7 κ j).2 hj) rfl (fun _ _ e => e) ⟨rfl, rfl, rfl, rfl⟩
        (fun _ e => e) (fun _ e => e) rfl rfl (fun _ => id) fun _ => id⟩, fun κ => ⟨(h8 κ).apart, fun i => { (h8 κ).each i with }⟩,
        fun i b hb hr => h9 i b (hs i b hb hr) hr⟩ }
theorem rootOf_congr {T' : Y.Table} {i n pc} (h1 : T' (.salt κ i l) = T (.salt κ i l)) (h2 : let h := parcelHolding g n.sid i l pc n.seeds[i.val]!
    T' (.root κ i l (T (.salt κ i l)) h.1 h.2) = T (.root κ i l (T (.salt κ i l)) h.1 h.2)) : rootOf g T' κ i l n pc = rootOf g T κ i l n pc := by
  unfold rootOf; dsimp only; rw [h1]; exact h2
theorem read_gone (h : p.read = .gone) : p = .gone := by cases p <;> first | rfl | cases h
theorem idle_iff {z x : Local} (h : Lifts T a g κ l t m z x) : z = .idle ↔ x = .idle := by
  cases z <;> cases x <;> first | exact h.elim | simp
/-- A call that leaves the notes as they were. -/
theorem moved_same (h : noted g T a s κ l c R p.read p'.read r = s.notes κ l) : moved g T a s κ l c R p p' r =
    { s with hall := s.hall.leave Proc.read .gone κ l p' c, sound := (moved g T a s κ l c R p p' r).sound } := by
  simp only [Frame.moved, h, update_eq_self]
theorem relayed_same {x z : Local} (h : ∀ got y, (t.notes κ l).after g l R got x c z y = t.notes κ l) (h' : signedOf r = none) :
    relayed g κ l R t x c (plainly (z, r) t) = { t with hall := t.hall.leave id .gone κ l z c } := by
  simp only [Frame.relayed, plainly, h, h', update_eq_self]; rfl
theorem enter_read (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (n lives) :
    t.hall.enter id .idle .gone κ l (.join n lives) = (s.hall.enter Proc.read .idle .gone κ l (.join n lives)).read := by
  have := idle_iff (lifts h hg κ hl)
  simp only [Hall.enter, id, this, ← h.pool, List.getElem?_map]
  split
  · cases s.hall.pool[n]? with
    | none => rfl
    | some e => by_cases c : e.1 = l <;> simp [Option.filter, c, Proc.read]
  · rfl
/-- Join leaves the hall alike on both sides, if the process does not join. -/
theorem leave_gone (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (n lives) : ∃ P, (∀ e ∈ P, e ∈ s.hall.pool ∨ e = (l, .gone)) ∧
    s.hall.leave Proc.read .gone κ l .gone (.join n lives) = { s.hall with pool := P } ∧
    t.hall.leave id .gone κ l .gone (.join n lives) = { t.hall with pool := P.map fun e => (e.1, e.2.read) } := by
  have := idle_iff (lifts h hg κ hl)
  have e : (∃ e ∈ t.hall.pool[n]?, e.1 = l) ↔ ∃ e ∈ s.hall.pool[n]?, e.1 = l := by
    rw [← h.pool, List.getElem?_map]; cases s.hall.pool[n]? <;> simp
  simp only [Hall.leave, id, this, e]
  split
  · exact ⟨_, fun e he => (List.mem_or_eq_of_mem_set he), rfl, by rw [List.map_set, h.pool]; rfl⟩
  · exact ⟨_, fun e he => .inl he, rfl, by rw [h.pool]⟩
/-- The facts on a party of a session in which nothing has happened. -/
theorem lasting_start {t : Kept Y} (n : t.notes κ l = .empty) (o : t.out κ l = none) (v : t.sent κ l = fun _ _ => none)
    (w : s.votes = [] ∧ s.plains = []) : Lasting T a g κ s t .empty l := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, v⟩, by rw [VotesAt, w.1, w.2]; exact ⟨nofun, nofun, nofun⟩⟩ <;>
    simp [NamedAt, LinksAt, OutAt, PassesAt, EchoedAt, DecidedAt, Decided, ColumnsAt, FinalsAt, n, o, Notes.empty, Dealing.State.empty, Dealing.Process.empty]
/-- The process that Join meets. -/
theorem enter_join (h : Rel T a k s t m) (hg : s.group = some grp) (n lives) : let p := s.hall.enter Proc.read .idle .gone κ l (.join n lives)
    p.read = .gone ∨ ∃ y, p.read = .greeted y ∧ y.me = l + 1 ∧ (s.hall.proc κ l).read = .idle ∧ ∃ e ∈ s.hall.pool[n]?, e.1 = l := by
  simp only [Hall.enter]
  split
  · next c =>
    cases e : s.hall.pool[n]? with
    | none => exact .inl rfl
    | some y =>
      by_cases d : y.1 = l
      · simp only [Option.filter, d, decide_true, if_true, Option.map_some, Option.getD_some]
        exact ((h.group grp hg).2.2.2.2.2.1 y (List.mem_of_getElem? e)).2.imp id fun ⟨x, u, v⟩ => ⟨x, u, d ▸ v, c, y, rfl, d⟩
      · simp only [Option.filter, d, decide_false, Bool.false_eq_true, if_false, Option.map_none, Option.getD_none]; exact .inl rfl
  · exact .inl rfl
/-- A Join that ends the process. -/
theorem join_gone (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) {n lives} (x : p.read = .gone ∨ ∃ y, p.read = .greeted y)
    (sig : signedOf r = none) : let g := groupOf Y a grp; (closed g T a s κ l (.join n lives) R p .gone r).1 = none ∧
      Rel T a k (closed g T a s κ l (.join n lives) R p .gone r).2 (relayed g κ l R t p.read (.join n lives) (plainly (.gone, r) t)) m := by
  intro g
  have e : closed g T a s κ l (.join n lives) R p .gone r = (none, moved g T a s κ l (.join n lives) R p .gone r) := by
    unfold closed; rcases x with x | ⟨y, x⟩ <;> rw [x]
  have same (u : Notes Y) got y : u.after g l R got p.read (.join n lives) .gone y = u := by rcases x with x | ⟨y, x⟩ <;> rw [x] <;> rfl
  obtain ⟨P, h1, h2, h3⟩ := leave_gone (κ := κ) h hg hl n lives
  rw [e, moved_same (show noted g T a s κ l _ R p.read (Proc.read .gone) r = _ from same ..), relayed_same (same _) sig, h2, h3]
  exact ⟨rfl, rel_pool h hg P _ t.signed (fun e he => (h1 e he).elim ((h.group grp hg).2.2.2.2.2.1 e) fun c => c ▸ ⟨trivial, .inl rfl⟩)
    fun _ _ h _ => h⟩
/-- A Join that passes. -/
theorem join_ok (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) {n lives y z reply} (hp : p.read = .greeted y)
    (hp' : p'.read = .joined z) (idle : (s.hall.proc κ l).read = .idle) (waits : ∃ e ∈ s.hall.pool[n]?, e.1 = l)
    (ad : s.hall.Admits κ (.join n lives) (.joined z)) : let g := groupOf Y a grp
    let r := some (.ok (reply, some (stringOf g (l + 1) (joinBody Y.O z.session.sid (l + 1) z.keys))))
    z.seeds ≠ [] → z.keys = ({ Notes.empty with seeds := z.seeds } : Notes Y).keys g l → p'.Good g → z.session = ⟨g.mark, l + 1, shapeOf (Y.sh κ), z.session.sid⟩ → z.session.sid.length = 64 →
    (closed g T a s κ l (.join n lives) R p p' r).2.sound → (closed g T a s κ l (.join n lives) R p p' r).1 = none ∧
      Rel T a k (closed g T a s κ l (.join n lives) R p p' r).2 (relayed g κ l R t (.greeted y) (.join n lives) (plainly (.joined z, r) t)) m := by
  intro g r full made good ses len sound
  have apart := (closed_sound sound).2.2.1
  have e : closed g T a s κ l (.join n lives) R p p' r = (none, moved g T a s κ l (.join n lives) R p p' r) := by unfold closed; rw [hp]
  have L := lifts h hg κ hl
  have idle' := (idle_iff L).2 idle
  rw [idle, idle'] at L
  obtain ⟨l1, l2, l3, l4⟩ := L
  have waits' : ∃ e ∈ t.hall.pool[n]?, e.1 = l := by
    obtain ⟨u, hu, c⟩ := waits
    exact ⟨(u.1, u.2.read), by rw [← h.pool, List.getElem?_map, show s.hall.pool[n]? = some u from hu]; rfl, c⟩
  have nt : noted g T a s κ l (.join n lives) R p.read p'.read r = { t.notes κ l with sid := z.session.sid, seeds := z.seeds } := by
    rw [hp, hp', ← h.notes]; rfl
  rw [e]
  refine ⟨rfl, ?_⟩
  set s' := moved g T a s κ l (.join n lives) R p p' r
  set t' := relayed g κ l R t (.greeted y) (.join n lives) (plainly (.joined z, r) t)
  have hs : s'.hall = { ({ s.hall with pool := s.hall.pool.set n (l, .gone) } : Hall Y Proc).put κ l p' with
      names := update s.hall.names κ (some z.session.sid) } := by
    show s.hall.leave Proc.read .gone κ l p' (.join n lives) = _
    simp only [Hall.leave, if_pos (And.intro idle waits), hp']
  have ht : t'.hall = { ({ t.hall with pool := t.hall.pool.set n (l, .gone) } : Hall Y Local).put κ l (.joined z) with
      names := update t.hall.names κ (some z.session.sid) } := by
    show t.hall.leave id .gone κ l (.joined z) (.join n lives) = _
    simp only [Hall.leave, id, if_pos (And.intro idle' waits')]
  have hn : t'.notes κ l = { t.notes κ l with sid := z.session.sid, seeds := z.seeds } := relayed_notes ..
  have hN : t'.notes = update t.notes κ (update (t.notes κ) l { t.notes κ l with sid := z.session.sid, seeds := z.seeds }) := rfl
  have f : Moved κ l s s' t t' m m := by
    refine ⟨{ KeptAt.refl h.running with }, .refl, fun κ' x c => ?_, by rw [hn]; exact fun _ _ => id, fun _ c => c,
      fun κ' j c => ⟨update_away _ _ c, rfl, rfl, by rw [hs]; exact update_away _ _ c, by rw [ht]; exact update_away _ _ c⟩,
      ⟨fun _ c => c, fun _ _ _ => noNew_of ⟨rfl, rfl, rfl⟩⟩, fun c => absurd l4 c, fun one κ₁ κ₂ x c₁ c₂ => ?_⟩ <;> rw [hs] at *
    · by_cases d : κ' = κ
      · subst d; rw [ad.2 x c]; exact update_self ..
      · exact (update_of_ne d ..).trans c
    · dsimp only at c₁ c₂
      by_cases d₁ : κ₁ = κ <;> by_cases d₂ : κ₂ = κ
      · rw [d₁, d₂]
      · rw [d₁, update_self] at c₁; rw [update_of_ne d₂, ← c₁] at c₂; exact absurd c₂ (ad.1 _ d₂)
      · rw [d₂, update_self] at c₂; rw [update_of_ne d₁, ← c₂] at c₁; exact absurd c₁ (ad.1 _ d₁)
      · rw [update_of_ne d₁] at c₁; rw [update_of_ne d₂] at c₂; exact one _ _ _ c₁ c₂
  have now : s'.hall.proc κ l = p' := by rw [hs]; exact update_at ..
  have K := f.stays h hg
  have F := (facts h hg κ).each l
  have D := F.decided
  rw [DecidedAt, l3.1 rfl, l3.2.1 rfl] at D
  refine f.rel h hg hl rfl h.whole (by rw [hN, ← nt, ← h.notes]; rfl) (by rw [hs, ht, h.names]) (by rw [hs, ht, ← h.pool]; exact List.map_set)
    (fun u hu => ?_) (by rwa [now]) ?_ (by rw [hN, update_self, ← nt, ← h.notes]; exact apart)
    ⟨fun _ => by rw [hs, hn]; exact ⟨update_self .., len⟩, fun j u hu => (l1 (F.links j u (by rwa [hn] at hu)).2.1).elim, K.out rfl,
      K.passes (by rw [hn]) rfl, K.echoed (by rw [hn]) (by rewrite [hn]; exact fun _ c => c) (by rw [hn]) (by rw [hn]),
      by rw [DecidedAt, l3.1 rfl, l3.2.1 rfl]; exact Decided.early T a _ κ D (more := []) (by rw [hn]; rfl) (by simp),
      K.columns (by rw [hn]) rfl rfl rfl (.inl rfl) fun _ => rfl, K.finals rfl (.inl rfl), K.voteless rfl rfl rfl rfl,
      K.votes rfl rfl (noNew_of ⟨rfl, rfl, rfl⟩)⟩
    (fun i b hb => (mem_relayed hb).imp id fun ⟨c, hb⟩ _ => .inl ⟨κ, by rw [c, hn]; exact ⟨full, by rw [← Option.some.inj hb, made]; rfl⟩⟩)
    (K.vouched rfl rfl rfl rfl) ⟨h.fair, h.truly⟩
  · rw [hs] at hu
    exact (List.mem_or_eq_of_mem_set hu).elim ((h.group grp hg).2.2.2.2.2.1 u) fun c => c ▸ ⟨trivial, .inl rfl⟩
  · rw [show t'.hall.proc κ l = .joined z by rw [ht]; exact update_at .., now, hp']
    exact ⟨rfl, by rw [hn]; exact ses, by rw [hn], l1, by rw [hn]; exact l2, l3⟩
end Simple
open Refine.Freshet.Whole.Simple Refine.Freshet.Whole.Frame

theorem follows_point (z) : Follows T a k (.point z) := fun s t m r _ => by
  rw [host, relay]
  by_cases c : Callable z
  · rw [if_pos c, if_pos c, below_map, below_call, if_pos c, PMF.pure_map]; exact Coupled.pure (.inr (.inr ⟨rfl, r⟩))
  · rw [if_neg c, if_neg c]; exact Coupled.pure (.inr (.inr ⟨rfl, r⟩))
theorem follows_parcel (i pc) : Follows T a k (.parcel κ i l pc) := fun s t m r _ => by
  have mem := r.members
  rw [host, relay, r.notes]
  cases hg : s.group with
  | none => rw [hg] at mem; simp only [← mem]; exact Coupled.pure (.inr (.inr ⟨rfl, r⟩))
  | some grp =>
    rw [hg] at mem
    simp only [← mem, Option.map_some, Option.bind_some]
    split
    · next c =>
      rw [below_bind, below_fetch _ _ _ _ _ (by simpa [Callable] using .inl c.1), PMF.pure_bind, below_bind,
        below_fetch _ _ _ _ _ (by simp [Callable]), PMF.pure_bind]
      refine Coupled.pure (.inr (.inr ⟨congrArg some (rootOf_congr ((if_neg (by simp)).trans (if_pos (by simp))) (if_pos ?_)).symm, r⟩))
      refine List.mem_singleton.2 ?_
      congr 1
      exact (if_pos (List.mem_singleton_self _)).symm
    · exact Coupled.pure (.inr (.inr ⟨rfl, r⟩))
theorem follows_guess (x) : Follows T a k (.guess x) := fun _ _ _ r _ => Coupled.pure (.inr (.inr ⟨rfl, rel_marks r _ _ _ _⟩))
theorem follows_sign (i b) : Follows T a k (.sign i b) := fun s t m r _ => by
  rw [host, relay]
  by_cases c : i ∉ Y.C ∧ ¬ Reserved i b
  swap
  · rw [if_neg c, if_neg fun d => c d.2]; exact Coupled.pure (.inr (.inr ⟨rfl, r⟩))
  have key : Rel T a k s { t with signed := (i, b) :: t.signed } m := by
    cases hg : s.group with
    | none =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := r.idle hg
      exact { r with
        idle := fun _ => ⟨h1, h2, h3, by rw [h4], h5, h6, fun e he => (List.mem_cons.1 he).elim (fun u => u ▸ c.2) (h7 e)⟩
        group := fun _ e => by rw [hg] at e; cases e }
    | some grp =>
      have := rel_pool r hg s.hall.pool s.sound ((i, b) :: t.signed) (r.group grp hg).2.2.2.2.2.1 fun j b' hb hr =>
        (List.mem_cons.1 hb).resolve_left fun e => by cases e; exact c.2 hr
      rwa [r.pool] at this
  rw [if_pos c, if_pos ⟨r.running, c⟩, Fix.map, Fix.sample, below_map, below_askSign, PMF.map_comp]
  exact ((Coupled.refl _).mono (fun _ _ e => .inr (.inr ⟨e ▸ rfl, key⟩)) le_rfl le_rfl).map
theorem follows_enrol (keys) : Follows T a k (.enrol keys) := fun s t m r _ => by
  have hm : s.group = none ↔ t.members = none := by rw [← r.members, Option.map_eq_none_iff]
  rw [host, relay]
  by_cases c : s.group = none ∧ ∀ i ∉ Y.C, keyAt (bytes keys.val) i = (k i).1
  swap
  · rw [if_neg c, if_neg fun d => c ⟨hm.2 d.1, d.2⟩]; exact Coupled.pure (.inr (.inr ⟨rfl, r⟩))
  have n : (⟨.ofNat _ Y.s.n⟩ : Usize).val = Y.s.n := by
    have := r.ok.size.2
    show Y.s.n % 2 ^ System.Platform.numBits = _
    exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [*] <;> omega)
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (setting_new_spec ⟨.ofNat _ Y.s.n⟩)
  rw [n, if_pos r.ok.size] at hx
  obtain ⟨x, rfl, hx⟩ := hx
  have U : Under (Y.X (based Y a)) (based Y a) x Y.s := ⟨r.ok.wide, runs_based r.ok a, hx⟩
  obtain ⟨res, er, post⟩ := spec_imp_exists ((@lists (based Y a) Y.s (Y.X (based Y a)) x U).1 (arr 61#usize Y.frame) keys)
  rw [show bytes (arr 61#usize Y.frame).val = .ofFn Y.frame from bytes_arr 61#usize _, (Oracle.based_agree ["freshet/members"]).newMembers] at post
  rw [if_pos c, if_pos ⟨hm.1 c.1, c.2⟩, ex]
  cases res with
  | Err z =>
    simp only [bind_tc_ok, er, show newMembers .. = _ from post, Refine.Nilas.Code.value_ok rfl]
    exact Coupled.pure (.inr (.inr ⟨rfl, r⟩))
  | Ok mb =>
    obtain ⟨grp, eg, hg, -⟩ := spec_imp_exists ((groups (based Y a)).1 (X := Y.X (based Y a)) x Y.s mb Y.domain U)
    simp only [Oracle.based_rho, Oracle.based_mat] at hg
    have f := post.1
    simp only [bind_tc_ok, er, eg, f, map_eq_pure_bind, pure, Refine.Nilas.Code.value_ok rfl]
    rw [newMembers] at f
    split_ifs at f with h1 h2
    obtain ⟨i1, i2, rfl, i4, i5, i6, i7⟩ := r.idle c.1
    have e : membersOf grp.members = membersOf mb := hg.members
    refine Coupled.pure (.inr (.inr ⟨rfl, { r with
      members := congrArg some e
      idle := fun c => by cases c
      group := fun grp' c' => ?_ }⟩))
    obtain rfl : grp = grp' := Option.some.inj c'
    have N κ i : t.notes κ i = .empty := by rw [i4]; rfl
    refine ⟨by rw [groupOf, e]; exact hg, ?_, ?_, ?_, ?_, by rw [show s.hall.pool = [] from i1]; simp, fun κ j => ?_,
      fun κ => ⟨fun j j' y hy => (by rw [N] at hy; cases hy), fun j => lasting_start (N κ j) (by rw [i4]; rfl) (by rw [i4]; rfl) i6.2⟩,
      fun i b hb hr => (i7 _ hb hr).elim⟩
    iterate 4 (rw [groupOf, e, ← Except.ok.inj f]; first | rfl | exact List.length_ofFn | exact not_not.1 h1 | exact c.2)
    dsimp only
    rw [(i2 κ j).1, (i2 κ j).2]
    exact ⟨trivial, fun _ => ⟨id, fun i => ⟨by rw [N]; rfl, rfl⟩, ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩, by rw [N]; rfl⟩⟩
theorem follows_check : Follows T a k (.ask κ l .check) := follows_offered trivial fun s t m grp rel hg hl _ o => by
  refine ⟨id, PMF.map_id _, fun R p' r good e _ v hv => .inr ?_⟩
  have L := lifts rel hg κ hl
  cases hx : (s.hall.proc κ l).read <;> rw [hx] at o <;> try exact o.elim
  cases hz : t.hall.proc κ l <;> rw [hx, hz] at L <;> try exact L.elim
  next x z =>
  obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := L
  rw [hx] at e
  replace e := Prod.mk.inj e
  obtain ⟨e, rfl⟩ := e
  rw [hz] at hv
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hv
  have cl : closed (groupOf Y a grp) T a s κ l .check R (s.hall.proc κ l) p' (some (.ok ([x.check.2], none))) = (none, moved (groupOf Y a grp) T a s κ l .check R
      (s.hall.proc κ l) p' (some (.ok ([x.check.2], none)))) := by unfold closed; rw [hx]
  rw [← hz]
  refine ⟨by rw [hz, h1]; rfl, by rw [cl]; rfl, rel_quiet (c := .check) rel hg hl trivial good rfl (by rw [hx]; rfl) (by rw [relayed_notes, hz]; rfl)
    (by rw [cl]; exact ⟨rfl, rfl, rfl⟩) ?_ fun _ hb => by rw [hz] at hb; cases hb⟩
  rw [e, hz]
  exact ⟨by rw [h1]; rfl, h2, h4, h6⟩
theorem follows_hello : Follows T a k (.ask κ l .hello) := follows_any fun s t m grp rel hg hl _ => by
  refine ⟨id, PMF.map_id _, fun R p' r good e v hv => ⟨fun c => (c trivial).elim, fun _ _ => ⟨trivial, .inr ?_⟩⟩⟩
  have same : under (groupOf Y a grp) κ l R (based Y a) .idle .hello = under (groupOf Y a grp) κ l R Y.O .idle .hello := by
    simp only [under, step, (Oracle.based_agree ["freshet/once", "freshet/ek"]).hello]
  replace e : (p'.read, r) = under (groupOf Y a grp) κ l R Y.O .idle .hello := e.trans same
  obtain rfl : v = (plainly (under (groupOf Y a grp) κ l R Y.O .idle .hello) t, m) := (PMF.mem_support_pure_iff ..).1 hv
  rw [← e]
  have kind : signedOf r = none ∧ (p'.read = .gone ∨ ∃ x, p'.read = .greeted x ∧ x.me = l + 1) := by
    simp only [under, step, next] at e
    split at e
    · next y hy =>
      obtain ⟨h, rfl⟩ := Prod.mk.injEq .. ▸ e
      refine ⟨rfl, .inr ⟨_, h, ?_⟩⟩
      unfold Prepare.hello at hy
      split at hy
      · cases hy
      · dsimp only at hy
        generalize oneTime Y.O _ = o at hy
        cases o <;> cases hy; rfl
    · obtain ⟨h, rfl⟩ := Prod.mk.injEq .. ▸ e
      exact ⟨rfl, .inl h⟩
  refine ⟨rfl, rfl, ?_⟩
  show Rel T a k (moved _ T a s κ l .hello R .idle p' r) (relayed _ κ l R t .idle .hello (plainly (p'.read, r) t)) m
  rw [moved_same rfl, relayed_same (fun _ _ => rfl) kind.1]
  have := rel_pool rel hg (s.hall.pool ++ [(l, p')]) (moved (groupOf Y a grp) T a s κ l .hello R .idle p' r).sound t.signed
    (fun e he => (List.mem_append.1 he).elim ((rel.group grp hg).2.2.2.2.2.1 e) fun c => by
      obtain rfl := List.mem_singleton.1 c; exact ⟨good, kind.2⟩) fun _ _ h _ => h
  rwa [List.map_append, rel.pool] at this
theorem follows_join (h lives) : Follows T a k (.ask κ l (.join h lives)) := follows_any fun s t m grp rel hg hl _ => by
  simp only [enter_read rel hg hl]
  have kind := enter_join (κ := κ) (l := l) rel hg h lives
  generalize s.hall.enter Proc.read .idle .gone κ l (.join h lives) = p at kind ⊢
  refine ⟨id, PMF.map_id _, fun R p' r good e v hv => ?_⟩
  have ad (x) : t.hall.Admits κ (.join h lives) x ↔ s.hall.Admits κ (.join h lives) x := by cases x <;> simp only [Hall.Admits, rel.names]
  have one : (p'.read, r) = under (groupOf Y a grp) κ l R Y.O p.read (.join h lives) ∧
      v = (plainly (under (groupOf Y a grp) κ l R Y.O p.read (.join h lives)) t, m) := by
    rcases kind with c | ⟨y, c, -⟩ <;> rw [c] at e hv ⊢ <;> refine ⟨e.trans ?_, (PMF.mem_support_pure_iff ..).1 hv⟩
    · rfl
    · show under _ κ l R (based Y a) _ _ = _
      simp only [under, step, (Oracle.based_agree ["freshet/session", "freshet/kem", "freshet/ek", "freshet/join"]).join]
  obtain ⟨e, rfl⟩ := one
  rw [← e]
  refine ⟨fun c => ⟨mt (ad _).1 c, rfl⟩, fun c sound => ⟨(ad _).2 c, .inr ⟨rfl, ?_⟩⟩⟩
  have gone (u : p'.read = .gone) (w : signedOf r = none) := join_gone (κ := κ) (R := R) (n := h) (lives := lives) rel hg hl
    (kind.imp id fun ⟨y, c, _⟩ => ⟨y, c⟩) w
  rcases kind with d | ⟨y, d, me, idle, waits⟩ <;> rw [d] at e
  · obtain ⟨u, rfl⟩ := Prod.mk.injEq .. ▸ e
    obtain rfl := read_gone u
    exact (gone rfl rfl).imp .symm id
  simp only [under, step, next] at e
  split at e
  · next w hw =>
    obtain ⟨u, rfl⟩ := Prod.mk.injEq .. ▸ e
    obtain ⟨h1, h2, h3, h4, h5⟩ : w.2.2 = joinBody Y.O w.1.session.sid (l + 1) w.1.keys ∧
        w.1.session = ⟨(groupOf Y a grp).mark, l + 1, shapeOf (Y.sh κ), w.1.session.sid⟩ ∧ w.1.session.sid.length = 64 ∧ w.1.seeds ≠ [] ∧
        w.1.keys = ({ Notes.empty with seeds := w.1.seeds } : Notes Y).keys (groupOf Y a grp) l := by
      unfold Greeted.join at hw
      split_ifs at hw with h1 h2
      obtain rfl := Except.ok.inj hw
      refine ⟨by rw [me], by rw [not_not.1 (not_or.1 h2).1, me], List.length_ofFn, fun c => l.pos.ne' ?_, by rw [me]; rfl⟩
      simpa [Spec.Setting.parties, groupOf, Setting.group] using congrArg List.length c
    replace u : p'.read = .joined w.1 := u
    rw [u] at c
    rw [h1] at sound ⊢
    rw [d, u]
    exact (join_ok rel hg hl d u idle waits c h4 h5 good h2 h3 sound).imp .symm id
  · obtain ⟨u, rfl⟩ := Prod.mk.injEq .. ▸ e
    obtain rfl := read_gone u
    exact (gone rfl rfl).imp .symm id

end Refine.Freshet.Whole
