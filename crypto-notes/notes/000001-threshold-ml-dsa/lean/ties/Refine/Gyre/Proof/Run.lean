import Refine.Gyre.Statement.Run
import Refine.Gyre.Proof.Code
import Refine.Gyre.Proof.Held
import Refine.Gyre.Proof.RunStock
import Gyre.Party.Main
import Gyre.Party.Proof.Lists
import Gyre.Party.Proof.Serves
/-! # An honest run of the code follows the specification -/
noncomputable section
namespace Refine.Gyre.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common gyre Rust
open _root_.Gyre
variable [Ext] {O : Party.Oracles} {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))}
  {R : Bool → member.Member → Party.Member → Prop} {L : coordinator.Coordinator → Party.Lead → Prop}

/-- The code holds the state of the specification, and each caller has taken the share that is shown as stored. -/
def Holding (R : Bool → member.Member → Party.Member → Prop) (L : coordinator.Coordinator → Party.Lead → Prop) (s : Net) (c : Party.Lead)
    (xs : ℕ → Party.Member) : Prop :=
  L s.c c ∧ ∀ i, R true (s.xs i) { xs i with stored := none } ∧ ∀ h ∈ (xs i).stored, ∃ a ∈ s.disk i, ShareIs a h.1
/-- The coordinator serves only members whose task lists their identities. -/
def Own (me : ℕ → Party.Identity) (c : Party.Lead) (xs : ℕ → Party.Member) : Prop := ∃ S, Party.Within S c ∧ ∀ i ∈ S, (xs i).Lists (me i)
def Tied (R : Bool → member.Member → Party.Member → Prop) (L : coordinator.Coordinator → Party.Lead → Prop) (me : ℕ → task.Identity) (s : Net)
    (c : Party.Lead) (xs : ℕ → Party.Member) : Prop := Holding R L s c xs ∧ Own (ids me) c xs
omit [gyre.Ext] in
theorem Own.round {me c xs} (h : Own me c xs) : let r := Party.round O H E Ends dec assemble me c xs; Own me r.2.1 r.2.2 := by
  obtain ⟨S, h1, h2⟩ := h
  simp only [Party.round]
  split_ifs
  · refine ⟨S, h1.incoming _, fun i hi => ?_⟩
    dsimp only
    cases c.outgoing.find? (·.1 = i) with
    | none => exact h2 i hi
    | some a => exact Party.Member.Lists.step (x := { xs i with stored := none }) (h2 i hi) _ _
  · exact ⟨S, h1, h2⟩
theorem deliver_spec (S : Simulates O R) (id : task.Identity) {x y} (h : R true x y) (hl : y.Lists (identity id [])) (b : Slice U8) :
    let r := y.step O H E Ends (some (identity id [])) (bytes b.val)
    ∃ z, got (deliver id x b) = some z ∧ z.1.map (bytes ·.val) = r.2.stored.elim r.1.toOption (some ·.2) ∧
      R true z.2.1 { r.2 with stored := none } ∧ ∀ h ∈ r.2.stored, ∃ a ∈ z.2.2, ShareIs a h.1 := by
  intro r
  refine got_spec (P := fun z : Option (alloc.vec.Vec U8) × member.Member × Option task.Share => z.1.map (bytes ·.val) = r.2.stored.elim r.1.toOption (some ·.2) ∧
      R true z.2.1 { r.2 with stored := none } ∧ ∀ h ∈ r.2.stored, ∃ a ∈ z.2.2, ShareIs a h.1) ?_
  unfold deliver
  refine spec_bind (S.step true x y (some id) b h nofun) fun ⟨o, x'⟩ ⟨h1, h2⟩ => ?_
  simp only [Option.map_some, Party.stepOwn_some hl] at h1 h2
  refine spec_bind (S.take true x' r.2 none none h2 .none) fun ⟨s, x''⟩ ⟨h3, h4⟩ => (spec_ok _).2 ?_
  have h3 : Option.Rel (fun a b => ShareIs a.1 b.1 ∧ bytes a.2.val = b.2) s r.2.stored := h3
  have h1 : outcome (bytes ·.val) o = r.1 := h1
  refine ⟨?_, h4, ?_⟩
  · generalize r.2.stored = w at h3
    cases h3 with
    | none => rw [← h1]; cases o <;> rfl
    | some e => exact congrArg some e.2
  · generalize r.2.stored = w at h3
    cases h3 with
    | none => nofun
    | some e => rintro _ ⟨⟩; exact ⟨_, rfl, e.1⟩
omit [gyre.Ext] in
theorem vec_of {α : Type} (l : List α) (h : l.length ≤ Usize.max) : ∃ v : alloc.vec.Vec α, v.val = l := ⟨.from l h, by simp⟩
omit [gyre.Ext] in
theorem find_deliveries (out : alloc.vec.Vec (U32 × alloc.vec.Vec U8)) (i : ℕ) :
    (deliveries out).find? (·.1 = i) = (out.val.find? (·.1.val = i)).map fun a => (a.1.val, bytes a.2.val) := by
  rw [deliveries, List.find?_map]; rfl
theorem round_spec (S : Simulates O R) (C : Leads O dec L) (me) {s c xs} (h : Holding R L s c xs) (own : Own (ids me) c xs) :
    let r := Party.round O H E Ends dec assemble (ids me) c xs
    r = (.next, c, xs) ∨ ∃ y ∈ round me s, EventIs y.1 r.1 ∧ Holding R L y.2 r.2.1 r.2.2 := by
  simp only [Party.round]
  split_ifs with room
  swap
  · exact .inl rfl
  right
  obtain ⟨out, eo, ho⟩ := got_spec (C.outgoing _ _ h.1 room.1)
  have go : ∀ i, (out.val.find? (·.1.val = i) = none ∧ c.outgoing.find? (·.1 = i) = none) ∨ ∃ a z, out.val.find? (·.1.val = i) = some a ∧
      c.outgoing.find? (·.1 = i) = some (a.1.val, bytes a.2.val) ∧ got (deliver (me i) (s.xs i) a.2.deref) = some z ∧
      let r := Party.Member.step O H E Ends { xs i with stored := none } (some (ids me i)) (bytes a.2.val)
      z.1.map (bytes ·.val) = r.2.stored.elim r.1.toOption (some ·.2) ∧ R true z.2.1 { r.2 with stored := none } ∧
        ∀ h ∈ r.2.stored, ∃ a ∈ z.2.2, ShareIs a h.1 := fun i => by
    rw [← ho, find_deliveries]
    cases e : out.val.find? (·.1.val = i) with
    | none => exact .inl ⟨rfl, rfl⟩
    | some a =>
      have hl : (xs i).Lists (ids me i) := by
        obtain ⟨T, t1, t2⟩ := own
        have ai : a.1.val = i := by simpa using List.find?_some e
        exact t2 i (ai ▸ t1.outgoing (a.1.val, bytes a.2.val) (ho ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some e)))
      obtain ⟨z, e1, e2⟩ := deliver_spec S (me i) (h.2 i).1 hl a.2.deref
      rw [deref_val] at e2
      exact .inr ⟨a, z, rfl, rfl, e1, e2⟩
  obtain ⟨v, ev, hv⟩ := pick_some (P := fun v : alloc.vec.Vec (U32 × Option (alloc.vec.Vec U8)) => v.val = out.val.map fun a =>
      (a.1, ((out.val.find? (·.1.val = a.1.val)).bind fun b => got (deliver (me a.1.val) (s.xs a.1.val) b.2.deref)).bind (·.1)))
    (vec_of _ (by rw [List.length_map]; exact out.property))
  have same : (v.val.map fun a => (a.1.val, a.2.map (bytes ·.val))) = c.outgoing.map fun a => (a.1, ((c.outgoing.find? (·.1 = a.1)).map fun b =>
      Party.Member.step O H E Ends { xs a.1 with stored := none } (some (ids me a.1)) b.2).bind
        fun r => r.2.stored.elim r.1.toOption (some ·.2)) := by
    rw [hv, List.map_map]
    conv_rhs => arg 2; rw [← ho, deliveries]
    rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    rcases go a.1.val with ⟨e1, e2⟩ | ⟨b, z, e1, e2, e3, e4, -⟩ <;> simp only [Function.comp_def, e1, e2]
    · rfl
    · simp only [Option.bind_some, Option.map_some, e3, e4]
  obtain ⟨y, ey, h1, h2⟩ := got_spec (C.incoming _ _ v h.1 room.1 fun a ha b hb => by
    have := room.2.2 (a.1.val, a.2.map (bytes ·.val)) (same ▸ List.mem_map_of_mem ha)
    rwa [Option.mem_def.1 hb, Option.map_some, Option.getD_some, bytes_length] at this)
  rw [same] at h1 h2
  have all : ∀ a ∈ out.val, ((out.val.find? (·.1.val = a.1.val)).bind fun b => got (deliver (me a.1.val) (s.xs a.1.val) b.2.deref)).isSome := fun a ha => by
    rcases go a.1.val with ⟨e1, -⟩ | ⟨b, z, e1, -, e3, -⟩
    · exact absurd (List.find?_eq_none.1 e1 a ha) (by simp)
    · rw [e1, Option.bind_some, e3]; rfl
  refine ⟨_, by simp only [round, eo, guard, if_pos all, ev, ey, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, h1, h2, fun i => ?_⟩
  rcases go i with ⟨e1, e2⟩ | ⟨b, z, e1, e2, e3, -, e5, e6⟩ <;> simp only [e1, e2]
  · exact h.2 i
  · simp only [Option.bind_some, Option.map_some, e3, Option.getD_some]
    exact ⟨e5, fun g hg => (e6 g hg).imp fun a ha => ⟨by rw [Option.mem_def.1 ha.1]; rfl, ha.2⟩⟩
theorem drive_still {me c xs} (h : Party.round O H E Ends dec assemble me c xs = (.next, c, xs)) :
    ∀ n, (Party.drive O H E Ends dec assemble me n c xs).1 = .next
  | 0 => rfl
  | n + 1 => by rw [Party.drive, h]; exact drive_still h n
theorem drive_spec (S : Simulates O R) (C : Leads O dec L) (me) : ∀ n s c xs, Tied R L me s c xs →
    let r := Party.drive O H E Ends dec assemble (ids me) n c xs
    r.1 ≠ .next → ∃ y ∈ drive me n s, EventIs y.1 r.1 ∧ Tied R L me y.2 r.2.1 r.2.2
  | 0, _, _, _, _, ne => absurd rfl ne
  | n + 1, s, c, xs, h, ne => by
    rcases round_spec S C me h.1 h.2 with e | ⟨⟨e, s'⟩, ey, h1, h2⟩
    · exact absurd (drive_still e _) ne
    replace h2 : Tied R L me s' _ _ := ⟨h2, h.2.round (O := O) (dec := dec)⟩
    rw [Party.drive] at ne ⊢
    rw [drive, Option.mem_def.1 ey, Option.bind_some]
    generalize Party.round O H E Ends dec assemble (ids me) c xs = r at *
    obtain ⟨e', c', xs'⟩ := r
    cases e' <;> cases e <;> first | exact h1.elim | exact drive_spec S C me n s' c' xs' h2 ne | exact ⟨_, rfl, h1, h2⟩
theorem rel_mapM {α β : Type} {P : α → β → Prop} (f : ℕ → Option α) (g : ℕ → Option β) : ∀ (l : List ℕ), (∀ i ∈ l, Option.Rel P (f i) (g i)) →
    ∀ ys, l.mapM g = some ys → ∃ xs, l.mapM f = some xs ∧ List.Forall₂ P xs ys
  | [], _, ys, e => ⟨[], rfl, by cases e; exact .nil⟩
  | i :: l, h, ys, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨y, ey, ys', e', rfl⟩ := e
    obtain ⟨xs, e1, e2⟩ := rel_mapM f g l (fun j hj => h j (by simp [hj])) ys' e'
    have := h i (by simp)
    rw [ey] at this
    generalize f i = w at this
    cases this with
    | some p => exact ⟨_, ⟨_, rfl, xs, e1, rfl⟩, .cons p e2⟩
omit [gyre.Ext] in
theorem mapM_mem {α : Type} {f : ℕ → Option α} : ∀ {l : List ℕ} {r}, l.mapM f = some r → ∀ {i}, i ∈ l → ∃ b, f i = some b
  | a :: l, r, e, i, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨b, eb, t, et, -⟩ := e
    exact (List.mem_cons.1 hi).elim (fun q => ⟨b, q ▸ eb⟩) (mapM_mem et)
theorem start_spec (S : Simulates O R) (C : Leads O dec L) (B : Books) (Q : Records O) (me task x link fresh held h here c xs) (ht : TaskIs task x)
    (hh : ∀ i ∈ here, Option.Rel ShareIs (held i) (h i)) (hl : ∀ i ∈ here, ∀ s ∈ h i, s.link = seeds link i)
    (e : Party.start O x (ids me) (seeds link) (seeds fresh) h here = some (c, xs)) :
    ∃ s ∈ start me task link fresh held here, Tied R L me s c xs := by
  have own : Own (ids me) c xs := by
    simp only [Party.start, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨c', ec, l, el, e⟩ := e
    obtain _ | ⟨a, l⟩ := l
    · cases e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨here, Party.within_lead ec fun i hs hi => by_contra fun no => ?_, fun i hi => ?_⟩
    · obtain ⟨lt, ej⟩ := Party.upTo_get (show i ∈ Party.upTo x.who.keys.length from hi)
      have ej : x.who.all[i - 1]? = some i := by
        show (Party.upTo x.who.keys.length)[i - 1]? = some i
        rw [List.getElem?_eq_getElem lt, ej]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, ej, Option.map_some, Option.getD_some, if_neg no] at hs
      cases hs
    · obtain ⟨b, eb⟩ := mapM_mem el hi
      dsimp only
      rw [eb, Option.getD_some]
      rw [if_pos hi] at eb
      exact Party.lists_join eb
  suffices ∃ s ∈ start me task link fresh held here, Holding R L s c xs from this.imp fun _ h => ⟨h.1, h.2, own⟩
  have all : x.who.all = Party.upTo task.committee.keys.val.length := by rw [ht.who]; simp [Party.Committee.all, committee, strings]
  have few : task.committee.keys.val.length < 2 ^ 31 := ht.small.1.1
  generalize hy : (fun i : ℕ => if i ∉ here then none else (pick fun u : U32 => u.val = i).bind fun u =>
    (got (member.Member.join (me i) task u (link i) (heldAs (held i)) (fresh i))).join) = y
  simp only [Party.start, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  generalize hw : (fun i : ℕ => if i ∈ here then Party.join O (ids me i) x i (seeds link i) (h i) (seeds fresh i) else none) = w at e
  simp only [congrFun hw] at e
  obtain ⟨c', ec, l, el, e⟩ := e
  have one : ∀ i, Option.Rel (fun a b => (R true a.1 b.1 ∧ b.1.stored = none) ∧ bytes a.2.val = b.2) (y i) (w i) := fun i => by
    by_cases hi : i ∈ here; swap
    · rw [← hy, ← hw]; simp only [hi, not_false_eq_true, if_true, if_false]; exact .none
    have ia : i ∈ x.who.all := by
      obtain ⟨b, eb⟩ := mapM_mem el hi
      rw [← hw] at eb; simp only [hi, if_true, Party.join] at eb
      split_ifs at eb with q; exact q.2.1
    obtain ⟨u, eu, rfl⟩ := pick_some (held_u32 i (by have := (Party.mem_upTo.1 (all ▸ ia)).2; omega))
    obtain ⟨r, er, hr⟩ := got_spec (S.join (me u.val) task x u (link u.val) (held u.val) _ (fresh u.val) ht (hh _ hi))
    rw [← hy, ← hw]; simp only [hi, not_true, if_true, if_false, eu, er, Option.bind_some, Option.join_some]
    change Option.Rel _ r (Party.joinOwn O (ids me u.val) x u.val (seeds link u.val) (h u.val) (seeds fresh u.val)) at hr
    rw [Party.joinOwn_eq (hl _ hi)] at hr
    have st : ∀ b ∈ Party.join O (ids me u.val) x u.val (seeds link u.val) (h u.val) (seeds fresh u.val), b.1.stored = none := by
      intro b hb; simp only [Party.join] at hb; split_ifs at hb <;> cases hb; rfl
    generalize Party.join O _ _ _ _ _ _ = w at hr st
    cases hr with
    | none => exact .none
    | some p => exact .some ⟨⟨p.1, st _ rfl⟩, p.2⟩
  obtain ⟨l', el', rel⟩ := rel_mapM y w _ (fun i _ => one i) l el
  have valid : x.Valid O := by_contra fun v => by simp [Party.lead, v] at ec
  obtain ⟨rc, erc, hrc⟩ := got_spec ((Q.2.2.2.1 task.committee ht.small.1).2.2 (ht.who ▸ valid.1))
  obtain ⟨b, eb, named, bound, hb⟩ := got_spec (B.1 rc task.committee.keys.len task.committee.f (by
    have := valid.1.2.2.2.1; rw [ht.who] at this; simpa [committee, strings] using this))
  obtain ⟨v, ev, hv⟩ := pick_some (P := fun v : Slice (Option (alloc.vec.Vec U8)) => v.val =
    (Party.upTo task.committee.keys.val.length).map fun i => (y i).map (·.2)) 
    ((vec_of _ (by have := @usize_big; rw [List.length_map, Party.upTo, List.length_range']; omega)).elim fun v e => ⟨v.deref, (deref_val v).trans e⟩)
  have bk : book b = ⟨x.who.all.map fun _ => false, x.who.all.map fun _ => false, x.who.all.map fun _ => false, []⟩ := by rw [hb, all]; simp [Party.upTo]
  obtain ⟨r, er, hr⟩ := got_spec (C.new task x b v ht)
  have hel : v.val.map (·.map (bytes ·.val)) = x.who.all.map fun i => (w i).map (·.2) := by
    rw [hv, ← all, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have := one i
    simp only [Function.comp_def]
    generalize y i = a at this; generalize w i = b at this
    cases this with
    | none => rfl
    | some p => exact congrArg some p.2
  replace hr := hr.1 ⟨by rw [named, hrc, ht.who], by rw [bound, ht.who]; rfl, by rw [bk]; simp [Party.Book.Fits, Party.Committee.all, Party.upTo]⟩
  rw [bk, hel, ec] at hr
  cases hr with
  | some hc =>
  cases rel with
  | nil => cases e
  | @cons a a' t t' p q =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨⟨_, fun i => ((y i).getD a).1, fun _ => none⟩, ?_, hc, fun i => ?_⟩
    · simp only [start, congrFun hy, erc, eb, ev, er, el', Option.bind_eq_bind, Option.bind_some, Option.join_some, Option.mem_def]
    · have : R true ((y i).getD a).1 ((w i).getD a').1 ∧ ((w i).getD a').1.stored = none := by
        have := one i
        generalize y i = b at this; generalize w i = b' at this
        cases this with
        | none => exact p.1
        | some r => exact r.1
      exact ⟨by rw [← this.2]; exact this.1, by rw [this.2]; nofun⟩
theorem ask_spec (S : Simulates O R) (C : Leads O dec L) (Q : Records O) (me s c xs) (ctx m : Slice U8) (h : Tied R L me s c xs) (room : c.Roomy)
    (hc : ctx.val.length ≤ 255) (hm : m.val.length < 2 ^ 31) : let r := c.sign O (Party.formatted (bytes ctx.val) (bytes m.val)) [] []
    ∃ y ∈ ask s ctx m, y.1 = r.1 ∧ Tied R L me y.2 r.2 fun i => (xs i).approve O (bytes ctx.val) (bytes m.val) := by
  obtain ⟨h, T, t1, t2⟩ := h
  obtain ⟨r, er, hr⟩ := got_spec (Q.2.2.2.2.2.2.1 ctx m (by omega))
  rw [if_pos hc] at hr
  obtain ⟨M, rfl, eM⟩ := Option.map_eq_some_iff.1 hr
  have new : ∀ α, (Slice.new α).val = [] := fun _ => rfl
  have len : M.val.length < 2 ^ 32 := by rw [← bytes_length, eM]; simp [Party.formatted, bytes_length]; omega
  obtain ⟨y, ey, h1, h2⟩ := got_spec (C.sign _ _ M.deref (.new _) (.new _) h.1 room (by rw [deref_val, new]; simp; omega))
  simp only [deref_val, eM, new] at h1 h2
  have all : ∀ i, (got (approveOwn (s.xs i) ctx m)).isSome := fun i => by
    obtain ⟨z, ez, -⟩ := got_spec (S.own true _ _ ctx m (h.2 i).1 (by omega)); rw [ez]; rfl
  refine ⟨(y.1, ⟨y.2, fun i => ((got (approveOwn (s.xs i) ctx m)).map (·.2)).getD (s.xs i), s.disk⟩),
    by simp only [ask, er, ey, guard, if_pos all, Option.bind_eq_bind, Option.join_some, Option.bind_some, Option.pure_def]; rfl,
    h1, ⟨h2, fun i => ⟨?_, (h.2 i).2⟩⟩, T, t1.sign _ _ _, t2⟩
  obtain ⟨z, ez, -, hz⟩ := got_spec (S.own true _ _ ctx m (h.2 i).1 (by omega))
  simp only [ez, Option.map_some, Option.getD_some]; exact hz
theorem runs (M : Members O) (C : Coordinates O) (B : Books) (Q : Records O) : Runs O := by
  obtain ⟨R, S⟩ := M; obtain ⟨dec, hd, L, C⟩ := C
  exact ⟨dec, Party.Main.keeps dec hd, ⟨L, C⟩, Tied R L, start_spec S C B Q, drive_spec S C, ask_spec S C Q, fun _ _ _ _ i h => (h.1.2 i).2,
    fun _ _ _ _ h many => ⟨got_spec (C.gifts _ _ h.1.1 many), fun r hr => by
      obtain ⟨p, ep, hp⟩ := got_spec (C.erasure _ _ r h.1.1 hr)
      rw [if_pos many] at hp
      obtain ⟨v, rfl, ev⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨v, by rw [ep]; rfl, ev⟩⟩⟩
theorem event_next {e : coordinator.Event} {m : Party.Event} (h : EventIs e m) (h' : EventIs e .next) : m = .next := by
  cases e <;> cases m <;> first | rfl | exact h.elim | exact h'.elim
theorem generates (h : Runs O) : Generates O := by
  obtain ⟨dec, hd, -, T, F⟩ := h
  refine ⟨dec, fun me task x link fresh here => ?_⟩
  intro id l f ht hO kind hC
  obtain ⟨c, xs, st, li, h⟩ := Party.Main.generates O H E Ends dec assemble x id l f here hO hd kind hC
  obtain ⟨s, es, ts⟩ := F.start me task x link fresh (fun _ => none) _ here c xs ht (fun _ _ => .none) (fun _ _ => nofun) st
  refine ⟨c, xs, st, li, s, es, fun head => (h head).imp_right fun ⟨n, ln, h⟩ => ⟨n, ln, ?_⟩⟩
  have go := F.drive me n s c xs ts
  revert h
  cases (Circuit.keyPrepare fun t => Party.clear O x l f c.batch (2944 + t)).run.2 with
  | none => exact fun h => (go (by rw [h]; nofun)).imp fun y hy => ⟨hy.1, h ▸ hy.2.1⟩
  | some k =>
    dsimp only
    split_ifs
    · rintro ⟨ne, g, g1, g2, ⟨P, p1, p2⟩, g3⟩
      obtain ⟨y, ey, y1, y2⟩ := go ne
      refine ⟨y, ey, fun q => ne (event_next y1 q), g, g1, g2, ⟨P, p1, fun i hi => ?_⟩, fun w => ?_⟩
      swap
      · obtain ⟨rs, e⟩ := g3 w; exact ⟨rs, e ▸ y1⟩
      obtain ⟨a, ea, e⟩ := Option.map_eq_some_iff.1 (p2 i hi)
      exact e ▸ F.shares _ _ _ _ i y2 a ea
    · exact fun h => (go (by rw [h]; nofun)).imp fun y hy => ⟨hy.1, h ▸ hy.2.1⟩
theorem signs (h : Runs O) : Signs O := by
  obtain ⟨dec, hd, -, T, F⟩ := h
  refine ⟨dec, fun me task x link fresh held here g κ k P ctx m => ?_⟩
  intro id l f h ht hO kind sh hC hh hc hm hk hf hP
  obtain ⟨c, xs, st, li, q⟩ := Party.Main.signs O H E Ends dec assemble x id l f here g κ k P (bytes ctx.val) (bytes m.val) hO hd kind sh hC
    (by rwa [bytes_length]) (by rwa [bytes_length]) hk hf hP
  obtain ⟨s, es, ts⟩ := F.start me task x link fresh held _ here c xs ht hh (fun _ _ _ e => by cases e; rfl) st
  refine ⟨c, xs, st, li, s, es, fun head => (q head).imp_right fun ⟨n, ln, q1, q2, q3, q4⟩ => ⟨n, ln, ?_⟩⟩
  obtain ⟨y, ey, y1, y2⟩ := F.drive me n s c xs ts (by rw [q1]; nofun)
  obtain ⟨z, ez, z1, z2⟩ := F.ask _ _ _ _ ctx m y2 q2 hc hm
  refine ⟨y, ey, q1 ▸ y1, z, ez, z1 ▸ q3, fun ne => (q4 ne).imp fun n' ⟨ln', q⟩ => ⟨ln', ?_⟩⟩
  have go := F.drive me n' _ _ _ z2
  revert q
  generalize hw : List.findSome? _ _ = w
  rcases w with _ | ⟨σ, w1⟩
  · exact fun q => (go (by rw [q]; nofun)).imp fun e he => ⟨he.1, q ▸ he.2.1⟩
  · rintro ⟨acc, t, lt, q⟩
    exact (go (by rw [q]; cases assemble _ _ _ _ <;> nofun)).imp fun e he => ⟨he.1, acc, ⟨t, lt, q ▸ he.2.1⟩, fun hb => by
      obtain ⟨r, hr, hy⟩ := List.exists_of_findSome?_eq_some hw
      obtain ⟨b, -, hb'⟩ := List.mem_filterMap.1 hr
      have := ht.sharing
      rw [sh] at this
      generalize task.sharing = a at this
      cases this with
      | some e => exact signed_verifies x e.1 hk hf hb' hy hb⟩
theorem reshares (h : Runs O) (N : Newcomers O) : Reshares O := by
  obtain ⟨dec, -, -, T, F⟩ := h
  refine ⟨dec, fun me task x link fresh held here g next P => ?_⟩
  intro id l f old ht hO kind sh tg hC hh hP reach
  obtain ⟨c, xs, st, li, q⟩ := Party.Main.reshares O H E Ends dec assemble x id l f here g next P hO kind sh tg hC hP reach
  obtain ⟨s, es, ts⟩ := F.start me task x link fresh held _ here c xs ht hh (fun _ _ _ e => by cases e; rfl) st
  refine ⟨c, xs, st, li, s, es, fun head wk => ?_⟩
  obtain ⟨q1, ⟨-, many⟩, q2, ⟨Q, q3, q4⟩, q5⟩ := q head wk
  obtain ⟨e, ee, e1, e2⟩ := F.drive me 4 s c xs ts (by rw [q1]; nofun)
  obtain ⟨⟨out, eo, ho⟩, er⟩ := F.gifts _ _ _ _ e2 many
  refine ⟨e, ee, q1 ▸ e1, out, eo, by rw [← q2, ← ho, deliveries, List.map_map]; rfl, ⟨Q, q3, fun a ha you key hedge k1 k2 k3 => ?_⟩,
    fun rs hr => ?_⟩
  · obtain ⟨r, er, z, hz, m⟩ := got_spec ((N task x ht).1 you a.1 key none none a.2.deref hedge .none)
    rw [deref_val] at hz
    rw [(q4 (a.1.val, bytes a.2.val) (ho ▸ List.mem_map_of_mem ha) _ _ k1 k2 k3 z).1 hz] at m
    cases r with
    | Ok b => exact ⟨b, er, m⟩
    | Err _ => exact m.elim
  · have len : rs.val.length = next.keys.length := by rw [← hr.length_eq]; simp [Party.Committee.all, Party.upTo]
    have few : next.keys.length ≤ 128 := (hC.valid.2.2.1 next tg).1.2.2.2.1
    have each : ∀ j ∈ next.all, ∃ h : j - 1 < rs.val.length, next.signed O j "gyre/stored" _ (bytes rs.val[j - 1].val) ∧
        rs.val[j - 1].val.length = Party.sigBytes := fun j hj => by
      obtain ⟨lt, ej⟩ := Party.upTo_get (show j ∈ Party.upTo next.keys.length from hj)
      have := (List.forall₂_iff_get.1 hr).2 (j - 1) lt (hr.length_eq ▸ lt)
      rw [show next.all.get ⟨j - 1, lt⟩ = j from ej] at this
      exact ⟨hr.length_eq ▸ lt, this⟩
    have sum := List.sum_le_card_nsmul (rs.val.map (·.val.length)) 4627 fun n hn => by
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hn
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hσ
      exact ((List.forall₂_iff_get.1 hr).2 k (hr.length_eq ▸ hk) hk).2.le
    rw [List.length_map, smul_eq_mul] at sum
    obtain ⟨p, ep, hp⟩ := er rs (by omega)
    have same : next.all.map (fun j => (rs.val.map (bytes ·.val)).getD (j - 1) []) = rs.val.map (bytes ·.val) :=
      List.ext_getElem (by simp [Party.Committee.all, Party.upTo, len]) fun k h1 h2 => by
        simp only [Party.Committee.all, Party.upTo, List.getElem_map, List.getElem_range', one_mul, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem _ _ h2, List.getElem_map]
    have may := q5 (fun j => (rs.val.map (bytes ·.val)).getD (j - 1) []) fun j hj => by
      obtain ⟨lt, a, b⟩ := each j hj
      rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, bytes_length]; exact ⟨a, b⟩
    refine ⟨p, ep, fun i a ⟨h, eh, rel⟩ => ?_⟩
    cases eh
    obtain ⟨r, er, hr⟩ := got_spec ((N task x ht).2.1 a _ p.deref rel)
    rw [er, hr.2 (by rw [deref_val, hp, ← same]; exact may i)]
end Refine.Gyre.Run
