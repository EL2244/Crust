import Refine.Gyre.Statement.Naming
import Refine.Gyre.Proof.Border
import Refine.Gyre.Proof.Wire
import Gyre.Party.Main
import Gyre.Party.Proof.Lists
import Gyre.Party.Proof.Owns
/-! # The states of the code stand beside states that the specification meets -/
noncomputable section
namespace Refine.Gyre.Naming
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common gyre Rust
open _root_.Gyre Run
variable [Ext] {O : Party.Oracles} {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))}
  {R : Bool → member.Member → Party.Member → Prop} {L : coordinator.Coordinator → Party.Lead → Prop}
  {C : List ℕ} {x : Party.Task} {me : ℕ → task.Identity} {link fresh : ℕ → Array U8 64#usize}

omit [gyre.Ext] in
theorem at_ok {α : Type} {r : Result α} {P : α → Prop} {a : α} (h : r ⦃ P ⦄) (e : r = .ok a) : P a := by
  rw [e] at h; exact (spec_ok _).1 h
theorem answered (S : Simulates O R) {id m y b r m'} (h : R true m { y with stored := none }) (hl : y.Lists (identity id []))
    (a : Answered id m b r m') :
    let s := Party.respond O H E Ends (identity id []) y (bytes b.val)
    (∀ w ∈ r, w ∈ s.1) ∧ R true m' { s.2 with stored := none } ∧ s.2.Lists (identity id []) := by
  obtain ⟨o, m₁, _, s, e1, kind, e2, rfl⟩ := a
  have hl' : Party.Member.Lists { y with stored := none } (identity id []) := hl
  obtain ⟨h1, h2⟩ := at_ok (S.step true m _ (some id) b h nofun) e1
  rw [Option.map_some, Party.stepOwn_some hl'] at h1 h2
  obtain rfl | ⟨held, g, rfl, hg⟩ := kind
  · obtain ⟨rfl, h4⟩ := at_ok (S.damaged.2 true m₁ _ h2) e2
    refine ⟨fun w hw => ?_, h4, hl'.step _ _⟩
    simp only [Party.respond, List.mem_append, Option.mem_toList]
    exact .inl (h1 ▸ hw)
  obtain ⟨h3, h4⟩ := at_ok (S.take true m₁ _ held g h2 hg) e2
  refine ⟨fun w hw => ?_, h4, hl'.step _ _⟩
  simp only [Party.respond, List.mem_append, Option.mem_toList]
  simp only [Party.Member.takeShare] at h3
  cases s with
  | none => exact .inl (h1 ▸ hw)
  | some a =>
    obtain rfl := Option.some.inj hw
    split_ifs at h3
    · cases h3
    · generalize Party.Member.stored _ = z at h3 ⊢
      cases h3 with | some e => exact .inr (congrArg some e.2.symm)
theorem sent (K : Leads O dec L) {c d out} (h : L c d) (room : Room d) (e : coordinator.Coordinator.outgoing c = .ok out) {a} (ha : a ∈ out.val) :
    (a.1.val, bytes a.2.val) ∈ d.outgoing :=
  at_ok (K.outgoing c d h room) e ▸ List.mem_map_of_mem (f := fun a : U32 × alloc.vec.Vec U8 => (a.1.val, bytes a.2.val)) ha
theorem beside (S : Simulates O R) (K : Leads O dec L) (fair : ∀ d ys, Party.Meets O H E Ends dec assemble C x (ids me) (seeds link) (seeds fresh) d ys →
    d.book.Fair C x) (few : C.length ≤ x.who.f) {c xs d ys} (h : Reached O dec C x me link fresh c xs d ys) :
    (L c d ∧ c.book.f.val = x.who.f) ∧ (∀ i ∉ C, ∀ m ∈ xs i, R true m { ys i with stored := none } ∧ (ys i).Lists (ids me i)) ∧
      Party.Meets O H E Ends dec assemble C x (ids me) (seeds link) (seeds fresh) d ys := by
  induction h with
  | start task held h P b hellos c xs d ys ht hh hb deg on joined made hd hy =>
    have q := at_ok (K.new task x b hellos ht) made
    have s : Serves O b x := by_contra fun n => nomatch q.2 n
    have bf : c.book.f.val = x.who.f := by rw [(at_ok (K.begins task x b hellos ht) made c rfl).2]; exact s.2.1
    replace q := q.1 s
    have one : ∀ i ∉ C, ∀ m ∈ xs i, ∃ v, (∀ w ∈ hellos.val.getD (i - 1) none, w = v) ∧ R true m { ys i with stored := none } ∧
        Party.join O (ids me i) x i (seeds link i) (h i) (seeds fresh i) = some (ys i, bytes v.val) := fun i hi m hm => by
      obtain ⟨u, v, rfl, e, same⟩ := (joined i hi).2 m hm
      have r := at_ok (S.join (me u.val) task x u (link u.val) (held u.val) _ (fresh u.val) ht (hh _ hi)) e
      change Option.Rel _ _ (Party.joinOwn O (ids me u.val) x u.val (seeds link u.val) (h u.val) (seeds fresh u.val)) at r
      have own : ∀ s ∈ h u.val, s.link = seeds link u.val := by
        generalize ew : Party.joinOwn O _ _ _ _ _ _ = w at r
        cases r; exact Party.joinOwn_some ew
      rw [Party.joinOwn_eq own] at r
      have st : ∀ b ∈ Party.join O (ids me u.val) x u.val (seeds link u.val) (h u.val) (seeds fresh u.val), b.1.stored = none := by
        intro b hb; simp only [Party.join] at hb; split_ifs at hb <;> cases hb; rfl
      have hy := hy u.val
      generalize Party.join O _ _ _ _ _ _ = w at r st hy
      cases r with | @some _ a p =>
      refine ⟨v, same, ?_, by rw [hy a rfl, p.2]⟩
      rw [hy a rfl, ← st a rfl]; exact p.1
    generalize e : Party.lead O x (book b) _ = w at q hd
    cases q with | @some _ d' p =>
    obtain rfl := hd d' rfl
    refine ⟨⟨p, bf⟩, fun i hi m hm => (one i hi m hm).elim fun _ k => ⟨k.2.1, Party.lists_join k.2.2⟩, .start h P _ _ _ _ e hb deg on fun i ia hi w hw => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hw
    have : ∃ v ∈ hellos.val.getD (i - 1) none, bytes v.val = w := by
      rw [List.getD_eq_getElem?_getD]
      cases g : hellos.val[i - 1]? with
      | none => rw [g] at hw; cases hw
      | some o => rw [g] at hw; exact Option.map_eq_some_iff.1 hw
    obtain ⟨v, hv, rfl⟩ := this
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((joined i hi).1 v hv ia)
    obtain ⟨v', same, -, k⟩ := one i hi m hm
    rw [same v hv]; exact k
  | @deliver c xs d ys out a m r m' _ fr room eo ha hi hm ans ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1, fun i hi' z hz => ?_, .deliver _ _ h3 fr hi (sent K h1.1 room eo ha)⟩
    by_cases e : i = a.1.val
    · subst e
      rw [Function.update_self] at hz ⊢
      obtain rfl := Option.some.inj hz
      have := (answered S (h2 _ hi m hm).1 (h2 _ hi m hm).2 ans).2
      rwa [deref_val] at this
    · rw [Function.update_of_ne e] at hz ⊢; exact h2 i hi' z hz
  | @collect c xs d ys out replies rs xs' ys' e c' _ fr room eo short ers each st bd ei ih =>
    obtain ⟨⟨h1, bf⟩, h2, h3⟩ := ih
    rw [← (at_ok ((K.keeps c d h1 room).1 replies short) ei).2] at bf
    refine ⟨⟨ers ▸ (at_ok (K.incoming c d replies h1 room short) ei).2, bf⟩, fun i hi z hz => ?_, .collect rs ys' h3 fr (fun i hi => ?_) st bd⟩
    · rcases each i hi with ⟨e1, e2, -⟩ | ⟨a, ha, rfl, m, hm, r, m', ans, e1, e2, -⟩
      · rw [e2]; exact h2 i hi z (e1 ▸ hz)
      · rw [e1] at hz
        obtain rfl := Option.some.inj hz
        have := (answered S (h2 _ hi m hm).1 (h2 _ hi m hm).2 ans).2
        rw [deref_val] at this
        rw [e2]; exact this
    · rcases each i hi with ⟨-, e2, k⟩ | ⟨a, ha, rfl, m, hm, r, m', ans, -, e2, k⟩
      · exact .inl ⟨e2, k⟩
      · have := (answered S (h2 _ hi m hm).1 (h2 _ hi m hm).2 ans).1
        rw [deref_val] at this
        exact .inr ⟨_, sent K h1 room eo ha, e2, fun b hb => ⟨this b (k b hb).1, (k b hb).2⟩⟩
  | @sign c xs d ys m parties approvals ok c' _ room short e ih =>
    exact ⟨⟨(at_ok (K.sign c d m parties approvals ih.1.1 room short) e).2,
      by rw [(at_ok ((K.keeps c d ih.1.1 room).2 m parties approvals short) e).2]; exact ih.1.2⟩, ih.2.1, .sign _ _ _ ih.2.2⟩
  | @approve c xs d ys i m ctx msg ok m' _ hm short e ih =>
    refine ⟨ih.1, fun j hj z hz => ?_, .approve i _ _ ih.2.2⟩
    by_cases g : j = i
    · subst g
      rw [Function.update_self] at hz ⊢
      obtain rfl := Option.some.inj hz
      exact ⟨(at_ok (S.own true m _ ctx msg (ih.2.1 j hj m hm).1 short) e).2, (ih.2.1 j hj m hm).2.approve _ _⟩
    · rw [Function.update_of_ne g] at hz ⊢; exact ih.2.1 j hj z hz
  | @merge c xs d ys b c' _ hb e ih =>
    have q := at_ok (K.merge c d b ih.1.1) e
    replace q := (q.1 (by_contra fun n => nomatch (q.2 n).1)).2
    have f : d.task.who.f = x.who.f := (K.noted c d ih.1.1).2.2.1.symm.trans ih.1.2
    exact ⟨⟨q.2, by rw [q.1.2.1]; exact ih.1.2⟩, ih.2.1, .rebook _ ih.2.2 (f ▸ (Party.Main.merges C x _ _ few (fair d ys ih.2.2) hb).1)⟩
theorem names (M : Members O) (K : Coordinates O) (B : Books) : Names O := by
  obtain ⟨R, S⟩ := M; obtain ⟨dec, hd, L, K⟩ := K
  refine ⟨dec, hd, L, R, K, S, fun C x me link fresh c xs d ys w few con h => ?_⟩
  have fair := fun d ys => Party.Main.naming O H E Ends dec assemble C x (ids me) (seeds link) (seeds fresh) d ys w few con hd
  obtain ⟨⟨h1, bf⟩, h2, h3⟩ := beside S K fair few h
  have : (book c.book).Fair C x := (K.noted c d h1).1 ▸ fair d ys h3
  refine ⟨h1, fun i hi m hm => (h2 i hi m hm).1, this, fun b ok r hb e => ?_, this.2.1⟩
  rcases e with e | e
  · have q := at_ok (B.2 c.book b) e
    by_cases s : Beside c.book c.book ∧ Beside c.book b
    · rw [(q.1 s).2.2, bf]; exact (Party.Main.merges C x _ _ few this hb).1
    · rw [(q.2 s).2]; exact this
  · have q := at_ok (B.2 b c.book) e
    by_cases s : Beside b b ∧ Beside b c.book
    · rw [(q.1 s).2.2, ← s.2.2.1, bf]; exact (Party.Main.merges C x _ _ few hb this).1
    · rw [(q.2 s).2]; exact hb
end Refine.Gyre.Naming
