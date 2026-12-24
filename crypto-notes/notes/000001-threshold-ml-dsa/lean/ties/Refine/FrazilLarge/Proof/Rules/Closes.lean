import Refine.FrazilLarge.Proof.Rules
import Refine.FrazilLarge.Proof.Party
/-! # Closed lists, and the calls of the code -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical Rule
open frazil_large.list (Signer)
open frazil_large.party (Party)
open Common (Bytes)
open Refine.Frazil (Ident)
variable {m m' : Memory} {seen : List Bytes} {log : List Event} {b : Bytes} {s : Signer}

def Old (m : Memory) (n : Ident) : Prop := ∃ o ∈ m.lists, o.label = n
def New (t : List Event) (n : Ident) : Prop := ∃ S μ l k, Event.listed n S μ l k ∈ t
theorem Old.more {n} (h : Old m n) (l : m.lists.Sublist m'.lists) : Old m' n := let ⟨o, a, c⟩ := h; ⟨o, l.subset a, c⟩
theorem showings_old {p} : ∀ n m b, ∀ e ∈ showings p n m b, Old m e.coin
  | 0, _, _ => by simp [showings]
  | n + 1, m, b => by
    unfold showings
    split
    · simp
    · rcases c : m.entry p b with _ | x
      · simp
      · intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
          exact ⟨y.2, List.mem_of_getElem? (list_at (Option.filter_eq_some_iff.1 (Option.mem_toList.1 hy)).1), rfl⟩
        · exact (showings_old n _ _ e he).more (entry_lists c)
theorem answer_old {p j A kind x} (fit : ∀ o ∈ m.lists, FitList p j o) (e : m.answer s A kind b = some x) : let t := answered s m A kind b
    (∀ y ∈ t, Old m y.coin ∨ New t y.coin) ∧ ∀ o ∈ x.2.lists, Old m o.label ∨ New t o.label := by
  have same : ∀ o ∈ m.lists, Old m o.label := fun o h => ⟨o, h, rfl⟩
  unfold Memory.answer at e
  unfold answered
  rcases l : m.list b with _ | ⟨i, o⟩ <;> simp only [l] at e ⊢
  · cases e
    split
    · exact ⟨by simp, fun o h => .inl (same o h)⟩
    · rcases A with _ | A
      · exact ⟨by simp, fun o h => .inl (same o h)⟩
      · rcases c : m.start { s with loads := m.loads } A b with _ | x
        · simpa [c, Except.toOption] using fun o h => .inl (same o h)
        · obtain ⟨o, _, _, e, -⟩ := start_ok (seen := []) (log := []) c
          simp only [c, Except.toOption, e, Option.bind_some, List.getLast?_concat, Option.toList, List.map_cons, List.map_nil, Option.elim]
          refine ⟨fun y hy => .inr (by obtain rfl := List.mem_singleton.1 hy; exact ⟨_, _, _, _, hy⟩), fun y hy => ?_⟩
          rcases List.mem_append.1 hy with hy | hy
          · exact .inl (same y hy)
          · obtain rfl := List.mem_singleton.1 hy
            exact .inr ⟨_, _, _, _, List.mem_singleton.2 rfl⟩
  · have mo := List.mem_of_getElem? (list_at l)
    have shut : ∀ y ∈ (m.close i).lists, Old m y.label := fun y h => same y ((List.eraseIdx_sublist ..).subset h)
    by_cases k0 : kind = 0
    · simp only [k0, if_true] at e ⊢
      cases e
      exact ⟨by simp, fun y h => .inl (shut y h)⟩
    simp only [k0, if_false] at e ⊢
    obtain ⟨y, r, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [r]
    rcases y with _ | y
    · exact ⟨by simp, fun y h => .inl (shut y h)⟩
    have lab : y.1.label = o.label := by
      split at r
      · exact congrArg Row.n (number_row r (fit o mo).positions.1).2.2
      · obtain ⟨c, d, -⟩ := sends_row (show _ ∨ _ by split at r; exacts [.inl r, .inr r])
        exact congrArg Row.n d
    refine ⟨fun z hz => .inl ⟨o, mo, ?_⟩, fun z hz => .inl ?_⟩
    · dsimp only at hz
      split at hz
      · obtain rfl := List.mem_singleton.1 hz; rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; rfl
    · dsimp only at hz
      split at hz
      · exact shut z hz
      · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
        exacts [same z hz, ⟨o, mo, lab.symm⟩]
theorem closes_holds : Closes := by
  refine ⟨fun p m len b o h => by simpa using (List.mem_filter.1 h).2, fun p m b x i o e k l => ?_, fun s m A kind b e m' i o h l => ?_,
    fun s m seen log h => ⟨by simpa [st, rowOf, Function.comp_def] using h.ok.1.inv.apart, fun n S μ l k was gone γ t m' c => ?_⟩⟩
  · unfold Memory.entry at e
    dsimp only at e
    split_ifs at e <;> cases e <;> first | omega | (simp only [l]; rfl)
  · unfold Memory.answer at h
    simp only [l] at h
    split at h
    · cases h; rfl
    · obtain ⟨y, -, z⟩ := Option.map_eq_some_iff.1 h
      rcases y with _ | y <;> cases z
      rfl
  · have old {x} (z : Old m x) : x ≠ n := fun e => let ⟨o, a, c⟩ := z; gone o a (c.trans e)
    have sub (u : m'.lists.Sublist m.lists) : ∀ o ∈ m'.lists, o.label ≠ n := fun o z => gone o (u.subset z)
    cases c with
    | salt b => exact ⟨fun e z => old (showings_old _ _ _ e z), sub (settle_lists ..)⟩
    | take => exact ⟨by simp, gone⟩
    | withdraw => exact ⟨by simp, by simp [Memory.sweep]⟩
    | discard => exact ⟨by simp, by simp⟩
    | pass made _ e =>
      refine ⟨by simp, ?_⟩
      unfold Holding at e
      split at e <;> obtain ⟨_, rfl, -⟩ := e <;> exact gone
    | sign A b x e =>
      have g := (h.ok.1.call h.ok.2 (.sign A b x e) (by simp)).inv.good.coins
      have new {y} (z : New (events s m A b) y) : y ≠ n := by
        rintro rfl
        obtain ⟨_, _, _, _, z⟩ := z
        rw [List.filterMap_append, List.nodup_append] at g
        exact g.2.2 y (List.mem_filterMap.2 ⟨_, was, rfl⟩) y (List.mem_filterMap.2 ⟨_, z, rfl⟩) rfl
      have u := settle_lists (p := s.share.group.profile) 1024 m b
      have v := showings_old (p := s.share.group.profile) 1024 m b
      unfold Memory.sign at e
      unfold events at new ⊢
      rcases c : m.settle s.share.group.profile 1024 b with ⟨_ | _ | ⟨kind, r⟩, m₁⟩ <;> rw [c] at u e new <;> simp only at e new ⊢
      · cases e; exact ⟨fun y z => old (v y (by simpa using z)), sub u⟩
      · cases e; exact ⟨fun y z => old (v y (by simpa using z)), sub u⟩
      · split at e <;> rename_i z
        · cases e; exact ⟨fun y w => old (v y (by simpa [z] using w)), sub u⟩
        · obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
          obtain ⟨a, d⟩ := answer_old (fun o ho => h.ok.2 o (u.subset ho)) e'
          rw [if_neg z] at new ⊢
          have f {w} (q : Old m₁ w ∨ New (answered s m₁ A kind.val r) w) : w ≠ n :=
            q.elim (fun q => old (q.more u)) fun ⟨_, _, _, _, q⟩ => new ⟨_, _, _, _, List.mem_append_right _ q⟩
          exact ⟨fun w q => (List.mem_append.1 q).elim (fun q => old (v w q)) fun q => f (a w q), fun o q => f (d o q)⟩
theorem overlaps_holds : Overlaps := by
  intro p h few
  obtain ⟨x, e, -, r⟩ := h.row
  rw [if_neg (by simp [few])] at r
  rw [r]
  generalize p.terms.n.val = n, p.terms.f.val = f at e
  unfold table at e
  split at e <;> cases e <;> decide

theorem lives_holds [X : frazil.Ext] : Lives := by
  intro R
  refine ⟨fun sh k P a c e => ?_, fun s P seen log fit es life => ?_⟩
  · obtain ⟨-, -, -, -, -, z1, z2, -⟩ := (spec_ok _).1 (e ▸ (starts_holds R).2.1 sh k a c)
    simpa [memory, z1, z2] using Lived.new (s := P.signer) P.signer.loads
  intro On
  have sh : P.signer.share = s.share := by rw [es]
  have step {Q P' : Party} {γ t m} (w : With Q P' m) (q : Q.signer = P.signer) (c : Call s (memory P) γ t m) (new : ∀ x ∈ γ, x ∉ seen) : On P' γ t := by
    have e : P'.signer = { s with loads := P'.signer.loads } := by rw [w.1, q, es]
    have f := w.2.2.memory
    rw [e, w.2.1] at f
    exact ⟨w.2.2, e, w.2.1 ▸ life.more c new f⟩
  have still {P' : Party} (f : FitParty P') (e : P'.signer = P.signer) (z : memory P' = memory P) : On P' none [] :=
    ⟨f, by rw [e, ← es], by simpa [z] using life⟩
  obtain ⟨s1, s2, s3⟩ := signing_holds R P fit
  obtain ⟨j1, j2⟩ := joins_holds R P fit
  refine ⟨fun A b z => ?_, fun fresh b => ?_, fun b => ?_, spec_mono s1 fun _ w => step w rfl .withdraw (by simp),
    spec_mono s2 fun _ w => step w rfl (.discard _) (by simp), ?_, fun fresh b u ret => ?_, fun fresh b => ?_⟩
  · obtain ⟨x, z⟩ := Option.isSome_iff_exists.1 z
    exact spec_mono (s3 A b x.1 x.2 (by rw [es]; exact z)) fun ⟨_, _⟩ ⟨_, w⟩ => step w rfl (.sign A _ x z) (by simp)
  · refine spec_mono (j1 fresh b) fun ⟨_, P'⟩ z => ?_
    simp only [uncurry'_pair, sh] at z ⊢
    split at z
    · obtain ⟨_, -, z⟩ := z
      split at z
      · exact step z.2 rfl (.salt _) (by simp)
      · obtain ⟨_, -, -, -, w⟩ := z; exact step w rfl (.salt _) (by simp)
    · exact step z.2 rfl (.salt _) (by simp)
  · refine spec_mono (takes_holds R.words P b fit) fun ⟨_, P'⟩ z => ?_
    simp only [uncurry'_pair] at z ⊢
    split at z
    · exact z.2 ▸ still fit rfl rfl
    · rename_i i h e
      split at z
      · obtain ⟨-, h', t, w⟩ := z
        obtain ⟨j, -, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, e, q⟩ := Option.map_eq_some_iff.1 e
        cases q
        exact step w rfl (.take _ _ _ _ e t) (by simp)
      · exact z.2 ▸ still fit rfl rfl
  · obtain ⟨f₀, e, -⟩ := rounds_holds R P (.new _) (.repeat _ 0#u8) fit
    exact e ▸ (spec_ok _).2 (still ⟨f₀.signer, f₀.memory, nofun⟩ rfl rfl)
  · have j2 := j2 fresh b u
    split at j2
    · exact spec_mono j2 fun ⟨_, _⟩ z => z.2 ▸ still fit rfl rfl
    · rename_i q o seat salt ha
      split at j2
      · exact spec_mono j2 fun ⟨_, _⟩ z => still z.2.2 (by rw [z.2.1]) (by rw [z.2.1]; rfl)
      · rename_i ring hw
        obtain ⟨x, e⟩ := ret _ _ _ _ _ ha (spending_ok hw)
        refine spec_mono (j2 x e) fun ⟨_, P'⟩ ⟨f, z⟩ => ?_
        split at z
        · exact still f (by rw [z.2.1]) (by rw [z.2.1]; rfl)
        · exact still f (by rw [z.2]) (by rw [z.2]; rfl)
  · obtain ⟨f₀, -, r1, r2⟩ := rounds_holds R P b fresh fit
    refine ⟨fun w => spec_mono (r1 w) fun ⟨_, _⟩ z => z.2 ▸ still fit rfl rfl, fun B w x B' e => ?_⟩
    have r2 := r2 B w x B' e
    refine ⟨fun n => ?_, ?_⟩
    · rcases x with (_ | out) | _
      · exact absurd rfl n
      · exact spec_mono r2 fun ⟨_, _⟩ z => still z.2.2 (by rw [z.2.1]) (by rw [z.2.1]; rfl)
      · exact spec_mono r2 fun ⟨_, _⟩ z => z.2 ▸ still f₀ rfl rfl
    · rintro made rfl e'
      have r2 := r2 _ e'
      dsimp only at r2
      split
      · rw [if_pos ‹_›] at r2
        exact spec_mono r2 fun ⟨_, _⟩ z => z.2 ▸ still f₀ rfl rfl
      rw [if_neg ‹_›] at r2
      intro fm z new
      obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 z
      exact spec_mono (r2 (sh ▸ fm) y z) fun ⟨_, _⟩ ⟨_, m, hm, w⟩ => step w rfl (.pass made m hm) (by simpa using new)

end Refine.FrazilLarge.Holder
