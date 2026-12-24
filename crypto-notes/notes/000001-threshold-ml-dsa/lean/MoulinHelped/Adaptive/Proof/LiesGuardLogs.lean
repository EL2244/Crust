import MoulinHelped.Adaptive.Proof.LiesBase
/-! # The logs of sessions of four rounds stay in order -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_pure)
variable {G : Setup} {g : Oracles} {s s' : State G} {cs : List (Crowd G)} {C : Crowd G} {a a' : OnlineRun G} {c : ℕ}

variable (g) in
/-- The log of one run is in order. -/
def InOrder (cs : List (Crowd G)) (a : OnlineRun G) : Prop := ∀ C ∈ cs[a.own.1]?, C.Short a.transcript → ∀ S key K, C.t = .batch S key K →
  ∀ n y, a.log.reverse[n]? = some y → 3 + n ≤ C.at a.transcript ∧ n ≤ 3 ∧ y.1 = C.briefSent g a.party (a.transcript.upto (C.len + (3 + n))) key
theorem inOrder_long (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) : InOrder g cs a := fun _ hC' sh =>
  absurd (Option.some.inj (hC.symm.trans hC') ▸ sh) n
theorem inOrder_nil (e : a.log = []) : InOrder g cs a := fun _ _ _ _ _ _ _ n y hy => by rw [e] at hy; simp at hy

namespace Logs
variable (L : Logs g s cs)
include L
theorem same (runs : s'.runs = s.runs) (side : s'.fast.waits = s.fast.waits) : Logs g s' cs :=
  ⟨runs ▸ L.steps, by rw [runs, side]; exact L.waits⟩
/-- Run c changes. Its log is in order, and fits its transcript if it waits. -/
theorem move (h : s.runs[c]? = some a) (runs : s'.runs = s.runs.set c a') (o : InOrder g cs a')
    (waits : ∀ c' k, (c', k) ∈ s'.fast.waits → (c', k) ∈ s.fast.waits ∧ c' ≠ c ∨
      c' = c ∧ ∀ C ∈ cs[a'.own.1]?, a'.log.length + 2 = C.at a'.transcript) : Logs g s' cs := by
  refine ⟨fun b hb => (List.mem_or_eq_of_mem_set (runs ▸ hb)).elim (L.steps b) fun e => e ▸ o, fun c' k hk b hb => ?_⟩
  rcases waits c' k hk with ⟨hk, ne⟩ | ⟨rfl, e⟩
  · rw [runs, Option.mem_def, List.getElem?_set_ne ne.symm] at hb
    exact L.waits c' k hk b hb
  · rw [runs, Option.mem_def, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1] at hb
    exact Option.some.inj hb ▸ e
end Logs

variable (S : s.Shorts g cs) (L : Logs g s cs)
include S
theorem no_wait (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) (k) : (c, k) ∉ s.fast.waits := fun hk => by
  obtain ⟨b, hb, C', hC', f, -⟩ := S.waits c k hk
  obtain rfl := Option.some.inj (h.symm.trans hb)
  exact n (Option.some.inj (hC'.symm.trans hC) ▸ f.1)
theorem no_wait_end (k) : (s.runs.length, k) ∉ s.fast.waits := fun hk => by
  obtain ⟨b, hb, -⟩ := S.waits _ k hk
  exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hb).1
include L
theorem logs_set (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (own : a'.own.1 = a.own.1) (n : ¬ C.Short a.transcript)
    (n' : ¬ C.Short a'.transcript) (runs : s'.runs = s.runs.set c a') (side : s'.fast = s.fast) : Logs g s' cs :=
  L.move h runs (inOrder_long (own ▸ hC) n') fun _ k hk => .inl ⟨side ▸ hk, fun e => no_wait S h hC n k (e ▸ side ▸ hk)⟩
theorem logs_add (o : InOrder g cs a) (runs : s'.runs = s.runs ++ [a]) (side : s'.fast = s.fast) : Logs g s' cs := by
  refine ⟨fun b hb => (List.mem_append.1 (runs ▸ hb)).elim (L.steps b) fun e => List.mem_singleton.1 e ▸ o, fun c' k hk b hb => ?_⟩
  rw [side] at hk
  obtain ⟨x, hx, -⟩ := S.waits c' k hk
  rw [runs, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1] at hb
  exact L.waits c' k hk b hb
theorem logs_ends (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) (p : PostCommit G (Option ReadyBatch)) :
    Logs g (s.ends g c a p).2 cs := by
  have r := called_runs g s a p
  have e : (s.called g a p).fast = s.fast := dids_side _ s
  unfold State.ends; dsimp only; split
  · rename_i f k _
    exact logs_set S L (a' := { a with wait := some k, log := (f, f.body a.own.2) :: a.log }) h hC rfl n n (by rw [← r]; rfl) e
  · rename_i b _
    exact logs_set S L (a' := a.ready b) h hC rfl n n (by
      show List.modify _ _ _ = _
      rw [r, List.modify_eq_set_getElem?, h]; rfl) e
  · exact L.same r (by rw [e])
omit S
/-- A step of a session of four rounds. -/
theorem logs_briefly {S' key K} (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (ht : C.t = .batch S' key K) (u : C.Under a.transcript)
    (free : ∀ k, (c, k) ∉ s.fast.waits) (len : a.log.length + 3 = C.at a.transcript) {y}
    (hy : s.Briefly g c a (C.brief g a.party a.transcript key) y) : Logs g y.2 cs := by
  have r := called_runs g s a (C.brief g a.party a.transcript key)
  have e : (s.called g a (C.brief g a.party a.transcript key)).fast = s.fast := dids_side _ s
  unfold State.Briefly at hy
  split at hy
  swap
  · subst hy; exact L.same r (by rw [e])
  rename_i f k hd
  obtain ⟨v, _, ⟨pads, notes, extra, m, -, rfl⟩, rfl⟩ := hy
  obtain ⟨rfl, -, h6, -⟩ := Crowd.brief_fly hd
  refine L.move (a' := { a with log := (C.briefSent g a.party a.transcript key, { sum := v }) :: a.log }) h (by rw [← r]; rfl)
    (fun C' hC' sh S₁ key₁ K₁ ht₁ n y hy => ?_) fun c' k' hk => ?_
  · obtain rfl : C = C' := Option.some.inj (hC.symm.trans hC')
    obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht₁)
    rw [List.reverse_cons, List.getElem?_append] at hy
    split_ifs at hy with lt
    · exact L.steps a (List.mem_of_getElem? h) C hC sh _ _ _ ht n y hy
    · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hy
      simp only [List.length_reverse, List.length_singleton] at l lt
      have e : 3 + n = C.at a.transcript := by omega
      refine ⟨e.le, by omega, ?_⟩
      rw [e, Crowd.upto_at u, List.getElem_singleton]
  · rcases List.mem_cons.1 hk with e' | hk
    · cases e'
      refine .inr ⟨rfl, fun C' hC' => ?_⟩
      obtain rfl : C = C' := Option.some.inj (hC.symm.trans hC')
      exact len
    · have hk : (c', k') ∈ s.fast.waits := e ▸ hk
      exact .inl ⟨hk, fun e' => free k' (e' ▸ hk)⟩

variable (T : s.Tidy g cs)
include S T
theorem logs_answer (hG : G.Ok) (wide : Bool → X Vals) {pad : Pad G} (fits : Pad.Fits g pad) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, Logs g r.2 cs := by
  have same {β : Type} {y : β} {s' : State G} (h : Logs g s' cs) : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, Logs g r.2 cs := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h
  have goes {c a p C} {s' : State G} (ha : s'.runs[c]? = some a) (S' : s'.Shorts g cs) (L' : Logs g s' cs) (hC : cs[a.own.1]? = some C)
      (n : ¬ C.Short a.transcript) : ∀ r ∈ (fixed g (State.settle (plainHooks wide pad) c p s')).support, Logs g r.2 cs := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; rw [hr]; exact logs_ends S' L' ha hC n p
  cases x with
  | ora z => exact same L
  | look => exact same L
  | peek c r => rw [fixed_peek]; exact same L
  | next c r p =>
    rw [answer_next]; split
    · exact same L
    rename_i a ha
    have took {k} (hk : k ∈ a.wait) : ∃ C ∈ cs[a.own.1]?, ¬ C.Short (a.took r).transcript ∧ (s.put c (a.took r)).Shorts g cs ∧
        Logs g (s.put c (a.took r)) cs := by
      obtain ⟨C, hC, n, S'⟩ := Up.took_long T S ha hk r
      exact ⟨C, hC, n, S', logs_set S L (a' := a.took r) ha hC rfl (fun sh => n (sh.of_pre (a.transcript.pre_cons r))) n rfl rfl⟩
    split
    · exact same L
    · rename_i h; obtain ⟨k, hk⟩ := take_wait h
      obtain ⟨C, -, -, -, L'⟩ := took hk
      exact same L'
    · rename_i h; obtain ⟨k, hk⟩ := take_wait h
      obtain ⟨C, hC, n, S', L'⟩ := took hk
      exact goes (put_get ha _) S' L' hC n
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same L
    rename_i a ha; split
    swap
    · exact same L
    rename_i pool hk; split_ifs with o
    swap
    · exact same L
    obtain ⟨C, hC, F⟩ := T.runs a (List.mem_of_getElem? ha)
    have n := ((truth G g s cs hG T a (List.mem_of_getElem? ha) C hC).2 pool ts msg hk o.1 o.2.1 o.2.2.1).2.1.long
    have n' := (F.kept pool hk).1.long
    have S₀ := S.set (s' := s.put c (a.left pool ts)) (a' := a.left pool ts) ha hC rfl n' n' rfl rfl
    exact goes (waved_get ..) (S₀.add (a := a.wave ts msg) hC n rfl rfl) (logs_add S₀
      (logs_set S L (s' := s.put c (a.left pool ts)) (a' := a.left pool ts) ha hC rfl n' n' rfl rfl) (inOrder_nil rfl) rfl rfl) hC n
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same L
    rename_i a ha; split
    swap
    · exact same L
    rename_i pool hk; split_ifs with o
    swap
    · exact same L
    intro r hr
    have hy := briefly_of g wide fits (briefed_get ..) x _ r hr
    obtain ⟨C, hC, F⟩ := T.runs a (List.mem_of_getElem? ha)
    obtain ⟨S', key, K, ht, -, h3, -, -, e, -⟩ := brief_opens T S (msg := msg) ha hC hk o.1 o.2
    have n' := (F.kept pool hk).1.long
    have S₀ := S.set (s' := s.put c (a.left pool ts)) (a' := a.left pool ts) ha hC rfl n' n' rfl rfl
    rw [e] at hy
    exact logs_briefly (logs_add (s' := s.briefed c a pool ts msg) S₀
      (logs_set S L (s' := s.put c (a.left pool ts)) (a' := a.left pool ts) ha hC rfl n' n' rfl rfl) (inOrder_nil rfl) rfl rfl)
      (briefed_get ..) hC ht (F.under.1.cons _) (no_wait_end S) h3.symm hy
  | fastNext c r x =>
    rw [answer_onward]; split
    swap
    · exact same L
    rename_i a k ha hk
    intro y hy
    replace hy := briefly_of g wide fits (onward_get ha r) x _ y hy
    obtain ⟨C, hC, S', key, K, ht, -, fm, e, -⟩ := brief_goes T S ha (Up.lookup_mem hk) r 0
    have u := (T.fine (T.at_no hC) (List.mem_of_getElem? ha) (T.no_eq hC).symm).under.1
    have free (k') (h : (c, k') ∈ (s.onward c a r).fast.waits) : False := of_decide_eq_true (List.mem_filter.1 h).2 rfl
    have nx : C.at (a.on r).transcript = C.at a.transcript + 1 := u.at_cons r
    rw [e] at hy
    refine logs_briefly (L.move (s' := s.onward c a r) (a' := a.on r) ha rfl (fun C' hC' _ S₁ key₁ K₁ ht₁ n z hz => ?_)
      fun c' k' h => .inl ⟨(List.mem_filter.1 h).1, of_decide_eq_true (List.mem_filter.1 h).2⟩) (onward_get ha r) hC ht (u.cons r) free ?_ hy
    · obtain rfl : C = C' := Option.some.inj (hC.symm.trans hC')
      obtain ⟨h1, h2, h3⟩ := L.steps a (List.mem_of_getElem? ha) C hC fm.1 _ _ _ ht₁ n z hz
      refine ⟨by omega, h2, h3.trans (congrArg (C.briefSent g a.party · key₁) ((a.transcript.pre_cons r).upto ?_))⟩
      have := u.length; omega
    · have := L.waits c k (Up.lookup_mem hk) a ha C hC
      show a.log.length + 3 = _
      omega
end MoulinHelped.Adaptive.Liar
