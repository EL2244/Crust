import Gyre.Async.Proof.Keys.RelEval
import Gyre.Async.Proof.Keys.RelFacts
import Gyre.Async.Proof.Keys.True
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Tell
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

def Old (σ σ' : State ℕ (V L)) (st : Step) : Prop := ∀ s run pub, σ'.Had (.used s st run pub) → σ.Had (.used s st run pub)
theorem old_tried (hb : Below σ σ') (hw : ∀ r, Old σ σ' (.w r)) (y) : y ∈ tried σ' ↔ y ∈ tried σ := by
  obtain ⟨s, r⟩ := y
  rw [mem_tried, mem_tried]
  exact ⟨fun ⟨run, pub, k⟩ => ⟨run, pub, hw _ _ _ _ k⟩, fun ⟨run, pub, k⟩ => ⟨run, pub, hb.had k⟩⟩
theorem old_pairs (hb : Below σ σ') (hc : Old σ σ' .coms) (y) : y ∈ pairs E σ' ↔ y ∈ pairs E σ := by
  obtain ⟨s, z⟩ := y
  rw [mem_pairs, mem_pairs]
  exact ⟨fun ⟨run, pub, k, e⟩ => ⟨run, pub, hc _ _ _ k, e⟩, fun ⟨run, pub, k, e⟩ => ⟨run, pub, hb.had k, e⟩⟩
theorem no_more (hm : ∀ y, y ∈ ms ↔ y ∈ pairs E σ) (h : ∀ y ∈ pairs E σ', y ∈ pairs E σ) :
    ms ++ (pairs E σ').filter (· ∉ ms) = ms := by
  rw [List.filter_eq_nil_iff.2 fun y hy => by simpa using (hm y).2 (h y hy), List.append_nil]

theorem follows_quiet (hf : Follows E ω ω' σ ms m g) (hb : Below σ σ')
    (hj : ∀ s, σ'.Joined s → s.hd.kind = .sign → σ.Joined s)
    (hw : ∀ s r pub msg, σ'.Had (.used s (.w r) 1 pub) → pub.msg = some msg →
      ∃ pub', σ.Had (.used s (.w r) 1 pub') ∧ pub'.msg = some msg) (ht : ∀ y, y ∈ tried σ' ↔ y ∈ tried σ)
    (hr : ∀ s pub, σ'.Had (.used s .rho 1 pub) → ∃ s' pub', σ.Had (.used s' .rho 1 pub') ∧ Game.origin s' = Game.origin s)
    (hc : ∀ s z pub, (s, z) ∈ ms → σ'.Had (.used s .coms 1 pub) → σ.Had (.used s .coms 1 pub)) :
    Follows E ω ω' σ' ms m g where
  idle := hf.idle
  pre s k hs := hf.pre s (hj s k hs) hs
  unpre i k := let ⟨s, r, k1, k2⟩ := hf.unpre i k; ⟨s, r, hb.joined k1, k2⟩
  fin s r pub msg k e := let ⟨pub', k', e'⟩ := hw s r pub msg k e; hf.fin s r pub' msg k' e'
  unfin i k := let ⟨y, hy, e⟩ := hf.unfin i k; ⟨y, (ht y).2 hy, e⟩
  sent := by rw [hf.sent, tried_same ht]
  msgs κ y k := let ⟨s, j, n, k1, k2, k3, k4⟩ := hf.msgs κ y k; ⟨s, j, n, hb.had k1, k2, hb.joined k3, k4⟩
  keys := ⟨hf.keys.1, hf.keys.2.1, fun κ => (hf.keys.2.2 κ).trans
    ⟨fun ⟨s, pub, k, e⟩ => ⟨s, pub, hb.had k, e⟩, fun ⟨s, pub, k, e⟩ =>
      let ⟨s', pub', k', e'⟩ := hr s pub k; ⟨s', pub', k', e'.trans e⟩⟩⟩
  known := hf.known
  count := hf.count
  com s j k w pub e hu := hf.com s j k w pub e (hc s _ pub ((hf.count.2.2 s (j, k)).1 (by rw [e]; rfl)) hu)
theorem follows_old (hf : Follows E ω ω' σ ms m g) (hb : Below σ σ') (hj : ∀ s, σ'.Joined s → s.hd.kind = .sign → σ.Joined s)
    (hw : ∀ r, Old σ σ' (.w r)) (hr : Old σ σ' .rho) (hc : Old σ σ' .coms) : Follows E ω ω' σ' ms m g :=
  follows_quiet hf hb hj (fun _ r pub _ k e => ⟨pub, hw r _ _ _ k, e⟩) (old_tried hb hw)
    (fun s pub k => ⟨s, pub, hr _ _ _ k, rfl⟩) fun _ _ _ _ k => hc _ _ _ k

attribute [local irreducible] preOf finOf keyOf attemptNo Game.origin Setup.keyAt finStep

theorem follows_join (h' : OnRun E ω ω' σ' σf msf Δ) (hb : Below σ σ') (hf : Follows E ω ω' σ ms m g) {s}
    (hs : σ'.Joined s) (hk : s.hd.kind = .sign) (hj : ∀ s', σ'.Joined s' → σ.Joined s' ∨ s' = s)
    (hw : ∀ r, Old σ σ' (.w r)) (hr : Old σ σ' .rho) (hc : Old σ σ' .coms) (d : Rec L) :
    let z := evalQ (plain E ω') d ((List.range 64).foldlM (fun m r => joinStep (Game.origin s) (attemptNo s r) m) m) g
    z.1.σ = m.σ ∧ Follows E ω ω' σ' ms z.1 z.2 := by
  obtain ⟨pre, atts, e, hi⟩ := joins_eval (E := E) (ω := ω') (Game.origin s) (attemptNo s) d (List.range 64) m g
  have hκ : Game.origin s ∈ g.order := by
    obtain ⟨-, s', pub, k, e⟩ := keyAt_true h' hs ((Top.joinedOk _ (goodOn h') σ' h'.now.reach s hs).2.2.2.2 hk)
    exact (hf.keys.2.2 _).2 ⟨s', pub, hr _ _ _ k, e⟩
  have keep : ∀ i, m.pre i ≠ [] → pre i = m.pre i ∧ ∀ κ, atts κ i = g.attempts κ i := fun i k => by
    have := hi i
    rwa [if_neg fun z => k z.1] at this
  have old : ∀ s', σ.Joined s' → s'.hd.kind = .sign → ∀ r < 64, m.pre (attemptNo s' r) ≠ [] := fun s' k hs' r hr => by
    rw [(hf.pre s' k hs' r hr).1]
    exact preOf_ne _ _ _
  intro z
  rw [show z = _ from e]
  refine ⟨rfl, fun i k => ?_, fun s' k hs' r hr => ?_, fun i k => ?_, fun s' r pub msg k e' => ?_,
    fun i k => let ⟨y, hy, e⟩ := hf.unfin i k; ⟨y, (old_tried hb hw y).2 hy, e⟩, hf.sent.trans (tried_same (old_tried hb hw)).symm,
    fun κ y k => let ⟨s, j, n, k1, k2, k3, k4⟩ := hf.msgs κ y k; ⟨s, j, n, hb.had k1, k2, hb.joined k3, k4⟩,
    ⟨hf.keys.1, hf.keys.2.1, fun κ => (hf.keys.2.2 κ).trans
      ⟨fun ⟨s, pub, k, e⟩ => ⟨s, pub, hb.had k, e⟩, fun ⟨s, pub, k, e⟩ => ⟨s, pub, hr _ _ _ k, e⟩⟩⟩,
    hf.known, hf.count, fun s j k w pub e hu => hf.com s j k w pub e (hc _ _ _ hu)⟩
  · have := hi i
    split at this
    · have hl := stepsOn_length ω'.H (ω'.t (Game.origin s) i) 28 (g.attempts (Game.origin s) i)
      rw [← this.1, show pre i = [] from k] at hl
      cases hl
    · have k' := hf.idle i (this.1.symm.trans k)
      exact ⟨k'.1, fun κ => (this.2 κ).trans (k'.2 κ)⟩
  · by_cases ho : σ.Joined s'
    · obtain ⟨k1, k2⟩ := keep _ (old s' ho hs' r hr)
      exact ⟨k1.trans (hf.pre s' ho hs' r hr).1, fun z => (k2 _).trans ((hf.pre s' ho hs' r hr).2 z)⟩
    · obtain rfl := (hj s' k).resolve_left ho
      have h0 : m.pre (attemptNo s' r) = [] := by
        by_contra ne
        obtain ⟨s₀, r₀, k1, -, -, e⟩ := hf.unpre _ ne
        exact ho (((h'.now.sizes h'.fit (noLuckOn h') k).2.2.2.2.2.2 _ _ _ (hb.joined k1) e).1 ▸ k1)
      have := hi (attemptNo s' r)
      rw [if_pos ⟨h0, List.mem_map_of_mem (List.mem_range.2 hr)⟩, (hf.idle _ h0).2, if_pos hκ] at this
      unfold preOf
      exact ⟨this.1, fun _ => this.2⟩
  · have := hi i
    split at this
    · rename_i hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz.2
      exact ⟨s, r, hs, hk, List.mem_range.1 hr, rfl⟩
    · obtain ⟨s₀, r₀, k1, k2⟩ := hf.unpre i (this.1 ▸ k)
      exact ⟨s₀, r₀, hb.joined k1, k2⟩
  · have := hf.fin s' r pub msg (hw _ _ _ _ k) e'
    exact this

theorem follows_w (h : OnRun E ω ω' σ σf msf Δ) (h' : OnRun E ω ω' σ' σf msf Δ) (hb : Below σ σ') (hf : Follows E ω ω' σ ms m g)
    {s r pub} (hnew : σ'.Had (.used s (.w r) 1 pub)) (hj : ∀ s, σ'.Joined s → σ.Joined s)
    (hu : ∀ s' r' run pub', σ'.Had (.used s' (.w r') run pub') → σ.Had (.used s' (.w r') run pub') ∨ (s' = s ∧ r' = r))
    (hr : Old σ σ' .rho) (hc : Old σ σ' .coms) (d : Rec L) :
    let z := evalQ (plain E ω') d (if m.fin (attemptNo s r) = [] ∧ m.sent < E.p.N then
      finStep (Game.origin s) (attemptNo s r) (E.p.enc (pub.msg.getD 0))
        (List.ofFn (muVals (E.p.mu ω'.H (E.p.keyAt E.u s) (pub.msg.getD 0)))) m else .ret m) g
    z.1.σ = m.σ ∧ Follows E ω ω' σ' ms z.1 z.2 := by
  have hp := (presOn h' hnew (.inl ⟨r, rfl⟩)).2
  obtain ⟨msg, jm, hmsg, hheld⟩ := prescribed_msg hp
  have hs' := held_joined h'.now.reach hp
  have hs := hj s hs'
  have hk : s.hd.kind = .sign := by
    have hz := hp.2.2.2.2.1
    generalize E.c ω = c at hz
    rw [Ctx.hasStep_none, decide_eq_true_eq, Ctx.steps] at hz
    rcases hz with hz | hz
    · rcases List.mem_append.1 hz with hz | hz
      · simp at hz
      · split at hz
        · assumption
        · split at hz <;> simp at hz
        · simp at hz
    · exact nomatch hz.1
  rw [hmsg, Option.getD_some]
  have one : ∀ {pub'}, σ'.Had (.used s (.w r) 1 pub') → pub'.msg = some msg := fun {pub'} k => by
    have := (Top.oneChallenge _ (goodOn h') σ' h'.now.reach (noLuckOn h') s r _ _ _ _ _ _ rfl rfl k hnew).2.1
    rw [← hmsg, Pub.msg, Pub.msg, this]
  have inj : ∀ {s' r'}, σ'.Joined s' → attemptNo s r = attemptNo s' r' → s = s' ∧ r = r' :=
    fun k e => (h'.now.sizes h'.fit (noLuckOn h') hs').2.2.2.2.2.2 _ _ _ k e
  have uj : ∀ {s' r' run pub'}, σ'.Had (.used s' (.w r') run pub') → σ'.Joined s' := fun k =>
    held_joined h'.now.reach (presOn h' k (.inl ⟨_, rfl⟩)).2
  by_cases h0 : m.fin (attemptNo s r) = []
  · have hnot : (s, r) ∉ tried σ := fun k => by
      obtain ⟨run, pub', k⟩ := mem_tried.1 k
      obtain rfl := (presOn h k (.inl ⟨_, rfl⟩)).1
      exact (hf.fin s r pub' msg k (one (hb.had k))).2 h0
    have hlen := tried_new (σ' := σ') hnot fun ⟨s', r'⟩ => by
      rw [mem_tried, mem_tried]
      refine ⟨fun ⟨run, pub', k⟩ => ?_, ?_⟩
      · rcases hu _ _ _ _ k with k | ⟨rfl, rfl⟩
        · exact .inr ⟨run, pub', k⟩
        · exact .inl rfl
      · rintro (e | ⟨run, pub', k⟩)
        · cases e
          exact ⟨1, pub, hnew⟩
        · exact ⟨run, pub', hb.had k⟩
    have hcap := cap_tried h'.now.cap
    obtain ⟨hr64, rd, hrd⟩ := ready_true h' hnew
    have hκ : Game.origin s ∈ g.order := by
      obtain ⟨-, s', pub, k, e⟩ := keyAt_true h hs ((Top.joinedOk _ (goodOn h) σ h.now.reach s hs).2.2.2.2 hk)
      exact (hf.keys.2.2 _).2 ⟨s', pub, k, e⟩
    have hpre : m.pre (attemptNo s r) ≠ [] := by rw [(hf.pre s hs hk r hr64).1]; exact preOf_ne _ _ _
    obtain ⟨z, e⟩ := finStep_eval (m := m) hκ ((hf.pre s hs hk r hr64).2 h0) hrd (E.p.enc msg)
      (List.ofFn (muVals (E.p.mu ω'.H (E.p.keyAt E.u s) msg))) d
    have a1 (v : List (List Fq)) (y) : v ++ [y] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    obtain ⟨atts, et, ht⟩ : ∃ atts, g.put (Game.origin s) (attemptNo s r) z = { g with attempts := atts } ∧
        ∀ κ j, j ≠ attemptNo s r → atts κ j = g.attempts κ j := ⟨_, rfl, fun _ _ k => g.put_ne z k⟩
    rw [if_pos ⟨h0, by rw [hf.sent]; omega⟩, e, et]
    clear e et
    generalize hi₀ : attemptNo s r = i at *
    refine ⟨rfl, fun j k => ?_, fun s' k hs' r' hr' => ⟨(hf.pre s' (hj s' k) hs' r' hr').1, fun k' => ?_⟩,
      fun j k => let ⟨s, r, k1, k2⟩ := hf.unpre j k; ⟨s, r, hb.joined k1, k2⟩,
      fun s' r' pub' msg' k e' => ?_, fun j k => ?_, ?_, fun κ y k => ?_,
      ⟨hf.keys.1, hf.keys.2.1, fun κ => (hf.keys.2.2 κ).trans
        ⟨fun ⟨s, pub, k, e⟩ => ⟨s, pub, hb.had k, e⟩, fun ⟨s, pub, k, e⟩ => ⟨s, pub, hr _ _ _ k, e⟩⟩⟩,
      hf.known, hf.count, fun s j k w pub e hu => hf.com s j k w pub e (hc _ _ _ hu)⟩
    · have hne : j ≠ i := by rintro rfl; exact hpre k
      simp only [Function.update_of_ne hne]
      exact ⟨(hf.idle j k).1, fun κ => (ht _ _ hne).trans ((hf.idle j k).2 κ)⟩
    · have hne : attemptNo s' r' ≠ i := fun e => a1 _ _ (by simpa only [e, Function.update_self] using k')
      simp only [Function.update_of_ne hne] at k'
      exact (ht _ _ hne).trans ((hf.pre s' (hj s' k) hs' r' hr').2 k')
    · dsimp only
      by_cases hi : i = attemptNo s' r'
      · obtain ⟨rfl, rfl⟩ := inj (uj k) hi
        obtain rfl := Option.some.inj (e'.symm.trans (one k))
        rw [← hi, Function.update_self]
        exact ⟨rfl, a1 _ _⟩
      · rw [Function.update_of_ne (Ne.symm hi)]
        rcases hu _ _ _ _ k with k | ⟨rfl, rfl⟩
        · exact hf.fin s' r' pub' msg' k e'
        · exact (hi hi₀.symm).elim
    · by_cases hne : j = i
      · exact ⟨(s, r), mem_tried.2 ⟨1, pub, hnew⟩, hne.trans hi₀.symm⟩
      · simp only [Function.update_of_ne hne] at k
        obtain ⟨⟨s', r'⟩, hy, e'⟩ := hf.unfin j k
        obtain ⟨run, pub', k'⟩ := mem_tried.1 hy
        exact ⟨(s', r'), mem_tried.2 ⟨run, pub', hb.had k'⟩, e'⟩
    · exact (congrArg (· + 1) hf.sent).trans hlen.symm
    · have old : y ∈ g.msgs κ → ∃ s j n, σ'.Had (.held (.msg s j n)) ∧ Game.origin s = κ ∧ σ'.Joined s ∧ y = E.p.enc n := fun k =>
        let ⟨s, j, n, k1, k2, k3, k4⟩ := hf.msgs κ y k; ⟨s, j, n, hb.had k1, k2, hb.joined k3, k4⟩
      by_cases hκ' : κ = Game.origin s
      · subst hκ'
        simp only [Function.update_self] at k
        rcases List.mem_cons.1 k with rfl | k
        · exact ⟨s, jm, msg, hheld, rfl, hs', rfl⟩
        · exact old k
      · simp only [Function.update_of_ne hκ'] at k
        exact old k
  · rw [if_neg fun k => h0 k.1]
    obtain ⟨⟨s', r'⟩, hy, e⟩ := hf.unfin _ h0
    obtain ⟨run, pub₀, k₀⟩ := mem_tried.1 hy
    obtain ⟨rfl, rfl⟩ := inj (uj (hb.had k₀)) e
    obtain rfl := (presOn h k₀ (.inl ⟨_, rfl⟩)).1
    refine ⟨rfl, follows_quiet hf hb (fun s k _ => hj s k) (fun s' r' pub' msg' k e' => ?_) (fun ⟨s', r'⟩ => ?_)
      (fun s pub k => ⟨s, pub, hr _ _ _ k, rfl⟩) fun _ _ _ _ k => hc _ _ _ k⟩
    · rcases hu _ _ _ _ k with k' | ⟨rfl, rfl⟩
      · exact ⟨pub', k', e'⟩
      · exact ⟨pub₀, k₀, (one (hb.had k₀)).trans ((one k).symm.trans e')⟩
    · refine ⟨fun k => ?_, fun k => ?_⟩
      · obtain ⟨run, pub', k⟩ := mem_tried.1 k
        rcases hu _ _ _ _ k with k' | ⟨rfl, rfl⟩
        · exact mem_tried.2 ⟨run, pub', k'⟩
        · exact hy
      · obtain ⟨run, pub', k⟩ := mem_tried.1 k
        exact mem_tried.2 ⟨run, pub', hb.had k⟩

theorem follows_rho (h : OnRun E ω ω' σ σf msf Δ) (h' : OnRun E ω ω' σ' σf msf Δ) (hb : Below σ σ') (hf : Follows E ω ω' σ ms m g)
    {s pub} (hnew : σ'.Had (.used s .rho 1 pub)) (hj : ∀ s, σ'.Joined s → σ.Joined s)
    (hu : ∀ s' run pub', σ'.Had (.used s' .rho run pub') → σ.Had (.used s' .rho run pub') ∨ s' = s)
    (hw : ∀ r, Old σ σ' (.w r)) (hc : Old σ σ' .coms) (d : Rec L) :
    let z := evalQ (plain E ω') d (if Game.origin s ∉ m.keys ∧ m.keys.length < E.p.NG then keyStep (Game.origin s) m else .ret m) g
    z.1.σ = m.σ ∧ Follows E ω ω' σ' ms z.1 z.2 := by
  have hk : ∀ κ, κ ∈ m.keys ↔ κ ∈ g.order := fun κ => by rw [← hf.keys.1, List.mem_reverse]
  by_cases h0 : Game.origin s ∈ g.order
  · rw [if_neg fun k => k.1 ((hk _).2 h0)]
    refine ⟨rfl, follows_quiet hf hb (fun s k _ => hj s k) (fun _ r pub _ k e => ⟨pub, hw r _ _ _ k, e⟩) (old_tried hb hw)
      (fun s' pub' k => ?_) fun _ _ _ _ k => hc _ _ _ k⟩
    rcases hu _ _ _ k with k | rfl
    · exact ⟨s', pub', k, rfl⟩
    · exact (hf.keys.2.2 _).1 h0
  · have hn : (g.order ++ [Game.origin s]).Nodup := List.nodup_append.2 ⟨hf.keys.2.1, List.nodup_singleton _,
      fun a ha b hb' e => h0 (by rw [← List.mem_singleton.1 hb', ← e]; exact ha)⟩
    have all : ∀ κ, κ ∈ g.order ++ [Game.origin s] ↔ ∃ s pub, σ'.Had (.used s .rho 1 pub) ∧ Game.origin s = κ := fun κ => by
      rw [List.mem_append, List.mem_singleton, hf.keys.2.2]
      refine ⟨?_, fun ⟨s', pub', k, e⟩ => ?_⟩
      · rintro (⟨s', pub', k, e⟩ | rfl)
        · exact ⟨s', pub', hb.had k, e⟩
        · exact ⟨s, pub, hnew, rfl⟩
      · rcases hu _ _ _ k with k | rfl
        · exact .inl ⟨s', pub', k, e⟩
        · exact .inr e.symm
    have hcap := cap_keys h' hn fun κ k => (all κ).1 k
    rw [List.length_append, ← hf.keys.1, List.length_reverse, List.length_singleton] at hcap
    rw [if_pos ⟨fun k => h0 ((hk _).1 k), by omega⟩, keyStep_eval h0]
    have far : ∀ s', σ.Joined s' → s'.hd.kind = .sign → Game.origin s' ≠ Game.origin s := fun s' k hs' e => by
      obtain ⟨-, s₀, pub₀, k₀, e₀⟩ := keyAt_true h k ((Top.joinedOk _ (goodOn h) σ h.now.reach s' k).2.2.2.2 hs')
      exact h0 ((hf.keys.2.2 _).2 ⟨s₀, pub₀, k₀, e₀.trans e⟩)
    refine ⟨rfl, fun i k => ⟨(hf.idle i k).1, fun κ => ?_⟩, fun s' k hs' r hr => ⟨(hf.pre s' (hj s' k) hs' r hr).1, fun z => ?_⟩,
      fun j k => let ⟨s, r, k1, k2⟩ := hf.unpre j k; ⟨s, r, hb.joined k1, k2⟩,
      fun s' r pub msg k e' => hf.fin s' r pub msg (hw _ _ _ _ k) e',
      fun i k => let ⟨y, hy, e⟩ := hf.unfin i k; ⟨y, (old_tried hb hw y).2 hy, e⟩, hf.sent.trans (tried_same (old_tried hb hw)).symm,
      fun κ y k => ?_, ⟨by rw [List.reverse_cons, hf.keys.1], hn, all⟩, fun κ k => ?_, hf.count,
      fun s j k w pub e hu => hf.com s j k w pub e (hc _ _ _ hu)⟩
    · by_cases e : κ = Game.origin s
      · subst e
        simp
      · simp only [Function.update_of_ne e, List.mem_append, List.mem_singleton, e, or_false]
        exact (hf.idle i k).2 κ
    · simp only [Function.update_of_ne (far s' (hj s' k) hs')]
      exact (hf.pre s' (hj s' k) hs' r hr).2 z
    · by_cases e : κ = Game.origin s
      · subst e
        simp at k
      · simp only [Function.update_of_ne e] at k
        obtain ⟨s, j, n, k1, k2, k3, k4⟩ := hf.msgs κ y k
        exact ⟨s, j, n, hb.had k1, k2, hb.joined k3, k4⟩
    · by_cases e : κ = Game.origin s
      · subst e
        simp
      · simp only [Function.update_of_ne e]
        exact hf.known κ ((List.mem_append.1 k).resolve_right fun z => e (List.mem_singleton.1 z))
end Gyre.Async.Coupling.Tell
