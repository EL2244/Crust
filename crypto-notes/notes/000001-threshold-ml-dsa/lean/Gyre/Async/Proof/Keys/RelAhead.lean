import Gyre.Async.Proof.Keys.RelMove
import Gyre.Async.Proof.Keys.RelTell
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Tell
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {H : Bytes → Common.Out}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

def handed (p : Game.Setup L) (c : Ctx Fq (V L) ℕ) (s : Sd L) (pub : Pub ℕ (V L)) (y : Wire → V L) (z : ℕ × ℕ) : Vec 5 Fq :=
  fun i => p.sc (nth ((c.newChunk s (c.shapeOn .none s pub) pub.vals y z.2 z.1).1 -
    p.lagOut s pub z.1 • c.newVal s (c.shapeOn .none s pub) pub.vals y z.2) i)
theorem handed_same {p : Game.Setup L} {c c' : Ctx Fq (V L) ℕ} (h : Both.Same₃ c c') (s pub y) :
    handed p c' s pub y = handed p c s pub y := by
  obtain ⟨h1, h2, h3⟩ := same_chunk h
  funext z i
  simp only [handed, h1, h2, h3]

theorem follows_coms (h' : OnRun E ω ω' σ' σf msf Δ) (hb : Below σ σ') (hf : Follows E ω ω' σ ms m g)
    (hm : ∀ y, y ∈ ms ↔ y ∈ pairs E σ) (hp : ms ++ (pairs E σ').filter (· ∉ ms) <+: msf) (hN : msf.length ≤ E.p.NC)
    {pid x s pub tl} {z : Res ℕ (V L)} (hx : σ.running pid = some x) (he : σ' = σ.add pid x z)
    (ez : z.facts = .used s .coms 1 pub :: tl) (ht : ∀ s' st' run pub', .used s' st' run pub' ∉ tl)
    (hj : ∀ s, σ'.Joined s → σ.Joined s)
    (hu : ∀ s' run pub', σ'.Had (.used s' .coms run pub') → σ.Had (.used s' .coms run pub') ∨ s' = s)
    (hw : ∀ r, Old σ σ' (.w r)) (hr : Old σ σ' .rho) (d : Rec L) :
    let y := evalQ (plain E ω') d ((E.p.kept s pub).foldlM (comStep s E.p.NC (Game.origin s) (fun z => E.p.lagOut s pub z.1)
      (handed E.p (E.c ω) s pub (E.new ω Δ s pub.deal))) m) g
    y.1.σ = m.σ ∧ Follows E ω ω' σ' (ms ++ (pairs E σ').filter (· ∉ ms)) y.1 y.2 := by
  have hnew : σ'.Had (.used s .coms 1 pub) := by
    rw [he]
    exact ⟨_, List.mem_of_getElem? (Basic.add_self z hx), by simp [ez]⟩
  by_cases h0 : ∃ run pub₀, σ.Had (.used s .coms run pub₀)
  · obtain ⟨run, pub₀, k₀⟩ := h0
    obtain rfl := onePubOn h' (hb.had k₀) hnew
    obtain rfl := (presOn h' (hb.had k₀) (.inr (.inl rfl))).1
    have old : Old σ σ' .coms := fun s' run pub' k => (hu _ _ _ k).elim id fun e => by
      subst e
      obtain rfl := onePubOn h' k hnew
      obtain rfl := (presOn h' k (.inr (.inl rfl))).1
      exact k₀
    intro y
    rw [show y = (m, g) from coms_old s _ _ _ _ d _ fun w hw =>
      (hf.count.2.2 s w).2 ((hm _).2 (mem_pairs.2 ⟨1, _, k₀, hw⟩)), no_more hm fun y k => (old_pairs hb old y).1 k]
    exact ⟨rfl, follows_old hf hb (fun s k _ => hj s k) hw hr old⟩
  · have out : ∀ w, (s, w) ∉ ms := fun w k => by
      obtain ⟨run, pub₀, k₀, -⟩ := mem_pairs.1 ((hm _).1 k)
      exact h0 ⟨run, pub₀, k₀⟩
    have e0 : (pairs E σ').filter (· ∉ ms) = (E.p.kept s pub).map (s, ·) := he ▸ pairs_new hm hx ez ht fun w _ => out w
    rw [e0] at hp ⊢
    have hlen := hp.length_le
    rw [List.length_append, List.length_map] at hlen
    obtain ⟨com, e, c1, c2⟩ := coms_new (E := E) (ω := ω') s E.p.NC (Game.origin s) (fun z => E.p.lagOut s pub z.1)
      (handed E.p (E.c ω) s pub (E.new ω Δ s pub.deal)) d (E.p.kept s pub) m g (kept_nodup _ _ _)
      (fun w _ => Option.not_isSome_iff_eq_none.1 fun k => out w ((hf.count.2.2 s w).1 k)) (by rw [hf.count.1]; omega)
    have q := follows_quiet (σ' := σ') hf hb (fun s k _ => hj s k) (fun _ r pub _ k e => ⟨pub, hw r _ _ _ k, e⟩) (old_tried hb hw)
      (fun s pub k => ⟨s, pub, hr _ _ _ k, rfl⟩) fun s' w _ k k' => (hu _ _ _ k').elim id fun e => (out w (e ▸ k)).elim
    intro y
    rw [show y = _ from e]
    refine ⟨rfl, q.idle, q.pre, q.unpre, q.fin, q.unfin, q.sent, q.msgs, q.keys, q.known,
      ⟨by simp [hf.count.1], by simp [hf.count.2.1], fun s' w => ?_⟩, fun s' j k w pub' ew hu' => ?_⟩
    · dsimp only
      by_cases hz : s' = s ∧ w ∈ E.p.kept s pub
      · obtain ⟨rfl, hz⟩ := hz
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hz
        rw [c2 n w hn]
        exact ⟨fun _ => List.mem_append_right _ (List.mem_map_of_mem hz), fun _ => rfl⟩
      · rw [c1 s' w (not_and_or.1 hz), hf.count.2.2, List.mem_append]
        refine ⟨.inl, fun k => k.elim id fun k => (hz ?_).elim⟩
        obtain ⟨w', hw', e⟩ := List.mem_map.1 k
        cases e
        exact ⟨rfl, hw'⟩
    · dsimp only at ew
      by_cases hz : s' = s ∧ (j, k) ∈ E.p.kept s pub
      · obtain ⟨rfl, hz⟩ := hz
        obtain rfl := onePubOn h' hu' hnew
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hz
        obtain rfl := Option.some.inj ((c2 n _ hn).symm.trans ew)
        have hi : msf[g.count + n]? = some (s', j, k) := by
          obtain ⟨rest, rfl⟩ := hp
          have hl := (List.getElem?_eq_some_iff.1 hn).1
          rw [hf.count.2.1, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
          simp [hn]
        exact commit_true (g := g) h' hu' hz hi
      · rw [c1 s' _ (not_and_or.1 hz)] at ew
        exact q.com s' j k w pub' ew hu'

section
variable (p : Game.Setup L) (u : Public) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ)
  (π : PadName L → V L) (m : Rec L)
attribute [local irreducible] steps Setup.move Setup.play Setup.own Setup.circuit attemptNo
  Game.origin List.range Setup.keyAt Setup.kept Setup.lagOut mine Ctx.newChunk Ctx.newVal Ctx.shapeOn Ctx.gate
theorem ahead_refused {a} (h : (p.move τ (p.open ς) (p.play u H τ τ' υ π m) a m.σ).isNone = true) :
    p.ahead u H τ τ' υ ς π m a = .ret m := if_pos h
theorem ahead_join {pid s} (h : ¬ (p.move τ (p.open ς) (p.play u H τ τ' υ π m) (.loc pid (.join s)) m.σ).isNone = true) :
    p.ahead u H τ τ' υ ς π m (.loc pid (.join s)) = (List.range (if s.hd.kind = .sign then 64 else 0)).foldlM
      (fun m r => joinStep (Game.origin s) (attemptNo s r) m) m := if_neg h
theorem ahead_start {a pid s st x pub} (ha : Starts a pid s st)
    (h : ¬ (p.move τ (p.open ς) (p.play u H τ τ' υ π m) a m.σ).isNone = true) (hx : m.σ.running pid = some x)
    (hg : (p.own u τ τ' υ π (p.circuit u H)).gate .none x s st 1 = some pub) :
    p.ahead u H τ τ' υ ς π m a = p.before u H τ τ' υ π m x s pub st := by
  rcases ha with rfl | rfl <;> simp only [Setup.ahead, if_neg h, hx, hg, Option.bind_some, Option.map_some, Option.getD_some]
theorem ahead_other {a : Act ℕ (V L)} (h1 : ∀ pid s, a ≠ .loc pid (.join s)) (h2 : ∀ pid s st, ¬ Starts a pid s st) :
    p.ahead u H τ τ' υ ς π m a = .ret m := by
  unfold Setup.ahead
  split
  · rfl
  · split
    · exact (h1 _ _ rfl).elim
    · exact (h2 _ _ _ (.inl rfl)).elim
    · exact (h2 _ _ _ (.inr rfl)).elim
    · rfl
theorem before_w (x s pub r) : p.before u H τ τ' υ π m x s pub (.w r) = if m.fin (attemptNo s r) = [] ∧ m.sent < p.N then
    finStep (Game.origin s) (attemptNo s r) (p.enc (pub.msg.getD 0))
      (List.ofFn (muVals (p.mu H (p.keyAt u s) (pub.msg.getD 0)))) m else .ret m := rfl
theorem before_rho (x s pub) : p.before u H τ τ' υ π m x s pub .rho =
    if Game.origin s ∉ m.keys ∧ m.keys.length < p.NG then keyStep (Game.origin s) m else .ret m := rfl
theorem before_coms (x s pub) : p.before u H τ τ' υ π m x s pub .coms =
    (p.kept s pub).foldlM (comStep s p.NC (Game.origin s) (fun z => p.lagOut s pub z.1)
      (handed p (p.own u τ τ' υ π (p.circuit u H)) s pub (mine (p.own u τ τ' υ π (p.circuit u H)) x s))) m := rfl
theorem before_other (x s pub) {st} (h : ¬ ((∃ r, st = .w r) ∨ st = .coms ∨ st = .rho)) :
    p.before u H τ τ' υ π m x s pub st = .ret m := by
  cases st <;> first | rfl | simp at h
end

theorem go_joined {pid s} (hv : E.go ω (.loc pid (.join s)) σ = some σ') : σ'.Joined s := by
  have e : E.go ω (.loc pid (.join s)) σ = ((E.c ω).step .none (.loc pid (.join s)) σ).filter fun σ' => E.p.Capped σ' := rfl
  rw [e, Option.filter_eq_some_iff] at hv
  generalize E.c ω = c at hv
  obtain ⟨x, z, hx, hz, rfl⟩ := Basic.step_loc hv.1
  obtain ⟨j, sh, -, -, -, -, -, -, rfl⟩ := Basic.actJoin_some hz
  exact ⟨j, sh, _, List.mem_of_getElem? (Basic.add_self _ hx), by simp⟩
theorem starts_eq {a : Act ℕ (V L)} {pid pid' s s' st st'} (h : Starts a pid s st) (h' : Starts a pid' s' st') : s' = s ∧ st' = st := by
  rcases h with rfl | rfl <;> rcases h' with e | e <;> cases e <;> exact ⟨rfl, rfl⟩

theorem ahead_follows (h : OnRun E ω ω' σ σf msf Δ) {a : Act ℕ (V L)} (hσ : σ' = (E.go ω a σ).getD σ)
    (h' : OnRun E ω ω' σ' σf msf Δ) (hf : Follows E ω ω' σ ms m g) (hs : m.σ = (E.move ω Δ).state σ)
    (hm : ∀ y, y ∈ ms ↔ y ∈ pairs E σ) (hp : ms ++ (pairs E σ').filter (· ∉ ms) <+: msf) (hN : msf.length ≤ E.p.NC) (d : Rec L) :
    let q := E.p.ahead E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.ς ω'.π m a
    Plain q ∧ (evalQ (plain E ω') d q g).1.σ = m.σ ∧
      Follows E ω ω' σ' (ms ++ (pairs E σ').filter (· ∉ ms)) (evalQ (plain E ω') d q g).1 (evalQ (plain E ω') d q g).2 := by
  have hb : Below σ σ' := hσ ▸ below_go a σ
  have gone : (∃ pid s, a = .loc pid (.join s)) ∨ (∃ pid s st, Starts a pid s st) →
      (E.p.move ω'.τ (E.p.open ω'.ς) (E.p.play E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.π m) a m.σ).isNone = (E.go ω a σ).isNone :=
    fun k => hs ▸ go_none h hf k
  cases hv : E.go ω a σ with
  | none =>
    rw [hv] at hσ gone
    obtain rfl : σ' = σ := hσ
    have e : E.p.ahead E.u ω'.H ω'.τ ω'.τ' ω'.υ ω'.ς ω'.π m a = .ret m := by
      by_cases k : (∃ pid s, a = .loc pid (.join s)) ∨ ∃ pid s st, Starts a pid s st
      · exact ahead_refused _ _ _ _ _ _ _ _ (gone k)
      · exact ahead_other _ _ _ _ _ _ _ _ (fun pid s e => k (.inl ⟨pid, s, e⟩)) fun pid s st e => k (.inr ⟨pid, s, st, e⟩)
    rw [e, no_more hm fun _ k => k]
    exact ⟨trivial, rfl, hf⟩
  | some σ₁ =>
    rw [hv] at hσ gone
    obtain rfl : σ' = σ₁ := hσ
    obtain ⟨nj, nu⟩ := go_news hv
    have old : ∀ st, ((∃ r, st = .w r) ∨ st = .coms ∨ st = .rho) → (∀ pid s, ¬ Starts a pid s st) → Old σ σ' st :=
      fun st k hn s run pub z => (nu s st run pub k z).elim id fun ⟨pid, e⟩ => (hn pid s e).elim
    have same : Old σ σ' .coms → ms ++ (pairs E σ').filter (· ∉ ms) = ms := fun k =>
      no_more hm fun y z => (old_pairs hb k y).1 z
    by_cases h1 : ∃ pid s, a = .loc pid (.join s)
    · obtain ⟨pid, s, rfl⟩ := h1
      have no : ∀ st pid' s', ¬ Starts (.loc pid (.join s) : Act ℕ (V L)) pid' s' st := fun _ _ _ e => by
        rcases e with e | e <;> cases e
      have o1 := fun r => old (.w r) (.inl ⟨r, rfl⟩) (no _)
      have o2 := old .coms (.inr (.inl rfl)) (no _)
      have o3 := old .rho (.inr (.inr rfl)) (no _)
      have nj' : ∀ s', σ'.Joined s' → σ.Joined s' ∨ s' = s := fun s' k => (nj s' k).imp id fun ⟨_, e⟩ => by cases e; rfl
      rw [ahead_join _ _ _ _ _ _ _ _ (by rw [gone (.inl ⟨_, _, rfl⟩)]; simp), same o2]
      refine ⟨plain_fold (fun _ _ => plain_joinStep _ _ _) _ _, ?_⟩
      by_cases hk : s.hd.kind = .sign
      · rw [if_pos hk]
        exact follows_join h' hb hf (go_joined hv) hk nj' o1 o3 o2 d
      · rw [if_neg hk]
        exact ⟨rfl, follows_old hf hb (fun s' k hs' => (nj' s' k).resolve_right fun e => hk (e ▸ hs')) o1 o3 o2⟩
    have nj' : ∀ s, σ'.Joined s → σ.Joined s := fun s k => (nj s k).elim id fun ⟨pid, e⟩ => (h1 ⟨pid, s, e⟩).elim
    by_cases h2 : ∃ pid s st, Starts a pid s st
    · obtain ⟨pid, s, st, ha⟩ := h2
      obtain ⟨x, j, sh, pub, z, tl, hx, hl, hg, he, ez, ht⟩ := go_start ha hv
      have hnew : σ'.Had (.used s st 1 pub) := by
        rw [he]
        exact ⟨_, List.mem_of_getElem? (Basic.add_self z hx), by simp [ez]⟩
      have far : ∀ st', ((∃ r, st' = .w r) ∨ st' = .coms ∨ st' = .rho) → st' ≠ st → Old σ σ' st' := fun st' k ne =>
        old st' k fun _ _ e => ne (starts_eq ha e).2
      have near : ∀ s' st' run pub', ((∃ r, st' = .w r) ∨ st' = .coms ∨ st' = .rho) → σ'.Had (.used s' st' run pub') →
          σ.Had (.used s' st' run pub') ∨ (s' = s ∧ st' = st) := fun s' st' run pub' k z =>
        (nu s' st' run pub' k z).imp id fun ⟨_, e⟩ => starts_eq ha e
      rw [ahead_start _ _ _ _ _ _ _ _ ha (by rw [gone (.inr ⟨_, _, _, ha⟩)]; simp) (by rw [hs, running_move, hx]; rfl)
        (gate_own h hf ha hv hx hg)]
      by_cases hst : (∃ r, st = .w r) ∨ st = .coms ∨ st = .rho
      · rcases hst with ⟨r, rfl⟩ | rfl | rfl
        · rw [before_w, same (far _ (.inr (.inl rfl)) nofun)]
          refine ⟨?_, follows_w h h' hb hf hnew nj' (fun s' r' run pub' k => (near _ _ _ _ (.inl ⟨_, rfl⟩) k).imp id
            fun e => ⟨e.1, Step.w.inj e.2⟩) (far _ (.inr (.inr rfl)) nofun) (far _ (.inr (.inl rfl)) nofun) d⟩
          split
          · exact plain_finStep _ _ _ _ _
          · trivial
        · have hxm := List.mem_of_getElem? (Basic.running_some.1 hx).1
          rw [before_coms, mine_eq h hxm (h.now.gate h.fit (noLuckOn h) hxm hl (.inl hg)).2.1, handed_same (same_own h)]
          exact ⟨plain_fold (fun _ _ => plain_comStep _ _ _ _ _ _ _) _ _, follows_coms h' hb hf hm hp hN hx he ez ht nj'
            (fun s' run pub' k => (near _ _ _ _ (.inr (.inl rfl)) k).imp id (·.1))
            (fun r => far _ (.inl ⟨r, rfl⟩) nofun) (far _ (.inr (.inr rfl)) nofun) d⟩
        · rw [before_rho, same (far _ (.inr (.inl rfl)) nofun)]
          refine ⟨?_, follows_rho h h' hb hf hnew nj' (fun s' run pub' k => (near _ _ _ _ (.inr (.inr rfl)) k).imp id (·.1))
            (fun r => far _ (.inl ⟨r, rfl⟩) nofun) (far _ (.inr (.inl rfl)) nofun) d⟩
          split
          · exact plain_keyStep _ _
          · trivial
      · have o := fun st' k => far st' k fun e => hst (e ▸ k)
        rw [before_other _ _ _ _ _ _ _ _ _ _ hst, same (o _ (.inr (.inl rfl)))]
        exact ⟨trivial, rfl, follows_old hf hb (fun s k _ => nj' s k) (fun r => o _ (.inl ⟨r, rfl⟩)) (o _ (.inr (.inr rfl)))
          (o _ (.inr (.inl rfl)))⟩
    · have o := fun st k => old st k fun pid s e => h2 ⟨pid, s, st, e⟩
      rw [ahead_other _ _ _ _ _ _ _ _ (fun pid s e => h1 ⟨pid, s, e⟩) fun pid s st e => h2 ⟨pid, s, st, e⟩, same (o _ (.inr (.inl rfl)))]
      exact ⟨trivial, rfl, follows_old hf hb (fun s k _ => nj' s k) (fun r => o _ (.inl ⟨r, rfl⟩)) (o _ (.inr (.inr rfl)))
        (o _ (.inr (.inl rfl)))⟩
end Gyre.Async.Coupling.Tell
