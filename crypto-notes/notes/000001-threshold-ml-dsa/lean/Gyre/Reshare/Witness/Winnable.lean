import Gyre.Reshare.Witness.Signs
import Gyre.Reshare.Witness.Wider
import Gyre.Engine.Witness.Winnable
/-! # Control: the game with committees can be won by a forger that searches for a signature -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Event View Members Plan Coins Suite Ext gyre gyreGood Valid Returns returns_pure returns_map returns_bind tableHost)
open Gyre.Engine.Progress (val val_bind val_map)
variable {p : Setup} {α : Type} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- The oracles that give 0 to each dealing and pad, and 1 to each challenge. -/
def plain : (x : Empty ⊕ Ask p) → Two (fun _ : Empty => Unit) Ask.Reply x
  | .inl e => e.elim | .inr (.inl (_, .inl _)) => (0 : Ext Fq) | .inr (.inl (_, .inr _)) => Ext.of 1 | .inr (.inr _) => (0 : Fq)
/-- The processes show only what these oracles give, and no dealer is corrupt. -/
def Tame (s : State p) : Prop := ∀ x ∈ s.procs, x.halted = false ∧ (x.members.isSome → ∀ k ∈ x.own, k.gamma = 0) ∧
  (∀ r, .coin r ∈ x.view → r = .of 1) ∧ ∀ D h V, x.view = .dealt D h :: V → ∀ i ∈ D, i ∉ p.C
theorem Tame.back {s s' : State p} (h : Tame s') (e : Extends s s') : Tame s := fun x hx => by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  obtain ⟨y, hy, -, -, a, ⟨U, b⟩, c⟩ := e.procs n x hn
  obtain ⟨h1, h2, h3, h4⟩ := h y (List.mem_of_getElem? hy)
  refine ⟨?_, fun m k hk => ?_, fun r hr => h3 r (b ▸ List.mem_append_left _ hr), fun D g V hV => h4 D g (V ++ U) (by rw [← b, hV]; rfl)⟩
  · cases hh : x.halted
    · rfl
    · rw [(c hh).1] at h1; cases h1
  · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 m
    exact h2 (by rw [(a M hM).1]; rfl) k ((a M hM).2 ▸ hk)
/-- A tame result is the result under these oracles. -/
def Good (c : Act p Empty (fun _ => Unit) (List Fq × State p × Unit)) : Prop :=
  ∀ y, Returns c y → Tame y.2.1 → (val plain c).2.1 = y.2.1
theorem good_pure (a) : Good (pure a : Act p Empty (fun _ => Unit) _) := fun _ h _ => by rw [returns_pure.1 h]; rfl
theorem good_map {c : Act p Empty (fun _ => Unit) α} {f : α → List Fq} {s : State p} : Good ((fun a => (f a, s, ())) <$> c) :=
  fun y h _ => by obtain ⟨a, rfl⟩ := returns_map h; rw [val_map]
theorem mem_set {s : State p} {n x} (h : s.procs[n]? = some x) (y : Proc p) : y ∈ s.procs.set n y :=
  List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1)
theorem good_step {s : State p} {n x M} (A : Acts s n x M) (mv) : Good (step Γ H E realHook ω n x (x.task, M) mv s ()) := by
  unfold step
  rcases hn : node Γ H E ω s (x.task, M) x.party x.view with ⟨c, locked⟩
  simp only [hn]
  split
  · exact good_pure _
  · exact good_pure _
  · split
    · exact good_pure _
    · rename_i D hd hc
      intro y h t
      obtain ⟨γ, h⟩ := returns_bind h
      obtain rfl := returns_pure.1 h
      have hv : x.view = [] := by by_contra hv; exact hc (.inr hv)
      rw [val_bind]
      dsimp only at t ⊢
      split at t
      · rename_i hk
        have hD := (t _ (mem_set A.proc _)).2.2.2 D hd [] (by simp [hv])
        refine (if_pos ⟨hk.1, hk.2.1, fun i => ?_⟩).trans (if_pos hk).symm
        have := hk.2.2 i
        split
        · rename_i hi; rw [if_pos hi] at this; simpa only [if_neg (hD i hi)] using this
        · rename_i hi; rwa [if_neg hi] at this
      · cases (t _ (mem_set A.proc _)).1
  split
  · exact good_pure _
  split
  · split
    · exact good_map
    · exact good_pure _
  · exact good_pure _
  · intro y h t
    obtain ⟨a, rfl⟩ := returns_map h
    obtain rfl := (t _ (mem_set A.proc _)).2.2.1 a (by simp)
    rw [val_map]; rfl
  · exact good_pure _
  · exact good_pure _
  · exact good_pure _
  · cases locked <;> exact good_pure _
  · split
    · exact good_pure _
    · cases locked <;> exact good_pure _
  · exact good_pure _
  · exact good_pure _
theorem good_host (mv : Move p) (s : State p) : Good (hostPlain Γ H E ω mv (s, ())) := by
  unfold hostPlain answer
  split
  · rename_i he; cases he; exact good_map
  · rename_i he; cases he
    dsimp only
    split
    · exact good_map
    · exact good_pure _
  · exact good_pure _
  · exact good_pure _
  · rename_i he; cases he
    split
    · exact good_pure _
    · split
      · rename_i hx _
        intro y h t
        obtain ⟨γ, h⟩ := returns_bind h
        obtain rfl := returns_pure.1 h
        obtain rfl : γ = 0 := (t _ (mem_set hx _)).2.1 rfl _ rfl
        rw [val_bind]; rfl
      · exact good_pure _
    · have key {x : Proc p} {n mv'} (hx : s.procs[n]? = some x) : Good (x.members.elim (pure ([], s, ()))
          fun M => step Γ H E realHook ω n x (x.task, M) mv' s ()) := by
        rcases hM : x.members with _ | M
        · exact good_pure _
        · exact good_step ⟨hx, hM⟩ _
      exact key (by assumption)
/-- The program that makes the moves of a list. -/
def moves : List (Move p) → Prog (Move p) (fun _ => List Fq) Unit
  | [] => pure ()
  | mv :: l => .ask mv fun _ => moves l
theorem listed {s s' : State p} (h : Later Γ H E ω s s') (t : Tame s') :
    ∃ l, (val plain ((moves l).serve (hostPlain Γ H E ω) (s, ()))).2.1 = s' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head h h' ih =>
    obtain ⟨mv, r, h⟩ := h
    obtain ⟨l, e⟩ := ih
    refine ⟨mv :: l, ?_⟩
    show (val plain (hostPlain Γ H E ω mv (_, ()) >>= fun y => (moves l).serve (hostPlain Γ H E ω) y.2)).2.1 = _
    have g := good_host (Γ := Γ) (H := H) (E := E) (ω := ω) mv _ _ h (t.back (Later.extends h'))
    dsimp only at g
    rw [val_bind, ← e, ← g]
/-- The result under fixed oracles can occur under lazy ones. -/
theorem val_occurs (g : (x : Empty ⊕ Ask p) → Two (fun _ : Empty => Unit) Ask.Reply x) (c : Act p Empty (fun _ => Unit) α) (T) (hT : ∀ z r, T z = some r → g (.inr z) = r) :
    ∃ T', (val g c, T') ∈ (lawWith (tableHost Ask.law) c T).support := by
  induction c generalizing T with
  | ret a => exact ⟨T, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | draw l k ih =>
    obtain ⟨T', h⟩ := ih l.support_nonempty.some T hT
    exact ⟨T', (PMF.mem_support_bind_iff _ _ _).2 ⟨_, l.support_nonempty.some_mem, h⟩⟩
  | ask x k ih =>
    rcases x with e | z
    · exact e.elim
    cases hz : T z with
    | some v =>
      obtain ⟨T', h⟩ := ih (g (.inr z)) T hT
      exact ⟨T', (PMF.mem_support_bind_iff _ _ _).2 ⟨(g (.inr z), T), by simp only [tableHost, hz, hT z v hz]; exact (PMF.mem_support_pure_iff _ _).2 rfl, h⟩⟩
    | none =>
      obtain ⟨T', h⟩ := ih (g (.inr z)) (Function.update T z (some (g (.inr z)))) fun z' r e => by
        by_cases ez : z' = z
        · subst ez; simpa using e
        · exact hT z' r (by rwa [Function.update_of_ne ez] at e)
      refine ⟨T', (PMF.mem_support_bind_iff _ _ _).2 ⟨(g (.inr z), _), ?_, h⟩⟩
      simp only [tableHost, hz]
      refine (PMF.mem_support_map_iff _ _ _).2 ⟨g (.inr z), ?_, rfl⟩
      rcases z with z | z <;> exact PMF.mem_support_uniformOfFintype _
attribute [local irreducible] keyPrepare keyFinish in
/-- Control: a forger that plays the moves of one key generation and then names a signature wins with a positive chance. -/
theorem winnable (G : Γ.Good) (H E) (c : Committee p) (r : ℕ) (hp : Roomy c r 14488) (fit : c.Fit) (hl : #(honest c) ≤ p.procs) (m : Bytes) :
    ∃ l out NG N, out.2.1 = m ∧ 0 < (World.plain H E).Pr (game Γ H E NG N ((fun _ => out) <$> moves (p := p) l)) := by
  let k : KeyDraw := (fun _ => 4, fun _ => 4, fun _ => 0)
  obtain ⟨d, -, -, hd⟩ := key_coins (H := H) (E := E) G c r hp hl k
  obtain ⟨ω, hω⟩ := first_batch c hl d
  obtain ⟨s, name, ⟨hr, -, -, -, hst⟩, n₀, hkey, hc, hroot, nf, -, U, u0, a⟩ := hd ω hω
  replace nf := nf fit
  have all : ∀ x ∈ s.procs, ∃ j, x = (whole ω ⟨.keygen c, r⟩ (listing c 0)).proc U j := fun x hx => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    have hn' : n < (honest c).toList.length := by simpa [n₀] using hn
    have hj : (honest c).toList[n] ∈ honest c := mem_toList.1 (List.getElem_mem hn')
    obtain ⟨n', e, h, -⟩ := a _ hj
    obtain rfl : n = n' := by simpa [listing, hj, (nodup_toList _).idxOf_getElem] using e
    exact ⟨_, Option.some.inj ((List.getElem?_eq_getElem hn).symm.trans h)⟩
  obtain ⟨l, hl⟩ := listed hr fun x hx => by
    obtain ⟨j, rfl⟩ := all x hx
    refine ⟨rfl, fun _ k hk => by cases hk; rfl, fun r h => u0 r (by simpa [Bat.proc] using h), fun D h V e i hi => ?_⟩
    obtain ⟨⟨rfl, -⟩, -⟩ : ((whole ω ⟨.keygen c, r⟩ (listing c 0)).D = D ∧ _) ∧ _ := by simpa [Bat.proc] using e
    exact (mem_honest.1 hi).2
  have B := (reaches p Γ G H E ω).2 s hr
  have kind {j sid y} (h : (j, sid, y) ∈ s.said) : sid.1.kind = .keygen c := by
    obtain ⟨x, hx, -⟩ := B.said _ _ _ h
    obtain ⟨n, -, hn, -, ht, -⟩ := member_spec hx
    obtain ⟨j, rfl⟩ := all x (List.mem_of_getElem? hn)
    rw [← ht]; rfl
  have hs : Online.Short k.key := ⟨by simp [k, KeyDraw.key, Common.size], by simp [k, KeyDraw.key, Common.size]⟩
  obtain ⟨x, σ, h⟩ := Online.zero_accepted H (E k.2.2) hs 0 (Engine.muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m)
  have valid := Online.passOut_valid (a := (k.2.2, E k.2.2)) hs (Online.forward hs Online.inRange_zero h).1
  rw [Engine.accepts_eq] at valid
  refine ⟨l, (name, m, σ), s.born.length, (s.first.map (·.2.2)).sum, rfl, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  rw [show (World.plain H E).env.law _ True = _ from game_mean _ _ _]
  obtain ⟨T, hT⟩ := val_occurs plain (((fun _ => (name, m, σ)) <$> moves l).serve (hostPlain Γ H E ω) (.empty, ())) (fun _ => none) nofun
  refine Engine.Witness.mean_ne_zero (a := ω) (PMF.mem_support_uniformOfFintype _) (Engine.Witness.mean_ne_zero (a := _)
    (by rw [real, Engine.law_aside]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hT, rfl⟩) ?_)
  rw [ind_pos]
  · exact one_ne_zero
  rw [serve_map, val_map]
  dsimp only
  rw [hl, hkey]
  obtain ⟨j₀, hj₀⟩ : (honest c).Nonempty := card_pos.1 (by have := hp.ok.2.1.trans hp.quorum; omega)
  refine ⟨of_eq_true (by injection valid), ⟨j₀, by rw [hst j₀ (hc ▸ hj₀)]; rfl⟩, nf, ⟨hroot.symm ▸ nf, fun y hy old new e => ?_⟩, ?_, le_rfl, le_rfl⟩
  · obtain ⟨-, -, j, v, h⟩ := B.first.2 _ _ _ hy
    cases (kind h).symm.trans e
  · rintro ⟨n, w, b, r', M, V, -, ok, f, h⟩
    have hf : #(p.C ∩ n.com.members) ≤ n.com.f := Name.Fit.com f
    have := ok.2.1
    generalize hJ : ({j | (j, ((⟨.sign n w b, r'⟩ : Task p), M), Engine.Statement.vouch (V ++ [.message m])) ∈ s.said} : Finset (Party p)) = J at h
    obtain ⟨j, hj⟩ : J.Nonempty := card_pos.1 (by omega)
    rw [← hJ, mem_filter] at hj
    cases kind hj.2
/-- At the first committee of the nine parties, for the ordinary game and the strong one. -/
theorem winnable_nine (H E) (m : Bytes) : ∃ (𝒜 : Adversary (nine 7244)) (NG N : ℕ),
    0 < (World.plain H E).Pr (game gyre H E NG N 𝒜) ∧ 0 < (World.plain H E).Pr (Strong.game H E NG N 𝒜) := by
  obtain ⟨l, out, NG, N, -, h⟩ := winnable gyreGood H E first 7244 (roomy_first (n := 7244) le_rfl le_rfl) first_fit
    (by rw [honest_first]; decide) m
  exact ⟨_, NG, N, h, h.trans_le (strong_wider _ _ _)⟩
end Gyre.Reshare.Witness
