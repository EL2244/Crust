import Refine.Nunatak.Statement.Collision
import Refine.Nunatak.Proof.Keygen.Bind.Top
import Refine.Nunatak.Proof.Keygen.Bind.Sid
import Refine.Nunatak.Proof.Keygen.Bound.Top
/-! # Equal digests, and the finder of collisions -/
noncomputable section
namespace Refine.Nunatak.Keygen.Collision
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (padLength Coded code padName linkMac Takes)
open Linked (Outside Identity Keyed)
open Engine.Keygen.Bind (Note byFunction)

theorem bound_digest [nunatak.Ext] {H : Hashes} {At step last b} (G : BindCalls H At step last b) {x st keys z y} (h : At x st)
    (k : ∀ p, (identityKeys keys p).length < 2 ^ 30) (e : nunatak.keygen.Keygen.bind x keys z = ok (.Ok y)) :
    ∃ u : State H, u.stage = 2 ∧ At y.1.state u ∧ bytes y.1.digest.val = digestOf H (b st) (identityKeys keys) u := by
  have g := Keygen.of_spec (G.bind x st keys z h k) e
  generalize (if st.stage ≠ 1 then _ else _ : Except nunatak.Abort _) = w at g
  cases w with
  | error a => exact g.elim
  | ok z => exact ⟨z.2, g.2.1, g.1, g.2.2.1⟩
theorem heard_eq {H : Hashes} {y : nunatak.keygen.Bound} {u : State H} (a : ∀ j : Party, ∃ h ∈ u.heard₀ j, h.2.length = 2 - j.val ∧
      bytes ((y.state.heard.val[0]!).val[j.val]!).val = helloBytes H h) :
    heardBy y = (fun p => helloBytes H ((u.heard₀ p).getD default)) ∧ ∀ p : Party, ((u.heard₀ p).getD default).2.length = 2 - p.val := by
  refine ⟨funext fun p => ?_, fun p => ?_⟩ <;> obtain ⟨v, hv, l, e⟩ := a p <;> rw [Option.mem_def.1 hv]
  exacts [e, l]
theorem agreed : Agreed := by
  intro W _ H R own own' x x' st st' keys keys' z z' y y' k e e' d clash same
  obtain ⟨G, I, Nm, -⟩ := bound W H R
  refine ⟨fun h h' => ?_, fun K h h' => ?_, fun K K' h h' => ?_⟩
  · obtain ⟨u, s, a, b⟩ := bound_digest (G own) h (fun p => (k p).1) e
    obtain ⟨x₁, l₁⟩ := heard_eq (y := y.1) fun j => a.hello j (.inr s)
    obtain ⟨u', s', a', b'⟩ := bound_digest (G own') h' (fun p => (k p).2) e'
    obtain ⟨x₂, l₂⟩ := heard_eq (y := y'.1) fun j => a'.hello j (.inr s')
    refine (Classical.em (runInput (roleByte st.roles) (identityKeys keys) (heardBy y.1) =
      runInput (roleByte st'.roles) (identityKeys keys') (heardBy y'.1))).imp (fun eq => ?_) fun ne =>
      ⟨ne, by simp only [x₁, x₂]; exact b.symm.trans (d ▸ b')⟩
    simp only [same, x₁, x₂] at eq ⊢
    obtain ⟨r, q, t⟩ := (apart H st.roles _ _ _ _ k fun p => ⟨l₁ p, l₂ p⟩).2 st'.roles eq
    exact ⟨r, q, funext fun p => congrArg _ (congrFun t p)⟩
  · obtain ⟨u, s, a, b⟩ := bound_digest (G own) h (fun p => (k p).1) e
    obtain ⟨x₁, l₁⟩ := heard_eq (y := y.1) fun j => a.hello j (.inr s)
    obtain ⟨u', s', a', b'⟩ := bound_digest (I own' K) h' (fun p => (k p).2) e'
    obtain ⟨x₂, l₂⟩ := heard_eq (y := y'.1) fun j => a'.hello j (.inr s')
    simp only [clash, x₁, x₂]
    exact ⟨(apart H st.roles _ _ _ _ k fun p => ⟨l₁ p, l₂ p⟩).1, b.symm.trans (d ▸ b')⟩
  · obtain ⟨u, s, a, b⟩ := bound_digest (I own K) h (fun p => (k p).1) e
    obtain ⟨x₁, l₁⟩ := heard_eq (y := y.1) fun j => a.hello j (.inr s)
    obtain ⟨u', s', a', b'⟩ := bound_digest (I own' K') h' (fun p => (k p).2) e'
    obtain ⟨x₂, l₂⟩ := heard_eq (y := y'.1) fun j => a'.hello j (.inr s')
    refine (Classical.em (runInput 0 (identityKeys keys) (heardBy y.1) = runInput 0 (identityKeys keys') (heardBy y'.1))).imp
      (fun eq => ?_) fun ne => ⟨ne, by simp only [x₁, x₂]; exact b.symm.trans (d ▸ b')⟩
    simp only [same, x₁, x₂] at eq ⊢
    obtain ⟨-, q, t⟩ := Nm 0 0 _ _ _ _ (by norm_num) (by norm_num) k (fun p => ⟨l₁ p, l₂ p⟩) eq
    exact ⟨q, funext fun p => congrArg _ (congrFun t p)⟩

variable {B : Hashes} {Yb α : Type} [Fintype Yb] [Nonempty Yb] (h : Coded) (c : Party) (keys : Identity)
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field)
theorem picks {N : List (Note (kem B))} (x : Joined.Bound.Clash keys N) : (pick B (inputs keys N)).1 ≠ (pick B (inputs keys N)).2 ∧
    read64 (B.sha (pick B (inputs keys N)).1) = read64 (B.sha (pick B (inputs keys N)).2) := by
  obtain ⟨n, a, n', a', i, i', s, s', ne, eq⟩ := x
  have mem {n i} (a : n ∈ N) (s : (n.digest i).isSome) : Bound.hashed B keys n i ∈ inputs keys N := by
    obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 s
    exact List.mem_flatMap.2 ⟨n, a, List.mem_filterMap.2 ⟨i, List.mem_finRange i, by rw [e]; rfl⟩⟩
  unfold pick
  rcases e : (inputs keys N ×ˢ inputs keys N).find? fun y => y.1 ≠ y.2 ∧ read64 (B.sha y.1) = read64 (B.sha y.2) with _ | y
  · exact absurd (decide_eq_true ⟨ne, eq⟩) (List.find?_eq_none.1 e (_, _) (List.mem_product.2 ⟨mem a s, mem a' s'⟩))
  · have := List.find?_some e
    rw [e]
    exact of_decide_eq_true this
theorem picks_back {N : List (Note (kem B))} (x : (pick B (inputs keys N)).1 ≠ (pick B (inputs keys N)).2 ∧
    read64 (B.sha (pick B (inputs keys N)).1) = read64 (B.sha (pick B (inputs keys N)).2)) : Joined.Bound.Clash keys N := by
  unfold pick at x
  rcases e : (inputs keys N ×ˢ inputs keys N).find? fun y => y.1 ≠ y.2 ∧ read64 (B.sha y.1) = read64 (B.sha y.2) with _ | y
  · rw [e] at x; exact absurd rfl x.1
  · rw [e] at x
    have m := List.mem_of_find?_eq_some e
    obtain ⟨a, b⟩ := y
    obtain ⟨ma, mb⟩ := List.mem_product.1 m
    obtain ⟨n, hn, hi⟩ := List.mem_flatMap.1 ma
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hi
    obtain ⟨n', hn', hi'⟩ := List.mem_flatMap.1 mb
    obtain ⟨i', -, hi'⟩ := List.mem_filterMap.1 hi'
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hi'
    exact ⟨n, hn, n', hn', i, i', by simp [hd], by simp [hd'], x.1, x.2⟩
theorem found_eq (P : Engine.Keygen.Bind.Adversary field (kem B) Yb α) :
    Engine.Keygen.Bind.chance c (code h) (padName B) (linkMac B) F expandA (byFunction (Bound.digest B keys))
      (fun _ => Joined.Bound.Clash keys) P = found h c keys F P := by
  have E : (fun (_ : α) => Joined.Bound.Clash (B := B) keys) = fun _ N => (pick B (inputs keys N)).1 ≠ (pick B (inputs keys N)).2 ∧
      read64 (B.sha (pick B (inputs keys N)).1) = read64 (B.sha (pick B (inputs keys N)).2) :=
    funext fun _ => funext fun N => propext ⟨picks keys, picks_back keys⟩
  rw [E]
  unfold found collision finder Engine.Keygen.Bind.chance
  rw [via_map, via_map]
  refine congrArg _ ?_
  rw [bind_map_left, ← bind_pure_comp]
  refine congrArg₂ _ (congrArg₂ Prog.via (funext fun x => by cases x <;> rfl) rfl) (funext fun a => ?_)
  beta_reduce
  generalize pick B _ = y
  rfl
theorem finds : Finds := ⟨fun h _ F c keys P _ => congrArg (· + _) (found_eq h c keys F P), fun W h B C Yb α _ _ F c keys A t e k => by
  rw [Bound.carried_from bound W h B C Yb α F c keys _ A t e k]
  refine le_of_le_of_eq ?_ (found_eq h c keys F _)
  rw [Engine.Keygen.Bind.chance_eq, Engine.Keygen.Bind.chance_eq]
  exact Env.pr_mono_map _ _ fun y _ ⟨n, a, n', a', i, i', s, s', ne, eq⟩ => ⟨n, a, n', a', i, i', s, s', ne, congrArg _ eq⟩⟩

end Refine.Nunatak.Keygen.Collision
