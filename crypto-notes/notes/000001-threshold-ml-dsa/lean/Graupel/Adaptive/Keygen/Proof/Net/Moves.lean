import Graupel.Adaptive.Keygen.Proof.Net.Engine
import Graupel.Adaptive.Keygen.Proof.Splits
/-! # Key generation on the lattice engine under adaptive corruption: each move keeps the relation until h falls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Crs Echo Coins scene nth)
open Graupel.Keygen.Whole.Start (merge law_left)
open Graupel.Keygen.Whole.Mirror (with_left)
open Graupel.Keygen.Program (rules held)
open Plays (Real Lone Tied real_moves)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}

/-! ## The pass of a session -/
theorem first_of {α : Type} {l : List α} {p : α → Bool} {i : ℕ} {a : α} (e : l[i]? = some a) (pa : p a)
    (only : ∀ j b, l[j]? = some b → p b → j = i) : l.find? p = some a ∧ l.findIdx p = i := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have below (j) (hj : j < i) : p (l[j]'(hj.trans lt)) = false :=
    Bool.eq_false_iff.2 fun q => hj.ne (only j _ (List.getElem?_eq_getElem _) q)
  exact ⟨List.find?_eq_some_iff_getElem.2 ⟨pa, i, lt, rfl, fun j hj => by simp [below j hj]⟩, (List.findIdx_eq lt).2 ⟨pa, below⟩⟩
section
variable (hN : N ≤ 128) {p : Spare N} {w w' : World N} {τ : Tosses N} {W : Moulin.Engine.World (Far N h)} (net : Linked h p w τ w' W)
include net
theorem Linked.pass (i : ℕ) : Linked h p { w with passed := true } τ { w' with passed := true } { W with passed := [i] } :=
  { net with passed := rfl, new := nofun }
theorem Linked.up {α : Type} {l : List α} (len : l.length = (w.runs h).length) {j : ℕ} {b} (e : l[j]? = some b) :
    ∃ a, (w.runs h)[j]? = some a := ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
include hN
omit hN in
/-- A toss that h will never tag is drawn on both sides. -/
theorem Linked.draw {e d} (open' : ∀ r ∈ d.getLast?, ∀ i, r.nonces h = .inl i → w.Sent h e i) (free : ¬ Owned h w (e, root d)) (y) :
    Linked h (update p (e, root d) (some y)) w (update τ (e, root d) (some y)) w' W := { net with
  source := fun x m => let ⟨d', tag, st⟩ := net.source x m
    ⟨d', tag, { st with coin := fun o => let ⟨v, c, t⟩ := st.coin o
      ⟨v, c, (update_of_ne (fun q => free ⟨d', (congrArg Prod.fst q :) ▸ tag, congrArg Prod.snd q⟩) ..).trans t⟩ }⟩
  fresh := fun z q => by
    by_cases u : z = (e, root d)
    · subst u; exact fun r m => open' r (Option.mem_toList.1 m)
    · exact net.fresh z (by rwa [update_of_ne u] at q)
  spare := fun z q => by
    by_cases u : z = (e, root d)
    exacts [by subst u; simp only [update_self], by simp only [update_of_ne u, net.spare z q]] }
/-- The layer holds the rows of all parties but h. -/
theorem Linked.rows (s d) : w'.rows s d = update (w.rows s d) h.party 0 := by
  funext i
  unfold World.rows nth
  by_cases q : i = h.party
  · subst q
    rw [update_self, dif_pos ((party_val hN h).trans_lt h.2)]
    simp only [party_val hN, Fin.eta]
    generalize e : (w'.runs h).find? _ = o
    rcases o with _ | a'
    · rfl
    obtain ⟨j, run'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some e)
    obtain ⟨a, run⟩ := net.up net.len.1 run'
    obtain ⟨_, _, same, -, twin⟩ := net.each j a run
    cases run'.symm.trans same
    rcases k : a'.kept with _ | x
    · simp only [Option.bind_some, k, Option.elim_none]
    · simp only [Option.bind_some, k, Option.elim_some, twin.empty x k, Option.elim_none]
  · rw [update_of_ne q]
    refine dite_congr rfl (fun l => ?_) fun _ => rfl
    simp only [(net.others ⟨i, l⟩ fun e => q (Fin.ext ((congrArg Fin.val e).trans (party_val hN h).symm))).1]
/-- The static game hands the rows of h to the game with one party. -/
theorem Linked.passes {d} (tag : (h, .final, d) ∈ w.tags) (new : w.passed = false) (s : Crs (Far N h)) (z : Lone T N F) (t : Answers) :
    let i := (w'.runs h).findIdx (·.dg = d)
    far T N F c n h (.pass i ()) (state n s W false z t) = .pure (some (), state n s { W with passed := [i] } true
      (z.1, { z.2.1 with held := w.rows (string s) d h.party, round := 22 }, z.2.2) t) := by
  obtain ⟨ne, i, a, run, -, last⟩ := net.tagged _ d tag
  obtain ⟨rfl, kept, -⟩ := last rfl
  obtain ⟨k, kept⟩ := Option.isSome_iff_exists.1 kept
  obtain ⟨a', b, run', far', twin⟩ := net.each i a run
  have only {j a₂} (e : (w.runs h)[j]? = some a₂) (q : a₂.dg = a.dg) : j = i := net.index e run ne (q ▸ List.suffix_rfl) List.suffix_rfl
  have one := (first_of (p := (·.dg = a.dg)) run (decide_eq_true rfl) fun j _ e q => only e (of_decide_eq_true q)).1
  have two := (first_of (p := (·.dg = a.dg)) run' (decide_eq_true twin.dg) fun j x e q => by
    obtain ⟨y, e'⟩ := net.up net.len.1 e
    obtain ⟨_, _, same, -, t⟩ := net.each j y e'
    cases e.symm.trans same
    exact only e' (t.dg.symm.trans (of_decide_eq_true q))).2
  have three := (first_of (p := fun x => x.party = h ∧ x.dg = named N h a.dg) far' (decide_eq_true ⟨twin.party, twin.digest⟩) fun j x e q => by
    obtain ⟨y, e'⟩ := net.up net.len.2 e
    obtain ⟨_, _, -, same, t⟩ := net.each j y e'
    cases e.symm.trans same
    exact only e' (named_injective (t.digest.symm.trans (of_decide_eq_true q).2))).1
  have ended := twin.kept k kept
  rcases kept' : b.kept with _ | k' <;> rw [kept'] at ended
  · exact ended.elim
  obtain ⟨out, o⟩ := Option.isSome_iff_exists.1 ended.2.2
  intro i'
  rw [show i' = i from two, far_pass hN s W z t a.dg far' three twin.party twin.digest kept' (ended.2.1.symm.trans o) (net.new new)
    (net.tag_iff.2 tag), World.rows, nth, dif_pos ((party_val hN h).trans_lt h.2)]
  simp only [party_val hN, Fin.eta, one, Option.bind_some, kept, Option.elim_some, o, ended.1]
  rfl
end

/-! ## The answers of the game -/
theorem law_later {α : Type} (p : Keygen.Code α) (t : Answers) (τ : Tosses N) : lawWith (ro (tables N)) (later N p) (merge t τ) =
    (lawWith (ro dist) p t).map fun r => (r.1, merge r.2 τ) := law_left (tables N) p t τ
theorem split (X : Tables N) : X = merge (fun z => X (.inl z)) fun z => X (.inr z) := funext fun z => by cases z <;> rfl
variable (loads c n) in
/-- The answers of the game, with their types in the terms of Plays. -/
def plainly (s : Crs (Base N)) (x : Move T N F) (u : World N × Real T N D F) : Code N (x.Ans T N D F × World N × Real T N D F) :=
  answer T N loads D F c n s x u
section
variable (s : Crs (Base N)) (w : World N) (a : Real T N D F)
theorem plainly_base (x) : plainly loads c n s (.base x) (w, a) = (fun r => (r.1, w, r.2)) <$> later N (Plays.real loads c x a) := rfl
theorem plainly_coin (e d) : plainly loads c n s (.coin e d) (w, a) = if Opens e ∧ w.Opened (fallen T N F a.2.2.1) e d then
    (fun x => (some x, w, a)) <$> (call (Sum.inr (e, root d)) : Code N _) else pure (none, w, a) := rfl
theorem plainly_pass (d) : plainly loads c n s (.pass d) (w, a) = if ¬ w.passed ∧ w.Tagged (fallen T N F a.2.2.1) .final d then
    pure ((), { w with passed := true }, a.1, { a.2.1 with held := w.rows s d, round := fun _ => 22 }, a.2.2) else pure ((), w, a) := rfl
theorem plainly_tape (j) : plainly loads c n s (.tape j) (w, a) =
    pure (if j.party ∈ fallen T N F a.2.2.1 then w.tape j else [], w, a) := rfl
end
/-- The fallen parties stay fallen, and they stay fewer than T. -/
theorem plainly_moves {s x} {u : World N × Real T N D F} {X r} (hr : r ∈ (lawWith (ro (tables N)) (plainly loads c n s x u) X).support) :
    fallen T N F u.2.2.2.1 ⊆ fallen T N F r.1.2.2.2.2.1 ∧ (#(fallen T N F u.2.2.2.1) < T → #(fallen T N F r.1.2.2.2.2.1) < T) := by
  obtain ⟨w, a⟩ := u
  rcases x with x | j | ⟨j, i, y, held⟩ | ⟨e, d⟩ | d | j
  · rw [plainly_base] at hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [split X, law_later] at hy
    obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨(real_moves hy').1, (real_moves hy').2.1⟩
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨Subset.rfl, id⟩
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨Subset.rfl, id⟩
  · rw [plainly_coin] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨Subset.rfl, id⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨Subset.rfl, id⟩
  · rw [plainly_pass] at hr
    split_ifs at hr <;> (rw [mem_lawWith_pure.1 hr]; exact ⟨Subset.rfl, id⟩)
  · rw [mem_lawWith_pure.1 hr]; exact ⟨Subset.rfl, id⟩
variable (loads c n h) in
/-- The answers of the game, where the toss of a tag of h is drawn at once. -/
def eager (s : Crs (Base N)) (x : Move T N F) (u : World N × Real T N D F) : Code N (x.Ans T N D F × World N × Real T N D F) :=
  plainly loads c n s x u >>= fun r => touch h r.2.1 >>= fun _ => pure r
theorem eager_stays (s x) (u : (World N × Real T N D F) × Tables N) (lost : h.party ∈ fallen T N F u.1.2.2.2.1) :
    ∀ r ∈ (under (ro (tables N)) (eager loads c n h s) x u).support, h.party ∈ fallen T N F r.2.1.2.2.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨y, hy, rest⟩ := mem_lawWith_seq.1 hy
  obtain ⟨_, -, rest⟩ := mem_lawWith_seq.1 rest
  rw [mem_lawWith_pure.1 rest]
  exact (plainly_moves hy).1 lost

/-! ## The relation on whole states -/
variable (n) in
/-- The tables agree, the worlds are linked, the later games are tied, and all parties wait until a session has passed. -/
def Joined (s : Crs (Far N h)) (u : (World N × Real T N D F) × Tables N) (v : (World N × Desk D × Spare N) × Stat T N F c h × Answers) : Prop :=
  ∃ t τ W z, u.2 = merge t τ ∧ v.2 = state n s W u.1.1.passed z t ∧ Linked h v.1.2.2 u.1.1 τ v.1.1 W ∧
    Tied T N h.party D F u.1.2 v.1.2.1 z ∧ (u.1.1.passed = false → ∀ j, u.1.2.2.1.round j = 21)
theorem joined_step (tr : Transports) (fit : Plays.Fit T N h.party) (s : Crs (Far N h)) (x : Move T N F) (u v) (e : Joined n s u v) :
    Coupled (fun r r' => h.party ∈ fallen T N F r.2.1.2.2.2.1 ∨ r.1 = r'.1 ∧ Joined n s r.2 r'.2) 1 0
      (under (ro (tables N)) (eager loads c n h (string s)) x u)
      (under (far T N F c n h) (serving T N loads D F c n h (string s)) x v) := by
  obtain ⟨⟨w, a⟩, _⟩ := u
  obtain ⟨⟨w', k, p⟩, _⟩ := v
  obtain ⟨t, τ, W, z, rfl, rfl, net, tied, waits⟩ := e
  dsimp only at net tied waits
  have hN := fit.2.1
  have same : k.fallen = fallen T N F a.2.2.1 := tied.fallen
  have still {α : Type} (y : α) {τ p w₂ w₂' W₂ a₂} (net : Linked h p w₂ τ w₂' W₂) :
      lawWith (ro (tables N)) (touch h w₂ >>= fun _ => pure (y, w₂, (a₂ : Real T N D F))) (merge t τ) = .pure ((y, w₂, a₂), merge t τ) := by
    rw [lawWith_seq, touch_old hN net, PMF.pure_bind]; rfl
  have go (y) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Joined n s (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro (tables N)) (((fun r => (r.1, r.2, a)) <$> leftward n s (fallen T N F a.2.2.1) y w) >>= fun r =>
        touch h r.2.1 >>= fun _ => pure r) (merge t τ))
      (lawWith (far T N F c n h) ((fun r => (r.1, r.2, k, p)) <$> rightward T F c n s k.fallen y w') (state n s W w.passed z t)) := by
    have : (((fun r => (r.1, r.2, a)) <$> leftward n s (fallen T N F a.2.2.1) y w) >>= fun r => touch h r.2.1 >>= fun _ => pure r) =
        (fun r => (r.1, r.2, a)) <$> touched h (leftward n s (fallen T N F a.2.2.1) y w) := by
      simp only [touched, bind_map_left, _root_.map_bind, map_pure]
    rw [this, lawWith_map, lawWith_map, same]
    refine Coupled.map ((engine_went hN net tr tied.safe y).mono ?_ le_rfl le_rfl)
    rintro r r' ⟨e, b, τ, W, e₁, e₂, net⟩
    exact ⟨e, t, τ, W, z, e₁, b ▸ e₂, net, tied, fun q => waits (b ▸ q)⟩
  refine Coupled.map ?_
  dsimp only
  rcases x with x | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j
  · have left : lawWith (ro (tables N)) (eager loads c n h (string s) (.base x) (w, a)) (merge t τ) =
        (lawWith (ro dist) (Plays.real loads c x a) t).map fun r => ((r.1.1, w, r.1.2), merge r.2 τ) := by
      refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((lawWith_map ..).trans (congrArg (PMF.map _) (law_later ..)))).trans ?_)
      refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun r => ?_)))
      exact (lawWith_seq ..).trans ((congrArg (PMF.bind · _) (touch_old hN net)).trans (PMF.pure_bind ..))
    have right : lawWith (far T N F c n h) (serving T N loads D F c n h (string s) (.base x) (w', k, p)) (state n s W w.passed z t) =
        (lawWith (ro dist) ((playing T N h.party F loads D x k).serve (Plays.alone T N h.party F c) z) t).map fun r =>
          ((r.1.1.1, w', r.1.1.2, p), state n s W w.passed r.1.2 r.2) :=
      (lawWith_map ..).trans ((congrArg (PMF.map _) (far_onward ..)).trans (PMF.map_comp ..))
    rw [left, right]
    refine Coupled.map ((with_left (Plays.keeps_all fit x a k z t tied) fun r hr => (real_moves hr).2.2).mono ?_ le_rfl le_rfl)
    rintro r r' ⟨stay, lost | ⟨e₁, e₂, tied⟩⟩
    exacts [.inl lost, .inr ⟨e₁, r.2, τ, W, r'.1.2, rfl, e₂ ▸ rfl, net, tied, fun q => stay (waits q)⟩]
  · exact (go (.inl j)).mono (fun _ _ => .inr) le_rfl le_rfl
  · exact (go (.inr (j, i, r, held))).mono (fun _ _ => .inr) le_rfl le_rfl
  · simp only [eager, plainly_coin, serving, same, net.opened_iff]
    split_ifs with l
    · rw [bind_map_left, lawWith_seq, lawWith_map, look, net.tags]
      generalize q : List.find? _ w.tags = o
      rcases o with _ | ⟨j, e', d'⟩
      swap
      · have found := List.find?_some q
        obtain ⟨rfl, rfl, same⟩ := of_decide_eq_true found
        have m := List.mem_of_find?_eq_some q
        rw [← same, toss_some (net.coin hN l.1 m), PMF.pure_bind, still _ net, Option.elim_some, lawWith_map, far_toss hN net l.1 m,
          PMF.pure_map, PMF.pure_map]
        exact Coupled.pure (.inr ⟨rfl, t, τ, W, z, rfl, rfl, net, tied, waits⟩)
      have free : ¬ Owned h w (e, root d) := fun ⟨d', m, r⟩ => by simpa [r] using List.find?_eq_none.1 q _ m
      rw [Option.elim_none, net.spare _ free]
      rcases v : τ (e, root d) with _ | y
      · rw [toss_none v, PMF.bind_map, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
        refine Keygen.Whole.Mirror.bind_same _ fun y _ => ?_
        have net' := net.draw (l.2 h tied.safe) free y
        exact (congrArg (Coupled _ 1 0 · _) (still (some y) net')).mpr (Coupled.pure (.inr ⟨rfl, t, _, W, z, rfl, rfl, net', tied, waits⟩))
      · rw [toss_some v, PMF.pure_bind, still _ net]
        exact (congrArg (Coupled _ 1 0 _) (PMF.pure_map ..)).mpr (Coupled.pure (.inr ⟨rfl, t, τ, W, z, rfl, rfl, net, tied, waits⟩))
    · rw [pure_bind, still _ net]
      exact Coupled.pure (.inr ⟨rfl, t, τ, W, z, rfl, rfl, net, tied, waits⟩)
  · simp only [eager, plainly_pass, serving, same, net.tagged_iff, net.passed]
    split_ifs with l
    · have new : w.passed = false := Bool.eq_false_iff.2 l.1
      have right := net.passes (c := c) (n := n) hN (l.2 h tied.safe) new s z t
      rw [new]
      refine Eq.mpr (congrArg₂ (Coupled _ 1 0) (still () (net.pass 0)) ((lawWith_map ..).trans ((congrArg (PMF.map _)
        ((lawWith_call ..).trans right)).trans (PMF.pure_map ..)))) (Coupled.pure (.inr ⟨trivial, t, τ, _, _, rfl, rfl, net.pass _, ?_, nofun⟩))
      rw [net.rows hN, ← same]
      exact Plays.tied_enter fit tied (waits new) _
    · rw [pure_bind, still _ net]
      exact Coupled.pure (.inr ⟨trivial, t, τ, W, z, rfl, rfl, net, tied, waits⟩)
  · simp only [eager, plainly_tape, serving, same]
    rw [pure_bind, still _ net]
    refine Coupled.pure (.inr ⟨ite_congr rfl (fun m => ?_) fun _ => rfl, t, τ, W, z, rfl, rfl, net, tied, waits⟩)
    exact (net.others j fun q => tied.safe (q ▸ m)).2.symm
end Graupel.Adaptive.Keygen.Net
