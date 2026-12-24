import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Moves
/-! # The layer hides the secrets of h: a fall -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Point View honest follows)
open Graupel.Keygen.Whole.Mirror (map_same)
open Graupel.Keygen.Links (Tools Seat Peer)
open Graupel.Keygen.Links.Trim (Near Calm)
open Graupel.Release (Entry)
open _root_.Graupel.Adaptive.Keygen.One (mem_fallen fallen_corrupt signing_corrupt)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare} {P : Stand}
  {k : Desk Λ} {j : Party}

/-! ## The writes -/
/-- The program writes only cells that meet W. -/
def Writes (W : Spot ⊕ Secret Λ → Prop) : Ask ⊕ Note Λ → Prop | .inr (.write z _) => W z | _ => False
theorem written {W} {α : Type} {p : Base Λ α} (hp : Calm (Writes W) p) (t : Answers × Notes Λ) :
    ∀ r ∈ (lawWith tables p t).support, ∀ z, ¬ W z → r.2.2 z = t.2 z := by
  induction p generalizing t with
  | ret a => intro r hr z _; rw [mem_lawWith_pure.1 hr]
  | draw l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) t r hb
  | ask x f ih =>
    intro r hr z hz
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | (_ | ⟨z', v⟩ | _ | _) <;> try exact hp.1.elim
    simp only [tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
    rw [ih y.1 (hp.2 _) y.2 r hb z hz, hy]
    exact update_of_ne (f := t.2) (fun a : z = z' => hz (by rw [a]; exact hp.1)) _
/-- A list of writes at different cells leaves each written value in the table. -/
theorem each_written {n : ℕ} (S : Fin n → Prop) [DecidablePred S] (z : Fin n → Spot ⊕ Secret Λ) (y : (i : Fin n) → Cell.Ans Λ (.inr (z i)))
    (apart : ∀ a b, S a → S b → z a = z b → a = b) (t : Answers × Notes Λ) :
    ∀ r ∈ (lawWith tables (each n fun i => if S i then (note (.write (z i) (y i)) : Base Λ _) else pure ()) t).support,
      ∀ i, S i → r.2.2 (z i) = some (y i) := by
  induction n generalizing t with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r hr i hi
    rw [each_succ] at hr
    obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine Fin.cases (fun hi => ?_) (fun i hi => ih _ _ _ (fun a b ha hb e => Fin.succ_injective _ (apart _ _ ha hb e)) _ v hv i hi) i hi
    rw [if_pos hi, law_write, PMF.mem_support_pure_iff] at hu
    have calm : Calm (Writes fun x => ∃ i : Fin n, S i.succ ∧ x = z i.succ)
        (each n fun i => if S i.succ then (note (.write (z i.succ) (y i.succ)) : Base Λ _) else pure ()) :=
      Near.each fun i => Near.ite (fun a => ⟨⟨i, a, rfl⟩, fun _ => trivial⟩) fun _ => trivial
    rw [written calm _ v hv _ fun ⟨i, a, b⟩ => (Fin.succ_ne_zero i (apart _ _ hi a b).symm).elim, hu]
    exact update_self (z 0) _ t.2
/-- The parties in the input of a stored key. -/
def pairOf : Spot ⊕ Secret Λ → Option (Party × Party) | .inr (.inl (_, a, b, .stored _)) => some (a, b) | _ => none
theorem pairOf_cell (w : Vault Λ) (i j s) : pairOf (.inr (.inl (w.cell i j s))) = some (min i j, max i j) := by
  unfold Vault.cell turned; split_ifs <;> rfl
theorem pair_eq {i j a b : Party} (e : (min i j, max i j) = (min a b, max a b)) : i = a ∧ j = b ∨ i = b ∧ j = a := by
  have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
  rcases le_total i j with u | u <;> rcases le_total a b with v | v <;> simp_all
section
variable (T N h e k j)
/-- The three groups of writes. -/
def onPoint (x : Point) : Base Λ Unit := let d := (k.seats h).dealt; let n := (k.vault.store.1.names h j, min h j, max h j); let u := e.dealt j
  if k.dealt then (if j ∈ follows T N h then note (.write (.inr (.inl (n, h, j, .point d.1 d))) (u.1, x, u.2.2))
    else note (.write (.inr (.inl (n, h, j, .encrypt d.1 d))) (u.1, e.sealed j - x, u.2.2))) else pure ()
def onKeys (K : Party → Key) : Base Λ (Party → Unit) := each 128 fun i => if i ∈ honest N k.fallen ∧ i ≠ j then
  note (.write (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) ((e.hidden (min i j, max i j)).1, (e.hidden (min i j, max i j)).2.1, K i))
  else pure ()
def onCoin (y : RQ) (K : Party → Key) : Base Λ Unit := if (k.seats j).round = 32 then
  note (.write (.inr (.inr (.coinKey j (k.seats j).hist (Λ.record (y, update K j 0))))) ((e.coins j).1, (e.coins j).2.1, (e.coins j).2.2.1, K j))
  else pure ()
theorem shows_eq (x y K) : (k.shows T N h e j x y K : Base Λ _) = onPoint T N h e k j x >>= fun _ =>
    (if k.handle.isSome then onKeys N e k j K else pure fun _ => ()) >>= fun _ => onCoin e k j y K := by
  unfold Desk.shows onPoint onKeys onCoin
  dsimp only
  split_ifs <;> rfl
end
/-- What the writes at the fall of j leave in the tables. -/
theorem shows_leaves {x y K} {t : Answers × Notes Λ} {r} (hr : r ∈ (lawWith tables (k.shows T N h e j x y K) t).support) :
    (∀ z, r.2.2 (.inl z) = t.2 (.inl z)) ∧
    (∀ a b s, a ≠ j → b ≠ j → r.2.2 (.inr (.inl (k.vault.cell a b s))) = t.2 (.inr (.inl (k.vault.cell a b s)))) ∧
    (k.handle.isSome → ∀ i ∈ honest N k.fallen, i ≠ j → ∃ u, r.2.2 (.inr (.inl (k.vault.cell i j (k.seats i).hist.1))) = some u ∧ u.2.2 = K i) := by
  let W (z : Spot ⊕ Secret Λ) : Prop := z.isRight ∧ ∀ p ∈ pairOf z, p.1 = j ∨ p.2 = j
  have one (z v) (a : W z) : Calm (Writes W) (note (.write z v) : Base Λ _) := ⟨a, fun _ => trivial⟩
  have cell (i s) : W (.inr (.inl (k.vault.cell i j s))) := ⟨rfl, fun p m => by
    rw [pairOf_cell] at m; cases m; rcases le_total i j with u | u <;> simp [u]⟩
  rw [shows_eq] at hr
  have all : Calm (Writes W) (onPoint T N h e k j x >>= fun _ =>
      (if k.handle.isSome then onKeys N e k j K else pure fun _ => ()) >>= fun _ => onCoin e k j y K) :=
    Near.seq (calm_ite (calm_ite (one _ _ ⟨rfl, nofun⟩) (one _ _ ⟨rfl, nofun⟩)) trivial) fun _ => Near.seq
      (calm_ite (Near.each fun i => calm_ite (one _ _ (cell ..)) trivial) trivial) fun _ => calm_ite (one _ _ ⟨rfl, nofun⟩) trivial
  refine ⟨fun z => written all t r hr _ fun a => (nomatch a.1), fun a b s ha hb => written all t r hr _ fun m => ?_, fun st i hi ne => ?_⟩
  · have := m.2 _ (pairOf_cell ..)
    rcases le_total a b with u | u <;> simp_all
  obtain ⟨u, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
  rw [if_pos st] at hv
  have := each_written (fun i => i ∈ honest N k.fallen ∧ i ≠ j) (fun i => .inr (.inl (k.vault.cell i j (k.seats i).hist.1))) _
    (fun a b ha hb m => by
      have := congrArg pairOf m
      rw [pairOf_cell, pairOf_cell] at this
      exact (pair_eq (Option.some.inj this)).elim And.left fun u => absurd u.1 ha.2) _ v hv i ⟨hi, ne⟩
  have last : Calm (Writes (pairOf · = none)) (onCoin e k j y K) := calm_ite ⟨rfl, fun _ => trivial⟩ trivial
  refine ⟨_, (written last _ r hr _ ?_).trans this, rfl⟩
  rw [pairOf_cell]; nofun
/-- The writes read the point, the share and the keys only where both games hold the same values. -/
theorem shows_veiled {a b L x x' y y' K K'} (ex : k.dealt → x' = x) (ek : k.handle.isSome → ∀ i ∈ honest N k.fallen, i ≠ j → K' i = K i)
    (es : (k.seats j).round = 32 → y' = y ∧ K' = K) :
    ((veiled h k a b L).shows T N h e j x' y' K' : Base Λ _) = k.shows T N h e j x y K := by
  have e₁ : onPoint T N h e (veiled h k a b L) j x' = onPoint T N h e k j x := by
    unfold onPoint
    rw [veiled_seats, veil_dealt]
    exact ite_congr rfl (fun d => by rw [ex d]; rfl) fun _ => rfl
  have e₂ (s : k.handle.isSome) : onKeys N e (veiled h k a b L) j K' = onKeys N e k j K :=
    congrArg _ (funext fun i => ite_congr rfl (fun m => by rw [ek s i m.1 m.2, veiled_seats, veil_hist]; rfl) fun _ => rfl)
  have e₃ : onCoin e (veiled h k a b L) j y' K' = onCoin e k j y K := by
    unfold onCoin
    rw [veiled_seats, veil_hist]
    exact ite_congr (by rw [veil_round]) (fun s => by rw [(es s).1, (es s).2]) fun _ => rfl
  rw [shows_eq, shows_eq, e₁, e₃]
  exact congrArg _ (funext fun _ => congrArg (· >>= _) (ite_congr rfl e₂ fun _ => rfl))

/-! ## The fall -/
theorem keeps_fall (j) : Keeps T N h loads F c e P (fun _ _ => True) (.inl (.fall j) : Call Λ T N F ⊕ Names) := by
  rintro whole ⟨k, g, l⟩ _ ⟨n, K, z, g', l'⟩ t o -
  obtain ⟨a, b, L, rfl, pts⟩ := o.cover
  obtain rfl : l' = l := o.record
  rw [serving, middle, serve_ite]
  by_cases lt : N ≤ j.val
  · rw [if_pos lt, if_pos (.inl lt)]; exact Coupled.pure ⟨rfl, rfl, o⟩
  rw [if_neg lt, serve_seq, serve_move]
  by_cases m : j = h
  · rw [if_pos (.inr m), if_neg (show ¬ z.Open T N h F (.corrupt j) from not_not.2 m)]
    simp only [pure_bind, refusal, Option.elim_none, serve_pure]
    exact Coupled.pure ⟨rfl, rfl, o⟩
  rw [if_neg (not_or.2 ⟨lt, m⟩), if_pos (show z.Open T N h F (.corrupt j) from m), signing_corrupt, signing_corrupt, o.games.fallen]
  by_cases may : #(fallen T N F g) + 1 < T ∧ j ∉ fallen T N F g
  swap
  · simp only [if_neg may, onOver_pure, map_pure, pure_bind, Option.elim_none, serve_pure]
    exact Coupled.pure ⟨rfl, rfl, o⟩
  rw [if_pos may, if_pos may]
  have fell : k.fallen = fallen T N F g := o.fallen
  have hj : j ∈ honest N k.fallen := mem_honest.2 ⟨not_le.1 lt, fell ▸ may.2⟩
  have G := o.games; have s := o.sync; have w := o.order
  dsimp only at G s w pts
  have point : z.point j = z.given j := by rw [Solo.point, s.lift]; exact add_zero _
  have seat : ({ (veiled h k a b L).seats j with points := ((veiled h k a b L).seats j).points + (L j).elim 0 (z.given j - ·) } : Seat Λ) =
      k.seats j := by
    have : a j + (L j).elim 0 (z.given j - ·) = (k.seats j).points := by
      rcases q : L j with _ | y
      exacts [(add_zero _).trans (pts.other j m q).symm, ((pts.got j y q).2.2.1 (mem_honest.1 hj).2).symm]
    rw [veiled_seats, veil_points, this, veil, if_neg m]
  have state : (if (k.seats j).round = 32 then trimmed N (g'.state j) else blank T N j) = g.state j := by
    split_ifs with q
    · obtain ⟨d, st⟩ := Option.isSome_iff_exists.1 (w.stored j q).2
      obtain ⟨v, -, all⟩ := G.after d st
      exact ((if_pos q).mp (all j hj).2.2.2.2.2).symm
    · exact (G.idle j q).symm
  simp only [onOver_pure, map_pure, pure_bind, Option.elim_some, serve_seq, serve_shows, bind_map_left, serve_pure]
  erw [serve_point]
  rw [fallen_corrupt, if_pos (mem_insert_self ..), pure_bind, point]
  dsimp only [Option.getD_some]
  rw [shows_veiled (x := k.vault.given j) (y := (g.state j).1.secrets.share)
    (K := if (k.seats j).round = 32 then (g.state j).1.secrets.keys else fun i => P.keys (min j i, max j i))
    (fun d => (pts.after d j ⟨not_le.1 lt, m⟩).symm) (fun st i hi ne => ?_) fun q => by rw [← state, if_pos q, if_pos q]; exact ⟨rfl, rfl⟩]
  swap
  · obtain ⟨d, st⟩ := Option.isSome_iff_exists.1 st
    obtain ⟨v, -, all⟩ := G.after d st
    have key := (all j hj).2.2.2.2.1 i ⟨(mem_honest.1 hi).1, ne⟩
    rw [Keyed, if_neg (mem_honest.1 hi).2] at key
    rw [← state]
    split_ifs with q
    · rfl
    · exact (if_pos (mem_honest.1 hi).1).trans key
  rw [bind_pure_comp, bind_pure_comp, lawWith_map, lawWith_map]
  refine map_same _ fun r hr => ⟨congrArg some (Prod.ext seat.symm ?_), rfl, ?_⟩
  · show g.state j = if ((veiled h k a b L).seats j).round = 32 then trimmed N (g'.state j) else blank T N j
    rw [veiled_seats, veil_round, state]
  obtain ⟨w1, w2, w3⟩ := shows_leaves hr
  have sub {i} (hi : i ∈ honest N (insert j k.fallen)) : i ∈ honest N k.fallen ∧ i ≠ j := by
    rw [mem_honest, mem_insert, not_or] at hi
    exact ⟨mem_honest.2 ⟨hi.1, hi.2.2⟩, hi.2.1⟩
  refine ⟨fun q => (mem_insert.1 q).elim (fun q => m q.symm) o.safe, (congrArg (insert j) fell).trans (fallen_corrupt g j).symm, o.named, o.keys, rfl,
    { w with listed := fun i hi => w.listed i (sub hi).1, out := fun i => (w.out i).trans (subset_insert ..) },
    ⟨update a j (k.seats j).points, b, L, ?_, pts.early, pts.late, fun i y q => ?_, fun i ne q => ?_, pts.own, pts.before, pts.after⟩,
    { s with last := fun y q => ⟨(s.last y q).1, (s.last y q).2.1, (w1 _).trans (s.last y q).2.2⟩ },
    congrArg (Log.add · _) G.log, G.idle, G.before, fun d st => ?_⟩
  · refine congrArg (fun s => ({ veiled h k a b L with fallen := insert j k.fallen, seats := s } : Desk Λ)) ?_
    refine (congrArg (update _ j) (seat.trans (show _ = veil h j (k.seats j) (k.seats j).points by rw [veil, if_neg m]))).trans ?_
    rw [veiled_update, update_eq_self]
  · obtain ⟨a1, a2, a3, a4⟩ := pts.got i y q
    refine ⟨a1, a2, fun u => ?_, a4⟩
    rw [update_of_ne fun v : i = j => u (mem_insert.2 (.inl v))]
    exact a3 fun v => u (mem_insert_of_mem v)
  · by_cases v : i = j
    · rw [v, update_self]
    · rw [update_of_ne v]; exact pts.other i ne q
  · obtain ⟨v, pub, all⟩ := G.after d st
    refine ⟨v, pub, fun i hi => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := all i (sub hi).1
    refine ⟨a1, a2, a3, a4, fun u hu => ?_, a6⟩
    have key := a5 u hu
    unfold Keyed at key ⊢
    by_cases q : u = j
    · subst q
      obtain ⟨y, e1, e2⟩ := w3 (by rw [st]; rfl) i (sub hi).1 (sub hi).2
      rw [if_neg (mem_honest.1 hj).2] at key
      refine (if_pos (mem_insert_self ..)).mpr ⟨y, e1, key.trans (Eq.symm (e2.trans ?_))⟩
      have own := (all u hj).2.2.2.2.1 i ⟨(mem_honest.1 (sub hi).1).1, (sub hi).2⟩
      rw [Keyed, if_neg (mem_honest.1 (sub hi).1).2] at own
      rw [min_comm, max_comm, ← state]
      split_ifs with v
      · exact (if_pos (mem_honest.1 (sub hi).1).1).trans own
      · rfl
    · dsimp only
      simp only [mem_insert, q, false_or]
      rwa [w2 _ _ _ (sub hi).2 q]
end Graupel.Adaptive.Keygen.Wire.Hide
