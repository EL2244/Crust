import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.PartnerStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Main
/-! # The steps toward a corrupt partner: proofs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure)
namespace Partner
variable {G : Setup}
theorem one_send (K : MoulinMajority.Kem) (i j : Party G) (spare hedge s t parts) (y : Bytes) (ρ) (b : RealKem.Purse G) (o : (z : Oracle G) → Oracle.Ans G z)
    (hj : j ∈ G.members ρ) (h : Lists b.pk y ρ) :
    (fun r => ((wire K G).sealed y j r.1).1) <$> fixed o ((Wish.real i spare hedge (.send s ⟨t, parts, keyAt y j⟩ j)).serve (RealKem.Purse.use K i) b) =
    .pure (RealKem.encaps K (keyAt y j) (o (.inr (.coins (o (.inl (.inr (.secret (o (.inl (.inr (.draw hedge s)))) i (s.1 % 2 ^ 64))))) ⟨t, parts, keyAt y j⟩ i j)))).1 := by
  by_cases c : j ∈ G.corrupt
  · have hd (m : ChosenMoves.Short) : head (pad m) = m := funext fun n => dif_pos n.2
    simp only [Wish.real, if_pos c]
    show (fun r : Ct × RealKem.Purse G => ((wire K G).sealed y j r.1).1) <$> PMF.pure (pad _, b) = _
    simp only [PMF.monad_map_eq_map, PMF.pure_map, Wire.sealed, if_pos c, hd]
    rfl
  · have e : keyAt y j = b.pk j := h.2.2.2.2 j (mem_sdiff.2 ⟨hj, c⟩)
    simp only [Wish.real, if_neg c]
    show (fun r : Ct × RealKem.Purse G => ((wire K G).sealed y j r.1).1) <$> PMF.pure ((RealKem.encaps K (b.pk j) _).1, _) = _
    simp only [PMF.monad_map_eq_map, PMF.pure_map, Wire.sealed, if_neg c, e]

theorem corrupt_pair (K : MoulinMajority.Kem) (i j : Party G) (ne : i ≠ j) (hj : j ∈ G.corrupt) (s) (b : RealKem.Purse G) (u : Dig) (m m' : ChosenMoves.Short) (n : Made) (y : Bytes)
    (e : keyAt y j = (K.gen u).1) (o : (z : Oracle G) → Oracle.Ans G z) :
    let x := (wire K G).sealed y j (pad m); let c := RealKem.encaps K (K.gen b.seed).1 m'
    let h : Handle G := if i < j then ({ n with own := x.2 }, x.1, c.1) else ({ n with own := x.2 }, c.1, x.1)
    RealKem.decaps K u x.1 = (RealKem.encaps K (K.gen u).1 m).2 → RealKem.decaps K b.seed c.1 = c.2 →
    Prod.fst <$> fixed o ((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b) =
      .pure fun k => (o (.inr (.half (RealKem.decaps K u x.1) i j h.bare)) : Dig) k ^^^ (o (.inr (.half c.2 j i h.bare)) : Dig) k := by
  intro x c h p q
  have hd : head (pad m) = m := funext fun n => dif_pos n.2
  have hx : x.2 = RealKem.decaps K u x.1 := by
    rw [p]; simp only [x, Wire.sealed, if_pos hj, hd]; show (RealKem.encaps K (keyAt y j) m).2 = _; rw [e]
  have h1 : h.1.2 = RealKem.decaps K u x.1 := by simp only [h]; split_ifs <;> exact hx
  have h2 : h.from j i = c.1 := by
    simp only [h, Handle.from]
    rcases lt_or_gt_of_ne ne with l | l
    · rw [if_pos l, if_neg l.not_gt]
    · rw [if_neg l.not_gt, if_pos l]
  rw [keyOf, if_pos hj, h1, h2]
  show Prod.fst <$> (PMF.pure _ : PMF _) = _
  refine (PMF.pure_map ..).trans ?_
  have z : (if i = i then RealKem.decaps K b.seed c.1 else (List.lookup (i, c.1) b.made).getD 0) = c.2 := (if_pos rfl).trans q
  exact congrArg (fun v => PMF.pure fun n => (o (.inr (.half (RealKem.decaps K u x.1) i j h.bare)) : Dig) n ^^^ (o (.inr (.half v j i h.bare)) : Dig) n) z
/-- On bytes both halves are values of PRF at the inputs of specs/moulin-majority-bytes.md. -/
theorem half_on_bytes (pk : Party G → Bytes) (top : Made → Bytes) (k) (a b : Party G) (h : Handle G) : let m := h.bare.1; let R := G.members m.new
    a ∈ G.members m.old ∪ R → b ∈ G.members m.old ∪ R → (G.members m.old).Nonempty → R.Nonempty → m.cx.length = 62 → (top m).length = 2 →
    further pk top (.half k a b h.bare) = some (.prf (List.ofFn k) (label "pair") (encode (if m.old = m.new then [le 1 (G.point a), le 1 (G.point b), top m ++ m.cx, List.ofFn h.2.1, List.ofFn h.2.2] else
      let y := if (a < b ↔ number R a < number R b) then h.2 else h.2.swap; [le 2 (number R a), le 2 (number R b), top m ++ m.cx, List.ofFn y.1, List.ofFn y.2]))) := by
  intro m R ha hb o n l t
  refine (if_pos ⟨rfl, l, ha, hb, o, n, t⟩).trans ?_
  by_cases e : m.old = m.new
  · exact (if_pos e).trans (by rw [if_pos e]; rfl)
  · exact (if_neg e).trans (by rw [if_neg e]; rfl)
theorem forger_counts (G : Setup) (T : Site) (K : MoulinMajority.Kem) (n M S : ℕ) (A : Threshold.Adversary (onBytes K G) Claim) (ok : G.Ok)
    (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (p : Paced A M S) : let B := (relay T K G _).run A
    (∀ i, Law.Calls Move.isOra ((RealKem.unlayer K (wire K G)).run B i) (n + 5 * M + own G (M + G.n))) ∧ Common.Sends Move.isOra ((RealKem.unlayer K (wire K G)).run B) (moves (M + G.n)) ∧
    ∀ named pk, Law.Calls (· matches .enc _) ((RealKem.solver K named (wire K G) forged).run B pk) (2 ^ 8 * S) ∧
      Law.Calls (· matches .dec ..) ((RealKem.solver K named (wire K G) forged).run B pk) (2 ^ 3 * (M + G.n) * (G.n + 2 ^ 8)) := by
  intro B
  obtain ⟨-, q, c⟩ := (relay_counts G T K Claim).2.2 n M S A p
  obtain ⟨u, v⟩ := (reduction_counted G K (wire K G) _ _ ok).1 B (c a) q.1
  exact ⟨u, v, fun named pk => solvers_counted G K (wire K G) _ named forged _ S B ok q pk⟩
theorem start_shows (W : Wire G) (a : (x : Wish G) → x.Ans) (d : Desk G) (i p t s parts y v) (h : d.holds i W t parts = some v)
    (c : d.procs p = none ∧ t.Ok ∧ i ∈ everyone t) (x : eval a (admits t y parts) = true) :
    let r := eval a (d.step i W (.inr (.start p t s parts y))); let l := placed t (mates i t); let c (j : Party G) : Ct := a (.send s ⟨bare t, parts, W.keyIn (listing t y j) j⟩ j)
    r.1.cts = (l.map fun j => (W.sealed (listing t y j) j (c j)).1) ∧ ∃ z ∈ r.2.procs p, z.about = y ∧ z.proc.parts = parts ∧ (z.proc.t = t ∧ r.1.word = .nonce z.proc.nonce ∧ z.proc.live ∧ z.proc.depth = 0) ∧ ∀ j ∈ l, z.sent j = c j := by
  simp only [Desk.step, h]
  rw [if_pos c, eval_bind, if_neg (fun h => h x), eval_bind, eval_bind, eval_pure, OnBytes.eval_mapM']
  have z (l : List (Party G)) (f : Party G → Ct) : l.zip (l.map f) = l.map fun j => (j, f j) := by induction l <;> simp_all
  dsimp only
  rw [z]
  refine ⟨by rw [List.map_map]; rfl, _, update_self .., rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun j m => ?_⟩
  dsimp only
  generalize placed t (mates i t) = l at m
  induction l with
  | nil => cases m
  | cons k l ih =>
    by_cases e : j = k
    · subst e; simp [List.lookup]; rfl
    · have := ih ((List.mem_cons.1 m).resolve_left e)
      simp only [List.map_cons, List.lookup_cons, beq_false_of_ne e] at this ⊢; exact this
theorem greet_names (W : Wire G) (a : (x : Wish G) → x.Ans) (z : Seat G) (i nonces cts) (list : Listing G) (own) (h : list i = a (.cts ⟨only (mates i z.proc.t) cts, i, z.proc.t, own⟩))
    (n : nonces i = z.proc.nonce) : ∃ w b, eval a (z.greet i W nonces cts list own) = some (w, b, none) ∧
    (b.proc.live = z.proc.live ∧ b.proc.t = z.proc.t ∧ b.proc.memory.batch.isSome) ∧ ∀ j ∈ mates i z.proc.t,
    let t := z.proc.t; let x := W.sealed (listing t z.about j) j (z.sent j); let n : Made := ⟨eval a (contextOf t z.proc.parts), x.2, t.committee, target t⟩
    b.ring j = some (if i < j then (n, x.1, cts j) else (n, cts j, x.1)) := by
  unfold Seat.greet; dsimp only
  rw [eval_bind, show eval a (wish (.cts _)) = a (.cts _) from rfl, if_neg (by simp [h, n]), eval_bind, eval_bind, eval_bind, eval_bind, eval_pure]
  refine ⟨_, _, rfl, ⟨rfl, rfl, ?_⟩, fun j m => if_pos m⟩
  dsimp only
  rw [Common.Hop.eval_via, dealt, eval_bind, eval_bind, eval_pure]; rfl
end Partner
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
