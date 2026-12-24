import MoulinMajority.Sealed.OnBytes.Chosen.Witness.PartnerStatement
import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Strings
import MoulinMajority.Sealed.OnBytes.Chosen.Main
/-! # The steps toward a corrupt partner: proofs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure)
namespace Partner
variable {G : Setup}
theorem one_send (T : Site) (K : MoulinMajority.Kem) (i j : Party G) (spare hedge s t parts) (y : Bytes) (b : RealKem.Purse G) (o : (z : Oracle G) → Oracle.Ans G z)
    (hj : j ∈ G.members T.home) (h : T.Takes b.pk K i y) :
    (fun r => ((T.wire K).sealed y j r.1).1) <$> fixed o ((Wish.real i spare hedge (.send s ⟨t, parts, keyAt y j⟩ j)).serve (RealKem.Purse.use K i) b) =
    .pure (RealKem.encaps K (keyAt y j) (o (.inr (.coins (o (.inl (.inr (.secret (o (.inl (.inr (.draw hedge s)))) i (s.1 % 2 ^ 64))))) ⟨t, parts, keyAt y j⟩ i j)))).1 := by
  by_cases c : j ∈ G.corrupt
  · have hd (m : Chosen.Short) : head (pad m) = m := funext fun n => dif_pos n.2
    simp only [Wish.real, if_pos c]
    show (fun r : Ct × RealKem.Purse G => ((T.wire K).sealed y j r.1).1) <$> PMF.pure (pad _, b) = _
    simp only [PMF.monad_map_eq_map, PMF.pure_map, Wire.sealed, if_pos c, hd]
    rfl
  · have e : keyAt y j = b.pk j := h.2.2.2.2.1 j (mem_sdiff.2 ⟨hj, c⟩)
    simp only [Wish.real, if_neg c]
    show (fun r : Ct × RealKem.Purse G => ((T.wire K).sealed y j r.1).1) <$> PMF.pure ((RealKem.encaps K (b.pk j) _).1, _) = _
    simp only [PMF.monad_map_eq_map, PMF.pure_map, Wire.sealed, if_neg c, e]

theorem corrupt_pair (T : Site) (K : MoulinMajority.Kem) (i j : Party G) (ne : i ≠ j) (hj : j ∈ G.corrupt) (s) (b : RealKem.Purse G) (u : Dig) (m m' : Chosen.Short) (cx y : Bytes)
    (e : keyAt y j = (K.gen u).1) (o : (z : Oracle G) → Oracle.Ans G z) :
    let x := (T.wire K).sealed y j (pad m); let c := RealKem.encaps K (K.gen b.seed).1 m'
    let h : Handle G := if i < j then ((cx, x.2), x.1, c.1) else ((cx, x.2), c.1, x.1)
    RealKem.decaps K u x.1 = (RealKem.encaps K (K.gen u).1 m).2 → RealKem.decaps K b.seed c.1 = c.2 →
    Prod.fst <$> fixed o ((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b) =
      .pure fun n => (o (.inr (.half (RealKem.decaps K u x.1) i j h.bare)) : Dig) n ^^^ (o (.inr (.half c.2 j i h.bare)) : Dig) n := by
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
theorem half_on_bytes (T : Site) (pk : Party G → Bytes) (k) (a b : Party G) (h : Handle G) (ha : a ∈ G.members T.home) (hb : b ∈ G.members T.home) (l : h.1.1.length = 64) :
    T.input pk (.half k a b h.bare) = some (.prf (List.ofFn k) (label "pair") (encode [part a, part b, h.1.1, List.ofFn h.2.1, List.ofFn h.2.2])) :=
  if_pos ⟨rfl, by simpa using ⟨ha, hb⟩, by simp, by simp [Handle.bare, l]⟩
theorem forger_counts (G : Setup) (T : Site) (K : MoulinMajority.Kem) (n M S : ℕ) (A : Threshold.Adversary (onBytes T K G) Claim) (ok : G.Ok)
    (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (p : Paced A M S) : let B := (relay T K G _).run A
    (∀ i, Law.Calls Move.isOra ((RealKem.unlayer K (T.wire K)).run B i) (n + 4 * M + own G (M + G.n))) ∧ Common.Sends Move.isOra ((RealKem.unlayer K (T.wire K)).run B) (moves (M + G.n)) ∧
    ∀ named pk, Law.Calls (· matches .enc _) ((RealKem.solver K named (T.wire K) forged).run B pk) (2 ^ 8 * S) ∧
      Law.Calls (· matches .dec ..) ((RealKem.solver K named (T.wire K) forged).run B pk) (2 ^ 3 * (M + G.n) * (G.n + 2 ^ 8)) := by
  intro B
  obtain ⟨-, q, c⟩ := (relay_counts G T K Claim).2.2 n M S A p
  obtain ⟨u, v⟩ := (reduction_counted G K (T.wire K) _ _ ok).1 B (c a) q.1
  exact ⟨u, v, fun named pk => solvers_counted G K (T.wire K) _ named forged _ S B ok q pk⟩
/-- The start shows, for each partner, the first part of sealed on the answer to send, and keeps the answer and the bytes. -/
theorem start_shows (W : Wire G) (a : (x : Wish G) → x.Ans) (d : Desk G) (i p ρ s parts y v) (h : d.holds W (.keygen ρ) parts = some v)
    (c : d.procs p = none ∧ (Task.keygen (G := G) ρ).Ok ∧ i ∈ everyone (.keygen ρ)) (x : parts.getD 3 [] = List.ofFn (a (.cohort y) : Dig)) :
    let r := eval a (d.step i W (.inr (.start p (.keygen ρ) s parts y))); let l := (mates i (.keygen ρ)).sort (· ≤ ·)
    r.1.cts = (l.map fun j => (W.sealed y j (a (.send s ⟨.keygen ρ, parts, W.keyIn y j⟩ j))).1) ∧
    ∃ z ∈ r.2.procs p, z.proc.t = .keygen ρ ∧ z.about = y ∧ z.proc.parts = parts ∧ ∀ j ∈ l, z.sent j = a (.send s ⟨.keygen ρ, parts, W.keyIn y j⟩ j) := by
  simp only [Desk.step, h]
  rw [if_pos c, eval_bind, show eval a (wish (.cohort _)) = a (.cohort _) from rfl, if_neg (fun h => h.2 x), eval_bind, eval_bind, eval_pure, eval_mapM']
  have z (l : List (Party G)) (f : Party G → Ct) : l.zip (l.map f) = l.map fun j => (j, f j) := by induction l <;> simp_all
  dsimp only
  rw [z]
  refine ⟨by rw [List.map_map]; rfl, _, update_self .., rfl, rfl, rfl, fun j m => ?_⟩
  dsimp only
  generalize (mates i (.keygen ρ)).sort (· ≤ ·) = l at m
  induction l with
  | nil => cases m
  | cons k l ih =>
    by_cases e : j = k
    · subst e; simp [List.lookup]; rfl
    · have := ih ((List.mem_cons.1 m).resolve_left e)
      simp only [List.map_cons, List.lookup_cons, beq_false_of_ne e] at this ⊢; exact this
/-- The first reply forms the name that CorruptPair reads. -/
theorem greet_names (W : Wire G) (a : (x : Wish G) → x.Ans) (z : Seat G) (i nonces cts) (list : Listing G) (own) (h : list i = a (.cts ⟨only (mates i z.proc.t) cts, i, z.proc.t, own⟩))
    (n : nonces i = z.proc.nonce) : ∃ w b, eval a (z.greet i W nonces cts list own) = some (w, b, none) ∧ b.proc.live = z.proc.live ∧ b.proc.t = z.proc.t ∧ ∀ j ∈ mates i z.proc.t,
    let x := W.sealed z.about j (z.sent j); let cx := z.proc.parts.getD 3 []
    b.ring j = some (if i < j then ((cx, x.2), x.1, cts j) else ((cx, x.2), cts j, x.1)) := by
  unfold Seat.greet; dsimp only
  rw [eval_bind, show eval a (wish (.cts _)) = a (.cts _) from rfl, if_neg (by simp [h, n]), eval_bind, eval_bind, eval_bind, eval_pure]
  exact ⟨_, _, rfl, rfl, rfl, fun j m => if_pos m⟩
theorem takes_labels_all (T : Site) (K : MoulinMajority.Kem) (pk : Party G → Bytes) (i y) (ok : G.Ok) (h : T.Takes pk K i y) : T.Labelled pk := by
  refine labelled_of_takes ok (eq_of_subset_of_card_le (fun p m => ?_) ?_) h
  · obtain ⟨j, u, rfl⟩ := mem_image.1 m
    have a := h.2.2.1 j u; have b := h.1; have c := (ok.1 j).1
    simp only [keyAt, List.length_take, List.length_drop] at a
    exact mem_Icc.2 ⟨c, by omega⟩
  · rw [card_image_of_injOn (ok.2 _).1.injOn]; simp
end Partner
end MoulinMajority.Sealed.OnBytes.Chosen.Making
