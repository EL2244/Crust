import Refine.Pingo.Guards
import Refine.Pingo.Witness.Bound
import Refine.Pingo.Witness.Run
/-! # Replies on which the clauses of boundGuards speak -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn range replicate)
namespace Witness
open Refine.Pingo.Bound (ownAt ownOf)
variable {Γ : Family}

/-- A proof of zeros, the roots that it meets in a pool of one attempt, and the request that carries it. -/
def zeroTail (w : List ℕ) : Bytes := [] ++ (putSigned w (replicate w.length 0) ++ (range 19).flatMap fun _ => putF 0)
def zeroProof (w : List ℕ) : Bytes := replicate 32 0 ++ zeroTail w
def rootsOf (K : Signer Γ) (x : Pool) (w : List ℕ) (n : ℕ) : List Roots :=
  (List.finRange _).map fun p => ([], [leafName (input x.pid [0, K.party p]) 0 (replicate 32 0) ((replicate w.length 0).take n)])
def asks (K : Signer Γ) (w : List ℕ) (own : Option Proved) : Bytes := two 0 ++ (replicate 48 0 ++ ((range Γ.row.active).flatMap (fun _ => two 0) ++
  (List.finRange _).flatMap fun a => (ownAt K 0 own a).elim (zeroProof w) fun _ => []))
theorem salted_request (q : Bytes) : ∃ s, s = replicate 48 0 ++ q ++ replicate 32 0 ∧ 30 ≤ (two 0 ++ s).length ∧
    (two 0 ++ (two 0 ++ s)).drop ((two 0 ++ s).length - 30) = replicate 32 0 ∧
    (two 0 ++ (two 0 ++ s)).take ((two 0 ++ s).length - 30) = two 0 ++ (two 0 ++ (replicate 48 0 ++ q)) := by
  have l : (two 0 ++ (two 0 ++ (replicate 48 0 ++ q))).length = (two 0 ++ (replicate 48 0 ++ q ++ replicate 32 (0 : Fin 256))).length - 30 := by
    simp only [List.length_append, two_length, List.length_replicate]; omega
  have e : two 0 ++ (two 0 ++ (replicate 48 0 ++ q ++ replicate 32 0)) = two 0 ++ (two 0 ++ (replicate 48 0 ++ q)) ++ replicate 32 0 := by
    simp only [List.append_assoc]
  refine ⟨_, rfl, by simp only [List.length_append, List.length_replicate]; omega, ?_, ?_⟩
  · rw [e, List.drop_left' l]
  · rw [e, List.take_left' l]

variable {K : Signer Γ} {O : Outside} {x : Pool} {tr : Bytes} (hs : K.size = 1) (he : 1 ≤ Γ.row.extra) (ht : Turns K O tr)
  (win : K.Window x 0 0 ((range Γ.row.active).map fun _ => 0)) (hp : ∃ part, K.part (0 % Γ.turns) = some part)
include hs in
theorem zero_length {w : List ℕ} : (zeroProof w).length = 32 + 64 * K.depth + (w.sum + 7) / 8 + 32 * 19 := by
  simp [zeroProof, zeroTail, depth_zero hs, List.length_flatMap, putF_length]; omega
include hs he in
theorem zero_reads (l : List ℕ) : let w := l.map (· + Γ.row.extra)
    Eats (within (zeroProof w) do pure (← take 32, ← many K.depth (take 64), ← signed w, ← many 19 element')) []
      (replicate 32 0, [], replicate w.length 0, (range 19).map fun _ => 0) := by
  refine Eats.within ?_
  rw [depth_zero hs]
  exact (Eats.take (by simp)).bind ((Eats.pure []).bind ((Eats.signed _ fun n h => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; omega).bind
    (Eats.many 19 _ _ fun _ => .element 0).last))
section
include hs he ht win hp
set_option linter.unusedSectionVars false

theorem check_plain (own ct hash o) (a : Slot Γ) : ∃ v, Eats (Signer.check K O x tr (rootsOf K x (Signer.entryWidths Γ) 258) 0 own ct 0 hash o a (zeroProof (Signer.entryWidths Γ))) [] v := by
  unfold Signer.check
  refine (zero_reads hs he _).some0 ((Eats.need ?_).some0 ?_)
  · rw [rootsOf, fin_get]; rfl
  · dsimp only
    cases if Γ.seat K.j 0 a = K.j then own else none with
    | some y => exact (Eats.pure _).some0 ⟨_, .pure _⟩
    | none =>
      obtain ⟨w, hw, hv⟩ := ht (Γ.seat K.j 0 a)
      exact (Eats.ends hw).some0 ((Eats.need hv).some0 ((Eats.pure w).some0 ⟨_, .pure _⟩))
theorem answered_plain (y : Block) (ct w) (hy : y = .approved ct ∨ y = .proved ⟨ct, 0, replicate 48 0, 0, zeroProof (Signer.entryWidths Γ), w, 0⟩) :
    ∃ r, Ends (Signer.answer K O x tr (rootsOf K x (Signer.entryWidths Γ) 258) 0 y) (asks K (Signer.entryWidths Γ) (ownOf y)) r := by
  choose Δ hΔ using fun a => check_plain hs he ht win hp (ownOf y) ct (replicate 48 0) ((range Γ.row.active).map fun _ => 0)[a.val]! a
  suffices h : EndsIn (Signer.answer K O x tr (rootsOf K x (Signer.entryWidths Γ) 258) 0 y) (asks K (Signer.entryWidths Γ) (ownOf y)) fun _ => True from h.imp fun _ h => h.1
  unfold Signer.answer asks
  rcases hy with rfl | rfl
  all_goals
    refine (Eats.pure (ct, _)).then0In (.get ((first_attempt K (by omega)).thenIn ((Eats.take (by simp)).thenIn
      ((Eats.many _ _ (fun _ => 0) fun i => .score (by norm_num)).thenIn
        (Eats.doneIn (v := (List.finRange _).map fun _ => zeroProof (Signer.entryWidths Γ)) (.mapM _ _ _ fun a _ => ?_) ((Eats.need win).then0In
          ((Eats.mapM0 _ Δ fun a _ => by rw [fin_get]; exact hΔ a).then0In ?_)))))))
  · rw [ownAt, show ownOf (.approved ct) = none from rfl, ite_self]; exact .take (zero_length hs)
  · exact .pure trivial
  · rw [ownAt, ownOf]
    split_ifs
    · exact (Eats.need ⟨rfl, rfl, range_get _ _ _ a.2⟩).bind0 (.pure _)
    · exact .take (zero_length hs)
  · obtain ⟨_, hp⟩ := hp
    exact (Eats.orElse hp).then0In (.pure trivial)
theorem answers_plain (hx : x.blocks = [.idle]) (w : latent.Twist) : ∃ m, (∃ ct s r, Ends (Bound.answer K O x tr m 0 (.passed ct 0)) s r) ∧
    ∃ p v leaf s r, Ends (Bound.answer K O x tr m 0 (.sealed p v leaf)) s r := by
  have go (y hy) := (answered_plain (x := { x with blocks := x.blocks.set 0 y }) hs he ht win hp y [] w hy).imp fun _ =>
    Ends.blocking (f := fun y tr r b => Signer.answer K O y tr r b) (by rw [hx]; rfl)
  refine ⟨rootsOf K x (Signer.entryWidths Γ) 258, ?_, ?_⟩
  · obtain ⟨r, e⟩ := go _ (.inl rfl)
    exact ⟨[], asks K (Signer.entryWidths Γ) none, _, .get ((Eats.num (by norm_num)).then ((Eats.need rfl).then0 ((Eats.pure _).then0 ((Eats.ends e).then0 (.pure _ _)))))⟩
  · obtain ⟨r, e⟩ := go _ (.inr rfl)
    obtain ⟨q, hq⟩ : ∃ q, asks K (Signer.entryWidths Γ) (ownOf (.proved ⟨[], 0, replicate 48 0, 0, zeroProof (Signer.entryWidths Γ), w, 0⟩)) = two 0 ++ (replicate 48 0 ++ q) := ⟨_, rfl⟩
    rw [hq] at e
    obtain ⟨s, hs', l, e1, e2⟩ := salted_request q
    refine ⟨⟨[], 0, replicate 48 0, 0, zeroTail (Signer.entryWidths Γ), w, 0⟩, some ((replicate (Signer.entryWidths Γ).length 0).take 258),
      fix 64 (leafName (input x.pid [0, K.party K.j]) 0 (replicate 32 0) ((replicate (Signer.entryWidths Γ).length 0).take 258)), two 0 ++ s, (r.1, .used), .get ?_⟩
    refine (Eats.num (by norm_num)).then ((Eats.need l).then0 ((Eats.need ⟨_, rfl, ?_⟩).then0 ((Eats.pure _).then0 ?_)))
    · rw [e1, e2]
      exact (Eats.ends e).then0 (.pure _ _)
    · rw [e1]; exact (Pl.ofFn_digest ..).symm

theorem check_late (own ct hash o) (a : Slot Γ) : ∃ v, Eats (Late.check K O x tr (rootsOf K x (Late.widths Γ) 274) 0 own ct 0 hash o a (zeroProof (Late.widths Γ))) [] v := by
  unfold Late.check
  refine (zero_reads hs he _).some0 ((Eats.need ?_).some0 ?_)
  · rw [rootsOf, fin_get]; rfl
  · dsimp only
    cases if Γ.seat K.j 0 a = K.j then own else none with
    | some y => exact (Eats.pure _).some0 ⟨_, .pure _⟩
    | none =>
      obtain ⟨w, hw, hv⟩ := ht (Γ.seat K.j 0 a)
      exact (Eats.ends hw).some0 ((Eats.need hv).some0 ((Eats.pure w).some0 ⟨_, .pure _⟩))
theorem answered_late (y : Block) (ct w) (hy : y = .approved ct ∨ y = .proved ⟨ct, 0, replicate 48 0, 0, zeroProof (Late.widths Γ), w, 0⟩) :
    ∃ r, Ends (Late.answered K O x tr (rootsOf K x (Late.widths Γ) 274) 0 y) (asks K (Late.widths Γ) (ownOf y)) r := by
  choose Δ hΔ using fun a => check_late hs he ht win hp (ownOf y) ct (replicate 48 0) ((range Γ.row.active).map fun _ => 0)[a.val]! a
  suffices h : EndsIn (Late.answered K O x tr (rootsOf K x (Late.widths Γ) 274) 0 y) (asks K (Late.widths Γ) (ownOf y)) fun _ => True from h.imp fun _ h => h.1
  unfold Late.answered asks
  rcases hy with rfl | rfl
  all_goals
    refine (Eats.pure (ct, _)).then0In (.get ((first_attempt K (by omega)).thenIn ((Eats.take (by simp)).thenIn
      ((Eats.many _ _ (fun _ => 0) fun i => .score (by norm_num)).thenIn
        (Eats.doneIn (v := (List.finRange _).map fun _ => zeroProof (Late.widths Γ)) (.mapM _ _ _ fun a _ => ?_) ((Eats.need win).then0In
          ((Eats.mapM0 _ Δ fun a _ => by rw [fin_get]; exact hΔ a).then0In ?_)))))))
  · rw [ownAt, show ownOf (.approved ct) = none from rfl, ite_self]; exact .take (zero_length hs)
  · exact .pure trivial
  · rw [ownAt, ownOf]
    split_ifs
    · exact (Eats.need ⟨rfl, rfl, range_get _ _ _ a.2⟩).bind0 (.pure _)
    · exact .take (zero_length hs)
  · obtain ⟨_, hp⟩ := hp
    exact (Eats.orElse hp).then0In (.pure trivial)
theorem answers_late (hx : x.blocks = [.idle]) (w : latent.Twist) : ∃ m, (∃ ct s r, Ends (Late.answer K O x tr m 0 (.passed ct 0)) s r) ∧
    ∃ p v leaf s r, Ends (Late.answer K O x tr m 0 (.sealed p v leaf)) s r := by
  have go (y hy) := (answered_late (x := { x with blocks := x.blocks.set 0 y }) hs he ht win hp y [] w hy).imp fun _ =>
    Ends.blocking (f := fun y tr r b => Late.answered K O y tr r b) (by rw [hx]; rfl)
  refine ⟨rootsOf K x (Late.widths Γ) 274, ?_, ?_⟩
  · obtain ⟨r, e⟩ := go _ (.inl rfl)
    exact ⟨[], asks K (Late.widths Γ) none, _, .get ((Eats.num (by norm_num)).then ((Eats.need rfl).then0 ((Eats.pure _).then0 ((Eats.ends e).then0 (.pure _ _)))))⟩
  · obtain ⟨r, e⟩ := go _ (.inr rfl)
    obtain ⟨q, hq⟩ : ∃ q, asks K (Late.widths Γ) (ownOf (.proved ⟨[], 0, replicate 48 0, 0, zeroProof (Late.widths Γ), w, 0⟩)) = two 0 ++ (replicate 48 0 ++ q) := ⟨_, rfl⟩
    rw [hq] at e
    obtain ⟨s, hs', l, e1, e2⟩ := salted_request q
    refine ⟨⟨[], 0, replicate 48 0, 0, zeroTail (Late.widths Γ), w, 0⟩, some ((replicate (Late.widths Γ).length 0).take 274),
      fix 64 (leafName (input x.pid [0, K.party K.j]) 0 (replicate 32 0) ((replicate (Late.widths Γ).length 0).take 274)), two 0 ++ s, (r.1, .used), .get ?_⟩
    refine (Eats.num (by norm_num)).then ((Eats.need l).then0 ((Eats.need ⟨_, rfl, ?_⟩).then0 ((Eats.pure _).then0 ?_)))
    · rw [e1, e2]
      exact (Eats.ends e).then0 (.pure _ _)
    · rw [e1]; exact (Pl.ofFn_digest ..).symm
end

/-- At some active signer with one attempt, Commit of form 2 replies, Reveal replies on a committed block, and in both forms Answer replies on a passed and on a sealed block.
No state is reached from Name. -/
theorem guardsMet : ∃ (Γ : Family) (K : Signer Γ) (O : Outside) (x : Pool) (tr : Bytes), Γ.Active 0 K.j ∧ K.size = 1 ∧
    (∃ l s r, Ends (Bound.commit K O x tr 0 [] (.rooted l)) s r) ∧ (∃ l a sd cm s r, Ends (Bound.reveal K x tr 0 [] [] (.committed l a sd cm)) s r) ∧
    ∀ f ∈ [Bound.answer K O x tr, Late.answer K O x tr], ∃ m, (∃ ct s r, Ends (f m 0 (.passed ct 0)) s r) ∧
      ∃ p v leaf s r, Ends (f m 0 (.sealed p v leaf)) s r := by
  let K : Signer family := { signer fun _ => [] with j := (0 : Fin 5), blocks := 1, size := 1 }
  let O := constant ⟨fun _ _ _ => none, fun _ _ => none, fun _ => false, fun _ _ => False⟩ fun _ _ => none
  obtain ⟨i, slot⟩ := Option.isSome_iff_exists.1 (show (K.slot 0).isSome from List.find?_isSome.2 ⟨(0 : Fin 3), List.mem_finRange _, decide_eq_true rfl⟩)
  let x : Pool := ⟨[], [], [family.row.v0], [.idle], []⟩
  have win : K.Window x 0 0 ((range family.row.active).map fun _ => 0) := by
    unfold Signer.Window Coin.total
    rw [Finset.sum_eq_zero fun a _ => by rw [getElem!_pos _ _ (by simp), List.getElem_map]; rfl, add_zero]
    exact (by decide +kernel : Coin.rows[0].v0 ≤ ((Coin.rows[0].v0 : ℕ) : Coin.Score).val ∧ ((Coin.rows[0].v0 : ℕ) : Coin.Score).val < Coin.rows[0].v1)
  have he : 1 ≤ family.row.extra := (by decide +kernel : 1 ≤ Coin.rows[0].extra)
  have ht : Turns K O [] := fun _ => ⟨twist₀, rfl, rfl⟩
  refine ⟨family, K, O, x, [], ⟨i, by simpa using List.find?_some slot⟩, rfl, ⟨[], [], _, Ends.done ((Eats.orElse rfl).then0 ((Eats.orElse slot).then0
    ((Eats.ends rfl).then0 ((Eats.ends rfl).then0 (.pure _ _)))))⟩, ⟨[], [], [], _, replicate (64 * family.row.active) 0 ++ replicate (K.size * 1920) 0, _,
    (Eats.need (by simp)).then0 ((Eats.take List.length_replicate).then ((Eats.take List.length_replicate).done ((Eats.orElse slot).then0
      ((Eats.need rfl).then0 (.pure _ _)))))⟩, fun f hf => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  exacts [answers_plain rfl he ht win ⟨_, rfl⟩ rfl twist₀, answers_late rfl he ht win ⟨_, rfl⟩ rfl twist₀]

end Witness
end Refine.Pingo
