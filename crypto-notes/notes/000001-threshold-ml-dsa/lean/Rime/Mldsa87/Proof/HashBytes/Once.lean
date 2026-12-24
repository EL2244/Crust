import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Mldsa87.Proof.HashBytes.Join
import Rime.Mldsa87.Proof.HashBytes.Laws
import Rime.Mldsa87.Proof.HashBytes.OnceCode
import Rime.Mldsa87.Proof.HashBytes.WitSpec
import Rime.Mldsa87.Proof.ViaZero
import Shared.Circuit.Base1
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole
variable {ρ : Row} {W : World ρ.n} (w : Wire (setting ρ W)) {α : Type}
abbrev Kept (p : Z ρ W α) (P : α → Prop) : Prop := Proper (GoodAsk (code w)) (RareAsk (T := signer ρ W)) p P
theorem fine_fips : Fine (GoodAsk (code w)) (RareAsk (T := signer ρ W)) (Stamped.fips (ρ := ρ) (W := W)) :=
  fun _ h => proper_call h fun _ => Classical.em _
theorem bare_dig {o : Out} (h : ¬ Headed (B.bytes o)) : Whole.Bare (B.take 64 o).bytes := by
  have : take 64 o = (B.take 64 o).bytes := by
    refine List.ext_getElem (by rw [take_length o (by omega), bytes_length]) fun i _ h' => ?_
    have : i < 64 := by simpa only [bytes_length] using h'
    simp only [take, B.bytes, B.take, B.slice, List.getElem_take, List.getElem_ofFn, Nat.zero_add]
    rw [dif_pos (by omega)]
  exact this ▸ bare_take h
theorem kept_own (u : Use) : Kept w (own u) fun _ => True := safe_call trivial
theorem kept_mu {k : PK} (h : ¬ Half k.rho) (msg : Bytes) : Kept w (muOf Stamped.fips k msg) fun mu => Whole.Bare mu.bytes :=
  proper_bind (fine_fips w _ (not_headed_key h)) fun _ a => proper_bind (fine_fips w _ (not_headed_take a _)) fun _ b => bare_dig b
theorem kept_pick (filt : ℕ) {point : Bytes} (h : ¬ Headed point) :
    Kept w (pick Stamped.fips filt point) fun o => ∀ p ∈ o, ¬ Headed p.point ∧ p.ctilde.length = 64 := by
  refine proper_bind (P := fun c => List.length c = 64)
    (proper_map (proper_mono (fine_fips w _ h) fun o _ => take_length o (by omega))) fun ct l => ?_
  refine proper_bind (fine_fips w _ (not_headed_short l.le)) fun _ _ p hp => ?_
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact ⟨h, l⟩
variable (z : ρ.Sizes)
include z
theorem kept_H (x : Stamped.Point ρ W) (s : Sized x) : Kept w (Stamped.H x) fun _ => True := safe_call ⟨s, input_lt z x s⟩
theorem kept_offer : Kept w offer fun _ => True := safe_then (proper_sample _) fun _ => kept_H w z _ trivial
theorem kept_share (a b X k u c) : Kept w (share a b X k u c) fun _ => True := by
  unfold share
  refine safe_then (kept_H w z _ trivial) fun _ => safe_then (kept_own w _) fun v => ?_
  generalize accept _ _ _ _ _ _ _ = t
  cases t
  · trivial
  refine safe_then (kept_H w z _ trivial) fun _ => safe_then ?_ fun _ => trivial
  exact safe_then (safe_each fun _ => proper_ite (fun _ => safe_map _ (safe_call trivial)) fun _ => trivial) fun _ => trivial
theorem kept_answers (g a b total D) {mu : Dig} (h : Whole.Bare mu.bytes) (ct u) :
    Kept w (answers g a b total D mu ct u) fun r => ∀ k, ∀ p ∈ r.1 k, ¬ Headed p.point := by
  unfold answers
  refine proper_bind (proper_each fun k => safe_then (kept_H w z _ trivial) fun _ => kept_pick w _ (h.append _)) fun p hp => ?_
  refine safe_then (kept_H w z _ fun k => ?_) fun X => safe_then
    (safe_each fun k => proper_elim (fun _ => trivial) fun _ _ => kept_share w z ..) fun _ k y hy => (hp k y hy).1
  show List.length ((p k).elim _ _) = 64
  cases e : p k with
  | none => exact List.length_replicate
  | some y => exact (hp k y e).2
theorem kept_step (g a room x s) (half : ¬ Half g.rho) : Kept w (step g a room x s) fun r => Plainly r.2.2 := by
  have none' : Plainly (G := setting ρ W) [] := plainly_of nofun
  cases x with
  | offer =>
    rw [step]; exact proper_ite (fun _ => safe_then (kept_offer w z) fun _ => plainly_of (by simp)) fun _ => none'
  | commit u salt S =>
    rw [step]
    refine proper_ite (fun _ => safe_then (kept_H w z _ trivial) fun _ => safe_then (safe_each fun _ =>
      safe_then (kept_H w z _ trivial) fun _ => safe_map _ (kept_own w _)) fun v => ?_) fun _ => none'
    cases Body.of v
    · exact plainly_of (by simp)
    · exact safe_then (kept_own w _) fun _ => safe_then (kept_H w z _ trivial) fun _ => safe_then (kept_offer w z) fun _ =>
        plainly_of (by simp)
  | bind u cms total =>
    rw [step]; refine proper_pure ?_
    repeat' first | exact none' | split
  | sign u sd ctr ctx M =>
    rw [step]; split
    · refine proper_ite (fun _ => safe_then (safe_each fun _ => proper_ite (fun _ => kept_H w z _ trivial) fun _ => trivial)
        fun o => proper_ite (fun _ => safe_then (kept_H w z _ trivial) fun D => ?_) fun _ => none') fun _ => none'
      refine proper_bind (kept_mu w half _) fun mu b => safe_then (kept_H w z _ trivial) fun ct => proper_ite (fun _ =>
        safe_then (safe_each fun _ => kept_H w z _ trivial) fun d => proper_ite (fun _ => safe_then (kept_own w _) fun _ =>
          proper_ite (fun _ => none') fun _ => proper_bind (kept_answers w z _ _ _ _ _ b _ _) fun r hr => ?_) fun _ => none')
        fun _ => none'
      intro c pts m x hx
      simp only [List.mem_cons, reduceCtorEq, Note.answer.injEq, List.not_mem_nil, or_false, false_or] at m
      obtain ⟨-, rfl⟩ := m
      obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hx
      obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.1 hk
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hk
      exact hr k y hy
    · exact none'
theorem clean : Clean (code w) := ⟨fun _ => True, trivial, fun g a room x s half _ => by
  refine proper_via (good := GoodAsk (code w)) (rare := RareAsk (T := signer ρ W)) (fun y h => ?_)
    (proper_mono (kept_step w z g a room x s half) fun _ e => ⟨trivial, e⟩)
  cases y with
  | h y => exact proper_map (proper_call h fun _ => .inr id)
  | f y => exact proper_call h fun _ => Classical.em _
  | own u => exact proper_call h fun _ => .inr id
  | pair j u => exact proper_call h fun _ => .inr id⟩
omit z
theorem few : Few (Streamed.signer ρ W) (Keygen.signerWork ρ) := few_mono (w := ρ.K) (fun g a room x s => leaves_through (by
  cases x <;> simp only [step] <;> repeat' first
    | exact Nat.zero_le _ | apply leaves_if | apply leaves_after | intro _ | split
  all_goals first
    | exact Nat.zero_le _
    | exact (give_le (G := setting ρ W) (i := a.i) (ct := 0)
        ((List.length_filterMap_le ..).trans (List.length_finRange (n := ρ.K)).le) :)) _) (by unfold Keygen.signerWork; nlinarith)
variable {w}
theorem served (z : ρ.Sizes) (i : Wired w 10 "rime/stamped-87/") : Whole.Served (code w) (Keygen.signerWork ρ) :=
  ⟨sound z i, wire_sizes z i, clean w z, few⟩
theorem ending_pair {G : Setting} (T : Signer G) : Ending (pairLast T) :=
  ending_of (fun k m f => pointOf call k (format f.ctx f.msg) f.first >>= fun x =>
      pure (decide (66 ≤ f.ctx.length ∧ f.ctx.length < 256 ∧ x.isSome ∧ ¬ Answered m (f.ctx.drop 66) f.msg)))
    (fun f s => by simp only [Hop.via_bind, via_pointOf, Hop.via_pure]; rfl)
    (fun _ _ _ h _ => safe_then (proper_pointOf fine_call h ..) fun _ => trivial)
    fun _ _ _ => calls_le (m := 0) (Keygen.cost_pointOf (fun _ => Keygen.cost_call _) ..) (fun _ => trivial) (by omega)
theorem order (A : Attacker (Streamed.signer ρ W)) :
    (Whole.typed (pairLast (Streamed.signer ρ W))).chance A ≤ (game (Streamed.signer ρ W) .released).chance A := by
  have n (y : Bytes) : NoDraw (fips' (T := Streamed.signer ρ W) y) := noDraw_call _
  refine judged_le (T := Streamed.signer ρ W) (fun x => (flows_count x).1)
    (v := fun g l f => do
      let x ← pointOf fips' g.pk (format f.ctx f.msg) f.first
      pure (decide (66 ≤ f.ctx.length ∧ f.ctx.length < 256 ∧ x.isSome ∧ ¬ Answered l (f.ctx.drop 66) f.msg)))
    (v' := fun g l f => verdict (Streamed.signer ρ W) .released fips' g.pk l f.ctx f.msg f.first f.second)
    (fun _ _ _ => noDraw_bind (noDraw_pointOf n ..) fun _ => noDraw_pure _)
    (fun _ _ _ => noDraw_bind (noDraw_pointOf n ..) fun _ => noDraw_bind (noDraw_pointOf n ..) fun _ => noDraw_pure _)
    (fun τ g l f e => ?_) A
  simp only [verdict, eval_bind, eval_pure, decide_eq_true_eq] at e ⊢
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨stamp, s⟩ := stamp_split a
  exact ⟨b, x, hx, fun ⟨S, ct, _, ⟨j, m⟩, _⟩ => d ⟨j, S, ct, stamp, s.symm ▸ m⟩⟩
theorem same : Same := fun _ _ => rfl
theorem codes : Codes := fun ρ W _ _ _ C' ld _ h _ _ _ _ w _ i => by
  refine framed_of (sound h.1 i) (wire_sizes h.1 i) ld C' (b := 16) (fun x n => (framedStamped i.2.2.1 x n).2) fun k hk => ?_
  refine hk.elim (fun _ => .inl (by omega)) fun ⟨a, b⟩ => .inr ?_
  obtain ⟨S⟩ := quorum (G := setting ρ W) h.1.2.1
  have j : Fin ρ.K := ⟨0, h.1.2.2.2.1⟩
  have : ∃ x : Stamped.Point ρ W, place x = k ∧ Sized x := by
    interval_cases k
    exacts [⟨.handle 0, rfl, trivial⟩, ⟨.token 0 ld 0 0 S, rfl, trivial⟩, ⟨.nonce 0 ((j.castAdd _).castAdd _), rfl, trivial⟩,
      ⟨.commit 0 ld 0, rfl, trivial⟩, ⟨.stamp 0 S 0 0 0, rfl, trivial⟩, ⟨.session 0 0, rfl, trivial⟩,
      ⟨.challenges 0 fun _ => List.replicate 64 0, rfl, fun _ => List.length_replicate⟩, ⟨.coin 0 0 j, rfl, trivial⟩, ⟨.mask 0 j, rfl, trivial⟩]
  obtain ⟨x, rfl, s⟩ := this
  obtain ⟨p, -, e⟩ := (session x).2
  exact ⟨x, p, ⟨s, input_lt h.1 x s⟩, e⟩
theorem balds : Balds := fun _ _ _ _ _ _ _ _ h _ _ _ _ _ _ i => bald_of (sound h.1 i)
  (fun x s => let ⟨a, b⟩ := framedStamped i.2.2.1 x (not_other s); ⟨_, a.1.trans (by omega), b⟩)
  fun x => let ⟨a, p, _, e⟩ := session x; ⟨_, a.1, p, e⟩
end Rime.Mldsa87.Joined
