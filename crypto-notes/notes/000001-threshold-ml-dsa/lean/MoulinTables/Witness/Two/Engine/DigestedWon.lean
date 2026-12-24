import MoulinTables.Witness.Two.Engine.Digested
import MoulinTables.Witness.Two.Engine.LayeredWon

/-! # The game on digests can be won, and its premises hold together, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Opened.Witness
open _root_.MoulinTables.Two.Run.Frame
open MoulinCores (Valid bits)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L)

/-- The forger asks for the key, finds a short key for `t` and signs the empty message. -/
def digestThief : G.Player (Bytes × Sig) := do
  let ask := call (R := Two (fun _ : Bytes => Out) G.Reply)
  match (← ask (.inr (.inl ⟨.key (fun _ => {}) 0 0, trivial, trivial⟩)) : Option Public) with
  | some k => steal (fun x => ask (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)
theorem digest_always (N : ℕ) : Always (G.play N fun _ => digestThief G) (Stock.key.toOuterMeasure {s | KeyTest s}) := by
  refine Always.serve (Always.serve (fun σ W u => ?_) _ _) _ _
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (r)
      (hr : r ∈ (lawWith W (aside (fun _ => unif Out) (aside Table.law (do
        let ((msg, σ), s, _) ← (digestThief G).serve (σ := F.Home × L.Rings)
          (fun
            | .inl z, s => (·, s) <$> Frame.hashed z
            | .inr (.inl x), s => G.turn N key x.1 s
            | .inr (.inr (.inl (.inr (.shift κ i), ds))), s => (·, s) <$> if s.1.desk.book.key = none then pure 0 else G.ask (.inr (.shift κ i), ds)
            | .inr (.inr (.inl z)), s => (·, s) <$> G.ask z
            | .inr (.inr (.inr (j, n, i, d))), s => (fun r => (r.1, r.2, s.2)) <$> G.shows N j n i d s.1) ({ fixed := True }, fun _ => none)
        pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)))) u).support) : r.1 ↔ KeyTest key.2 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    obtain ⟨H, hr⟩ := of_aside _ hr
    rw [lawWith_via] at hr
    obtain ⟨T, hr⟩ := of_aside _ hr
    rw [← lawWith_via, via_via] at hr
    by_cases hk : KeyTest key.2
    · have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
        ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
      have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
      have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
      simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
      simp only [digestThief, serve_seq, serve_call, Digests.turn, Layers.turn, turn, port, map_pure, _root_.map_bind, if_neg (not_false), if_pos hk, Option.isSome_some, if_true, via_bind,
        LawfulMonad.bind_assoc, pure_bind, via_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      simp only [via_accepts', Frame.hashed, via_call, answered, accepts, verify_fixed, pure_bind] at hr
      simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure,
        Frame.hashed, via_call, answered, map_pure] at hr
      rw [mem_lawWith_pure.1 hr]
      set_option maxRecDepth 20000 in exact iff_of_true ⟨of_eq_true (Prog.ret.inj v), Option.some_ne_none _, List.not_mem_nil⟩ hk
    · simp only [digestThief, serve_seq, serve_call, Digests.turn, Layers.turn, turn, port, map_pure, _root_.map_bind, if_neg (not_false), if_neg hk, Option.isSome_none, Bool.false_eq_true, if_false,
        via_bind, LawfulMonad.bind_assoc, pure_bind, via_pure, serve_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact iff_of_false (fun y => y.2.1 rfl) hk
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_congr _ fun key hs => ?_
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq]
  exact (mean_congr _ fun w _ => (mean_congr _ fun r hr => congrArg ind (propext (one key hs r hr))).trans (mean_const _ _)).trans (mean_const _ _)
/-- **The game can be won,** exactly as often as a stock key passes the key test, for each frame, build, layers, digests, corrupt set and cap. -/
theorem digested_won (X : F.Rules C C') (N : ℕ) : let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    V.chance X.profile (G.play N fun _ => digestThief G) = y ∧ 0.66 ≤ y :=
  ⟨(digest_always G N).chance V _, (bothWon N X).2.2⟩

/-- **A deployment with builds has layers and digests too.** Under each pair of sets, on a KEM and on a dealer, the premises on deployment, build and layers hold together.
Widths and the sizes of the frame come from `rows_as_specified`. -/
theorem Built.digests {D : F.Deployment} {n : ℕ} (h : Built D n) {d : Chains} (fit : ChainsFit d) (C : Finset p.Party) (C' : Sets p.Party p.f) (sub : C ⊆ C'.1) (kem : Bool) :
    D.Ok (2 ^ 256) (bits 256) ∧ ∃ (V : Build (F.setting C C')) (L : Layers V), Nonempty (Digests L) ∧ onKem V.O = kem ∧ AsSpecified V ∧
      V.Ok (D.rules C C').profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * n) ∧ Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧
      Nat.card L.Seed = 2 ^ 512 ∧ L.Near (drawn p.row.n d) (1 / 2 ^ 300) := by
  obtain ⟨V, a, b, c⟩ := (h.2 C C' sub).2.2 kem
  obtain ⟨L, g, k₁, k₂, k₃, near⟩ := digests_exist V b fit
  exact ⟨h.1, V, L, g, a, b, c, k₁, k₂, k₃, near⟩

end MoulinTables.Two.Run.Witness
