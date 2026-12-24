import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.FileRun
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.JoinStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Filed.CallerProof
/-! # The caller notes a false key file -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Filed
open Classical Finset Function Common Common.Threshold Common.Hop
open Shared.Games Moulin.Proof
variable {G : Setup} {K : MoulinMajority.Kem}
theorem fixed_asking {β γ : Type} (g : Table' G) (R : Model (onBytes K G)) {p : Octets G γ} (n : NoDraw p) (k : γ → Moving K G β) (c) :
    fixed g ((asking p >>= k).serve R.answer c) = fixed g ((k (Hop.eval g p)).serve R.answer c) := by
  induction p with
  | ret => rfl
  | draw => exact n.elim
  | ask z f ih => exact ih (g z) (n _)
theorem value_of {γ : Type} {g : Table' G} {p : Octets G γ} {a : γ} (h : fixed g p = .pure a) : Hop.eval g p = a := by
  have := Seen.eval_mem g p
  rw [h] at this
  exact (PMF.mem_support_pure_iff ..).1 this
theorem join_eq (o : Table' G) (R : Model (onBytes K G)) (c : Config (onBytes K G)) (halts : Bool) (s : Notes) (i run p task period seed key known old report σ new u h) (nb : s.bad = none)
    (sl : Slips K o s task key known old report σ u h) : let y := (s.filed.lookup (255 :: List.ofFn u)).getD (old, report); let s' := { s with bad := some ⟨known, old, report, y.1, y.2, u, σ⟩ }
    fixed o ((serve halts (.join i run p task period seed key known old report σ new) s).serve R.answer c) =
      fixed o ((if halts then pure (none, s') else stepping i run (.inr (.open p task period seed (some key) old new)) s').serve R.answer c) := by
  obtain ⟨hu, hh, hv, br, co, kn, hz, no⟩ := sl
  have nz : (((decodeParts task).getD []).getD 5 [], key, old) ∉ s.seen := fun m => no ⟨_, m, rfl, hz⟩
  have nf : s.seen.find? (Shows old report ·) = none := List.find?_eq_none.2 fun z m v => no ⟨z, m, of_decide_eq_true v⟩
  intro y s'
  rw [serve]
  erw [fixed_asking o R (p := fn (hashIn "holds" [report])) (fun _ => trivial), value_of hu, fixed_asking o R (p := fn (hashIn "cohort" [old])) (fun _ => trivial), value_of hh]
  dsimp only
  erw [fixed_asking o R (still_verify (K := K) ([], ()) (known.rho, high known.t) (255 :: List.ofFn u) σ), value_of hv]
  rw [if_pos ⟨by simp [nb], trivial, br, co, kn, hz⟩, starting, if_neg nz]
  dsimp only
  rw [nf, nb]
  rfl
theorem noted (o : Table' G) (R : Model (onBytes K G)) (c : Config (onBytes K G)) (halts : Bool) (s : Notes) (i run x) :
    ∀ r ∈ (fixed o ((if halts then pure (none, s) else stepping i run x s).serve R.answer c)).support, r.1.2.bad = s.bad := by
  refine leaves_at ?_
  cases halts
  · simp only [Bool.false_eq_true, if_false]
    exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => by exact rfl
  · exact rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Filed
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.ByteMove.Hand (Tri zeros)
open Moulin.Engine (nth)
open MoulinMajority.Witness.More (fineTable)
theorem slips (task old other : Bytes) (hn : (((decodeParts task).getD []).getD 5 []).length ≤ 64) (ho : old.length < 2 ^ 64) (ne : other ≠ old) :
    ∃ (o : (z : Octet Tri) → Octet.Ans Tri z) (key : _) (report : _) (σ : _) (u h : _), Slips kem o { seen := [(((decodeParts task).getD []).getD 5 [], key, other)] } task key key old report σ u h := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, fine, t0, α, α', α0, α0', li, li'⟩ := keyPart formPart
  obtain ⟨U₀, e₁, e₂, b₀, f₀⟩ := batchPart S'.key S'.v α' (by rw [k₂]) li'
  obtain ⟨BW, qW, σ, ph⟩ := phasePart U₀ α' b₀ f₀ (by rw [e₁, k₂]; exact t0) α0' (e₂ ▸ li')
  obtain ⟨f, s, -, -⟩ := tableNext S.T U₀.T U₀.key (t₁ ▸ ok.ok.plain) b₀.plain
  let o := tableWith fineTable f s 0
  generalize hname : ((decodeParts task).getD []).getD 5 [] = name at *
  let junk : Bytes := encode [List.ofFn (o (.inr (.inl (hashIn "cohort" [old]))) : Dig), name, List.ofFn U₀.key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth U₀.key.t)), [], []]
  have short : junk.length < 2 ^ 64 := lt_of_le_of_lt (encode_le (n := 4416) (by norm_num) (by
      simp only [List.forall_mem_cons]; exact ⟨List.length_ofFn.trans_le (by norm_num), hn.trans (by norm_num), by simp, by rw [MoulinMajority.Byte.pack_length]; decide, by simp, by simp, nofun⟩)) (by simp)
  have back : cohortIn junk = List.ofFn (o (.inr (.inl (hashIn "cohort" [old]))) : Dig) := by
    rw [cohortIn, MoulinMajority.Byte.decode_encode _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]; rfl
  refine ⟨o, U₀.key, junk, σ, o (.inr (.inl (hashIn "holds" [junk]))), o (.inr (.inl (hashIn "cohort" [old]))), rfl, rfl, ?_,
    ⟨by simp, by simp only [List.forall_mem_cons]; exact ⟨short, ho, nofun⟩⟩, back, ⟨_, .head _, rfl⟩, ⟨_, [], [], by rw [hname]⟩, fun ⟨z, m, e, _⟩ => ?_⟩
  · show fixed o (Prog.via _ (Prog.via _ _ : Prog _ _ Prop)) = _
    rw [Common.via_via, fixed_through _ fineTable _ fun _ => rfl]
    exact ph.valid _
  · rw [List.mem_singleton.1 m] at e; exact ne e
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem join_notes : JoinNotes := ⟨fun _ _ o R c s i run p task period seed key known old report σ new u h nb sl =>
    ⟨fun halts r m => Filed.noted o R c halts _ i run _ r (Filed.join_eq o R c halts s i run p task period seed key known old report σ new u h nb sl ▸ m),
      Filed.join_eq o R c false s i run p task period seed key known old report σ new u h nb sl⟩,
  fun _ _ _ _ _ _ _ => by rw [Filed.serve, if_neg]; simp [joining],
  _, Seen.kem, MoulinMajority.Witness.trio_ok 2, fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), Seen.even_codes.1, ⟨⟨0, by decide⟩⟩, Seen.slips⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
