import MoulinMajority.Sealed.OnBytes.Moves.Witness.FileRun
import MoulinMajority.Sealed.OnBytes.Moves.Witness.JoinStatement
import MoulinMajority.Sealed.OnBytes.Moves.Filed.CallerProof
/-! # The caller notes a false key file -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Filed
open Classical Finset Function Common Common.Threshold Common.Hop
open Shared.Games Moulin.Proof
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem}
theorem fixed_asking {β γ : Type} (g : Table' G) (R : Model (onBytes T K G)) {p : Octets G γ} (n : NoDraw p) (k : γ → Moving T K G β) (c) :
    fixed g ((asking p >>= k).serve R.answer c) = fixed g ((k (Hop.eval g p)).serve R.answer c) := by
  induction p with
  | ret => rfl
  | draw => exact n.elim
  | ask z f ih => exact ih (g z) (n _)
theorem value_of {γ : Type} {g : Table' G} {p : Octets G γ} {a : γ} (h : fixed g p = .pure a) : Hop.eval g p = a := by
  have := Seen.eval_mem g p
  rw [h] at this
  exact (PMF.mem_support_pure_iff ..).1 this
theorem join_eq (o : Table' G) (R : Model (onBytes T K G)) (c : Config (onBytes T K G)) (halts : Bool) (s : Notes) (i run p task period seed key known report σ u) (nb : s.bad = none)
    (h : Slips T K o s task key known report σ u) : let s' := { s with bad := some ⟨known, report, (s.filed.lookup (255 :: List.ofFn u)).getD report, u, σ, s.cx⟩ }
    fixed o ((serve halts (.join i run p task period seed key known report σ) s).serve R.answer c) =
      fixed o ((if halts then pure (none, s') else stepping i run (.inr (.open p task period seed (some key))) s').serve R.answer c) := by
  obtain ⟨hu, hv, br, kn, hz, no⟩ := h
  have nz : (((decodeParts task).getD []).getD 5 [], key) ∉ s.seen := fun m => no ⟨_, m, hz⟩
  have nf : s.seen.find? (Holds s.cx report ·) = none := List.find?_eq_none.2 fun z m v => no ⟨z, m, of_decide_eq_true v⟩
  intro s'
  rw [serve]
  erw [fixed_asking o R (p := fn (hashIn "holds" [report])) (fun _ => trivial), value_of hu]
  dsimp only
  erw [fixed_asking o R (still_verify (T := T) (K := K) ([], ()) (known.rho, high known.t) (255 :: List.ofFn u) σ), value_of hv]
  rw [if_pos ⟨by simp [nb], trivial, br, kn, hz⟩, starting, if_neg nz]
  dsimp only
  rw [nf, nb]
  rfl
theorem noted (o : Table' G) (R : Model (onBytes T K G)) (c : Config (onBytes T K G)) (halts : Bool) (s : Notes) (i run x) :
    ∀ r ∈ (fixed o ((if halts then pure (none, s) else stepping i run x s).serve R.answer c)).support, r.1.2.bad = s.bad := by
  refine leaves_at ?_
  cases halts
  · simp only [Bool.false_eq_true, if_false]
    exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => by exact rfl
  · exact rfl
end MoulinMajority.Sealed.OnBytes.Moves.Making.Filed
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.ByteMove.Hand (Tri zeros)
open Moulin.Engine (nth)
open MoulinMajority.Witness.More (fineTable)
theorem slips (task other : Bytes) (cx : ℕ → Bytes) (hn : (((decodeParts task).getD []).getD 5 []).length ≤ 64) (hc : ∀ ρ, (cx ρ).length ≤ 64) (ne : other ≠ ((decodeParts task).getD []).getD 5 []) :
    ∃ (o : (z : Octet Tri) → Octet.Ans Tri z) (key : _) (report : _) (σ : _) (u : _), Slips site kem o { cx := cx, seen := [(other, key)] } task key key report σ u := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, fine, t0, α, α', α0, α0', li, li'⟩ := keyPart formPart
  obtain ⟨U₀, e₁, e₂, b₀, f₀⟩ := batchPart S'.key S'.v α' (by rw [k₂]) li'
  obtain ⟨BW, qW, σ, ph⟩ := phasePart U₀ α' b₀ f₀ (by rw [e₁, k₂]; exact t0) α0' (e₂ ▸ li')
  obtain ⟨f, s, -, -⟩ := tableNext S.T U₀.T U₀.key (t₁ ▸ ok.ok.plain) b₀.plain
  let o := tableWith fineTable f s 0
  generalize hname : ((decodeParts task).getD []).getD 5 [] = name at *
  let junk : Bytes := encode [cx U₀.key.committee, name, List.ofFn U₀.key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth U₀.key.t)), [], []]
  have short : junk.length < 2 ^ 64 := lt_of_le_of_lt (encode_le (n := 4416) (by norm_num) (by
      simp only [List.forall_mem_cons]; exact ⟨(hc _).trans (by norm_num), hn.trans (by norm_num), by simp, by rw [MoulinMajority.Byte.pack_length]; decide, by simp, by simp, nofun⟩)) (by simp)
  refine ⟨o, U₀.key, junk, σ, o (.inr (.inl (hashIn "holds" [junk]))), rfl, ?_,
    ⟨by simp, List.forall_mem_singleton.2 short⟩, ⟨_, .head _, rfl⟩, ⟨[], [], by rw [hname]⟩, fun ⟨z, m, v, w, e⟩ => ?_⟩
  · show fixed o (Prog.via _ (Prog.via _ _ : Prog _ _ Prop)) = _
    rw [Common.via_via, fixed_through _ fineTable _ fun _ => rfl]
    exact ph.valid _
  · rw [List.mem_singleton.1 m] at e
    have := MoulinMajority.Byte.encode_inj _ _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) e
    exact ne (List.cons.inj (List.cons.inj this).2).1.symm
end MoulinMajority.Sealed.OnBytes.Moves.Making.Seen
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
theorem join_notes : JoinNotes := ⟨fun _ _ _ o R c s i run p task period seed key known report σ u nb h =>
    ⟨fun halts r m => Filed.noted o R c halts _ i run _ r (Filed.join_eq o R c halts s i run p task period seed key known report σ u nb h ▸ m), Filed.join_eq o R c false s i run p task period seed key known report σ u nb h⟩,
  fun _ _ _ _ _ _ _ _ => by rw [Filed.serve, if_neg]; simp [joining],
  _, Seen.site, Seen.kem, MoulinMajority.Witness.trio_ok 2, fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), Seen.even_codes.1, Seen.even_codes.2, ⟨⟨0, by decide⟩⟩, Seen.slips⟩
end MoulinMajority.Sealed.OnBytes.Moves.Making
