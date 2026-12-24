import MoulinCores.Witness.Engine.Signs.FirstBeforeRun
import MoulinCores.Witness.Engine.First.Honest.Join

/-! # First kind: from the two parts of the run to a signature beside random oracles

The proof takes a constant `H`, under which each short response verifies. `Signs/Each` has the form for each `H` and each key that fit. -/
noncomputable section
namespace MoulinCores.Run.Signs.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Run.First
open Run.Honest (answered mem_aside)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {c : p.Crew} {B : Type}
  {RB : B → Type} {chance : Prog (K.Port B) (Port.Ans RB) Prop → ℝ} {pre : Prog B RB Unit} {run : K.setup.H → K.setup.Id} {h : (z : K.hash.Raw) → K.hash.Ans z}
  {val : K.streams.short.Streams} {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {key : Key}

theorem over_plain (Z : Hosted K X chance pre run h val) (ps) : Over panel Z ps ν N H T key (step panel ν N H T (portsOf K ps) Z.host key) id (fun _ s => s)
    (fun _ _ _ _ => none) (fun _ => True) False :=
  ⟨fun _ _ _ _ => (PMF.map_id _).symm, fun _ _ => ⟨rfl, rfl, id⟩, fun _ _ _ x _ s' _ _ _ td _ _ _ e =>
    ⟨s', x, by erw [e]; exact (PMF.mem_support_pure_iff ..).2 rfl, td.like, rfl, id, fun _ _ _ => rfl, nofun⟩⟩
theorem plain_eq {Q α : Type} {A : Q → Type} (m : Run.First.Code F Q A α) : (m.via (answered T)).via (answered (V' := fun _ => Out) H) = plain H T m := by
  rw [via_via, plain]; congr 1; funext x
  rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
theorem mem_signing {σ : Type} {g : (z : K.Port B) → σ → PMF (z.Ans RB × σ)} {P : Supplied.Caller K B RB (Option Sig)} {msg u} (hk : key ∈ (ideal Stock.key).support) {r sg}
    (hr : r ∈ (lawWith (step panel ν N H T (Supplied.ports K B RB) g key) P ({}, u)).support) (e : r.1 = some sg) (hv : Valid H key.pub.pk msg sg)
    (hs : msg ∈ r.2.1.base.desk.book.signed) : (True, r.2.2) ∈ (lawWith g (signing panel K T ν N P msg) u).support := by
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [plain_eq, plain_bind, show plain H T (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [plain_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [plain, via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    convert hr using 3
    funext x s
    cases x <;> rfl
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, plain, via_bind, via_accepts', outer, via_call, accepts, verify_fixed, pure_bind, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)
theorem some_party (ok : p.Ok) (c : p.Crew) : Nonempty p.Party :=
  (card_pos.1 (show 0 < #(p.signers c) by have := ok.sizes.1; have := ok.sizes.2.2 c; omega)).elim fun j _ => ⟨j⟩

theorem signs_on (ch : Chooses) (parts : Parts) (point : Point) (later : SignsAt) {write wrap lead back z d a₀ τ ε χ} (g msg)
    (fit : Fits K X c write wrap lead back z N d a₀ τ run) (tg : Tagged panel X z.k) (hR : Wire.First.Ok F.rings panel ε) (hχ : Run.First.Honest.Zero χ)
    (hT : T .tagKeys = fun _ => χ) (ground : Grounded K X chance pre run) :
    0 < chance (signing panel K T d.draw N (coordinator panel c K X write wrap lead back χ a₀ pre run g msg) msg) := by
  obtain ⟨key, hkey, o, gk, ho⟩ := exists_key
  obtain ⟨h, val, Z, all⟩ := ready (H := fun _ => o) (msg := msg) ch parts point fit tg hχ ground g gk ho
  obtain ⟨r, hr, e, x, V, hd, e₁, -, rdy, pass, -⟩ := all (fun z => call (R := Port.Ans RB) z.port) T _ _ _ _ _ _ _ (fun _ _ => rfl) hT (over_plain Z _) {} rfl trivial
  obtain ⟨u, hu⟩ := PMF.support_nonempty (lawWith (step panel d.draw N (fun _ => o) T (Supplied.ports K B RB) Z.host key)
    ((after panel c key.pub msg (leadOf a₀ e)).via (late _ _)) r.2)
  obtain ⟨sg, out⟩ := later p F panel C' c _ N _ T _ _ _ _ _ _ _ _ key χ msg ε hd r.2.1 r.2.2 V _ fit.joined.profile fit.joined.frame tg.2.1 hR hχ hT fit.room.2.1
    fit.room.2.2 gk.1 gk.2.1 gk.2.2 rdy u hu
  exact Z.pos _ ⟨_, mem_signing (T := T) (r := u) hkey (mem_lawWith_seq.2 ⟨r, hr, by rw [e₁]; exact hu⟩) (out pass) pass.2.2.2 sg⟩
theorem signs_of (st : Staged) (ch : Chooses) (parts : Parts) (point : Point) (later : SignsAt) : SignsSpecified := by
  intro p F panel C' K X c write wrap lead back z N d a₀ τ run ε χ g msg T fit tg hR hχ hT
  obtain ⟨a, b⟩ := st p F C' K X τ run (some_party fit.joined.profile c) fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => signs_on ch parts point later g msg fit tg hR hχ hT (a D), fun W D l => signs_on ch parts point later g msg fit tg hR hχ hT (b W D l)⟩

end MoulinCores.Run.Signs.First
