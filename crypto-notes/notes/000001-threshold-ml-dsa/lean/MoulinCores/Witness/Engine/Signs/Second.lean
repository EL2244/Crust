import MoulinCores.Witness.Engine.Signs.Common
import MoulinCores.Witness.Engine.Runs.After

/-! # Second kind: from the parts to a signature on the engine as specified

The proof takes a constant `H`, under which each short response verifies. `Signs/Each` has the form for each `H` and each key that fit. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {c : p.Crew} {B σ : Type} {RB : B → Type}
  {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val}

theorem mem_signing {g : (z : K.Port B) → σ → PMF (z.Ans RB × σ)} {P : K.Player B RB (Option Sig)} {key msg u} (hk : key ∈ (ideal Stock.key).support) {r sg}
    (hr : r ∈ (lawWith (stepWith ν N H T (K.ports B RB) g key) P ({}, u)).support) (e : r.1 = some sg) (hv : Valid H key.pub.pk msg sg)
    (hs : msg ∈ r.2.1.desk.book.signed) : (True, r.2.2) ∈ (lawWith g (signing K T ν N P msg) u).support := by
  have eq {α : Type} (m : F.Code (K.Port B) (Port.Ans RB) α) : (m.via (answered T)).via (answered (V' := fun _ => Out) H) = plainOn H T m := by
    rw [via_via, plainOn]; congr 1; funext x
    rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [eq, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    convert hr using 3
    funext x s
    cases x <;> rfl
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, via_bind, via_accepts', Frame.hashed, via_call, accepts, verify_fixed, pure_bind, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)

theorem signs_on (ch : Chooses) (parts : Parts) (point : Point) {write wrap lead back z d a₀ τ run ε chance} {pre : Prog B RB Unit}
    (fit : Fits K X c write wrap lead back z N d a₀ τ run) (bare : F.tagged = false) (hR : F.rings.Ok ε) (ground : Grounded K X chance pre run) (g msg T) :
    0 < chance (signing K T d.draw N (coordinator K X c write wrap lead back a₀ pre run g msg) msg) := by
  obtain ⟨key, hk, o, gk, ho⟩ := exists_key
  obtain ⟨h, val, Z, prep⟩ := prepared (H := fun _ => o) (msg := msg) ch parts point fit bare ground g gk ho
  have hp : Passing K fun z : K.Post B => call (R := Port.Ans RB) z.port := fun _ _ => rfl
  obtain ⟨r, hr, x, V, hd, -, ready, pass, -⟩ := prep _ T hp
  obtain ⟨u, hu⟩ := PMF.support_nonempty (lawWith (stepOn N (fun _ => o) T (K.ports B RB) Z.host key)
    ((afterAt c 2 key.pub msg (leadOf a₀ r.1)).via (lateOn _ _)) r.2)
  obtain ⟨sg, -, out⟩ := signsAt p F C' c N _ T _ _ _ _ _ _ _ Z.host key msg ε 2 none hd r.2.1 r.2.2 V _ fit.joined.profile hR
    (.inl ⟨rfl, rfl, fit.room.2.1⟩) fit.room.2.2 gk.2.2 ready u hu
  refine Z.pos _ ⟨_, mem_signing (T := T) (r := u) hk ?_ (out pass) pass.2.2.2 sg⟩
  refine mem_lawWith_seq.2 ⟨_, setUp_ends Z hp _, mem_lawWith_seq.2 ⟨(some key.pub, _), ?_, mem_lawWith_seq.2 ⟨r, hr, ?_⟩⟩⟩
  · rw [act, askOn, lawWith_call]
    exact (key_step Z gk.2.2).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl
  · rw [late_eq]; exact hu

theorem signs_of (st : Staged) (ch : Chooses) (parts : Parts) (point : Point) : SignsSpecified := by
  intro p F C' K X c write wrap lead back z N d a₀ τ run ε g msg T fit bare hR
  obtain ⟨a, b⟩ := st p F C' K X τ run ⟨lead⟩ fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => signs_on ch parts point fit bare hR (a D) g msg T, fun W D h => signs_on ch parts point fit bare hR (b W D h) g msg T⟩

end MoulinCores.Run.Signs
