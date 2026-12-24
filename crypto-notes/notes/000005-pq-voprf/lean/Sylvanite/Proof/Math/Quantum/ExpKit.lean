import Sylvanite.Spec.QuantumExp
import Sylvanite.Proof.Math.Quantum.SeekFront
import Sylvanite.Proof.Math.Quantum.ThinExt
import Sylvanite.Proof.Math.Quantum.Nest
import Sylvanite.Proof.Math.Quantum.Halt
import Sylvanite.Proof.Math.Quantum.PrfCut
import Sylvanite.Proof.Math.Quantum.ExpDen
/-! The calls of the searches on strings, when all functions but the inner oracle are fixed. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (E : (C.suite N).cl.Thin) {u : ℕ} {M : Reg Bytes} {α : Type}
  (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (g : (C.suite N).SymQ → (C.suite N).P.F)
  (τ : ∀ x, EntR (C.suite N) u x) (O : Bytes → Block)

abbrev LE (u : ℕ) := Log (In E u) (InR E u) × Unit
abbrev BE (u : ℕ) (M : Reg Bytes) := Bas (InR E u) (regE T E u M)

/-- The operators of the calls. -/
noncomputable abbrev kM := krausM (β := E.Tab ⊕ Chunks (C.suite N)) (R₁ := InR E u) (M := regE T E u M)
  (D₂ := domO C N u M) (k := 4) (RY := SumR (OutR C N u) fun _ => (C.suite N).P.F)
  (fun _ => joinH O τ) fun y (v : Unit) => PMF.pure (joinH (joinH O τ) g y, v)

variable {T E g τ O}
theorem wp_call (y) (s : LE E u) (F ψ) : wp ((MProg.call y : EM T E u M _).sim (kM T E g τ O) s) F ψ =
    F (joinH (joinH O τ) g y, s) ψ := by
  erw [sim_ask]
  exact (wp_map ..).trans ((wp_coin ..).trans (ex_pure ..))

theorem wp_calls {Z β} {RZ : Z → Type} (f : Z → Out C N u ⊕ (C.suite N).SymQ)
    (e : ∀ z, SumR (OutR C N u) (fun _ => (C.suite N).P.F) (f z) → RZ z) (p : Comp Z RZ β)
    (s : LE E u) (F ψ) :
    wp ((p.subst fun z => e z <$> (MProg.call (f z) : EM T E u M _)).sim (kM T E g τ O) s) F ψ =
    Ex (p.eval fun z => e z (joinH (joinH O τ) g (f z))) fun a => F (a, s) ψ := by
  induction p with
  | pure a => exact (ex_pure a fun a => F (a, s) ψ).symm
  | sample p k ih => rw [eval_sample, ex_bind]; exact ex_congr _ fun b _ => ih b
  | query z k ih => erw [subst_query, sim_bind, wp_bind, wp_sim_map, wp_call]; exact ih _

theorem wp_strs {β} (p : Comp Bytes (RB Bytes Block) β) (s : LE E u) (F ψ) :
    wp ((strs (M := M) T E p).sim (kM T E g τ O) s) F ψ = Ex (p.eval O) fun a => F (a, s) ψ := by
  have := wp_calls (T := T) (M := M) (g := g) (τ := τ) (O := O) (fun b => .inl (.inl b))
    (fun _ => id) p s F ψ
  simp only [id_map, id] at this; exact this

theorem wp_symsM {β} (p : (C.suite N).Sym β) (s : LE E u) (F ψ) :
    wp ((symsM (M := M) T E p).sim (kM T E g τ O) s) F ψ = Ex (p.eval g) fun a => F (a, s) ψ := by
  have := wp_calls (T := T) (M := M) (g := g) (τ := τ) (O := O) .inr (fun _ => id) p s F ψ
  simp only [id_map, id] at this; exact this

theorem wp_entryM (x) (s : LE E u) (F ψ) :
    wp ((entryM (M := M) T E x).sim (kM T E g τ O) s) F ψ = F (τ x, s) ψ := wp_call ..

theorem wp_op (o) (s : LE E u) (F ψ) : wp ((MProg.op o : EM T E u M _).sim (kM T E g τ O) s) F ψ =
    wp (kM T E g τ O (.inl o) s) F ψ := by erw [sim_ask]

theorem wp_askC (p) (s : LE E u) (F ψ) : wp ((askC (M := M) T E p).sim (kM T E g τ O) s) F ψ =
    wp (cread (.inr p) s.1) (fun o => F (o.1, o.2, ())) ψ := (wp_op ..).trans (wp_map ..)
theorem wp_peekT (t) (s : LE E u) (F ψ) : wp ((peekT (M := M) T E t).sim (kM T E g τ O) s) F ψ =
    wp (cpeek (.inl t) s.1) (fun o => F (o.1, o.2, ())) ψ := (wp_op ..).trans (wp_map ..)

theorem wp_testE (i s c) (L : LE E u) (F ψ) :
    wp ((testE (M := M) T E K i s c).sim (kM T E g τ O) L) F ψ =
      Ex ((testHit K (etaOf τ) i s c).eval g) fun a => F (a, L) ψ := by
  rcases c with (_ | _ | _ | _ | _ | _) | _ <;> try exact wp_symsM ..
  erw [testE, sim_bind, wp_bind, wp_entryM, sim_bind, wp_bind, wp_entryM, wp_symsM]
  rfl

def isH2 : (C.suite N).HQ → Bool | .h2 .. => true | _ => false

/-- A value that does not depend on the check hash. -/
theorem wp_givenM (s) {h : (C.suite N).HQ} (hh : ∀ a b c d e, h ≠ .hc a b c d e) (L : LE E u) (F ψ) :
    wp ((givenM (M := M) T E K G s h).sim (kM T E g τ O) L) F ψ =
    wp (((if isH2 h then (fun _ => ()) <$> askC T E none else pure ()) : EM T E u M Unit).sim
      (kM T E g τ O) L) (fun o => F (given K G s τ (fun _ => Classical.arbitrary _) h, o.2)) ψ := by
  have rd : ∀ (o : Option (Ent (C.suite N) u)) (F : _ × LE E u → _ → ℝ≥0∞) ψ,
      wp ((o.elim (pure none) fun x => (fun r => some (⟨x, r⟩ : Σ x, EntR _ u x)) <$>
        entryM (M := M) T E x).sim (kM T E g τ O) L) F ψ = F (o.map fun x => ⟨x, τ x⟩, L) ψ := by
    rintro (_ | x) F ψ
    exacts [rfl, (wp_sim_map ..).trans (wp_entryM ..)]
  have e : given K G s (Slots.tab ![(needs (QR := QR C N) K (.inl h) 0).map fun x => ⟨x, τ x⟩,
      (needs (QR := QR C N) K (.inl h) 1).map fun x => ⟨x, τ x⟩,
      (needs (QR := QR C N) K (.inl h) 2).map fun x => ⟨x, τ x⟩]) (fun _ => Classical.arbitrary _) h =
      given K G s τ (fun _ => Classical.arbitrary _) h := by
    have : ∀ j x, needs (QR := QR C N) K (.inl h) j = some x → Slots.tab ![
        (needs (QR := QR C N) K (.inl h) 0).map fun x => ⟨x, τ x⟩,
        (needs (QR := QR C N) K (.inl h) 1).map fun x => ⟨x, τ x⟩,
        (needs (QR := QR C N) K (.inl h) 2).map fun x => ⟨x, τ x⟩] x = τ x := fun j x a => by
      refine Eq.trans (congrArg (Slots.tab · x) ?_) (tab_loaded τ a)
      funext j; fin_cases j <;> rfl
    cases h
    case hc => exact absurd rfl (hh _ _ _ _ _)
    all_goals exact fixd_needs K (Shown G s) this
  cases h
  case hc => exact absurd rfl (hh _ _ _ _ _)
  all_goals
    erw [givenM, sim_bind, wp_bind, rd, sim_bind, wp_bind, rd, sim_bind, wp_bind, rd]
    try any_goals (dsimp only; rw [e]; first | rfl | (erw [if_pos rfl, if_pos rfl, sim_bind, wp_bind]; rfl))
    all_goals nofun

variable (T) (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q) (Hr : ∀ q, T.β.SideR q)

theorem eval_read_strOf (q) : (T.β.read q).eval (strOf T Hc H Hr) = PMF.pure (zOf Hc H q) :=
  T.β.eval_read_toLocal _ _ q

theorem enc_strOf {b q i} (h : T.β.dec b = some ⟨q, i⟩) :
    strOf T Hc H Hr b = (T.β.split q).symm (zOf Hc H q, Hr (.inl q)) i := by
  simp only [strOf, toLocal, h]; rfl

theorem put_strOf (hb : Blockwise T) {b h i} (e : T.β.dec b = some ⟨.inl (.inl h), i⟩)
    (o : Option ((C.suite N).HR h)) (ho : o ≠ none → ∀ s, h ≠ .expA s) :
    (T.β.split (.inl (.inl h))).symm (o.getD (H (.inl h)), Hr (.inl (.inl (.inl h)))) i =
      o.elim (strOf T Hc H Hr b) fun r => putAt T (.inl (.inl h)) i r (strOf T Hc H Hr b) := by
  rw [enc_strOf T Hc H Hr e]
  cases o with
  | none => rfl
  | some r =>
    have := hb h (ho nofun) r ((T.β.split (.inl (.inl h))).symm (H (.inl h), Hr (.inl (.inl (.inl h))))) i
    rwa [Equiv.apply_symm_apply] at this

theorem given_expA (s c) {h} (e : given K G s τ c h ≠ none) (x) : h ≠ .expA x := by
  rintro rfl; exact e rfl

theorem given_getD (s) (c : HC (C.suite N) u → (C.suite N).H.Dig) (h) :
    (fixd K (outsOf τ) (etaOf τ) (Shown G s) (.inl h)).getD (joinC K c H (.inl h)) =
      (given K G s τ c h).getD (H (.inl h)) := by
  cases h <;> try rfl
  simp only [given, hcOf, joinC, fixd]
  cases K.idx _ <;> rfl

theorem val_overE (hs : Single T.β E) (hb : Blockwise T) (s) (A c b) :
    (overE T E K G s).val b (joinH A c) (joinH (strOf T Hc H Hr) τ) = some
      (strOf T (fun q => E.carve.join A (joinH Hc H) (.inl q))
        (fun q => (fixd K (outsOf τ) (etaOf τ) (Shown G s) q).getD (joinC K c H q)) Hr b) := by
  simp only [overE]
  congr 1
  split
  · rename_i h i e
    rw [enc_strOf T _ _ Hr e]
    exact ((congrArg (fun r => (T.β.split _).symm (r, _) i) (given_getD K G H s c h)).trans
      (put_strOf T Hc H Hr hb e _ (given_expA K G s c))).symm
  · rename_i ne
    refine (congrFun (join_strOf T hs A Hc H Hr) b).trans ?_
    simp only [strOf, toLocal]
    cases e : T.β.dec b with
    | none => rfl
    | some x =>
      obtain ⟨(q | q | q) | q, i⟩ := x
      exacts [(ne _ _ e).elim, rfl, rfl, rfl]

theorem at_queryF (q : Query (RB Bytes Block) M) (w) : (queryF T Hr q).at' w =
    (q.at' w).bind fun b => (T.β.dec b).bind fun x => ((toV C N).dec x.1).map (·.1) := by
  show (((q.at' w).bind _).bind _).bind _ = _
  cases q.at' w with
  | none => rfl
  | some b =>
    simp only [Option.bind_some, Local.inr, toLocal, Final.apart]
    cases T.β.dec b <;> rfl

end Sylvanite.Final.QPrf
