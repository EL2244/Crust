import MoulinMajority.Counted.Proof.Forgery.Plan
import MoulinMajority.Counted.Proof.Programs.BoxHash
import Cost.Proof.Nilas.Identity
import Common.KeyOnly.Statement.Recovery
/-! # The last steps of the reductions from key-only forgery and key recovery, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Bottom
open Classical Common Cost.Val Cost.Mldsa Cost.Ladder
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Box (hashPort asksHash le_short wds verify_made recompute_made)
open MoulinMajority.Counted.Forgery (hashTo)
open Cost.Short (ev_both)
open Cost.Gyre (stockEnd pairs ints)
variable {E : Library} {v : Val} {c : Code} {m B f : ℕ}

/-! ## The verifier -/
/-- A forgery with the key of the instance, from their codes. -/
theorem args_made : Made (2 ^ 11) fun c => ∀ E b (o : Bytes × Sig) (i : Instance) w, sized b o w →
    Ev E (pair w (code i)) (PK.of i.1 i.2, o) (both pkey (both (sized b) (sized b))) c (2 ^ 24) :=
  ⟨_, fun E b o i w p => (ev_both (evAfter (c' := .snd) (key_made.spec E i) rfl) (show Ev E (pair w (code i)) o _ .fst 1 from ⟨w, _, rfl, by
    obtain ⟨rfl, l⟩ := p
    have e : (code o).size = (code o.1).size + (code o.2).size + 1 := rfl
    exact ⟨⟨rfl, by change (code o.1).size ≤ b; omega⟩, rfl, by change (code o.2).size ≤ b; omega⟩, le_rfl⟩)).le (by decide),
    Sized.out.trans (by decide +kernel)⟩
theorem light_made : Made (2 ^ 10) fun c => ∀ E (h : Vec 6 Bool) (ok : Prop) w, both (table (sized 2)) (sized 2) (h, ok) w →
    Ev E w (ok ∧ weight h ≤ 55) (sized 2) c (2 ^ 22) :=
  ⟨_, fun E h ok w p => Ev.le (Ev.once (x := (h, ok)) (f := fun y => y.2 ∧ weight y.1 ≤ 55) (r' := sized 2) (ev_id p)
    fun _ => by unfold weight; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem accepts_made : Made (2 ^ 18) fun c => ∀ E δ B f b (o : Bytes × Sig) (i : Instance) w, b + 2 ^ 14 ≤ B → sized b o w →
    Ex E δ (hashPort B f) (pair w (code i)) (accepts call 55 (.of i.1 i.2) o.1 o.2) (sized 2) c (2 ^ 37 + 2 ^ 8 * b + 4 * f) :=
  ⟨_, fun E δ B f b o i w e p => (Ex.from (args_made.spec E b o i w p) fun u g => Ex.mapBy (f := fun ok => ok ∧ weight o.2.h ≤ 55)
    (verify_made.spec E δ B f b (_, o) u e g) fun z => (ev_both (evAfter (c' := .comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))
      (v := pair u z.w) (k := 9) (loadHint.spec E o.2.h) (congrArg (fun x : Val => (pure (x.snd.snd, 9) : Run _)) g.2.2.1)) (ev_snd z.ok)).comp
      (light_made.spec E _ _)).mono (fun _ _ => id) (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
theorem solves_made : Made (2 ^ 18) fun c => ∀ E δ B f b (o : Bytes × Sig) (i : Instance) w, b + 2 ^ 14 ≤ B → sized b o w →
    Ex E δ (hashPort B f) (pair w (code i)) ((fun y => ((y.1, y.2.1, o.2.z) : World.Target)) <$> recompute call (.of i.1 i.2) o.1 o.2)
      (sized (2 ^ 16)) c (2 ^ 37 + 2 ^ 8 * b + 4 * f) :=
  ⟨_, fun E δ B f b o i w e p => (Ex.from (args_made.spec E b o i w p) fun u g => Ex.mapBy
    (recompute_made.spec E δ B f b (_, o) u e g) fun z => (evAfter (c' := .comp .fst (.comp .snd (.comp .snd (.comp .snd .fst))))
      (v := pair u z.w) (k := 9) (loadFive.spec E o.2.z) (congrArg (fun x : Val => (pure (x.snd.fst, 9) : Run _)) g.2.2.1)).via (ev_snd z.ok)
      (solution_made.spec E z.a o.2.z)).mono (fun _ _ => sized_le (by norm_num)) (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩

/-! ## The signer -/
theorem wide_made : Made 500 fun c => ∀ (E : Library) [Dice E] B f w,
    Ex E 0 (hashPort B f) w (sample (boxInt 5 (-524287) 1048575)) (ints 5 26) c 1500000 :=
  ⟨_, fun E _ B f w => Ex.mono (r := table (sized _)) (by unfold boxInt; infer_instance) (fun _ _ z i => sized_le (by decide +kernel) (z i))
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) [Dice E] : Ex E 0 (hashPort B f) v (sample (boxInt 5 (-524287) 1048575)) (ints 5 26) wide_made.code 1500000 :=
  wide_made.spec E B f v
theorem challenge_made : Made (2 ^ 13) fun c => ∀ E B f mu w1 w, 2 ^ 14 ≤ B → both (sized 514) w1vec (mu, w1) w →
    Ex E 0 (hashPort B f) w (challengeOf call mu w1) (both (sized 386) ball) c (2 ^ 25 + 2 * f) := by
  apply Exists.intro
  refine ⟨fun E B f mu w1 w e p => ?_, ?_⟩
  · have := le_short (B := B) e
    exact (Ex.once (x := (mu, w1)) (fun y => challengeOf call y.1 y.2) (ev_id p) fun y => by unfold challengeOf take; infer_instance).mono (fun _ _ => id)
      (by simp only [wds]; ring_nf; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {mu w1 s} [g : Ev E v (mu, w1) s c m] [e : Sub s (both (sized 514) w1vec)] [l : Fact (2 ^ 14 ≤ B)] :
    Ex E 0 (hashPort B f) v (challengeOf call mu w1) (both (sized 386) ball) (.comp challenge_made.code c) (m + (2 ^ 25 + 2 * f) + 1) :=
  Ex.from g fun w u => challenge_made.spec E B f mu w1 w l.out (e.out _ _ u)
/-- One attempt of the signer, where t is the image of the key. -/
def pass (A : Mat) (s : Pair) (t : Vec 6 Fq) (mu : Bytes) : Prog Bytes (fun _ => Out) (Option Sig) := do
  let y ← modq <$> sample (boxInt 5 (-524287) 1048575); let w ← pure (A.app y); let k ← challengeOf call mu (highBits w)
  pure (stockEnd s t y w k.1 k.2)
theorem pass_eq (A s mu) : Stock.attempt call 55 A s mu = pass A s (Common.image A s) mu := by
  unfold Stock.attempt pass stockEnd Gyre.hintedBy Gyre.signed
  simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
theorem pass_made : Made (2 ^ 16) fun c => ∀ (E : Library) [Dice E] B f A s t mu w, 2 ^ 14 ≤ B →
    both mat (both (pairs 12) (both (vec 6) (sized 514))) (A, s, t, mu) w →
    Ex E 0 (hashPort B f) w (pass A s t mu) (maybe (sigOf 386)) c (2 ^ 31 + 2 * f) := by
  apply Exists.intro
  refine ⟨fun E _ B f A s t mu w e p => ?_, ?_⟩
  · have : Fact (2 ^ 14 ≤ B) := ⟨e⟩
    exact (Ex.once (x := (A, s, t, mu)) (fun y => pass y.1 y.2.1 y.2.2.1 y.2.2.2) (ev_id p) fun y => by unfold pass; infer_instance).mono (fun _ _ => id)
      (by unfold Steps.appSteps; ring_nf; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem mu_made : Made (2 ^ 13) fun c => ∀ E B f (k : Instance) (msg : Bytes) w, 2 ^ 14 ≤ B → both held (sized 4096) (k, msg) w →
    Ex E 0 (hashPort B f) w (digest call (.of k.1 k.2) msg) (sized 514) c (2 ^ 30 + 2 * f) := by
  apply Exists.intro
  refine ⟨fun E B f k msg w e p => ?_, ?_⟩
  · have := le_short (B := B) e
    exact (Ex.once (x := (k, msg)) (fun z => digest call (.of z.1.1 z.1.2) z.2) (ev_id p) fun z => by
      unfold digest take PK.of; infer_instance).mono (fun _ _ => id) (by simp only [wds]; ring_nf; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem message_made (pre : Bytes) (h : pre.length ≤ 257) : Made (2 ^ 12) fun c => ∀ (E : Library) [Flips E] B f w,
    Ex E 0 (hashPort B f) w (sample (LowBits.message pre)) (sized 4096) c (2 ^ 16) := by
  have l : (code pre).size ≤ 2058 := (sized_pack.2 ⟨rfl, by omega⟩ : sized 2058 pre (code pre)).2
  have : Sized (quote (code pre)) 2058 := ⟨(size_quote _).trans_le l⟩
  apply Exists.intro
  refine ⟨fun E _ B f w => ?_, ?_⟩
  · exact (Ex.alike (alike_map _ _) (Ex.mapBy (r' := sized (2058 + 514)) ((bytes_fixed 64).spec E 0 _ _ _ w) fun y => by
      have : Ev E (pair w y.w) pre (sized 2058) _ 2058 := ⟨_, _, run_quote E _ _, ⟨rfl, l⟩, l⟩
      have : Ev E (pair w y.w) (List.ofFn y.a) (sized 514) .snd 1 := ⟨_, _, rfl, y.ok, le_rfl⟩
      infer_instance)).mono (fun _ _ => sized_le (by decide)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- A signature, or the blank one, as a code. -/
theorem getD_made : Made (2 ^ 17) fun c => ∀ E (o : Option Sig) w, maybe (sigOf 386) o w →
    Ev E w (o.getD ⟨[], 0, fun _ => false⟩) (sized (2 ^ 16)) c (2 ^ 20) := by
  have e (σ : Sig) (g : σ.ct = []) : (code σ).size ≤ 2 ^ 16 := by
    have a := (Small.out (σ.z, σ.h)).trans (show _ ≤ 2 ^ 16 - 3 by decide +kernel)
    have b : (code σ.ct).size ≤ 2 := by rw [g]; decide +kernel
    change (code σ.ct).size + (code (σ.z, σ.h)).size + 1 ≤ _; omega
  have l := e ⟨[], 0, fun _ => false⟩ rfl
  have : Sized (quote (code (⟨[], 0, fun _ => false⟩ : Sig))) (2 ^ 16) := ⟨(size_quote _).trans_le l⟩
  exact ⟨_, fun E o w p => (Ev.caseOption (r' := sized (2 ^ 16)) (fun o : Option Sig => o.getD ⟨[], 0, fun _ => false⟩) (ev_id p)
    (⟨_, _, run_quote E _ _, ⟨rfl, l⟩, l⟩ : Ev E w _ _ _ (2 ^ 16)) fun z =>
      (ev_snd (x := sigParts z.a) (r := both (sized 386) (both (vec 5) (table (sized 2)))) z.ok).encoded.as
        fun _ g => ⟨g.1, g.2.trans (by decide +kernel)⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem little {n : ℕ} {x : Fin n → ℤ} (h : Common.size x ≤ 4) (i) : (code (x i)).size ≤ 12 := by
  have a : (x i).natAbs.size ≤ 3 :=
    Nat.size_le.2 (((Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans h).trans_lt (by decide))
  have b : (if x i < 0 then 1 else 0 : ℕ).size ≤ 1 := by split_ifs <;> decide
  change Nat.size _ + 1 + (Nat.size _ + 1) + 1 ≤ 12; omega
theorem signs_made (pre : Bytes) (h : pre.length ≤ 257) : Made (2 ^ 19) fun c => ∀ (E : Library) [Dice E] [Flips E] B f (s : Pair) (i : Instance),
    2 ^ 14 ≤ B → Common.size s.1 ≤ 4 → Common.size s.2 ≤ 4 → Ex E 0 (hashPort B f) (pair (code s) (code i))
      (KeyOnly.signWith .rom pre (2 ^ 17) (fun _ => pure s) i) (sized (2 ^ 17)) c (2 ^ 49 + (2 ^ 18 + 2) * f) := by
  have : Sized (.num (2 ^ 17)) 19 := ⟨by decide +kernel⟩
  apply Exists.intro
  refine ⟨fun E _ _ B f s i e h₁ h₂ => ?_, ?_⟩
  · have a := evAfter (v := pair (code s) (code i)) (c' := .pair (.comp .fst .snd) .fst)
      (Nilas.secret_made.spec E (i.1, s) ⟨little h₁, little h₂⟩) rfl
    have one : Ex E 0 (hashPort B f) _ (sample (LowBits.message pre) >>= fun y => (fun o => (y, o.getD ⟨[], 0, fun _ => false⟩)) <$>
        Stock.sign call 55 (2 ^ 17) i.1 s y) (sized (2 ^ 17)) _ _ :=
      Ex.from a fun z k => Chain.Ex.next ((message_made pre h).spec E B f z) fun y u p => Ex.mapBy (Chain.Ex.next
          ((mu_made.spec E B f _ y (pair z.fst u) e ⟨k.1, p⟩).after (c' := .pair (.comp .fst .fst) .snd) (k := 5) rfl) fun mu t g =>
          pass_eq .. ▸ Nilas.ex_first (Gyre.ev_upto _ _ (2 ^ 17)) ((pass_made.spec E B f i.1.2 s _ mu
            (pair z.fst.fst.snd (pair z.snd (pair z.fst.snd t))) e ⟨k.1.1.2, k.2, k.1.2, g⟩).after
            (c' := .pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) (.pair (.comp .snd (.comp .fst .fst))
              (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) .snd))) (k := 25) rfl)) fun o =>
        ((⟨_, _, rfl, p, le_rfl⟩ : Ev E (pair (pair z u) o.w) y (sized 4096) (.comp .snd .fst) 3).two
          (evAfter (c' := .snd) (getD_made.spec E _ _ o.ok) rfl)).as fun _ ⟨_, _, e, q, q'⟩ =>
            ⟨by rw [e, q.1, q'.1]; rfl, e ▸ (Nat.succ_le_succ (Nat.add_le_add q.2 q'.2)).trans (by norm_num)⟩
    exact one.mono (fun _ _ => id) (by rw [Nat.size_pow]; ring_nf; omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The layer that keeps the instance, passes the hash on, and ends with such a step -/
section
variable {I Q α α' γ : Type} {R : Q → Type} {δ : ENNReal}
/-- A program on the port U runs beside no private oracle, at 70 steps more for each call. -/
theorem sim_down {U J : Port Q R} (H : ∀ x u, J.call x u → U.call x u ∧ U.fee x + 64 + 6 = J.fee x ∧ ∀ r w, U.reply x r w → J.reply x r w)
    {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim 0 J P p m) :
    Sim δ (ontoPort E U 64 Empty.elim (·.elim)) P (p.via fun y => call (R := Two R Nothing) (.inl y)) m := by
  induction h with
  | ret h => exact .ret h
  | ask hc _ ih => obtain ⟨a, b, c⟩ := H _ _ hc; exact .ask (x := Sum.inl _) a fun r w g => by have := ih r w (c r w g); rwa [← b] at this
  | draw C b hC _ ih => exact .draw C b (fun s => (hC s).trans (by gcongr; exact zero_le)) ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem ends [Data I] {first : Instance → I} {last : α → Instance → Prog Bytes (fun _ => Out) α'} {c' : Code} {r : Rep α} {r' : Rep α'} {n u g : ℕ}
    (hf : ∀ i, Ev E (code i) (first i) asCode c 12) (hg : B + f + 72 ≤ g)
    (hl : ∀ a i w, r a w → Ex E 0 (hashPort B (f + 64 + 6)) (pair w (code i)) (last a i) r' c' n) :
    Cert' E δ ⟨.pair c .id, .comp .ask .fst, .id, c'⟩ (fun _ => true) ⟨Instance, Empty, Nothing, (·.elim), fun i => pure (first i, i),
      fun y s => (·, s) <$> call (R := Two _ Nothing) (.inl y), fun a s => (last a s).via fun y => call (R := Two _ Nothing) (.inl y)⟩
      (hashTo B g) (ontoPort E (hashTo B f) 64 Empty.elim (·.elim)) (fun _ => asCode) asCode r asCode r' 16 (fun _ => n + u) fun _ => u := by
  have down {δ β} {P : β → Val × ℕ → ℕ → Prop} {p m} (h : Sim 0 (hashPort B (f + 64 + 6)) P p m) :=
    sim_down (E := E) (δ := δ) (U := hashTo B f) (J := hashPort B _) (fun _ _ e => ⟨e, rfl, fun o _ e => ⟨e.1, e.1 ▸ Small.out o⟩⟩) h
  refine ⟨fun i w e => ?_, fun y v s t k _ e _ => ?_, fun _ _ _ _ _ e => (e rfl).elim, fun a w s t k p e => ?_⟩
  · exact e ▸ (Ex.pure (h := ev_both (hf i) (ev_id (r := asCode) rfl))).out.mono fun _ _ _ h => ⟨h.1.1, 0, h.1.2, by have := h.2; omega⟩
  · obtain rfl := Sum.inl.inj e.1
    exact (down (Ex.call (h := Short.ev_fst (r := sized B) ⟨rfl, e.2⟩) (a := asksHash)).out).left _
      fun _ _ _ h => ⟨sized_le (by norm_num) h.1, rfl, h.2.trans (by change _ ≤ g; omega)⟩
  · exact e ▸ (down (hl a s w p).out).mono fun _ _ _ h => ⟨h.1, by have := h.2; omega⟩
end
end Cost.Bottom
