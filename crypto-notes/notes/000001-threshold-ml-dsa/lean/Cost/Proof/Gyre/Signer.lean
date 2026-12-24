import Cost.Proof.Gyre.Attempts
import Common.Tools.Law
/-! # The forger against the stock signer, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Gyre
open Classical Common Val Cost.Mldsa Cost.Ladder Gyre.Online
open Finset (univ)
open Data (code)
open scoped ENNReal
variable {E : Library} {H : Bytes → Out} {g ζ : ℕ}

theorem held_made : Made 700 fun c => ∀ E (i : Instance), Ev E (code i) i held c 1000000 :=
  ⟨_, fun E i => by
    have h1 : Ev E (code i) i.1.1 bytes32 (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, Small.out (α := Fin 32 → Fin 256) _⟩, le_rfl⟩
    have h2 := evAfter (v := code i) (c' := .comp .snd .fst) (loadMat.spec E i.1.2) rfl
    have h3 := evAfter (v := code i) (c' := .snd) (loadSix.spec E i.2) rfl
    have h4 : Ev E (code i) i held _ _ := ((h1.two h2).two h3).as fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, p''⟩ => by
      subst e e'; exact ⟨⟨p, p'⟩, p''⟩
    exact h4.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem reply_made : Made 400 fun c => ∀ E (o : Option Sig), (code o).size ≤ 2 ^ 16 → Ev E (code o) o (maybe (sigOf 65536)) c 330000 := by
  refine ⟨.ite .id (.pair (.num 1) (.comp (.pair .fst (.pair (.comp loadFive.code (.comp .fst .snd)) (.comp loadHint.code (.comp .snd .snd)))) .snd))
    (.num 0), fun E o h => ?_, Sized.out.trans (by decide +kernel)⟩
  refine (Ev.branch (p := o ≠ none) (t := ()) (rt := fun _ s => s = code o) (m' := 329000) (m'' := 1) ⟨_, 1, rfl, rfl, le_rfl⟩
    (by
      rintro _ rfl
      cases o with
      | none => exact iff_of_true rfl (not_not.2 rfl)
      | some s => exact iff_of_false nofun (not_not.2 nofun)) (fun hp => ?_) fun hp => ?_).le (by decide)
  · obtain ⟨s, rfl⟩ := Option.ne_none_iff_exists'.1 hp
    have h2 : Ev E (code s) s.ct (sized 65536) .fst 1 := ⟨_, _, rfl, ⟨rfl, by
      change _ + ((code s.ct).size + _ + 1) + 1 ≤ _ at h; change (code s.ct).size ≤ _; omega⟩, le_rfl⟩
    have h3 := evAfter (v := code s) (c' := .comp .fst .snd) (loadFive.spec E s.z) rfl
    have h4 := evAfter (v := code s) (c' := .comp .snd .snd) (loadHint.spec E s.h) rfl
    exact (((ev_num 1 2).two (evAfter (v := code (some s)) (c' := .snd) (h2.two (h3.two h4)) rfl)).as
      fun _ ⟨_, _, e, p, _, _, e', a, _, _, e'', b, b'⟩ => by subst e e' e''; exact ⟨p.1, a, b, b'⟩).le (by decide +kernel)
  · obtain rfl := not_not.1 hp
    exact ⟨_, _, rfl, rfl, le_rfl⟩
abbrev above (H : Bytes → Out) (g ζ : ℕ) : Ctx := ⟨H, g, ζ, Empty ⊕ Bytes, Signs, port Signs ζ⟩
def request (H : Bytes → Out) (g ζ : ℕ) (m : Bytes) : Prog (above H g ζ).Q (above H g ζ).R (Option Sig) := call (R := Signs) (.inr m)
def requestCode : Code := .comp reply_made.code (.comp .ask (.pair (.num 1) .id))
instance : Sized requestCode 410 := ⟨by unfold requestCode; exact Sized.out.trans (by decide +kernel)⟩
theorem request_ex (m : Bytes) : Ex (above H g ζ).E 0 (above H g ζ).J (code m) (request H g ζ m) (maybe (sigOf 65536)) requestCode
    ((code m).size + ζ + 330010) :=
  ⟨Sim.ask (J := port Signs ζ) (x := Sum.inr m) rfl fun r w hr => by
    obtain ⟨u, k, h1, h2, h3⟩ := (reply_made.spec (above H g ζ).E r (hr.1 ▸ hr.2)).out
    change Sim _ _ _ _ (Prog.bind (run _ reply_made.code w) _)
    rw [hr.1, show run (above H g ζ).E reply_made.code (code (α := Signs (.inr m)) r) = pure (u, k) from h1]
    exact Sim.ret ⟨h2, by
      change Nat.size 1 + 1 + 1 + 1 + (Nat.size 1 + 1 + (code m).size + 1) + 1 + k + 1 + (0 + ζ) ≤ _; simp only [Nat.size_one]; omega⟩⟩
/-- The answer to an attempt. -/
def answer (κ : PMF Prop) (H : Bytes → Out) (g ζ L : ℕ) (x : Ask) (k : Instance) : Prog (above H g ζ).Q (above H g ζ).R Shown :=
  digest (above H g ζ).hash (.of k.1 k.2) x.2 >>= fun mu => Prod.fst <$> simulatedWith κ (above H g ζ) L k.1.2 k.2 (request H g ζ x.2) mu
theorem answer_made (L θ : ℕ) (hL : L < 2 ^ 16) (hθ : θ ≤ 2 ^ 512) : Made 78000 fun c => ∀ H g ζ (x : Ask) (k : Instance) t, held k t →
    Ex (above H g ζ).E 0 (above H g ζ).J (pair (code (.inr x : Empty ⊕ Ask)) t) ((·, k) <$> answer (cutCoin θ) H g ζ L x k)
      (both (sized (2 ^ 18)) held) c (asking g L + ζ + 18320000000 + 1358 * g + 9 * (code x.2).size + price g ((code x.2).size + 2 ^ 14)) := by
  apply Exists.intro
  refine ⟨fun H g ζ x k t p => ?_, ?_⟩
  · let v := pair (code (.inr x : Empty ⊕ Ask)) t
    have d := (digest_made'.spec (above H g ζ) (code x.2).size k x.2 (pair t (code x.2)) ⟨p, rfl, le_rfl⟩).after (v := v)
      (c' := .pair .snd (.comp .snd (.comp .snd .fst))) (k := 7) rfl
    have s (z : Held (sized 514 : Rep Bytes)) := (simulated_ex (hL := hL) (hθ := hθ) (u := pair t.fst.snd (pair t.snd z.w))
      (A := k.1.2) (t := k.2) (mu := z.a) ⟨p.1.2, p.2, z.ok⟩ (request_ex (H := H) (g := g) (ζ := ζ) x.2)).after (v := pair v z.w)
      (c' := .pair (.pair (.comp .snd (.comp .fst (.comp .snd .fst))) (.pair (.comp .snd (.comp .snd .fst)) .snd))
        (.comp .snd (.comp .snd (.comp .fst .fst)))) (k := 23) rfl
    have all := Ex.bind (f := fun _ => both (sized (2 ^ 18)) held) (k := fun mu => (fun r : Shown × Option Sig => (r.1, k)) <$>
        simulatedWith (cutCoin θ) (above H g ζ) L k.1.2 k.2 (request H g ζ x.2) mu) (h := d)
      (h' := fun z => Ex.mapBy (f := fun r : Shown × Option Sig => (r.1, k)) (s z) fun y =>
        ((evAfter (c' := .comp .fst .snd) (k := 3) (shown_made.spec _ y.a.1 y.w.fst y.ok.1) rfl).two
          (⟨t, _, rfl, p, le_rfl⟩ : Ev _ (pair (pair v z.w) y.w) k held (.comp .snd (.comp .fst .fst)) 5)).as
            fun _ ⟨_, _, e, a, b⟩ => by subst e; exact ⟨a, b⟩)
    have e : (·, k) <$> answer (cutCoin θ) H g ζ L x k = digest (above H g ζ).hash (.of k.1 k.2) x.2 >>= fun mu =>
        (fun r : Shown × Option Sig => (r.1, k)) <$> simulatedWith (cutCoin θ) (above H g ζ) L k.1.2 k.2 (request H g ζ x.2) mu := by
      simp only [answer, map_bind, Functor.map_map]
    rw [e]
    exact all.mono (fun _ _ => id) (by dsimp only; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem serve_stateless {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x))
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) (e : ∀ x, h x s = (·, s) <$> f x) (p : Prog Q R β) :
    (p.serve h s).bind (fun r => .ret r.1) = p.via f := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    change Prog.bind (Prog.bind (h x s) _) _ = Prog.bind (f x) _
    rw [e, bind_bind, Law.map_bind]; exact congrArg _ (funext ih)
/-- Under a host of programs whose replies are short, closeness is a gap. -/
theorem Gap.served {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} [Data Q] [∀ x, Data (R x)] {ρ ε} {p p' : Prog Q R β}
    (u : Close ρ ε p p') {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (short : ∀ x s, Leaves (fun r => (code r.1).size ≤ ρ) (h x s)) (s : σ) :
    Gap ε (p.serve h s) (p'.serve h s) := fun τ g t φ hφ => by
  rw [Common.lawWith_serve, Common.lawWith_serve, avg_map, avg_map]
  refine u _ _ _ (fun x y r hr => ?_) _ fun _ => hφ _
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (short x y.1) _ a ha
theorem Gap.close {Q β : Type} {R : Q → Type} [Data Q] [∀ x, Data (R x)] {ρ ε ε'} {p p' p'' : Prog Q R β} (u : Gap ε p p')
    (u' : Close ρ ε' p' p'') : Close ρ (ε + ε') p p'' := fun σ h s hρ φ hφ =>
  (u σ h s φ hφ).trans ((add_le_add_left (u' σ h s hρ φ hφ) _).trans_eq (by rw [add_assoc, add_comm ε']))
theorem leaves_first {Q α : Type} {R : Q → Type} {P : Option α → Prop} {p : Prog Q R (Option α)} (h0 : P none) (h : Leaves P p) :
    ∀ n, Leaves P (firstSome p n)
  | 0 => h0
  | n + 1 => leaves_bind (fun o u => by cases o; exacts [leaves_first h0 h n, u]) h
theorem sign_short {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (L a s m) :
    Leaves (fun o => (code o).size ≤ 2 ^ 16) (Stock.sign hash 55 L a s m) := by
  have one (mu w1) : Leaves (fun y => y.1.length = 48) (challengeOf hash mu w1) :=
    leaves_bind (F := fun _ => True) (p := hash _) (fun o _ => leaves_bind (F := fun _ => True) (p := hash _) (fun _ _ => by
      change (take 48 o).length = 48; rw [take, List.length_take, List.length_ofFn]; rfl) (leaves_all _)) (leaves_all _)
  have two (mu) : Leaves (fun o : Option Sig => (code o).size ≤ 2 ^ 16) (Stock.attempt hash 55 a.2 s mu) := fun b => by
    refine leaves_bind (p := challengeOf hash mu _) (fun y hy => ?_) (one _ _)
    change (code (ite _ _ _ : Option Sig)).size ≤ _
    split_ifs
    · have a (z : Vec 5 Fq) : (code z).size ≤ 32001 := (Small.out _).trans (by decide +kernel)
      have b (h : Vec 6 Bool) : (code h).size ≤ 4609 := (Small.out _).trans (by decide +kernel)
      change Nat.size 1 + 1 + ((code y.1).size + ((code (α := Vec 5 Fq) _).size + (code (α := Vec 6 Bool) _).size + 1) + 1) + 1 ≤ _
      rw [bytes_size, hy, Nat.size_one]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.add_le_add (a _) (b _)) _) _) _) _) _).trans (by decide)
    · decide
  exact leaves_bind (F := fun _ => True) (p := digest hash _ m) (fun mu _ => leaves_first (by decide) (two mu) L) (leaves_all _)
end Cost.Gyre
