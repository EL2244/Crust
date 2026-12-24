import Cost.Proof.Nilas.Shows
import Cost.Proof.Nilas.Reveal
/-! # The moves that `toCore` answers by the game's own code, and corruptions -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas.Core
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_fst ev_at ev_both ev_up image_wide)
variable {α β : Type} {P : Params} {L U ℓ k m m' n n' b g γ : ℕ} {E : Library} {v w t₀ : Val} {c c' c'' : Code} {a : Rho × Mat} {d : Desk P (stock L)}

section
variable [Ok P] {o : Opened} (h : Ev E v o opn c m)
include h
theorem opn_S : Ev E v o.S (many (sized 9) 128) (.comp .fst c) (m + 1 + 1) := inferInstance
theorem opn_kid : Ev E v o.kid (sized 514) (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) c) (m + 11 + 1) := inferInstance
theorem opn_r : Ev E v o.r (table (sized (wd 512))) (.comp loadTurns.code (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) c))
    (m + 11 + 1 + 10000 + 1) := (inferInstance : Ev E v o.r (sized 1600) _ _).comp fun _ e => e.1 ▸ loadTurns.spec E _
end
variable (U a t₀ n) in
abbrev replied (x : Move P (stock L)) : Rep (x.Reply × Desk P (stock L)) := fun y z => sized (replyBits U x) (seen x y.1) z.fst ∧ deskAt U a t₀ n y.2 z.snd
theorem generic_made (hs : SignCode) (P : Params) [Ok P] (h₂ : HostCode P) (L : ℕ) (hL : L < 2 ^ 16) (U : ℕ) (hU : U < 2 ^ 64) :
    Made (2 ^ 18 + 54000) fun c => ∀ g γ a t₀ n (d : Desk P (stock L)) (x : Move P (stock L)) w, ¬ x.isOracle → ¬ x.isOffer → deskAt U a t₀ n d w →
    Ex lib 0 (LP P L g γ) (pair (code x) w) (generic P (stock L) a x d) (replied U n t₀ a x) c
      (hostFee (dearer g) (fun _ => signFee (dearer g) L + 2 ^ 10) (code x).size + (if isCorrupt x then U * ((P.cap + 1) * 2 ^ 12) else 0) + 100) := by
  apply Exists.intro
  refine ⟨fun g γ a t₀ n d x w hx hx' p => ?_, ?_⟩
  · have e : (host P (stock L) a x d.g).via (answerFull P (stock L) d) = ((capped U a x d.g).via onFull).via (onDesk d) := by
      rw [Cost.via_via, show capped U a x d.g = host P (stock L) a x d.g by cases x <;> first | rfl | exact absurd rfl hx']
      exact congrArg (Prog.via · _) (funext fun y => (onFull_desk d y).symm)
    have s := (h₂ U hU).spec L (dearer g) (fun _ => signFee (dearer g) L + 2 ^ 10) a d.g _ _ x (fun _ _ _ => le_rfl) hx p.1.2.2.2.1 p.1.2.2.2.2.1
    have f : w.fst = pair w.fst.fst w.fst.snd := congrArg Val.fst p.1.1
    have H := desk_vias (g := g) (γ := γ) hs hL p.1.2.1 p.1.2.2.1 p.1.2.2.2.2.1.1
    rw [← f] at H
    have t : Ex lib 0 (LP P L g γ) _ _ (fun (y : x.Reply × State P (stock L)) z => sized (replyBits U x) (seen x y.1) z.fst ∧ state U y.2 z.snd) _ _ :=
      ⟨(Sim.via H s.out).mono fun a z e ⟨y, g, ⟨h3, h4⟩, h5, h6⟩ => ⟨h5 ▸ h3, h6.trans (Nat.add_le_add_right h4 3)⟩⟩
    unfold generic
    rw [e]
    exact (Ex.mapBy (r' := replied U n t₀ a x) (t.after (v := pair (code x) w) (c' := .pair (.pair .fst (.pair (.comp (nth 1) .snd) (.comp (nth 2) .snd)))
      (.pair (.comp .fst .snd) (.comp .fst (.comp (nth 2) .snd)))) (k := 29) rfl) fun y =>
      (ev_both (ev_in (v := pair (pair (code x) w) y.w) (x := ()) (r := fun _ u => sized (replyBits U x) (seen x y.a.1) u) (.comp .fst .snd) 3 rfl y.ok.1)
        (set_state (ev_in (.comp .snd .fst) 3 rfl p) (ev_in (.comp .snd .snd) 3 rfl y.ok.2))).as fun _ => id).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Corruptions -/
theorem range_made : Made 200 fun c => ∀ E N n, n ≤ N → N < 2 ^ 64 → Ev E (num n) (List.range n) (many (sized 65) N) c (N * 1200 + 200) := by
  apply Exists.intro
  refine ⟨fun E N n h hN => ?_, ?_⟩
  · have : Up E (num n) n N .id 1 := ⟨_, _, rfl, ⟨rfl, h⟩, le_rfl⟩
    have s : N.size ≤ 64 := Nat.size_le.2 hN
    have x := evTable (E := E) (v := num n) (N := N) (s := fun _ => sized 65) (f := fun i : Fin n => i.val)
      (h := fun i => ev_snd ⟨i.ok.1, i.ok.2.trans (by rw [wd_eq]; omega)⟩)
    have y : Ev E (num n) (fun i : Fin n => i.val) (table (sized 65)) _ _ := x
    have z : Ev E (num n) (List.ofFn fun i : Fin n => i.val) (many (sized 65) N) _ _ := y.unload.as fun _ g => many_spine g h
    refine Ev.le (inferInstance : Ev E (num n) (List.range n) (many (sized 65) N) _ _) ?_
    rw [show N * 1200 + 200 = N * 600 + N * 600 + 200 by omega]
    have := Nat.mul_le_mul_left N s
    simp only [Nat.mul_add, Nat.mul_left_comm N] at *; omega
  · exact Sized.out.trans (by decide +kernel)
variable (a) in
def showOne (ℓ : ℕ) (kid : Dig) (d : Desk P (stock L)) (k : ℕ) : Lower P L (Desk P (stock L)) :=
  (d.g.runs ℓ).elim (pure d) fun r => (r.nonces k).elim (pure d) fun e =>
    if e.bound.isSome then pure d else (·.2) <$> showNonce P (stock L) ℓ r kid k e (ShortLived.enc P.b (image a.2 e.y)) d
theorem showRun_eq : showRun P (stock L) a d ℓ = (d.g.runs ℓ).elim (pure d) fun r => r.opened.elim
    ((·.2) <$> showShare P (stock L) ℓ r (image a.2 r.s) d) fun o => (List.range r.made).foldlM (showOne a ℓ o.kid) d := by
  unfold showRun
  cases d.g.runs ℓ with
  | none => rfl
  | some r =>
    dsimp only [Option.elim]
    cases r.opened with
    | none => rfl
    | some o =>
      refine congrArg (List.foldlM · d _) (funext fun d => funext fun k => ?_)
      unfold showOne
      cases d.g.runs ℓ with
      | none => rfl
      | some r => dsimp only [Option.elim]; cases r.nonces k <;> rfl
theorem later (h : Ev E v d (deskAt U a t₀ n) c m) (e : n ≤ n') : Ev E v d (deskAt U a t₀ n') c m := h.as fun _ u => u.mono e
/-- On ((the number of the run, the key id), (the desk, the number of the nonce)). -/
theorem showOne_made (P : Params) [Ok P] : Made 8200 fun c => ∀ L g γ U a t₀ n (d : Desk P (stock L)) ℓ kid k u₁ u₂ u₃, sized 65 ℓ u₁ → deskAt U a t₀ n d u₂ →
    sized 65 k u₃ → Ex lib 0 (LP P L g γ) (pair (pair u₁ (code kid)) (pair u₂ u₃)) (showOne a ℓ kid d k) (deskAt U a t₀ (n + 1)) c 320000000 := by
  apply Exists.intro
  refine ⟨fun L g γ U a t₀ n d ℓ kid k u₁ u₂ u₃ p₁ p₂ p₃ => ?_, ?_⟩
  · let v := pair (pair u₁ (code kid)) (pair u₂ u₃)
    have hd := ev_in (E := lib) (v := v) (.comp .fst .snd) 3 rfl p₂
    have same := later hd (Nat.le_succ n)
    have key := ex_opt (J := LP P L g γ) (fun o : Option (Party P L) => o.elim (pure d) fun r => (r.nonces k).elim (pure d) fun e => if e.bound.isSome then pure d else
      (·.2) <$> showNonce P (stock L) ℓ r kid k e (ShortLived.enc P.b (image a.2 e.y)) d) (ev_at (state_runs (get_state hd)) (ev_in (.comp .fst .fst) 3 rfl p₁))
      (fun _ => ex_pure same) fun r hr => ex_opt (fun o : Option (Nonce P.b) => o.elim (pure d) fun e => if e.bound.isSome then pure d else
        (·.2) <$> showNonce P (stock L) ℓ r.a kid k e (ShortLived.enc P.b (image a.2 e.y)) d)
        (field_nonce (ev_snd r.ok) (ev_in (.comp .snd (.comp .snd .fst)) 5 rfl p₃)) (fun _ => ex_pure (ev_up same)) fun e he => by
      obtain ⟨e, _, rfl⟩ := e
      let v' := pair (pair v r.w) (code e)
      have hb : Ev lib v' e.bound (maybe asCode) _ _ := code_maybe (code_snd (code_snd (code_snd (ev_snd (x := (e.y, e.op, e.cm, e.bound)) rfl))))
      have test : Ev lib v' (e.bound.isSome = true) (sized 2) _ _ := inferInstance
      have img := (world_mat (get_world (ev_up (u := code e) (ev_up (u := r.w) hd)))).via (code_fst (ev_snd (x := (e.y, e.op, e.cm, e.bound)) rfl))
        fun u _ p z => z ▸ (rounded_made P).spec lib a.2 e.y u p (r.ok.2.2.nonces k e he).1
      exact ex_if test (fun _ => ex_pure (ev_up (ev_up same))) fun _ => Ex.mapBy (f := (·.2)) (Ex.once (fun t => showNonce P (stock L) ℓ r.a kid k e t d) img fun t =>
        ((showNonce_made P).spec L g γ U a t₀ n d ℓ r.a kid k e t.a 65 _ _ _ _ _ (state_below (get_state hd) hr) he p₂ p₁ r.ok p₃ t.ok).after
          (c' := .pair (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (.comp .snd (.comp .fst .fst))))
            (.pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) (.pair (.comp .snd .fst) .snd))))
          (k := 51) rfl) fun y => ev_in (.comp .snd .snd) 3 rfl y.ok.2
    exact key.mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- On (the desk, the number of the run). -/
theorem showRun_made (P : Params) [Ok P] : Made 16000 fun c => ∀ L g γ U a t₀ n (d : Desk P (stock L)) ℓ u₁ u₂, deskAt U a t₀ n d u₁ → sized 65 ℓ u₂ →
    Ex lib 0 (LP P L g γ) (pair u₁ u₂) (showRun P (stock L) a d ℓ) (deskAt U a t₀ (n + (P.cap + 1))) c ((P.cap + 1) * 330000000) := by
  apply Exists.intro
  refine ⟨fun L g γ U a t₀ n d ℓ u₁ u₂ p₁ p₂ => ?_, ?_⟩
  · have hd := ev_fst (E := lib) (b := u₂) p₁
    have cap := Ok.cap (P := P)
    have sz : P.cap.size ≤ 14 := Nat.size_le.2 (by omega)
    rw [showRun_eq]
    have key := ex_opt (J := LP P L g γ) (fun o : Option (Party P L) => o.elim (pure d) fun r => r.opened.elim ((·.2) <$> showShare P (stock L) ℓ r (image a.2 r.s) d)
      fun o => (List.range r.made).foldlM (showOne a ℓ o.kid) d) (ev_at (state_runs (get_state hd)) (ev_snd p₂))
      (fun _ => ex_pure (later hd (Nat.le_add_right _ (P.cap + 1)))) (m'' := P.cap * 330000000 + 320000000) fun r hr => by
      have hr' := ev_snd (E := lib) (v := pair u₁ u₂) r.ok
      have img := (world_mat (get_world (ev_up (u := r.w) hd))).via ((field_s hr').comp fun _ e => e ▸ loadPair.spec lib 24 _ r.ok.2.2.s) ((image_wide 24).spec lib _ _)
      have one := Ex.mapBy (f := (·.2)) (r' := deskAt U a t₀ (n + (P.cap + 1))) (Ex.once (fun t => showShare P (stock L) ℓ r.a t d) img fun t =>
        (showShare_made.spec P L g γ U a t₀ n d ℓ r.a t.a 65 _ _ _ _ (state_below (get_state hd) hr) p₁ p₂ r.ok t.ok).after
          (c' := .pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .snd (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd))) (k := 17) rfl)
        fun y => ev_in (.comp .snd .snd) 3 rfl (y.ok.2.mono (by omega))
      have two := ex_opt (fun o : Option Opened => o.elim ((·.2) <$> showShare P (stock L) ℓ r.a (image a.2 r.a.s) d)
        fun o => (List.range r.a.made).foldlM (showOne a ℓ o.kid) d) (field_opened hr') (fun _ => one)
        (m'' := P.cap * 330000000 + 1000) fun o ho => by
          let v := pair (pair (pair u₁ u₂) r.w) o.w
          have made := r.ok.2.2.counts.1
          have hk := opn_kid (ev_snd (E := lib) (v := pair (pair u₁ u₂) r.w) o.ok)
          have hl := (field_made (ev_up (u := o.w) hr')).comp fun _ e => e.1 ▸ range_made.spec lib P.cap _ made (by omega)
          have all := Ex.once (J := LP P L g γ) (δ := 0) (fun kid => (List.range r.a.made).foldlM (showOne a ℓ kid) d) hk fun z => Ex.fold
            (fun i => deskAt U a t₀ (n + (r.a.made - i))) (ev_up hl) (later (ev_up (ev_up (ev_up hd))) (Nat.le_add_right _ _)) (n'' := 320000024) fun i hi y x => by
              obtain ⟨kid, _, rfl, -⟩ := z
              rw [List.length_range] at hi
              exact (((showOne_made P).spec L g γ U a t₀ _ y.a ℓ kid x.a _ _ _ p₂ y.ok x.ok).after (c' := .pair (.pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))
                (.comp .snd (.comp .fst .fst))) (.pair (.comp .snd .fst) .snd)) (k := 23) rfl).mono (fun _ _ u => u.mono (by omega)) le_rfl
          have := Nat.mul_le_mul_left P.cap (show 320000024 + P.cap.size + 23 ≤ 320000100 by omega)
          exact all.mono (fun _ _ u => u.mono (by omega)) (by omega)
      exact two.mono (fun _ _ => id) (by omega)
    exact key.mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas.Core
