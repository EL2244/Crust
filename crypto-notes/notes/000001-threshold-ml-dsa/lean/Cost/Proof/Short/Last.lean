import Cost.Proof.Short.Moves
/-! # The last steps, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
open Common.Ladder (Written)
variable {E : Library} {O : Oracles} {v : Val} {c c' : Code} {m m' cap B : ℕ}

theorem sigs_made : Made 500 fun c => ∀ E (l : List Sig) B, (code l).size ≤ B →
    Ev E (code l) l (many (sigOf B) l.length) c (l.length * (330100 + 2 * B) + 50) := by
  apply Exists.intro
  refine ⟨fun E l B h => ?_, ?_⟩
  · have a : Ev E (code l) l (many (sized B) l.length) .id 1 := ev_id (many_code fun x hx => ⟨rfl, (part_le hx).trans h⟩)
    have b (z : Held (sized B : Rep Sig)) : Ev E (pair (code l) z.w) (id z.a) (sigOf B) _ _ :=
      have h2 : Ev E (pair (code l) z.w) z.a.ct (sized B) (.comp .fst .snd) 3 :=
        ⟨_, _, rfl, by obtain ⟨e, u⟩ := z.ok; rw [e] at u ⊢; exact ⟨rfl, (le_pair u).1⟩, le_rfl⟩
      have h3 := evAfter (v := pair (code l) z.w) (c' := .comp .fst (.comp .snd .snd)) (k := 5) (loadFive.spec E z.a.z) (by rw [z.ok.1]; rfl)
      have h4 := evAfter (v := pair (code l) z.w) (c' := .comp .snd (.comp .snd .snd)) (k := 5) (loadHint.spec E z.a.h) (by rw [z.ok.1]; rfl)
      (ev_both h2 (ev_both h3 h4)).as fun _ => id
    have := Nat.mul_le_mul_left l.length ((Nat.size_le.2 l.length.lt_two_pow_self).trans ((many_of_code l h).2.le.trans h))
    exact ((inferInstance : Ev E (code l) (l.map id) (many (sigOf B) l.length) _ _).as fun _ u => by rwa [List.map_id] at u).le
      (by ring_nf at *; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem acceptsOver_made : Made 24000 fun c => ∀ (O : Oracles) (B : ℕ) (k : PK) (msg : Bytes) (g : Sig) T w,
    both (both pkey (both (sized B) (sigOf B))) values ((k, msg, g), T) w → Ex O.library 0 O.port w (accepts (layered O T) 55 k msg g)
      (sized 2) c (448000000 + 4 * O.fix + 23000 * O.slope + 30 * B + 2 * (O.slope * B)) := by
  apply Exists.intro
  refine ⟨fun O B k msg g T w p => ?_, ?_⟩
  · exact (Ex.once (x := ((k, msg, g), T)) (fun z => accepts (layered O z.2) 55 z.1.1 z.1.2.1 z.1.2.2) (ev_id p) fun z => by
      unfold accepts verify recompute digest take weight; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul, Cost.Steps.appSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On (((key, message), table), the rest), with a signature beside it: the arguments of the verifier. -/
abbrev sigArgs : Code := .pair (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) .snd))
  (.comp .snd (.comp .fst .fst))
def winsBy (O : Oracles) (pk : PK) (T : Written) (ss : Fin cap → Option (Bytes × ZMod 512)) (out : Bytes × List Sig) : Prog O.Q O.R Prop := do
  let ok ← out.2.mapM (accepts (layered O T) 55 pk out.1)
  let ws ← out.2.mapM fun s => (·.2.1) <$> recompute (layered O T) pk out.1 s
  let mu ← digest (layered O T) pk out.1
  pure ((∀ b ∈ ok, b) ∧ ws.Nodup ∧ #{k | ∃ e ∈ ss k, e.1 = mu} < out.2.length)
/-- The steps for each signature. -/
def perSig (O : Oracles) (B : ℕ) : ℕ := 890000000 + 7 * O.fix + 40000 * O.slope + 60 * B + 4 * (O.slope * B)
theorem count_made (cap : ℕ) [Few cap] : Made 200 fun c => ∀ E (ss : Fin cap → Option (Bytes × ZMod 512)) mu u w,
    table (maybe (both (sized 514) (sized 11))) ss u → sized 514 mu w → Ev E (pair u w) #{k | ∃ e ∈ ss k, e.1 = mu} (sized 20) c 9500000 :=
  ⟨_, fun E ss mu u w p p' => have : Has _ ss u := ⟨p⟩; have : Has _ mu w := ⟨p'⟩
    Ev.le (Ev.as (Ev.mono (inferInstance : Ev E (pair u w) (∑ k, if (ss k).elim False (·.1 = mu) then 1 else 0 : ℕ) (sized _) _ _)
      (r' := sized 20) (fun _ => sized_le (by decide +kernel)) le_rfl) fun _ q => by
      rw [card_filter]; simp only [show ∀ k, (∃ e ∈ ss k, e.1 = mu) ↔ (ss k).elim False (·.1 = mu) from fun k => by cases ss k <;> simp]
      convert q) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem wins_made (cap : ℕ) [Few cap] : Made 48000 fun c => ∀ (O : Oracles) B pk T ss (out : Bytes × List Sig) a b d e f, out.2.length ≤ B →
    pkey pk a → sized B out.1 b → values T d → many (sigOf B) out.2.length out.2 e → table (maybe (both (sized 514) (sized 11))) ss f →
    Ex O.library 0 O.port (pair (pair (pair a b) d) (pair e f)) (winsBy (cap := cap) O pk T ss out) (sized 2) c
      ((out.2.length + 1) * perSig O B) := by
  apply Exists.intro
  refine ⟨fun O B pk T ss out a b d e f hl h1 h2 h3 h4 h5 => ?_, ?_⟩
  · let v := pair (pair (pair a b) d) (pair e f)
    have aL : Ev O.library v out.2 _ (.comp .fst .snd) 3 := ⟨_, _, rfl, h4, le_rfl⟩
    have aS : Ev O.library v ss _ (.comp .snd .snd) 3 := ⟨_, _, rfl, h5, le_rfl⟩
    have one := Ex.mapM (s := fun _ => sized 2) (h := aL) (h' := fun z =>
      (acceptsOver_made.spec O B pk out.1 z.a T (pair (pair a (pair b z.w)) d) ⟨⟨h1, h2, z.ok⟩, h3⟩).after (c' := sigArgs) (k := 23) rfl)
    have two := Ex.mapM (s := fun _ => sized 10753) (f := fun s => (·.2.1) <$> recompute (layered O T) pk out.1 s) (h := aL) (h' := fun z =>
      Ex.mapBy ((recomputeOver_made.spec O B pk out.1 z.a T (pair (pair a (pair b z.w)) d) ⟨⟨h1, h2, z.ok⟩, h3⟩).after (c' := sigArgs) (k := 23) rfl)
        fun y => (⟨_, _, rfl, y.ok.2.1, le_rfl⟩ : Ev O.library (pair _ y.w) y.a.2.1 w1vec (.comp .fst (.comp .snd .snd)) 5).store.as
          fun _ u => (⟨u, u ▸ (Small.out _).trans (by decide +kernel)⟩ : sized 10753 y.a.2.1 _))
    have three := (digestOver_made.spec O B pk out.1 T (pair a (pair b d)) ⟨h1, h2, h3⟩).after (v := v)
      (c' := .pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd .fst))) (k := 15) rfl
    have s := Nat.mul_le_mul_left out.2.length ((Nat.size_le.2 out.2.length.lt_two_pow_self).trans hl)
    have s' := (wd_le out.2.length).trans (Nat.succ_le_succ hl)
    refine (ex_bind one fun ok => ex_bind (two.after (c' := .fst) (k := 1) rfl) fun ws => ex_bind (three.after (c' := .comp .fst .fst) (k := 3) rfl)
      fun mu => Ex.pure (e := (∀ b ∈ ok.a, b) ∧ ws.a.Nodup ∧ #{k | ∃ e ∈ ss k, e.1 = mu.a} < out.2.length) (r := sized 2) (h :=
        have n := (ev_sf (d := mu.w) (a := pair v ok.w) ws.ok).nodup (E := O.library)
        have l := ev_up (u := mu.w) (ev_up (u := ws.w) (ev_up (u := ok.w) aL))
        have k := (ev_up (u := mu.w) (ev_up (u := ws.w) (ev_up (u := ok.w) aS))).via (ev_snd mu.ok) ((count_made cap).spec _ ss mu.a)
        inferInstance)).mono (fun _ _ => id) ?_
    unfold perSig
    norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul] at *
    ring_nf at *; omega
  · exact Sized.out.trans (by decide +kernel)
def foundBy (O : Oracles) (pk : PK) (T : Written) (out : Bytes × List Sig) : Prog O.Q O.R World.Target := do
  let found ← out.2.mapM fun sg => (fun x => (x.1, x.2.1, sg.z)) <$> recompute (layered O T) pk out.1 sg
  pure ((found.find? fun x => (T.lookup (x.1 ++ w1Encode x.2.1)).map (·.1) = none).getD ([], 0, 0))
abbrev aim : Rep World.Target := fun x w => sized 50000 x w ∧ sized 514 x.1 w.fst
theorem blank_made : Made 200 fun c => ∀ E v, Ev E v (([], 0, 0) : World.Target) aim c 500000 :=
  ⟨_, fun E v => by
    have a : Ev E v (0 : Vec 6 (ZMod 16)) (table (sized 1)) (.num 0) 1 := ⟨_, _, rfl, fun _ => by rw [get_zero]; exact ⟨rfl, le_rfl⟩, le_rfl⟩
    have b : Ev E v (0 : Vec 5 Fq) (table (sized 1)) (.num 0) 1 := ⟨_, _, rfl, fun _ => by rw [get_zero]; exact ⟨rfl, le_rfl⟩, le_rfl⟩
    exact Ev.le (((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E v ([] : Bytes) asCode (.num 1) 2).two (a.store.two b.store)).as fun _ ⟨_, _, e, q, _, _, e', q', q''⟩ => by
      subst e e' q' q''; rw [show _ = code ([] : Bytes) from q]
      have a : (code (0 : Vec 6 (ZMod 16))).size ≤ 10753 := (Small.out _).trans (by decide +kernel)
      have b : (code (0 : Vec 5 Fq)).size ≤ 32001 := (Small.out _).trans (by decide +kernel)
      have c : (code ([] : Bytes)).size = 2 := by decide +kernel
      exact ⟨⟨rfl, by simp only [Val.size]; omega⟩, rfl, c.le.trans (by decide)⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem found_made : Made 24000 fun c => ∀ (O : Oracles) B pk T (out : Bytes × List Sig) a b d e f, out.2.length ≤ B →
    pkey pk a → sized B out.1 b → values T d → many (sigOf B) out.2.length out.2 e →
    Ex O.library 0 O.port (pair (pair (pair a b) d) (pair e f)) (foundBy O pk T out) (sized 50000) c ((out.2.length + 1) * perSig O B) := by
  apply Exists.intro
  refine ⟨fun O B pk T out a b d e f hl h1 h2 h3 h4 => ?_, ?_⟩
  · let v := pair (pair (pair a b) d) (pair e f)
    have aL : Ev O.library v out.2 _ (.comp .fst .snd) 3 := ⟨_, _, rfl, h4, le_rfl⟩
    have one := Ex.mapM (s := fun _ => aim) (f := fun sg => (fun x => (x.1, x.2.1, sg.z)) <$> recompute (layered O T) pk out.1 sg) (h := aL) (h' := fun z =>
      Ex.mapBy ((recomputeOver_made.spec O B pk out.1 z.a T (pair (pair a (pair b z.w)) d) ⟨⟨h1, h2, z.ok⟩, h3⟩).after (c' := sigArgs) (k := 23) rfl)
        fun y => (evAfter (c' := .pair (.comp .fst (.comp .snd (.comp .snd .fst))) .snd) (k := 9) (solution_made.spec O.library y.a z.a.z _ y.w z.ok.2.1 y.ok)
          rfl).as fun _ u => (⟨u, by rw [u.1]; exact ⟨rfl, (congrArg Val.size y.ok.1.1).ge.trans y.ok.1.2⟩⟩ : aim (y.a.1, y.a.2.1, z.a.z) _))
    have s := Nat.mul_le_mul_left out.2.length ((Nat.size_le.2 out.2.length.lt_two_pow_self).trans hl)
    refine (ex_bind one fun l => Ex.pure (r := aim)
      (e := (l.a.find? fun x => (T.lookup (x.1 ++ w1Encode x.2.1)).map (·.1) = none).getD ([], 0, 0)) (h :=
      have test (z : Held aim) : Ev O.library (pair (pair v l.w) z.w) (decide ((T.lookup (z.a.1 ++ w1Encode z.a.2.1)).map (·.1) = none)) (sized 2) _ _ :=
        have x := evAfter (v := pair (pair v l.w) z.w) (c' := .pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))) (k := 9)
          (point_made.spec O.library z.a.1 z.a.2.1 _ z.ok.2) (by rw [z.ok.1.1]; rfl)
        have y := ev_at (⟨_, _, rfl, h3, le_rfl⟩ : Ev O.library (pair (pair v l.w) z.w) (fun x : Bytes => (T.lookup x).map (·.1))
          (table (maybe out256)) (.comp .snd (.comp .fst (.comp .fst .fst))) 7) x
        inferInstance
      have blank := blank_made.spec O.library (pair v l.w)
      inferInstance)).mono (fun _ _ u => u.1) ?_
    unfold perSig
    norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul] at *
    ring_nf at *; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Short
