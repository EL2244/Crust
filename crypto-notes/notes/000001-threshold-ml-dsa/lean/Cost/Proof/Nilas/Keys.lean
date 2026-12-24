import Cost.Proof.Nilas.Identity
import Cost.Proof.Nilas.Certify
/-! # The parties' keys, and what the last steps read of the output -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
variable {P : Params} {L n : ℕ} {E : Library} {v : Val} {Q : Type} {R : Q → Type} {J : Port Q R}

abbrev Keys (L : ℕ) := List ((stock L).PK × (stock L).SK)
/-- The public keys for the adversary, and the table of all keys. -/
def rung (n : ℕ) : Rep (Keys L) := fun l w => sized (n * (2 ^ 18 + 1) + 1) (l.map (·.1)) w.fst ∧ keyring l w.snd
theorem ring_made (n : ℕ) (hn : n < 2 ^ 32) : Made 400 fun c => ∀ E L (f : Fin n → (stock L).PK × (stock L).SK) w, table keyPair f w →
    Ev E w (List.ofFn f) (rung n) c (n * 1000 + 200) := by
  have s : n.size ≤ 32 := Nat.size_le.2 hn
  have : Sized (.num n) 33 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun E L f w h => ?_, ?_⟩
  · have u : Up E w n n (.num n) 33 := ⟨⟨_, _, rfl, ⟨rfl, le_rfl⟩, Nat.succ_le_succ s⟩⟩
    have a : Ev E w f (table keyPair) .id 1 := ev_id h
    have b : Ev E w (List.ofFn f) (many keyPair n) _ _ := inferInstance
    have k (z : Held (keyPair (L := L))) : Ev E (pair w z.w) z.a.1 (sized (2 ^ 18)) (.comp .fst .snd) 3 :=
      ⟨_, _, rfl, by rw [z.ok.1]; exact ⟨rfl, size_instance _⟩, le_rfl⟩
    have d := (inferInstance : Ev E w ((List.ofFn f).map (·.1)) (many (sized (2 ^ 18)) n) _ _).coded
    have r : Ev E w (List.ofFn f) keyring _ _ := Ev.upTo (n := n) (x := ()) (r := fun _ s => s = num 0) (m := 150)
      (c := ap .put .snd (.pair (.comp .snd .fst) (.pair (.num 1) (ap .get (.comp .fst .fst) (.comp .snd .fst)))))
      (fun i s => ∀ p : ℕ, maybe keyPair (if p < i then (List.ofFn f)[p]? else none) (s.get (num p).path))
      (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E w () (fun _ s => s = num 0) (.num 0) 1) (fun s e p => by rw [e, get_zero]; rfl) (fun i hi s e => ⟨_, _, rfl, fun p => by
        change maybe _ _ ((s.put (num i).path (pair (num 1) (w.get (num i).path))).get _)
        rw [get_put]
        by_cases u : p = i
        · subst u; rw [if_pos rfl, if_pos (Nat.lt_succ_self _), List.getElem?_ofFn, dif_pos hi]; exact ⟨rfl, h ⟨p, hi⟩⟩
        · rw [if_neg fun x => u (num.inj x)]; have := e p; split_ifs at * <;> first | exact this | omega, by
        have : i.size ≤ 32 := Nat.size_le.2 (by omega)
        simp only [Val.fst, Val.snd, Val.size, Nat.size_one]; omega⟩)
      fun s e => ⟨fun p => by
        have := e p; split_ifs at this with u
        exacts [this, by beta_reduce; rwa [List.getElem?_eq_none (by simp; omega)]], by simpa⟩
    refine ((d.two r).as fun _ ⟨_, _, e, x, y⟩ => by subst e; exact ⟨x, y⟩).le ?_
    generalize n.size = z at *
    nlinarith
  · exact Sized.out.trans (by norm_num [size_log])
theorem drawn_made (n : ℕ) (hn : n < 2 ^ 32) : Made 9100 fun c => ∀ L (Q : Type) (R : Q → Type) (J : Port Q R) (g : Bytes → Prog Q R Out) v,
    Ex lib 0 J v (each n fun _ => (stock L).keygen.via g) (table keyPair) c (n * (2 ^ 29 + 200) + 50) := by
  have s : n.size ≤ 32 := Nat.size_le.2 hn
  have : Sized (.num n) 33 := ⟨Nat.succ_le_succ s⟩
  refine ⟨_, fun L Q R J g v => (Ex.each (N := n) (hk := ⟨⟨_, _, (rfl : run lib (.num n) v = _), ⟨rfl, le_rfl⟩, le_rfl⟩⟩) (s := fun _ => keyPair)
    (h := fun i => keygen_made.spec L Q R J g _)).mono (fun _ _ => id) ?_, Sized.out.trans (by norm_num [size_log])⟩
  have := Nat.mul_le_mul_left n (show 2 ^ 29 + 4 * n.size + 28 ≤ 2 ^ 29 + 200 by omega); omega
theorem world_made : Made 450 fun c => ∀ E (a : Rho × Mat), Ev E (code a) a world c 800010 :=
  ⟨_, fun E a => (((ev_id (r := asCode) rfl).two (evAfter (c' := .snd) (loadMat.spec E a.2) rfl)).as
    fun _ ⟨_, _, e, x, y⟩ => by subst e; exact ⟨x, y⟩).le (by decide), Sized.out.trans (by decide)⟩
theorem state_start {U : ℕ} {l : Keys L} {w : Val} (h : keyring l w) :
    state U (⟨l, [], fun _ => none, 0, []⟩ : State P (stock L)) (pair w (pair (num 0) (pair (num 0) (num 0)))) :=
  ⟨h, asSet_zero (by simp), fun _ => get_zero _, by simp [Val.snd], fun _ _ => rfl⟩

/-! ## The output -/
section
variable (o : Output (stock L))
theorem parts : (code o.L).size + (code o.c.S).size + (code o.c.terms).size + (code o.c.vouches).size + (code o.ctx).size + (code o.M).size +
    (code o.sigs).size ≤ (code o).size := by
  change _ ≤ (code o.L).size + (((code o.c.S).size + (_ + (_ + (_ + ((code o.c.terms).size + (code o.c.vouches).size + 1) + 1) + 1) + 1) + 1) +
    (_ + ((code o.ctx).size + ((code o.M).size + (code o.sigs).size + 1) + 1) + 1) + 1) + 1
  omega
end
/-- The formatted message, from the codes of context and message. -/
theorem prefixed_made : Made 200 fun c => ∀ E B (ctx M : Bytes) w, both (sized B) (sized B) (ctx, M) w →
    Ev E w (formatted ctx M) (sized (2 * B + 16)) c (48 * B + 1000) := by
  apply Exists.intro
  refine ⟨fun E B ctx M w p => ?_, ?_⟩
  · refine ((Ev.once (x := (ctx, M)) (f := fun y => formatted y.1 y.2) (r' := sized _) (ev_id p) fun _ => by unfold formatted; infer_instance).as
      fun _ => sized_le (by omega)).le ?_
    have := wd_le B; have := wd_le (B + 8 + 8)
    generalize wd B = z at *; generalize wd (B + 8 + 8) = z' at *
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
/-- The key that a certificate gives, from the world and the code of the output. -/
theorem key_made : Made 800 fun c => ∀ E L a (o : Output (stock L)) u, world a u → Ev E (pair (code o) u) (o.c.pk a) pkey c 1100000 := by
  apply Exists.intro
  refine ⟨fun E L a o u h => ?_, ?_⟩
  · let v := pair (code o) u
    have ρ : Ev E v o.c.rho bytes32 (.comp .fst (.comp .snd (.comp .fst (.comp .snd .fst)))) 9 := ⟨_, _, rfl, ⟨rfl, Small.out o.c.rho⟩, le_rfl⟩
    have ρ' : Ev E v a.1 bytes32 (.comp .fst (.comp .fst .snd)) 5 := ⟨u.fst.fst, _, rfl, by rw [h.1]; exact ⟨rfl, Small.out a.1⟩, le_rfl⟩
    have A : Ev E v a.2 mat (.comp .snd .snd) 3 := ⟨_, _, rfl, h.2, le_rfl⟩
    have A' := evAfter (v := v) (c' := .comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .snd .fst))))) (loadMat.spec E o.c.A) rfl
    have t₀ : Ev E v o.c.t1 (sized 20000) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .snd .fst)))))) 13 :=
      ⟨_, _, rfl, ⟨rfl, (Small.out o.c.t1).trans (by decide +kernel)⟩, le_rfl⟩
    have t : Ev E v o.c.t1 t1vec _ _ := (t₀.as (r' := listed (sized (wd 1024))) fun _ x => listed_of_code x fun y _ => ⟨rfl, Small.out y⟩).load (N := 6 * 256) fun _ => inferInstance
    have m : Ev E v (if o.c.rho = a.1 then a.2 else o.c.A) mat _ _ := (inferInstance : Ev E v (o.c.rho = a.1) (sized _) _ _).branch (fun _ => test_zero)
      (fun e => A.as fun _ x => by rwa [if_pos e]) fun e => A'.as fun _ x => by rwa [if_neg e]
    have all : Ev E v (o.c.pk a) pkey _ _ := (Short.ev_both ρ (Short.ev_both m t)).as fun _ => id
    exact all.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
