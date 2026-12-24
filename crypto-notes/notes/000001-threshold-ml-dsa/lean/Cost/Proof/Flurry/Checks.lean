import Cost.Proof.Flurry.Looks
/-! # The verifier's tests of the signatures -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (onH bare ex_serve rd ev_get toll_ge)
open Cost.Nilas (ex_then ex_pure)
variable {Q σ : Type} {R : Q → Type}

namespace Front
theorem verify_made : Made 23000 fun c => ∀ (O : Oracles) (B : ℕ) (k : PK) (msg : Bytes) (g : Sig) w,
    both pkey (both (sized B) (sigOf B)) (k, msg, g) w → Ex O.library 0 O.port w (verify O.hash k msg g)
      (sized 2) c (447000000 + 4 * O.fix + 23000 * O.slope + 20 * B + 2 * (O.slope * B)) := by
  apply Exists.intro
  refine ⟨fun O B k msg g w p => ?_, ?_⟩
  · exact (Ex.once (x := (k, msg, g)) (fun z => verify O.hash z.1 z.2.1 z.2.2) (ev_id p) fun z => by
      unfold verify take; infer_instance).mono (fun _ _ => id) (by norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem pk_made : Made 800 fun c => ∀ k : PK, Ev lib (code k) k pkey c 1100000 := by
  apply Exists.intro
  refine ⟨fun k => ?_, ?_⟩
  · have ρ : Ev lib (code k) k.rho bytes32 .fst 1 := ⟨_, _, rfl, ⟨rfl, Cost.Small.out k.rho⟩, le_rfl⟩
    have A := evAfter (v := code k) (c' := .comp .fst .snd) (loadMat.spec lib k.A) rfl
    have t₀ : Ev lib (code k) k.t1 (sized 20000) (.comp .snd .snd) 3 := ⟨_, _, rfl, ⟨rfl, (Cost.Small.out k.t1).trans (by decide +kernel)⟩, le_rfl⟩
    have t : Ev lib (code k) k.t1 t1vec _ _ := (t₀.as (r' := listed (sized (wd 1024))) fun _ x => listed_of_code x fun y _ => ⟨rfl, Cost.Small.out y⟩).load (N := 6 * 256)
      fun _ => inferInstance
    have all : Ev lib (code k) k pkey _ _ := (Short.ev_both ρ (Short.ev_both A t)).as fun _ => id
    exact all.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem sig_made : Made 320 fun c => ∀ (s : Sig) B, (code s).size ≤ B → Ev lib (code s) s (sigOf B) c 330000 := by
  apply Exists.intro
  refine ⟨fun s B h => ?_, ?_⟩
  · have h2 : Ev lib (code s) s.ct (sized B) .fst 1 := ⟨_, _, rfl, ⟨rfl, (le_pair h).1⟩, le_rfl⟩
    have h3 := evAfter (v := code s) (c' := .comp .fst .snd) (loadFive.spec lib s.z) rfl
    have h4 := evAfter (v := code s) (c' := .comp .snd .snd) (loadHint.spec lib s.h) rfl
    have all : Ev lib (code s) s (sigOf B) _ _ := (Short.ev_both h2 (Short.ev_both h3 h4)).as fun _ => id
    exact all.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F : Form) [Fine F]
theorem plainChecks : PlainChecks F := by
  apply Exists.intro
  refine ⟨fun γ m o => ?_, ?_⟩
  · let B := (code o).size; let l := List.ofFn o.f.sig
    have e : B = (code o.f.r).size + ((code o.f.pk).size + ((code o.f.msg).size + ((code l).size + (code (o.V, (o.vouches : _ → Sig))).size + 1) + 1) + 1) + 1 := rfl
    have few : o.f.m ≤ B := by have := (many_of_code l le_rfl).2; simp only [l, List.length_ofFn] at this; simp only [l] at e; omega
    have ms : o.f.m.size ≤ B := (Nat.size_le.2 o.f.m.lt_two_pow_self).trans few
    have sg (i) : (code (o.f.sig i)).size ≤ B := (part_le (l := l) (List.mem_ofFn.2 ⟨i, rfl⟩)).trans (by omega)
    have ls := rd (E := lib) (v := code o) (r := many any o.f.m) (x := l) (nth 3) 7 ((many_code fun _ _ => trivial).le (by simp [l]))
    have len : Ev lib (code o) o.f.m (upto o.f.m) _ _ := (inferInstance : Ev lib (code o) l.length (upto o.f.m) _ _).as fun _ u => by simpa [l] using u
    have sigs : Ev lib (code o) o.f.sig (table (sigOf B)) _ _ := (rd (E := lib) (v := code o) (nth 3) 7 (r := listed fun s w => w = code s ∧ (code s).size ≤ B)
      (x := o.f.sig) ⟨_, code_listed _, fun i => ⟨rfl, sg i⟩⟩).load (hn := ⟨len⟩) fun z => z.ok.1 ▸ sig_made.spec z.a B z.ok.2
    have start := Short.ev_both len (Short.ev_both sigs (Short.ev_both (evAfter (v := code o) (pk_made.spec o.f.pk) (run_nth lib 1 _))
      (rd (E := lib) (v := code o) (r := sized B) (x := o.f.msg) (nth 2) 5 ⟨rfl, by change (code o.f.msg).size ≤ B; omega⟩)))
    have one : Ex lib 0 (bare γ).port (code o) (checks (bare γ).hash o.f) (both (table (sized 2)) (table seenRead)) _ _ := Ex.from start fun z p => by
      have arg (u : Val) (c : Code) (k : ℕ) (e : run lib c u = pure (z, k)) (i : Held (sized (wd o.f.m) : Rep (Fin o.f.m))) :
          Ev lib (pair u i.w) (o.f.pk, o.f.msg, o.f.sig i.a) (both pkey (both (sized B) (sigOf B))) _ _ :=
        have z' : run lib (.comp c .fst) (pair u i.w) = pure (z, 1 + k + 1) := by rw [run]; change Prog.bind (run lib c u) _ = _; rw [e]; rfl
        Short.ev_both (evAfter (rd (.comp .fst (.comp .snd .snd)) 5 p.2.2.1) z') (Short.ev_both (evAfter (rd (.comp .snd (.comp .snd .snd)) 5 p.2.2.2) z')
          (ev_get (evAfter (rd (.comp .fst .snd) 3 p.2.1) z') (ev_snd i.ok)))
      refine ex_then (Ex.each (N := o.f.m) (s := fun _ => sized 2) (hk := ⟨rd .fst 1 p.1⟩) (h := fun i => Ex.from (arg z .id 1 rfl i) fun w q =>
        ex_bare (verify_made.spec (bare γ) B _ _ _ w q))) fun ok => ex_then (Ex.each (N := o.f.m) (s := fun _ => seenRead) (hk := ⟨rd (.comp .fst .fst) 3 p.1⟩)
          (h := fun i => Ex.from (arg (pair z ok.w) .fst 1 rfl i) fun w q => ex_bare (recompute_made.spec (bare γ) B _ _ _ w q))) fun x =>
        ex_pure (Short.ev_both (rd (.comp .snd .fst) 3 ok.ok) (ev_snd x.ok))
    refine one.mono (fun _ _ => id) ?_
    have a := toll_ge γ 23000; have a' := toll_ge γ B; have a'' := toll_ge γ 0; have b := toll_ge γ 16200
    have := toll_mono γ (show 23000 + 1088 ≤ B + 2 ^ 15 by omega); have := toll_mono γ (show B + 1088 ≤ B + 2 ^ 15 by omega)
    have := toll_mono γ (show 0 + 1088 ≤ B + 2 ^ 15 by omega); have := toll_mono γ (show 16200 + 1088 ≤ B + 2 ^ 15 by omega)
    rw [wd_eq]
    clear one start sigs len ls sg
    generalize o.f.m.size = s at *; generalize o.f.m = k at few ⊢
    have : k * (2 * (s + 9 + s + 23) + (330000 + 2 * s + 23 + 2 * s + 17) + (50 + 2 * s + (447000000 + 4 * (bare γ).fix + 23000 * (bare γ).slope + 20 * B + 2 * ((bare γ).slope * B)) + 4 * s + 28) +
      (50 + 2 * s + (438000000 + 3 * (bare γ).fix + 16200 * (bare γ).slope + 12 * B + 2 * ((bare γ).slope * B)) + 4 * s + 28) + s + 100) ≤ k * readFee (toll γ) B :=
      Nat.mul_le_mul_left k (by unfold readFee; omega)
    have : 2 ^ 31 ≤ readFee (toll γ) B := by unfold readFee; omega
    generalize (bare γ).fix = a₁ at *; generalize (bare γ).slope = a₂ at *; generalize readFee (toll γ) B = a₃ at *
    ring_nf at *; omega
  · exact Sized.out.trans (by decide +kernel)
section
variable (h : Bytes → StateT σ (Prog Q R) Out) {γ : ℕ}
def stated : (x : (bare γ).Q) → σ → Prog Q R ((bare γ).R x × σ) | .inl y, s => h y s | .inr e, _ => e.elim
theorem each_served {α : Type} : ∀ {n : ℕ} (f : Fin n → StateT σ (Prog Q R) α) (f' : Fin n → Prog (bare γ).Q (bare γ).R α),
    (∀ i s, f i s = (f' i).serve (stated h) s) → ∀ s, each n f s = (each n f').serve (stated h) s
  | 0, _, _, _, _ => rfl
  | n + 1, f, f', e, s => by
    change f 0 s >>= _ = Prog.serve _ (f' 0 >>= _) s
    rw [Common.serve_seq, e]
    refine congrArg _ (funext fun r => ?_)
    change each n (fun i => f i.succ) r.2 >>= _ = Prog.serve _ (each n (fun i => f' i.succ) >>= _) r.2
    rw [Common.serve_seq, each_served _ _ fun i => e i.succ]; rfl
theorem hash_served {α : Type} (y : Bytes) {k : Out → StateT σ (Prog Q R) α} {k' : Out → Prog (bare γ).Q (bare γ).R α} (e : ∀ o s, k o s = (k' o).serve (stated h) s) (s : σ) :
    (h y >>= k) s = ((bare γ).hash y >>= k').serve (stated h) s := congrArg (Prog.bind (h y s)) (funext fun r => e r.1 r.2)
theorem recompute_served (k : PK) (msg : Bytes) (g : Sig) (s : σ) : recompute h k msg g s = (recompute (bare γ).hash k msg g).serve (stated h) s := by
  simp only [recompute, digest, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine hash_served h _ (fun _ => hash_served h _ (fun _ => hash_served h _ fun _ _ => ?_)) s
  rfl
theorem verify_served (k : PK) (msg : Bytes) (g : Sig) (s : σ) : verify h k msg g s = (verify (bare γ).hash k msg g).serve (stated h) s := by
  simp only [verify, recompute, digest, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine hash_served h _ (fun _ => hash_served h _ (fun _ => hash_served h _ (fun _ => hash_served h _ fun _ _ => ?_))) s
  rfl
theorem checks_served {F : Form} {m : ℕ} (f : Strong.Many F.G m) (s : σ) : checks h f s = (checks (bare γ).hash f).serve (stated h) s := by
  change each f.m (fun i => verify h f.pk f.msg (f.sig i)) s >>= _ = Prog.serve _ (each f.m _ >>= _) s
  rw [Common.serve_seq, each_served h _ _ fun i => verify_served h _ _ _]
  refine congrArg _ (funext fun r => ?_)
  change each f.m (fun i => recompute h f.pk f.msg (f.sig i)) r.2 >>= _ = Prog.serve _ (each f.m _ >>= _) r.2
  rw [Common.serve_seq, each_served h _ _ fun i => recompute_served h _ _ _]; rfl
end
theorem head_made : Made 200 fun c => ∀ o : Out, Ev lib (code o) (head o) (sized 514) c 20000 := by
  have : Fixed 64 := ⟨⟩
  apply Exists.intro
  refine ⟨fun o => ?_, ?_⟩
  · have x : Ev lib (code o) (List.ofFn o) (sized 2050) .id 1 := ev_id ⟨rfl, (out_size o).le⟩
    exact ((inferInstance : Ev lib (code o) ((List.ofFn o).take 64) (sized (8 * 64 + 2)) _ _).ofList (List.ext_getElem
      (by rw [List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i _ _ => by rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]; rfl)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- On (the code of a call of `H`, the secret state): the answer, and the state with the note. -/
abbrev noting (k : Codes) : Code := .comp (.pair .snd (.comp k.note (.pair (.pair (.pair (.num 1) (.comp .snd (.comp .fst .fst)))
  (.comp head_made.code .snd)) (.comp .snd .fst)))) (.pair .id (.comp k.h (.pair (.comp .snd .fst) .snd)))
theorem noting_hosts {F : Form} {J : Port Q R} {d : _root_.Flurry.Code F.G σ R} {S k W η φ φ' γ} (P : Parts d J S k W η φ φ') (hγ : ∀ j, η j + η (j + 600) + 2 ^ 15 ≤ toll γ j) (n mem) :
    Hosts lib 0 (bare γ).port J (fun j s t => j = 0 ∧ S n mem s t) (stated d.callH) (noting k) := ⟨by
  rintro (y | e) u s t _ hc ⟨rfl, hs⟩
  · obtain rfl : u = code (.inl y : (bare γ).Q) := Sum.inl.inj hc
    have f : (bare γ).port.fee (.inl y) = toll γ ((code y).size + 2) := (Range.bare_toll ..).trans (congrArg _ (by change 1 + (code y).size + 1 = _; omega))
    have a := Ex.mapBy (f := fun o => (o, d.note (.inr y) (head o) s)) (r' := both (sized 2050) (S n mem)) (m' := η ((code y).size + 2 + 600) + 20100)
      ((P.h n mem y s t hs).after (v := pair (code (.inl y : (bare γ).Q)) t) (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl) fun z => by
        obtain ⟨o, _, rfl, so⟩ := z
        have b := Nilas.dig_size (head o)
        have c := P.up (show (code ((.inr y : GIn F.G ⊕ Bytes), head o)).size ≤ (code y).size + 2 + 600 by change 2 + (code y).size + 1 + (code (head o)).size + 1 ≤ _; omega)
        have hd := Nilas.code_of_sized (evAfter (v := pair (pair (code (.inl y : (bare γ).Q)) t) (code o)) (c' := .snd) (head_made.spec o) rfl)
        exact (Short.ev_both (rd .snd 1 ⟨rfl, so⟩) (((Nilas.code_pair (rd (r := asCode) (x := (.inr y : GIn F.G ⊕ Bytes)) (.pair (.num 1) (.comp .snd (.comp .fst .fst))) 8 rfl) hd).two
          (rd (r := fun _ u => u = t) (x := ()) (.comp .snd .fst) 3 rfl)).comp (m' := η ((code y).size + 2 + 600)) fun _ ⟨_, _, e, e₁, e₂⟩ => e ▸ e₁ ▸ e₂ ▸ (P.note n mem _ _ s t hs).le c)).le (by omega)
    have := hγ ((code y).size + 2); have := P.up (show (code y).size ≤ (code y).size + 2 by omega)
    refine a.out.mono ?_
    rintro r z j ⟨u, l⟩
    exact ⟨u.1.1, 0, ⟨rfl, u.2⟩, by rw [f]; omega⟩
  · exact e.elim, fun _ _ _ h => nomatch h⟩
theorem checksCode : ChecksCode F := fun k => ⟨.serve (plainChecks F).code (noting k), fun Q σ R J d S W η φ φ' P γ hγ n mem s w m o hs => ⟨by
  rw [checks_served (γ := γ)]
  refine (ex_serve (noting_hosts P hγ n mem) ((plainChecks F).spec γ m o).out (k := 0) ⟨rfl, hs⟩).mono ?_
  rintro a z e ⟨y, j, _, ⟨p₁, p₂⟩, p₃, ⟨rfl, p₄⟩, p₅⟩
  exact ⟨⟨p₃ ▸ p₁, p₄⟩, by omega⟩⟩, by
    have : (plainChecks F).code.size ≤ 2 ^ 16 := (plainChecks F).choose_spec.2
    change (plainChecks F).code.size + (noting k).size + 1 ≤ _
    have : (noting k).size ≤ k.note.size + k.h.size + 600 := by
      have : Sized k.note k.note.size := ⟨le_rfl⟩; have : Sized k.h k.h.size := ⟨le_rfl⟩
      exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
    unfold Codes.light; omega⟩
theorem hash_over (g j : ℕ) : hashFee g j + hashFee g (j + 600) + 2 ^ 15 ≤ toll (148 * g + 2 ^ 17) j := by
  have a : toll g (j + 2 ^ 10) ≤ g * (j / 1088 + 3) := Nat.mul_le_mul_left g (by omega)
  have b : toll g (j + 600 + 2 ^ 10) ≤ g * (j / 1088 + 4) := Nat.mul_le_mul_left g (by omega)
  have c : j < 1088 * (j / 1088 + 1) := by omega
  unfold hashFee; change _ ≤ (148 * g + 2 ^ 17) * (j / 1088 + 2)
  generalize j / 1088 = k at *
  nlinarith
end Front
export Front (plainChecks checksCode hash_over checks_served)
end Cost.Flurry
